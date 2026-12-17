/*
 * Teilbar · GiroCode (EPC-QR-Code für SEPA-Überweisungen) im Browser erzeugen.
 *
 * Inhalt nach der EPC-Richtlinie EPC069-12, Version 002 (BIC darf fehlen), Zeichensatz UTF-8, nur Euro,
 * höchstens 331 Bytes. Der QR-Code folgt ISO/IEC 18004: Byte-Modus ohne ECI, Fehlerkorrektur M,
 * Version 1 bis 13, Maske nach dem Strafpunkte-Verfahren der Norm. Aufbau wie in Project Nayukis
 * „QR Code generator library“ (MIT-Lizenz); android/app/src/test vergleicht beide Modul für Modul und
 * liest die Codes zusätzlich mit ZXing zurück. Alles passiert im Browser, nichts wird gesendet.
 */
window.TeilbarQR = (() => {
  'use strict';

  // Fehlerkorrektur M, Index = Version 1 bis 13
  const ECC_PER_BLOCK = [-1, 10, 16, 26, 18, 24, 16, 18, 22, 22, 26, 30, 22, 22];
  const NUM_BLOCKS = [-1, 1, 1, 1, 2, 2, 4, 4, 4, 5, 5, 5, 8, 9];
  const MAX_VERSION = 13;
  const FORMAT_M = 0; // Formatbits der Stufe M
  const MAX_BYTES = 331; // EPC069-12: Version 13, Stufe M

  const utf8 = (s) => Array.from(new TextEncoder().encode(s));

  function rawModules(ver) {
    let r = (16 * ver + 128) * ver + 64;
    if (ver >= 2) {
      const n = Math.floor(ver / 7) + 2;
      r -= (25 * n - 10) * n - 55;
      if (ver >= 7) r -= 36;
    }
    return r;
  }
  const dataCodewords = (ver) => Math.floor(rawModules(ver) / 8) - ECC_PER_BLOCK[ver] * NUM_BLOCKS[ver];

  // ---------- Reed-Solomon über GF(2^8), Polynom 0x11D ----------

  function mul(x, y) {
    let z = 0;
    for (let i = 7; i >= 0; i--) {
      z = (z << 1) ^ ((z >>> 7) * 0x11d);
      z ^= ((y >>> i) & 1) * x;
    }
    return z;
  }

  function rsDivisor(degree) {
    const r = new Array(degree).fill(0);
    r[degree - 1] = 1;
    let root = 1;
    for (let i = 0; i < degree; i++) {
      for (let j = 0; j < degree; j++) {
        r[j] = mul(r[j], root);
        if (j + 1 < degree) r[j] ^= r[j + 1];
      }
      root = mul(root, 0x02);
    }
    return r;
  }

  function rsRemainder(data, div) {
    const r = div.map(() => 0);
    for (const b of data) {
      const f = b ^ r.shift();
      r.push(0);
      div.forEach((c, i) => { r[i] ^= mul(c, f); });
    }
    return r;
  }

  // ---------- Daten ----------

  /** Modus (Byte), Länge, Daten, Abschluss und Füllbytes als Codewörter. */
  function codewords(bytes, ver) {
    const bits = [];
    const put = (val, len) => { for (let i = len - 1; i >= 0; i--) bits.push((val >>> i) & 1); };
    put(0x4, 4);
    put(bytes.length, ver <= 9 ? 8 : 16);
    bytes.forEach((b) => put(b, 8));
    const cap = dataCodewords(ver) * 8;
    put(0, Math.min(4, cap - bits.length));
    put(0, (8 - (bits.length % 8)) % 8);
    for (let pad = 0xec; bits.length < cap; pad ^= 0xec ^ 0x11) put(pad, 8);
    const out = [];
    for (let i = 0; i < bits.length; i += 8) out.push(bits.slice(i, i + 8).reduce((a, b) => (a << 1) | b, 0));
    return out;
  }

  /** Blöcke mit Fehlerkorrektur bilden und verschränken. */
  function interleave(data, ver) {
    const nb = NUM_BLOCKS[ver];
    const eccLen = ECC_PER_BLOCK[ver];
    const raw = Math.floor(rawModules(ver) / 8);
    const nShort = nb - (raw % nb);
    const shortLen = Math.floor(raw / nb);
    const div = rsDivisor(eccLen);
    const blocks = [];
    for (let i = 0, k = 0; i < nb; i++) {
      const dat = data.slice(k, k + shortLen - eccLen + (i < nShort ? 0 : 1));
      k += dat.length;
      const ecc = rsRemainder(dat, div);
      if (i < nShort) dat.push(0);
      blocks.push(dat.concat(ecc));
    }
    const out = [];
    for (let i = 0; i < blocks[0].length; i++) {
      blocks.forEach((b, j) => { if (i !== shortLen - eccLen || j >= nShort) out.push(b[i]); });
    }
    return out;
  }

  function alignPositions(ver, size) {
    if (ver === 1) return [];
    const n = Math.floor(ver / 7) + 2;
    const step = Math.ceil((ver * 4 + 4) / (n * 2 - 2)) * 2;
    const out = [6];
    for (let pos = size - 7; out.length < n; pos -= step) out.splice(1, 0, pos);
    return out;
  }

  // ---------- QR-Code ----------

  /** Module des QR-Codes für [text] oder null, wenn er für einen GiroCode zu lang ist. */
  function encode(text) {
    const bytes = utf8(text);
    let ver = 1;
    while (4 + (ver <= 9 ? 8 : 16) + bytes.length * 8 > dataCodewords(ver) * 8) {
      if (++ver > MAX_VERSION) return null;
    }
    const size = ver * 4 + 17;
    const mod = Array.from({ length: size }, () => new Array(size).fill(false));
    const fn = Array.from({ length: size }, () => new Array(size).fill(false));
    const set = (x, y, dark) => { mod[y][x] = dark; fn[y][x] = true; };

    // Taktlinien, Suchmuster, Ausrichtungsmuster
    for (let i = 0; i < size; i++) {
      set(6, i, i % 2 === 0);
      set(i, 6, i % 2 === 0);
    }
    const finder = (cx, cy) => {
      for (let dy = -4; dy <= 4; dy++) {
        for (let dx = -4; dx <= 4; dx++) {
          const d = Math.max(Math.abs(dx), Math.abs(dy));
          const x = cx + dx;
          const y = cy + dy;
          if (x >= 0 && x < size && y >= 0 && y < size) set(x, y, d !== 2 && d !== 4);
        }
      }
    };
    finder(3, 3);
    finder(size - 4, 3);
    finder(3, size - 4);
    const pos = alignPositions(ver, size);
    const na = pos.length;
    for (let i = 0; i < na; i++) {
      for (let j = 0; j < na; j++) {
        if ((i === 0 && j === 0) || (i === 0 && j === na - 1) || (i === na - 1 && j === 0)) continue;
        for (let dy = -2; dy <= 2; dy++) {
          for (let dx = -2; dx <= 2; dx++) set(pos[i] + dx, pos[j] + dy, Math.max(Math.abs(dx), Math.abs(dy)) !== 1);
        }
      }
    }

    // Formatinformation (Stufe M und Maske), Versionsinformation ab Version 7
    const format = (mask) => {
      const data = (FORMAT_M << 3) | mask;
      let rem = data;
      for (let i = 0; i < 10; i++) rem = (rem << 1) ^ ((rem >>> 9) * 0x537);
      const bits = ((data << 10) | rem) ^ 0x5412;
      const bit = (i) => ((bits >>> i) & 1) !== 0;
      for (let i = 0; i <= 5; i++) set(8, i, bit(i));
      set(8, 7, bit(6));
      set(8, 8, bit(7));
      set(7, 8, bit(8));
      for (let i = 9; i < 15; i++) set(14 - i, 8, bit(i));
      for (let i = 0; i < 8; i++) set(size - 1 - i, 8, bit(i));
      for (let i = 8; i < 15; i++) set(8, size - 15 + i, bit(i));
      set(8, size - 8, true);
    };
    format(0);
    if (ver >= 7) {
      let rem = ver;
      for (let i = 0; i < 12; i++) rem = (rem << 1) ^ ((rem >>> 11) * 0x1f25);
      const bits = (ver << 12) | rem;
      for (let i = 0; i < 18; i++) {
        const dark = ((bits >>> i) & 1) !== 0;
        const a = size - 11 + (i % 3);
        const b = Math.floor(i / 3);
        set(a, b, dark);
        set(b, a, dark);
      }
    }

    // Daten im Zickzack von unten rechts
    const cw = interleave(codewords(bytes, ver), ver);
    let k = 0;
    for (let right = size - 1; right >= 1; right -= 2) {
      if (right === 6) right = 5;
      for (let vert = 0; vert < size; vert++) {
        for (let j = 0; j < 2; j++) {
          const x = right - j;
          const up = ((right + 1) & 2) === 0;
          const y = up ? size - 1 - vert : vert;
          if (!fn[y][x] && k < cw.length * 8) {
            mod[y][x] = ((cw[k >>> 3] >>> (7 - (k & 7))) & 1) !== 0;
            k++;
          }
        }
      }
    }

    // Maske mit den wenigsten Strafpunkten
    const flip = (m) => {
      for (let y = 0; y < size; y++) {
        for (let x = 0; x < size; x++) {
          if (fn[y][x]) continue;
          let inv;
          switch (m) {
            case 0: inv = (x + y) % 2 === 0; break;
            case 1: inv = y % 2 === 0; break;
            case 2: inv = x % 3 === 0; break;
            case 3: inv = (x + y) % 3 === 0; break;
            case 4: inv = (Math.floor(x / 3) + Math.floor(y / 2)) % 2 === 0; break;
            case 5: inv = ((x * y) % 2) + ((x * y) % 3) === 0; break;
            case 6: inv = (((x * y) % 2) + ((x * y) % 3)) % 2 === 0; break;
            default: inv = (((x + y) % 2) + ((x * y) % 3)) % 2 === 0;
          }
          if (inv) mod[y][x] = !mod[y][x];
        }
      }
    };
    const penalty = () => {
      let result = 0;
      const addHistory = (len, h) => {
        if (h[0] === 0) len += size;
        h.pop();
        h.unshift(len);
      };
      const count = (h) => {
        const n = h[1];
        const core = n > 0 && h[2] === n && h[3] === n * 3 && h[4] === n && h[5] === n;
        return (core && h[0] >= n * 4 && h[6] >= n ? 1 : 0) + (core && h[6] >= n * 4 && h[0] >= n ? 1 : 0);
      };
      for (let pass = 0; pass < 2; pass++) {
        for (let a = 0; a < size; a++) {
          let color = false;
          let run = 0;
          const h = [0, 0, 0, 0, 0, 0, 0];
          for (let b = 0; b < size; b++) {
            const c = pass === 0 ? mod[a][b] : mod[b][a];
            if (c === color) {
              run++;
              if (run === 5) result += 3;
              else if (run > 5) result++;
            } else {
              addHistory(run, h);
              if (!color) result += count(h) * 40;
              color = c;
              run = 1;
            }
          }
          if (color) {
            addHistory(run, h);
            run = 0;
          }
          addHistory(run + size, h);
          result += count(h) * 40;
        }
      }
      for (let y = 0; y < size - 1; y++) {
        for (let x = 0; x < size - 1; x++) {
          const c = mod[y][x];
          if (c === mod[y][x + 1] && c === mod[y + 1][x] && c === mod[y + 1][x + 1]) result += 3;
        }
      }
      let dark = 0;
      for (const row of mod) for (const c of row) if (c) dark++;
      const total = size * size;
      result += (Math.ceil(Math.abs(dark * 20 - total * 10) / total) - 1) * 10;
      return result;
    };
    let best = 0;
    let min = Infinity;
    for (let m = 0; m < 8; m++) {
      flip(m);
      format(m);
      const p = penalty();
      if (p < min) {
        min = p;
        best = m;
      }
      flip(m);
    }
    flip(best);
    format(best);
    return { size, version: ver, mask: best, modules: mod };
  }

  /** Als SVG, schwarz auf weiß mit 4 Modulen Ruhezone. [label] muss bereits maskiert sein. */
  function svg(qr, label) {
    const q = 4;
    const n = qr.size + q * 2;
    let d = '';
    for (let y = 0; y < qr.size; y++) {
      for (let x = 0; x < qr.size; x++) if (qr.modules[y][x]) d += `M${x + q} ${y + q}h1v1h-1z`;
    }
    return `<svg class="qrsvg" viewBox="0 0 ${n} ${n}" role="img" aria-label="${label}" shape-rendering="crispEdges">`
      + `<rect width="${n}" height="${n}" fill="#fff"/><path d="${d}" fill="#000"/></svg>`;
  }

  /**
   * Inhalt des GiroCodes, oder null für andere Währungen als Euro und Beträge außerhalb von
   * 0,01 bis 999.999.999,99 €. Passt er nicht in 331 Bytes, wird der Verwendungszweck gekürzt.
   */
  function epc(name, iban, cents, currency, text) {
    if (currency !== 'EUR' || !Number.isSafeInteger(cents) || cents < 1 || cents > 99999999999) return null;
    const amount = `EUR${Math.floor(cents / 100)}.${String(cents % 100).padStart(2, '0')}`;
    let cut = String(text).slice(0, 140);
    if (/[\uD800-\uDBFF]$/.test(cut)) cut = cut.slice(0, -1);
    let chars = Array.from(cut);
    const make = () => ['BCD', '002', '1', 'SCT', '', name, iban, amount, '', '', chars.join('')].join('\n');
    while (utf8(make()).length > MAX_BYTES && chars.length) chars = chars.slice(0, -1);
    return utf8(make()).length <= MAX_BYTES ? make() : null;
  }

  return { encode, svg, epc };
})();

/*
 * Teilbar · Bezahlseite (Fake-Door-Test nach Marty Cagan).
 *
 * Der Link aus der App trägt alles hinter dem "#" (Vorname, Betrag, Zweck, gegebenenfalls Kontoinhaber, IBAN und
 * PayPal.Me-Name). Diesen Teil schickt der Browser nie an einen Server; die Seite liest ihn nur hier. Steht eine
 * Kontoverbindung im Link, zeigt "Überweisung" die echten Überweisungsdaten statt der Fake Door; mit PayPal.Me-Name
 * führt "PayPal" direkt zum Empfänger. Mit der Kennung aus dem Link kann die Person "bar", "überwiesen" oder
 * "PayPal" melden; dafür speichert Firebase unter dieser Kennung nur den Status und den Zeitpunkt, und die App
 * liest ihn. Links aus einer Gruppenabrechnung (k = "g") sind eine Überweisung im Ausgleich: Geht sie an jemand
 * anderen als den Absender ("to"), zeigt die Seite keine Zahlungsdaten, nur den Empfänger. Für die Fake-Door-Messung gehen an Firebase ausschließlich Messwerte:
 * Aufruf, gewählte Zahlart, Art (Ausgabe/Forderung), Währung, Sprache, eine Zufallsnummer pro Besuch und ein
 * gekürzter Hash der Link-ID; bei der Vormerkung zusätzlich die E-Mail-Adresse.
 * Ohne Firebase-Projekt in config.js läuft die Seite im Testmodus und sendet nichts.
 */
(() => {
  'use strict';

  const I18N = {"en": {"payment_request": "Payment request", "request_to": "Request to {0}", "your_share_split": "Your share · {0} split by {1}", "pay_with": "Pay with", "door_title": "Paying with {0} isn't available yet", "door_text": "For this feature we need a partnership with a payment service provider or a licence of our own. So we need to know you're interested. Add yourself to the list to show it, and we'll let you know as soon as you can pay this way.", "email_label": "Email address", "notify_me": "Add me to the list", "other_method": "See other payment methods", "door_thanks": "Thanks for your interest", "door_thanks_text": "We'll contact you at {0} as soon as you can pay with {1}.", "back_to_request": "Back to payment request", "settle_title": "Settle your share anyway", "settle_text": "Until then, pay your {0} for “{1}” directly to the person collecting the money, for example in cash. They'll record the payment.", "settle_title_request": "Settle the amount anyway", "settle_text_request": "Until then, pay the {0} directly to the person you owe it to, for example in cash. They'll record the payment.", "link_invalid": "Invalid link", "link_invalid_text": "This payment request no longer exists. Ask the person who sent you the link.", "request_open_amount": "Open amount", "action_back": "Back", "method_card": "Credit card", "method_apple": "Apple Pay", "method_google": "Google Pay", "method_paypal": "PayPal", "method_sepa": "SEPA Direct Debit", "method_klarna": "Klarna", "method_transfer": "Bank transfer", "transfer_title": "Pay by bank transfer", "transfer_text": "Send {0} to {1}. Tap a line to copy it.", "transfer_holder": "Recipient", "transfer_iban": "IBAN", "transfer_amount": "Amount", "transfer_reference": "Reference", "transfer_copy": "Copy {0}", "transfer_copied": "{0} copied", "transfer_check": "Most banks show you whether the name matches the IBAN before you send. Only transfer money to people you know.", "transfer_after_title": "After your transfer", "transfer_after": "{0} sees the money in their account and then marks your share as paid.", "show_transfer": "Show bank details", "items_breakdown": "Breakdown", "items_total": "Total", "items_show_all": "Show all {0} items", "your_share_of": "Your share · of {0} in total", "qr_title": "QR code for your banking app", "qr_text": "Many banking apps read this code via “Scan QR code” or a photo transfer. Recipient, IBAN, amount and reference are then filled in.", "qr_show": "Show QR code", "qr_hide": "Hide QR code", "qr_desc": "QR code for a transfer of {0} to {1}", "mark_title": "Already paid?", "mark_cash": "I paid in cash", "mark_transfer": "I sent a bank transfer", "mark_sub": "Whoever sent you the link will see it in Teilbar right away.", "marked_title": "Thanks, {0}", "marked_cash": "You reported that you paid in cash. Whoever sent you the link now sees it in Teilbar.", "marked_transfer": "You reported that you sent a bank transfer. Whoever sent you the link now sees it in Teilbar.", "unmark": "Undo report", "transfer_after_mark": "Then tap “I sent a bank transfer”. Whoever sent you the link will see it in Teilbar right away.", "paypal_title": "Pay with PayPal", "paypal_text": "Open PayPal. The amount is already filled in.", "paypal_text_manual": "Open PayPal and enter {0} there.", "paypal_open": "Open PayPal", "paypal_check": "In PayPal, check the name and choose “Friends and family”, otherwise a fee may be deducted. Only send money to people you know.", "paypal_after_title": "After paying", "paypal_after_mark": "Then tap “I paid with PayPal”. Whoever sent you the link will see it in Teilbar right away.", "mark_paypal": "I paid with PayPal", "marked_paypal": "You reported that you paid with PayPal. Whoever sent you the link now sees it in Teilbar.", "pay_group_from_to": "Settle-up from {0} to {1}", "pay_group_from": "Settle-up from {0}", "pay_group_breakdown": "How the amount adds up", "pay_group_share": "Your share of the expenses", "pay_group_paid": "Paid by you", "pay_group_settled": "Already settled", "pay_group_due": "Still to settle", "pay_group_part": "{0} of it goes to {1}.", "settle_text_group": "Until then, pay the {0} directly to {1}, for example in cash.", "web_switch_lang": "Auf Deutsch umschalten", "web_sending": "Signing you up …", "web_send_error": "That didn’t work. Check your connection and try again.", "web_consent": "By tapping “Add me to the list” you agree that we store your email address to let you know once this payment method is available. You can withdraw at any time. Details in the {link}.", "web_privacy_link": "privacy policy", "web_about": "About Teilbar", "web_privacy": "Privacy", "web_imprint": "Legal notice", "web_items_one": "1 item", "web_items_other": "{0} items"}, "de": {"payment_request": "Zahlungsanfrage", "request_to": "Anfrage an {0}", "your_share_split": "Dein Anteil · {0} geteilt durch {1}", "pay_with": "Bezahlen mit", "door_title": "Bezahlen mit {0} ist noch nicht verfügbar", "door_text": "Für diese Funktion brauchen wir eine Partnerschaft mit einem Zahlungsdienstleister oder eine eigene Lizenz. Dafür brauchen wir euer Interesse. Trag dich auf die Liste ein, um es zu bekunden; wir sagen dir Bescheid, sobald du so bezahlen kannst.", "email_label": "E-Mail-Adresse", "notify_me": "Auf die Liste setzen", "other_method": "Andere Zahlart ansehen", "door_thanks": "Danke für dein Interesse", "door_thanks_text": "Wir melden uns unter {0}, sobald du mit {1} bezahlen kannst.", "back_to_request": "Zurück zur Zahlungsanfrage", "settle_title": "Deinen Anteil trotzdem begleichen", "settle_text": "Zahl deine {0} für „{1}“ bis dahin direkt an die Person, die das Geld sammelt, zum Beispiel bar. Sie trägt die Zahlung dann ein.", "settle_title_request": "Betrag trotzdem begleichen", "settle_text_request": "Zahl die {0} bis dahin direkt an die Person, der du sie schuldest, zum Beispiel bar. Sie trägt die Zahlung dann ein.", "link_invalid": "Link ungültig", "link_invalid_text": "Diese Zahlungsanfrage gibt es nicht mehr. Frag bei der Person nach, die dir den Link geschickt hat.", "request_open_amount": "Offener Betrag", "action_back": "Zurück", "method_card": "Kreditkarte", "method_apple": "Apple Pay", "method_google": "Google Pay", "method_paypal": "PayPal", "method_sepa": "SEPA-Lastschrift", "method_klarna": "Klarna", "method_transfer": "Überweisung", "transfer_title": "Per Überweisung bezahlen", "transfer_text": "Überweis {0} an {1}. Tipp auf eine Zeile, um sie zu kopieren.", "transfer_holder": "Empfänger", "transfer_iban": "IBAN", "transfer_amount": "Betrag", "transfer_reference": "Verwendungszweck", "transfer_copy": "{0} kopieren", "transfer_copied": "{0} kopiert", "transfer_check": "Die meisten Banken zeigen dir vor dem Absenden, ob Name und IBAN zusammenpassen. Überweis nur an Personen, die du kennst.", "transfer_after_title": "Nach der Überweisung", "transfer_after": "{0} sieht das Geld auf dem Konto und trägt deinen Anteil dann als bezahlt ein.", "show_transfer": "Überweisungsdaten anzeigen", "items_breakdown": "Aufstellung", "items_total": "Summe", "items_show_all": "Alle {0} Positionen anzeigen", "your_share_of": "Dein Anteil · von {0} insgesamt", "qr_title": "QR-Code für deine Banking-App", "qr_text": "Viele Banking-Apps lesen diesen GiroCode über „Foto-Überweisung“ oder „QR-Code scannen“ ein. Empfänger, IBAN, Betrag und Verwendungszweck sind dann ausgefüllt.", "qr_show": "QR-Code zeigen", "qr_hide": "QR-Code ausblenden", "qr_desc": "QR-Code für die Überweisung von {0} an {1}", "mark_title": "Schon bezahlt?", "mark_cash": "Ich habe bar bezahlt", "mark_transfer": "Ich habe überwiesen", "mark_sub": "Wer dir den Link geschickt hat, sieht das dann direkt in Teilbar.", "marked_title": "Danke, {0}", "marked_cash": "Du hast gemeldet, dass du bar bezahlt hast. Wer dir den Link geschickt hat, sieht das jetzt in Teilbar.", "marked_transfer": "Du hast gemeldet, dass du überwiesen hast. Wer dir den Link geschickt hat, sieht das jetzt in Teilbar.", "unmark": "Meldung zurücknehmen", "transfer_after_mark": "Tipp danach auf „Ich habe überwiesen“. Wer dir den Link geschickt hat, sieht das dann direkt in Teilbar.", "paypal_title": "Mit PayPal bezahlen", "paypal_text": "Öffne PayPal. Der Betrag ist dort schon eingetragen.", "paypal_text_manual": "Öffne PayPal und gib dort {0} ein.", "paypal_open": "PayPal öffnen", "paypal_check": "Prüf in PayPal den Namen und wähl „Freunde und Familie“, sonst kann eine Gebühr abgehen. Schick nur Personen Geld, die du kennst.", "paypal_after_title": "Nach der Zahlung", "paypal_after_mark": "Tipp danach auf „Ich habe mit PayPal bezahlt“. Wer dir den Link geschickt hat, sieht das dann direkt in Teilbar.", "mark_paypal": "Ich habe mit PayPal bezahlt", "marked_paypal": "Du hast gemeldet, dass du mit PayPal bezahlt hast. Wer dir den Link geschickt hat, sieht das jetzt in Teilbar.", "pay_group_from_to": "Ausgleich von {0} an {1}", "pay_group_from": "Ausgleich von {0}", "pay_group_breakdown": "So kommt der Betrag zustande", "pay_group_share": "Dein Anteil an den Ausgaben", "pay_group_paid": "Von dir bezahlt", "pay_group_settled": "Schon ausgeglichen", "pay_group_due": "Noch auszugleichen", "pay_group_part": "Davon gehen {0} an {1}.", "settle_text_group": "Zahl die {0} bis dahin direkt an {1}, zum Beispiel bar.", "web_switch_lang": "Switch to English", "web_sending": "Wird eingetragen …", "web_send_error": "Das hat nicht geklappt. Prüf deine Verbindung und versuch es noch einmal.", "web_consent": "Mit „Auf die Liste setzen“ willigst du ein, dass wir deine E-Mail-Adresse speichern, um dir einmal Bescheid zu geben, sobald diese Zahlart verfügbar ist. Du kannst jederzeit widerrufen. Mehr dazu in der {link}.", "web_privacy_link": "Datenschutzerklärung", "web_about": "Über Teilbar", "web_privacy": "Datenschutz", "web_imprint": "Impressum", "web_items_one": "1 Position", "web_items_other": "{0} Positionen"}};
  const ICONS = {"request": [{"d": "M19.41 7.41l-4.83 -4.83C14.21 2.21 13.7 2 13.17 2H6C4.9 2 4.01 2.9 4.01 4L4 20c0 1.1 0.89 2 1.99 2H18c1.1 0 2 -0.9 2 -2V8.83C20 8.3 19.79 7.79 19.41 7.41ZM14 13c0.55 0 1 0.45 1 1v3c0 0.55 -0.45 1 -1 1h-1c0 0.55 -0.45 1 -1 1s-1 -0.45 -1 -1h-1c-0.55 0 -1 -0.45 -1 -1c0 -0.55 0.45 -1 1 -1h3v-1h-3c-0.55 0 -1 -0.45 -1 -1v-3c0 -0.55 0.45 -1 1 -1h1c0 -0.55 0.45 -1 1 -1s1 0.45 1 1h1c0.55 0 1 0.45 1 1c0 0.55 -0.45 1 -1 1h-3v1H14ZM14 8c-0.55 0 -1 -0.45 -1 -1V3.5L17.5 8H14Z", "evenOdd": false}], "payments": [{"d": "M23 8v10c0 1.1 -0.9 2 -2 2H5c-0.55 0 -1 -0.45 -1 -1c0 -0.55 0.45 -1 1 -1h16V8c0 -0.55 0.45 -1 1 -1S23 7.45 23 8ZM4 16c-1.66 0 -3 -1.34 -3 -3V7c0 -1.66 1.34 -3 3 -3h12c1.66 0 3 1.34 3 3v7c0 1.1 -0.9 2 -2 2H4ZM7 10c0 1.66 1.34 3 3 3s3 -1.34 3 -3s-1.34 -3 -3 -3S7 8.34 7 10Z", "evenOdd": false}], "check": [{"d": "M9 16.17L5.53 12.7c-0.39 -0.39 -1.02 -0.39 -1.41 0c-0.39 0.39 -0.39 1.02 0 1.41l4.18 4.18c0.39 0.39 1.02 0.39 1.41 0L20.29 7.71c0.39 -0.39 0.39 -1.02 0 -1.41c-0.39 -0.39 -1.02 -0.39 -1.41 0L9 16.17Z", "evenOdd": false}], "expand": [{"d": "M15.88 9.29L12 13.17L8.12 9.29c-0.39 -0.39 -1.02 -0.39 -1.41 0c-0.39 0.39 -0.39 1.02 0 1.41l4.59 4.59c0.39 0.39 1.02 0.39 1.41 0l4.59 -4.59c0.39 -0.39 0.39 -1.02 0 -1.41c-0.39 -0.38 -1.03 -0.39 -1.42 0Z", "evenOdd": false}], "arrow_back": [{"d": "M19 11H7.83l4.88 -4.88c0.39 -0.39 0.39 -1.03 0 -1.42c-0.39 -0.39 -1.02 -0.39 -1.41 0l-6.59 6.59c-0.39 0.39 -0.39 1.02 0 1.41l6.59 6.59c0.39 0.39 1.02 0.39 1.41 0c0.39 -0.39 0.39 -1.02 0 -1.41L7.83 13H19c0.55 0 1 -0.45 1 -1s-0.45 -1 -1 -1Z", "evenOdd": false}], "chevron": [{"d": "M9.29 15.88L13.17 12L9.29 8.12c-0.39 -0.39 -0.39 -1.02 0 -1.41c0.39 -0.39 1.02 -0.39 1.41 0l4.59 4.59c0.39 0.39 0.39 1.02 0 1.41L10.7 17.3c-0.39 0.39 -1.02 0.39 -1.41 0c-0.38 -0.39 -0.39 -1.03 0 -1.42Z", "evenOdd": false}], "link_off": [{"d": "M14 9h2.87c1.46 0 2.8 0.98 3.08 2.42c0.31 1.64 -0.74 3.11 -2.22 3.48l1.53 1.53c1.77 -0.91 2.95 -2.82 2.7 -5.01C21.68 8.86 19.37 7 16.79 7H14c-0.55 0 -1 0.45 -1 1C13 8.55 13.45 9 14 9ZM3.51 3.51c-0.39 -0.39 -1.02 -0.39 -1.41 0c-0.39 0.39 -0.39 1.02 0 1.41l2.64 2.64c-1.77 0.91 -2.95 2.82 -2.7 5.01C2.32 15.14 4.63 17 7.21 17H10c0.55 0 1 -0.45 1 -1c0 -0.55 -0.45 -1 -1 -1H7.13c-1.46 0 -2.8 -0.98 -3.08 -2.42C3.74 10.94 4.8 9.47 6.27 9.1l2.12 2.12C8.16 11.41 8 11.68 8 12c0 0.55 0.45 1 1 1h1.17l8.9 8.9c0.39 0.39 1.02 0.39 1.41 0c0.39 -0.39 0.39 -1.02 0 -1.41L3.51 3.51ZM14 11l1.71 1.71C15.89 12.53 16 12.28 16 12c0 -0.55 -0.45 -1 -1 -1H14Z", "evenOdd": false}], "card": [{"d": "M20 4L4 4c-1.11 0 -1.99 0.89 -1.99 2L2 18c0 1.11 0.89 2 2 2h16c1.11 0 2 -0.89 2 -2L22 6c0 -1.11 -0.89 -2 -2 -2ZM19 18L5 18c-0.55 0 -1 -0.45 -1 -1v-5h16v5c0 0.55 -0.45 1 -1 1ZM20 8L4 8L4 6h16v2Z", "evenOdd": false}], "apple_pay": [{"d": "M15.5 1h-8C6.12 1 5 2.12 5 3.5v17C5 21.88 6.12 23 7.5 23h8c1.38 0 2.5 -1.12 2.5 -2.5v-17C18 2.12 16.88 1 15.5 1ZM11.5 22c-0.83 0 -1.5 -0.67 -1.5 -1.5s0.67 -1.5 1.5 -1.5s1.5 0.67 1.5 1.5s-0.67 1.5 -1.5 1.5ZM16 18L7 18L7 4h9v14Z", "evenOdd": false}], "google_pay": [{"d": "M16 1L8 1C6.34 1 5 2.34 5 4v16c0 1.66 1.34 3 3 3h8c1.66 0 3 -1.34 3 -3L19 4c0 -1.66 -1.34 -3 -3 -3ZM13.5 21h-3c-0.28 0 -0.5 -0.22 -0.5 -0.5s0.22 -0.5 0.5 -0.5h3c0.28 0 0.5 0.22 0.5 0.5s-0.22 0.5 -0.5 0.5ZM17 18L7 18L7 4h10v14Z", "evenOdd": false}], "paypal": [{"d": "M10 16L10 8c0 -1.1 0.89 -2 2 -2h9L21 5c0 -1.1 -0.9 -2 -2 -2L5 3c-1.11 0 -2 0.9 -2 2v14c0 1.1 0.89 2 2 2h14c1.1 0 2 -0.9 2 -2v-1h-9c-1.11 0 -2 -0.9 -2 -2ZM13 8c-0.55 0 -1 0.45 -1 1v6c0 0.55 0.45 1 1 1h9L22 8h-9ZM16 13.5c-0.83 0 -1.5 -0.67 -1.5 -1.5s0.67 -1.5 1.5 -1.5s1.5 0.67 1.5 1.5s-0.67 1.5 -1.5 1.5Z", "evenOdd": false}], "sepa": [{"d": "M4 11.5v4c0 0.83 0.67 1.5 1.5 1.5S7 16.33 7 15.5v-4c0 -0.83 -0.67 -1.5 -1.5 -1.5S4 10.67 4 11.5ZM10 11.5v4c0 0.83 0.67 1.5 1.5 1.5s1.5 -0.67 1.5 -1.5v-4c0 -0.83 -0.67 -1.5 -1.5 -1.5s-1.5 0.67 -1.5 1.5ZM3.5 22h16c0.83 0 1.5 -0.67 1.5 -1.5s-0.67 -1.5 -1.5 -1.5h-16c-0.83 0 -1.5 0.67 -1.5 1.5S2.67 22 3.5 22ZM16 11.5v4c0 0.83 0.67 1.5 1.5 1.5s1.5 -0.67 1.5 -1.5v-4c0 -0.83 -0.67 -1.5 -1.5 -1.5s-1.5 0.67 -1.5 1.5ZM10.57 1.49l-7.9 4.16c-0.41 0.21 -0.67 0.64 -0.67 1.1C2 7.44 2.56 8 3.25 8h16.51C20.44 8 21 7.44 21 6.75c0 -0.46 -0.26 -0.89 -0.67 -1.1l-7.9 -4.16c-0.58 -0.31 -1.28 -0.31 -1.86 0Z", "evenOdd": false}], "klarna": [{"d": "M18 6h-2c0 -2.21 -1.79 -4 -4 -4S8 3.79 8 6H6C4.9 6 4 6.9 4 8v12c0 1.1 0.9 2 2 2h12c1.1 0 2 -0.9 2 -2V8C20 6.9 19.1 6 18 6ZM10 10c0 0.55 -0.45 1 -1 1s-1 -0.45 -1 -1V8h2V10ZM12 4c1.1 0 2 0.9 2 2h-4C10 4.9 10.9 4 12 4ZM16 10c0 0.55 -0.45 1 -1 1s-1 -0.45 -1 -1V8h2V10Z", "evenOdd": false}], "transfer": [{"d": "M6.14 11.86l-2.78 2.79c-0.19 0.2 -0.19 0.51 0 0.71l2.78 2.79c0.31 0.32 0.85 0.09 0.85 -0.35L6.99 16L13 16c0.55 0 1 -0.45 1 -1s-0.45 -1 -1 -1L6.99 14v-1.79c0 -0.45 -0.54 -0.67 -0.85 -0.35ZM20.65 8.65l-2.78 -2.79c-0.31 -0.32 -0.85 -0.09 -0.85 0.35L17.02 8L11 8c-0.55 0 -1 0.45 -1 1s0.45 1 1 1h6.01v1.79c0 0.45 0.54 0.67 0.85 0.35l2.78 -2.79c0.2 -0.19 0.2 -0.51 0.01 -0.7Z", "evenOdd": false}], "gift": [{"d": "M20 6h-2.18c0.11 -0.31 0.18 -0.65 0.18 -1c0 -1.66 -1.34 -3 -3 -3c-1.05 0 -1.96 0.54 -2.5 1.35l-0.5 0.67l-0.5 -0.68C10.96 2.54 10.05 2 9 2C7.34 2 6 3.34 6 5c0 0.35 0.07 0.69 0.18 1L4 6c-1.11 0 -1.99 0.89 -1.99 2L2 19c0 1.11 0.89 2 2 2h16c1.11 0 2 -0.89 2 -2L22 8c0 -1.11 -0.89 -2 -2 -2ZM15 4c0.55 0 1 0.45 1 1s-0.45 1 -1 1s-1 -0.45 -1 -1s0.45 -1 1 -1ZM9 4c0.55 0 1 0.45 1 1s-0.45 1 -1 1s-1 -0.45 -1 -1s0.45 -1 1 -1ZM20 19L4 19v-2h16v2ZM20 14L4 14L4 9c0 -0.55 0.45 -1 1 -1h4.08L7.6 10.02c-0.33 0.45 -0.23 1.08 0.22 1.4c0.44 0.32 1.07 0.22 1.39 -0.22L12 7.4l2.79 3.8c0.32 0.44 0.95 0.54 1.39 0.22c0.45 -0.32 0.55 -0.95 0.22 -1.4L14.92 8L19 8c0.55 0 1 0.45 1 1v5Z", "evenOdd": false}], "beach": [{"d": "M13.13 14.56l1.43 -1.43l5.73 5.73c0.39 0.39 0.39 1.03 0 1.43c-0.39 0.39 -1.03 0.39 -1.43 0l-5.73 -5.73ZM17.42 8.83l1.27 -1.27c0.89 -0.89 0.77 -2.43 -0.31 -3.08c-3.89 -2.38 -9.03 -1.89 -12.4 1.47c3.93 -1.3 8.31 -0.25 11.44 2.88ZM5.95 5.98c-3.36 3.37 -3.85 8.51 -1.48 12.4c0.66 1.08 2.19 1.21 3.08 0.31l1.27 -1.27C5.7 14.29 4.65 9.91 5.95 5.98ZM5.97 5.96l-0.01 0.01c-0.38 3.01 1.17 6.88 4.3 10.02l5.73 -5.73c-3.13 -3.13 -7.01 -4.68 -10.02 -4.3Z", "evenOdd": false}], "restaurant": [{"d": "M16 6v6c0 1.1 0.9 2 2 2h1v7c0 0.55 0.45 1 1 1s1 -0.45 1 -1L21 3.13c0 -0.65 -0.61 -1.13 -1.24 -0.98C17.6 2.68 16 4.51 16 6ZM11 9L9 9L9 3c0 -0.55 -0.45 -1 -1 -1s-1 0.45 -1 1v6L5 9L5 3c0 -0.55 -0.45 -1 -1 -1s-1 0.45 -1 1v6c0 2.21 1.79 4 4 4v8c0 0.55 0.45 1 1 1s1 -0.45 1 -1v-8c2.21 0 4 -1.79 4 -4L13 3c0 -0.55 -0.45 -1 -1 -1s-1 0.45 -1 1v6Z", "evenOdd": false}], "cart": [{"d": "M7 18c-1.1 0 -1.99 0.9 -1.99 2S5.9 22 7 22s2 -0.9 2 -2s-0.9 -2 -2 -2ZM1 3c0 0.55 0.45 1 1 1h1l3.6 7.59l-1.35 2.44C4.52 15.37 5.48 17 7 17h11c0.55 0 1 -0.45 1 -1s-0.45 -1 -1 -1L7 15l1.1 -2h7.45c0.75 0 1.41 -0.41 1.75 -1.03l3.58 -6.49c0.37 -0.66 -0.11 -1.48 -0.87 -1.48L5.21 4l-0.67 -1.43c-0.16 -0.35 -0.52 -0.57 -0.9 -0.57L2 2c-0.55 0 -1 0.45 -1 1ZM17 18c-1.1 0 -1.99 0.9 -1.99 2s0.89 2 1.99 2s2 -0.9 2 -2s-0.9 -2 -2 -2Z", "evenOdd": false}], "ticket": [{"d": "M22 8.54L22 6c0 -1.1 -0.9 -2 -2 -2L4 4c-1.1 0 -1.99 0.89 -1.99 2v2.54c0 0.69 0.33 1.37 0.94 1.69C3.58 10.58 4 11.24 4 12s-0.43 1.43 -1.06 1.76c-0.6 0.33 -0.94 1.01 -0.94 1.7L2 18c0 1.1 0.9 2 2 2h16c1.1 0 2 -0.9 2 -2v-2.54c0 -0.69 -0.34 -1.37 -0.94 -1.7c-0.63 -0.34 -1.06 -1 -1.06 -1.76s0.43 -1.42 1.06 -1.76c0.6 -0.33 0.94 -1.01 0.94 -1.7ZM13 17.5h-2v-2h2v2ZM13 13h-2v-2h2v2ZM13 8.5h-2v-2h2v2Z", "evenOdd": false}], "home": [{"d": "M10 19v-5h4v5c0 0.55 0.45 1 1 1h3c0.55 0 1 -0.45 1 -1v-7h1.7c0.46 0 0.68 -0.57 0.33 -0.87L12.67 3.6c-0.38 -0.34 -0.96 -0.34 -1.34 0l-8.36 7.53c-0.34 0.3 -0.13 0.87 0.33 0.87H5v7c0 0.55 0.45 1 1 1h3c0.55 0 1 -0.45 1 -1Z", "evenOdd": false}], "groups": [{"d": "M12 12.75c1.63 0 3.07 0.39 4.24 0.9c1.08 0.48 1.76 1.56 1.76 2.73L18 17c0 0.55 -0.45 1 -1 1H7c-0.55 0 -1 -0.45 -1 -1l0 -0.61c0 -1.18 0.68 -2.26 1.76 -2.73C8.93 13.14 10.37 12.75 12 12.75ZM4 13c1.1 0 2 -0.9 2 -2c0 -1.1 -0.9 -2 -2 -2s-2 0.9 -2 2C2 12.1 2.9 13 4 13ZM5.13 14.1C4.76 14.04 4.39 14 4 14c-0.99 0 -1.93 0.21 -2.78 0.58C0.48 14.9 0 15.62 0 16.43L0 17c0 0.55 0.45 1 1 1l3.5 0v-1.61C4.5 15.56 4.73 14.78 5.13 14.1ZM20 13c1.1 0 2 -0.9 2 -2c0 -1.1 -0.9 -2 -2 -2s-2 0.9 -2 2C18 12.1 18.9 13 20 13ZM24 16.43c0 -0.81 -0.48 -1.53 -1.22 -1.85C21.93 14.21 20.99 14 20 14c-0.39 0 -0.76 0.04 -1.13 0.1c0.4 0.68 0.63 1.46 0.63 2.29V18l3.5 0c0.55 0 1 -0.45 1 -1L24 16.43ZM12 6c1.66 0 3 1.34 3 3c0 1.66 -1.34 3 -3 3s-3 -1.34 -3 -3C9 7.34 10.34 6 12 6Z", "evenOdd": false}], "receipt": [{"d": "M21 2.21c-0.13 0 -0.26 0.05 -0.35 0.15l-0.79 0.79c-0.2 0.2 -0.51 0.2 -0.71 0l-0.79 -0.79c-0.2 -0.2 -0.51 -0.2 -0.71 0l-0.79 0.79c-0.2 0.2 -0.51 0.2 -0.71 0l-0.79 -0.79c-0.2 -0.2 -0.51 -0.2 -0.71 0l-0.79 0.79c-0.2 0.2 -0.51 0.2 -0.71 0l-0.79 -0.79c-0.2 -0.2 -0.51 -0.2 -0.71 0l-0.79 0.79c-0.2 0.2 -0.51 0.2 -0.71 0l-0.8 -0.8c-0.2 -0.2 -0.51 -0.2 -0.71 0l-0.79 0.8c-0.2 0.2 -0.51 0.2 -0.71 0l-0.79 -0.8c-0.2 -0.2 -0.51 -0.2 -0.71 0l-0.79 0.8c-0.2 0.2 -0.51 0.2 -0.71 0l-0.79 -0.8c-0.09 -0.09 -0.22 -0.14 -0.35 -0.14L3 21.8c0.13 0 0.26 -0.05 0.35 -0.15l0.79 -0.79c0.2 -0.2 0.51 -0.2 0.71 0l0.79 0.79c0.2 0.2 0.51 0.2 0.71 0l0.79 -0.79c0.2 -0.2 0.51 -0.2 0.71 0l0.79 0.79c0.2 0.2 0.51 0.2 0.71 0l0.79 -0.79c0.2 -0.2 0.51 -0.2 0.71 0l0.79 0.79c0.2 0.2 0.51 0.2 0.71 0l0.79 -0.79c0.2 -0.2 0.51 -0.2 0.71 0l0.79 0.79c0.2 0.2 0.51 0.2 0.71 0l0.79 -0.79c0.2 -0.2 0.51 -0.2 0.71 0l0.79 0.79c0.2 0.2 0.51 0.2 0.71 0l0.79 -0.79c0.2 -0.2 0.51 -0.2 0.71 0l0.79 0.79c0.1 0.1 0.23 0.15 0.35 0.15L20.99 2.21ZM17 17L7 17c-0.55 0 -1 -0.45 -1 -1s0.45 -1 1 -1h10c0.55 0 1 0.45 1 1s-0.45 1 -1 1ZM17 13L7 13c-0.55 0 -1 -0.45 -1 -1s0.45 -1 1 -1h10c0.55 0 1 0.45 1 1s-0.45 1 -1 1ZM17 9L7 9c-0.55 0 -1 -0.45 -1 -1s0.45 -1 1 -1h10c0.55 0 1 0.45 1 1s-0.45 1 -1 1Z", "evenOdd": false}], "fuel": [{"d": "M19.77 7.23l0.01 -0.01l-3.19 -3.19c-0.29 -0.29 -0.77 -0.29 -1.06 0c-0.29 0.29 -0.29 0.77 0 1.06l1.58 1.58c-1.05 0.4 -1.76 1.47 -1.58 2.71c0.16 1.1 1.1 1.99 2.2 2.11c0.47 0.05 0.88 -0.03 1.27 -0.2v7.21c0 0.55 -0.45 1 -1 1s-1 -0.45 -1 -1L17 14c0 -1.1 -0.9 -2 -2 -2h-1L14 5c0 -1.1 -0.9 -2 -2 -2L6 3c-1.1 0 -2 0.9 -2 2v15c0 0.55 0.45 1 1 1h8c0.55 0 1 -0.45 1 -1v-6.5h1.5v4.86c0 1.31 0.94 2.5 2.24 2.63c1.5 0.15 2.76 -1.02 2.76 -2.49L20.5 9c0 -0.69 -0.28 -1.32 -0.73 -1.77ZM12 10L6 10L6 6c0 -0.55 0.45 -1 1 -1h4c0.55 0 1 0.45 1 1v4ZM18 10c-0.55 0 -1 -0.45 -1 -1s0.45 -1 1 -1s1 0.45 1 1s-0.45 1 -1 1Z", "evenOdd": false}], "copy": [{"d": "M15 20H5V7c0 -0.55 -0.45 -1 -1 -1h0C3.45 6 3 6.45 3 7v13c0 1.1 0.9 2 2 2h10c0.55 0 1 -0.45 1 -1v0C16 20.45 15.55 20 15 20ZM20 16V4c0 -1.1 -0.9 -2 -2 -2H9C7.9 2 7 2.9 7 4v12c0 1.1 0.9 2 2 2h9C19.1 18 20 17.1 20 16ZM18 16H9V4h9V16Z", "evenOdd": false}], "open": [{"d": "M18 19H6c-0.55 0 -1 -0.45 -1 -1V6c0 -0.55 0.45 -1 1 -1h5c0.55 0 1 -0.45 1 -1s-0.45 -1 -1 -1H5c-1.11 0 -2 0.9 -2 2v14c0 1.1 0.9 2 2 2h14c1.1 0 2 -0.9 2 -2v-6c0 -0.55 -0.45 -1 -1 -1s-1 0.45 -1 1v5c0 0.55 -0.45 1 -1 1ZM14 4c0 0.55 0.45 1 1 1h2.59l-9.13 9.13c-0.39 0.39 -0.39 1.02 0 1.41c0.39 0.39 1.02 0.39 1.41 0L19 6.41V9c0 0.55 0.45 1 1 1s1 -0.45 1 -1V4c0 -0.55 -0.45 -1 -1 -1h-5c-0.55 0 -1 0.45 -1 1Z", "evenOdd": false}], "info": [{"d": "M12 2C6.48 2 2 6.48 2 12s4.48 10 10 10s10 -4.48 10 -10S17.52 2 12 2ZM12 17c-0.55 0 -1 -0.45 -1 -1v-4c0 -0.55 0.45 -1 1 -1s1 0.45 1 1v4c0 0.55 -0.45 1 -1 1ZM13 9h-2L11 7h2v2Z", "evenOdd": false}], "qr": [{"d": "M15 21h-2v-2h2V21ZM13 14h-2v5h2V14ZM21 12h-2v4h2V12ZM19 10h-2v2h2V10ZM7 12H5v2h2V12ZM5 10H3v2h2V10ZM12 5h2V3h-2V5ZM4.5 4.5v3h3v-3H4.5ZM8 9H4C3.45 9 3 8.55 3 8V4c0 -0.55 0.45 -1 1 -1h4c0.55 0 1 0.45 1 1v4C9 8.55 8.55 9 8 9ZM4.5 16.5v3h3v-3H4.5ZM8 21H4c-0.55 0 -1 -0.45 -1 -1v-4c0 -0.55 0.45 -1 1 -1h4c0.55 0 1 0.45 1 1v4C9 20.55 8.55 21 8 21ZM16.5 4.5v3h3v-3H16.5ZM20 9h-4c-0.55 0 -1 -0.45 -1 -1V4c0 -0.55 0.45 -1 1 -1h4c0.55 0 1 0.45 1 1v4C21 8.55 20.55 9 20 9ZM19 19v-3l-4 0v2h2v3h4v-2H19ZM17 12l-4 0v2h4V12ZM13 10H7v2h2v2h2v-2h2V10ZM14 9V7h-2V5h-2v4L14 9ZM6.75 5.25h-1.5v1.5h1.5V5.25ZM6.75 17.25h-1.5v1.5h1.5V17.25ZM18.75 5.25h-1.5v1.5h1.5V5.25Z", "evenOdd": false}]};
  const TOP_CUR = ['USD', 'EUR', 'JPY', 'GBP', 'CNY', 'CHF', 'AUD', 'CAD', 'HKD', 'SGD', 'SEK', 'KRW', 'NOK', 'NZD', 'INR', 'MXN', 'TWD', 'ZAR', 'BRL', 'DKK', 'PLN', 'THB', 'ILS', 'IDR', 'CZK'];
  /** Währungen, in denen man sich mit PayPal überall Geld schicken kann, wie in der App (data/PayPal.kt). */
  const PAYPAL_CUR = TOP_CUR.filter((c) => !['CNY', 'BRL', 'KRW', 'INR', 'ZAR', 'IDR'].includes(c));
  // Grundreihenfolge; was mit den Daten im Link wirklich funktioniert, rückt nach oben (siehe methods()).
  const METHODS = [
    ['transfer', 'method_transfer', 'transfer'],
    ['card', 'method_card', 'card'],
    ['apple_pay', 'method_apple', 'apple_pay'],
    ['google_pay', 'method_google', 'google_pay'],
    ['paypal', 'method_paypal', 'paypal'],
    ['sepa', 'method_sepa', 'sepa'],
    ['klarna', 'method_klarna', 'klarna'],
  ];
  /** Was die Person melden kann, mit dem Text der Danke-Seite. */
  const MARKED = { cash: 'marked_cash', transfer: 'marked_transfer', paypal: 'marked_paypal' };
  const EMAIL = /^[^@\s]+@[^@\s]+\.[^@\s]{2,}$/;
  /** IBAN-Länge je Land im SEPA-Raum, wie in der App (data/Bank.kt). */
  const IBAN_LENGTHS = {
    AD: 24, AT: 20, BE: 16, BG: 22, CH: 21, CY: 28, CZ: 24, DE: 22, DK: 18, EE: 20, ES: 24, FI: 18, FR: 27, GB: 22,
    GI: 23, GR: 27, HR: 21, HU: 28, IE: 22, IS: 26, IT: 27, LI: 21, LT: 20, LU: 20, LV: 21, MC: 27, MT: 31, NL: 18,
    NO: 15, PL: 28, PT: 25, RO: 24, SE: 24, SI: 19, SK: 24, SM: 27, VA: 22,
  };
  const cfg = window.TEILBAR_FIREBASE || {};

  const $ = (s) => document.querySelector(s);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c]);
  const icon = (name, cls = 'ic') =>
    `<svg class="${cls}" viewBox="0 0 24 24" aria-hidden="true" focusable="false">${(ICONS[name] || [])
      .map((p) => `<path d="${p.d}"${p.evenOdd ? ' fill-rule="evenodd"' : ''}/>`).join('')}</svg>`;

  let lang = 'de';
  let data = null;
  /** Gemeldeter Status (siehe MARKED) mit Zeitpunkt, falls die Person schon gemeldet hat. */
  let mark = null;
  /** Testmodus ohne Firebase: Meldung nur im Speicher dieser Seite. */
  let testMark = null;
  let view = { v: 'request' };
  let linkHash = '0'.repeat(16);
  let linkReady = Promise.resolve();
  /** Wie tief der aktuelle Eintrag im Verlauf liegt (0 = Zahlungsanfrage); bestimmt die Richtung der Animation. */
  let depth = 0;
  /** Letzte Vormerkung, damit "Zurück" aus den Überweisungsdaten wieder die Danke-Seite zeigt. */
  let signedUp = null;
  const visit = rand(16);

  function rand(n) {
    const bytes = new Uint8Array(n);
    crypto.getRandomValues(bytes);
    return Array.from(bytes, (b) => 'abcdefghijklmnopqrstuvwxyz0123456789'[b % 36]).join('');
  }

  const t = (key, ...args) => {
    const s = (I18N[lang] && I18N[lang][key]) ?? I18N.en[key];
    if (s === undefined) throw new Error(`Text fehlt: ${key}`);
    return s.replace(/\{(\d)\}/g, (_, i) => args[+i]);
  };

  function money(minor, cur) {
    const f = new Intl.NumberFormat(lang === 'de' ? 'de-DE' : 'en-US', { style: 'currency', currency: cur });
    return f.format(minor / 10 ** f.resolvedOptions().maximumFractionDigits);
  }

  /** Prüft eine IBAN wie die App: Ländercode, Länge, Prüfziffer nach ISO 13616. */
  function ibanValid(iban) {
    if (!/^[A-Z]{2}\d{2}[A-Z0-9]{11,30}$/.test(iban)) return false;
    const len = IBAN_LENGTHS[iban.slice(0, 2)];
    if (len && iban.length !== len) return false;
    const digits = (iban.slice(4) + iban.slice(0, 4)).replace(/[A-Z]/g, (c) => String(c.charCodeAt(0) - 55));
    let rest = 0;
    for (const ch of digits) rest = (rest * 10 + Number(ch)) % 97;
    return rest === 1;
  }

  const group = (iban) => iban.replace(/(.{4})(?=.)/g, '$1 ');

  /** Betrag ohne Währungszeichen und Tausenderpunkte, so wie Banking-Apps ihn erwarten: "24,00". */
  function plainAmount(minor, cur) {
    const digits = new Intl.NumberFormat('en', { style: 'currency', currency: cur }).resolvedOptions().maximumFractionDigits;
    return new Intl.NumberFormat(lang === 'de' ? 'de-DE' : 'en-US', {
      minimumFractionDigits: digits, maximumFractionDigits: digits, useGrouping: false,
    }).format(minor / 10 ** digits);
  }

  /** Überweisung und PayPal sind echt, sobald der Link die Daten dafür enthält; alles andere ist Fake Door. */
  const isReal = (m) => (m === 'transfer' && !!data.bank) || (m === 'paypal' && !!data.paypal);
  const methods = () => [...METHODS].sort((a, b) => isReal(b[0]) - isReal(a[0]));

  /**
   * Ob der PayPal-Link den Betrag mitgibt: nur bei ganzen Beträgen. Für Cent bräuchte er ein Trennzeichen, und die
   * PayPal-App liest das je nach Sprache des Handys falsch: Aus "6.75" wurden 675 €. Cent-Beträge tippt die Person
   * deshalb selbst ein.
   */
  const unit = () => 10 ** new Intl.NumberFormat('en', { style: 'currency', currency: data.cur }).resolvedOptions().maximumFractionDigits;
  const prefills = () => data.amount > 0 && data.amount % unit() === 0;
  const payPalUrl = () => `https://www.paypal.com/paypalme/${data.paypal}${prefills() ? `/${data.amount / unit()}${data.cur}` : ''}`;

  /** Verwendungszweck wie in der App: "Geschenk für Elena, Paul", ohne Titel "Teilbar, Paul"; höchstens 140 Zeichen. */
  const reference = () => [data.title || 'Teilbar', data.name].filter(Boolean).join(', ').slice(0, 140);

  /** Liest die Zahlungsanfrage aus dem Teil hinter "#" (Base64url-kodiertes JSON aus der App). */
  function decode() {
    const raw = location.hash.slice(1);
    if (raw.length < 16) return null;
    try {
      const b64 = raw.replace(/-/g, '+').replace(/_/g, '/');
      const bin = atob(b64 + '='.repeat((4 - (b64.length % 4)) % 4));
      const d = JSON.parse(new TextDecoder().decode(Uint8Array.from(bin, (c) => c.charCodeAt(0))));
      const int = (x, min, max) => Number.isSafeInteger(x) && x >= min && x <= max;
      if (d.v !== 1 || typeof d.id !== 'string' || !d.id || d.id.length > 80 || !int(d.a, 0, 1e13) || !int(d.c, 1, 500)) return null;
      // Kontoverbindung nur, wenn Name und IBAN stimmig sind; sonst führt "Überweisung" wie alle Zahlarten zur Fake Door.
      const iban = typeof d.ib === 'string' ? d.ib.toUpperCase().replace(/[^A-Z0-9]/g, '') : '';
      const holder = typeof d.bn === 'string' ? d.bn.trim().slice(0, 70) : '';
      const total = int(d.tot, 0, 1e13) ? d.tot : d.a;
      const cur = TOP_CUR.includes(d.cur) ? d.cur : 'EUR';
      const group = d.k === 'g';
      // Gruppe: Empfänger, wenn das Geld nicht an die Person geht, die den Link geschickt hat.
      const to = group && typeof d.to === 'string' ? d.to.trim().slice(0, 60) : '';
      // Wie der Betrag zustande kommt: Anteil, selbst bezahlt, schon ausgeglichen. Nur, wenn es aufgeht.
      let breakdown = null;
      if (group && int(d.ow, 0, 1e13) && int(d.pd, 0, 1e13) && Number.isSafeInteger(d.se) && Math.abs(d.se) <= 1e13) {
        const due = d.ow - d.pd - d.se;
        if (due >= d.a && due > 0) breakdown = { share: d.ow, paid: d.pd, settled: d.se, due };
      }
      const tk = typeof d.tk === 'string' && /^[A-Za-z0-9_-]{22}$/.test(d.tk) ? d.tk : null;
      // Aufstellung nur, wenn jede Position stimmig ist und die Summe genau den Gesamtbetrag ergibt.
      let items = [];
      if (Array.isArray(d.i) && d.i.length <= 30) {
        items = d.i.filter((x) => Array.isArray(x) && typeof x[0] === 'string' && int(x[1], 1, 1e13))
          .map(([label, amount]) => ({ label: label.trim().slice(0, 60) || '–', amount }));
        if (items.length !== d.i.length || items.reduce((sum, x) => sum + x.amount, 0) !== total) items = [];
      }
      return {
        id: d.id,
        request: d.k === 'r',
        title: typeof d.t === 'string' ? d.t.trim().slice(0, 100) : '',
        amount: d.a,
        name: typeof d.n === 'string' ? d.n.trim().slice(0, 60) : '',
        total,
        even: d.cu !== 1,
        items,
        count: d.c,
        cur,
        lang: d.l === 'de' || d.l === 'en' ? d.l : null,
        // Geht das Geld an jemand anderen, gelten die Zahlungsdaten des Absenders nicht.
        bank: !to && holder && ibanValid(iban) ? { holder, iban } : null,
        // Nur Buchstaben und Ziffern: Aus dem Namen wird die Adresse bei PayPal.
        paypal: !to && typeof d.pp === 'string' && /^[A-Za-z0-9]{1,20}$/.test(d.pp) && PAYPAL_CUR.includes(cur) ? d.pp : null,
        group,
        to,
        breakdown,
        tk,
      };
    } catch (e) {
      return null;
    }
  }

  /** Dasselbe Symbol wie in der App, aus Schlüsselwörtern im Titel. */
  function categoryIcon(title) {
    const s = title.toLowerCase();
    const has = (...w) => w.some((x) => s.includes(x));
    if (has('geschenk', 'geburtstag', 'hochzeit', 'abschied', 'gift', 'birthday', 'wedding', 'farewell', 'present')) return 'gift';
    if (has('tank', 'benzin', 'sprit', 'diesel', 'fuel', 'petrol')) return 'fuel';
    if (has('urlaub', 'ferien', 'reise', 'hotel', 'ostsee', 'ausflug', 'unterkunft', 'apartment', 'airbnb', 'trip', 'holiday', 'vacation', 'cottage', 'beach')) return 'beach';
    if (has('essen', 'pizza', 'restaurant', 'grill', 'brunch', 'abendessen', 'dinner', 'lunch', 'food', 'bbq')) return 'restaurant';
    if (has('einkauf', 'wg', 'haushalt', 'supermarkt', 'groceries', 'grocery', 'shopping', 'household', 'flat')) return 'cart';
    if (has('ticket', 'konzert', 'kino', 'festival', 'concert', 'cinema', 'movie')) return 'ticket';
    if (has('miete', 'strom', 'internet', 'nebenkosten', 'rent', 'electricity', 'utilities')) return 'home';
    if (has('verein', 'team', 'trikot', 'mannschaft', 'club', 'jersey')) return 'groups';
    return 'receipt';
  }

  /** Symbol oben auf der Seite: Forderung, Gruppe oder das Thema des Titels. */
  function topIcon() {
    if (data.request) return 'request';
    const c = categoryIcon(data.title);
    return data.group && c === 'receipt' ? 'groups' : c;
  }

  // ---------- Senden (Cloud Firestore, REST, nur Anlegen) ----------

  async function send(collection, fields) {
    if (!cfg.projectId) {
      console.info('[Teilbar] Testmodus: nichts gesendet.', collection, fields);
      await new Promise((r) => setTimeout(r, 500));
      return true;
    }
    const base = `projects/${cfg.projectId}/databases/(default)/documents`;
    const body = {
      writes: [{
        update: {
          name: `${base}/${collection}/${rand(20)}`,
          fields: Object.fromEntries(Object.entries(fields).map(([k, v]) => [k, { stringValue: String(v) }])),
        },
        updateTransforms: [{ fieldPath: 'ts', setToServerValue: 'REQUEST_TIME' }],
        currentDocument: { exists: false },
      }],
    };
    const key = cfg.apiKey ? `?key=${encodeURIComponent(cfg.apiKey)}` : '';
    try {
      const res = await fetch(`https://firestore.googleapis.com/v1/${base}:commit${key}`, {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify(body),
        credentials: 'omit',
        referrerPolicy: 'strict-origin', // nur https://hilbertp.github.io, für die Schlüssel-Beschränkung
        keepalive: true,
      });
      return res.ok;
    } catch (e) {
      return false;
    }
  }

  // ---------- Meldung "bar", "überwiesen" oder "PayPal" (marks/{Kennung}) ----------

  const markDoc = () => `projects/${cfg.projectId}/databases/(default)/documents/marks/${data.tk}`;
  const keyParam = () => (cfg.apiKey ? `?key=${encodeURIComponent(cfg.apiKey)}` : '');

  async function loadMark() {
    if (!data || !data.tk) return null;
    if (!cfg.projectId) return testMark;
    try {
      const res = await fetch(`https://firestore.googleapis.com/v1/${markDoc()}${keyParam()}`, { credentials: 'omit', referrerPolicy: 'strict-origin' });
      if (!res.ok) return null;
      const f = (await res.json()).fields || {};
      const status = f.status && f.status.stringValue;
      return Object.hasOwn(MARKED, status) ? { status, ts: Date.parse(f.ts && f.ts.timestampValue) || Date.now() } : null;
    } catch (e) {
      return null;
    }
  }

  async function saveMark(status) {
    if (!cfg.projectId) {
      console.info('[Teilbar] Testmodus: Meldung nicht gesendet.', status);
      await new Promise((r) => setTimeout(r, 400));
      testMark = status === 'open' ? null : { status, ts: Date.now() };
      return true;
    }
    const body = {
      writes: [{
        update: {
          name: markDoc(),
          fields: { status: { stringValue: status }, exp: { timestampValue: new Date(Date.now() + 365 * 864e5).toISOString() } },
        },
        updateTransforms: [{ fieldPath: 'ts', setToServerValue: 'REQUEST_TIME' }],
      }],
    };
    try {
      const base = `projects/${cfg.projectId}/databases/(default)/documents`;
      const res = await fetch(`https://firestore.googleapis.com/v1/${base}:commit${keyParam()}`, {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify(body),
        credentials: 'omit',
        referrerPolicy: 'strict-origin',
      });
      return res.ok;
    } catch (e) {
      return false;
    }
  }

  async function hashLink(id) {
    try {
      const buf = await crypto.subtle.digest('SHA-256', new TextEncoder().encode(id));
      linkHash = Array.from(new Uint8Array(buf).slice(0, 8), (b) => b.toString(16).padStart(2, '0')).join('');
    } catch (e) { /* ohne sicheren Kontext bleibt der Platzhalter */ }
  }

  async function track(type, extra = {}) {
    if (!data) return;
    await linkReady;
    send('events', { type, ...extra, kind: data.request ? 'request' : 'split', cur: data.cur, lang, visit, link: linkHash });
  }

  // ---------- Ansichten ----------

  function settle() {
    const amount = money(data.amount, data.cur);
    const text = data.group && data.to ? t('settle_text_group', amount, data.to)
      : data.request || data.group ? t('settle_text_request', amount)
      : t('settle_text', amount, data.title || t('payment_request'));
    return `<div class="settle"><b>${esc(t(data.request || data.group ? 'settle_title_request' : 'settle_title'))}</b>
      <p>${esc(text)}</p>
      ${data.bank || data.paypal ? `<div class="ways">
        ${data.bank ? `<button class="tbtn" type="button" data-act="transfer">${icon('transfer')}${esc(t('show_transfer'))}</button>` : ''}
        ${data.paypal ? `<button class="tbtn" type="button" data-act="paypal">${icon('paypal')}${esc(t('paypal_title'))}</button>` : ''}
      </div>` : ''}</div>`;
  }

  /** Auf Handys ist der QR-Code zunächst zu; scannen kann man ihn dort nur, wenn ihn jemand anderes zeigt. */
  const touch = window.matchMedia('(hover: none) and (pointer: coarse)').matches;

  /** GiroCode für Banking-Apps; nur bei Euro. Zu, offen oder null, wenn es keinen gibt. */
  function qrBlock(amount) {
    const b = data.bank;
    const payload = window.TeilbarQR && TeilbarQR.epc(b.holder, b.iban, data.amount, data.cur, reference());
    const qr = payload && TeilbarQR.encode(payload);
    if (!qr) return '';
    const open = view.qr ?? !touch;
    if (!open) return `<button class="tbtn qrbtn" type="button" data-act="qr">${icon('qr')}${esc(t('qr_show'))}</button>`;
    return `<div class="qr"><div class="qrbox">${TeilbarQR.svg(qr, esc(t('qr_desc', amount, b.holder)))}</div>
        <b>${esc(t('qr_title'))}</b><p>${esc(t('qr_text'))}</p>
        ${touch ? `<button class="tbtn" type="button" data-act="qr">${esc(t('qr_hide'))}</button>` : ''}</div>`;
  }

  /** Die echten Überweisungsdaten aus dem Link. Jede Zeile kopiert ihren Wert. */
  function transferView() {
    const b = data.bank;
    const amount = money(data.amount, data.cur);
    const rows = [
      ['holder', t('transfer_holder'), b.holder],
      ['iban', t('transfer_iban'), group(b.iban)],
      ['amount', t('transfer_amount'), amount],
      ['ref', t('transfer_reference'), reference()],
    ];
    return `<section class="door" aria-labelledby="vh">
        <div class="circle">${icon('transfer')}</div>
        <h2 id="vh" tabindex="-1">${esc(t('transfer_title'))}</h2>
        <p class="text">${esc(t('transfer_text', amount, b.holder))}</p>
        <div class="group details">${rows.map(([k, label, value]) =>
          `<button class="cp" type="button" data-act="copy" data-k="${k}" aria-label="${esc(t('transfer_copy', label))}: ${esc(value)}">
            <span class="grow"><span class="k" data-label="${esc(label)}">${esc(label)}</span><span class="v">${esc(value)}</span></span>${icon('copy')}</button>`).join('')}
        </div>
        ${qrBlock(amount)}
        <p class="note">${icon('info')}<span>${esc(t('transfer_check'))}</span></p>
        <div class="settle"><b>${esc(t('transfer_after_title'))}</b><p>${esc(data.tk ? t('transfer_after_mark') : t('transfer_after', b.holder))}</p></div>
        ${data.tk ? `<button class="btn" type="button" data-act="mark" data-s="transfer"${view.saving ? ' disabled' : ''}>${esc(t('mark_transfer'))}</button>
          ${view.markError ? `<p class="err" role="alert">${esc(t('web_send_error'))}</p>` : ''}` : ''}
        <button class="tbtn" type="button" data-act="back">${esc(t('other_method'))}</button>
        <p class="sr-only" id="live" aria-live="polite"></p>
      </section>`;
  }

  /** Bezahlen über den PayPal.Me-Link des Empfängers. Nach dem Öffnen rückt die Meldung in den Vordergrund. */
  function paypalView() {
    const amount = money(data.amount, data.cur);
    const [next, other] = view.opened ? ['obtn wide', 'btn'] : ['btn', 'obtn wide'];
    const rows = [[t('transfer_holder'), `paypal.me/<wbr>${esc(data.paypal)}`], [t('transfer_amount'), esc(amount)]];
    return `<section class="door" aria-labelledby="vh">
        <div class="circle">${icon('paypal')}</div>
        <h2 id="vh" tabindex="-1">${esc(t('paypal_title'))}</h2>
        <p class="text">${esc(prefills() ? t('paypal_text') : t('paypal_text_manual', amount))}</p>
        <div class="group details rows">${rows.map(([k, v]) => `<div class="it"><span>${esc(k)}</span><span class="a">${v}</span></div>`).join('')}</div>
        <a class="${next}" href="${esc(payPalUrl())}" target="_blank" rel="noopener noreferrer" data-act="ppopen">${icon('open')}${esc(t('paypal_open'))}</a>
        <p class="note">${icon('info')}<span>${esc(t('paypal_check'))}</span></p>
        ${data.tk ? `<div class="settle"><b>${esc(t('paypal_after_title'))}</b><p>${esc(t('paypal_after_mark'))}</p></div>
        <button class="${other}" type="button" data-act="mark" data-s="paypal"${view.saving ? ' disabled' : ''}>${esc(t('mark_paypal'))}</button>
        ${view.markError ? `<p class="err" role="alert">${esc(t('web_send_error'))}</p>` : ''}` : ''}
        <button class="tbtn" type="button" data-act="back">${esc(t('other_method'))}</button>
      </section>`;
  }

  function copyValue(k) {
    const b = data.bank;
    return { holder: b.holder, iban: b.iban, amount: plainAmount(data.amount, data.cur), ref: reference() }[k];
  }

  async function copy(el) {
    const text = copyValue(el.dataset.k);
    let ok = false;
    try {
      await navigator.clipboard.writeText(text);
      ok = true;
    } catch (e) {
      // Ältere Browser: über ein unsichtbares Textfeld kopieren.
      const ta = Object.assign(document.createElement('textarea'), { value: text, readOnly: true });
      ta.style.cssText = 'position:fixed;top:0;left:0;opacity:0';
      document.body.append(ta);
      ta.select();
      try { ok = document.execCommand('copy'); } catch (e2) { ok = false; }
      ta.remove();
      el.focus();
    }
    if (!ok || !el.isConnected) return;
    const label = el.querySelector('.k');
    const name = label.dataset.label;
    clearTimeout(el.copyTimer);
    el.classList.add('done');
    label.textContent = t('transfer_copied', name);
    el.querySelector('svg').outerHTML = icon('check');
    $('#live').textContent = t('transfer_copied', name);
    el.copyTimer = setTimeout(() => {
      el.classList.remove('done');
      label.textContent = name;
      el.querySelector('svg').outerHTML = icon('copy');
    }, 1800);
  }

  function requestView() {
    const title = data.title || (data.request ? t('request_open_amount') : t('payment_request'));
    return `<section class="req" aria-labelledby="vh">
        <div class="cat">${icon(topIcon())}</div>
        <h2 id="vh" tabindex="-1">${esc(title)}</h2>
        ${data.name ? `<p class="to">${esc(data.group
          ? (data.to ? t('pay_group_from_to', data.name, data.to) : t('pay_group_from', data.name))
          : t('request_to', data.name))}</p>` : ''}
        <p class="amount">${esc(money(data.amount, data.cur))}</p>
        ${data.request || data.group ? '' : `<p class="of">${esc(data.even
          ? t('your_share_split', money(data.total, data.cur), data.count)
          : t('your_share_of', money(data.total, data.cur)))}</p>`}
      </section>
      ${data.breakdown ? breakdownCard() : data.items.length ? itemsCard() : ''}
      <h3 class="sh" id="pw">${esc(t('pay_with'))}</h3>
      <div class="group">${methods().map(([key, label, ic]) =>
        `<button class="m" type="button" data-act="method" data-m="${key}"><span class="tile">${icon(ic)}</span><span class="grow">${esc(t(label))}</span>${icon('chevron', 'ic chev')}</button>`).join('')}
      </div>
      ${data.tk ? markSection() : ''}`;
  }

  /** „Schon bezahlt?“: Die Person meldet selbst, dass und wie sie bezahlt hat. */
  function markSection() {
    const dis = view.saving ? ' disabled' : '';
    const rows = [['cash', 'payments'], ['transfer', 'transfer'], ...(data.paypal ? [['paypal', 'paypal']] : [])];
    return `<h3 class="sh mt">${esc(t('mark_title'))}</h3>
      <div class="group">${rows.map(([s, ic]) => `
        <button class="m" type="button" data-act="mark" data-s="${s}"${dis}><span class="tile">${icon(ic)}</span><span class="grow">${esc(t(`mark_${s}`))}</span>${icon('chevron', 'ic chev')}</button>`).join('')}
      </div>
      <p class="sub">${esc(t('mark_sub'))}</p>
      ${view.markError ? `<p class="err" role="alert">${esc(t('web_send_error'))}</p>` : ''}`;
  }

  function markedView() {
    return `<section class="door" aria-labelledby="vh">
        <div class="circle ok">${icon('check')}</div>
        <h2 id="vh" tabindex="-1">${esc(data.name ? t('marked_title', data.name) : t('door_thanks'))}</h2>
        <p class="text">${esc(t(MARKED[mark.status]))}</p>
        <p class="of">${esc(money(data.amount, data.cur))}${data.title ? ' · ' + esc(data.title) : ''}</p>
        <button class="obtn" type="button" data-act="unmark"${view.saving ? ' disabled' : ''}>${esc(t('unmark'))}</button>
        ${view.markError ? `<p class="err" role="alert">${esc(t('web_send_error'))}</p>` : ''}
      </section>`;
  }

  /** Gruppe: wie der Ausgleich zustande kommt, aus Anteil, selbst Bezahltem und schon Ausgeglichenem. */
  function breakdownCard() {
    const b = data.breakdown;
    const m = (x) => money(x, data.cur);
    const rows = [[t('pay_group_share'), m(b.share)], [t('pay_group_paid'), (b.paid ? '−' : '') + m(b.paid)]];
    if (b.settled) rows.push([t('pay_group_settled'), (b.settled > 0 ? '−' : '+') + m(Math.abs(b.settled))]);
    // Schuldet die Person mehreren, geht nur ein Teil an diesen Empfänger.
    const part = b.due !== data.amount && data.to ? `<p class="sub">${esc(t('pay_group_part', m(data.amount), data.to))}</p>` : '';
    return `<div class="shrow"><h3 class="sh">${esc(t('pay_group_breakdown'))}</h3></div>
      <div class="group items${part ? ' tight' : ''}">
        ${rows.map(([k, v]) => `<div class="it"><span>${esc(k)}</span><span class="a">${esc(v)}</span></div>`).join('')}
        <div class="it sum"><span>${esc(t('pay_group_due'))}</span><span class="a">${esc(m(b.due))}</span></div>
      </div>${part}`;
  }

  /** Wie der Gesamtbetrag zustande kommt. Ab sechs Positionen zunächst eingeklappt. */
  function itemsCard() {
    const n = data.items.length;
    const collapsed = n > 5 && !view.allItems;
    const shown = collapsed ? data.items.slice(0, 4) : data.items;
    return `<div class="shrow"><h3 class="sh">${esc(t('items_breakdown'))}</h3><span>${esc(n === 1 ? t('web_items_one') : t('web_items_other', n))}</span></div>
      <div class="group items">
        ${shown.map((x) => `<div class="it"><span>${esc(x.label)}</span><span class="a">${esc(money(x.amount, data.cur))}</span></div>`).join('')}
        ${collapsed ? `<button class="it more" type="button" data-act="items">${esc(t('items_show_all', n))}${icon('expand')}</button>` : ''}
        <div class="it sum"><span>${esc(t('items_total'))}</span><span class="a">${esc(money(data.total, data.cur))}</span></div>
      </div>`;
  }

  function doorView() {
    const m = METHODS.find((x) => x[0] === view.m);
    const ok = EMAIL.test((view.email || '').trim());
    const privacy = `<a href="${links().privacy}">${esc(t('web_privacy_link'))}</a>`;
    return `<section class="door" aria-labelledby="vh">
        <div class="circle">${icon(m[2])}</div>
        <h2 id="vh" tabindex="-1">${esc(t('door_title', t(m[1])))}</h2>
        <p class="text">${esc(t('door_text'))}</p>
        <form class="field" id="signup" novalidate>
          <label for="email">${esc(t('email_label'))}</label>
          <input id="email" name="email" type="email" inputmode="email" autocomplete="email" autocapitalize="off" spellcheck="false"
            maxlength="120" value="${esc(view.email || '')}" aria-describedby="err consent"${view.error ? ' aria-invalid="true"' : ''}>
          <p class="err" id="err" role="alert">${view.error ? esc(t('web_send_error')) : ''}</p>
          <button class="btn${view.sending ? ' busy' : ''}" id="notify" type="submit"${ok && !view.sending ? '' : ' disabled'}>
            ${view.sending ? `<span class="spin" aria-hidden="true"></span>${esc(t('web_sending'))}` : esc(t('notify_me'))}</button>
          <p class="consent" id="consent">${esc(t('web_consent')).replace('{link}', privacy)}</p>
        </form>
        <button class="tbtn" type="button" data-act="back">${esc(t('other_method'))}</button>
        ${settle()}
      </section>`;
  }

  function thanksView() {
    const m = METHODS.find((x) => x[0] === view.m);
    return `<section class="door" aria-labelledby="vh">
        <div class="circle ok">${icon('check')}</div>
        <h2 id="vh" tabindex="-1">${esc(t('door_thanks'))}</h2>
        <p class="text">${esc(t('door_thanks_text', view.email, t(m[1])))}</p>
        <button class="obtn" type="button" data-act="back">${esc(t('back_to_request'))}</button>
        ${settle()}
      </section>`;
  }

  function invalidView() {
    return `<section class="door" aria-labelledby="vh">
        <div class="circle">${icon('link_off')}</div>
        <h2 id="vh" tabindex="-1">${esc(t('link_invalid'))}</h2>
        <p class="text">${esc(t('link_invalid_text'))}</p>
      </section>`;
  }

  const links = () => (lang === 'de'
    ? { home: '../', privacy: '../datenschutz/', imprint: '../impressum/' }
    : { home: '../en/', privacy: '../en/privacy/', imprint: '../en/imprint/' });

  function render(dir = 0, focus = false) {
    document.documentElement.lang = lang;
    document.title = `${t('payment_request')} · Teilbar`;
    $('#title').textContent = t('payment_request');
    const toggle = $('#lang');
    toggle.textContent = lang === 'de' ? 'EN' : 'DE';
    toggle.lang = lang === 'de' ? 'en' : 'de';
    toggle.setAttribute('aria-label', t('web_switch_lang'));
    $('#lead').innerHTML = data && view.v !== 'request'
      ? `<button class="ibtn" type="button" data-act="back" aria-label="${esc(t('action_back'))}">${icon('arrow_back')}</button>` : '';
    const body = !data ? invalidView()
      : view.v === 'door' ? doorView()
      : view.v === 'thanks' ? thanksView()
      : view.v === 'transfer' && data.bank ? transferView()
      : view.v === 'paypal' && data.paypal ? paypalView()
      : view.v === 'marked' && mark ? markedView()
      : requestView();
    $('#main').innerHTML = `<div class="view${dir > 0 ? ' fwd' : dir < 0 ? ' bwd' : ''}">${body}</div>`;
    const l = links();
    $('#foot').innerHTML = `<a href="${l.home}">${esc(t('web_about'))}</a><a href="${l.privacy}">${esc(t('web_privacy'))}</a><a href="${l.imprint}">${esc(t('web_imprint'))}</a>`;
    if (focus) {
      window.scrollTo(0, 0);
      $('#vh').focus({ preventScroll: true });
    }
  }

  function go(next, dir) {
    view = next;
    render(dir, true);
  }

  /** Neuer Eintrag im Verlauf, damit die Zurück-Taste des Browsers eine Ansicht zurückgeht. */
  function push(state) {
    depth += 1;
    history.pushState({ ...state, d: depth }, '');
  }

  function openTransfer() {
    push({ transfer: true });
    go({ v: 'transfer' }, 1);
  }

  function openPayPal() {
    push({ paypal: true });
    go({ v: 'paypal' }, 1);
  }

  // ---------- Bedienung ----------

  document.addEventListener('click', (e) => {
    const el = e.target.closest('[data-act]');
    if (!el) return;
    const act = el.dataset.act;
    if (act === 'method') {
      const m = el.dataset.m;
      track('click', { method: m });
      if (isReal(m)) return m === 'transfer' ? openTransfer() : openPayPal();
      push({ door: m });
      go({ v: 'door', m }, 1);
    } else if (act === 'transfer') {
      openTransfer();
    } else if (act === 'paypal') {
      openPayPal();
    } else if (act === 'ppopen') {
      // Der Link öffnet PayPal in einem neuen Tab oder in der App; hier ist danach die Meldung der nächste Schritt.
      setTimeout(() => {
        if (view.v !== 'paypal' || view.opened) return;
        view.opened = true;
        render();
      }, 600);
    } else if (act === 'copy') {
      copy(el);
    } else if (act === 'mark' || act === 'unmark') {
      setMark(act === 'mark' ? el.dataset.s : 'open');
    } else if (act === 'qr') {
      view.qr = !(view.qr ?? !touch);
      render();
    } else if (act === 'items') {
      view.allItems = true;
      render();
    } else if (act === 'back') {
      if (history.state && history.state.d) history.back();
      else go({ v: 'request' }, -1);
    }
  });

  /** Meldung speichern; danach die Danke-Seite oder, beim Zurücknehmen, wieder die Zahlungsanfrage. */
  async function setMark(status) {
    if (!data || !data.tk || view.saving) return;
    const before = view;
    view = { ...view, saving: true, markError: false };
    render();
    const ok = await saveMark(status);
    if (!ok) {
      view = { ...before, saving: false, markError: true };
      render();
      return;
    }
    if (status === 'open') {
      mark = null;
      go({ v: 'request' }, -1);
    } else {
      mark = { status, ts: Date.now() };
      push({ marked: true });
      go({ v: 'marked' }, 1);
    }
  }

  window.addEventListener('popstate', () => {
    const st = history.state || {};
    const d = st.d || 0;
    const dir = d >= depth ? 1 : -1;
    depth = d;
    if (st.marked && mark) go({ v: 'marked' }, dir);
    else if (st.transfer && data && data.bank) go({ v: 'transfer' }, dir);
    else if (st.paypal && data && data.paypal) go({ v: 'paypal' }, dir);
    else if (st.door && st.thanks && signedUp && signedUp.m === st.door) go({ v: 'thanks', m: st.door, email: signedUp.email }, dir);
    else if (st.door) go({ v: 'door', m: st.door }, dir);
    else go({ v: 'request' }, dir);
  });

  document.addEventListener('input', (e) => {
    if (e.target.id !== 'email') return;
    view.email = e.target.value;
    $('#notify').disabled = !EMAIL.test(view.email.trim());
    if (view.error) {
      view.error = false;
      e.target.removeAttribute('aria-invalid');
      $('#err').textContent = '';
    }
  });

  document.addEventListener('submit', async (e) => {
    e.preventDefault();
    const email = ($('#email').value || '').trim();
    if (!EMAIL.test(email) || view.sending) return;
    const m = view.m;
    view = { v: 'door', m, email, sending: true };
    render();
    const ok = await send('signups', { email, method: m, lang });
    if (view.m !== m || view.v !== 'door') return;
    if (ok) {
      signedUp = { m, email };
      if (history.state && history.state.door === m) history.replaceState({ ...history.state, thanks: true }, '');
      go({ v: 'thanks', m, email }, 1);
    } else {
      view = { v: 'door', m, email, error: true };
      render();
      $('#email').focus();
    }
  });

  $('#lang').addEventListener('click', () => {
    lang = lang === 'de' ? 'en' : 'de';
    render();
  });

  /** Zählt erst, wenn jemand die Seite sieht (Link-Vorschauen laden sie teils unsichtbar). */
  function whenVisible(fn) {
    if (document.visibilityState === 'visible') return fn();
    const once = () => {
      if (document.visibilityState !== 'visible') return;
      document.removeEventListener('visibilitychange', once);
      fn();
    };
    document.addEventListener('visibilitychange', once);
  }

  function init() {
    data = decode();
    const browser = (navigator.language || '').toLowerCase().startsWith('de') ? 'de' : 'en';
    lang = (data && data.lang) || browser;
    view = { v: 'request' };
    depth = 0;
    signedUp = null;
    if (history.state) history.replaceState(null, '');
    mark = null;
    render();
    if (data) {
      linkReady = hashLink(data.id);
      whenVisible(() => track('view'));
      // Hat die Person schon gemeldet, gleich die Danke-Seite zeigen (solange sie noch nichts angetippt hat).
      if (data.tk) loadMark().then((m) => {
        if (!m || view.v !== 'request' || view.saving) return;
        mark = m;
        go({ v: 'marked' }, 0);
      });
    }
  }

  window.addEventListener('hashchange', init);
  if (!cfg.projectId) console.info('[Teilbar] Kein Firebase-Projekt in config.js: Testmodus.');
  init();
})();
