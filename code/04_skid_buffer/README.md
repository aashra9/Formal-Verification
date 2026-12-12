# 04 Skid buffer

Ready/valid skid buffer: a 1-entry overflow register that lets the upstream
producer finish a transfer even when the downstream consumer stalls.

- Harness: `formal/skid_buffer_props.sv`
- Tasks: `bmc`, `cover` (both pass)

What is checked:
- A 2-entry shadow queue (output + skid slot) matches the DUT's handshake
  flags: `in_ready` iff space, `out_valid` iff data.
- The head of the shadow queue equals `out_data` (no loss, no duplication, order).
- Output payload is stable while stalled (`out_valid && !out_ready`).

Covers witness pass-through, stall-then-release, back-to-back transfers and a
full buffer.

`prove` is intentionally not included: the shadow-queue correspondence is true
on reachable states but not 1-inductive (see the notes on induction strengthening).
