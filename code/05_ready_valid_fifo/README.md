# 05 Ready/valid FIFO

Synchronous FIFO with ready/valid handshakes on both sides.

- Harness: `formal/ready_valid_fifo_props.sv`
- Tasks: `bmc` (smtbmc z3), `prove` (abc pdr), `cover` (smtbmc z3) - all pass
- Proof configuration: `DEPTH=2` in the harness (the RTL default is `DEPTH=4`).
  Deeper FIFOs are much harder for the SMT solver because the DUT memory and the
  reference queue must be related across all interleavings.

What is checked:
- `in_ready` iff the reference queue has space; `out_valid` iff it is non-empty.
- No push when full, no pop when empty.
- `out_data` equals the head of the reference queue (FIFO order).
- Covers witness fill, drain, simultaneous push/pop and backpressure.

The reference queue is a shift register of scalar slots (constant indices only);
a memory with symbolic indices made the same proof dramatically slower.
