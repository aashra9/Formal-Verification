# 06 req/gnt/ack arbiter

Fixed-priority 2-client arbiter: `req0` has priority over `req1`; a grant is
held until `ack`.

- Harness: `formal/req_ack_arbiter_props.sv`
- Tasks: `bmc` (smtbmc z3), `prove` (abc pdr), `cover` (smtbmc z3) - all pass

Environment contract (assumptions):
- `ack` only completes an outstanding grant.
- A granted client holds its request until completion.

What is checked:
- Mutual exclusion: never `gnt0 && gnt1`.
- Legitimacy: `gnt0 -> req0`, `gnt1 -> req1`; no spurious grants.
- `busy` matches an outstanding grant.
- Grants are stable until `ack`; `ack` clears the grant.
- Fixed priority: an idle arbiter grants `req0` first.

Covers witness single grants, contention, back-to-back grants and a held grant.

Limitation: fixed priority is safe but not fair; client 1 can starve. No
liveness/fairness property is checked.
