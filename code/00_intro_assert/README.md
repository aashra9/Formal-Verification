# 00 Intro assert

Minimal smoke test for the tool flow.

- DUT: a register that loads `in_data` when `load` is high.
- Properties: a load captures `in_data`; otherwise `q` holds.
- Tasks: `bmc`, `prove`, `cover` (all pass).
