# 03 Vacuity demo

Shows why assumptions must be audited.

- DUT: `bad_counter` increments on `en` and can reach 7.
- Bad assumption: `assume (!en)` (environment can never increment the counter).
- `prove_vacuous_demo`: assertion `count != 7` passes, but only because the assumption blocks all increments (vacuous/overconstrained).
- `cover_blocked_demo`: cover `count == 6` fails because the assumption makes it unreachable.

Lesson: a passing proof can be meaningless under bad assumptions. Always review assumptions and require meaningful covers.

Run explicitly:

```bash
make formal EXAMPLE=03_vacuity_demo TASK=prove_vacuous_demo
make formal EXAMPLE=03_vacuity_demo TASK=cover_blocked_demo
```
