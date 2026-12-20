/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.DiracMatrices
public import KarplusKroll.DiracMoment
public import KarplusKroll.MirrorIId
public import KarplusKroll.PositionIId
public import KarplusKroll.PositionSpace
public import KarplusKroll.Prefactor
public import KarplusKroll.PrefactorIId
public import KarplusKroll.Subtraction

/-!
# The certified theorems, re-exported for `lake comparator`

`lake comparator` compares the theorems named in `comparator.json` between this module's
environment and the one of `ChallengeKarplusKroll.lean`. These imports are the modules that own the
certified statements; nothing is proved here, and no library imports this module. See
`COMPARATOR.md`.
-/
