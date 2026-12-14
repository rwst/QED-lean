/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.ClosedDisc
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Conj
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Continuity
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Polylogarithms of a real argument

The polylogarithms of TauCeti for a real argument `x ≤ 1`, as real functions.

## Main statements

* `Real.hasDerivAt_li2`, `Real.hasDerivAt_li3`: the derivatives for `x < 1`, `x ≠ 0`.
* `Real.continuousAt_li2`, `Real.continuousAt_li3`: continuity for `x ≤ 1`.
* `Real.li2_one`, `Real.li2_neg_one`, `Real.li3_neg_one`: special values.
-/

public section

open TauCeti.Polylog Complex

namespace Real

/-- The dilogarithm of a real number. -/
@[expose] noncomputable def li2 (x : ℝ) : ℝ := (polylog 2 x).re

/-- The trilogarithm of a real number. -/
@[expose] noncomputable def li3 (x : ℝ) : ℝ := (polylog 3 x).re

@[simp] lemma li2_zero : li2 0 = 0 := by simp [li2]
@[simp] lemma li3_zero : li3 0 = 0 := by simp [li3]

private lemma slit {x : ℝ} (hx : x < 1) : 1 - (x : ℂ) ∈ Complex.slitPlane :=
  Or.inl (by simpa using hx)

lemma hasDerivAt_li2 {x : ℝ} (hx : x < 1) (h0 : x ≠ 0) :
    HasDerivAt li2 (-log (1 - x) / x) x := by
  have h := (hasDerivAt_polylog 2 (slit hx) (ofReal_ne_zero.2 h0)).real_of_complex
  have e : (polylog (2 - 1) (x : ℂ) / x).re = -log (1 - x) / x := by
    rw [show (2 - 1 : ℤ) = 1 by norm_num, polylog_one, ← ofReal_one, ← ofReal_sub,
      ← ofReal_log (by linarith), ← ofReal_neg, ← ofReal_div, ofReal_re]
  rwa [e] at h

lemma hasDerivAt_li3 {x : ℝ} (hx : x < 1) (h0 : x ≠ 0) : HasDerivAt li3 (li2 x / x) x := by
  have h := (hasDerivAt_polylog 3 (slit hx) (ofReal_ne_zero.2 h0)).real_of_complex
  have e : (polylog (3 - 1) (x : ℂ) / x).re = li2 x / x := by
    rw [show (3 - 1 : ℤ) = 2 by norm_num, li2, div_ofReal_re]
  rwa [e] at h

lemma continuousAt_li2 {x : ℝ} (hx : x ≤ 1) : ContinuousAt li2 x :=
  continuous_re.continuousAt.comp ((continuousAt_polylog (n := 2) (z := x) (Or.inr le_rfl)
    (Or.inr (Or.inr (by simpa using hx)))).comp continuous_ofReal.continuousAt)

lemma continuousAt_li3 {x : ℝ} (hx : x ≤ 1) : ContinuousAt li3 x :=
  continuous_re.continuousAt.comp ((continuousAt_polylog (n := 3) (z := x) (Or.inr (by norm_num))
    (Or.inr (Or.inr (by simpa using hx)))).comp continuous_ofReal.continuousAt)

lemma li2_one : li2 1 = π ^ 2 / 6 := by
  rw [li2, ofReal_one, polylog_two_one]; norm_cast

lemma li2_neg_one : li2 (-1) = -(π ^ 2 / 12) := by
  rw [li2, ofReal_neg, ofReal_one, polylog_two_neg_one]; norm_cast

/-- `Li₃(1) = ζ(3)`. -/
lemma li3_one : li3 1 = (riemannZeta 3).re := by
  rw [li3, ofReal_one, polylog_one_eq_riemannZeta (by norm_num)]; norm_num

lemma li3_neg_one : li3 (-1) = -(3 / 4) * li3 1 := by
  rw [li3_one, li3, ofReal_neg, ofReal_one, polylog_neg_one_eq_mul_riemannZeta (by norm_num)]
  have e : ((2:ℂ) ^ (1 - 3 : ℤ) - 1) = ((-(3 / 4) : ℝ) : ℂ) := by
    rw [show (1 - 3 : ℤ) = -2 by norm_num]; push_cast; norm_num
  rw [e, re_ofReal_mul]; norm_num

end Real
