/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.IIcLastIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The last but one integral of diagram IIc

## Main statements

* `KarplusKroll.integral_phiIIc`: the integral over the second of the last two variables gives
  `lastIIc`.
-/

public section

open Set Filter Topology MeasureTheory Real

namespace KarplusKroll

/-- `∫ (1-u)/u` over `(a, 1)`. -/
@[expose] noncomputable def uInt1 (a : ℝ) : ℝ := -log a - (1 - a)
/-- `∫ (1-u)²/u` over `(a, 1)`. -/
@[expose] noncomputable def uInt2 (a : ℝ) : ℝ := -log a - 2 * (1 - a) + (1 - a ^ 2) / 2
/-- `∫ (1-u)(u-a)/u²` over `(a, 1)`. -/
@[expose] noncomputable def uInt3 (a : ℝ) : ℝ := -(1 + a) * log a - 2 * (1 - a)
/-- `∫ (1-u)(u-a)/u` over `(a, 1)`. -/
@[expose] noncomputable def uInt4 (a : ℝ) : ℝ := a * log a + (1 - a) * (1 + a) / 2
/-- `∫ (u-a)(-2+4u-u²)/u²` over `(a, 1)`. -/
@[expose] noncomputable def uInt5 (a : ℝ) : ℝ :=
  (2 + 4 * a) * log a + (1 - a) * (11 + a) / 2

/-- The integrand of diagram IIc after all integrals but two, except for the term with `k²`. -/
@[expose] noncomputable def phiR (a Y : ℝ) : ℝ :=
  Y / (1 - (1 - a) * Y) * (-uInt1 a - uInt3 a / (1 - a) - uInt4 a / (1 - a))
    + uInt2 a / (1 - (1 - a) * Y) * (Y - (1 - a) * Y * (2 - Y) / 2 - a * (1 - Y) * Y)
    - (1 - Y) * Y * uInt5 a / (1 - (1 - a) * Y) ^ 2
    + (log (1 - a * Y) - log (1 - Y)) * ((uInt1 a + uInt4 a * (1 - Y) / (1 - a))
        / ((1 - a) * (1 - (1 - a) * Y)) + (1 - Y) * uInt5 a / ((1 - a) * (1 - (1 - a) * Y) ^ 2))

/-- The same for the term with `k²`. -/
@[expose] noncomputable def phiD (a Y : ℝ) : ℝ :=
  -a * Y * (1 - a * Y) * uInt3 a / ((1 - a) * (1 - (1 - a) * Y))
    - a * (1 - a) ^ 3 * Y ^ 3 / (2 * (1 - a * Y) * (1 - (1 - a) * Y))

variable {a : ℝ}

/-- A primitive of `(1-a) (log (1-aY) - log (1-Y)) / (1-(1-a)Y)`. -/
private noncomputable def primH (a Y : ℝ) : ℝ :=
  (log (1 - Y) - log (1 - a * Y)) * (log (1 - (1 - a) * Y) - log a)
    + li2 ((2 * a - 1) / a * ((1 - Y) / (1 - a * Y))) - li2 (a * ((1 - Y) / (1 - a * Y)))

private lemma alg_primH {a Y A B C D p q r s l : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hD : D ≠ 0) (eA : 1 - a = A) (eB : 1 - Y = B) (eC : 1 - a * Y = C) :
    (-1 / B - -a / C) * (s - l) + (r - q) * (-A / D)
      + -(p + s - (l + q)) * (-A / C ^ 2) / (B / C) - -(p - q) * (-A / C ^ 2) / (B / C)
      = A * (q - r) / D := by
  have e1 : -(p + s - (l + q)) * (-A / C ^ 2) / (B / C) = (p + s - (l + q)) * A / (B * C) := by
    field_simp
  have e2 : -(p - q) * (-A / C ^ 2) / (B / C) = (p - q) * A / (B * C) := by field_simp
  have e3 : -1 / B - -a / C = -A / (B * C) := by
    rw [div_sub_div _ _ hB hC]; congr 1; rw [← eA, ← eB, ← eC]; ring
  rw [e1, e2, e3]
  field_simp
  ring

private lemma hasDerivAt_primH (h : a ∈ Ioo (0:ℝ) 1) (h2 : a ≠ 1 / 2) {Y : ℝ}
    (hY : Y ∈ Ioo (0:ℝ) 1) : HasDerivAt (primH a)
      ((1 - a) * (log (1 - a * Y) - log (1 - Y)) / (1 - (1 - a) * Y)) Y := by
  have h0 := h.1
  have h1 : 0 < 1 - a := by linarith [h.2]
  have h3 : 2 * a - 1 ≠ 0 := fun h => h2 (by linarith)
  have y1 : 0 < 1 - Y := by linarith [hY.2]
  have y2 : 0 < 1 - a * Y := by nlinarith [hY.1, hY.2]
  have y3 : 0 < 1 - (1 - a) * Y := by nlinarith [hY.1, hY.2]
  have hid := hasDerivAt_id Y
  have l1 : HasDerivAt (fun Y : ℝ => log (1 - Y)) (-1 / (1 - Y)) Y := (hid.const_sub 1).log y1.ne'
  have l2 : HasDerivAt (fun Y : ℝ => log (1 - a * Y)) (-a / (1 - a * Y)) Y :=
    ((hid.const_mul a).const_sub 1).log y2.ne' |>.congr_deriv (by simp)
  have l3 : HasDerivAt (fun Y : ℝ => log (1 - (1 - a) * Y)) (-(1 - a) / (1 - (1 - a) * Y)) Y :=
    ((hid.const_mul (1 - a)).const_sub 1).log y3.ne' |>.congr_deriv (by simp)
  have hW : HasDerivAt (fun Y : ℝ => (1 - Y) / (1 - a * Y)) (-(1 - a) / (1 - a * Y) ^ 2) Y :=
    ((hid.const_sub 1).div ((hid.const_mul a).const_sub 1) y2.ne').congr_deriv (by
      simp only [id]; ring)
  have hWp : 0 < (1 - Y) / (1 - a * Y) := by positivity
  have e1 : 1 - a * ((1 - Y) / (1 - a * Y)) = (1 - a) / (1 - a * Y) := by field_simp; ring
  have e2 : 1 - (2 * a - 1) / a * ((1 - Y) / (1 - a * Y))
      = (1 - a) * (1 - (1 - a) * Y) / (a * (1 - a * Y)) := by field_simp; ring
  have g1 : a * ((1 - Y) / (1 - a * Y)) < 1 := by
    have : 0 < (1 - a) / (1 - a * Y) := by positivity
    linarith
  have g2 : (2 * a - 1) / a * ((1 - Y) / (1 - a * Y)) < 1 := by
    have : 0 < (1 - a) * (1 - (1 - a) * Y) / (a * (1 - a * Y)) := by positivity
    linarith
  have d1 := HasDerivAt.comp Y (h₂ := li2) (h := fun Y : ℝ => a * ((1 - Y) / (1 - a * Y)))
    (hasDerivAt_li2 g1 (mul_ne_zero h0.ne' hWp.ne')) (hW.const_mul a)
  have d2 := HasDerivAt.comp Y (h₂ := li2)
    (h := fun Y : ℝ => (2 * a - 1) / a * ((1 - Y) / (1 - a * Y)))
    (hasDerivAt_li2 g2 (mul_ne_zero (div_ne_zero h3 h0.ne') hWp.ne'))
    (hW.const_mul ((2 * a - 1) / a))
  refine ((((l1.sub l2).mul (l3.sub_const (log a))).add d2).sub d1).congr_deriv ?_
  have e3 : ∀ L k w W : ℝ, k ≠ 0 → -L / (k * W) * (k * w) = -L * w / W := fun L k w W hk => by
    rw [div_mul_eq_mul_div, mul_left_comm, mul_div_mul_left _ _ hk]
  rw [e3 _ _ _ _ (div_ne_zero h3 h0.ne'), e3 _ _ _ _ h0.ne', e1, e2, log_div h1.ne' y2.ne', log_div (by positivity) (by positivity),
    log_mul h1.ne' y3.ne', log_mul h0.ne' y2.ne']
  generalize log (1 - a) = p
  simp only [Pi.sub_apply]
  generalize log (1 - a * Y) = q
  generalize log (1 - Y) = r
  generalize log (1 - (1 - a) * Y) = s
  generalize log a = l
  exact alg_primH h1.ne' y1.ne' y2.ne' y3.ne' rfl rfl rfl

/-- A primitive of `phiR a + phiD a`. -/
private noncomputable def primPhi (a Y : ℝ) : ℝ :=
  uInt1 a * (Y / (1 - a) + log (1 - (1 - a) * Y) / (1 - a) ^ 2)
    - uInt2 a * ((1 + a) / (4 * (1 - a)) * Y ^ 2 + (1 + a) / (2 * (1 - a) ^ 2) * Y
      + (1 + a) / (2 * (1 - a) ^ 3) * log (1 - (1 - a) * Y))
    + (uInt3 a + uInt4 a) * (Y / (1 - a) ^ 2 + log (1 - (1 - a) * Y) / (1 - a) ^ 3)
    + uInt5 a * (a / (1 - a) ^ 2 * (Y / (1 - (1 - a) * Y)) + Y / (1 - a) ^ 2
      + (1 + a) / (1 - a) ^ 3 * log (1 - (1 - a) * Y))
    + uInt3 a * (-a ^ 2 * Y ^ 2 / (2 * (1 - a) ^ 2)
      - a * (2 * a - 1) / (1 - a) ^ 4 * log (1 - (1 - a) * Y) + (a - 2 * a ^ 2) / (1 - a) ^ 3 * Y)
    - (1 - a) ^ 2 * Y ^ 2 / 4 - a / (2 * (2 * a - 1)) * log (1 - (1 - a) * Y)
    - (1 - a) / (2 * a) * Y + (1 - a) ^ 3 / (2 * a ^ 2 * (2 * a - 1)) * log (1 - a * Y)
    + uInt4 a / (1 - a) ^ 3 * (-(1 - a * Y) / a * log (1 - a * Y) + (1 - Y) * log (1 - Y))
    + (uInt1 a / (1 - a) - a * uInt4 a / (1 - a) ^ 3 + uInt5 a / (1 - a) ^ 2) / (1 - a) * primH a Y
    + uInt5 a / (1 - a) ^ 2 * ((1 - Y) * (log (1 - a * Y) - log (1 - Y)) / (1 - (1 - a) * Y)
      - (1 - a) / (2 * a - 1) * (log (1 - (1 - a) * Y) - log (1 - a * Y)))

set_option maxRecDepth 4000 in
private lemma hasDerivAt_primPhi (h : a ∈ Ioo (0:ℝ) 1) (h2 : a ≠ 1 / 2) {Y : ℝ}
    (hY : Y ∈ Ioo (0:ℝ) 1) : HasDerivAt (primPhi a) (phiR a Y + phiD a Y) Y := by
  have h0 := h.1
  have h1 : 0 < 1 - a := by linarith [h.2]
  have h3 : 2 * a - 1 ≠ 0 := fun h => h2 (by linarith)
  have y1 : 0 < 1 - Y := by linarith [hY.2]
  have y2 : 0 < 1 - a * Y := by nlinarith [hY.1, hY.2]
  have y3 : 0 < 1 - (1 - a) * Y := by nlinarith [hY.1, hY.2]
  have n1 := h1.ne'; have n2 := y1.ne'; have n3 := y2.ne'; have n4 := y3.ne'; have n5 := h0.ne'
  have hid : HasDerivAt (fun Y : ℝ => Y) 1 Y := hasDerivAt_id Y
  have hsq : HasDerivAt (fun Y : ℝ => Y ^ 2) (2 * Y) Y := by
    simpa using hasDerivAt_pow 2 Y
  have l1 : HasDerivAt (fun Y : ℝ => log (1 - Y)) (-1 / (1 - Y)) Y := (hid.const_sub 1).log n2
  have l2 : HasDerivAt (fun Y : ℝ => log (1 - a * Y)) (-a / (1 - a * Y)) Y :=
    ((hid.const_mul a).const_sub 1).log n3 |>.congr_deriv (by simp)
  have l3 : HasDerivAt (fun Y : ℝ => log (1 - (1 - a) * Y)) (-(1 - a) / (1 - (1 - a) * Y)) Y :=
    ((hid.const_mul (1 - a)).const_sub 1).log n4 |>.congr_deriv (by simp)
  have hG := (hid.const_mul (1 - a)).const_sub 1
  have hH := hasDerivAt_primH h h2 hY
  have t1 := ((hid.div_const (1 - a)).add (l3.div_const ((1 - a) ^ 2))).const_mul (uInt1 a)
  have t2 := (((hsq.const_mul ((1 + a) / (4 * (1 - a)))).add
    (hid.const_mul ((1 + a) / (2 * (1 - a) ^ 2)))).add
      (l3.const_mul ((1 + a) / (2 * (1 - a) ^ 3)))).const_mul (uInt2 a)
  have t3 := ((hid.div_const ((1 - a) ^ 2)).add (l3.div_const ((1 - a) ^ 3))).const_mul
    (uInt3 a + uInt4 a)
  have t4 := ((((hid.div hG n4).const_mul (a / (1 - a) ^ 2)).add
    (hid.div_const ((1 - a) ^ 2))).add (l3.const_mul ((1 + a) / (1 - a) ^ 3))).const_mul (uInt5 a)
  have t5 := ((((hsq.const_mul (-a ^ 2)).div_const (2 * (1 - a) ^ 2)).sub
    (l3.const_mul (a * (2 * a - 1) / (1 - a) ^ 4))).add
      (hid.const_mul ((a - 2 * a ^ 2) / (1 - a) ^ 3))).const_mul (uInt3 a)
  have t6 := (hsq.const_mul ((1 - a) ^ 2)).div_const 4
  have t7 := l3.const_mul (a / (2 * (2 * a - 1)))
  have t8 := hid.const_mul ((1 - a) / (2 * a))
  have t9 := l2.const_mul ((1 - a) ^ 3 / (2 * a ^ 2 * (2 * a - 1)))
  have t10 := (((((hid.const_mul a).const_sub 1).neg.div_const a).mul l2).add
    ((hid.const_sub 1).mul l1)).const_mul (uInt4 a / (1 - a) ^ 3)
  have t11 := hH.const_mul ((uInt1 a / (1 - a) - a * uInt4 a / (1 - a) ^ 3
    + uInt5 a / (1 - a) ^ 2) / (1 - a))
  have t12 := ((((hid.const_sub 1).mul (l2.sub l1)).div hG n4).sub
    ((l3.sub l2).const_mul ((1 - a) / (2 * a - 1)))).const_mul (uInt5 a / (1 - a) ^ 2)
  refine (((((((((((t1.sub t2).add t3).add t4).add t5).sub t6).sub t7).sub t8).add t9).add t10).add
    t11).add t12).congr_deriv ?_
  simp only [phiR, phiD, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
  generalize uInt1 a = c₁
  generalize uInt2 a = c₂
  generalize uInt3 a = c₃
  generalize uInt4 a = c₄
  generalize uInt5 a = c₅
  generalize log (1 - a * Y) = q
  generalize log (1 - Y) = r
  generalize hE : 2 * a - 1 = E at h3 ⊢
  generalize hC : 1 - a * Y = C at n3 ⊢
  generalize hA : 1 - a = A at n1 n4 ⊢
  generalize hD : 1 - A * Y = D at n4 ⊢
  generalize hB : 1 - Y = B at n2 ⊢
  clear * - n1 n2 n3 n4 n5 h3 hE hC hA hD hB
  field_simp
  subst hE hC hD hB hA
  ring

private lemma tendsto_primPhi_zero (h : a ∈ Ioo (0:ℝ) 1) : Tendsto (primPhi a) (𝓝[>] 0)
    (𝓝 (-(uInt1 a / (1 - a) - a * uInt4 a / (1 - a) ^ 3 + uInt5 a / (1 - a) ^ 2) / (1 - a)
      * dilogH a)) := by
  have hc : ContinuousAt (primPhi a) 0 := by
    have hq : (2 * a - 1) / a < 1 := by rw [div_lt_one h.1]; linarith [h.2]
    have c1 : ContinuousAt (fun Y : ℝ => (1 - Y) / (1 - a * Y)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have c2 : ContinuousAt (fun Y : ℝ => li2 ((2 * a - 1) / a * ((1 - Y) / (1 - a * Y)))) 0 :=
      ContinuousAt.comp (g := li2) (by simpa using continuousAt_li2 hq.le) (c1.const_mul _)
    have c3 : ContinuousAt (fun Y : ℝ => li2 (a * ((1 - Y) / (1 - a * Y)))) 0 :=
      ContinuousAt.comp (g := li2) (by simpa using continuousAt_li2 h.2.le) (c1.const_mul _)
    have l1 : ContinuousAt (fun Y : ℝ => log (1 - Y)) 0 := ContinuousAt.log (by fun_prop) (by simp)
    have l2 : ContinuousAt (fun Y : ℝ => log (1 - a * Y)) 0 :=
      ContinuousAt.log (by fun_prop) (by simp)
    have l3 : ContinuousAt (fun Y : ℝ => log (1 - (1 - a) * Y)) 0 :=
      ContinuousAt.log (by fun_prop) (by simp)
    have hH : ContinuousAt (primH a) 0 := by unfold primH; fun_prop
    unfold primPhi
    fun_prop (disch := simp)
  have e : primPhi a 0 = -(uInt1 a / (1 - a) - a * uInt4 a / (1 - a) ^ 3 + uInt5 a / (1 - a) ^ 2)
      / (1 - a) * dilogH a := by
    simp only [primPhi, primH, dilogH, mul_zero, sub_zero, log_one, div_one, mul_one, zero_div]
    ring
  rw [← e]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_primPhi_one (h : a ∈ Ioo (0:ℝ) 1) (h2 : a ≠ 1 / 2) :
    Tendsto (primPhi a) (𝓝[<] 1) (𝓝 (lastIIc a
      - (uInt1 a / (1 - a) - a * uInt4 a / (1 - a) ^ 3 + uInt5 a / (1 - a) ^ 2) / (1 - a)
        * dilogH a)) := by
  have h0 := h.1
  have h1 : 0 < 1 - a := by linarith [h.2]
  have n1 := h1.ne'; have n5 := h0.ne'
  have h3 : 2 * a - 1 ≠ 0 := fun h => h2 (by linarith)
  have e1 : 1 - (1 - a) * 1 = a := by ring
  have e2 : 1 - a * 1 = 1 - a := by ring
  have l2 : ContinuousAt (fun Y : ℝ => log (1 - a * Y)) 1 :=
    ContinuousAt.log (by fun_prop) (by simpa using n1)
  have l3 : ContinuousAt (fun Y : ℝ => log (1 - (1 - a) * Y)) 1 :=
    ContinuousAt.log (by fun_prop) (by simpa using n5)
  -- the terms with `log (1 - Y)`
  have k1 : Tendsto (fun Y : ℝ => (1 - Y) * log (1 - Y)) (𝓝[<] 1) (𝓝 0) := by
    have : ContinuousAt (fun Y : ℝ => (1 - Y) * log (1 - Y)) 1 :=
      (Real.continuous_mul_log.comp (by fun_prop : Continuous fun Y : ℝ => 1 - Y)).continuousAt
    simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have k2 : Tendsto (fun Y : ℝ => log (1 - Y) * (log (1 - (1 - a) * Y) - log a)) (𝓝[<] 1)
      (𝓝 0) := by
    refine tendsto_nhdsLT_one_of_comp ?_
    have hd : DifferentiableAt ℝ (fun x : ℝ => log (1 - (1 - a) * (1 - x)) - log a) 0 := by
      refine DifferentiableAt.sub_const (DifferentiableAt.log (by fun_prop) ?_) _
      simpa using n5
    refine (tendsto_log_mul_zero hd (by simp)).congr fun x => ?_
    simp only [sub_sub_cancel]
  have c1 : ContinuousAt (fun Y : ℝ => (1 - Y) / (1 - a * Y)) 1 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using n1)
  have c2 : ContinuousAt (fun Y : ℝ => li2 ((2 * a - 1) / a * ((1 - Y) / (1 - a * Y)))) 1 :=
    ContinuousAt.comp (g := li2) (by simpa using continuousAt_li2 zero_le_one) (c1.const_mul _)
  have c3 : ContinuousAt (fun Y : ℝ => li2 (a * ((1 - Y) / (1 - a * Y)))) 1 :=
    ContinuousAt.comp (g := li2) (by simpa using continuousAt_li2 zero_le_one) (c1.const_mul _)
  -- everything else is continuous
  set r : ℝ → ℝ := fun Y =>
    uInt1 a * (Y / (1 - a) + log (1 - (1 - a) * Y) / (1 - a) ^ 2)
    - uInt2 a * ((1 + a) / (4 * (1 - a)) * Y ^ 2 + (1 + a) / (2 * (1 - a) ^ 2) * Y
      + (1 + a) / (2 * (1 - a) ^ 3) * log (1 - (1 - a) * Y))
    + (uInt3 a + uInt4 a) * (Y / (1 - a) ^ 2 + log (1 - (1 - a) * Y) / (1 - a) ^ 3)
    + uInt5 a * (a / (1 - a) ^ 2 * (Y / (1 - (1 - a) * Y)) + Y / (1 - a) ^ 2
      + (1 + a) / (1 - a) ^ 3 * log (1 - (1 - a) * Y))
    + uInt3 a * (-a ^ 2 * Y ^ 2 / (2 * (1 - a) ^ 2)
      - a * (2 * a - 1) / (1 - a) ^ 4 * log (1 - (1 - a) * Y) + (a - 2 * a ^ 2) / (1 - a) ^ 3 * Y)
    - (1 - a) ^ 2 * Y ^ 2 / 4 - a / (2 * (2 * a - 1)) * log (1 - (1 - a) * Y)
    - (1 - a) / (2 * a) * Y + (1 - a) ^ 3 / (2 * a ^ 2 * (2 * a - 1)) * log (1 - a * Y)
    + uInt4 a / (1 - a) ^ 3 * (-(1 - a * Y) / a * log (1 - a * Y))
    + (uInt1 a / (1 - a) - a * uInt4 a / (1 - a) ^ 3 + uInt5 a / (1 - a) ^ 2) / (1 - a)
      * (-log (1 - a * Y) * (log (1 - (1 - a) * Y) - log a)
        + li2 ((2 * a - 1) / a * ((1 - Y) / (1 - a * Y))) - li2 (a * ((1 - Y) / (1 - a * Y))))
    + uInt5 a / (1 - a) ^ 2 * ((1 - Y) * log (1 - a * Y) / (1 - (1 - a) * Y)
      - (1 - a) / (2 * a - 1) * (log (1 - (1 - a) * Y) - log (1 - a * Y)))
  have hr : ContinuousAt r 1 := by
    simp only [r]
    fun_prop (disch := simp [n1, n5])
  have hi : ContinuousAt (fun Y : ℝ => (1 - (1 - a) * Y)⁻¹) 1 :=
    ContinuousAt.inv₀ (by fun_prop) (by simpa using n5)
  have hlim := ((hr.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))).add
    ((k1.const_mul (uInt4 a / (1 - a) ^ 3)).add (k2.const_mul ((uInt1 a / (1 - a)
      - a * uInt4 a / (1 - a) ^ 3 + uInt5 a / (1 - a) ^ 2) / (1 - a))))).sub
    ((k1.mul (hi.tendsto.mono_left nhdsWithin_le_nhds)).const_mul (uInt5 a / (1 - a) ^ 2))
  have e : r 1 + (uInt4 a / (1 - a) ^ 3 * 0 + (uInt1 a / (1 - a)
      - a * uInt4 a / (1 - a) ^ 3 + uInt5 a / (1 - a) ^ 2) / (1 - a) * 0)
      - uInt5 a / (1 - a) ^ 2 * (0 * (1 - (1 - a) * 1)⁻¹) = lastIIc a
      - (uInt1 a / (1 - a) - a * uInt4 a / (1 - a) ^ 3 + uInt5 a / (1 - a) ^ 2) / (1 - a)
        * dilogH a := by
    simp only [r, e1, e2, sub_self, zero_div, mul_zero, zero_mul, li2_zero, lastIIc, uInt1, uInt2,
      uInt3, uInt4, uInt5]
    generalize dilogH a = H
    generalize log (1 - a) = q
    generalize log a = l
    generalize hE : 2 * a - 1 = E at h3 ⊢
    generalize hA : 1 - a = A at n1 ⊢
    clear * - n1 n5 h3 hE hA
    field_simp
    subst hE hA
    ring
  rw [e] at hlim
  refine hlim.congr fun Y => ?_
  simp only [r, primPhi, primH]
  ring

/-- **The last but one integral of diagram IIc.** -/
theorem integral_phiIIc (h : a ∈ Ioo (0:ℝ) 1) (h2 : a ≠ 1 / 2)
    (hi : IntervalIntegrable (fun Y => phiR a Y + phiD a Y) volume 0 1) :
    ∫ Y in (0:ℝ)..1, (phiR a Y + phiD a Y) = lastIIc a := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun Y hY => hasDerivAt_primPhi h h2 hY) hi (tendsto_primPhi_zero h)
    (tendsto_primPhi_one h h2)]
  ring

end KarplusKroll
