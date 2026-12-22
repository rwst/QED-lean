/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.ForMathlib.Analysis.SpecialFunctions.RealPolylog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.ExtendFrom

/-!
# Integrals of products of two logarithms

Classical integrals over `(0, 1)` with the values `ζ(3)` and `π² log 2`.

## Main statements

* `Real.li2_add_li2_one_sub`: Euler's reflection formula for `Li₂`.
* `Real.integral_log_sq_div_one_sub`: `∫ log² x / (1 - x) = 2 Li₃(1)`.
* `Real.integral_log_mul_log_div_one_sub`: `∫ log x log (1 - x) / (1 - x) = Li₃(1)`.
* `Real.integral_log_one_add_sq_sub_div`: `∫ (log² (1 + x) - log² (1 - x)) / x = -(7/4) Li₃(1)`.
* `Real.integral_log_sq_sub_log_sq_div`:
  `∫ (log² x - log² (1 - x)) / (2x - 1) = -(7/4) Li₃(1) - (π²/2) log 2`.
-/

public section

open Set Filter Topology MeasureTheory intervalIntegral

namespace Real

/-- A nonnegative function with a primitive that has limits at the end points. -/
private lemma ftc {f F : ℝ → ℝ} {A B : ℝ} (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (f x) x)
    (hf : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ f x) (hA : Tendsto F (𝓝[>] 0) (𝓝 A))
    (hB : Tendsto F (𝓝[<] 1) (𝓝 B)) :
    IntervalIntegrable f volume 0 1 ∧ ∫ x in (0:ℝ)..1, f x = B - A := by
  have hi : IntervalIntegrable f volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hc : ContinuousOn F (Ioo 0 1) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
    have hE := continuousOn_Icc_extendFrom_Ioo hc hA hB
    refine integrableOn_deriv_of_nonneg hE (fun x hx => ?_) hf
    refine (hd x hx).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact extendFrom_extends hc y hy
  exact ⟨hi, integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd hi hA hB⟩

/-! ## Limits -/

/-- `log x · g x → 0` at `0` if `g` is differentiable with `g 0 = 0`. -/
lemma tendsto_log_mul_zero {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) (h0 : g 0 = 0) :
    Tendsto (fun x => log x * g x) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x => x * log x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hg.hasDerivAt).mono_left
    (nhdsGT_le_nhdsNE (0:ℝ))
  have h3 := h1.mul h2
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have : x ≠ 0 := ne_of_gt hx
  simp only [slope_def_field, h0, sub_zero]; field_simp

/-- `log² x · g x → 0` at `0` if `g` is differentiable with `g 0 = 0`. -/
lemma tendsto_log_sq_mul_zero {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) (h0 : g 0 = 0) :
    Tendsto (fun x => log x ^ 2 * g x) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x => x * log x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h := (((continuous_mul_log.comp continuous_sqrt).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).pow 2 |>.const_mul 4
    simp only [Function.comp_apply, sqrt_zero, zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : (0:ℝ) < x := hx
    rw [mul_pow, sq_sqrt hx.le, log_sqrt hx.le]; ring
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hg.hasDerivAt).mono_left
    (nhdsGT_le_nhdsNE (0:ℝ))
  have h3 := h1.mul h2
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have : x ≠ 0 := ne_of_gt hx
  simp only [slope_def_field, h0, sub_zero]; field_simp

/-- Reflection of a limit at `1`. -/
lemma tendsto_nhdsLT_one_of_comp {f : ℝ → ℝ} {l : Filter ℝ}
    (h : Tendsto (fun x => f (1 - x)) (𝓝[>] 0) l) : Tendsto f (𝓝[<] 1) l := by
  have h1 : Tendsto (fun x : ℝ => 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => 1 - x) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have : x < 1 := hx
      simpa using this
  simpa [Function.comp_def] using h.comp h1

private lemma right {f : ℝ → ℝ} {c : ℝ} (hf : ContinuousAt f c) :
    Tendsto f (𝓝[>] c) (𝓝 (f c)) := hf.tendsto.mono_left nhdsWithin_le_nhds

private lemma left {f : ℝ → ℝ} {c : ℝ} (hf : ContinuousAt f c) :
    Tendsto f (𝓝[<] c) (𝓝 (f c)) := hf.tendsto.mono_left nhdsWithin_le_nhds

private lemma dlog : DifferentiableAt ℝ (fun x : ℝ => log (1 - x)) 0 :=
  ((differentiableAt_const _).sub differentiableAt_id).log (by norm_num)

private lemma dlog' : DifferentiableAt ℝ (fun x : ℝ => log (1 + x)) 0 :=
  ((differentiableAt_const _).add differentiableAt_id).log (by norm_num)

private lemma dli : DifferentiableAt ℝ (fun x : ℝ => li2 x) 0 := differentiableAt_li2 zero_lt_one

private lemma dli' : DifferentiableAt ℝ (fun x : ℝ => li2 (-x)) 0 :=
  DifferentiableAt.comp (0:ℝ) (g := li2) (by simpa using differentiableAt_li2 zero_lt_one)
    differentiableAt_id.neg

/-- **Euler's reflection formula** for the dilogarithm. -/
lemma li2_add_li2_one_sub {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    li2 x + li2 (1 - x) = π ^ 2 / 6 - log x * log (1 - x) := by
  set f : ℝ → ℝ := fun y => li2 y + li2 (1 - y) + log y * log (1 - y)
  have hd : ∀ y ∈ Ioo (0:ℝ) 1, HasDerivAt f 0 y := fun y hy => by
    have h0 := hy.1.ne'
    have h1 : 1 - y ≠ 0 := by linarith [hy.2]
    have hs := (hasDerivAt_id y).const_sub 1
    refine (((hasDerivAt_li2 hy.2 h0).add ((hasDerivAt_li2 (by linarith [hy.1]) h1).comp y hs)).add
      ((hasDerivAt_log h0).mul (hs.log h1))).congr_deriv ?_
    simp only [id, sub_sub_cancel]
    field_simp; ring
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (π ^ 2 / 6)) := by
    have h2 : ContinuousAt (fun y => li2 (1 - y)) 0 :=
      ContinuousAt.comp (g := li2) (continuousAt_li2 (by norm_num)) (by fun_prop)
    have h := ((right (continuousAt_li2 zero_le_one)).add (right h2)).add
      (tendsto_log_mul_zero dlog (by simp))
    simpa [li2_one] using h.congr (f₂ := f) fun y => rfl
  have hc : ∀ y ∈ Ioo (0:ℝ) 1, f y = f x := fun y hy => by
    refine (convex_Ioo (0:ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => ?_) hy hx
    rw [fderivWithin_of_isOpen isOpen_Ioo hz]
    exact ((hd z hz).hasFDerivAt.fderiv).trans (by ext; simp)
  have h1 : Tendsto f (𝓝[>] 0) (𝓝 (f x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy using (hc y hy).symm
  have := tendsto_nhds_unique hlim h1
  simp only [f] at this
  linarith

/-! ## Integrals with `log² x` -/

private noncomputable def primA (x : ℝ) : ℝ := -(log x ^ 2 * log (1 - x)) - 2 * (log x * li2 x) + 2 * li3 x

private noncomputable def primB (x : ℝ) : ℝ :=
  log x ^ 2 * log (1 + x) + 2 * (log x * li2 (-x)) - 2 * li3 (-x)

private lemma hasDerivAt_primA {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt primA (log x ^ 2 / (1 - x)) x := by
  have hl := hasDerivAt_log h0.ne'
  have hm := ((hasDerivAt_id x).const_sub 1).log (by simp only [id]; linarith)
  have h2 := hasDerivAt_li2 h1 h0.ne'
  have h3 := hasDerivAt_li3 h1 h0.ne'
  refine ((((hl.pow 2).mul hm).neg.sub ((hl.mul h2).const_mul 2)).add
    (h3.const_mul 2)).congr_deriv ?_
  have : 1 - x ≠ 0 := by linarith
  simp only [id, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp; ring

private lemma hasDerivAt_primB {x : ℝ} (h0 : 0 < x) :
    HasDerivAt primB (log x ^ 2 / (1 + x)) x := by
  have hl := hasDerivAt_log h0.ne'
  have hm := ((hasDerivAt_id x).const_add 1).log (by simp only [id]; linarith)
  have hn : -x ≠ 0 := by linarith
  have h2 := (hasDerivAt_li2 (by linarith : -x < 1) hn).comp x (hasDerivAt_neg x)
  have h3 := (hasDerivAt_li3 (by linarith : -x < 1) hn).comp x (hasDerivAt_neg x)
  refine ((((hl.pow 2).mul hm).add ((hl.mul h2).const_mul 2)).sub
    (h3.const_mul 2)).congr_deriv ?_
  have : 1 + x ≠ 0 := by linarith
  simp only [id, Pi.pow_apply, Function.comp_apply, sub_neg_eq_add, Nat.cast_ofNat, Nat.reduceSub,
    pow_one]
  field_simp; ring

private lemma tendsto_primA_zero : Tendsto primA (𝓝[>] 0) (𝓝 0) := by
  have h := (((tendsto_log_sq_mul_zero dlog (by simp)).neg).sub
    ((tendsto_log_mul_zero dli li2_zero).const_mul 2)).add
      ((right (continuousAt_li3 zero_le_one)).const_mul 2)
  simpa using h.congr (f₂ := primA) fun x => rfl

private lemma tendsto_primB_zero : Tendsto primB (𝓝[>] 0) (𝓝 0) := by
  have h3 : ContinuousAt (fun x => li3 (-x)) 0 :=
    ContinuousAt.comp (g := li3) (by simpa using continuousAt_li3 zero_le_one)
      continuousAt_id.neg
  have h := ((tendsto_log_sq_mul_zero dlog' (by simp)).add
    ((tendsto_log_mul_zero dli' (by simp)).const_mul 2)).sub ((right h3).const_mul 2)
  simpa using h.congr (f₂ := primB) fun x => rfl

private lemma tendsto_primA_one : Tendsto primA (𝓝[<] 1) (𝓝 (2 * li3 1)) := by
  have h1 : Tendsto (fun x => log x ^ 2 * log (1 - x)) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_nhdsLT_one_of_comp ?_
    have := tendsto_log_mul_zero (dlog.pow 2) (by simp)
    refine this.congr fun x => ?_
    simp only [Pi.pow_apply, sub_sub_cancel]; ring
  have h2 := left ((continuousAt_log one_ne_zero).mul (continuousAt_li2 le_rfl))
  have h := ((h1.neg).sub (h2.const_mul 2)).add ((left (continuousAt_li3 le_rfl)).const_mul 2)
  simpa using h.congr (f₂ := primA) fun x => rfl

private lemma continuousAt_primB_one : ContinuousAt primB 1 := by
  have hl := continuousAt_log one_ne_zero
  have h2 : ContinuousAt (fun x => li2 (-x)) 1 :=
    ContinuousAt.comp (g := li2) (continuousAt_li2 (by norm_num)) continuousAt_id.neg
  have h3 : ContinuousAt (fun x => li3 (-x)) 1 :=
    ContinuousAt.comp (g := li3) (continuousAt_li3 (by norm_num)) continuousAt_id.neg
  have h4 : ContinuousAt (fun x : ℝ => log (1 + x)) 1 :=
    ContinuousAt.log (by fun_prop) (by norm_num)
  exact (((hl.pow 2).mul h4).add ((hl.mul h2).const_mul 2)).sub (h3.const_mul 2)

private lemma primB_one : primB 1 = 3 / 2 * li3 1 := by
  simp [primB, li3_neg_one]; ring

/-- `∫ log² x / (1 - x) = 2 Li₃(1)`. -/
theorem integral_log_sq_div_one_sub :
    IntervalIntegrable (fun x => log x ^ 2 / (1 - x)) volume 0 1 ∧
      ∫ x in (0:ℝ)..1, log x ^ 2 / (1 - x) = 2 * li3 1 := by
  have := ftc (fun x hx => hasDerivAt_primA hx.1 hx.2)
    (fun x hx => div_nonneg (sq_nonneg _) (by linarith [hx.2])) tendsto_primA_zero tendsto_primA_one
  simpa using this

/-- `∫ log x log (1 - x) / (1 - x) = Li₃(1)`. -/
theorem integral_log_mul_log_div_one_sub :
    IntervalIntegrable (fun x => log x * log (1 - x) / (1 - x)) volume 0 1 ∧
      ∫ x in (0:ℝ)..1, log x * log (1 - x) / (1 - x) = li3 1 := by
  have h := ftc (f := fun x => log x * log (1 - x) / (1 - x))
    (F := fun x => log (1 - x) * li2 (1 - x) - li3 (1 - x)) (A := -li3 1) (B := 0)
    (fun x hx => by
      have h1 : 1 - x < 1 := by linarith [hx.1]
      have h0 : 1 - x ≠ 0 := by linarith [hx.2]
      have hs := (hasDerivAt_id x).const_sub 1
      have hl := hs.log h0
      have h2 := (hasDerivAt_li2 h1 h0).comp x hs
      have h3 := (hasDerivAt_li3 h1 h0).comp x hs
      refine ((hl.mul h2).sub h3).congr_deriv ?_
      simp only [id, Function.comp_apply, sub_sub_cancel]
      field_simp; ring)
    (fun x hx => by
      have h1 := log_nonpos hx.1.le hx.2.le
      have h2 := log_nonpos (by linarith [hx.2] : 0 ≤ 1 - x) (by linarith [hx.1])
      exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos h1 h2) (by linarith [hx.2]))
    (by
      have hs : ContinuousAt (fun x : ℝ => 1 - x) 0 := by fun_prop
      have h2 : ContinuousAt (fun x => li2 (1 - x)) 0 :=
        ContinuousAt.comp (g := li2) (continuousAt_li2 (by norm_num)) hs
      have h3 : ContinuousAt (fun x => li3 (1 - x)) 0 :=
        ContinuousAt.comp (g := li3) (continuousAt_li3 (by norm_num)) hs
      have h := right (((hs.log (by norm_num)).mul h2).sub h3)
      have h' := h.congr (f₂ := fun x => log (1 - x) * li2 (1 - x) - li3 (1 - x)) fun x => rfl
      simpa using h')
    (by
      refine tendsto_nhdsLT_one_of_comp ?_
      simpa using (tendsto_log_mul_zero dli li2_zero).sub (right (continuousAt_li3 zero_le_one)))
  simpa using h

/-! ## Integrals with `log² (1 + x)` -/

/-- The four terms are primitives of `log²(1 - x²)/x`, `log²((1 - x)/(1 + x))/x` and
`log²(1 - x)/x`. -/
private noncomputable def primC (x : ℝ) : ℝ :=
  primA (1 - x ^ 2) / 4 + (primA ((1 - x) / (1 + x)) + primB ((1 - x) / (1 + x))) / 2
    - 2 * primA (1 - x)

private lemma hasDerivAt_primC {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt primC ((log (1 - x) ^ 2 - log (1 + x) ^ 2) / x) x := by
  obtain ⟨h0, h1⟩ := hx
  have p1 : 0 < 1 - x := by linarith
  have p2 : 0 < 1 + x := by linarith
  have hid := hasDerivAt_id x
  have hm := hid.const_sub 1
  have ht := hm.div (hid.const_add 1) (by simpa using p2.ne')
  have hy : 0 < (1 - x) / (1 + x) := by positivity
  have hy1 : (1 - x) / (1 + x) < 1 := by rw [div_lt_one p2]; linarith
  have hq : 0 < 1 - x ^ 2 := by nlinarith
  have hq1 : 1 - x ^ 2 < 1 := by nlinarith
  have d1 := (hasDerivAt_primA hq hq1).comp x ((hid.pow 2).const_sub 1)
  have d2 := (hasDerivAt_primA hy hy1).comp x ht
  have d3 := (hasDerivAt_primB hy).comp x ht
  have d4 := (hasDerivAt_primA p1 (by linarith)).comp x hm
  refine (((d1.div_const 4).add ((d2.add d3).div_const 2)).sub (d4.const_mul 2)).congr_deriv ?_
  have e : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  have e1 : 1 - (1 - x) / (1 + x) = 2 * x / (1 + x) := by field_simp; ring
  have e2 : 1 + (1 - x) / (1 + x) = 2 / (1 + x) := by field_simp; ring
  simp only [id, Nat.cast_ofNat, Nat.reduceSub, pow_one, sub_sub_cancel, mul_one]
  rw [e1, e2, e, log_mul p1.ne' p2.ne', log_div p1.ne' p2.ne']
  generalize log (1 - x) = a
  generalize log (1 + x) = b
  field_simp; ring

/-- `∫ (log² (1 + x) - log² (1 - x)) / x = -(7/4) Li₃(1)`. -/
theorem integral_log_one_add_sq_sub_div :
    IntervalIntegrable (fun x => (log (1 + x) ^ 2 - log (1 - x) ^ 2) / x) volume 0 1 ∧
      ∫ x in (0:ℝ)..1, (log (1 + x) ^ 2 - log (1 - x) ^ 2) / x = -(7 / 4) * li3 1 := by
  have hlt : ∀ {g : ℝ → ℝ}, ContinuousAt g 0 → g 0 = 1 → (∀ᶠ x in 𝓝[>] 0, g x < 1) →
      Tendsto g (𝓝[>] 0) (𝓝[<] 1) := fun {g} hc h0 h1 =>
    tendsto_nhdsWithin_iff.2 ⟨by simpa [h0] using right hc, h1⟩
  have hgt : ∀ {g : ℝ → ℝ}, ContinuousAt g 1 → g 1 = 0 → (∀ᶠ x in 𝓝[<] 1, 0 < g x) →
      Tendsto g (𝓝[<] 1) (𝓝[>] 0) := fun {g} hc h0 h1 =>
    tendsto_nhdsWithin_iff.2 ⟨by simpa [h0] using left hc, h1⟩
  have hs0 : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hs1 : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have a1 := hlt (g := fun x => 1 - x ^ 2) (by fun_prop) (by simp)
    (hs0.mono fun x hx => by nlinarith [hx.1])
  have a2 := hlt (g := fun x => (1 - x) / (1 + x))
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) (by simp)
    (hs0.mono fun x hx => by rw [div_lt_one (by linarith [hx.1])]; linarith [hx.1])
  have a3 := hlt (g := fun x => 1 - x) (by fun_prop) (by simp) (hs0.mono fun x hx => by
    linarith [hx.1])
  have b1 := hgt (g := fun x => 1 - x ^ 2) (by fun_prop) (by simp)
    (hs1.mono fun x hx => by nlinarith [hx.1, hx.2])
  have b2 := hgt (g := fun x => (1 - x) / (1 + x))
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) (by simp)
    (hs1.mono fun x hx => div_pos (by linarith [hx.2]) (by linarith [hx.1]))
  have b3 := hgt (g := fun x => 1 - x) (by fun_prop) (by simp) (hs1.mono fun x hx => by
    linarith [hx.2])
  have hA := (((tendsto_primA_one.comp a1).div_const 4).add (((tendsto_primA_one.comp a2).add
    ((left continuousAt_primB_one).comp a2)).div_const 2)).sub ((tendsto_primA_one.comp a3).const_mul 2)
  have hB := (((tendsto_primA_zero.comp b1).div_const 4).add (((tendsto_primA_zero.comp b2).add
    (tendsto_primB_zero.comp b2)).div_const 2)).sub ((tendsto_primA_zero.comp b3).const_mul 2)
  obtain ⟨h1, h2⟩ := ftc (fun x hx => hasDerivAt_primC hx) (fun x hx => by
    refine div_nonneg ?_ hx.1.le
    have p1 : 0 < 1 - x := by linarith [hx.2]
    have l1 : 0 ≤ log (1 + x) := log_nonneg (by linarith [hx.1])
    have l2 : log (1 + x) ≤ -log (1 - x) := by
      rw [← log_inv]
      refine log_le_log (by linarith [hx.1]) ?_
      rw [le_inv_comm₀ (by linarith [hx.1]) p1, inv_eq_one_div, le_div_iff₀ (by linarith [hx.1])]
      nlinarith [hx.1]
    nlinarith) hA hB
  have e : (fun x => (log (1 + x) ^ 2 - log (1 - x) ^ 2) / x)
      = fun x => -((log (1 - x) ^ 2 - log (1 + x) ^ 2) / x) := by funext x; ring
  rw [e]
  refine ⟨h1.neg, ?_⟩
  rw [intervalIntegral.integral_neg, h2, primB_one]
  ring

/-- `∫ (log (1 + x) - log (1 - x)) / x = π²/4`. -/
theorem integral_log_one_add_sub_div :
    IntervalIntegrable (fun x => (log (1 + x) - log (1 - x)) / x) volume 0 1 ∧
      ∫ x in (0:ℝ)..1, (log (1 + x) - log (1 - x)) / x = π ^ 2 / 4 := by
  have hn : ∀ {c : ℝ}, -c ≤ 1 → ContinuousAt (fun x => li2 (-x)) c := fun {c} hc =>
    ContinuousAt.comp (g := li2) (continuousAt_li2 hc) continuousAt_id.neg
  obtain ⟨h1, h2⟩ := ftc (f := fun x => (log (1 + x) - log (1 - x)) / x)
    (F := fun x => li2 x - li2 (-x)) (fun x hx => by
      have hn : -x ≠ 0 := by linarith [hx.1]
      refine ((hasDerivAt_li2 hx.2 hx.1.ne').sub ((hasDerivAt_li2 (by linarith [hx.1]) hn).comp x
        (hasDerivAt_neg x))).congr_deriv ?_
      have := hx.1.ne'
      simp only [sub_neg_eq_add]
      field_simp; ring)
    (fun x hx => div_nonneg (sub_nonneg.2 (log_le_log (by linarith [hx.2]) (by linarith [hx.1])))
      hx.1.le)
    (right ((continuousAt_li2 zero_le_one).sub (hn (by norm_num))))
    (left ((continuousAt_li2 le_rfl).sub (hn (by norm_num))))
  refine ⟨h1, h2.trans ?_⟩
  simp only [neg_zero, li2_zero, li2_one, li2_neg_one]; ring

/-- `∫ (log² x - log² (1 - x)) / (2x - 1) = -(7/4) Li₃(1) - (π²/2) log 2`. -/
theorem integral_log_sq_sub_log_sq_div :
    IntervalIntegrable (fun x => (log x ^ 2 - log (1 - x) ^ 2) / (2 * x - 1)) volume 0 1 ∧
      ∫ x in (0:ℝ)..1, (log x ^ 2 - log (1 - x) ^ 2) / (2 * x - 1)
        = -(7 / 4) * li3 1 - π ^ 2 / 2 * log 2 := by
  set f : ℝ → ℝ := fun x => (log x ^ 2 - log (1 - x) ^ 2) / (2 * x - 1)
  obtain ⟨i1, e1⟩ := integral_log_one_add_sq_sub_div
  obtain ⟨i2, e2⟩ := integral_log_one_add_sub_div
  set g : ℝ → ℝ := fun y => (log (1 + y) ^ 2 - log (1 - y) ^ 2) / y
    - 2 * log 2 * ((log (1 + y) - log (1 - y)) / y)
  have ig : IntervalIntegrable g volume 0 1 := i1.sub (i2.const_mul _)
  have eg : ∫ y in (0:ℝ)..1, g y = -(7 / 4) * li3 1 - π ^ 2 / 2 * log 2 := by
    rw [intervalIntegral.integral_sub i1 (i2.const_mul _), intervalIntegral.integral_const_mul, e1,
      e2]; ring
  -- the substitution `x = (1 + y)/2`
  have hfg : ∀ y ∈ Ioo (0:ℝ) 1, f (y / 2 + 1 / 2) = g y := fun y hy => by
    have p1 : 0 < 1 - y := by linarith [hy.2]
    have p2 : 0 < 1 + y := by linarith [hy.1]
    have := hy.1.ne'
    simp only [f, g]
    rw [show y / 2 + 1 / 2 = (1 + y) / 2 by ring, show 1 - (1 + y) / 2 = (1 - y) / 2 by ring,
      log_div p1.ne' two_ne_zero, log_div p2.ne' two_ne_zero,
      show 2 * ((1 + y) / 2) - 1 = y by ring]
    field_simp; ring
  have hae : ∀ᵐ y : ℝ, y ∈ uIoc (0:ℝ) 1 → f (y / 2 + 1 / 2) = g y := by
    filter_upwards [Measure.ae_ne volume (1:ℝ)] with y h1 hy
    rw [uIoc_of_le zero_le_one] at hy
    exact hfg y ⟨hy.1, lt_of_le_of_ne hy.2 h1⟩
  have i3 : IntervalIntegrable (fun y => f (y / 2 + 1 / 2)) volume 0 1 :=
    ig.congr_ae (by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      exact hae.mono fun y h hy => (h hy).symm)
  have i4 : IntervalIntegrable f volume (1 / 2) 1 := by
    have h := (i3.comp_mul_left (c := 2)).comp_sub_right (1 / 2)
    have e : ∀ x : ℝ, 2 * (x - 1 / 2) / 2 + 1 / 2 = x := fun x => by ring
    simp only [e] at h
    norm_num at h
    exact h
  have e4 : ∫ x in (1 / 2:ℝ)..1, f x = (1 / 2) * ∫ y in (0:ℝ)..1, g y := by
    rw [← intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_comp_div_add _ two_ne_zero]
    norm_num; ring
  have hsym : ∀ x, f (1 - x) = f x := fun x => by
    simp only [f, sub_sub_cancel]
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  have i5 : IntervalIntegrable f volume 0 (1 / 2) := by
    have h := i4.comp_sub_left 1
    simp only [hsym] at h
    norm_num at h
    exact h.symm
  have e5 : ∫ x in (0:ℝ)..(1 / 2), f x = ∫ x in (1 / 2:ℝ)..1, f x := by
    have h := intervalIntegral.integral_comp_sub_left f (a := 0) (b := 1 / 2) 1
    simp only [hsym] at h
    rw [h]; norm_num
  refine ⟨i5.trans i4, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i5 i4, e5, e4, eg]
  ring

end Real
