/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.MomentLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bounds for integrals over parameters

## Main statements

* `KarplusKroll.integrableOn_inv_sqrt`, `KarplusKroll.integrableOn_inv_sqrt_one_sub`: the singular
  functions that appear in the bounds.
* `KarplusKroll.half_sq_le_norm_outerN_sq`: a lower bound for `Δ` near zero momentum transfer.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace KarplusKroll

lemma integrableOn_inv_sqrt : IntegrableOn (fun x : ℝ => (√x)⁻¹) (Icc 0 1) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (r := -(1/2)) (by norm_num)).1
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioc
  simp only
  rw [Real.rpow_neg hx.1.le, Real.sqrt_eq_rpow]

lemma integrableOn_inv_sqrt_one_sub :
    IntegrableOn (fun x : ℝ => (√(1 - x))⁻¹) (Icc 0 1) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (r := -(1/2)) (by norm_num)).comp_sub_left 1
  simp only [sub_zero, sub_self] at h
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  refine (h.symm.1.mono_set Ioo_subset_Ioc_self).congr_fun (fun x hx => ?_) measurableSet_Ioo
  have : 0 ≤ 1 - x := by linarith [hx.2]
  simp only
  rw [Real.rpow_neg this, Real.sqrt_eq_rpow]

lemma volume_restrict_unitSq : (volume.restrict unitSq : Measure (ℝ × ℝ))
    = (volume.restrict (Icc 0 1)).prod (volume.restrict (Icc 0 1)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

instance : IsFiniteMeasure (volume.restrict unitSq : Measure (ℝ × ℝ)) := by
  rw [volume_restrict_unitSq]; infer_instance

/-- Almost every point of the unit interval is an interior point. -/
lemma ae_mem_Ioo : ∀ᵐ x ∂(volume.restrict (Icc (0:ℝ) 1)), x ∈ Ioo (0:ℝ) 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne volume 0),
    ae_restrict_of_ae (Measure.ae_ne volume 1)] with x hx h0 h1
  exact ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩

/-- Almost every point of the unit square is an interior point. -/
lemma ae_mem_unitSq : ∀ᵐ x ∂(volume.restrict unitSq : Measure (ℝ × ℝ)),
    x ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 := by
  rw [volume_restrict_unitSq]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_mem_Ioo,
    Measure.quasiMeasurePreserving_snd.ae ae_mem_Ioo] with x h1 h2 using ⟨h1, h2⟩

/-- Iterated integrals over `(0, 1)` as integrals over the unit square. -/
lemma integral_unitSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}
    (hf : IntegrableOn f unitSq) :
    ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, f (u, v) = ∫ x in unitSq, f x := by
  rw [IntegrableOn, volume_restrict_unitSq] at hf
  rw [volume_restrict_unitSq, integral_prod _ hf, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- `Λ₀²` is bounded below for a fixed photon mass. -/
lemma exists_le_Lam0Sq {lam : ℝ} (hl : 0 < lam) :
    ∃ c, 0 < c ∧ c ≤ 1 ∧ ∀ u ∈ Icc (0:ℝ) 1, c ≤ Lam0Sq 1 lam u := by
  refine ⟨min 1 (lam ^ 2) / 2, by positivity, by linarith [min_le_left 1 (lam ^ 2)], fun u hu => ?_⟩
  have h1 := min_le_left 1 (lam ^ 2)
  have h2 := min_le_right 1 (lam ^ 2)
  have h3 : 0 < min 1 (lam ^ 2) := lt_min one_pos (by positivity)
  have h4 : 0 ≤ 1 - u := by linarith [hu.2]
  rw [Lam0Sq]
  nlinarith [mul_le_mul_of_nonneg_right h2 h4, mul_le_mul_of_nonneg_right h1 (sq_nonneg u),
    mul_nonneg h3.le (sq_nonneg (2 * u - 1))]

/-- Near zero momentum transfer the momenta of the two electrons do not cancel. -/
lemma half_sq_le_norm_outerN_sq {n : E4} (hn : n ∈ nearRest) {ρ u v : ℝ} (hρ : 0 ≤ ρ)
    (hu : 0 ≤ u) (hv : v ∈ Icc (0:ℝ) 1) :
    (u * v + u * (1 - v) * ρ) ^ 2 / 2 ≤ ‖outerN n (ρ • restVec) u v‖ ^ 2 := by
  have h1 : 0 ≤ 1 - v := by linarith [hv.2]
  rw [outerN, norm_add_sq_real, smul_smul, norm_smul, norm_smul, hn.1, norm_restVec,
    inner_smul_left, inner_smul_right, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  have h2 : 0 ≤ (u * v) * (u * (1 - v) * ρ) * ⟪n, restVec⟫ :=
    mul_nonneg (mul_nonneg (mul_nonneg hu hv.1) (by positivity)) hn.2
  simp only [conj_trivial]
  nlinarith [sq_nonneg (u * v - u * (1 - v) * ρ)]

/-- At zero momentum transfer. -/
lemma norm_outerN_restVec_sq (ρ u v : ℝ) :
    ‖outerN restVec (ρ • restVec) u v‖ ^ 2 = (u * v + u * (1 - v) * ρ) ^ 2 := by
  rw [outerN, smul_smul, ← add_smul, norm_smul, norm_restVec, mul_one, Real.norm_eq_abs, sq_abs]

end KarplusKroll
