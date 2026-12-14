/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.IIcDenominator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The loop integral of diagram IIc converges absolutely

With the regulator of the outer photon, the integral in the definition of the vertex of IIc converges
absolutely. The renormalized inner vertex grows at most linearly with the loop momentum.

## Main statements

* `KarplusKroll.integrable_vertexIIc`: the absolute convergence.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {n : E4} {lam L : ℝ}

/-- The numerator (31) as a function of a scale `κ` and of the loop momentum. -/
private noncomputable def numK (γ : Fin 4 → A) (ν : Fin 4) (x : (ℝ × E4) × ℝ × ℝ) : A :=
  K31 γ (-1) x.1.1 x.2.1 x.2.2 ((x.1.1 : ℂ) • extMom restVec - fun i => (x.1.2 i : ℂ))
    ((x.1.1 : ℂ) • extMom restVec) ν

private lemma continuous_numK (γ : Fin 4 → A) (ν : Fin 4) : Continuous (numK γ ν) := by
  unfold numK
  simp only [K31, offShell, slash, dot, Pi.sub_apply, Pi.smul_apply]
  fun_prop

private lemma slash_smul (c : ℂ) (p : Fin 4 → ℂ) : slash γ (c • p) = c • slash γ p := by
  simp only [slash, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]

/-- The numerator (31) is homogeneous of degree two. -/
private lemma K31_smul (c s κ u v : ℂ) (p q : Fin 4 → ℂ) (ν : Fin 4) :
    K31 γ s (c * κ) u v (c • p) (c • q) ν = c ^ 2 • K31 γ s κ u v p q ν := by
  have h1 : ∀ p : Fin 4 → ℂ, dot (c • p) (c • p) = c ^ 2 * dot p p := fun p => by
    simp only [dot, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e : c • p - c • q = c • (p - q) := (smul_sub c p q).symm
  simp only [K31, offShell, e, h1, slash_smul, Pi.smul_apply, smul_eq_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
    smul_smul, mul_one, one_mul]
  module

/-- The numerator (31) grows at most quadratically. -/
private lemma exists_K31_le (γ : Fin 4 → A) (ν : Fin 4) : ∃ C, 0 ≤ C ∧ ∀ p ∈ unitSq, ∀ k : E4,
    ‖K31 γ (-1) 1 p.1 p.2 (extMom restVec - fun i => (k i : ℂ)) (extMom restVec) ν‖
      ≤ C * (1 + ‖k‖) ^ 2 := by
  have hK : IsCompact ((Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0 : E4) 1) ×ˢ unitSq) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_numK γ ν).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p hp k => ?_⟩
  set R := 1 + ‖k‖
  have hR : 0 < R := by positivity
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have h1 := hC ((R⁻¹, R⁻¹ • k), p) ⟨⟨⟨by positivity, inv_le_one_of_one_le₀ (by
    simp only [R]; linarith [norm_nonneg k])⟩, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        ← div_eq_inv_mul, div_le_one hR]
      simp only [R]; linarith⟩, hp⟩
  have e : K31 γ (-1) 1 p.1 p.2 (extMom restVec - fun i => (k i : ℂ)) (extMom restVec) ν
      = (R : ℂ) ^ 2 • numK γ ν ((R⁻¹, R⁻¹ • k), p) := by
    rw [numK, ← K31_smul]
    simp only
    congr 1
    · rw [← ofReal_mul, mul_inv_cancel₀ hR.ne', ofReal_one]
    · funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply]
      push_cast; field_simp
    · funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast; field_simp
  rw [e, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_comm]
  gcongr
  exact h1.trans (le_max_left _ _)

private lemma norm_log_le {z : ℂ} {c C : ℝ} (hc : 0 < c) (h1 : c ≤ z.re) (h2 : ‖z‖ ≤ C) :
    ‖log z‖ ≤ |Real.log c| + |Real.log C| + Real.pi := by
  have h3 : c ≤ ‖z‖ := h1.trans (re_le_norm z)
  have h4 := Real.log_le_log hc h3
  have h5 := Real.log_le_log (hc.trans_le h3) h2
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [log_re, log_im]
  refine add_le_add ?_ (abs_arg_le_pi z)
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)]
  · linarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]

private lemma norm_LamSq_le (k : E4) {p : ℝ × ℝ} (hp : p ∈ unitSq) :
    ‖LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0)‖ ≤ (2 + lam ^ 2) * (1 + ‖k‖) ^ 2 := by
  obtain ⟨⟨u0, u1⟩, v0, v1⟩ := hp
  have hu : 0 ≤ 1 - p.1 := by linarith
  have hv : 0 ≤ 1 - p.2 := by linarith
  have hk := norm_nonneg k
  have hD : ‖shiftDen restVec 0 k‖ ≤ ‖k‖ ^ 2 + 2 * ‖k‖ := by
    have h1 : |⟪restVec, k⟫| ≤ ‖k‖ := by
      have := abs_real_inner_le_norm restVec k
      rwa [norm_restVec, one_mul] at this
    rw [shiftDen, add_zero]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_mul, norm_I,
      Complex.norm_real, Real.norm_eq_abs]
    simp only [Complex.norm_ofNat, mul_one]
    linarith
  have e : LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0) = ((Lam0Sq 1 lam p.1
      + p.1 ^ 2 * p.2 * (1 - p.2) * ‖k‖ ^ 2 : ℝ) : ℂ)
      + ((p.1 * (1 - p.1) * p.2 : ℝ) : ℂ) * shiftDen restVec 0 k := by
    rw [LamSq_eq]; push_cast; ring
  have h0 : 0 ≤ Lam0Sq 1 lam p.1 := by rw [Lam0Sq]; positivity
  have a1 : Lam0Sq 1 lam p.1 ≤ 1 + lam ^ 2 := by
    rw [Lam0Sq]
    have : lam ^ 2 * (1 - p.1) ≤ lam ^ 2 * 1 := by gcongr; linarith
    nlinarith
  have a2 : p.1 ^ 2 * p.2 * (1 - p.2) ≤ 1 ^ 2 * 1 * 1 := by gcongr; linarith
  have a3 : p.1 * (1 - p.1) * p.2 ≤ 1 * 1 * 1 := by gcongr; linarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (1 + lam ^ 2) + 1 ^ 2 * 1 * 1 * ‖k‖ ^ 2 + 1 * 1 * 1 * (‖k‖ ^ 2 + 2 * ‖k‖) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg lam) hk, mul_nonneg (sq_nonneg lam) (sq_nonneg ‖k‖)]

/-- The renormalized inner vertex grows at most linearly. -/
private lemma exists_bracket_le (hl : 0 < lam) (γ : Fin 4 → A) (ν : Fin 4) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ openSq, ∀ k : E4, ‖(p.1 : ℂ) • bracket γ (-1) 1 lam (-k) 0 ν p.1 p.2‖
      ≤ C * (innerBound p + 1) * (1 + ‖k‖) := by
  obtain ⟨c, hc, hc1, hc'⟩ := exists_le_Lam0Sq hl
  obtain ⟨C₁, hC₁, h1⟩ := exists_K31_le γ ν
  obtain ⟨K, hK, hd⟩ := exists_coefC_mul_le hl
  set C₀ := 2 + lam ^ 2
  have hC₀ : 0 < C₀ := by positivity
  set C₂ := 2 * (|Real.log c| + |Real.log C₀| + Real.pi) + 2 + 4 / c
  have hC₂ : 0 ≤ C₂ := by have := Real.pi_pos; positivity
  refine ⟨K * C₁ + C₂ * ‖γ ν‖, by positivity, fun p hp k => ?_⟩
  have hp' : p ∈ unitSq := ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  have hk := norm_nonneg k
  set R := 1 + ‖k‖
  have hR : 1 ≤ R := by simp only [R]; linarith
  have hR0 : 0 < R := by linarith
  have hΛ := LamSq_re_pos hl k hp'.1 hp'.2
  have hΛc : c ≤ (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0)).re :=
    (hc' _ hp'.1).trans (Lam0Sq_le_re_LamSq hp'.1 hp'.2 _ _)
  have hΛC := norm_LamSq_le (lam := lam) k hp'
  have hL := hc' _ hp'.1
  have hLp : 0 < Lam0Sq 1 lam p.1 := hc.trans_le hL
  have hLC : Lam0Sq 1 lam p.1 ≤ C₀ := by
    have : lam ^ 2 * (1 - p.1) ≤ lam ^ 2 * 1 := by gcongr; linarith [hp.1.1]
    rw [Lam0Sq]; simp only [C₀]; nlinarith [hp.1.1, hp.1.2]
  have hu0 := hp.1.1
  have hu1 : ‖(p.1 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hu0.le]; exact hp.1.2.le
  have hb := innerBound_nonneg p
  -- the first part
  have hfirst : ‖(p.1 : ℂ) • (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0))⁻¹ • K31 γ (-1) 1 p.1 p.2
      (extMom restVec - fun i => (k i : ℂ)) (extMom restVec) ν‖ ≤ K * innerBound p * C₁ * R := by
    have e : ‖(p.1 : ℂ)‖ * ‖(LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0))⁻¹‖
        = coefC p * ‖denC lam p k‖⁻¹ := by
      have h3 := (one_sub_mul_bounds hp.1 hp.2).1
      have hv := hp.2.1
      rw [LamSq_eq_denC lam k hp, norm_inv, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hu0.le, Real.norm_of_nonneg (by positivity), coefC, mul_inv]
      field_simp
    rw [norm_smul, norm_smul, ← mul_assoc, e]
    calc _ ≤ K * innerBound p * R⁻¹ * (C₁ * R ^ 2) :=
          mul_le_mul (hd p hp k) (h1 p hp' k) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  -- the logarithm
  have hlog1 : ‖log (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0))‖
      ≤ |Real.log c| + |Real.log C₀| + Real.pi + 2 * ‖k‖ := by
    refine (norm_log_le hc hΛc hΛC).trans ?_
    rw [Real.log_mul hC₀.ne' (by positivity), Real.log_pow]
    have h2 : 0 ≤ Real.log (1 + ‖k‖) := Real.log_nonneg hR
    have h3 : Real.log (1 + ‖k‖) ≤ ‖k‖ := by
      have := Real.log_le_sub_one_of_pos hR0; simp only [R] at this; linarith
    have h4 := abs_add_le (Real.log C₀) (((2:ℕ) : ℝ) * Real.log (1 + ‖k‖))
    rw [abs_of_nonneg (by positivity : 0 ≤ ((2:ℕ) : ℝ) * Real.log (1 + ‖k‖))] at h4
    push_cast at h4 ⊢
    linarith
  have hlog2 : ‖log ((Lam0Sq 1 lam p.1 : ℝ) : ℂ)‖ ≤ |Real.log c| + |Real.log C₀| + Real.pi :=
    norm_log_le hc (by rwa [ofReal_re]) (by rwa [Complex.norm_real, Real.norm_of_nonneg hLp.le])
  have hthird : ‖(LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0) - Lam0Sq 1 lam p.1)
      * (2 * (1 - p.1 - p.1 ^ 2 / 2)
        / (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0) * Lam0Sq 1 lam p.1))‖ ≤ 4 / c := by
    set Λ := LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0)
    have hne : Λ ≠ 0 := fun h0 => by rw [h0] at hΛ; simp at hΛ
    have hne' : ((Lam0Sq 1 lam p.1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hLp.ne'
    have e : (Λ - Lam0Sq 1 lam p.1) * (2 * (1 - p.1 - p.1 ^ 2 / 2) / (Λ * Lam0Sq 1 lam p.1))
        = ((2 * (1 - p.1 - p.1 ^ 2 / 2) : ℝ) : ℂ) * (((Lam0Sq 1 lam p.1 : ℝ) : ℂ)⁻¹ - Λ⁻¹) := by
      push_cast; field_simp
    have b1 : ‖((2 * (1 - p.1 - p.1 ^ 2 / 2) : ℝ) : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [hp.1.1, hp.1.2]
    have b2 : ‖(((Lam0Sq 1 lam p.1 : ℝ) : ℂ))⁻¹‖ ≤ c⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hLp.le]; exact inv_anti₀ hc hL
    have b3 : ‖Λ⁻¹‖ ≤ c⁻¹ := by
      rw [norm_inv]; exact inv_anti₀ hc (hΛc.trans (re_le_norm _))
    rw [e, norm_mul]
    calc _ ≤ 2 * (c⁻¹ + c⁻¹) := by
          gcongr; exact (norm_sub_le _ _).trans (add_le_add b2 b3)
      _ = _ := by field_simp; norm_num
  rw [bracket_eq hl k hp' ν, smul_add]
  refine (norm_add_le _ _).trans ?_
  have hsecond : ‖(p.1 : ℂ) • ((log (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0))
      - log (Lam0Sq 1 lam p.1)) - (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0) - Lam0Sq 1 lam p.1)
        * (2 * (1 - p.1 - p.1 ^ 2 / 2)
          / (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0) * Lam0Sq 1 lam p.1))) • γ ν‖
      ≤ C₂ * R * ‖γ ν‖ := by
    rw [norm_smul, norm_smul]
    have h5 := (norm_sub_le (log (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0))
      - log (Lam0Sq 1 lam p.1)) ((LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0) - Lam0Sq 1 lam p.1)
        * (2 * (1 - p.1 - p.1 ^ 2 / 2)
          / (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0) * Lam0Sq 1 lam p.1)))).trans
      (add_le_add (norm_sub_le _ _) le_rfl)
    have h6 : ‖(log (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0)) - log (Lam0Sq 1 lam p.1))
        - (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0) - Lam0Sq 1 lam p.1)
        * (2 * (1 - p.1 - p.1 ^ 2 / 2)
          / (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0) * Lam0Sq 1 lam p.1))‖ ≤ C₂ * R := by
      have h7 : 0 ≤ (2 * (|Real.log c| + |Real.log C₀| + Real.pi) + 4 / c) * ‖k‖ := by
        have := Real.pi_pos; positivity
      have h8 : C₂ * R = 2 * (|Real.log c| + |Real.log C₀| + Real.pi) + 2 + 4 / c + 2 * ‖k‖
          + (2 * (|Real.log c| + |Real.log C₀| + Real.pi) + 4 / c) * ‖k‖ := by
        simp only [C₂, R]; ring
      rw [h8]; linarith
    calc _ ≤ 1 * (C₂ * R * ‖γ ν‖) := by gcongr
      _ = _ := one_mul _
  calc _ ≤ K * innerBound p * C₁ * R + C₂ * R * ‖γ ν‖ := add_le_add hfirst hsecond
    _ ≤ K * (innerBound p + 1) * C₁ * R + C₂ * R * ‖γ ν‖ * (innerBound p + 1) := by
        have h9 : 0 ≤ C₂ * R * ‖γ ν‖ := by positivity
        refine add_le_add ?_ (le_mul_of_one_le_right h9 (by linarith))
        gcongr; linarith
    _ = _ := by ring

/-! ## Measurability -/

private lemma measurable_LamSq (lam : ℝ) : Measurable fun x : E4 × ℝ × ℝ =>
    LamSq 1 lam x.2.1 x.2.2 (mom 1 (-x.1)) (mom 1 0) := by
  have h1 : Measurable fun x : E4 × ℝ × ℝ => shiftDen restVec 0 x.1 :=
    (continuous_shiftDen _ _).measurable.comp measurable_fst
  simp only [LamSq_eq]; unfold Lam0Sq; fun_prop

private lemma aesm_bracket (hl : 0 < lam) (γ : Fin 4 → A) (ν : Fin 4) :
    AEStronglyMeasurable (fun x : E4 × ℝ × ℝ => (x.2.1 : ℂ) • bracket γ (-1) 1 lam (-x.1) 0 ν x.2.1 x.2.2)
      (volume.prod (volume.restrict unitSq)) := by
  have h1 := measurable_LamSq lam
  have h2 : Continuous fun x : E4 × ℝ × ℝ => K31 γ (-1) 1 x.2.1 x.2.2
      (extMom restVec - fun i => (x.1 i : ℂ)) (extMom restVec) ν := by
    simp only [K31, offShell, slash, dot, Pi.sub_apply]
    fun_prop
  have h3 : Measurable fun x : E4 × ℝ × ℝ => ((Lam0Sq 1 lam x.2.1 : ℝ) : ℂ) := by
    unfold Lam0Sq; fun_prop
  have h4 : AEStronglyMeasurable (fun x : E4 × ℝ × ℝ => (x.2.1 : ℂ)
      • ((LamSq 1 lam x.2.1 x.2.2 (mom 1 (-x.1)) (mom 1 0))⁻¹
          • K31 γ (-1) 1 x.2.1 x.2.2 (extMom restVec - fun i => (x.1 i : ℂ)) (extMom restVec) ν
        + ((log (LamSq 1 lam x.2.1 x.2.2 (mom 1 (-x.1)) (mom 1 0)) - log (Lam0Sq 1 lam x.2.1))
          - (LamSq 1 lam x.2.1 x.2.2 (mom 1 (-x.1)) (mom 1 0) - Lam0Sq 1 lam x.2.1)
            * (2 * (1 - x.2.1 - x.2.1 ^ 2 / 2)
              / (LamSq 1 lam x.2.1 x.2.2 (mom 1 (-x.1)) (mom 1 0) * Lam0Sq 1 lam x.2.1))) • γ ν))
      (volume.prod (volume.restrict unitSq)) := by
    refine AEStronglyMeasurable.smul (Measurable.aestronglyMeasurable (by fun_prop))
      ((h1.inv.aestronglyMeasurable.smul h2.aestronglyMeasurable).add
        (AEStronglyMeasurable.smul (Measurable.aestronglyMeasurable ?_) aestronglyMeasurable_const))
    exact ((measurable_log.comp h1).sub (measurable_log.comp h3)).sub
      ((h1.sub h3).mul (Measurable.div (by fun_prop) (h1.mul h3)))
  refine h4.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc))] with x hx
  rw [bracket_eq hl x.1 hx ν]

/-- The absolute convergence for fixed `ν`. -/
private lemma integrable_line (hl : 0 < lam) (hL : lam ≤ L) (hn : ‖n‖ = 1) (μ ν : Fin 4) :
    Integrable (fun x : E4 × ℝ × ℝ => photonReg lam L x.1 • (electronLine γ 1 (extMom n) x.1 μ ν
      * ((x.2.1 : ℂ) • bracket γ (-1) 1 lam (-x.1) 0 ν x.2.1 x.2.2)))
      (volume.prod (volume.restrict unitSq)) := by
  obtain ⟨K, hK, hph⟩ := exists_norm_photonReg_le hl hL
  obtain ⟨C, hC, hB⟩ := exists_bracket_le hl γ ν
  have hS : ∀ m : E4, ∃ C, 0 ≤ C ∧ ∀ k : E4,
      ‖electronNum γ 1 (extMom m - fun i => (k i : ℂ))‖ ≤ C * (1 + ‖k‖) := fun m => by
    refine ⟨‖-slashR γ m - 1‖ + ∑ i, ‖(-I) • γ i‖, by positivity, fun k => ?_⟩
    have h1 : ∀ i, ‖(k i : ℂ)‖ ≤ ‖k‖ := fun i => by
      rw [Complex.norm_real]; exact PiLp.norm_apply_le k i
    have h2 : ‖∑ i, (k i : ℂ) • (-I) • γ i‖ ≤ ‖k‖ * ∑ i, ‖(-I) • γ i‖ := by
      rw [Finset.mul_sum]
      exact norm_sum_le_of_le _ fun i _ => by rw [norm_smul]; gcongr; exact h1 i
    rw [electronNum_extMom_sub]
    refine (norm_add_le _ _).trans ?_
    have h3 : 0 ≤ ∑ i, ‖(-I) • γ i‖ := by positivity
    nlinarith [norm_nonneg k, norm_nonneg (-slashR γ m - 1),
      mul_nonneg (norm_nonneg k) (norm_nonneg (-slashR γ m - 1))]
  obtain ⟨C₁, hC₁, h1⟩ := hS n
  obtain ⟨C₂, hC₂, h2⟩ := hS restVec
  have hline : ∀ k : E4, electronLine γ 1 (extMom n) k μ ν
      = ((shiftDen n 0 k)⁻¹ * (shiftDen restVec 0 k)⁻¹) • (γ ν
        * electronNum γ 1 (extMom n - fun i => (k i : ℂ)) * γ μ
          * electronNum γ 1 (extMom restVec - fun i => (k i : ℂ))) := fun k => by
    rw [electronLine, electronProp, electronProp, mom_neg, ofReal_one, one_pow, dot_extMom_sub hn,
      dot_extMom_sub norm_restVec]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    rw [mul_comm (shiftDen restVec 0 k)⁻¹]
  have hint := (integrable_loopWeight hn).mul_prod
    ((integrable_innerBound.add (integrable_const (1:ℝ))).const_mul
      (4 * K * (‖γ ν‖ * C₁ * ‖γ μ‖ * C₂) * C))
  refine hint.mono' ?_ ?_
  · have e1 : Continuous fun k : E4 => electronNum γ 1 (extMom n - fun i => (k i : ℂ)) :=
      continuous_electronNum n
    have e2 : Continuous fun k : E4 => electronNum γ 1 (extMom restVec - fun i => (k i : ℂ)) :=
      continuous_electronNum restVec
    have e3 : AEStronglyMeasurable (fun k : E4 => electronLine γ 1 (extMom n) k μ ν) volume := by
      simp only [hline]
      exact AEStronglyMeasurable.smul (((continuous_shiftDen _ _).measurable.inv.mul
        (continuous_shiftDen _ _).measurable.inv).aestronglyMeasurable)
        (Continuous.aestronglyMeasurable (by fun_prop))
    have e4 : Measurable (photonReg lam L) := by unfold photonReg; fun_prop
    exact (e4.aestronglyMeasurable.comp_fst).smul (e3.comp_fst.mul (aesm_bracket hl γ ν))
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_mem_unitSq] with ⟨k, p⟩ hp
    simp only at hp ⊢
    have hk := norm_nonneg k
    have hb := innerBound_nonneg p
    have h3 := hB p hp k
    set R := 1 + ‖k‖
    have hR : 0 < R := by positivity
    have h4 : ‖γ ν * electronNum γ 1 (extMom n - fun i => (k i : ℂ)) * γ μ
        * electronNum γ 1 (extMom restVec - fun i => (k i : ℂ))‖
        ≤ ‖γ ν‖ * (C₁ * R) * ‖γ μ‖ * (C₂ * R) := by
      refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) (h2 k)
        (norm_nonneg _) (by positivity))
      gcongr
      refine (norm_mul_le _ _).trans ?_
      gcongr; exact h1 k
    have h5 : R ^ 2 ≤ 2 * (1 + ‖k‖ ^ 2) := by simp only [R]; nlinarith [sq_nonneg (‖k‖ - 1)]
    have h6 : ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ ≤ 4 * (R ^ 4)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul h5 h5 (by positivity) (by positivity)
      nlinarith
    have h7 := inv_mul_inv_le_loopWeight n k
    rw [norm_smul, hline, smul_mul_assoc, norm_smul, norm_mul, norm_inv, norm_inv]
    calc _ ≤ K * (4 * (R ^ 4)⁻¹) * (‖shiftDen n 0 k‖⁻¹ * ‖shiftDen restVec 0 k‖⁻¹
          * ((‖γ ν‖ * (C₁ * R) * ‖γ μ‖ * (C₂ * R)) * (C * (innerBound p + 1) * R))) := by
          refine mul_le_mul ((hph k).trans (by gcongr)) ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (norm_mul_le _ _).trans (mul_le_mul h4 h3 (norm_nonneg _) (by positivity))
      _ = 4 * K * (‖γ ν‖ * C₁ * ‖γ μ‖ * C₂) * C * (innerBound p + 1)
          * (‖shiftDen n 0 k‖⁻¹ * ‖shiftDen restVec 0 k‖⁻¹ * R⁻¹) := by field_simp
      _ ≤ 4 * K * (‖γ ν‖ * C₁ * ‖γ μ‖ * C₂) * C * (innerBound p + 1) * loopWeight n k := by gcongr
      _ = _ := by simp only [Pi.add_apply]; ring

/-- **The loop integral of diagram IIc converges absolutely** if the outer photon is regularized. -/
theorem integrable_vertexIIc [CompleteSpace A] (hl : 0 < lam) (hL : lam ≤ L) (hn : ‖n‖ = 1)
    (μ : Fin 4) : Integrable fun k : E4 => photonReg lam L k • ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
      (u : ℂ) • ∑ ν, electronLine γ 1 (extMom n) k μ ν * bracket γ (-1) 1 lam (-k) 0 ν u v := by
  have h1 := integrable_finsetSum Finset.univ fun ν _ =>
    (integrable_line (γ := γ) hl hL hn μ ν).integral_prod_left
  refine h1.congr (ae_of_all _ fun k => ?_)
  simp only
  have h42 := integrand42_eq (γ := γ) one_pos hl (-1) (extMom n) k μ
  have hc : (((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (ofReal_ne_zero.2 (by positivity))
  rw [integrand42] at h42
  rw [smul_right_injective A hc h42, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hi : Integrable (fun w : ℝ × ℝ => (w.1 : ℂ) • bracket γ (-1) 1 lam (-k) 0 ν w.1 w.2)
    (volume.restrict unitSq) := integrableOn_bracket one_pos hl (-1) (-k) 0 ν
  rw [integral_smul, integral_bracket_eq one_pos hl, integral_const_mul_of_integrable hi]

end KarplusKroll
