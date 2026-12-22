/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.ImaginaryShift
public import KarplusKroll.Vertex
import KarplusKroll.ForMathlib.MeasureTheory.Integral.InvNormSq
import KarplusKroll.ForMathlib.MeasureTheory.Integral.RadialMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The outer loop

The outer loop of the diagrams IIc and IId contains the photon, with a Pauli–Villars regulator, the
electron with momentum `i N₁ - k`, and a third denominator `k² - 2i N₂·k + M` with `M > 0`. The loop
integral is done with Feynman parameters.

## Main statements

* `KarplusKroll.integrable_outer`, `KarplusKroll.integral_outer`: convergence and value of the loop
  integral, for numerators that are quadratic polynomials.
-/

public section

open Complex MeasureTheory Set
open scoped RealInnerProductSpace

namespace KarplusKroll

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A quadratic polynomial on `ℂ⁴` with vector coefficients. -/
@[ext] structure QuadPoly (F : Type*) where
  /-- The constant term. -/
  c0 : F
  /-- The linear coefficients. -/
  c1 : Fin 4 → F
  /-- The quadratic coefficients. -/
  c2 : Fin 4 → Fin 4 → F

namespace QuadPoly

/-- The value at `z`. -/
@[expose] noncomputable def eval (p : QuadPoly F) (z : Fin 4 → ℂ) : F :=
  p.c0 + ∑ i, z i • p.c1 i + ∑ i, ∑ j, (z i * z j) • p.c2 i j

/-- The trace of the quadratic part. -/
@[expose] noncomputable def trace (p : QuadPoly F) : F := ∑ i, p.c2 i i

lemma continuous_eval (p : QuadPoly F) : Continuous p.eval := by unfold eval; fun_prop

lemma exists_norm_eval_le (p : QuadPoly F) :
    ∃ C, ∀ k : E4, ‖p.eval fun i => (k i : ℂ)‖ ≤ C * (1 + ‖k‖ ^ 2) := by
  refine ⟨‖p.c0‖ + ∑ i, ‖p.c1 i‖ + ∑ i, ∑ j, ‖p.c2 i j‖, fun k => ?_⟩
  have hk : ∀ i, ‖(k i : ℂ)‖ ≤ ‖k‖ := fun i => by simpa using PiLp.norm_apply_le k i
  have h1 : ‖k‖ ≤ 1 + ‖k‖ ^ 2 := by nlinarith [sq_nonneg (‖k‖ - 1), sq_nonneg ‖k‖]
  have h0 : 1 ≤ 1 + ‖k‖ ^ 2 := by nlinarith [sq_nonneg ‖k‖]
  simp only [eval, add_mul, Finset.sum_mul]
  refine norm_add₃_le.trans (add_le_add_three ?_ ?_ ?_)
  · exact le_mul_of_one_le_right (norm_nonneg _) h0
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, mul_comm]
    gcongr
    exact (hk i).trans h1
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [norm_smul, mul_comm, norm_mul]
    gcongr
    calc ‖(k i : ℂ)‖ * ‖(k j : ℂ)‖ ≤ ‖k‖ * ‖k‖ := by gcongr <;> apply hk
      _ ≤ _ := by nlinarith

end QuadPoly

variable {N₁ N₂ : E4} {M lam L : ℝ}

/-- The combination of the external momenta after Feynman parametrization. -/
@[expose] noncomputable def outerN (N₁ N₂ : E4) (u v : ℝ) : E4 :=
  (u * v) • N₁ + (u * (1 - v)) • N₂

/-- The denominator `Δ` after the loop integration. The variable `s` is the square of the photon
mass. -/
@[expose] noncomputable def outerDelta (N₁ N₂ : E4) (M s u v : ℝ) : ℝ :=
  ‖outerN N₁ N₂ u v‖ ^ 2 + (u * (1 - v) * M + (1 - u) * s)

lemma feynmanDenom_shiftDen (N₁ N₂ k : E4) (M s u v : ℝ) :
    feynmanDenom (shiftDen N₁ 0 k) (shiftDen N₂ M k) ((‖k‖ ^ 2 + s : ℝ) : ℂ) u v
      = shiftDen (outerN N₁ N₂ u v) (u * (1 - v) * M + (1 - u) * s) k := by
  simp only [feynmanDenom, shiftDen, outerN, inner_add_left, real_inner_smul_left]
  push_cast; ring

private lemma loopBound (N₁ N₂ : E4) (hM : 0 < M) :
    LoopBound (shiftDen N₁ 0) (shiftDen N₂ M) (fun l => ‖l‖ ^ 2) (fun l => ‖l‖ ^ 2 + M) 1 := by
  have hpos : ∀ᵐ l : E4, 0 < ‖l‖ ^ 2 := by
    filter_upwards [Measure.ae_ne volume 0] with l hl
    have := norm_pos_iff.2 hl; positivity
  refine ⟨continuous_shiftDen _ _, continuous_shiftDen _ _, ?_, ?_, fun l r _ u _ v _ => ?_, ?_⟩
  · filter_upwards [hpos] with l hl
    rw [shiftDen_re, shiftDen_re, add_zero]; exact ⟨hl, by linarith⟩
  · filter_upwards [hpos] with l hl using ⟨hl, by linarith⟩
  · rw [one_mul]
    refine le_trans (le_of_eq ?_) (re_le_norm _)
    rw [re_feynmanDenom, ofReal_re, shiftDen_re, shiftDen_re, add_zero]
  · have h := EuclideanSpace.integrable_inv_norm_sub_sq_mul
      (a := (0 : E4)) (b := EuclideanSpace.single 0 1) (by
        intro h; have := congrArg (fun x : E4 => x 0) h; simp at this)
    -- compare with a product of two different poles
    obtain ⟨c, hc, hle⟩ : ∃ c, 0 < c ∧ ∀ l : E4, ‖l - EuclideanSpace.single 0 1‖ ^ 2
        ≤ c * (‖l‖ ^ 2 + M) := by
      refine ⟨2 + 2 / M, by positivity, fun l => ?_⟩
      have h1 : ‖l - EuclideanSpace.single 0 1‖ ≤ ‖l‖ + 1 := by
        simpa using norm_sub_le l (EuclideanSpace.single 0 1 : E4)
      have h2 : ‖l - EuclideanSpace.single 0 1‖ ^ 2 ≤ (‖l‖ + 1) ^ 2 := by gcongr
      have e : (2 + 2 / M) * (‖l‖ ^ 2 + M) = 2 * ‖l‖ ^ 2 + 2 * M + 2 / M * ‖l‖ ^ 2 + 2 := by
        field_simp; ring
      have h3 : 0 ≤ 2 / M * ‖l‖ ^ 2 := by positivity
      rw [e]; nlinarith [sq_nonneg (‖l‖ - 1)]
    refine (h.const_mul c).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [Measure.ae_ne volume 0,
      Measure.ae_ne volume (EuclideanSpace.single 0 1 : E4)] with l hl hl'
    have h1 := norm_pos_iff.2 hl
    have h2 := norm_pos_iff.2 (sub_ne_zero.2 hl')
    rw [Real.norm_of_nonneg (by positivity), sub_zero, ← mul_assoc]
    gcongr
    rw [mul_inv, mul_inv, mul_left_comm]
    gcongr
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm]
    exact hle l

private lemma norm_outerN_sq (N₁ N₂ : E4) (u v : ℝ) : ‖outerN N₁ N₂ u v‖ ^ 2
    = u ^ 2 * (v ^ 2 * ‖N₁‖ ^ 2 + (1 - v) ^ 2 * ‖N₂‖ ^ 2 + 2 * v * (1 - v) * ⟪N₁, N₂⟫) := by
  rw [outerN, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, mul_pow,
    mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp; ring

/-- `Δ` as a polynomial in the parameters. -/
lemma outerDelta_eq (N₁ N₂ : E4) (M s u v : ℝ) : outerDelta N₁ N₂ M s u v
    = u ^ 2 * (v ^ 2 * ‖N₁‖ ^ 2 + (1 - v) ^ 2 * ‖N₂‖ ^ 2 + 2 * v * (1 - v) * ⟪N₁, N₂⟫)
      + (u * (1 - v) * M + (1 - u) * s) := by
  rw [outerDelta, norm_outerN_sq]

/-- `Δ` is positive on the whole parameter region. -/
lemma outerDelta_pos (hN : N₁ ≠ 0) (hM : 0 < M) {s u v : ℝ} (hs : 0 < s)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) : 0 < outerDelta N₁ N₂ M s u v := by
  obtain ⟨hu0, hu1⟩ := hu; obtain ⟨hv0, hv1⟩ := hv
  have h1 : 0 ≤ 1 - u := by linarith
  have h2 : 0 ≤ 1 - v := by linarith
  have h3 : 0 ≤ u * (1 - v) * M := by positivity
  have h4 : 0 ≤ (1 - u) * s := by positivity
  rcases h1.eq_or_lt with h | h
  · rcases h2.eq_or_lt with h' | h'
    · have e1 : u = 1 := by linarith
      have e2 : v = 1 := by linarith
      have : 0 < ‖N₁‖ := norm_pos_iff.2 hN
      subst e1 e2
      simp only [outerDelta, outerN]; simp; positivity
    · have hu' : 0 < u := by linarith
      have : 0 < u * (1 - v) * M := by positivity
      rw [outerDelta]; positivity
  · have : 0 < (1 - u) * s := by positivity
    rw [outerDelta]; positivity

/-- The result of the loop integration, as a function of `w = (s, u, v)`. -/
@[expose] noncomputable def outerRes (N₁ N₂ : E4) (M : ℝ) (p : QuadPoly F) (w : ℝ × ℝ × ℝ) : F :=
  ((w.2.1 * (1 - w.2.1) : ℝ) : ℂ) •
    ((Real.pi ^ 2 * (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 ^ 2)⁻¹ : ℝ) : ℂ) •
        p.eval (fun i => I * outerN N₁ N₂ w.2.1 w.2.2 i)
  + ((w.2.1 * (1 - w.2.1) : ℝ) : ℂ) •
    ((Real.pi ^ 2 / 2 * (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2)⁻¹ : ℝ) : ℂ) • p.trace

private lemma integral_outer_fixed [CompleteSpace F] (hl : 0 < lam) (hM : 0 < M) (p : QuadPoly F)
    {w : ℝ × ℝ × ℝ} (hw : w ∈ paramBox lam L) :
    ∫ k : E4, paramKernel (shiftDen N₁ 0 k) (shiftDen N₂ M k) (‖k‖ ^ 2) w
        • p.eval (fun i => (k i : ℂ)) = outerRes N₁ N₂ M p w := by
  obtain ⟨s, u, v⟩ := w
  obtain ⟨⟨hs, -⟩, hu, hv⟩ := hw
  simp only at hs hu hv
  have hs0 : 0 < s := (by positivity : 0 < lam ^ 2).trans_le hs
  simp only [paramKernel, feynmanDenom_shiftDen, outerRes]
  rcases hu.2.eq_or_lt with h | h
  · subst h; simp
  have hm : 0 < u * (1 - v) * M + (1 - u) * s := by
    have h1 : 0 < (1 - u) * s := mul_pos (by simpa using h) hs0
    have h2 : 0 ≤ u * (1 - v) * M := mul_nonneg (mul_nonneg hu.1 (by linarith [hv.2])) hM.le
    linarith
  have hi : ∫ k : E4, (shiftDen (outerN N₁ N₂ u v) (u * (1 - v) * M + (1 - u) * s) k ^ 4)⁻¹
      • p.eval (fun i => (k i : ℂ)) = _ :=
    integral_shiftDen_smul_quadratic (N := outerN N₁ N₂ u v) hm p.c0 p.c1 p.c2
  have hΔ : outerDelta N₁ N₂ M s u v
      = ‖outerN N₁ N₂ u v‖ ^ 2 + (u * (1 - v) * M + (1 - u) * s) := rfl
  have hne : (outerDelta N₁ N₂ M s u v : ℂ) ≠ 0 := by
    rw [hΔ]; exact ofReal_ne_zero.2 (by positivity)
  simp only [mul_smul (6 * (u:ℂ) * (1 - u))]
  rw [integral_smul, hi, ← hΔ]
  change (6 * (u:ℂ) * (1 - u)) • ((Real.pi ^ 2 / (6 * (outerDelta N₁ N₂ M s u v : ℂ) ^ 2) : ℂ)
      • p.eval (fun i => I * outerN N₁ N₂ u v i)
    + (Real.pi ^ 2 / (12 * (outerDelta N₁ N₂ M s u v : ℂ)) : ℂ) • p.trace) = _
  rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  push_cast
  congr 2 <;> field_simp
  ring

private lemma outer_integrand_eq (p : QuadPoly F) (k : E4) :
    (photonReg lam L k * (shiftDen N₁ 0 k * shiftDen N₂ M k)⁻¹) • p.eval (fun i => (k i : ℂ))
      = ((shiftDen N₁ 0 k * shiftDen N₂ M k)⁻¹
        * ((‖k‖ ^ 2 + lam ^ 2)⁻¹ - (‖k‖ ^ 2 + L ^ 2)⁻¹ : ℝ)) • p.eval (fun i => (k i : ℂ)) := by
  rw [mul_comm, photonReg]

private lemma continuous_eval_coe (p : QuadPoly F) :
    Continuous fun k : E4 => p.eval fun i => (k i : ℂ) :=
  p.continuous_eval.comp (by fun_prop)

/-- The outer loop converges absolutely. -/
theorem integrable_outer [CompleteSpace F] (hl : 0 < lam) (hL : lam ≤ L) (hM : 0 < M)
    (p : QuadPoly F) :
    Integrable fun k : E4 => (photonReg lam L k * (shiftDen N₁ 0 k * shiftDen N₂ M k)⁻¹)
      • p.eval (fun i => (k i : ℂ)) := by
  obtain ⟨C, hC⟩ := p.exists_norm_eval_le
  simp only [outer_integrand_eq]
  exact integrable_loop hl hL (loopBound N₁ N₂ hM) (continuous_eval_coe p) hC

/-- The outer loop after the integration over the loop momentum. -/
theorem integral_outer [CompleteSpace F] (hl : 0 < lam) (hL : lam ≤ L) (hM : 0 < M)
    (p : QuadPoly F) :
    ∫ k : E4, (photonReg lam L k * (shiftDen N₁ 0 k * shiftDen N₂ M k)⁻¹)
      • p.eval (fun i => (k i : ℂ)) = ∫ w in paramBox lam L, outerRes N₁ N₂ M p w := by
  obtain ⟨C, hC⟩ := p.exists_norm_eval_le
  simp only [outer_integrand_eq]
  rw [integral_loop_eq hl hL (loopBound N₁ N₂ hM) (continuous_eval_coe p) hC]
  exact setIntegral_congr_fun (measurableSet_paramBox _ _)
    fun w hw => integral_outer_fixed hl hM p hw

/-- The result of the loop integration is continuous on the parameter region. -/
lemma continuousOn_outerRes (hN : N₁ ≠ 0) (hl : 0 < lam) (hM : 0 < M) (p : QuadPoly F) :
    ContinuousOn (outerRes N₁ N₂ M p) (paramBox lam L) := by
  have hne : ∀ w ∈ paramBox lam L, outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 ≠ 0 := fun w hw =>
    (outerDelta_pos hN hM ((by positivity : 0 < lam ^ 2).trans_le hw.1.1) hw.2.1 hw.2.2).ne'
  have hc : Continuous fun w : ℝ × ℝ × ℝ => outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 := by
    simp only [outerDelta_eq]; fun_prop
  have hp : Continuous fun w : ℝ × ℝ × ℝ => p.eval fun i => I * outerN N₁ N₂ w.2.1 w.2.2 i :=
    p.continuous_eval.comp (by simp only [outerN, PiLp.add_apply, PiLp.smul_apply]; fun_prop)
  have h1 : ContinuousOn (fun w : ℝ × ℝ × ℝ =>
      (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2 ^ 2)⁻¹) (paramBox lam L) :=
    (hc.pow 2).continuousOn.inv₀ fun w hw => pow_ne_zero _ (hne w hw)
  have h2 : ContinuousOn (fun w : ℝ × ℝ × ℝ =>
      (outerDelta N₁ N₂ M w.1 w.2.1 w.2.2)⁻¹) (paramBox lam L) := hc.continuousOn.inv₀ hne
  have h3 : Continuous fun w : ℝ × ℝ × ℝ => ((w.2.1 * (1 - w.2.1) : ℝ) : ℂ) := by fun_prop
  unfold outerRes
  exact (h3.continuousOn.smul ((continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul h1)).smul hp.continuousOn)).add
      (h3.continuousOn.smul ((continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul h2)).smul continuousOn_const))

end KarplusKroll
