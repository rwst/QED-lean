/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.LoopShift
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Loop integrals with imaginary external momenta

The denominators of the outer loop are `k² - 2i N·k + m` with real `N ∈ ℝ⁴` and `m ≥ 0`: for an
electron with momentum `i n`, `‖n‖ = 1`, the propagator has the denominator
`(i n - k)² + 1 = k² - 2i n·k`. Completing the square shifts the contour in the direction of `N`.

## Main statements

* `KarplusKroll.integral_shiftDen_smul_quadratic`: the integral of a quadratic polynomial divided
  by `(k² - 2i N·k + m)⁴`.
-/

public section

open Complex MeasureTheory
open scoped RealInnerProductSpace

namespace KarplusKroll

/-- The denominator `k² - 2i N·k + m`. -/
@[expose] noncomputable def shiftDen (N : E4) (m : ℝ) (k : E4) : ℂ :=
  ((‖k‖ ^ 2 + m : ℝ) : ℂ) - 2 * I * (⟪N, k⟫ : ℝ)

@[simp] lemma shiftDen_re (N : E4) (m : ℝ) (k : E4) : (shiftDen N m k).re = ‖k‖ ^ 2 + m := by
  simp only [shiftDen, sub_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, re_ofNat, im_ofNat, mul_im]
  ring

@[simp] lemma shiftDen_im (N : E4) (m : ℝ) (k : E4) : (shiftDen N m k).im = -2 * ⟪N, k⟫ := by
  simp only [shiftDen, sub_im, ofReal_re, mul_re, I_re, I_im, ofReal_im, re_ofNat, im_ofNat, mul_im]
  ring

@[fun_prop]
lemma continuous_shiftDen (N : E4) (m : ℝ) : Continuous (shiftDen N m) := by
  unfold shiftDen; fun_prop

/-- A rotation that takes the fourth axis to the direction of `N`. -/
private lemma exists_rotation (N : E4) : ∃ R : E4 ≃ₗᵢ[ℝ] E4,
    ‖N‖ • R (EuclideanSpace.single 3 1) = N := by
  rcases eq_or_ne N 0 with rfl | h
  · exact ⟨LinearIsometryEquiv.refl ℝ E4, by simp⟩
  · have hN : ‖N‖ ≠ 0 := norm_ne_zero_iff.2 h
    set w : E4 := ‖N‖⁻¹ • N
    have hw : ‖(EuclideanSpace.single 3 1 : E4)‖ = ‖w‖ := by
      simp [w, norm_smul, inv_mul_cancel₀ hN]
    refine ⟨(ℝ ∙ ((EuclideanSpace.single 3 1 : E4) - w))ᗮ.reflection, ?_⟩
    rw [Submodule.reflection_sub hw, smul_smul, mul_inv_cancel₀ hN, one_smul]

private lemma inner_eq_sum (a x : E4) : ⟪a, x⟫ = ∑ i, a i * x i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

variable {N : E4} {m : ℝ}

private lemma shiftDen_rotate {R : E4 ≃ₗᵢ[ℝ] E4} (hR : ‖N‖ • R (EuclideanSpace.single 3 1) = N)
    (x : E4) : shiftDen N m (R x)
      = dot (mom (-‖N‖) x) (mom (-‖N‖) x) + ((‖N‖ ^ 2 + m : ℝ) : ℂ) := by
  have h1 : ⟪N, R x⟫ = ‖N‖ * x 3 := by
    conv_lhs => rw [← hR, inner_smul_left, R.inner_map_map]
    simp [EuclideanSpace.inner_single_left]
  have h2 := dot_mom (-‖N‖) x
  rw [shiftDen, h1, R.norm_map]
  push_cast at h2 ⊢
  linear_combination -h2

private lemma inner_rotate {R : E4 ≃ₗᵢ[ℝ] E4} (hR : ‖N‖ • R (EuclideanSpace.single 3 1) = N)
    (a x : E4) : ((⟪a, R x⟫ : ℝ) : ℂ)
      = ∑ i, (R.symm a i : ℂ) * mom (-‖N‖) x i + I * (⟪a, N⟫ : ℝ) := by
  have h1 : ⟪a, R x⟫ = ∑ i, R.symm a i * x i := by
    rw [← inner_eq_sum, ← R.inner_map_map (R.symm a) x, R.apply_symm_apply]
  have h2 : ⟪a, N⟫ = ‖N‖ * R.symm a 3 := by
    conv_lhs => rw [← hR, inner_smul_right, ← R.apply_symm_apply a, R.inner_map_map]
    simp [EuclideanSpace.inner_single_right]
  rw [h1, h2]
  simp only [mom, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  push_cast
  ring

/-- Numerators of at most quadratic growth are integrable against the fourth inverse power. -/
lemma integrable_shiftDen_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (hm : 0 < m)
    {p : E4 → F} (hp : Continuous p) {C : ℝ} (hC : ∀ k, ‖p k‖ ≤ C * (1 + ‖k‖ ^ 2)) :
    Integrable fun k : E4 => (shiftDen N m k ^ 4)⁻¹ • p k := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  set c := min 1 m
  have hc : 0 < c := lt_min one_pos hm
  have h1 := (EuclideanSpace.integrable_one_add_norm_sq_inv_pow (n := 3) (by norm_num)).const_mul
    ((c ^ 4)⁻¹ * C)
  have hne : ∀ k, shiftDen N m k ≠ 0 := fun k h => by
    have := congrArg re h; rw [shiftDen_re, zero_re] at this; nlinarith [sq_nonneg ‖k‖]
  refine h1.mono' (Continuous.aestronglyMeasurable
    ((((continuous_shiftDen N m).pow 4).inv₀ fun k => pow_ne_zero _ (hne k)).smul hp))
    (ae_of_all _ fun k => ?_)
  have hk : c * (1 + ‖k‖ ^ 2) ≤ ‖shiftDen N m k‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [shiftDen_re]
    nlinarith [min_le_left 1 m, min_le_right 1 m, sq_nonneg ‖k‖,
      mul_le_mul_of_nonneg_right (min_le_left 1 m) (sq_nonneg ‖k‖)]
  rw [norm_smul, norm_inv, norm_pow]
  calc (‖shiftDen N m k‖ ^ 4)⁻¹ * ‖p k‖
      ≤ ((c * (1 + ‖k‖ ^ 2)) ^ 4)⁻¹ * (C * (1 + ‖k‖ ^ 2)) := by gcongr; exact hC k
    _ = (c ^ 4)⁻¹ * C * ((1 + ‖k‖ ^ 2) ^ 3)⁻¹ := by field_simp

section moments

variable (hm : 0 < m)
include hm

private lemma integrable_one' : Integrable fun k : E4 => (shiftDen N m k ^ 4)⁻¹ := by
  simpa using integrable_shiftDen_smul (N := N) hm (p := fun _ => (1:ℂ)) continuous_const (C := 1)
    fun k => by simp

private lemma integrable_inner (a : E4) :
    Integrable fun k : E4 => (shiftDen N m k ^ 4)⁻¹ * ((⟪a, k⟫ : ℝ) : ℂ) := by
  refine integrable_shiftDen_smul (N := N) hm (p := fun k => ((⟪a, k⟫ : ℝ) : ℂ))
    (by fun_prop) (C := ‖a‖) fun k => ?_
  rw [Complex.norm_real]
  refine (norm_inner_le_norm a k).trans ?_
  gcongr; nlinarith [sq_nonneg (‖k‖ - 1), sq_nonneg ‖k‖]

private lemma integrable_inner_mul_inner (a b : E4) :
    Integrable fun k : E4 => (shiftDen N m k ^ 4)⁻¹ * (((⟪a, k⟫ : ℝ) : ℂ) * ((⟪b, k⟫ : ℝ) : ℂ)) := by
  refine integrable_shiftDen_smul (N := N) hm
    (p := fun k => ((⟪a, k⟫ : ℝ) : ℂ) * ((⟪b, k⟫ : ℝ) : ℂ))
    (by fun_prop) (C := ‖a‖ * ‖b‖) fun k => ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real]
  calc _ ≤ (‖a‖ * ‖k‖) * (‖b‖ * ‖k‖) := by
        gcongr <;> exact norm_inner_le_norm _ _
    _ = ‖a‖ * ‖b‖ * ‖k‖ ^ 2 := by ring
    _ ≤ _ := by gcongr; linarith

private lemma cond : (-‖N‖) ^ 2 < (((‖N‖ ^ 2 + m : ℝ) : ℂ)).re := by
  rw [ofReal_re]; nlinarith

/-- `∫ (k² - 2i N·k + m)⁻⁴ = π² / 6Δ²` with `Δ = N² + m`. -/
lemma integral_shiftDen :
    ∫ k : E4, (shiftDen N m k ^ 4)⁻¹ = Real.pi ^ 2 / (6 * ((‖N‖ ^ 2 + m : ℝ) : ℂ) ^ 2) := by
  obtain ⟨R, hR⟩ := exists_rotation N
  rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
  simp only [shiftDen_rotate hR]
  exact integral_inv_dot_mom (cond hm)

/-- The first moments. -/
lemma integral_shiftDen_mul_inner (a : E4) :
    ∫ k : E4, (shiftDen N m k ^ 4)⁻¹ * ((⟪a, k⟫ : ℝ) : ℂ)
      = Real.pi ^ 2 / (6 * ((‖N‖ ^ 2 + m : ℝ) : ℂ) ^ 2) * (I * (⟪a, N⟫ : ℝ)) := by
  obtain ⟨R, hR⟩ := exists_rotation N
  rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
  simp only [shiftDen_rotate hR, inner_rotate hR]
  have h := integral_inv_dot_mom_smul_quadratic (cond (N := N) hm) (I * (⟪a, N⟫ : ℝ) : ℂ)
    (fun i => (R.symm a i : ℂ)) (fun _ _ => 0)
  simp only [smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [mul_comm]; ring_nf

/-- The second moments. -/
lemma integral_shiftDen_mul_inner_mul_inner (a b : E4) :
    ∫ k : E4, (shiftDen N m k ^ 4)⁻¹ * (((⟪a, k⟫ : ℝ) : ℂ) * ((⟪b, k⟫ : ℝ) : ℂ))
      = Real.pi ^ 2 / (6 * ((‖N‖ ^ 2 + m : ℝ) : ℂ) ^ 2) * ((I * (⟪a, N⟫ : ℝ)) * (I * (⟪b, N⟫ : ℝ)))
        + Real.pi ^ 2 / (12 * ((‖N‖ ^ 2 + m : ℝ) : ℂ)) * (⟪a, b⟫ : ℝ) := by
  obtain ⟨R, hR⟩ := exists_rotation N
  rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
  simp only [shiftDen_rotate hR, inner_rotate hR]
  have h := integral_inv_dot_mom_smul_quadratic (cond (N := N) hm)
    ((I * (⟪a, N⟫ : ℝ)) * (I * (⟪b, N⟫ : ℝ)) : ℂ)
    (fun i => (R.symm a i : ℂ) * (I * (⟪b, N⟫ : ℝ)) + (R.symm b i : ℂ) * (I * (⟪a, N⟫ : ℝ)))
    (fun i j => (R.symm a i : ℂ) * (R.symm b j : ℂ))
  have e : ⟪a, b⟫ = ∑ i, R.symm a i * R.symm b i := by
    rw [← inner_eq_sum, R.symm.inner_map_map]
  rw [e]; push_cast
  simp only [smul_eq_mul] at h
  push_cast at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Fin.sum_univ_four]; ring

end moments

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The loop integral of a quadratic polynomial with vector coefficients: the polynomial at
`k = iN`, plus its trace part. -/
theorem integral_shiftDen_smul_quadratic [CompleteSpace F] (hm : 0 < m) (X : F)
    (Y : Fin 4 → F) (Z : Fin 4 → Fin 4 → F) :
    ∫ k : E4, (shiftDen N m k ^ 4)⁻¹
        • (X + ∑ i, (k i : ℂ) • Y i + ∑ i, ∑ j, ((k i : ℂ) * (k j : ℂ)) • Z i j)
      = (Real.pi ^ 2 / (6 * ((‖N‖ ^ 2 + m : ℝ) : ℂ) ^ 2) : ℂ)
          • (X + ∑ i, (I * N i) • Y i + ∑ i, ∑ j, ((I * N i) * (I * N j)) • Z i j)
        + (Real.pi ^ 2 / (12 * ((‖N‖ ^ 2 + m : ℝ) : ℂ)) : ℂ) • ∑ i, Z i i := by
  have e : ∀ (i : Fin 4) (x : E4), ⟪(EuclideanSpace.single i 1 : E4), x⟫ = x i := fun i x => by
    simp [EuclideanSpace.inner_single_left]
  have h0 := integrable_one' (N := N) hm
  have h1 := fun i => integrable_inner (N := N) hm (EuclideanSpace.single i 1)
  have h2 := fun i j => integrable_inner_mul_inner (N := N) hm (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)
  have g1 := fun i => integral_shiftDen_mul_inner (N := N) hm (EuclideanSpace.single i 1)
  have g2 := fun i j => integral_shiftDen_mul_inner_mul_inner (N := N) hm
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simp only [e] at h1 h2 g1 g2
  simp only [smul_add, Finset.smul_sum, smul_smul]
  rw [integral_add, integral_add, integral_finsetSum, integral_finsetSum]
  · simp only [integral_smul_const, integral_shiftDen hm, g1, add_assoc]
    congr 2
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (h2 i j).smul_const _]
    simp only [integral_smul_const, g2, add_smul, Finset.sum_add_distrib]
    congr 1
    simp [PiLp.single_apply, apply_ite, ite_smul]
  · exact fun i _ => integrable_finsetSum _ fun j _ => (h2 i j).smul_const _
  · exact fun i _ => (h1 i).smul_const _
  · exact h0.smul_const _
  · exact integrable_finsetSum _ fun i _ => (h1 i).smul_const _
  · exact (h0.smul_const _).add (integrable_finsetSum _ fun i _ => (h1 i).smul_const _)
  · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (h2 i j).smul_const _

end KarplusKroll
