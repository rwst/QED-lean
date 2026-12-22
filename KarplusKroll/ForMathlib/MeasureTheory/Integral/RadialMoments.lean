/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Radial integrals over Euclidean space and their first moments

## Main statements

* `EuclideanSpace.integral_apply_smul_norm`: a radial function has vanishing first moments.
* `EuclideanSpace.integral_apply_mul_apply_smul_norm`: its second moments are
  `∫ x_i x_j f(‖x‖) = δ_ij / d ∫ ‖x‖² f(‖x‖)`.
* `EuclideanSpace.integral_inv_norm_sq_add_pow_four`: for `Re D > 0`,
  `∫ (‖x‖² + D)⁻⁴ = π² / (6 D²)` over `ℝ⁴`.
* `EuclideanSpace.integral_norm_sq_mul_inv_norm_sq_add_pow_four`: for `Re D > 0`,
  `∫ ‖x‖² (‖x‖² + D)⁻⁴ = π² / (3 D)` over `ℝ⁴`.
-/

public section

open MeasureTheory Set Filter Topology

namespace EuclideanSpace

/-! ## Moments -/

section Moments

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma eq_zero_of_neg_eq {x : E} (h : -x = x) : x = 0 := by
  have h2 : (2:ℝ) • x = 0 := by rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel x
  simpa using h2

/-- The first moments of a radial function vanish. -/
theorem integral_apply_smul_norm (f : ℝ → E) (i : ι) :
    ∫ x : EuclideanSpace ℝ ι, x i • f ‖x‖ = 0 := by
  have h := integral_neg_eq_self (fun x : EuclideanSpace ℝ ι => x i • f ‖x‖) volume
  simp only [PiLp.neg_apply, neg_smul, norm_neg, integral_neg] at h
  exact eq_zero_of_neg_eq h

/-- Reflection in the `i`-th coordinate. -/
private noncomputable def flip [DecidableEq ι] (i : ι) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j =>
    if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private lemma flip_apply [DecidableEq ι] (i j : ι) (x : EuclideanSpace ℝ ι) :
    flip i x j = if j = i then - x j else x j := by
  simp only [flip, LinearIsometryEquiv.piLpCongrRight_apply]
  split_ifs <;> simp

private lemma integral_apply_mul_apply_of_ne (f : ℝ → E) {i j : ι} (hij : i ≠ j) :
    ∫ x : EuclideanSpace ℝ ι, (x i * x j) • f ‖x‖ = 0 := by
  classical
  have h := (flip i).measurePreserving.integral_comp (flip i).toHomeomorph.measurableEmbedding
    fun x : EuclideanSpace ℝ ι => (x i * x j) • f ‖x‖
  simp only [flip_apply, LinearIsometryEquiv.norm_map, ite_true, hij.symm, ite_false, neg_mul,
    neg_smul, integral_neg] at h
  exact eq_zero_of_neg_eq h

private lemma integral_apply_mul_self_eq (f : ℝ → E) (i j : ι) :
    ∫ x : EuclideanSpace ℝ ι, (x i * x i) • f ‖x‖
      = ∫ x : EuclideanSpace ℝ ι, (x j * x j) • f ‖x‖ := by
  classical
  let e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have h := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    fun x : EuclideanSpace ℝ ι => (x j * x j) • f ‖x‖
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have : e x j = x i := by simp [e, LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [this]

/-- If `‖x‖² f(‖x‖)` is integrable, then so are the functions `x_i x_j f(‖x‖)`. -/
lemma integrable_apply_mul_apply_smul_norm {f : ℝ → E}
    (hf : Integrable fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2 • f ‖x‖) (i j : ι) :
    Integrable fun x : EuclideanSpace ℝ ι => (x i * x j) • f ‖x‖ := by
  have hx : ∀ (x : EuclideanSpace ℝ ι) (k : ι), |x k| ≤ ‖x‖ := fun x k => by
    simpa using PiLp.norm_apply_le x k
  have e : (fun x : EuclideanSpace ℝ ι => (x i * x j) • f ‖x‖)
      = fun x => (x i * x j / ‖x‖ ^ 2) • (‖x‖ ^ 2 • f ‖x‖) := by
    funext x
    rcases eq_or_ne x 0 with rfl | h
    · simp
    · rw [smul_smul, div_mul_cancel₀ _ (by positivity)]
  rw [e]
  refine hf.bdd_smul 1 (Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
  refine div_le_one_of_le₀ ?_ (sq_nonneg _)
  rw [sq]; exact mul_le_mul (hx x i) (hx x j) (abs_nonneg _) (norm_nonneg _)

/-- The second moments of a radial function. -/
theorem integral_apply_mul_apply_smul_norm [DecidableEq ι] {f : ℝ → E}
    (hf : Integrable fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2 • f ‖x‖) (i j : ι) :
    ∫ x : EuclideanSpace ℝ ι, (x i * x j) • f ‖x‖ = if i = j then
      (Fintype.card ι : ℝ)⁻¹ • ∫ x : EuclideanSpace ℝ ι, ‖x‖ ^ 2 • f ‖x‖ else 0 := by
  split_ifs with hij
  · subst hij
    have : Nonempty ι := ⟨i⟩
    have hs : ∫ x : EuclideanSpace ℝ ι, ‖x‖ ^ 2 • f ‖x‖
        = ∑ j, ∫ x : EuclideanSpace ℝ ι, (x j * x j) • f ‖x‖ := by
      rw [← integral_finsetSum _ fun j _ => integrable_apply_mul_apply_smul_norm hf j j]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_smul]
      simp only [Real.norm_eq_abs, sq, abs_mul_abs_self]
    rw [hs, Finset.sum_congr rfl fun j _ => integral_apply_mul_self_eq f j i, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by simp)]
  · exact integral_apply_mul_apply_of_ne f hij

end Moments

/-! ## The integrals over `ℝ⁴` -/

private lemma finrank_four : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp

/-- `∫ f(‖x‖) = 2π² ∫₀^∞ r³ f(r) dr` over `ℝ⁴`. -/
theorem integral_fun_norm_fin_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x : EuclideanSpace ℝ (Fin 4), f ‖x‖
      = (2 * Real.pi ^ 2) • ∫ r in Ioi (0:ℝ), r ^ 3 • f r := by
  rw [integral_fun_norm_addHaar, finrank_four]
  have hv : (volume : Measure (EuclideanSpace ℝ (Fin 4))).real (Metric.ball 0 1)
      = Real.pi ^ 2 / 2 := by
    have hG : Real.Gamma ((4:ℝ) / 2 + 1) = 2 := by
      rw [show (4:ℝ) / 2 + 1 = (2:ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp
    have hs : √Real.pi ^ 4 = Real.pi ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat, hG, hs]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [hv, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1; push_cast; ring

variable {D : ℂ}

private lemma denom_re_pos (hD : 0 < D.re) (r : ℝ) : 0 < ((r:ℂ) ^ 2 + D).re := by
  have : ((r:ℂ) ^ 2 + D).re = r ^ 2 + D.re := by simp [← Complex.ofReal_pow]
  rw [this]; positivity

private lemma denom_ne (hD : 0 < D.re) (r : ℝ) : (r:ℂ) ^ 2 + D ≠ 0 :=
  Complex.ne_zero_of_re_pos (denom_re_pos hD r)

private lemma le_norm_denom (D : ℂ) (r : ℝ) :
    min 1 D.re * (1 + r ^ 2) ≤ ‖(r:ℂ) ^ 2 + D‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  have : ((r:ℂ) ^ 2 + D).re = r ^ 2 + D.re := by simp [← Complex.ofReal_pow]
  rw [this]
  nlinarith [min_le_left 1 D.re, min_le_right 1 D.re, sq_nonneg r]

/-- `(1 + ‖x‖²)⁻ⁿ` is integrable over `ℝ⁴` for `n > 2`. -/
lemma integrable_one_add_norm_sq_inv_pow {n : ℕ} (hn : 2 < n) :
    Integrable fun x : EuclideanSpace ℝ (Fin 4) => ((1 + ‖x‖ ^ 2) ^ n)⁻¹ := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 4)) (μ := volume)
    (r := 2 * n) (by rw [finrank_four]; have : (2:ℝ) < n := by exact_mod_cast hn
                     push_cast; linarith)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [show -(2 * (n:ℝ)) / 2 = -(n:ℝ) by ring, Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- For `2k + 4 < 2n` the function `‖x‖^(2k) (‖x‖² + D)^(-n)` is integrable over `ℝ⁴`. -/
lemma integrable_norm_sq_pow_mul_inv_pow (hD : 0 < D.re) {k n : ℕ} (h : k + 2 < n) :
    Integrable fun x : EuclideanSpace ℝ (Fin 4) =>
      ((‖x‖ : ℂ) ^ 2) ^ k * (((‖x‖ : ℂ) ^ 2 + D) ^ n)⁻¹ := by
  set m := min 1 D.re
  have hm : 0 < m := lt_min one_pos hD
  refine ((integrable_one_add_norm_sq_inv_pow (n := n - k) (by omega)).const_mul (m ^ n)⁻¹).mono'
    ?_ (Eventually.of_forall fun x => ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.mul (by fun_prop)
      (Continuous.inv₀ (by fun_prop) fun x => pow_ne_zero _ (denom_ne hD _)))
  · have hp : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [norm_mul, norm_inv, norm_pow, norm_pow, norm_pow, Complex.norm_real, norm_norm]
    have h1 : (‖x‖ ^ 2) ^ k ≤ (1 + ‖x‖ ^ 2) ^ k := by gcongr; linarith
    have h2 : (m * (1 + ‖x‖ ^ 2)) ^ n ≤ ‖(‖x‖ : ℂ) ^ 2 + D‖ ^ n := by
      gcongr; exact le_norm_denom D _
    calc (‖x‖ ^ 2) ^ k * (‖(‖x‖ : ℂ) ^ 2 + D‖ ^ n)⁻¹
        ≤ (1 + ‖x‖ ^ 2) ^ k * ((m * (1 + ‖x‖ ^ 2)) ^ n)⁻¹ := by gcongr
      _ = (m ^ n)⁻¹ * ((1 + ‖x‖ ^ 2) ^ (n - k))⁻¹ := by
        rw [mul_pow, ← Nat.sub_add_cancel (show k ≤ n by omega), pow_add (1 + ‖x‖ ^ 2)]
        simp only [Nat.sub_add_cancel (show k ≤ n by omega)]
        field_simp

private lemma hasDerivAt_ratio (hD : 0 < D.re) (r : ℝ) :
    HasDerivAt (fun r : ℝ => ((r:ℂ) ^ 2 / ((r:ℂ) ^ 2 + D)))
      (2 * r * D / ((r:ℂ) ^ 2 + D) ^ 2) r := by
  have h0 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := (hasDerivAt_id r).ofReal_comp
  have h := h0.pow 2
  refine (h.div (h.add_const D) (denom_ne hD r)).congr_deriv ?_
  simp only [Pi.pow_apply]; push_cast; ring

private lemma tendsto_ratio (D : ℂ) :
    Tendsto (fun r : ℝ => ((r:ℂ) ^ 2 / ((r:ℂ) ^ 2 + D))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun r : ℝ => D / (r:ℂ) ^ 2) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
    simpa [div_eq_mul_inv] using ((Complex.continuous_ofReal.tendsto 0).comp h).const_mul D
  have h1 : Tendsto (fun r : ℝ => (1 + D / (r:ℂ) ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using (h0.const_add 1).inv₀ (by simp)
  refine h1.congr' ((eventually_gt_atTop 0).mono fun r hr => ?_)
  have : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

/-- `∫ (‖x‖² + D)⁻⁴ = π² / (6 D²)` over `ℝ⁴`. -/
theorem integral_inv_norm_sq_add_pow_four (hD : 0 < D.re) :
    ∫ x : EuclideanSpace ℝ (Fin 4), (((‖x‖ : ℂ) ^ 2 + D) ^ 4)⁻¹ = Real.pi ^ 2 / (6 * D ^ 2) := by
  have hD' := Complex.ne_zero_of_re_pos hD
  have hi : Integrable fun x : EuclideanSpace ℝ (Fin 4) => (((‖x‖ : ℂ) ^ 2 + D) ^ 4)⁻¹ := by
    simpa using integrable_norm_sq_pow_mul_inv_pow hD (k := 0) (n := 4) (by norm_num)
  have hi' := (integrable_fun_norm_addHaar volume
    (f := fun r : ℝ => (((r:ℂ) ^ 2 + D) ^ 4)⁻¹)).1 hi
  rw [finrank_four] at hi'
  rw [integral_fun_norm_fin_four fun r : ℝ => (((r:ℂ) ^ 2 + D) ^ 4)⁻¹,
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun r : ℝ => (((r:ℂ) ^ 2 / ((r:ℂ) ^ 2 + D)) ^ 2 / 4
        - ((r:ℂ) ^ 2 / ((r:ℂ) ^ 2 + D)) ^ 3 / 6) / D ^ 2)
      (fun r _ => ?_) hi'
      ((((tendsto_ratio D).pow 2).div_const 4).sub (((tendsto_ratio D).pow 3).div_const 6)
        |>.div_const (D ^ 2))]
  · simp only [Complex.real_smul]; push_cast; simp; field_simp; norm_num
  · have h := hasDerivAt_ratio hD r
    have hne := denom_ne hD r
    refine ((((h.pow 2).div_const 4).sub ((h.pow 3).div_const 6)).div_const (D ^ 2)).congr_deriv ?_
    simp only [Complex.real_smul]; push_cast
    field_simp
    ring

/-- `∫ ‖x‖² (‖x‖² + D)⁻⁴ = π² / (3 D)` over `ℝ⁴`. -/
theorem integral_norm_sq_mul_inv_norm_sq_add_pow_four (hD : 0 < D.re) :
    ∫ x : EuclideanSpace ℝ (Fin 4), (‖x‖ : ℂ) ^ 2 * (((‖x‖ : ℂ) ^ 2 + D) ^ 4)⁻¹
      = Real.pi ^ 2 / (3 * D) := by
  have hD' := Complex.ne_zero_of_re_pos hD
  have hi : Integrable fun x : EuclideanSpace ℝ (Fin 4) =>
      (‖x‖ : ℂ) ^ 2 * (((‖x‖ : ℂ) ^ 2 + D) ^ 4)⁻¹ := by
    simpa using integrable_norm_sq_pow_mul_inv_pow hD (k := 1) (n := 4) (by norm_num)
  have hi' := (integrable_fun_norm_addHaar volume
    (f := fun r : ℝ => (r:ℂ) ^ 2 * (((r:ℂ) ^ 2 + D) ^ 4)⁻¹)).1 hi
  rw [finrank_four] at hi'
  rw [integral_fun_norm_fin_four fun r : ℝ => (r:ℂ) ^ 2 * (((r:ℂ) ^ 2 + D) ^ 4)⁻¹,
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun r : ℝ => ((r:ℂ) ^ 2 / ((r:ℂ) ^ 2 + D)) ^ 3 / (6 * D))
      (fun r _ => ?_) hi' (((tendsto_ratio D).pow 3).div_const (6 * D))]
  · simp only [Complex.real_smul]; push_cast; simp; field_simp; norm_num
  · have h := hasDerivAt_ratio hD r
    have hne := denom_ne hD r
    refine ((h.pow 3).div_const (6 * D)).congr_deriv ?_
    simp only [Complex.real_smul]; push_cast
    field_simp
    ring

end EuclideanSpace
