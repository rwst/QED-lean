/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.Scales
import KarplusKroll.ForMathlib.MeasureTheory.Integral.EuclideanLine
public import KarplusKroll.ForMathlib.MeasureTheory.Integral.RadialMoments
import TauCeti.Analysis.Contour.HorizontalLineShift
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Moving the loop momentum into the complex domain

The electron at rest has an imaginary fourth component, so the shift that completes the square in
the one-loop integral is complex. Its imaginary part is a shift of the contour of the fourth
component.

## Main statements

Let `z = mom t x`, that is `z = x + (𝟎, it)` with `x ∈ ℝ⁴`, and let `t² < Re D`. Then, over `ℝ⁴`,

* `KarplusKroll.integral_inv_dot_mom`: `∫ (z² + D)⁻⁴ = π²/(6D²)`.
* `KarplusKroll.integral_inv_dot_mom_mul_apply`: `∫ z_i (z² + D)⁻⁴ = 0`.
* `KarplusKroll.integral_inv_dot_mom_mul_apply_mul_apply`: `∫ z_i z_j (z² + D)⁻⁴ = δ_ij π²/(12D)`.
* `KarplusKroll.integral_inv_dot_mom_smul_quadratic`: the same for a quadratic polynomial in `z`
  with vector coefficients.
-/

public section

open Complex MeasureTheory Set Filter Topology

namespace KarplusKroll

/-! ## One variable -/

/-- The integrand on a line parallel to the fourth axis. -/
private noncomputable def lineF (c₀ c₁ c₂ E z : ℂ) : ℂ :=
  ((z ^ 2 + E) ^ 4)⁻¹ * (c₀ + c₁ * z + c₂ * z ^ 2)

variable {c₀ c₁ c₂ E : ℂ} {δ : ℝ}

private lemma re_line (E : ℂ) (x y : ℝ) : (((x:ℂ) + y * I) ^ 2 + E).re = x ^ 2 - y ^ 2 + E.re := by
  simp [sq]

private lemma norm_lineF_le (hδ : 0 < δ) : ∃ C, ∀ x y : ℝ, y ^ 2 + δ ≤ E.re →
    ‖lineF c₀ c₁ c₂ E (x + y * I)‖ ≤ C * (1 + x ^ 2)⁻¹ := by
  set m := min 1 δ
  have hm : 0 < m := lt_min one_pos hδ
  set C := ‖c₀‖ + ‖c₁‖ + ‖c₂‖
  set K := 1 + |E.re|
  refine ⟨C * K * (m ^ 4)⁻¹, fun x y hy => ?_⟩
  have hp : 0 < 1 + x ^ 2 := by positivity
  set z : ℂ := x + y * I with hz
  have hre : m * (1 + x ^ 2) ≤ ‖z ^ 2 + E‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [hz, re_line]
    nlinarith [min_le_left 1 δ, min_le_right 1 δ, sq_nonneg x]
  have hzn : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; simp [hz]; ring
  have hz1 : 1 + ‖z‖ ^ 2 ≤ K * (1 + x ^ 2) := by
    rw [hzn]; nlinarith [le_abs_self E.re, abs_nonneg E.re, sq_nonneg x]
  have hn : ‖c₀ + c₁ * z + c₂ * z ^ 2‖ ≤ C * (1 + ‖z‖ ^ 2) := by
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    nlinarith [norm_nonneg c₀, norm_nonneg c₁, norm_nonneg c₂, sq_nonneg (‖z‖ - 1),
      norm_nonneg z, sq_nonneg ‖z‖, mul_nonneg (norm_nonneg c₁) (sq_nonneg (‖z‖ - 1)),
      mul_nonneg (norm_nonneg c₁) (sq_nonneg ‖z‖), mul_nonneg (norm_nonneg c₀) (sq_nonneg ‖z‖)]
  rw [lineF, norm_mul, norm_inv, norm_pow]
  calc (‖z ^ 2 + E‖ ^ 4)⁻¹ * ‖c₀ + c₁ * z + c₂ * z ^ 2‖
      ≤ ((m * (1 + x ^ 2)) ^ 4)⁻¹ * (C * (K * (1 + x ^ 2))) := by
        gcongr; exact hn.trans (by gcongr)
    _ = C * K * (m ^ 4)⁻¹ * ((1 + x ^ 2) ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ := by field_simp
    _ ≤ C * K * (m ^ 4)⁻¹ * 1 * (1 + x ^ 2)⁻¹ := by
        gcongr
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg x]))
    _ = _ := by ring

private lemma line_ne (hδ : 0 < δ) {z : ℂ} (hz : z.im ^ 2 + δ ≤ E.re) : z ^ 2 + E ≠ 0 := by
  refine ne_zero_of_re_pos ?_
  rw [← re_add_im z, re_line]; nlinarith [sq_nonneg z.re]

private lemma integrable_lineF (hδ : 0 < δ) {y : ℝ} (hy : y ^ 2 + δ ≤ E.re) :
    Integrable fun x : ℝ => lineF c₀ c₁ c₂ E (x + y * I) := by
  obtain ⟨C, hC⟩ := norm_lineF_le (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (E := E) hδ
  refine (integrable_inv_one_add_sq.const_mul C).mono' ?_ (ae_of_all _ fun x => hC x y hy)
  refine Continuous.aestronglyMeasurable (Continuous.mul (Continuous.inv₀ (by fun_prop)
    fun x => pow_ne_zero _ (line_ne hδ (by simpa using hy))) (by fun_prop))

private lemma integral_lineF_of_le (hδ : 0 < δ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ y ∈ Icc a b, y ^ 2 + δ ≤ E.re) :
    ∫ x : ℝ, lineF c₀ c₁ c₂ E (x + b * I) = ∫ x : ℝ, lineF c₀ c₁ c₂ E (x + a * I) := by
  obtain ⟨C, hC⟩ := norm_lineF_le (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (E := E) hδ
  have hd : ∀ z : ℂ, z.im ∈ Icc a b → DifferentiableAt ℂ (lineF c₀ c₁ c₂ E) z := fun z hz => by
    unfold lineF
    exact DifferentiableAt.mul (DifferentiableAt.inv (by fun_prop)
      (pow_ne_zero _ (line_ne hδ (h _ hz)))) (by fun_prop)
  refine TauCeti.Contour.integral_horizontal_eq_of_norm_le hab
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z ⟨hz.1.le, hz.2.le⟩).differentiableWithinAt)
    (integrable_lineF hδ (h a ⟨le_rfl, hab⟩)) (integrable_lineF hδ (h b ⟨hab, le_rfl⟩))
    (B := fun T => C * (1 + T ^ 2)⁻¹) ?_ ?_
  · have hp : Tendsto (fun T : ℝ ↦ 1 + T ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    simpa using (tendsto_inv_atTop_zero.comp hp).const_mul C
  · refine Eventually.of_forall fun T y hy => ⟨hC T y (h y hy), ?_⟩
    simpa using hC (-T) y (h y hy)

private lemma integral_lineF {t : ℝ} (h : t ^ 2 < E.re) :
    ∫ x : ℝ, lineF c₀ c₁ c₂ E (x + t * I) = ∫ x : ℝ, lineF c₀ c₁ c₂ E x := by
  have hδ : 0 < E.re - t ^ 2 := by linarith
  rcases le_total 0 t with ht | ht
  · simpa using integral_lineF_of_le (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (E := E) hδ ht
      fun y hy => by nlinarith [hy.1, hy.2]
  · simpa using (integral_lineF_of_le (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) (E := E) hδ ht
      fun y hy => by nlinarith [hy.1, hy.2]).symm

/-! ## Four variables -/

variable {D : ℂ} {t : ℝ}

/-- The denominator after completing the square, on the shifted contour. -/
lemma le_norm_dot_mom (D : ℂ) (t : ℝ) (x : E4) :
    min 1 (D.re - t ^ 2) * (1 + ‖x‖ ^ 2) ≤ ‖dot (mom t x) (mom t x) + D‖ := by
  refine le_trans ?_ (re_le_norm _)
  have h : dot (mom t x) (mom t x) + D = (‖x‖ ^ 2 - t ^ 2 : ℝ) + 2 * I * t * x 3 + D := by
    have := dot_mom t x
    push_cast at this ⊢; linear_combination this
  have h' : (dot (mom t x) (mom t x) + D).re = ‖x‖ ^ 2 - t ^ 2 + D.re := by
    rw [h]; simp [-ofReal_sub, -ofReal_pow]
  rw [h']
  nlinarith [min_le_left 1 (D.re - t ^ 2), min_le_right 1 (D.re - t ^ 2), sq_nonneg ‖x‖]

lemma dot_mom_add_ne_zero (h : t ^ 2 < D.re) (x : E4) : dot (mom t x) (mom t x) + D ≠ 0 := by
  have hm : 0 < min 1 (D.re - t ^ 2) := lt_min one_pos (by linarith)
  exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (le_norm_dot_mom D t x))

lemma continuous_mom (t : ℝ) : Continuous (mom t) := by
  unfold mom; fun_prop

lemma continuous_dot_mom (t : ℝ) : Continuous fun x => dot (mom t x) (mom t x) := by
  have := continuous_mom t
  unfold dot; fun_prop

/-- Numerators of at most quadratic growth are integrable against the fourth inverse power. -/
lemma integrable_inv_dot_mom_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (h : t ^ 2 < D.re) {p : E4 → F} (hp : Continuous p) {C : ℝ}
    (hC : ∀ x, ‖p x‖ ≤ C * (1 + ‖x‖ ^ 2)) :
    Integrable fun x : E4 => ((dot (mom t x) (mom t x) + D) ^ 4)⁻¹ • p x := by
  set m := min 1 (D.re - t ^ 2)
  have hm : 0 < m := lt_min one_pos (by linarith)
  refine ((EuclideanSpace.integrable_one_add_norm_sq_inv_pow (n := 3) (by norm_num)).const_mul
    ((m ^ 4)⁻¹ * C)).mono' ?_ (ae_of_all _ fun x => ?_)
  · have := continuous_dot_mom t
    exact (Continuous.smul (Continuous.inv₀ (by fun_prop)
      fun x => pow_ne_zero _ (dot_mom_add_ne_zero h x)) hp).aestronglyMeasurable
  · have hx : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [norm_smul, norm_inv, norm_pow]
    calc (‖dot (mom t x) (mom t x) + D‖ ^ 4)⁻¹ * ‖p x‖
        ≤ ((m * (1 + ‖x‖ ^ 2)) ^ 4)⁻¹ * (C * (1 + ‖x‖ ^ 2)) := by
          gcongr
          · exact le_norm_dot_mom D t x
          · exact hC x
      _ = _ := by field_simp

/-- `mom t` on a line parallel to the fourth axis. -/
private lemma mom_insertNth (t s : ℝ) (y : Fin 3 → ℝ) :
    mom t (WithLp.toLp 2 ((3 : Fin 4).insertNth s y))
      = (3 : Fin 4).insertNth ((s:ℂ) + t * I) fun i => (y i : ℂ) := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove (3 : Fin 4) i with rfl | ⟨j, rfl⟩
  · simp [mom, mul_comm]
  · simp [mom, Fin.succAbove_ne]

/-- The contour shift for numerators that are quadratic polynomials in the fourth component. -/
private lemma integral_shift (h : t ^ 2 < D.re) {p : (Fin 4 → ℂ) → ℂ}
    (hq : ∀ y : Fin 3 → ℂ, ∃ c₀ c₁ c₂ : ℂ, ∀ z,
      p ((3 : Fin 4).insertNth z y) = c₀ + c₁ * z + c₂ * z ^ 2)
    (hi : ∀ s : ℝ, s ^ 2 < D.re →
      Integrable fun x : E4 => ((dot (mom s x) (mom s x) + D) ^ 4)⁻¹ • p (mom s x)) :
    ∫ x : E4, ((dot (mom t x) (mom t x) + D) ^ 4)⁻¹ • p (mom t x)
      = ∫ x : E4, ((dot (mom 0 x) (mom 0 x) + D) ^ 4)⁻¹ • p (mom 0 x) := by
  refine EuclideanSpace.integral_congr_insertNth 3 (hi t h)
    (hi 0 (by nlinarith [sq_nonneg t])) fun y => ?_
  obtain ⟨c₀, c₁, c₂, hc⟩ := hq fun i => (y i : ℂ)
  set E : ℂ := ∑ i, (y i : ℂ) ^ 2 + D with hE
  have hd : ∀ z : ℂ, dot ((3 : Fin 4).insertNth z fun i => (y i : ℂ))
      ((3 : Fin 4).insertNth z fun i => (y i : ℂ)) + D = z ^ 2 + E := fun z => by
    rw [dot, Fin.sum_univ_succAbove _ (3 : Fin 4)]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hE]
    simp only [sq]; ring
  have hEr : t ^ 2 < E.re := by
    have : E.re = ∑ i, y i ^ 2 + D.re := by simp [hE, ← ofReal_pow]
    rw [this]
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (y i)
    linarith
  have key : ∀ s r : ℝ, ((dot (mom s (WithLp.toLp 2 ((3 : Fin 4).insertNth r y)))
      (mom s (WithLp.toLp 2 ((3 : Fin 4).insertNth r y))) + D) ^ 4)⁻¹
      • p (mom s (WithLp.toLp 2 ((3 : Fin 4).insertNth r y))) = lineF c₀ c₁ c₂ E (r + s * I) :=
    fun s r => by rw [mom_insertNth, hd, hc]; rfl
  refine (integral_congr_ae (ae_of_all _ (key t))).trans ?_
  refine Eq.trans ?_ (integral_congr_ae (ae_of_all _ (key 0))).symm
  simpa using integral_lineF (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) hEr

/-- The components of `mom t x` grow at most linearly. -/
lemma norm_mom_le (t : ℝ) (x : E4) (i : Fin 4) : ‖mom t x i‖ ≤ (1 + |t|) * (1 + ‖x‖) := by
  have h1 : ‖(x i : ℂ)‖ ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
  have h2 : ‖(if i = 3 then I * t else 0 : ℂ)‖ ≤ |t| := by split_ifs <;> simp
  refine (norm_add_le _ _).trans ?_
  nlinarith [norm_nonneg x, abs_nonneg t]

private lemma mom_zero_left (x : E4) (i : Fin 4) : mom 0 x i = x i := by simp [mom]

private lemma dot_mom_zero_left (x : E4) : dot (mom 0 x) (mom 0 x) = (‖x‖ : ℂ) ^ 2 := by
  simpa using dot_mom 0 x

private lemma integrable_one (h : t ^ 2 < D.re) :
    Integrable fun x : E4 => ((dot (mom t x) (mom t x) + D) ^ 4)⁻¹ • (1 : ℂ) :=
  integrable_inv_dot_mom_smul h continuous_const (C := 1) fun x => by
    simp only [norm_one]; nlinarith [sq_nonneg ‖x‖]

private lemma integrable_apply (h : t ^ 2 < D.re) (i : Fin 4) :
    Integrable fun x : E4 => ((dot (mom t x) (mom t x) + D) ^ 4)⁻¹ • mom t x i :=
  integrable_inv_dot_mom_smul h (C := (1 + |t|) * 2)
    ((continuous_apply i).comp (continuous_mom t)) fun x => (norm_mom_le t x i).trans (by
      rw [mul_assoc]; gcongr; nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg ‖x‖])

private lemma integrable_apply_mul_apply (h : t ^ 2 < D.re) (i j : Fin 4) :
    Integrable fun x : E4 =>
      ((dot (mom t x) (mom t x) + D) ^ 4)⁻¹ • (mom t x i * mom t x j) :=
  integrable_inv_dot_mom_smul h (C := (1 + |t|) ^ 2 * 2)
    (((continuous_apply i).comp (continuous_mom t)).mul
      ((continuous_apply j).comp (continuous_mom t))) fun x => by
    rw [norm_mul]
    calc ‖mom t x i‖ * ‖mom t x j‖ ≤ ((1 + |t|) * (1 + ‖x‖)) * ((1 + |t|) * (1 + ‖x‖)) :=
          mul_le_mul (norm_mom_le t x i) (norm_mom_le t x j) (norm_nonneg _) (by positivity)
      _ = (1 + |t|) ^ 2 * (1 + ‖x‖) ^ 2 := by ring
      _ ≤ (1 + |t|) ^ 2 * 2 * (1 + ‖x‖ ^ 2) := by
          rw [mul_assoc]; gcongr; nlinarith [sq_nonneg (‖x‖ - 1)]

/-- The integral of `(z² + D)⁻⁴` over a shifted contour does not depend on the shift. -/
theorem integral_inv_dot_mom (h : t ^ 2 < D.re) :
    ∫ x : E4, ((dot (mom t x) (mom t x) + D) ^ 4)⁻¹ = Real.pi ^ 2 / (6 * D ^ 2) := by
  have := integral_shift (p := fun _ => 1) h (fun _ => ⟨1, 0, 0, by simp⟩)
    fun s hs => integrable_one hs
  simp only [smul_eq_mul, mul_one, dot_mom_zero_left] at this
  rw [this, EuclideanSpace.integral_inv_norm_sq_add_pow_four (by nlinarith [sq_nonneg t])]

/-- The first moments of `(z² + D)⁻⁴` over a shifted contour vanish. -/
theorem integral_inv_dot_mom_mul_apply (h : t ^ 2 < D.re) (i : Fin 4) :
    ∫ x : E4, ((dot (mom t x) (mom t x) + D) ^ 4)⁻¹ * mom t x i = 0 := by
  have := integral_shift (p := fun z => z i) h (fun y => by
    rcases Fin.eq_self_or_eq_succAbove (3 : Fin 4) i with rfl | ⟨j, rfl⟩
    · exact ⟨0, 1, 0, by simp⟩
    · exact ⟨y j, 0, 0, by simp⟩) fun s hs => integrable_apply hs i
  simp only [smul_eq_mul, dot_mom_zero_left, mom_zero_left] at this
  rw [this, ← EuclideanSpace.integral_apply_smul_norm (fun r : ℝ => (((r:ℂ) ^ 2 + D) ^ 4)⁻¹) i]
  simp only [real_smul, mul_comm]

/-- The second moments of `(z² + D)⁻⁴` over a shifted contour. -/
theorem integral_inv_dot_mom_mul_apply_mul_apply (h : t ^ 2 < D.re) (i j : Fin 4) :
    ∫ x : E4, ((dot (mom t x) (mom t x) + D) ^ 4)⁻¹ * (mom t x i * mom t x j)
      = if i = j then Real.pi ^ 2 / (12 * D) else 0 := by
  have hD : 0 < D.re := by nlinarith [sq_nonneg t]
  have := integral_shift (p := fun z => z i * z j) h (fun y => by
    rcases Fin.eq_self_or_eq_succAbove (3 : Fin 4) i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove (3 : Fin 4) j with rfl | ⟨j, rfl⟩
    · exact ⟨0, 0, 1, by simp [sq]⟩
    · exact ⟨0, y j, 0, by simp [mul_comm]⟩
    · exact ⟨0, y i, 0, by simp⟩
    · exact ⟨y i * y j, 0, 0, by simp⟩) fun s hs => integrable_apply_mul_apply hs i j
  simp only [smul_eq_mul, dot_mom_zero_left, mom_zero_left] at this
  have hi : Integrable fun x : E4 => ‖x‖ ^ 2 • (((‖x‖ : ℂ) ^ 2 + D) ^ 4)⁻¹ := by
    simpa using EuclideanSpace.integrable_norm_sq_pow_mul_inv_pow hD (k := 1) (n := 4) (by norm_num)
  have hm := EuclideanSpace.integral_apply_mul_apply_smul_norm
    (f := fun r : ℝ => (((r:ℂ) ^ 2 + D) ^ 4)⁻¹) hi i j
  simp only [real_smul, ofReal_mul, ofReal_pow,
    EuclideanSpace.integral_norm_sq_mul_inv_norm_sq_add_pow_four hD, Fintype.card_fin] at hm
  rw [this]
  simp only [mul_comm] at hm ⊢
  rw [hm]
  refine if_congr Iff.rfl ?_ rfl
  push_cast
  ring

section Vector

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The loop integral of a quadratic polynomial with vector coefficients. -/
theorem integral_inv_dot_mom_smul_quadratic [CompleteSpace F] (h : t ^ 2 < D.re) (X : F)
    (Y : Fin 4 → F) (Z : Fin 4 → Fin 4 → F) :
    ∫ x : E4, ((dot (mom t x) (mom t x) + D) ^ 4)⁻¹
        • (X + ∑ i, mom t x i • Y i + ∑ i, ∑ j, (mom t x i * mom t x j) • Z i j)
      = (Real.pi ^ 2 / (6 * D ^ 2) : ℂ) • X + (Real.pi ^ 2 / (12 * D) : ℂ) • ∑ i, Z i i := by
  have h0 := integrable_one h
  have h1 := integrable_apply h
  have h2 := integrable_apply_mul_apply h
  simp only [smul_eq_mul, mul_one] at h0 h1 h2
  simp only [smul_add, Finset.smul_sum, smul_smul]
  rw [integral_add, integral_add, integral_finsetSum, integral_finsetSum]
  · simp only [integral_smul_const, integral_inv_dot_mom h, integral_inv_dot_mom_mul_apply h,
      zero_smul, Finset.sum_const_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (h2 i j).smul_const _]
    simp [integral_smul_const, integral_inv_dot_mom_mul_apply_mul_apply h, ite_smul]
  · exact fun i _ => integrable_finsetSum _ fun j _ => (h2 i j).smul_const _
  · exact fun i _ => (h1 i).smul_const _
  · exact h0.smul_const _
  · exact integrable_finsetSum _ fun i _ => (h1 i).smul_const _
  · exact (h0.smul_const _).add (integrable_finsetSum _ fun i _ => (h1 i).smul_const _)
  · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (h2 i j).smul_const _

end Vector

end KarplusKroll
