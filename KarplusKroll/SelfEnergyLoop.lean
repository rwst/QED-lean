/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.FeynmanFubini
public import KarplusKroll.LoopShift
import KarplusKroll.ForMathlib.MeasureTheory.Integral.EuclideanLine
import KarplusKroll.ForMathlib.MeasureTheory.Integral.InvNormSq
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The loop integral of the electron self-energy

The self-energy has one electron denominator `d` less than the vertex. With the regulator for the
photon, `1/(l²+λ²) - 1/(l²+M²) = ∫ ds (l²+s)⁻²`, the integrand is an integral over `s` and one
Feynman parameter `u`, with the third power of the combined denominator.

## Main statements

* `KarplusKroll.integral_inv_dot_mom_pow_three`: `∫ (z² + D)⁻³ = π²/(2D)` over `ℝ⁴`, where
  `z = mom t x`. This is Karplus–Kroll (19).
* `KarplusKroll.integral_inv_dot_mom_pow_three_mul_apply`: `∫ z_i (z² + D)⁻³ = 0`.
* `KarplusKroll.integrable_selfLoop`: the regularized loop integrand is integrable.
* `KarplusKroll.integral_selfLoop_eq`: exchange of the loop integral and the parameter integrals.
-/

public section

open Complex MeasureTheory Set

namespace KarplusKroll

/-! ## The third inverse power -/

section pow_three

variable {D : ℂ} {t : ℝ}

/-- Numerators of at most linear growth are integrable against the third inverse power. -/
lemma integrable_inv_dot_mom_pow_three_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (h : t ^ 2 < D.re) {p : E4 → F} (hp : Continuous p) {C : ℝ}
    (hC : ∀ x, ‖p x‖ ≤ C * (1 + ‖x‖)) :
    Integrable fun x : E4 => ((dot (mom t x) (mom t x) + D) ^ 3)⁻¹ • p x := by
  set m := min 1 (D.re - t ^ 2)
  have hm : 0 < m := lt_min one_pos (by linarith)
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine ((EuclideanSpace.integrable_inv_norm_sub_sq_mul_one_add_norm (0 : E4)).const_mul
    ((m ^ 3)⁻¹ * C)).mono' ?_ ?_
  · have := continuous_dot_mom t
    exact (Continuous.smul (Continuous.inv₀ (by fun_prop)
      fun x => pow_ne_zero _ (dot_mom_add_ne_zero h x)) hp).aestronglyMeasurable
  · filter_upwards [Measure.ae_ne volume (0 : E4)] with x hx0
    have hx : 0 < ‖x‖ := norm_pos_iff.2 hx0
    rw [norm_smul, norm_inv, norm_pow, sub_zero]
    calc (‖dot (mom t x) (mom t x) + D‖ ^ 3)⁻¹ * ‖p x‖
        ≤ ((m * (1 + ‖x‖ ^ 2)) ^ 3)⁻¹ * (C * (1 + ‖x‖)) := by
          gcongr
          · exact le_norm_dot_mom D t x
          · exact hC x
      _ = (m ^ 3)⁻¹ * C * ((1 + ‖x‖ ^ 2)⁻¹ * ((1 + ‖x‖) * ((1 + ‖x‖ ^ 2) ^ 2)⁻¹)) := by
          field_simp
      _ ≤ _ := by gcongr; linarith

/-- **Karplus–Kroll (19)** in Euclidean form, on a shifted contour: `∫ (z² + D)⁻³ = π²/(2D)`. -/
theorem integral_inv_dot_mom_pow_three (h : t ^ 2 < D.re) :
    ∫ x : E4, ((dot (mom t x) (mom t x) + D) ^ 3)⁻¹ = Real.pi ^ 2 / (2 * D) := by
  have hD : D ≠ 0 := ne_zero_of_re_pos (by nlinarith [sq_nonneg t])
  have key := integral_inv_dot_mom_smul_quadratic h D (fun _ => 0)
    (fun i j => if i = j then (1:ℂ) else 0)
  have e : ∀ x : E4, ((dot (mom t x) (mom t x) + D) ^ 3)⁻¹
      = ((dot (mom t x) (mom t x) + D) ^ 4)⁻¹ • (D + ∑ i, mom t x i • (0:ℂ)
        + ∑ i, ∑ j, (mom t x i * mom t x j) • if i = j then (1:ℂ) else 0) := fun x => by
    have hn := dot_mom_add_ne_zero h x
    have : D + ∑ i, mom t x i • (0:ℂ)
        + ∑ i, ∑ j, (mom t x i * mom t x j) • (if i = j then (1:ℂ) else 0)
        = dot (mom t x) (mom t x) + D := by
      simp [dot]; ring
    rw [this, smul_eq_mul]
    field_simp
  rw [integral_congr_ae (ae_of_all _ e), key]
  simp
  field_simp
  norm_num

/-- The first moments of `(z² + D)⁻³` vanish: the integrand is a derivative. -/
theorem integral_inv_dot_mom_pow_three_mul_apply (h : t ^ 2 < D.re) (i : Fin 4) :
    ∫ x : E4, ((dot (mom t x) (mom t x) + D) ^ 3)⁻¹ * mom t x i = 0 := by
  have hi : Integrable fun x : E4 => ((dot (mom t x) (mom t x) + D) ^ 3)⁻¹ * mom t x i :=
    integrable_inv_dot_mom_pow_three_smul h ((continuous_apply i).comp (continuous_mom t))
      fun x => norm_mom_le t x i
  rw [EuclideanSpace.integral_eq_integral_insertNth i hi]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  simp only [Pi.zero_apply]
  set m := min 1 (D.re - t ^ 2)
  have hm : 0 < m := lt_min one_pos (by linarith)
  set X : ℝ → E4 := fun r => WithLp.toLp 2 (i.insertNth r y) with hX
  have hcX : Continuous X := by
    have : Continuous fun r : ℝ => (i.insertNth r y : Fin 4 → ℝ) := by
      refine continuous_pi fun j => ?_
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
      · simpa using continuous_id'
      · simpa using continuous_const
    exact (PiLp.continuous_toLp 2 _).comp this
  have hXi : ∀ r, X r i = r := fun r => by simp [hX]
  have hr : ∀ r, m * (1 + r ^ 2) ≤ ‖dot (mom t (X r)) (mom t (X r)) + D‖ := fun r => by
    refine le_trans ?_ (le_norm_dot_mom D t (X r))
    have : |r| ≤ ‖X r‖ := by simpa [hXi] using PiLp.norm_apply_le (X r) i
    have : r ^ 2 ≤ ‖X r‖ ^ 2 := by rw [← sq_abs]; gcongr
    gcongr
  have hne := fun r => dot_mom_add_ne_zero h (X r)
  have hcd : Continuous fun r => dot (mom t (X r)) (mom t (X r)) + D :=
    ((continuous_dot_mom t).comp hcX).add continuous_const
  have hcm : ∀ j, Continuous fun r => mom t (X r) j := fun j =>
    (continuous_apply j).comp ((continuous_mom t).comp hcX)
  have hd : ∀ r, HasDerivAt (fun r => -(1/4 : ℂ) * ((dot (mom t (X r)) (mom t (X r)) + D) ^ 2)⁻¹)
      (((dot (mom t (X r)) (mom t (X r)) + D) ^ 3)⁻¹ * mom t (X r) i) r := fun r => by
    have hj : ∀ j, HasDerivAt (fun r => mom t (X r) j) (if j = i then 1 else 0) r := fun j => by
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
      · simp only [mom, hXi, ite_true]
        exact ((hasDerivAt_id r).ofReal_comp).add_const _
      · simp only [mom, hX, Fin.insertNth_apply_succAbove, Fin.succAbove_ne, ite_false]
        exact hasDerivAt_const _ _
    have hdot : HasDerivAt (fun r => dot (mom t (X r)) (mom t (X r)) + D)
        (2 * mom t (X r) i) r := by
      refine ((HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
        (hj j).mul (hj j)).add_const D).congr_deriv ?_
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ← two_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine (((hdot.pow 2).inv (pow_ne_zero 2 (hne r))).const_mul (-(1/4 : ℂ))).congr_deriv ?_
    have := hne r
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    norm_num
  refine integral_eq_zero_of_hasDerivAt_of_integrable hd ?_ ?_
  · refine (integrable_inv_one_add_sq.const_mul ((m ^ 3)⁻¹ * ((1 + |t|) * 2))).mono'
      (((hcd.pow 3).inv₀ fun r => pow_ne_zero _ (hne r)).mul (hcm i)).aestronglyMeasurable
      (ae_of_all _ fun r => ?_)
    have h1 : ‖mom t (X r) i‖ ≤ (1 + |t|) * 2 * (1 + r ^ 2) := by
      have e : mom t (X r) i = (r:ℂ) + if i = 3 then I * t else 0 := by simp [mom, hXi]
      have h2 : ‖(if i = 3 then I * t else 0 : ℂ)‖ ≤ |t| := by split_ifs <;> simp
      have h3 : ‖(r:ℂ)‖ ≤ 1 + r ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        nlinarith [sq_nonneg (|r| - 1), sq_abs r, abs_nonneg r]
      rw [e]
      refine (norm_add_le _ _).trans ?_
      nlinarith [abs_nonneg t, sq_nonneg r, mul_nonneg (abs_nonneg t) (sq_nonneg r)]
    rw [norm_mul, norm_inv, norm_pow]
    calc _ ≤ ((m * (1 + r ^ 2)) ^ 3)⁻¹ * ((1 + |t|) * 2 * (1 + r ^ 2)) := by gcongr; exact hr r
      _ = (m ^ 3)⁻¹ * ((1 + |t|) * 2) * ((1 + r ^ 2)⁻¹ * (1 + r ^ 2)⁻¹) := by field_simp
      _ ≤ (m ^ 3)⁻¹ * ((1 + |t|) * 2) * (1 * (1 + r ^ 2)⁻¹) := by
          gcongr; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg r])
      _ = _ := by ring
  · refine (integrable_inv_one_add_sq.const_mul ((m ^ 2)⁻¹)).mono'
      (continuous_const.mul ((hcd.pow 2).inv₀ fun r => pow_ne_zero _ (hne r))).aestronglyMeasurable
      (ae_of_all _ fun r => ?_)
    rw [norm_mul, norm_inv, norm_pow]
    have h4 : ‖(-(1/4) : ℂ)‖ ≤ 1 := by norm_num
    calc _ ≤ 1 * ((m * (1 + r ^ 2)) ^ 2)⁻¹ := by gcongr; exact hr r
      _ = (m ^ 2)⁻¹ * ((1 + r ^ 2)⁻¹ * (1 + r ^ 2)⁻¹) := by field_simp
      _ ≤ (m ^ 2)⁻¹ * (1 * (1 + r ^ 2)⁻¹) := by
          gcongr; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg r])
      _ = _ := by ring

/-- The loop integral of a linear polynomial in `z = mom t x` with vector coefficients. -/
theorem integral_inv_dot_mom_pow_three_smul_linear {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (h : t ^ 2 < D.re) (X : F) (Y : Fin 4 → F) :
    ∫ x : E4, ((dot (mom t x) (mom t x) + D) ^ 3)⁻¹ • (X + ∑ i, mom t x i • Y i)
      = (Real.pi ^ 2 / (2 * D) : ℂ) • X := by
  have h0 : Integrable fun x : E4 => ((dot (mom t x) (mom t x) + D) ^ 3)⁻¹ := by
    simpa using integrable_inv_dot_mom_pow_three_smul (p := fun _ => (1:ℂ)) h continuous_const
      (C := 1) fun x => by simp
  have h1 : ∀ i, Integrable fun x : E4 => ((dot (mom t x) (mom t x) + D) ^ 3)⁻¹ * mom t x i :=
    fun i => integrable_inv_dot_mom_pow_three_smul h
      ((continuous_apply i).comp (continuous_mom t)) fun x => norm_mom_le t x i
  simp only [smul_add, Finset.smul_sum, smul_smul]
  rw [integral_add (h0.smul_const X) (integrable_finsetSum _ fun i _ => (h1 i).smul_const _),
    integral_finsetSum _ fun i _ => (h1 i).smul_const _]
  simp only [integral_smul_const, integral_inv_dot_mom_pow_three h,
    integral_inv_dot_mom_pow_three_mul_apply h, zero_smul, Finset.sum_const_zero, add_zero]

end pow_three

/-! ## The parameters under the loop integral -/

/-- The parameter region: photon mass squared `s` and the Feynman parameter `u`. -/
@[expose] def selfBox (lam M : ℝ) : Set (ℝ × ℝ) := Icc (lam ^ 2) (M ^ 2) ×ˢ Icc 0 1

lemma measurableSet_selfBox (lam M : ℝ) : MeasurableSet (selfBox lam M) :=
  measurableSet_Icc.prod measurableSet_Icc

lemma isCompact_selfBox (lam M : ℝ) : IsCompact (selfBox lam M) :=
  isCompact_Icc.prod isCompact_Icc

/-- The integrand after Feynman parametrization, as a function of `w = (s, u)`. -/
@[expose] noncomputable def selfKernel (x : ℂ) (n : ℝ) (w : ℝ × ℝ) : ℂ :=
  2 * (1 - w.2) * ((w.2 * x + (1 - w.2) * (n + w.1 : ℝ)) ^ 3)⁻¹

variable {lam M : ℝ} {x : ℂ} {n : ℝ}

private lemma re_selfDenom_pos (hl : 0 < lam) (hx : 0 < x.re) (hn : 0 ≤ n) {w : ℝ × ℝ}
    (hw : w ∈ selfBox lam M) : 0 < (w.2 * x + (1 - w.2) * (n + w.1 : ℝ) : ℂ).re := by
  have h := feynmanDenom_re_pos (a := x) (b := x) (c := (n + w.1 : ℝ)) hx hx
    (by rw [ofReal_re]; exact photon_pos hl hn hw.1) hw.2 ⟨le_rfl, zero_le_one⟩
  convert h using 2
  rw [feynmanDenom]; push_cast; ring

private lemma integrableOn_selfKernel (hl : 0 < lam) (hx : 0 < x.re) (hn : 0 ≤ n) :
    IntegrableOn (selfKernel x n) (selfBox lam M) := by
  refine ContinuousOn.integrableOn_compact (isCompact_selfBox lam M) ?_
  unfold selfKernel
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) ?_)
  exact fun w hw => pow_ne_zero _ (ne_zero_of_re_pos (re_selfDenom_pos hl hx hn hw))

/-- The parametrized form of an electron denominator times the photon difference. -/
private lemma setIntegral_selfKernel (hl : 0 < lam) (hM : lam ≤ M) (hx : 0 < x.re) (hn : 0 ≤ n) :
    ∫ w in selfBox lam M, selfKernel x n w
      = x⁻¹ * ((n + lam ^ 2)⁻¹ - (n + M ^ 2)⁻¹ : ℝ) := by
  have hi := integrableOn_selfKernel (M := M) hl hx hn
  rw [selfBox, Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi]
  have h : ∀ s ∈ Icc (lam ^ 2) (M ^ 2), ∫ u in Icc (0:ℝ) 1, selfKernel x n (s, u)
      = x⁻¹ * (((n + s : ℝ) ^ 2)⁻¹ : ℝ) := fun s hs => by
    have := Complex.integral_inv_pow_three_segment hx (c := (n + s : ℝ))
      (by rw [ofReal_re]; exact photon_pos hl hn hs)
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp only [selfKernel]
    rw [this, mul_inv]; push_cast; rfl
  rw [setIntegral_congr_fun measurableSet_Icc h, integral_const_mul, integral_complex_ofReal,
    integral_photon hl hM hn]

/-- The norm of the kernel is bounded by the kernel with the real part of the denominator. -/
private lemma norm_selfKernel_le (hl : 0 < lam) (hx : 0 < x.re) (hn : 0 ≤ n) {w : ℝ × ℝ}
    (hw : w ∈ selfBox lam M) : ‖selfKernel x n w‖ ≤ (selfKernel x.re n w).re := by
  have h1 := re_selfDenom_pos hl hx hn hw
  have e0 : (w.2 * x + (1 - w.2) * (n + w.1 : ℝ) : ℂ).re
      = w.2 * x.re + (1 - w.2) * (n + w.1) := by simp [-ofReal_add]
  have h0 : 0 ≤ 2 * (1 - w.2) := by linarith [hw.2.2]
  set R := w.2 * x.re + (1 - w.2) * (n + w.1) with hR
  have e : selfKernel x.re n w = ((2 * (1 - w.2) * (R ^ 3)⁻¹ : ℝ) : ℂ) := by
    rw [selfKernel, hR]; push_cast; rfl
  have e2 : ‖(2 * (1 - w.2) : ℂ)‖ = 2 * (1 - w.2) := by
    rw [← Real.norm_of_nonneg h0, ← Complex.norm_real]; push_cast; rfl
  rw [e, ofReal_re, selfKernel, norm_mul, norm_inv, norm_pow, e2]
  rw [e0] at h1
  gcongr
  rw [← e0]
  exact re_le_norm _

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {a : E4} {d : E4 → ℂ}
  {N : E4 → F} {C : ℝ}

private lemma ae_re_pos (hre : ∀ l, (d l).re = ‖l - a‖ ^ 2) : ∀ᵐ l : E4, 0 < (d l).re := by
  filter_upwards [Measure.ae_ne volume a] with l ha
  have := norm_pos_iff.2 (sub_ne_zero.2 ha)
  rw [hre]; positivity

/-- Joint integrability in the loop momentum and the parameters. -/
private lemma integrable_selfJoint (hl : 0 < lam) (hM : lam ≤ M) (hd : Continuous d)
    (hre : ∀ l, (d l).re = ‖l - a‖ ^ 2) (hN : Continuous N) (hC : ∀ l, ‖N l‖ ≤ C * (1 + ‖l‖)) :
    Integrable (fun z : E4 × ℝ × ℝ => selfKernel (d z.1) (‖z.1‖ ^ 2) z.2 • N z.1)
      (volume.prod (volume.restrict (selfBox lam M))) := by
  have hm : AEStronglyMeasurable (fun z : E4 × ℝ × ℝ => selfKernel (d z.1) (‖z.1‖ ^ 2) z.2 • N z.1)
      (volume.prod (volume.restrict (selfBox lam M))) := by
    have hk : Measurable fun z : E4 × ℝ × ℝ => selfKernel (d z.1) (‖z.1‖ ^ 2) z.2 := by
      have := hd.measurable
      unfold selfKernel; fun_prop
    exact hk.aestronglyMeasurable.smul (hN.comp continuous_fst).aestronglyMeasurable
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  rw [integrable_prod_iff hm]
  refine ⟨(ae_re_pos hre).mono fun l h => ?_, ?_⟩
  · exact Integrable.smul_const (integrableOn_selfKernel (M := M) hl h (sq_nonneg ‖l‖)) (N l)
  obtain ⟨K, hK⟩ := photon_diff_le hl hM
  refine ((EuclideanSpace.integrable_inv_norm_sub_sq_mul_one_add_norm a).const_mul (C * K)).mono'
    hm.norm.integral_prod_right' ?_
  filter_upwards [ae_re_pos hre] with l hx
  have hn : 0 ≤ ‖l‖ ^ 2 := sq_nonneg _
  have hr := integrableOn_selfKernel (M := M) (x := ((d l).re : ℂ)) hl (by simpa) hn
  have hint := setIntegral_selfKernel (x := ((d l).re : ℂ)) hl hM (by simpa) hn
  have hint' : ∫ w in selfBox lam M, (selfKernel (d l).re (‖l‖ ^ 2) w).re
      = (d l).re⁻¹ * ((‖l‖ ^ 2 + lam ^ 2)⁻¹ - (‖l‖ ^ 2 + M ^ 2)⁻¹) := by
    have := integral_re hr
    simp only [RCLike.re_eq_complex_re] at this
    rw [this, hint, ← ofReal_inv, ← ofReal_mul, ofReal_re]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hK' : (‖l‖ ^ 2 + lam ^ 2)⁻¹ - (‖l‖ ^ 2 + M ^ 2)⁻¹ ≤ K * ((1 + ‖l‖ ^ 2) ^ 2)⁻¹ := by
    have h1 : 0 < 1 + ‖l‖ ^ 2 := by positivity
    have h2 := (hK _ hn).2
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rw [← div_eq_mul_inv, le_div_iff₀ h1] at h2
    linarith
  calc ∫ w in selfBox lam M, ‖selfKernel (d l) (‖l‖ ^ 2) w • N l‖
      ≤ ∫ w in selfBox lam M, (selfKernel (d l).re (‖l‖ ^ 2) w).re * (C * (1 + ‖l‖)) := by
        refine setIntegral_mono_on ((integrableOn_selfKernel hl hx hn).smul_const _).norm
          (hr.re.mul_const _) (measurableSet_selfBox _ _) fun w hw => ?_
        have h1 := norm_selfKernel_le hl hx hn hw
        rw [norm_smul]
        exact mul_le_mul h1 (hC l) (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = C * (1 + ‖l‖) * (d l).re⁻¹ * ((‖l‖ ^ 2 + lam ^ 2)⁻¹ - (‖l‖ ^ 2 + M ^ 2)⁻¹) := by
        rw [integral_mul_const, hint']; ring
    _ ≤ C * (1 + ‖l‖) * (d l).re⁻¹ * (K * ((1 + ‖l‖ ^ 2) ^ 2)⁻¹) := by gcongr
    _ = _ := by rw [hre]; ring

private lemma ae_setIntegral_selfKernel [CompleteSpace F] (hl : 0 < lam) (hM : lam ≤ M)
    (hre : ∀ l, (d l).re = ‖l - a‖ ^ 2) :
    ∀ᵐ l : E4, ∫ w in selfBox lam M, selfKernel (d l) (‖l‖ ^ 2) w • N l
      = ((d l)⁻¹ * ((‖l‖ ^ 2 + lam ^ 2)⁻¹ - (‖l‖ ^ 2 + M ^ 2)⁻¹ : ℝ)) • N l :=
  (ae_re_pos hre).mono fun l h => by
    rw [integral_smul_const, setIntegral_selfKernel hl hM h (sq_nonneg _)]

/-- The regularized loop integrand of the self-energy is integrable. -/
theorem integrable_selfLoop [CompleteSpace F] (hl : 0 < lam) (hM : lam ≤ M) (hd : Continuous d)
    (hre : ∀ l, (d l).re = ‖l - a‖ ^ 2) (hN : Continuous N) (hC : ∀ l, ‖N l‖ ≤ C * (1 + ‖l‖)) :
    Integrable fun l : E4 =>
      ((d l)⁻¹ * ((‖l‖ ^ 2 + lam ^ 2)⁻¹ - (‖l‖ ^ 2 + M ^ 2)⁻¹ : ℝ)) • N l :=
  (integrable_selfJoint hl hM hd hre hN hC).integral_prod_left.congr
    (ae_setIntegral_selfKernel hl hM hre)

/-- The loop integral may be done before the parameter integrals. -/
theorem integral_selfLoop_eq [CompleteSpace F] (hl : 0 < lam) (hM : lam ≤ M) (hd : Continuous d)
    (hre : ∀ l, (d l).re = ‖l - a‖ ^ 2) (hN : Continuous N) (hC : ∀ l, ‖N l‖ ≤ C * (1 + ‖l‖)) :
    ∫ l : E4, ((d l)⁻¹ * ((‖l‖ ^ 2 + lam ^ 2)⁻¹ - (‖l‖ ^ 2 + M ^ 2)⁻¹ : ℝ)) • N l
      = ∫ w in selfBox lam M, ∫ l : E4, selfKernel (d l) (‖l‖ ^ 2) w • N l := by
  rw [← integral_integral_swap (integrable_selfJoint hl hM hd hre hN hC)]
  exact (integral_congr_ae (ae_setIntegral_selfKernel hl hM hre)).symm

end KarplusKroll
