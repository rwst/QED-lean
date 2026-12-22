/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.Scales
public import KarplusKroll.ForMathlib.MeasureTheory.Integral.FeynmanParameters
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import KarplusKroll.ForMathlib.MeasureTheory.Integral.InvNormSq
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Feynman parameters under the loop integral

The difference of two photon propagators is an integral over the square `s` of the photon mass,
`1/(l²+λ²) - 1/(l²+M²) = ∫ ds (l²+s)⁻²`. Together with Feynman's trick this writes the regularized
one-loop integrand as an integral over `s, u, v`. The joint integrand is absolutely integrable, so
the loop integral may be done first. For two different electron momenta this follows from the real
parts of the denominators. For equal momenta the two poles coincide, and the imaginary part, which
comes from the mass of the electron, is needed as well.

## Main statements

* `KarplusKroll.LoopBound.of_ne`, `KarplusKroll.LoopBound.of_self`: the bounds in the two cases.
* `KarplusKroll.integrable_loop`: the regularized loop integrand is integrable.
* `KarplusKroll.integral_loop_eq`: exchange of the loop integral and the parameter integrals.
-/

public section

open Complex MeasureTheory Set

namespace KarplusKroll

/-- The parameter region: photon mass squared `s` and the Feynman parameters `(u, v)`. -/
@[expose] def paramBox (lam M : ℝ) : Set (ℝ × ℝ × ℝ) := Icc (lam ^ 2) (M ^ 2) ×ˢ Icc 0 1 ×ˢ Icc 0 1

lemma measurableSet_paramBox (lam M : ℝ) : MeasurableSet (paramBox lam M) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

lemma isCompact_paramBox (lam M : ℝ) : IsCompact (paramBox lam M) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- The integrand after Feynman parametrization, as a function of `w = (s, u, v)`. -/
@[expose] noncomputable def paramKernel (x y : ℂ) (n : ℝ) (w : ℝ × ℝ × ℝ) : ℂ :=
  6 * w.2.1 * (1 - w.2.1) * (feynmanDenom x y (n + w.1 : ℝ) w.2.1 w.2.2 ^ 4)⁻¹

variable {lam M : ℝ} {x y : ℂ} {n : ℝ}

lemma photon_pos (hl : 0 < lam) (hn : 0 ≤ n) {s : ℝ} (hs : s ∈ Icc (lam ^ 2) (M ^ 2)) :
    0 < n + s := by have := hs.1; have : 0 < lam ^ 2 := by positivity
                    linarith

private lemma continuousOn_paramKernel (hl : 0 < lam) (hx : 0 < x.re) (hy : 0 < y.re)
    (hn : 0 ≤ n) : ContinuousOn (paramKernel x y n) (paramBox lam M) := by
  unfold paramKernel
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by unfold feynmanDenom; fun_prop) ?_)
  exact fun w hw => pow_ne_zero _ (ne_zero_of_re_pos (feynmanDenom_re_pos hx hy
    (by rw [ofReal_re]; exact photon_pos hl hn hw.1) hw.2.1 hw.2.2))

private lemma integrableOn_paramKernel (hl : 0 < lam) (hx : 0 < x.re) (hy : 0 < y.re)
    (hn : 0 ≤ n) : IntegrableOn (paramKernel x y n) (paramBox lam M) :=
  (continuousOn_paramKernel hl hx hy hn).integrableOn_compact (isCompact_paramBox lam M)

/-- The difference of two propagators as an integral over the photon mass squared. -/
lemma integral_photon (hl : 0 < lam) (hM : lam ≤ M) (hn : 0 ≤ n) :
    ∫ s in Icc (lam ^ 2) (M ^ 2), ((n + s : ℝ) ^ 2)⁻¹
      = (n + lam ^ 2)⁻¹ - (n + M ^ 2)⁻¹ := by
  have hle : lam ^ 2 ≤ M ^ 2 := by gcongr
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => -(n + s)⁻¹)]
  · ring
  · intro s hs
    rw [uIcc_of_le hle] at hs
    have := (photon_pos hl hn hs).ne'
    exact (((hasDerivAt_id s).const_add n).inv this).neg.congr_deriv (by simp [neg_div])
  · refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun s hs => ?_)
    rw [uIcc_of_le hle] at hs
    exact pow_ne_zero _ (photon_pos hl hn hs).ne'

/-- The parametrized form of a product of two electron denominators and the photon difference. -/
lemma setIntegral_paramKernel (hl : 0 < lam) (hM : lam ≤ M) (hx : 0 < x.re) (hy : 0 < y.re)
    (hn : 0 ≤ n) :
    ∫ w in paramBox lam M, paramKernel x y n w
      = (x * y)⁻¹ * ((n + lam ^ 2)⁻¹ - (n + M ^ 2)⁻¹ : ℝ) := by
  have hi := integrableOn_paramKernel (M := M) hl hx hy hn
  rw [paramBox, Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi]
  have h : ∀ s ∈ Icc (lam ^ 2) (M ^ 2), ∫ w in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, paramKernel x y n (s, w)
      = (x * y)⁻¹ * (((n + s : ℝ) ^ 2)⁻¹ : ℝ) := fun s hs => by
    have := Complex.setIntegral_feynman hx hy (c := (n + s : ℝ))
      (by rw [ofReal_re]; exact photon_pos hl hn hs)
    simp only [paramKernel]
    rw [this, mul_inv]; push_cast; rfl
  rw [setIntegral_congr_fun measurableSet_Icc h, integral_const_mul, integral_complex_ofReal,
    integral_photon hl hM hn]

/-- The norm of the kernel is bounded by a kernel with real denominators. -/
private lemma norm_paramKernel_le (hl : 0 < lam) (hn : 0 ≤ n) {X Y c : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hle : ∀ r : ℝ, 0 ≤ r → ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
      u * v * X + u * (1 - v) * Y + (1 - u) * r ≤ c * ‖feynmanDenom x y r u v‖)
    {w : ℝ × ℝ × ℝ} (hw : w ∈ paramBox lam M) :
    ‖paramKernel x y n w‖ ≤ c ^ 4 * (paramKernel X Y n w).re := by
  have hs : 0 < n + w.1 := photon_pos hl hn hw.1
  have hR : 0 < w.2.1 * w.2.2 * X + w.2.1 * (1 - w.2.2) * Y + (1 - w.2.1) * (n + w.1) := by
    have := feynmanDenom_re_pos (a := X) (b := Y) (c := (n + w.1 : ℝ)) (by simpa) (by simpa)
      (by rw [ofReal_re]; exact hs) hw.2.1 hw.2.2
    simpa only [re_feynmanDenom, ofReal_re] using this
  have hRle := hle _ hs.le _ hw.2.1 _ hw.2.2
  set R := w.2.1 * w.2.2 * X + w.2.1 * (1 - w.2.2) * Y + (1 - w.2.1) * (n + w.1) with hRdef
  have h0 : 0 ≤ 6 * w.2.1 * (1 - w.2.1) := by
    have := hw.2.1.1; have := hw.2.1.2
    exact mul_nonneg (by linarith) (by linarith)
  have e : paramKernel X Y n w = ((6 * w.2.1 * (1 - w.2.1) * (R ^ 4)⁻¹ : ℝ) : ℂ) := by
    rw [paramKernel, feynmanDenom, hRdef]; push_cast; rfl
  rw [e, ofReal_re, paramKernel, norm_mul, norm_inv, norm_pow]
  have e2 : ‖(6 * w.2.1 * (1 - w.2.1) : ℂ)‖ = 6 * w.2.1 * (1 - w.2.1) := by
    rw [← Real.norm_of_nonneg h0, ← Complex.norm_real]; push_cast; rfl
  rw [e2]
  set D := ‖feynmanDenom x y (n + w.1 : ℝ) w.2.1 w.2.2‖
  have hcD : 0 < c * D := hR.trans_le hRle
  have hD : 0 < D := (norm_nonneg _).lt_of_ne' fun h => by
    rw [show D = 0 from h, mul_zero] at hcD; exact lt_irrefl _ hcD
  have h4 : (D ^ 4)⁻¹ ≤ c ^ 4 * (R ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow,
      mul_comm D]
    gcongr
  calc _ ≤ 6 * w.2.1 * (1 - w.2.1) * (c ^ 4 * (R ^ 4)⁻¹) := by gcongr
    _ = _ := by ring

/-! ## The exchange of integrals -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {a b : E4} {d₁ d₂ : E4 → ℂ}
  {N : E4 → F} {C : ℝ}

private lemma measurable_paramKernel (h₁ : Continuous d₁) (h₂ : Continuous d₂) :
    Measurable fun z : E4 × ℝ × ℝ × ℝ => paramKernel (d₁ z.1) (d₂ z.1) (‖z.1‖ ^ 2) z.2 := by
  have := h₁.measurable; have := h₂.measurable
  unfold paramKernel feynmanDenom; fun_prop

lemma photon_diff_le (hl : 0 < lam) (hM : lam ≤ M) : ∃ K, ∀ n : ℝ, 0 ≤ n →
    0 ≤ (n + lam ^ 2)⁻¹ - (n + M ^ 2)⁻¹ ∧
      (1 + n) * ((n + lam ^ 2)⁻¹ - (n + M ^ 2)⁻¹) ≤ K * (1 + n)⁻¹ := by
  set m := min 1 (lam ^ 2)
  have hm : 0 < m := lt_min one_pos (by positivity)
  have hle : lam ^ 2 ≤ M ^ 2 := by gcongr
  have hl2 : 0 < lam ^ 2 := by positivity
  refine ⟨(M ^ 2 - lam ^ 2) * (m ^ 2)⁻¹, fun n hn => ?_⟩
  have h1 : 0 < n + lam ^ 2 := by positivity
  have h2 : 0 < n + M ^ 2 := by linarith
  have e : (n + lam ^ 2)⁻¹ - (n + M ^ 2)⁻¹
      = (M ^ 2 - lam ^ 2) * ((n + lam ^ 2) * (n + M ^ 2))⁻¹ := by field_simp; ring
  have h3 : 0 ≤ M ^ 2 - lam ^ 2 := by linarith
  refine ⟨by rw [e]; positivity, ?_⟩
  have h4 : m * (1 + n) ≤ n + lam ^ 2 := by
    nlinarith [min_le_left 1 (lam ^ 2), min_le_right 1 (lam ^ 2)]
  have h5 : m * (1 + n) ≤ n + M ^ 2 := by linarith
  rw [e]
  calc (1 + n) * ((M ^ 2 - lam ^ 2) * ((n + lam ^ 2) * (n + M ^ 2))⁻¹)
      ≤ (1 + n) * ((M ^ 2 - lam ^ 2) * ((m * (1 + n)) * (m * (1 + n)))⁻¹) := by gcongr
    _ = _ := by field_simp

/-- Bounds for the electron denominators `d₁`, `d₂` that make the parametrized loop integrand
absolutely integrable: up to the factor `c`, the Feynman denominator is at least the one formed with
the positive functions `X`, `Y`, and `(X Y)⁻¹` is locally integrable. -/
structure LoopBound (d₁ d₂ : E4 → ℂ) (X Y : E4 → ℝ) (c : ℝ) : Prop where
  continuous_left : Continuous d₁
  continuous_right : Continuous d₂
  re_pos : ∀ᵐ l, 0 < (d₁ l).re ∧ 0 < (d₂ l).re
  pos : ∀ᵐ l, 0 < X l ∧ 0 < Y l
  le : ∀ l, ∀ r : ℝ, 0 ≤ r → ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
    u * v * X l + u * (1 - v) * Y l + (1 - u) * r ≤ c * ‖feynmanDenom (d₁ l) (d₂ l) r u v‖
  integrable : Integrable fun l => (X l * Y l)⁻¹ * (1 + ‖l‖ ^ 2)⁻¹

/-- For different electron momenta the real parts of the denominators suffice. -/
lemma LoopBound.of_ne (hab : a ≠ b) (h₁ : Continuous d₁) (h₂ : Continuous d₂)
    (hr₁ : ∀ l, (d₁ l).re = ‖l - a‖ ^ 2) (hr₂ : ∀ l, (d₂ l).re = ‖l - b‖ ^ 2) :
    LoopBound d₁ d₂ (fun l => ‖l - a‖ ^ 2) (fun l => ‖l - b‖ ^ 2) 1 := by
  have hpos : ∀ᵐ l : E4, 0 < ‖l - a‖ ^ 2 ∧ 0 < ‖l - b‖ ^ 2 := by
    filter_upwards [Measure.ae_ne volume a, Measure.ae_ne volume b] with l ha hb
    have h1 := norm_pos_iff.2 (sub_ne_zero.2 ha)
    have h2 := norm_pos_iff.2 (sub_ne_zero.2 hb)
    exact ⟨by positivity, by positivity⟩
  refine ⟨h₁, h₂, by simpa only [hr₁, hr₂] using hpos, hpos, fun l r _ u _ v _ => ?_,
    EuclideanSpace.integrable_inv_norm_sub_sq_mul hab⟩
  rw [one_mul, ← hr₁, ← hr₂]
  refine le_trans (le_of_eq ?_) (re_le_norm _)
  rw [re_feynmanDenom, ofReal_re]

/-- For equal electron momenta the real part is not enough: `‖l - a‖⁻⁴` is not integrable. The
imaginary part of the denominator helps. -/
lemma LoopBound.of_self {d : E4 → ℂ} {c : ℝ} (hc : 0 < c) (i : Fin 4) (h : Continuous d)
    (hre : ∀ l, (d l).re = ‖l - a‖ ^ 2) (him : ∀ l, (d l).im = -(c * (l i - a i))) :
    LoopBound d d (fun l => ‖d l‖) (fun l => ‖d l‖) √2 := by
  have hpos : ∀ᵐ l : E4, 0 < (d l).re := by
    filter_upwards [Measure.ae_ne volume a] with l ha
    have h1 := norm_pos_iff.2 (sub_ne_zero.2 ha)
    rw [hre]; positivity
  refine ⟨h, h, hpos.mono fun l hl => ⟨hl, hl⟩, hpos.mono fun l hl => ?_,
    fun l r hr u hu v hv => ?_, ?_⟩
  · have := hl.trans_le (re_le_norm _)
    exact ⟨this, this⟩
  · have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    have e : feynmanDenom (d l) (d l) r u v = u * d l + ((1 - u) * r : ℝ) := by
      rw [feynmanDenom]; push_cast; ring
    have hz : 0 ≤ ((u : ℂ) * d l).re := by
      rw [re_ofReal_mul, hre]; exact mul_nonneg hu.1 (sq_nonneg _)
    have := norm_add_le_sqrt_two_mul_norm_add_ofReal hz (mul_nonneg hu1 hr)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1] at this
    rw [e]
    linarith
  · refine (EuclideanSpace.integrable_inv_norm_sub_pow_four_add_sq hc i a).congr
      (ae_of_all _ fun l => ?_)
    simp only
    rw [← sq ‖d l‖, Complex.sq_norm, normSq_apply, hre, him]
    ring

variable {X Y : E4 → ℝ} {c : ℝ}

/-- Joint integrability in the loop momentum and the parameters. -/
private lemma integrable_joint (hl : 0 < lam) (hM : lam ≤ M) (hd : LoopBound d₁ d₂ X Y c)
    (hN : Continuous N) (hC : ∀ l, ‖N l‖ ≤ C * (1 + ‖l‖ ^ 2)) :
    Integrable (fun z : E4 × ℝ × ℝ × ℝ => paramKernel (d₁ z.1) (d₂ z.1) (‖z.1‖ ^ 2) z.2 • N z.1)
      (volume.prod (volume.restrict (paramBox lam M))) := by
  have hm : AEStronglyMeasurable (fun z : E4 × ℝ × ℝ × ℝ =>
      paramKernel (d₁ z.1) (d₂ z.1) (‖z.1‖ ^ 2) z.2 • N z.1)
      (volume.prod (volume.restrict (paramBox lam M))) :=
    (measurable_paramKernel hd.continuous_left hd.continuous_right).aestronglyMeasurable.smul
      (hN.comp continuous_fst).aestronglyMeasurable
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  rw [integrable_prod_iff hm]
  refine ⟨hd.re_pos.mono fun l h => ?_, ?_⟩
  · have hi := integrableOn_paramKernel (M := M) hl h.1 h.2 (sq_nonneg ‖l‖)
    exact Integrable.smul_const hi (N l)
  obtain ⟨K, hK⟩ := photon_diff_le hl hM
  refine (hd.integrable.const_mul (c ^ 4 * C * K)).mono' hm.norm.integral_prod_right' ?_
  filter_upwards [hd.re_pos, hd.pos] with l ⟨hx, hy⟩ ⟨hX, hY⟩
  have hn : 0 ≤ ‖l‖ ^ 2 := sq_nonneg _
  have hre := integrableOn_paramKernel (M := M) (x := X l) (y := Y l) hl (by simpa) (by simpa) hn
  have hint := setIntegral_paramKernel (x := X l) (y := Y l) hl hM (by simpa) (by simpa) hn
  have hint' : ∫ w in paramBox lam M, (paramKernel (X l) (Y l) (‖l‖ ^ 2) w).re
      = (X l * Y l)⁻¹ * ((‖l‖ ^ 2 + lam ^ 2)⁻¹ - (‖l‖ ^ 2 + M ^ 2)⁻¹) := by
    have := integral_re hre
    simp only [RCLike.re_eq_complex_re] at this
    rw [this, hint, ← ofReal_mul, ← ofReal_inv, ← ofReal_mul, ofReal_re]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc ∫ w in paramBox lam M, ‖paramKernel (d₁ l) (d₂ l) (‖l‖ ^ 2) w • N l‖
      ≤ ∫ w in paramBox lam M, (paramKernel (X l) (Y l) (‖l‖ ^ 2) w).re
          * (c ^ 4 * C * (1 + ‖l‖ ^ 2)) := by
        refine setIntegral_mono_on
          ((integrableOn_paramKernel hl hx hy hn).smul_const _).norm (hre.re.mul_const _)
          (measurableSet_paramBox _ _) fun w hw => ?_
        have h1 := norm_paramKernel_le hl hn hX hY (hd.le l) hw
        rw [norm_smul]
        refine (mul_le_mul h1 (hC l) (norm_nonneg _) ((norm_nonneg _).trans h1)).trans
          (le_of_eq ?_)
        ring
    _ = c ^ 4 * C * (X l * Y l)⁻¹
          * ((1 + ‖l‖ ^ 2) * ((‖l‖ ^ 2 + lam ^ 2)⁻¹ - (‖l‖ ^ 2 + M ^ 2)⁻¹)) := by
        rw [integral_mul_const, hint']; ring
    _ ≤ c ^ 4 * C * (X l * Y l)⁻¹ * (K * (1 + ‖l‖ ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (hK _ hn).2 (by positivity)
    _ = _ := by ring

private lemma ae_setIntegral_eq [CompleteSpace F] (hl : 0 < lam) (hM : lam ≤ M)
    (hd : LoopBound d₁ d₂ X Y c) :
    ∀ᵐ l : E4, ∫ w in paramBox lam M, paramKernel (d₁ l) (d₂ l) (‖l‖ ^ 2) w • N l
      = ((d₁ l * d₂ l)⁻¹ * ((‖l‖ ^ 2 + lam ^ 2)⁻¹ - (‖l‖ ^ 2 + M ^ 2)⁻¹ : ℝ)) • N l :=
  hd.re_pos.mono fun l h => by
    rw [integral_smul_const, setIntegral_paramKernel hl hM h.1 h.2 (sq_nonneg _)]

/-- The regularized loop integrand is integrable. -/
theorem integrable_loop [CompleteSpace F] (hl : 0 < lam) (hM : lam ≤ M)
    (hd : LoopBound d₁ d₂ X Y c) (hN : Continuous N) (hC : ∀ l, ‖N l‖ ≤ C * (1 + ‖l‖ ^ 2)) :
    Integrable fun l : E4 =>
      ((d₁ l * d₂ l)⁻¹ * ((‖l‖ ^ 2 + lam ^ 2)⁻¹ - (‖l‖ ^ 2 + M ^ 2)⁻¹ : ℝ)) • N l :=
  (integrable_joint hl hM hd hN hC).integral_prod_left.congr (ae_setIntegral_eq hl hM hd)

/-- The loop integral may be done before the parameter integrals. -/
theorem integral_loop_eq [CompleteSpace F] (hl : 0 < lam) (hM : lam ≤ M)
    (hd : LoopBound d₁ d₂ X Y c) (hN : Continuous N) (hC : ∀ l, ‖N l‖ ≤ C * (1 + ‖l‖ ^ 2)) :
    ∫ l : E4, ((d₁ l * d₂ l)⁻¹ * ((‖l‖ ^ 2 + lam ^ 2)⁻¹ - (‖l‖ ^ 2 + M ^ 2)⁻¹ : ℝ)) • N l
      = ∫ w in paramBox lam M, ∫ l : E4, paramKernel (d₁ l) (d₂ l) (‖l‖ ^ 2) w • N l := by
  rw [← integral_integral_swap (integrable_joint hl hM hd hN hC)]
  exact (integral_congr_ae (ae_setIntegral_eq hl hM hd)).symm

end KarplusKroll
