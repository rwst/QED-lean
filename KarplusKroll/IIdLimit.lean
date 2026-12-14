/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.DiagramIId
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Diagram IId: the infrared term

For `λ → 0` the integral (56) diverges like `½ ln λ²`. The divergent part comes from the factor
`1/Λ₀²`, and it does not depend on two of the four parameters.

## Main statements

* `KarplusKroll.tendsto_momentIId`: the moment minus `½ ln λ²` tends to `½` plus the integral of
  `regularIId`.
-/

public section

open MeasureTheory Set Filter Topology

namespace KarplusKroll

/-- What remains of (56) for `λ = 0` when the infrared term is taken away, as a function of
`((u, z), (v, w))`. -/
@[expose] noncomputable def regularIId (x : (ℝ × ℝ) × ℝ × ℝ) : ℝ :=
  (1 - x.1.1) * (1 - x.2.1)
    * (2 * (1 + x.1.1) * (1 - x.2.2) + x.2.1 * (1 - x.1.1) - (1 + x.1.1))
    / (x.2.1 * (1 - x.1.1) * x.1.2 + x.1.1 * (1 - x.2.2))

/-! ## The infrared integrals -/

/-- The integral `∫ u(1-u²)/Λ₀²`, which is logarithmically divergent for `λ → 0`. -/
@[expose] noncomputable def infraInt (lam : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, u * (1 - u ^ 2) / Lam0Sq 1 lam u

private lemma Lam0Sq_one (lam u : ℝ) : Lam0Sq 1 lam u = u ^ 2 + lam ^ 2 * (1 - u) := by
  rw [Lam0Sq]; ring

private lemma continuousOn_Lam0Sq_inv {lam : ℝ} (hl : 0 < lam) :
    ContinuousOn (fun u => (Lam0Sq 1 lam u)⁻¹) (Icc 0 1) := by
  refine ContinuousOn.inv₀ (by unfold Lam0Sq; fun_prop) fun u hu => ?_
  exact (Lam0Sq_pos one_pos hl hu).ne'

/-- The logarithm of `λ` and a convergent integral. -/
private lemma infraInt_eq {lam : ℝ} (hl : 0 < lam) : infraInt lam + 1 / 2 * Real.log (lam ^ 2)
    = ∫ u in (0:ℝ)..1, (lam ^ 2 / 2 * (Lam0Sq 1 lam u)⁻¹ - u ^ 3 * (Lam0Sq 1 lam u)⁻¹) := by
  have hc := continuousOn_Lam0Sq_inv hl
  have hd : ∀ u ∈ uIcc (0:ℝ) 1, HasDerivAt (fun u => 1 / 2 * Real.log (Lam0Sq 1 lam u))
      (1 / 2 * ((2 * u - lam ^ 2) * (Lam0Sq 1 lam u)⁻¹)) u := fun u hu => by
    rw [uIcc_of_le zero_le_one] at hu
    have h1 : HasDerivAt (fun u => Lam0Sq 1 lam u) (2 * u - lam ^ 2) u := by
      have := ((hasDerivAt_id u).pow 2).add (((hasDerivAt_id u).const_sub 1).const_mul (lam ^ 2))
      simp only [id] at this
      refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      simp [Lam0Sq]
    exact (h1.log (Lam0Sq_pos one_pos hl hu).ne').const_mul _ |>.congr_deriv (by
      simp only [div_eq_mul_inv])
  have hi : ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable (fun u => f u * (Lam0Sq 1 lam u)⁻¹) volume 0 1 := fun f hf => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]; exact hf.continuousOn.mul hc
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hi (fun u => 2 * u - lam ^ 2) (by fun_prop)).const_mul _)
  have e1 : Lam0Sq 1 lam 1 = 1 := by rw [Lam0Sq_one]; ring
  have e0 : Lam0Sq 1 lam 0 = lam ^ 2 := by rw [Lam0Sq_one]; ring
  rw [e1, e0, Real.log_one] at h0
  have h1 : 1 / 2 * Real.log (lam ^ 2) = -∫ u in (0:ℝ)..1,
      1 / 2 * ((2 * u - lam ^ 2) * (Lam0Sq 1 lam u)⁻¹) := by rw [h0]; ring
  rw [h1, infraInt, ← sub_eq_add_neg, ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr fun u _ => ?_
    ring
  · simpa only [div_eq_mul_inv] using hi (fun u => u * (1 - u ^ 2)) (by fun_prop)
  · exact (hi (fun u => 2 * u - lam ^ 2) (by fun_prop)).const_mul _

private lemma tendsto_infraInt :
    Tendsto (fun lam => infraInt lam + 1 / 2 * Real.log (lam ^ 2)) (𝓝[>] 0) (𝓝 (-(1 / 2))) := by
  have h : Tendsto (fun lam => ∫ u in (0:ℝ)..1,
      (lam ^ 2 / 2 * (Lam0Sq 1 lam u)⁻¹ - u ^ 3 * (Lam0Sq 1 lam u)⁻¹)) (𝓝[>] 0)
      (𝓝 (∫ u in (0:ℝ)..1, -u)) := by
    have hsmall : ∀ᶠ lam : ℝ in 𝓝[>] 0, lam ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2) ?_ ?_
      intervalIntegrable_const ?_
    · exact Eventually.of_forall fun lam => Measurable.aestronglyMeasurable (by
        unfold Lam0Sq; fun_prop)
    · filter_upwards [hsmall] with lam hl
      refine ae_of_all _ fun u hu => ?_
      rw [uIoc_of_le zero_le_one] at hu
      have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hp := Lam0Sq_pos one_pos hl.1 hu'
      have h1 : lam ^ 2 / 2 ≤ 1 * Lam0Sq 1 lam u := by
        have h2 : lam ^ 2 ≤ 1 := by nlinarith [hl.1, hl.2]
        rw [Lam0Sq_one]
        nlinarith [mul_nonneg (sq_nonneg lam) (sq_nonneg (u - 1)), sq_nonneg u, hu.1, hu.2,
          mul_le_mul_of_nonneg_right h2 (sq_nonneg u), sq_nonneg lam]
      have h3 : u ^ 3 ≤ 1 * Lam0Sq 1 lam u := by
        rw [Lam0Sq_one]
        have : 0 ≤ lam ^ 2 * (1 - u) := mul_nonneg (sq_nonneg _) (by linarith [hu.2])
        nlinarith [mul_le_mul_of_nonneg_left hu.2 (sq_nonneg u)]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv]
      have h4 := (div_le_iff₀ hp).2 h1
      have h5 := (div_le_iff₀ hp).2 h3
      have h6 : 0 ≤ lam ^ 2 / 2 / Lam0Sq 1 lam u := by positivity
      have h7 : 0 ≤ u ^ 3 / Lam0Sq 1 lam u := div_nonneg (pow_nonneg hu.1.le 3) hp.le
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    · refine ae_of_all _ fun u hu => ?_
      rw [uIoc_of_le zero_le_one] at hu
      have hL : ContinuousAt (fun lam => Lam0Sq 1 lam u) 0 := by unfold Lam0Sq; fun_prop
      have hL0 : Lam0Sq 1 0 u = u ^ 2 := by rw [Lam0Sq_one]; ring
      have hc : ContinuousAt (fun lam : ℝ => lam ^ 2 / 2 * (Lam0Sq 1 lam u)⁻¹
          - u ^ 3 * (Lam0Sq 1 lam u)⁻¹) 0 := by
        have hi := hL.inv₀ (by rw [hL0]; exact pow_ne_zero 2 hu.1.ne')
        exact ((by fun_prop : ContinuousAt (fun lam : ℝ => lam ^ 2 / 2) 0).mul hi).sub
          (continuousAt_const.mul hi)
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [hL0] at this
      refine this.congr' (EventuallyEq.refl _ _) |>.trans (le_of_eq ?_)
      congr 1
      have := hu.1.ne'
      field_simp; ring
  have e : ∫ u in (0:ℝ)..1, -u = -(1 / 2) := by
    rw [intervalIntegral.integral_neg, integral_id]; norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hl using (infraInt_eq hl).symm

/-- The factor of the outer photon in the infrared term. -/
@[expose] noncomputable def outerInt (lam : ℝ) : ℝ :=
  ∫ v in (0:ℝ)..1, 2 * (1 - v) * (v ^ 2 / (v ^ 2 + lam ^ 2 * (1 - v)))

private lemma ratio_bounds {lam v : ℝ} (hl : 0 < lam) (hv : v ∈ Icc (0:ℝ) 1) :
    0 < v ^ 2 + lam ^ 2 * (1 - v) := by
  rcases hv.1.eq_or_lt with rfl | h
  · simp; positivity
  · have : 0 ≤ 1 - v := by linarith [hv.2]
    positivity

private lemma continuousOn_ratio {lam : ℝ} (hl : 0 < lam) :
    ContinuousOn (fun v => v ^ 2 / (v ^ 2 + lam ^ 2 * (1 - v))) (Icc 0 1) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hv => (ratio_bounds hl hv).ne'

private lemma one_sub_ratio_le {lam v : ℝ} (hl : 0 < lam) (hv : v ∈ Ioo (0:ℝ) 1) :
    1 - v ^ 2 / (v ^ 2 + lam ^ 2 * (1 - v)) ≤ √lam * (√v)⁻¹ := by
  have hp := ratio_bounds hl ⟨hv.1.le, hv.2.le⟩
  have hv' : 0 < 1 - v := by linarith [hv.2]
  have ha := Real.sqrt_pos.2 hl
  have hb := Real.sqrt_pos.2 hv.1
  have ea := Real.sq_sqrt hl.le
  have eb := Real.sq_sqrt hv.1.le
  have hv2 : 0 < 1 - √v ^ 2 := by rw [eb]; exact hv'
  rw [one_sub_div hp.ne', ← div_eq_mul_inv, div_le_div_iff₀ hp hb, add_sub_cancel_left]
  set a := √lam; set b := √v
  rw [← ea, ← eb] at *
  set X := 1 - b ^ 2
  have hX0 : 0 < X := hv2
  have hX1 : X ≤ 1 := by simp only [X]; nlinarith [sq_nonneg b]
  rcases le_total b a with h | h
  · have h1 : (a ^ 2) ^ 2 * X * b ≤ (a ^ 2) ^ 2 * X * a := by gcongr
    have h2 : 0 ≤ a * (b ^ 2) ^ 2 := by positivity
    linarith
  · have h1 : (a ^ 2) ^ 2 * X * b ≤ (a ^ 2) ^ 2 * 1 * b := by gcongr
    have h2 : a * (a ^ 3 * b) ≤ a * (b ^ 3 * b) := by gcongr
    have h3 : 0 ≤ a * ((a ^ 2) ^ 2 * X) := by positivity
    nlinarith

private lemma abs_outerInt_sub_one_le {lam : ℝ} (hl : 0 < lam) :
    |outerInt lam - 1| ≤ √lam * (2 * ∫ v in (0:ℝ)..1, (√v)⁻¹) := by
  have hs : IntervalIntegrable (fun v : ℝ => (√v)⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]; exact integrableOn_inv_sqrt
  have hr : IntervalIntegrable (fun v => 2 * (1 - v) * (v ^ 2 / (v ^ 2 + lam ^ 2 * (1 - v))))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (by fun_prop : Continuous fun v : ℝ => 2 * (1 - v)).continuousOn.mul (continuousOn_ratio hl)
  have h1 : (1:ℝ) = ∫ v in (0:ℝ)..1, 2 * (1 - v) := by
    have h0 := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := 1) (f := fun _ : ℝ => (1:ℝ))
      (g := fun v : ℝ => v) intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, h0, integral_id]; norm_num
  have e : outerInt lam - 1 = ∫ v in (0:ℝ)..1, (2 * (1 - v) * (v ^ 2 / (v ^ 2 + lam ^ 2 * (1 - v)))
      - 2 * (1 - v)) := by
    rw [intervalIntegral.integral_sub hr ((by fun_prop : Continuous fun v : ℝ =>
      2 * (1 - v)).intervalIntegrable _ _), ← h1, outerInt]
  rw [e, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
    ((hs.const_mul 2).const_mul _)
  have hne : ∀ᵐ v : ℝ, v ≠ 1 := Measure.ae_ne volume 1
  filter_upwards [hne] with v hv1 hv
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1, lt_of_le_of_ne hv.2 hv1⟩
  have h2 := one_sub_ratio_le hl hv'
  have h3 : v ^ 2 / (v ^ 2 + lam ^ 2 * (1 - v)) ≤ 1 := by
    rw [div_le_one (ratio_bounds hl ⟨hv.1.le, hv.2⟩)]
    have := mul_nonneg (sq_nonneg lam) (by linarith [hv.2] : 0 ≤ 1 - v)
    linarith
  set r := v ^ 2 / (v ^ 2 + lam ^ 2 * (1 - v))
  have h4 : 0 ≤ √lam * (√v)⁻¹ := by positivity
  rw [show 2 * (1 - v) * r - 2 * (1 - v) = -(2 * (1 - v) * (1 - r)) by ring, norm_neg,
    Real.norm_of_nonneg (mul_nonneg (by linarith [hv.2]) (by linarith))]
  calc 2 * (1 - v) * (1 - r) ≤ 2 * 1 * (√lam * (√v)⁻¹) := by
        gcongr
        linarith [hv.1]
    _ = _ := by ring

/-- The factor of the outer photon for a vanishing photon mass. -/
lemma tendsto_outerInt : Tendsto outerInt (𝓝[>] 0) (𝓝 1) := by
  set C := 2 * ∫ v in (0:ℝ)..1, (√v)⁻¹
  have hsq : Tendsto (fun lam : ℝ => √lam * C) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun lam : ℝ => √lam * C) (𝓝 0) (𝓝 (√0 * C)) :=
      ((Real.continuous_sqrt.mul continuous_const).tendsto 0)
    simp only [Real.sqrt_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ lam : ℝ in 𝓝[>] 0, 0 < lam := self_mem_nhdsWithin
  have h := squeeze_zero_norm' (f := fun lam => outerInt lam - 1)
    (hpos.mono fun lam hl => abs_outerInt_sub_one_le hl) hsq
  simpa using h.add_const 1

lemma tendsto_infra_mul_outer :
    Tendsto (fun lam => -(infraInt lam * outerInt lam) - 1 / 2 * Real.log (lam ^ 2)) (𝓝[>] 0)
      (𝓝 (1 / 2)) := by
  set C := 2 * ∫ v in (0:ℝ)..1, (√v)⁻¹
  have hpos : ∀ᶠ lam : ℝ in 𝓝[>] 0, 0 < lam := self_mem_nhdsWithin
  have hsq : Tendsto (fun lam : ℝ => √lam * C) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun lam : ℝ => √lam * C) (𝓝 0) (𝓝 (√0 * C)) :=
      ((Real.continuous_sqrt.mul continuous_const).tendsto 0)
    simp only [Real.sqrt_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun lam => outerInt lam - 1) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' (hpos.mono fun lam hl => abs_outerInt_sub_one_le hl) hsq
  have h2 : Tendsto (fun lam => Real.log lam * (outerInt lam - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun lam : ℝ => |Real.log lam * lam ^ (1 / 2 : ℝ)| * |C|) (𝓝[>] 0)
        (𝓝 0) := by
      have := ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)).abs).mul_const |C|
      simpa using this
    refine squeeze_zero_norm' (hpos.mono fun lam hl => ?_) h3
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_outerInt_sub_one_le hl).trans ((le_abs_self _).trans ?_)
    rw [abs_mul, Real.sqrt_eq_rpow]
  have h4 := ((tendsto_infraInt.neg).sub (tendsto_infraInt.mul h1)).add h2
  simp only [mul_zero, neg_neg, sub_zero, add_zero] at h4
  refine h4.congr' (hpos.mono fun lam hl => ?_)
  simp only [Real.log_pow]
  push_cast; ring

/-! ## The splitting of (56) -/

/-- The second part of (56), which has a limit for `λ → 0`. -/
private noncomputable def regIId (lam : ℝ) (x : (ℝ × ℝ) × ℝ × ℝ) : ℝ :=
  x.1.1 * (1 - x.1.1) * x.2.1 * (1 - x.2.1)
    * (2 * (1 + x.1.1) * (1 - x.2.2) * (x.2.1 ^ 2 / (x.2.1 ^ 2 + lam ^ 2 * (1 - x.2.1)))
      + x.2.1 * (1 - x.1.1) - (1 + x.1.1))
    / ((x.2.1 ^ 2 + lam ^ 2 * (1 - x.2.1)) * x.1.1 * (1 - x.1.1) * x.1.2
      + x.2.1 * (1 - x.2.2) * Lam0Sq 1 lam x.1.1)

private lemma ae_interior : ∀ᵐ x ∂(volume.restrict (unitSq ×ˢ unitSq) : Measure ((ℝ × ℝ) × ℝ × ℝ)),
    x.1 ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 ∧ x.2 ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 := by
  rw [← volume_restrict_unitSq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_mem_unitSq,
    Measure.quasiMeasurePreserving_snd.ae ae_mem_unitSq] with x h1 h2 using ⟨h1, h2⟩

private lemma kernel56_split {lam : ℝ} (hl : 0 < lam) {x : (ℝ × ℝ) × ℝ × ℝ}
    (h1 : x.1 ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) (h2 : x.2 ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) :
    kernel56 lam x = -(x.1.1 * (1 - x.1.1 ^ 2) / Lam0Sq 1 lam x.1.1)
      * (2 * (1 - x.2.1) * (x.2.1 ^ 2 / (x.2.1 ^ 2 + lam ^ 2 * (1 - x.2.1)))) + regIId lam x := by
  obtain ⟨⟨u, z⟩, v, w⟩ := x
  simp only [mem_prod, mem_Ioo] at h1 h2
  have hu := h1.1.1; have hu' : 0 < 1 - u := by linarith [h1.1.2]
  have hz := h1.2.1; have hv := h2.1.1; have hv' : 0 < 1 - v := by linarith [h2.1.2]
  have hw : 0 < 1 - w := by linarith [h2.2.2]
  have hL := Lam0Sq_pos one_pos hl (u := u) ⟨hu.le, h1.1.2.le⟩
  have hV : 0 < v ^ 2 + lam ^ 2 * (1 - v) := by positivity
  simp only [kernel56, regIId, selfRatio]
  set L := Lam0Sq 1 lam u
  set V := v ^ 2 + lam ^ 2 * (1 - v)
  have hN : 0 < V * u * (1 - u) * z + v * (1 - w) * L := by positivity
  field_simp
  ring

private lemma measurable_regIId (lam : ℝ) : Measurable (regIId lam) := by
  unfold regIId Lam0Sq; fun_prop

private lemma integrable_bound : IntegrableOn (fun x : (ℝ × ℝ) × ℝ × ℝ =>
    2 * (((√x.1.1)⁻¹ * (√x.1.2)⁻¹) * ((√x.2.1)⁻¹ * (√(1 - x.2.2))⁻¹))) (unitSq ×ˢ unitSq) := by
  rw [IntegrableOn, ← volume_restrict_unitSq_prod]
  refine Integrable.const_mul ?_ _
  refine Integrable.mul_prod (f := fun p : ℝ × ℝ => (√p.1)⁻¹ * (√p.2)⁻¹)
    (g := fun q : ℝ × ℝ => (√q.1)⁻¹ * (√(1 - q.2))⁻¹) ?_ ?_
  · rw [volume_restrict_unitSq]; exact integrableOn_inv_sqrt.mul_prod integrableOn_inv_sqrt
  · rw [volume_restrict_unitSq]; exact integrableOn_inv_sqrt.mul_prod integrableOn_inv_sqrt_one_sub

private lemma norm_regIId_le {lam : ℝ} (hl : 0 < lam) {x : (ℝ × ℝ) × ℝ × ℝ}
    (h1 : x.1 ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) (h2 : x.2 ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) :
    ‖regIId lam x‖ ≤ 2 * (((√x.1.1)⁻¹ * (√x.1.2)⁻¹) * ((√x.2.1)⁻¹ * (√(1 - x.2.2))⁻¹)) := by
  obtain ⟨⟨u, z⟩, v, w⟩ := x
  simp only [mem_prod, mem_Ioo] at h1 h2
  have hu := h1.1.1; have hu' : 0 < 1 - u := by linarith [h1.1.2]
  have hz := h1.2.1; have hv := h2.1.1; have hv' : 0 < 1 - v := by linarith [h2.1.2]
  have hw : 0 < 1 - w := by linarith [h2.2.2]
  have hL : u ^ 2 ≤ Lam0Sq 1 lam u := by rw [Lam0Sq_one]; linarith [mul_pos (pow_pos hl 2) hu']
  have hVle : v ^ 2 ≤ v ^ 2 + lam ^ 2 * (1 - v) := by linarith [mul_pos (pow_pos hl 2) hv']
  have hr0 : 0 ≤ v ^ 2 / (v ^ 2 + lam ^ 2 * (1 - v)) := by positivity
  have hr1 : v ^ 2 / (v ^ 2 + lam ^ 2 * (1 - v)) ≤ 1 := by rwa [div_le_one (by positivity)]
  simp only [regIId]
  set L := Lam0Sq 1 lam u
  set V := v ^ 2 + lam ^ 2 * (1 - v)
  set r := v ^ 2 / V
  have hb : |2 * (1 + u) * (1 - w) * r + v * (1 - u) - (1 + u)| ≤ 4 := by
    have t1 : 0 ≤ 2 * (1 + u) * (1 - w) * r := by positivity
    have t2 : 2 * (1 + u) * (1 - w) * r ≤ 2 * (1 + 1) * 1 * 1 := by
      gcongr
      · exact h1.1.2.le
      · linarith [h2.2.1]
    have t3 : 0 ≤ v * (1 - u) := by positivity
    have t4 : v * (1 - u) ≤ 1 * 1 := by exact mul_le_mul h2.1.2.le (by linarith) hu'.le zero_le_one
    rw [abs_le]; constructor <;> linarith [h1.1.2]
  have hN0 : 0 < v ^ 2 * u * (1 - u) * z + v * (1 - w) * u ^ 2 := by positivity
  have hN : v ^ 2 * u * (1 - u) * z + v * (1 - w) * u ^ 2
      ≤ V * u * (1 - u) * z + v * (1 - w) * L := by gcongr
  have a1 := Real.sq_sqrt hu.le; have a2 := Real.sq_sqrt hz.le; have a3 := Real.sq_sqrt hv.le
  have a4 := Real.sq_sqrt hw.le; have a5 := Real.sq_sqrt hu'.le
  have b1 := Real.sqrt_pos.2 hu; have b2 := Real.sqrt_pos.2 hz; have b3 := Real.sqrt_pos.2 hv
  have b4 := Real.sqrt_pos.2 hw; have b5 := Real.sqrt_pos.2 hu'
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hN0.trans_le hN), abs_mul,
    abs_of_pos (by positivity : 0 < u * (1 - u) * v * (1 - v))]
  have hb5 : √(1 - u) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  calc _ ≤ u * (1 - u) * v * 1 * 4 / (v ^ 2 * u * (1 - u) * z + v * (1 - w) * u ^ 2) := by
        gcongr; linarith
    _ = 4 * (1 - u) / (v * (1 - u) * z + u * (1 - w)) := by field_simp
    _ ≤ 2 / (√u * √z * (√v * √(1 - w))) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : 2 * (√v * √(1 - u) * √z * (√u * √(1 - w))) ≤ v * (1 - u) * z + u * (1 - w) := by
          have e : v * (1 - u) * z + u * (1 - w)
              = (√v * √(1 - u) * √z) ^ 2 + (√u * √(1 - w)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, a1, a2, a3, a4, a5]
          rw [e]
          nlinarith [sq_nonneg (√v * √(1 - u) * √z - √u * √(1 - w))]
        have h4 : (1 - u) ≤ √(1 - u) := by nlinarith
        calc 4 * (1 - u) * (√u * √z * (√v * √(1 - w)))
            ≤ 4 * √(1 - u) * (√u * √z * (√v * √(1 - w))) := by gcongr
          _ = 2 * (2 * (√v * √(1 - u) * √z * (√u * √(1 - w)))) := by ring
          _ ≤ _ := by gcongr
    _ = _ := by simp only [mul_inv, div_eq_mul_inv]

private lemma integral_infra (lam : ℝ) :
    ∫ x in unitSq ×ˢ unitSq, -(x.1.1 * (1 - x.1.1 ^ 2) / Lam0Sq 1 lam x.1.1)
      * (2 * (1 - x.2.1) * (x.2.1 ^ 2 / (x.2.1 ^ 2 + lam ^ 2 * (1 - x.2.1))))
      = -(infraInt lam * outerInt lam) := by
  have key : ∀ f : ℝ → ℝ, ∫ p in unitSq, f p.1 = ∫ t in (0:ℝ)..1, f t := fun f => by
    rw [volume_restrict_unitSq, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc]
    have := integral_prod_mul (μ := volume.restrict (Icc (0:ℝ) 1))
      (ν := volume.restrict (Icc (0:ℝ) 1)) f fun _ => (1:ℝ)
    simpa using this
  rw [← volume_restrict_unitSq_prod, integral_prod_mul
    (fun p : ℝ × ℝ => -(p.1 * (1 - p.1 ^ 2) / Lam0Sq 1 lam p.1))
    (fun q : ℝ × ℝ => 2 * (1 - q.1) * (q.1 ^ 2 / (q.1 ^ 2 + lam ^ 2 * (1 - q.1)))),
    key fun u => -(u * (1 - u ^ 2) / Lam0Sq 1 lam u),
    key fun v => 2 * (1 - v) * (v ^ 2 / (v ^ 2 + lam ^ 2 * (1 - v))),
    intervalIntegral.integral_neg, infraInt, outerInt]
  ring

private lemma tendsto_regIId {x : (ℝ × ℝ) × ℝ × ℝ}
    (h1 : x.1 ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) (h2 : x.2 ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) :
    Tendsto (fun lam => regIId lam x) (𝓝[>] 0) (𝓝 (regularIId x)) := by
  obtain ⟨⟨u, z⟩, v, w⟩ := x
  simp only [mem_prod, mem_Ioo] at h1 h2
  have hu := h1.1.1; have hu' : 0 < 1 - u := by linarith [h1.1.2]
  have hz := h1.2.1; have hv := h2.1.1; have hv' : 0 < 1 - v := by linarith [h2.1.2]
  have hw : 0 < 1 - w := by linarith [h2.2.2]
  have hc : ContinuousAt (fun lam => regIId lam ((u, z), v, w)) 0 := by
    unfold regIId Lam0Sq
    refine ContinuousAt.div ?_ (by fun_prop) ?_
    · refine ContinuousAt.mul (by fun_prop) (ContinuousAt.sub (ContinuousAt.add
        (ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) ?_))
        (by fun_prop)) (by fun_prop))
      simp; exact hv.ne'
    · simp only
      have : 0 < (v ^ 2 + 0 ^ 2 * (1 - v)) * u * (1 - u) * z
        + v * (1 - w) * (1 ^ 2 * u ^ 2 + 0 ^ 2 * (1 - u)) := by positivity
      exact this.ne'
  have h0 : regIId 0 ((u, z), v, w) = regularIId ((u, z), v, w) := by
    simp only [regIId, regularIId, Lam0Sq]
    have e : v ^ 2 / (v ^ 2 + 0 ^ 2 * (1 - v)) = 1 := by
      rw [zero_pow two_ne_zero, zero_mul, add_zero, div_self (pow_ne_zero 2 hv.ne')]
    rw [e]
    have : 0 < v * (1 - u) * z + u * (1 - w) := by positivity
    have : 0 < (v ^ 2 + 0 ^ 2 * (1 - v)) * u * (1 - u) * z
        + v * (1 - w) * (1 ^ 2 * u ^ 2 + 0 ^ 2 * (1 - u)) := by positivity
    rw [div_eq_div_iff this.ne' (by positivity)]
    ring
  rw [← h0]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- `regularIId` is integrable. -/
lemma integrableOn_regularIId : IntegrableOn regularIId (unitSq ×ˢ unitSq) := by
  refine integrable_bound.mono' (Measurable.aestronglyMeasurable (by unfold regularIId; fun_prop)) ?_
  filter_upwards [ae_interior] with x ⟨h1, h2⟩
  refine le_of_tendsto (tendsto_regIId h1 h2).norm ?_
  filter_upwards [self_mem_nhdsWithin] with lam hl using norm_regIId_le hl h1 h2
/-- **The infrared divergence of IId.** For `λ → 0` the magnetic moment of IId is
`½ ln λ² + ½` plus a convergent integral. -/
theorem tendsto_momentIId :
    Tendsto (fun lam => momentIId lam - 1 / 2 * Real.log (lam ^ 2)) (𝓝[>] 0)
      (𝓝 (1 / 2 + ∫ x in unitSq ×ˢ unitSq, regularIId x)) := by
  have hpos : ∀ᶠ lam : ℝ in 𝓝[>] 0, 0 < lam := self_mem_nhdsWithin
  have h1 : Tendsto (fun lam => ∫ x in unitSq ×ˢ unitSq, regIId lam x) (𝓝[>] 0)
      (𝓝 (∫ x in unitSq ×ˢ unitSq, regularIId x)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun lam => (measurable_regIId lam).aestronglyMeasurable)
      (hpos.mono fun lam hl => ?_) integrable_bound ?_
    · filter_upwards [ae_interior] with x ⟨h1, h2⟩ using norm_regIId_le hl h1 h2
    · filter_upwards [ae_interior] with x ⟨h1, h2⟩
        using tendsto_regIId h1 h2
  refine (tendsto_infra_mul_outer.add h1).congr' (hpos.mono fun lam hl => ?_)
  have hreg : IntegrableOn (regIId lam) (unitSq ×ˢ unitSq) := by
    refine integrable_bound.mono' (measurable_regIId lam).aestronglyMeasurable ?_
    filter_upwards [ae_interior] with x ⟨h1, h2⟩ using norm_regIId_le hl h1 h2
  have hinf : IntegrableOn (fun x : (ℝ × ℝ) × ℝ × ℝ =>
      -(x.1.1 * (1 - x.1.1 ^ 2) / Lam0Sq 1 lam x.1.1)
      * (2 * (1 - x.2.1) * (x.2.1 ^ 2 / (x.2.1 ^ 2 + lam ^ 2 * (1 - x.2.1)))))
      (unitSq ×ˢ unitSq) := by
    refine ContinuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)) ?_
    refine ContinuousOn.mul (ContinuousOn.neg (ContinuousOn.div (by fun_prop)
      (by unfold Lam0Sq; fun_prop) fun x hx => (Lam0Sq_pos one_pos hl hx.1.1).ne'))
      (ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun x hx => (ratio_bounds hl hx.2.1).ne'))
  have e : momentIId lam = -(infraInt lam * outerInt lam)
      + ∫ x in unitSq ×ˢ unitSq, regIId lam x := by
    rw [momentIId, ← integral_infra, ← integral_add hinf hreg]
    refine integral_congr_ae ?_
    filter_upwards [ae_interior] with x ⟨h1, h2⟩ using kernel56_split hl h1 h2
  simp only [e]; ring

end KarplusKroll
