/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.IIdLimit
public import KarplusKroll.ForMathlib.Analysis.SpecialFunctions.RealPolylog
import KarplusKroll.ForMathlib.MeasureTheory.Integral.FiberSubstitution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The magnetic moment of diagram IId in closed form

## Main statements

* `KarplusKroll.integral_regularIId`: the convergent part of IId is `-1/24 - π²/18`.
* `KarplusKroll.magneticMoment_IId`: for `λ → 0` the magnetic moment of IId, in units of `(α/π)²`,
  is `11/24 - π²/18 + ½ ln λ²`, Karplus–Kroll (57).
-/

public section

open MeasureTheory Set Filter Topology Real

namespace KarplusKroll

/-! ## Elementary integrals -/

private lemma integral_z {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (N : ℝ) :
    ∫ z in (0:ℝ)..1, N / (a * z + b * w) = N * ((log (a + b * w) - log (b * w)) / a) := by
  have hpos : ∀ z ∈ uIcc (0:ℝ) 1, 0 < a * z + b * w := fun z hz => by
    rw [uIcc_of_le zero_le_one] at hz
    have := mul_nonneg ha.le hz.1; positivity
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z => N * (log (a * z + b * w) / a)) (f' := fun z => N / (a * z + b * w))
    (a := 0) (b := 1) (fun z hz => by
      have h1 : HasDerivAt (fun z => a * z + b * w) a z := by
        simpa using ((hasDerivAt_id z).const_mul a).add_const (b * w)
      refine (((h1.log (hpos z hz).ne').div_const a).const_mul N).congr_deriv ?_
      have := (hpos z hz).ne'
      field_simp)
    (ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop)
      fun z hz => (hpos z hz).ne'))
  rw [h]; simp only [mul_one, mul_zero, zero_add]; ring

/-- `∫∫ 1/(az+bw)` over the unit square. -/
private noncomputable def intP (a b : ℝ) : ℝ :=
  ((a + b) * log (a + b) - a * log a - b * log b) / (a * b)

/-- `∫∫ w/(az+bw)` over the unit square. -/
private noncomputable def intQ (a b : ℝ) : ℝ :=
  (log (a + b) - log b + a / b - (a / b) ^ 2 * (log (a + b) - log a)) / (2 * a)

private lemma integral_w {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : ℝ) :
    ∫ w in (0:ℝ)..1, (A * w + B) * ((log (a + b * w) - log (b * w)) / a)
      = A * intQ a b + B * intP a b := by
  have hpos : ∀ w ∈ Icc (0:ℝ) 1, 0 < a + b * w := fun w hw => by
    have := mul_nonneg hb.le hw.1; positivity
  have hlog : ContinuousOn (fun w => log (a + b * w)) (Icc 0 1) :=
    ContinuousOn.log (by fun_prop) fun w hw => (hpos w hw).ne'
  have hml : Continuous fun w : ℝ => w * log w := Real.continuous_mul_log
  set Φ : ℝ → ℝ := fun w => (A * ((w ^ 2 / 2 - a ^ 2 / (2 * b ^ 2)) * log (a + b * w) - w ^ 2 / 4
      + a * w / (2 * b) - w ^ 2 / 2 * log b - (w * (w * log w) / 2 - w ^ 2 / 4))
    + B * (((a + b * w) * log (a + b * w) - b * w) / b - w * log b - (w * log w - w))) / a
  have hc : ContinuousOn Φ (Icc 0 1) := by
    have h2 : ContinuousOn (fun w : ℝ => w * log w) (Icc 0 1) := hml.continuousOn
    refine ContinuousOn.div_const (ContinuousOn.add (continuousOn_const.mul ?_)
      (continuousOn_const.mul ?_)) a
    · exact (((((by fun_prop : Continuous fun w : ℝ => w ^ 2 / 2 - a ^ 2 / (2 * b ^ 2)).continuousOn.mul
        hlog).sub (by fun_prop)).add (by fun_prop)).sub (by fun_prop)).sub
          (((continuousOn_id.mul h2).div_const 2).sub (by fun_prop))
    · exact (((((by fun_prop : Continuous fun w : ℝ => a + b * w).continuousOn.mul hlog).sub
        (by fun_prop)).div_const b).sub (by fun_prop)).sub (h2.sub (by fun_prop))
  have hd : ∀ w ∈ Ioo (0:ℝ) 1, HasDerivAt Φ
      ((A * w + B) * ((log (a + b * w) - log (b * w)) / a)) w := fun w hw => by
    have hw0 := hw.1.ne'
    have hp := (hpos w ⟨hw.1.le, hw.2.le⟩).ne'
    have h1 : HasDerivAt (fun w => a + b * w) b w := by
      simpa using ((hasDerivAt_id w).const_mul b).const_add a
    have h2 := h1.log hp
    have h3 := (hasDerivAt_log hw0)
    have hid := hasDerivAt_id w
    have hsq := hid.pow 2
    have d1 := ((hsq.div_const 2).sub_const (a ^ 2 / (2 * b ^ 2))).mul h2
    have d2 := (hid.mul (hid.mul h3)).div_const 2
    have dA := ((((d1.sub (hsq.div_const 4)).add ((hid.const_mul a).div_const (2 * b))).sub
      ((hsq.div_const 2).mul_const (log b))).sub (d2.sub (hsq.div_const 4))).const_mul A
    have dB := (((((h1.mul h2).sub (hid.const_mul b)).div_const b).sub (hid.mul_const (log b))).sub
      ((hid.mul h3).sub hid)).const_mul B
    refine ((dA.add dB).div_const a).congr_deriv ?_
    rw [log_mul hb.ne' hw0]
    simp only [id, Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have key : ∀ s P β ω : ℝ, s = a + b * w → s ≠ 0 →
        (A * (2 * w * 1 / 2 * P + (w ^ 2 / 2 - a ^ 2 / (2 * b ^ 2)) * (b / s) - 2 * w * 1 / 4
          + a * 1 / (2 * b) - 2 * w * 1 / 2 * β - ((1 * (w * ω) + w * (1 * ω + w * w⁻¹)) / 2
          - 2 * w * 1 / 4)) + B * ((b * P + s * (b / s) - b * 1) / b - 1 * β
          - (1 * ω + w * w⁻¹ - 1))) / a = (A * w + B) * ((P - (β + ω)) / a) := by
      intro s P β ω hs hs0
      have e : w ^ 2 / 2 - a ^ 2 / (2 * b ^ 2) = s * (b * w - a) / (2 * b ^ 2) := by
        rw [hs]; field_simp; ring
      rw [e]
      field_simp
      ring
    exact key _ _ _ _ rfl hp
  have hi : IntervalIntegrable (fun w => (A * w + B) * ((log (a + b * w) - log (b * w)) / a))
      volume 0 1 := by
    have h1 : IntervalIntegrable (fun w => (A * w + B) * ((log (a + b * w) - log b) / a))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact (by fun_prop : Continuous fun w => A * w + B).continuousOn.mul
        ((hlog.sub continuousOn_const).div_const a)
    have h2 : IntervalIntegrable (fun w => (A * w + B) / a * log w) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_log').continuousOn_mul
        (by fun_prop : Continuous fun w => (A * w + B) / a).continuousOn
    refine (h1.sub h2).congr fun w hw => ?_
    rw [uIoc_of_le zero_le_one] at hw
    rw [log_mul hb.ne' hw.1.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hi]
  simp only [Φ, intP, intQ]
  simp only [log_one, log_zero, mul_zero, mul_one, zero_mul, add_zero, zero_div, sub_zero, one_pow]
  field_simp
  ring

/-! ## The integrals over two parameters -/

/-- The integral over `z` and `w`. -/
private noncomputable def intZW (p : ℝ × ℝ) : ℝ :=
  (1 - p.1) * (1 - p.2) * (2 * (1 + p.1) * intQ (p.2 * (1 - p.1)) p.1
    + (p.2 * (1 - p.1) - (1 + p.1)) * intP (p.2 * (1 - p.1)) p.1)

private lemma measurePreserving_comm :
    MeasurePreserving (fun x : (ℝ × ℝ) × ℝ × ℝ => ((x.1.1, x.2.1), x.1.2, x.2.2))
      ((volume.restrict unitSq).prod (volume.restrict unitSq))
      ((volume.restrict unitSq).prod (volume.restrict unitSq)) := by
  set I : Measure ℝ := volume.restrict (Icc 0 1)
  rw [volume_restrict_unitSq]
  have h1 := measurePreserving_prodAssoc I I (I.prod I)
  have h2 : MeasurePreserving (fun y : ℝ × ℝ × ℝ => (y.2.1, y.1, y.2.2)) (I.prod (I.prod I))
      (I.prod (I.prod I)) :=
    (measurePreserving_prodAssoc I I I).comp
      (((Measure.measurePreserving_swap (μ := I) (ν := I)).prod (MeasurePreserving.id I)).comp
        (measurePreserving_prodAssoc I I I).symm)
  exact (h1.symm).comp (((MeasurePreserving.id I).prod h2).comp h1)

private lemma integral_regularIId_eq :
    IntegrableOn intZW unitSq ∧ ∫ x in unitSq ×ˢ unitSq, regularIId x = ∫ p in unitSq, intZW p := by
  have hi := integrableOn_regularIId
  rw [IntegrableOn, ← volume_restrict_unitSq_prod] at hi
  rw [← volume_restrict_unitSq_prod]
  have hm := measurePreserving_comm
  set κ := (volume.restrict unitSq : Measure (ℝ × ℝ)).prod (volume.restrict unitSq)
  have hmeas : Measurable regularIId := by unfold regularIId; fun_prop
  set F : (ℝ × ℝ) × ℝ × ℝ → ℝ := fun x => regularIId ((x.1.1, x.2.1), x.1.2, x.2.2)
  have hF : Integrable F κ := hm.integrable_comp_of_integrable hi
  have e1 : ∫ x, regularIId x ∂κ = ∫ x, F x ∂κ := by
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hmeas.aestronglyMeasurable, hm.map_eq]
  have key : ∀ᵐ p ∂(volume.restrict unitSq), ∫ q in unitSq, F (p, q) = intZW p := by
    filter_upwards [ae_mem_unitSq, hF.prod_right_ae] with p hp hip
    have hu := hp.1.1; have hu' : 0 < 1 - p.1 := by linarith [hp.1.2]
    have hv := hp.2.1
    have ha : 0 < p.2 * (1 - p.1) := by positivity
    rw [volume_restrict_unitSq] at hip ⊢
    rw [integral_prod_symm _ hip, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have e2 : ∀ w ∈ Ioo (0:ℝ) 1, ∫ z in Icc (0:ℝ) 1, F (p, z, w)
        = (1 - p.1) * (1 - p.2) * ((2 * (1 + p.1) * (1 - w) + (p.2 * (1 - p.1) - (1 + p.1)))
          * ((log (p.2 * (1 - p.1) + p.1 * (1 - w)) - log (p.1 * (1 - w))) / (p.2 * (1 - p.1)))) :=
      fun w hw => by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          ← integral_z ha hu (by linarith [hw.2] : 0 < 1 - w), ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun z _ => ?_
        simp only [F, regularIId]; ring
    have e3 : ∫ w in (0:ℝ)..1, ∫ z in Icc (0:ℝ) 1, F (p, z, w)
        = ∫ w in (0:ℝ)..1, (fun t => (1 - p.1) * (1 - p.2)
          * ((2 * (1 + p.1) * t + (p.2 * (1 - p.1) - (1 + p.1)))
          * ((log (p.2 * (1 - p.1) + p.1 * t) - log (p.1 * t)) / (p.2 * (1 - p.1))))) (1 - w) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (1:ℝ)] with w h1 hw
      rw [uIoc_of_le zero_le_one] at hw
      exact e2 w ⟨hw.1, lt_of_le_of_ne hw.2 h1⟩
    rw [e3, intervalIntegral.integral_comp_sub_left (fun t => (1 - p.1) * (1 - p.2)
          * ((2 * (1 + p.1) * t + (p.2 * (1 - p.1) - (1 + p.1)))
          * ((log (p.2 * (1 - p.1) + p.1 * t) - log (p.1 * t)) / (p.2 * (1 - p.1))))) (1:ℝ)]
    simp only [sub_self, sub_zero]
    rw [intervalIntegral.integral_const_mul, integral_w ha hu, intZW]
  refine ⟨(hF.integral_prod_left).congr key, ?_⟩
  rw [e1, integral_prod _ hF]
  exact integral_congr_ae key

/-- The triangle `0 < u < x < 1`. -/
private def triangle : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}

private lemma measurableSet_triangle : MeasurableSet triangle :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))

private noncomputable def coefP (x : ℝ) : ℝ := -((1 - x) * log (1 - x) + x * log x) / (x * (1 - x))

private noncomputable def coefQ (x : ℝ) : ℝ :=
  (-log x + (1 - x) / x + ((1 - x) / x) ^ 2 * log (1 - x)) / (2 * (1 - x))

/-- The integrand after the substitution `v = u(1-x)/(x(1-u))`. -/
private noncomputable def triInt (p : ℝ × ℝ) : ℝ :=
  (2 * coefQ p.2 - coefP p.2) / p.2 ^ 2 * ((p.2 - p.1) / (1 - p.1))
    + (2 * coefQ p.2 - coefP p.2 + (1 - p.2) / p.2 * coefP p.2) / p.2 ^ 2
      * (p.1 * (p.2 - p.1) / (1 - p.1))

private lemma measurable_intZW : Measurable intZW := by
  unfold intZW intP intQ; fun_prop

private lemma triInt_eq {u x : ℝ} (hu : 0 < u) (hux : u < x) (hx : x < 1) :
    |-(u / (x ^ 2 * (1 - u)))| * intZW (u, u * (1 - x) / (x * (1 - u))) = triInt (u, x) := by
  have hx0 : 0 < x := hu.trans hux
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 < 1 - u := by linarith
  have ea : u * (1 - x) / (x * (1 - u)) * (1 - u) = u * (1 - x) / x := by field_simp
  have eab : u * (1 - x) / x + u = u / x := by field_simp; ring
  rw [abs_neg, abs_of_pos (by positivity)]
  simp only [intZW, triInt, coefP, coefQ, intP, intQ]
  rw [ea, eab, log_div hu.ne' hx0.ne', log_div (by positivity) hx0.ne', log_mul hu.ne' h1.ne']
  generalize log u = L
  generalize log x = l
  generalize log (1 - x) = m
  field_simp
  ring

private lemma integral_intZW (hi : IntegrableOn intZW unitSq) :
    IntegrableOn triInt triangle ∧ ∫ p in unitSq, intZW p = ∫ p in triangle, triInt p := by
  have hS : (volume.restrict unitSq : Measure (ℝ × ℝ))
      = volume.restrict (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
    rw [volume_restrict_unitSq, Measure.volume_eq_prod, ← Measure.prod_restrict,
      restrict_Ioo_eq_restrict_Icc]
  rw [IntegrableOn, hS] at hi
  rw [hS]
  have h := integrableOn_and_integral_fiber (ν := (volume : Measure ℝ))
    (S := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) (T := triangle)
    (measurableSet_Ioo.prod measurableSet_Ioo) measurableSet_triangle
    (φ := fun u x => u * (1 - x) / (x * (1 - u))) (φ' := fun u x => -(u / (x ^ 2 * (1 - u))))
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
    (fun u x hp => by
      obtain ⟨hu, hux, hx⟩ := hp
      simp only at hu hux hx
      have hx0 : x ≠ 0 := (hu.trans hux).ne'
      have h2 : 1 - u ≠ 0 := by linarith
      refine ((((hasDerivAt_id x).const_sub 1).const_mul u).div
        ((hasDerivAt_id x).mul_const (1 - u)) (mul_ne_zero hx0 h2)).congr_deriv ?_
      simp only [id]
      field_simp; ring)
    (fun u x hp y hq hxy => by
      obtain ⟨hu, hux, hx⟩ := hp
      obtain ⟨-, huy, hy⟩ := hq
      simp only at hu hux hx huy hy hxy
      have hx0 : 0 < x := hu.trans hux
      have hy0 : 0 < y := hu.trans huy
      have h2 : 0 < 1 - u := by linarith
      rw [div_eq_div_iff (by positivity) (by positivity)] at hxy
      have : u * (1 - u) * (y - x) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by positivity)
      · linarith)
    (fun u => by
      ext v
      simp only [mem_image, mem_ofPred_eq, mem_prod, mem_Ioo, triangle]
      constructor
      · rintro ⟨x, ⟨hu, hux, hx⟩, rfl⟩
        have hx0 : 0 < x := hu.trans hux
        have h1 : 0 < 1 - x := by linarith
        have h2 : 0 < 1 - u := by linarith
        refine ⟨⟨hu, by linarith⟩, by positivity, ?_⟩
        rw [div_lt_one (by positivity)]; linarith
      · rintro ⟨⟨hu, hu1⟩, hv, hv1⟩
        have h2 : 0 < 1 - u := by linarith
        have h3 : 0 < v * (1 - u) := by positivity
        have h4 : v * (1 - u) < 1 * (1 - u) := by gcongr
        refine ⟨u / (u + v * (1 - u)), ⟨hu, ?_, ?_⟩, ?_⟩
        · rw [lt_div_iff₀ (by positivity)]; nlinarith
        · rw [div_lt_one (by positivity)]; linarith
        · field_simp; ring)
    measurable_intZW hi
  have e : ∀ p ∈ triangle, |-(p.1 / (p.2 ^ 2 * (1 - p.1)))|
      * intZW (p.1, p.1 * (1 - p.2) / (p.2 * (1 - p.1))) = triInt p := fun p hp =>
    triInt_eq hp.1 hp.2.1 hp.2.2
  refine ⟨h.1.congr_fun e measurableSet_triangle, ?_⟩
  rw [Measure.volume_eq_prod, ← h.2]
  exact setIntegral_congr_fun measurableSet_triangle e

/-! ## The integral over `u` -/

private lemma integral_U {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (A B : ℝ) :
    ∫ u in (0:ℝ)..x, (A * ((x - u) / (1 - u)) + B * (u * (x - u) / (1 - u)))
      = A * (x + (1 - x) * log (1 - x)) + B * (x - x ^ 2 / 2 + (1 - x) * log (1 - x)) := by
  have hne : ∀ u ∈ uIcc 0 x, 1 - u ≠ 0 := fun u hu => by
    rw [uIcc_of_le h0.le] at hu; linarith [hu.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => A * (u + (1 - x) * log (1 - u))
      + B * (u ^ 2 / 2 + (1 - x) * u + (1 - x) * log (1 - u)))]
  · simp only [sub_zero, log_one]; ring
  · intro u hu
    have hl := (((hasDerivAt_id u).const_sub 1).log (hne u hu)).const_mul (1 - x)
    have hid := hasDerivAt_id u
    refine (((hid.add hl).const_mul A).add (((((hid.pow 2).div_const 2).add
      (hid.const_mul (1 - x))).add hl).const_mul B)).congr_deriv ?_
    have := hne u hu
    simp only [id, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp; ring
  · refine ContinuousOn.intervalIntegrable ?_
    exact (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) hne)).add
      (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) hne))

/-- The integrand of the last integral. -/
private noncomputable def lastInt (x : ℝ) : ℝ :=
  (2 * coefQ x - coefP x) / x ^ 2 * (x + (1 - x) * log (1 - x))
    + (2 * coefQ x - coefP x + (1 - x) / x * coefP x) / x ^ 2
      * (x - x ^ 2 / 2 + (1 - x) * log (1 - x))

private lemma integral_triInt (hi : IntegrableOn triInt triangle) :
    IntervalIntegrable lastInt volume 0 1 ∧
      ∫ p in triangle, triInt p = ∫ x in (0:ℝ)..1, lastInt x := by
  have hi' := (integrable_indicator_iff measurableSet_triangle).2 hi
  rw [Measure.volume_eq_prod] at hi'
  have e : ∀ x, ∫ u, triangle.indicator triInt (u, x) = (Ioo (0:ℝ) 1).indicator lastInt x := by
    intro x
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · have e1 : (fun u => triangle.indicator triInt (u, x))
          = (Ioo 0 x).indicator fun u => triInt (u, x) := by
        funext u
        by_cases hu : u ∈ Ioo 0 x
        · rw [indicator_of_mem hu, indicator_of_mem (show (u, x) ∈ triangle from
            ⟨hu.1, hu.2, hx.2⟩)]
        · rw [indicator_of_notMem hu, indicator_of_notMem fun h : (u, x) ∈ triangle =>
            hu ⟨h.1, h.2.1⟩]
      rw [e1, integral_indicator measurableSet_Ioo, indicator_of_mem hx,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.1.le]
      simp only [triInt]
      rw [integral_U hx.1 hx.2, lastInt]
    · rw [indicator_of_notMem hx]
      refine integral_eq_zero_of_ae (ae_of_all _ fun u => ?_)
      exact indicator_of_notMem (fun h : (u, x) ∈ triangle => hx ⟨h.1.trans h.2.1, h.2.2⟩) _
  have h1 := hi'.integral_prod_right
  simp only [e] at h1
  rw [integrable_indicator_iff measurableSet_Ioo] at h1
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 h1, ?_⟩
  rw [← integral_indicator measurableSet_triangle, Measure.volume_eq_prod,
    integral_prod_symm _ hi']
  simp only [e]
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-! ## The last integral -/

/-- A primitive of `lastInt`. -/
private noncomputable def prim (x : ℝ) : ℝ :=
  (1 - x) * ((1 - x) * log (1 - x)) / (2 * x ^ 2) * log x + (2 - 3 * x) / (4 * x) * log x
    - (1 + 2 * x) / (3 * x ^ 3) * ((1 - x) * log (1 - x)) ^ 2
    - (11 + 3 * x) / (12 * x ^ 2) * ((1 - x) * log (1 - x)) - 7 / (12 * x) - li2 x / 3

private lemma hasDerivAt_prim {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt prim (lastInt x) x := by
  have h0 := hx.1.ne'
  have h1 : 1 - x ≠ 0 := by linarith [hx.2]
  have hid := hasDerivAt_id x
  have hs := hid.const_sub 1
  have hm := hs.log h1
  have hl := hasDerivAt_log h0
  have ht := hs.mul hm
  have d1 := ((hs.mul ht).div ((hid.pow 2).const_mul 2) (by simpa using h0)).mul hl
  have d2 := (((hid.const_mul 3).const_sub 2).div (hid.const_mul 4) (by simpa using h0)).mul hl
  have d3 := (((hid.const_mul 2).const_add 1).div ((hid.pow 3).const_mul 3)
    (by simpa using h0)).mul (ht.pow 2)
  have d4 := (((hid.const_mul 3).const_add 11).div ((hid.pow 2).const_mul 12)
    (by simpa using h0)).mul ht
  have d5 := (hasDerivAt_const x (7:ℝ)).div (hid.const_mul 12) (by simpa using h0)
  refine (((((d1.add d2).sub d3).sub d4).sub d5).sub
    ((hasDerivAt_li2 hx.2 h0).div_const 3)).congr_deriv ?_
  simp only [id, Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, lastInt,
    coefP, coefQ]
  generalize log (1 - x) = m
  generalize log x = l
  field_simp
  ring

private lemma tendsto_prim_one : Tendsto prim (𝓝[<] 1) (𝓝 (-7 / 12 - π ^ 2 / 18)) := by
  have ht : ContinuousAt (fun x : ℝ => (1 - x) * log (1 - x)) 1 :=
    (Real.continuous_mul_log.comp (by fun_prop : Continuous fun x : ℝ => 1 - x)).continuousAt
  have hl : ContinuousAt log 1 := continuousAt_log one_ne_zero
  have hc : ContinuousAt prim 1 := by
    unfold prim
    refine ((((ContinuousAt.add ?_ ?_).sub ?_).sub ?_).sub ?_).sub
      ((continuousAt_li2 le_rfl).div_const 3)
    · exact (((by fun_prop : ContinuousAt (fun x : ℝ => 1 - x) 1).mul ht).div (by fun_prop)
        (by norm_num)).mul hl
    · exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)).mul hl
    · exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)).mul (ht.pow 2)
    · exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)).mul ht
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have e : prim 1 = -7 / 12 - π ^ 2 / 18 := by
    simp only [prim, li2_one, log_one, sub_self, log_zero]; ring
  rw [← e]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_prim_zero : Tendsto prim (𝓝[>] 0) (𝓝 (-13 / 24)) := by
  set r : ℝ → ℝ := fun x => (log (1 - x) + x + x ^ 2 / 2 + x ^ 3 / 3) / x ^ 3
  have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo (0:ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => 2 * x) (hsmall.mono fun x hx => ?_)
      (by simpa using hid.const_mul 2)
    have hx0 := hx.1
    have hb := Real.abs_log_sub_add_sum_range_le (x := x) (by
      rw [abs_of_pos hx0]; linarith [hx.2]) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_of_pos hx0] at hb
    norm_num at hb
    have e : log (1 - x) + x + x ^ 2 / 2 + x ^ 3 / 3 = x + x ^ 2 / 2 + x ^ 3 / 3 + log (1 - x) := by
      ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hx0 3), div_le_iff₀ (pow_pos hx0 3), e]
    refine hb.trans ?_
    rw [div_le_iff₀ (by linarith [hx.2])]
    have : 0 < x ^ 4 := by positivity
    nlinarith [hx.2]
  have hxl : Tendsto (fun x : ℝ => x * log x) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_mul_log.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using this
  have hli : Tendsto li2 (𝓝[>] 0) (𝓝 0) := by
    have := (continuousAt_li2 zero_le_one).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using this
  set P : ℝ × ℝ × ℝ × ℝ → ℝ := fun q =>
    q.2.2.1 * (q.2.1 * q.1 ^ 2 / 2 - q.2.1 * q.1 + q.2.1 / 2 - q.1 ^ 2 / 6 + q.1 / 12 - 1 / 6)
     + q.2.1 ^ 2 * (-2 * q.1 ^ 6 / 3 + q.1 ^ 5 - q.1 ^ 3 / 3)
     + q.2.1 * (4 * q.1 ^ 6 / 9 + q.1 ^ 4 / 3 - 55 * q.1 ^ 3 / 36 + q.1 ^ 2 - q.1 / 4)
     - 2 * q.1 ^ 6 / 27 - q.1 ^ 5 / 9 - 5 * q.1 ^ 4 / 18 + 7 * q.1 ^ 3 / 54 - q.1 ^ 2 / 8
     + 5 * q.1 / 12 - 13 / 24 - q.2.2.2 / 3
  have hP : Continuous P := by fun_prop
  have h := (hP.tendsto (0, 0, 0, 0)).comp
    (hid.prodMk_nhds (hr.prodMk_nhds (hxl.prodMk_nhds hli)))
  have e0 : P (0, 0, 0, 0) = -13 / 24 := by simp only [P]; norm_num
  rw [e0] at h
  refine h.congr' (hsmall.mono fun x hx => ?_)
  have hx0 := hx.1.ne'
  have e : log (1 - x) = -x - x ^ 2 / 2 - x ^ 3 / 3 + x ^ 3 * r x := by
    simp only [r]; field_simp; ring
  simp only [Function.comp_apply, P, prim]
  rw [e]
  generalize r x = R
  field_simp
  ring

/-- The convergent part of IId. -/
theorem integral_regularIId :
    ∫ x in unitSq ×ˢ unitSq, regularIId x = -1 / 24 - π ^ 2 / 18 := by
  obtain ⟨h1, e1⟩ := integral_regularIId_eq
  obtain ⟨h2, e2⟩ := integral_intZW h1
  obtain ⟨h3, e3⟩ := integral_triInt h2
  rw [e1, e2, e3, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun x hx => hasDerivAt_prim hx) h3 tendsto_prim_zero tendsto_prim_one]
  ring

/-- **The magnetic moment of IId** in units of `(α/π)²`: for `λ → 0` it is
`11/24 - π²/18 + ½ ln λ²`, Karplus–Kroll (57). -/
theorem magneticMoment_IId {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {γ : Fin 4 → A} (h : EuclideanGamma γ) :
    ∃ m : ℝ → ℝ, (∀ lam, 0 < lam → IsMagneticMoment γ (vertexIId γ lam) (m lam : ℂ)) ∧
      Tendsto (fun lam => m lam - 1 / 2 * log (lam ^ 2)) (𝓝[>] 0) (𝓝 (11 / 24 - π ^ 2 / 18)) := by
  refine ⟨momentIId, fun lam hl => isMagneticMoment_IId h hl, ?_⟩
  have := tendsto_momentIId
  rwa [integral_regularIId, show (1 / 2 + (-1 / 24 - π ^ 2 / 18) : ℝ) = 11 / 24 - π ^ 2 / 18 by
    ring] at this

end KarplusKroll
