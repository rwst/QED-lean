/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.ParamBounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Two Feynman parameters as one

For zero momentum transfer the denominators of the two electrons are equal. The outer loop of
diagram IIc then depends on the Feynman parameters `t, w` only through `y = (1-w)(1-t)`.

## Main statements

* `KarplusKroll.integrable_merge`, `KarplusKroll.integral_merge`: the replacement of `t, w` by `y`.
-/

public section

open MeasureTheory Set ENNReal

namespace KarplusKroll

private noncomputable abbrev I01 : Measure ℝ := volume.restrict (Icc 0 1)

private noncomputable def wt (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 - x)

private lemma measurable_wt : Measurable wt := by unfold wt; fun_prop

/-- The push-forward of `(1-w) dt dw` under `(1-w)(1-t)` is `(1-y) dy`. -/
private lemma mp_merge : MeasurePreserving (fun x : ℝ × ℝ => (1 - x.2) * (1 - x.1))
    ((I01.prod I01).withDensity fun x => wt x.2) (I01.withDensity wt) := by
  have hm : Measurable fun x : ℝ × ℝ => (1 - x.2) * (1 - x.1) := by fun_prop
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have hw := measurable_wt
  have hw2 : Measurable fun x : ℝ × ℝ => wt x.2 := hw.comp measurable_snd
  have hf2 : Measurable fun x : ℝ × ℝ => f ((1 - x.2) * (1 - x.1)) := hf.comp hm
  rw [lintegral_map hf hm, lintegral_withDensity_eq_lintegral_mul _ hw2 hf2,
    lintegral_withDensity_eq_lintegral_mul _ hw hf]
  have h1 : ∀ w ∈ Ioo (0:ℝ) 1, ∫⁻ t, wt w * f ((1 - w) * (1 - t)) ∂I01
      = ∫⁻ y in Ioo (0:ℝ) 1, (if y < 1 - w then f y else 0) := fun w hw => by
    have hw1 : 0 < 1 - w := by linarith [hw.2]
    have him : (fun t : ℝ => (1 - w) * (1 - t)) '' Ioo 0 1 = Ioo 0 (1 - w) := by
      ext y; constructor
      · rintro ⟨t, ht, rfl⟩
        have : 0 < 1 - t := by linarith [ht.2]
        exact ⟨by positivity, by nlinarith [ht.1]⟩
      · intro hy
        refine ⟨1 - y / (1 - w), ⟨?_, ?_⟩, ?_⟩
        · rw [sub_pos, div_lt_one hw1]; exact hy.2
        · have := div_pos hy.1 hw1; linarith
        · simp only; field_simp; ring
    have hsub := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0:ℝ) 1)
      (f := fun t : ℝ => (1 - w) * (1 - t)) (f' := fun _ => -(1 - w)) measurableSet_Ioo
      (fun t _ => ((((hasDerivAt_id t).const_sub 1).const_mul (1 - w)).congr_deriv
        (by ring)).hasDerivWithinAt)
      (fun a _ b _ h => by simpa [hw1.ne'] using h) f
    rw [him] at hsub
    rw [I01, ← restrict_Ioo_eq_restrict_Icc]
    simp only [abs_neg, abs_of_pos hw1] at hsub
    rw [show (∫⁻ t in Ioo (0:ℝ) 1, wt w * f ((1 - w) * (1 - t)))
      = ∫⁻ y in Ioo 0 (1 - w), f y from hsub.symm]
    have e : (fun y => if y < 1 - w then f y else 0) = (Iio (1 - w)).indicator f := by
      funext y; simp [indicator, mem_Iio]
    rw [e, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    congr 2; ext y; constructor
    · exact fun h => ⟨h.2, h.1, by linarith [h.2, hw.1]⟩
    · exact fun h => ⟨h.2.1, h.1⟩
  have hK : Measurable fun x : ℝ × ℝ => if x.2 < 1 - x.1 then f x.2 else 0 :=
    Measurable.ite (measurableSet_lt measurable_snd (by fun_prop)) (hf.comp measurable_snd)
      measurable_const
  rw [lintegral_prod_symm _ (hw2.mul hf2).aemeasurable]
  simp only [Pi.mul_apply]
  rw [I01, ← restrict_Ioo_eq_restrict_Icc] at *
  rw [setLIntegral_congr_fun measurableSet_Ioo h1,
    lintegral_lintegral_swap (f := fun w y => if y < 1 - w then f y else 0) hK.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  have e : (fun w => if y < 1 - w then f y else 0) = (Iio (1 - y)).indicator fun _ => f y := by
    funext w; simp only [indicator, mem_Iio]; congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  rw [e, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    lintegral_const, Measure.restrict_apply_univ]
  have e2 : Iio (1 - y) ∩ Ioo 0 1 = Ioo 0 (1 - y) := by
    ext w; constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.1, by linarith [h.2, hy.1]⟩
  rw [e2, Real.volume_Ioo, sub_zero, mul_comm, wt]

private lemma mp_withDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {κ : Measure Y} {g : X → Y} (hg : MeasurePreserving g μ κ) {d : Y → ℝ≥0∞} (hd : Measurable d) :
    MeasurePreserving g (μ.withDensity fun x => d (g x)) (κ.withDensity d) := by
  refine ⟨hg.measurable, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have h1 : Measurable fun x => d (g x) := hd.comp hg.measurable
  have h2 : Measurable fun x => f (g x) := hf.comp hg.measurable
  rw [lintegral_map hf hg.measurable, lintegral_withDensity_eq_lintegral_mul _ h1 h2,
    lintegral_withDensity_eq_lintegral_mul _ hd hf]
  exact hg.lintegral_comp (hd.mul hf)

variable {P : Type*} [MeasurableSpace P] {ν : Measure P} [SFinite ν]

/-- The order of the variables in which `t` and `w` are neighbours. -/
private lemma mp_order : MeasurePreserving
    (fun x : (P × ℝ) × ℝ × ℝ => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
    ((ν.prod I01).prod (I01.prod I01)) ((ν.prod I01).prod (I01.prod I01)) := by
  have h1 := measurePreserving_prodAssoc (ν.prod I01) I01 I01
  have h2 : MeasurePreserving (fun x : (P × ℝ) × ℝ => ((x.1.1, x.2), x.1.2))
      ((ν.prod I01).prod I01) ((ν.prod I01).prod I01) :=
    ((measurePreserving_prodAssoc ν I01 I01).symm).comp
      (((MeasurePreserving.id ν).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc ν I01 I01))
  exact h1.comp ((h2.prod (MeasurePreserving.id I01)).comp h1.symm)

private lemma mp_total : MeasurePreserving
    (fun x : (P × ℝ) × ℝ × ℝ => (x.1.1, x.2.1, (1 - x.2.2) * (1 - x.1.2)))
    (((ν.prod I01).prod (I01.prod I01)).withDensity fun x => wt x.2.2)
    ((ν.prod (I01.prod I01)).withDensity fun x => wt x.2.2) := by
  have hw := measurable_wt
  have hw1 : Measurable fun x : (P × ℝ) × ℝ × ℝ => wt x.2.2 :=
    hw.comp (measurable_snd.comp measurable_snd)
  have hw2 : Measurable fun x : ℝ × ℝ => wt x.2 := hw.comp measurable_snd
  have hw3 : Measurable fun x : P × ℝ × ℝ => wt x.2.2 := hw.comp (measurable_snd.comp measurable_snd)
  have h1 := mp_withDensity (mp_order (ν := ν)) hw1
  have h2 := (MeasurePreserving.id (ν.prod I01)).prod mp_merge
  rw [prod_withDensity_right hw2, prod_withDensity_right hw] at h2
  have h3 := mp_withDensity (measurePreserving_prodAssoc ν I01 I01) hw3
  exact h3.comp (h2.comp h1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : P × ℝ × ℝ → E}

private lemma integrable_wt {X : Type*} [MeasurableSpace X] {μ : Measure X} {a : X → ℝ}
    (ha : Measurable a) (h1 : ∀ᵐ x ∂μ, a x ≤ 1) (G : X → E) :
    (Integrable G (μ.withDensity fun x => wt (a x)) ↔ Integrable (fun x => (1 - a x) • G x) μ) ∧
      ∫ x, G x ∂(μ.withDensity fun x => wt (a x)) = ∫ x, (1 - a x) • G x ∂μ := by
  have e : ∀ᵐ x ∂μ, (wt (a x)).toReal • G x = (1 - a x) • G x := h1.mono fun x hx => by
    rw [wt, ENNReal.toReal_ofReal (by linarith)]
  have hm := measurable_wt.comp ha
  have ht : ∀ᵐ x ∂μ, wt (a x) < ∞ := Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  exact ⟨(integrable_withDensity_iff_integrable_smul' hm ht).trans (integrable_congr e),
    (integral_withDensity_eq_integral_toReal_smul hm ht G).trans (integral_congr_ae e)⟩

private lemma ae_snd_le {Q : Type*} [MeasurableSpace Q] {κ : Measure Q} [SFinite κ] :
    ∀ᵐ x ∂(κ.prod (I01.prod I01)), x.2.2 ≤ 1 :=
  Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
    ((ae_restrict_mem measurableSet_Icc).mono fun _ h => h.2))

lemma integrable_merge
    (hi : Integrable (fun x => (1 - x.2.2) • F x) (ν.prod (volume.restrict unitSq))) :
    Integrable (fun x : (P × ℝ) × ℝ × ℝ =>
      (1 - x.2.2) • F (x.1.1, x.2.1, (1 - x.2.2) * (1 - x.1.2)))
      ((ν.prod (volume.restrict (Icc 0 1))).prod (volume.restrict unitSq)) := by
  rw [volume_restrict_unitSq] at hi ⊢
  have h1 := (integrable_wt (by fun_prop) ae_snd_le F).1.2 hi
  exact (integrable_wt (by fun_prop) ae_snd_le _).1.1
    (mp_total.integrable_comp_of_integrable h1)

/-- **Two Feynman parameters as one.** -/
lemma integral_merge
    (hi : Integrable (fun x => (1 - x.2.2) • F x) (ν.prod (volume.restrict unitSq))) :
    ∫ x : (P × ℝ) × ℝ × ℝ, (1 - x.2.2) • F (x.1.1, x.2.1, (1 - x.2.2) * (1 - x.1.2))
        ∂((ν.prod (volume.restrict (Icc 0 1))).prod (volume.restrict unitSq))
      = ∫ x, (1 - x.2.2) • F x ∂(ν.prod (volume.restrict unitSq)) := by
  rw [volume_restrict_unitSq] at hi ⊢
  have h1 := (integrable_wt (by fun_prop) ae_snd_le F).1.2 hi
  rw [← (integrable_wt (by fun_prop) ae_snd_le F).2, ← (integrable_wt (by fun_prop) ae_snd_le _).2,
    ← (mp_total (ν := ν)).map_eq, integral_map (mp_total (ν := ν)).measurable.aemeasurable]
  rw [(mp_total (ν := ν)).map_eq]; exact h1.aestronglyMeasurable

end KarplusKroll
