/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.IIcInnerIntegral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import KarplusKroll.ForMathlib.MeasureTheory.Integral.FiberSubstitution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# Diagram IIc: from four parameters to two

The magnetic moment of diagram IIc is an integral over four parameters `u, v, U, y` between `0`
and `1`. Here `u, v` belong to the inner loop and `U, y` to the outer loop. For a vanishing photon
mass two of the integrals are elementary after a substitution.

## Main statements

* `KarplusKroll.integral_kerR_zero`, `KarplusKroll.integral_kerD_zero`: the reduction to integrals
  over the unit square.
-/

public section

open Set Filter Topology MeasureTheory Real

namespace KarplusKroll

/-! ## The integrands -/

/-- The momentum fraction `c = U c₀` of the external momenta, without the factor `U`. -/
@[expose] noncomputable def inC (u v y : ℝ) : ℝ := 1 - y * (u * (1 - v) / (1 - u * v))

/-- The denominator after both loop integrations, multiplied by `v (1 - u v)`. -/
@[expose] noncomputable def inDel (lam u v U y : ℝ) : ℝ :=
  v * (1 - u * v) * (U ^ 2 * inC u v y ^ 2 + (1 - U) * lam ^ 2)
    + U * y * ((u ^ 2 + lam ^ 2 * (1 - u)) / u)

/-- The integrand of diagram IIc as a function of `((u, v), (U, y))`, except for the term with `k²`
without the photon propagator, and the one-loop term. -/
@[expose] noncomputable def kerR (lam : ℝ) (x : (ℝ × ℝ) × ℝ × ℝ) : ℝ :=
  x.2.1 * ((1 - x.1.1) * (1 - x.2.1 * inC x.1.1 x.1.2 x.2.2)
      - (1 - x.1.1) * (1 - x.1.1 * x.1.2) * x.2.1 * (1 - x.2.2)
      + (1 - x.1.1) ^ 2 * (x.2.1 * inC x.1.1 x.1.2 x.2.2) * (1 - x.2.1 * inC x.1.1 x.1.2 x.2.2))
    / inDel lam x.1.1 x.1.2 x.2.1 x.2.2
  - x.1.1 * (1 - x.1.1) * (1 - x.2.2) * x.2.1 ^ 2 / inDel lam x.1.1 x.1.2 x.2.1 x.2.2
  + (1 - x.2.2) * x.2.1 ^ 2 * (x.2.1 * inC x.1.1 x.1.2 x.2.2)
      * (1 - x.2.1 * inC x.1.1 x.1.2 x.2.2)
      * (lam ^ 2 * (1 - x.1.1 + x.1.1 ^ 2 * (1 - x.1.2) ^ 2) - (2 - 4 * x.1.1 + x.1.1 ^ 2))
      * (x.1.2 * (1 - x.1.1 * x.1.2)) / inDel lam x.1.1 x.1.2 x.2.1 x.2.2 ^ 2

/-- The term with `k²` as a function of `((u, v), (U, y))`. It does not depend on `U`. -/
@[expose] noncomputable def kerD (lam : ℝ) (x : (ℝ × ℝ) × ℝ × ℝ) : ℝ :=
  -(1 - x.1.1 + x.1.1 ^ 2 * (1 - x.1.2) ^ 2) * (1 - x.2.2) * inC x.1.1 x.1.2 x.2.2
    * (1 - inC x.1.1 x.1.2 x.2.2) / inDel lam x.1.1 x.1.2 1 x.2.2

/-- The open unit cube in four dimensions. -/
@[expose] def openCube : Set ((ℝ × ℝ) × ℝ × ℝ) :=
  (Ioo 0 1 ×ˢ Ioo 0 1) ×ˢ (Ioo 0 1 ×ˢ Ioo 0 1)

lemma measurable_kerR (lam : ℝ) : Measurable (kerR lam) := by
  unfold kerR inDel inC; fun_prop

lemma measurable_kerD (lam : ℝ) : Measurable (kerD lam) := by
  unfold kerD inDel inC; fun_prop

/-! ## Permutations of the variables -/

section Perm

variable {α β δ : Type*} [MeasureSpace α] [MeasureSpace β] [MeasureSpace δ]
  [SFinite (volume : Measure α)] [SFinite (volume : Measure β)] [SFinite (volume : Measure δ)]

private lemma mp_swapLast : MeasurePreserving (fun x : (α × β) × δ => ((x.1.1, x.2), x.1.2))
    volume volume :=
  ((measurePreserving_prodAssoc (volume : Measure α) (volume : Measure δ)
    (volume : Measure β)).symm).comp
    (((MeasurePreserving.id volume).prod (Measure.measurePreserving_swap)).comp
      (measurePreserving_prodAssoc (volume : Measure α) (volume : Measure β) (volume : Measure δ)))

private lemma perm {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {μ : Measure X}
    {ν : Measure Z} {g : X → Z} (hg : MeasurePreserving g μ ν) {S : Set Z} (hS : MeasurableSet S)
    {f : Z → ℝ} (hf : Measurable f) (hi : IntegrableOn f S ν) :
    IntegrableOn (fun x => f (g x)) (g ⁻¹' S) μ ∧
      ∫ x in g ⁻¹' S, f (g x) ∂μ = ∫ z in S, f z ∂ν := by
  have h := hg.restrict_preimage hS
  refine ⟨h.integrable_comp_of_integrable hi, ?_⟩
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

end Perm

/-- The order of the variables in which `y` can be substituted. -/
private lemma mp1 : MeasurePreserving
    (fun x : ((ℝ × ℝ) × ℝ) × ℝ => ((x.1.1.1, x.1.2), (x.1.1.2, x.2))) volume volume :=
  (measurePreserving_prodAssoc (volume : Measure (ℝ × ℝ)) (volume : Measure ℝ)
    (volume : Measure ℝ)).comp (mp_swapLast.prod (MeasurePreserving.id volume))

private lemma mp3 : MeasurePreserving
    (fun x : ((ℝ × ℝ) × ℝ) × ℝ => (((x.1.1.1, x.2), x.1.1.2), x.1.2)) volume volume :=
  (mp_swapLast.prod (MeasurePreserving.id volume)).comp mp_swapLast

private lemma mp_one_sub : MeasurePreserving (fun x : ℝ => 1 - x) volume volume :=
  Measure.measurePreserving_sub_left volume 1

private lemma mp4 : MeasurePreserving
    (fun x : (ℝ × ℝ) × ℝ × ℝ => (((x.2.1, x.1.1), x.2.2), 1 - x.1.2)) volume volume := by
  have h1 : MeasurePreserving (fun x : (ℝ × ℝ) × ℝ × ℝ => (((x.1.1, 1 - x.1.2), x.2.1), x.2.2))
      volume volume :=
    (((MeasurePreserving.id volume).prod mp_one_sub).prod (MeasurePreserving.id volume)).prod
      (MeasurePreserving.id volume) |>.comp
      (measurePreserving_prodAssoc (volume : Measure (ℝ × ℝ)) (volume : Measure ℝ)
        (volume : Measure ℝ)).symm
  exact (((Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).prod
    (MeasurePreserving.id volume)).comp mp_swapLast).comp
      ((mp_swapLast.prod (MeasurePreserving.id volume)).comp h1)

private lemma mp5 : MeasurePreserving
    (fun x : (ℝ × ℝ) × ℝ × ℝ => ((x.2, x.1.1), 1 - x.1.2)) volume volume :=
  ((MeasurePreserving.id volume).prod mp_one_sub).comp
    ((measurePreserving_prodAssoc (volume : Measure (ℝ × ℝ)) (volume : Measure ℝ)
      (volume : Measure ℝ)).symm.comp Measure.measurePreserving_swap)

/-! ## The substitution of `y` and `v` -/

/-- The region `0 < a < u < 1`, `0 < U < 1`, `0 < p < 1` for `(((u, U), a), p)`. -/
private def regionA : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
  {x | x.1.1.1 ∈ Ioo (0:ℝ) 1 ∧ x.1.1.2 ∈ Ioo (0:ℝ) 1 ∧ x.1.2 ∈ Ioo 0 x.1.1.1 ∧ x.2 ∈ Ioo (0:ℝ) 1}

private lemma meas_mem_Ioo {α : Type*} [MeasurableSpace α] {f g h : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) : MeasurableSet {x | f x ∈ Ioo (g x) (h x)} :=
  (measurableSet_lt hg hf).inter (measurableSet_lt hf hh)

private lemma measurableSet_regionA : MeasurableSet regionA := by
  refine (meas_mem_Ioo ?_ ?_ ?_).inter ((meas_mem_Ioo ?_ ?_ ?_).inter
    ((meas_mem_Ioo ?_ ?_ ?_).inter (meas_mem_Ioo ?_ ?_ ?_))) <;> fun_prop

/-- The integrand after the substitution of `y` and `v`. -/
private noncomputable def subst2 (K : (ℝ × ℝ) × ℝ × ℝ → ℝ) (x : ((ℝ × ℝ) × ℝ) × ℝ) : ℝ :=
  (1 - x.1.2 * (1 - x.2) - x.1.1.1 * x.2) / ((1 - x.1.2 * (1 - x.2)) * x.1.1.1 * (1 - x.1.2))
    * K ((x.1.1.1, x.2 / (1 - x.1.2 * (1 - x.2))),
      (x.1.1.2, x.1.2 * (1 - x.1.2 * (1 - x.2) - x.1.1.1 * x.2) / (x.1.1.1 * (1 - x.1.2))))

private lemma integral_subst2 {K : (ℝ × ℝ) × ℝ × ℝ → ℝ} (hK : Measurable K)
    (hi : IntegrableOn K openCube) :
    IntegrableOn (subst2 K) regionA ∧ ∫ x in regionA, subst2 K x = ∫ x in openCube, K x := by
  have hcube : MeasurableSet openCube :=
    (measurableSet_Ioo.prod measurableSet_Ioo).prod (measurableSet_Ioo.prod measurableSet_Ioo)
  obtain ⟨i1, e1⟩ := perm mp1 hcube hK hi
  -- the substitution of `y`
  set S : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
    (fun x : ((ℝ × ℝ) × ℝ) × ℝ => ((x.1.1.1, x.1.2), (x.1.1.2, x.2))) ⁻¹' openCube
  set T : Set (((ℝ × ℝ) × ℝ) × ℝ) := {x | x.1.1.1 ∈ Ioo (0:ℝ) 1 ∧ x.1.1.2 ∈ Ioo (0:ℝ) 1 ∧
    x.1.2 ∈ Ioo (0:ℝ) 1 ∧ x.2 ∈ Ioo 0 x.1.1.1}
  have hT : MeasurableSet T := by
    refine (meas_mem_Ioo ?_ ?_ ?_).inter ((meas_mem_Ioo ?_ ?_ ?_).inter
      ((meas_mem_Ioo ?_ ?_ ?_).inter (meas_mem_Ioo ?_ ?_ ?_))) <;> fun_prop
  have memS : ∀ x, x ∈ S ↔ x.1.1.1 ∈ Ioo (0:ℝ) 1 ∧ x.1.1.2 ∈ Ioo (0:ℝ) 1 ∧
      x.1.2 ∈ Ioo (0:ℝ) 1 ∧ x.2 ∈ Ioo (0:ℝ) 1 := fun x => by
    simp only [S, openCube, mem_preimage, mem_prod]; tauto
  set K1 : ((ℝ × ℝ) × ℝ) × ℝ → ℝ := fun x => K ((x.1.1.1, x.1.2), (x.1.1.2, x.2))
  have hK1 : Measurable K1 := hK.comp (by fun_prop)
  obtain ⟨i2, e2⟩ := integrableOn_and_integral_fiber (ν := (volume : Measure ((ℝ × ℝ) × ℝ)))
    (S := S) (T := T) (mp1.measurable hcube) hT
    (φ := fun q a => a * (1 - q.1.1 * q.2) / (q.1.1 * (1 - a * q.2)))
    (φ' := fun q a => (1 - q.1.1 * q.2) / (q.1.1 * (1 - a * q.2) ^ 2))
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
    (fun ⟨⟨u, U⟩, v⟩ a ⟨hu, _, hv, ha⟩ => by
      simp only at hu hv ha ⊢
      have h1 : 1 - a * v ≠ 0 := by nlinarith [hv.1, hv.2, ha.1, ha.2, hu.2]
      have hu0 := hu.1.ne'
      have hd := ((hasDerivAt_id a).mul_const (1 - u * v)).div
        ((((hasDerivAt_id a).mul_const v).const_sub 1).const_mul u) (mul_ne_zero hu0 h1)
      refine hd.congr_deriv ?_
      simp only [id]
      field_simp; ring)
    (fun ⟨⟨u, U⟩, v⟩ a ⟨hu, _, hv, ha⟩ b ⟨_, _, _, hb⟩ hab => by
      simp only at hu hv ha hb hab
      have h1 : 0 < 1 - a * v := by nlinarith [hv.1, hv.2, ha.1, ha.2, hu.2]
      have h2 : 0 < 1 - b * v := by nlinarith [hv.1, hv.2, hb.1, hb.2, hu.2]
      have h3 : 0 < 1 - u * v := by nlinarith [hv.1, hv.2, hu.1, hu.2]
      have hu0 := hu.1
      rw [div_eq_div_iff (by positivity) (by positivity)] at hab
      have : (1 - u * v) * u * (a - b) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by positivity)
      · linarith)
    (fun ⟨⟨u, U⟩, v⟩ => by
      ext y
      simp only [mem_image, mem_ofPred_eq, memS, T]
      constructor
      · rintro ⟨a, ⟨hu, hU, hv, ha⟩, rfl⟩
        have h1 : 0 < 1 - a * v := by nlinarith [hv.1, hv.2, ha.1, ha.2, hu.2]
        have h3 : 0 < 1 - u * v := by nlinarith [hv.1, hv.2, hu.1, hu.2]
        have hu0 := hu.1; have ha0 := ha.1
        refine ⟨hu, hU, hv, by positivity, ?_⟩
        rw [div_lt_one (by positivity)]
        linarith [ha.2]
      · rintro ⟨hu, hU, hv, hy⟩
        have h3 : 0 < 1 - u * v := by nlinarith [hv.1, hv.2, hu.1, hu.2]
        have hu0 := hu.1; have hy0 := hy.1; have hv0 := hv.1
        have hy1 : 0 < 1 - y := by linarith [hy.2]
        have hp : 0 < 1 - u * v + y * u * v := by positivity
        refine ⟨y * u / (1 - u * v + y * u * v), ⟨hu, hU, hv, by positivity, ?_⟩, ?_⟩
        · rw [div_lt_iff₀ hp]
          nlinarith [mul_pos hu0 (mul_pos hy1 h3)]
        · have h5 : 1 - y * u / (1 - u * v + y * u * v) * v
              = (1 - u * v) / (1 - u * v + y * u * v) := by field_simp; ring
          rw [h5]; field_simp)
    hK1 i1
  -- the substitution of `v`
  set K2 : ((ℝ × ℝ) × ℝ) × ℝ → ℝ := fun x => |(1 - x.1.1.1 * x.1.2) / (x.1.1.1 * (1 - x.2 * x.1.2) ^ 2)|
    * K1 (x.1, x.2 * (1 - x.1.1.1 * x.1.2) / (x.1.1.1 * (1 - x.2 * x.1.2)))
  have hK2 : Measurable K2 := by
    refine Measurable.mul (measurable_abs.comp (by fun_prop)) (hK1.comp (by fun_prop))
  obtain ⟨i3, e3⟩ := perm (mp_swapLast (α := ℝ × ℝ) (β := ℝ) (δ := ℝ)) hT hK2 i2
  set S' : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
    (fun x : ((ℝ × ℝ) × ℝ) × ℝ => ((x.1.1, x.2), x.1.2)) ⁻¹' T
  have memS' : ∀ x, x ∈ S' ↔ x.1.1.1 ∈ Ioo (0:ℝ) 1 ∧ x.1.1.2 ∈ Ioo (0:ℝ) 1 ∧
      x.2 ∈ Ioo (0:ℝ) 1 ∧ x.1.2 ∈ Ioo 0 x.1.1.1 := fun x => Iff.rfl
  set K3 : ((ℝ × ℝ) × ℝ) × ℝ → ℝ := fun x => K2 ((x.1.1, x.2), x.1.2)
  have hK3 : Measurable K3 := hK2.comp (by fun_prop)
  obtain ⟨i4, e4⟩ := integrableOn_and_integral_fiber (ν := (volume : Measure ((ℝ × ℝ) × ℝ)))
    (S := S') (T := regionA) (mp_swapLast.measurable hT) measurableSet_regionA
    (φ := fun q p => p / (1 - q.2 * (1 - p)))
    (φ' := fun q p => (1 - q.2) / (1 - q.2 * (1 - p)) ^ 2)
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
    (fun ⟨⟨u, U⟩, a⟩ p ⟨hu, _, ha, hp⟩ => by
      simp only at hu ha hp ⊢
      have h1 : 1 - a * (1 - p) ≠ 0 := by nlinarith [hp.1, hp.2, ha.1, ha.2, hu.2]
      have hd := (hasDerivAt_id p).div
        ((((hasDerivAt_id p).const_sub 1).const_mul a).const_sub 1) h1
      refine hd.congr_deriv ?_
      simp only [id]
      field_simp; ring)
    (fun ⟨⟨u, U⟩, a⟩ p ⟨hu, _, ha, hp⟩ b ⟨_, _, _, hb⟩ hab => by
      simp only at hu ha hp hb hab
      have h1 : 0 < 1 - a * (1 - p) := by nlinarith [hp.1, hp.2, ha.1, ha.2, hu.2]
      have h2 : 0 < 1 - a * (1 - b) := by nlinarith [hb.1, hb.2, ha.1, ha.2, hu.2]
      have h3 : 0 < 1 - a := by linarith [ha.2, hu.2]
      rw [div_eq_div_iff h1.ne' h2.ne'] at hab
      have : (1 - a) * (p - b) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h h3.ne'
      · linarith)
    (fun ⟨⟨u, U⟩, a⟩ => by
      ext v
      simp only [mem_image, mem_ofPred_eq, memS', regionA]
      constructor
      · rintro ⟨p, ⟨hu, hU, ha, hp⟩, rfl⟩
        have h1 : 0 < 1 - a * (1 - p) := by nlinarith [hp.1, hp.2, ha.1, ha.2, hu.2]
        have hp0 := hp.1
        refine ⟨hu, hU, ⟨by positivity, ?_⟩, ha⟩
        rw [div_lt_one h1]
        nlinarith [hp.2, ha.2, hu.2]
      · rintro ⟨hu, hU, hv, ha⟩
        have h1 : 0 < 1 - a * v := by nlinarith [hv.1, hv.2, ha.1, ha.2, hu.2]
        have h3 : 0 < 1 - a := by linarith [ha.2, hu.2]
        have hv0 := hv.1
        refine ⟨v * (1 - a) / (1 - a * v), ⟨hu, hU, ha, by positivity, ?_⟩, ?_⟩
        · rw [div_lt_one h1]; nlinarith [hv.2]
        · have h5 : 1 - a * (1 - v * (1 - a) / (1 - a * v)) = (1 - a) / (1 - a * v) := by
            field_simp; ring
          rw [h5, div_div_div_cancel_right₀ h1.ne', mul_div_assoc, div_self h3.ne', mul_one])
    hK3 i3
  have e : ∀ x ∈ regionA, |(1 - x.1.2) / (1 - x.1.2 * (1 - x.2)) ^ 2|
      * K3 (x.1, x.2 / (1 - x.1.2 * (1 - x.2))) = subst2 K x := by
    rintro ⟨⟨⟨u, U⟩, a⟩, p⟩ ⟨hu, hU, ha, hp⟩
    simp only at hu hU ha hp
    have h1 : 0 < 1 - a * (1 - p) := by nlinarith [hp.1, hp.2, ha.1, ha.2, hu.2]
    have h3 : 0 < 1 - a := by linarith [ha.2, hu.2]
    have h4 : 0 < 1 - a * (1 - p) - u * p := by nlinarith [hp.1, hp.2, ha.1, ha.2, hu.2]
    have hu0 := hu.1
    simp only [K3, K2, K1, subst2]
    have s1 : 1 - a * (p / (1 - a * (1 - p))) = (1 - a) / (1 - a * (1 - p)) := by
      field_simp; ring
    have s2 : 1 - u * (p / (1 - a * (1 - p))) = (1 - a * (1 - p) - u * p) / (1 - a * (1 - p)) := by
      field_simp
    rw [s1, s2, abs_of_pos (by positivity), abs_of_pos (by positivity), ← mul_assoc]
    congr 1
    · field_simp
    · congr 3; field_simp
  refine ⟨i4.congr_fun e measurableSet_regionA, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_regionA e]
  exact e4.trans (e3.trans (e2.trans e1))

/-! ## The term with `k²` -/

private lemma Ioo_prod_restrict (a b c d : ℝ) :
    (volume.restrict (Ioo a b ×ˢ Ioo c d) : Measure (ℝ × ℝ))
      = (volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

/-- Integration over a triangle in `u` and an interval in another variable. -/
private lemma integral_slice {H : (ℝ × ℝ) × ℝ × ℝ → ℝ} {lo : ℝ → ℝ} (hlo : Measurable lo)
    (hi : IntegrableOn H {x | x.1.1 ∈ Ioo (0:ℝ) 1 ∧ x.1.2 ∈ Ioo (0:ℝ) 1 ∧ x.2.1 ∈ Ioo x.1.1 1 ∧
      x.2.2 ∈ Ioo (lo x.1.2) 1}) {h : ℝ × ℝ → ℝ}
    (hh : ∀ q ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1,
      IntegrableOn (fun w => H (q, w)) (Ioo q.1 1 ×ˢ Ioo (lo q.2) 1) →
      ∫ w in Ioo q.1 1 ×ˢ Ioo (lo q.2) 1, H (q, w) = h q) :
    IntegrableOn h (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) ∧
      ∫ x in {x : (ℝ × ℝ) × ℝ × ℝ | x.1.1 ∈ Ioo (0:ℝ) 1 ∧ x.1.2 ∈ Ioo (0:ℝ) 1 ∧
        x.2.1 ∈ Ioo x.1.1 1 ∧ x.2.2 ∈ Ioo (lo x.1.2) 1}, H x
        = ∫ q in Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, h q := by
  set R : Set ((ℝ × ℝ) × ℝ × ℝ) := {x | x.1.1 ∈ Ioo (0:ℝ) 1 ∧ x.1.2 ∈ Ioo (0:ℝ) 1 ∧
    x.2.1 ∈ Ioo x.1.1 1 ∧ x.2.2 ∈ Ioo (lo x.1.2) 1}
  have hR : MeasurableSet R := by
    refine (meas_mem_Ioo ?_ ?_ ?_).inter ((meas_mem_Ioo ?_ ?_ ?_).inter
      ((meas_mem_Ioo ?_ ?_ ?_).inter (meas_mem_Ioo ?_ ?_ ?_))) <;> fun_prop
  have hQ : MeasurableSet (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := measurableSet_Ioo.prod measurableSet_Ioo
  have hi' := (integrable_indicator_iff hR).2 hi
  rw [Measure.volume_eq_prod] at hi'
  have e1 : ∀ q ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, (fun w => R.indicator H (q, w))
      = (Ioo q.1 1 ×ˢ Ioo (lo q.2) 1).indicator fun w => H (q, w) := fun q hq => by
    funext w
    by_cases hw : w ∈ Ioo q.1 1 ×ˢ Ioo (lo q.2) 1
    · rw [indicator_of_mem hw, indicator_of_mem (show (q, w) ∈ R from ⟨hq.1, hq.2, hw.1, hw.2⟩)]
    · rw [indicator_of_notMem hw, indicator_of_notMem fun h : (q, w) ∈ R => hw ⟨h.2.2.1, h.2.2.2⟩]
  have e2 : ∀ q ∉ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, (fun w => R.indicator H (q, w)) = 0 := fun q hq => by
    funext w
    exact indicator_of_notMem (fun h : (q, w) ∈ R => hq ⟨h.1, h.2.1⟩) _
  have key : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), ∫ w, R.indicator H (q, w)
      = (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1).indicator h q := by
    filter_upwards [hi'.prod_right_ae] with q hq
    by_cases hq' : q ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1
    · have hS : MeasurableSet (Ioo q.1 1 ×ˢ Ioo (lo q.2) 1) :=
        measurableSet_Ioo.prod measurableSet_Ioo
      rw [e1 q hq'] at hq ⊢
      rw [integral_indicator hS, indicator_of_mem hq']
      exact hh q hq' ((integrable_indicator_iff hS).1 hq)
    · rw [e2 q hq', indicator_of_notMem hq']; simp
  constructor
  · exact (integrable_indicator_iff hQ).1 (hi'.integral_prod_left.congr key)
  · rw [← integral_indicator hR, Measure.volume_eq_prod, integral_prod _ hi', integral_congr_ae key,
      integral_indicator hQ]

/-! ### The elementary integrals over `u` -/

section UInt

variable {a : ℝ}

private lemma uftc (h : a ∈ Ioo (0:ℝ) 1) {f F : ℝ → ℝ}
    (hd : ∀ u : ℝ, 0 < u → HasDerivAt F (f u) u) (hf : ContinuousOn f (Ioi 0)) :
    IntervalIntegrable f volume a 1 ∧ ∫ u in a..1, f u = F 1 - F a := by
  have hs : uIcc a 1 ⊆ Ioi 0 := by
    rw [uIcc_of_le h.2.le]; exact fun u hu => h.1.trans_le hu.1
  have hi : IntervalIntegrable f volume a 1 := (hf.mono hs).intervalIntegrable
  exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => hd u (hs hu)) hi⟩

private lemma integral_u1 (h : a ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (fun u => (1 - u) / u) volume a 1 ∧ ∫ u in a..1, (1 - u) / u = uInt1 a := by
  obtain ⟨h1, h2⟩ := uftc h (f := fun u => (1 - u) / u) (F := fun u => log u - u) (fun u hu => by
    refine ((hasDerivAt_log hu.ne').sub (hasDerivAt_id u)).congr_deriv ?_
    field_simp) (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ne_of_gt hu)
  exact ⟨h1, h2.trans (by simp [uInt1]; ring)⟩

private lemma integral_u2 (h : a ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (fun u => (1 - u) ^ 2 / u) volume a 1 ∧
      ∫ u in a..1, (1 - u) ^ 2 / u = uInt2 a := by
  obtain ⟨h1, h2⟩ := uftc h (f := fun u => (1 - u) ^ 2 / u)
    (F := fun u => log u - 2 * u + u ^ 2 / 2) (fun u hu => by
      refine (((hasDerivAt_log hu.ne').sub ((hasDerivAt_id u).const_mul 2)).add
        ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv ?_
      field_simp; ring) (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ne_of_gt hu)
  exact ⟨h1, h2.trans (by simp [uInt2]; ring)⟩

private lemma integral_u3 (h : a ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (fun u => (1 - u) * (u - a) / u ^ 2) volume a 1 ∧
      ∫ u in a..1, (1 - u) * (u - a) / u ^ 2 = uInt3 a := by
  obtain ⟨h1, h2⟩ := uftc h (f := fun u => (1 - u) * (u - a) / u ^ 2)
    (F := fun u => (1 + a) * log u - u + a * u⁻¹) (fun u hu => by
      refine ((((hasDerivAt_log hu.ne').const_mul (1 + a)).sub (hasDerivAt_id u)).add
        ((hasDerivAt_inv hu.ne').const_mul a)).congr_deriv ?_
      field_simp; ring)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => pow_ne_zero 2 (ne_of_gt hu))
  refine ⟨h1, h2.trans ?_⟩
  have := h.1.ne'
  simp only [uInt3, log_one, inv_one, mul_inv_cancel₀ this]; ring

private lemma integral_u4 (h : a ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (fun u => (1 - u) * (u - a) / u) volume a 1 ∧
      ∫ u in a..1, (1 - u) * (u - a) / u = uInt4 a := by
  obtain ⟨h1, h2⟩ := uftc h (f := fun u => (1 - u) * (u - a) / u)
    (F := fun u => (1 + a) * u - u ^ 2 / 2 - a * log u) (fun u hu => by
      refine ((((hasDerivAt_id u).const_mul (1 + a)).sub ((hasDerivAt_pow 2 u).div_const 2)).sub
        ((hasDerivAt_log hu.ne').const_mul a)).congr_deriv ?_
      field_simp; ring) (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ne_of_gt hu)
  exact ⟨h1, h2.trans (by simp [uInt4]; ring)⟩

private lemma integral_u5 (h : a ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (fun u => (u - a) * (-2 + 4 * u - u ^ 2) / u ^ 2) volume a 1 ∧
      ∫ u in a..1, (u - a) * (-2 + 4 * u - u ^ 2) / u ^ 2 = uInt5 a := by
  obtain ⟨h1, h2⟩ := uftc h (f := fun u => (u - a) * (-2 + 4 * u - u ^ 2) / u ^ 2)
    (F := fun u => -(2 + 4 * a) * log u + (4 + a) * u - u ^ 2 / 2 - 2 * a * u⁻¹) (fun u hu => by
      refine ((((((hasDerivAt_log hu.ne').const_mul (-(2 + 4 * a))).add
        ((hasDerivAt_id u).const_mul (4 + a))).sub ((hasDerivAt_pow 2 u).div_const 2)).sub
        ((hasDerivAt_inv hu.ne').const_mul (2 * a)))).congr_deriv ?_
      field_simp; ring)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => pow_ne_zero 2 (ne_of_gt hu))
  refine ⟨h1, h2.trans ?_⟩
  have := h.1.ne'
  simp only [uInt5, log_one, inv_one, mul_assoc, mul_inv_cancel₀ this]; ring

private lemma integral_u6 (h : a ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (fun u => u - a) volume a 1 ∧
      ∫ u in a..1, (u - a) = (1 - a) ^ 2 / 2 := by
  obtain ⟨h1, h2⟩ := uftc h (f := fun u => u - a) (F := fun u => u ^ 2 / 2 - a * u) (fun u hu => by
      refine (((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_id u).const_mul a)).congr_deriv ?_
      norm_num) (by fun_prop)
  exact ⟨h1, h2.trans (by ring)⟩

end UInt

private lemma subst2_kerD {a Y u U : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hY : Y ∈ Ioo (0:ℝ) 1)
    (hu : u ∈ Ioo a 1) : subst2 (kerD 0) (((u, U), a), 1 - Y)
      = -a * Y * (1 - a * Y) / ((1 - a) * (1 - (1 - a) * Y)) * ((1 - u) * (u - a) / u ^ 2)
        - a * (1 - a) * Y ^ 3 / ((1 - a * Y) * (1 - (1 - a) * Y)) * (u - a) := by
  have h0 := ha.1
  have h1 : 0 < 1 - a := by linarith [ha.2]
  have y1 : 0 < 1 - Y := by linarith [hY.2]
  have m1 : 0 < 1 - a * Y := by nlinarith [hY.1, hY.2]
  have G1 : 0 < 1 - (1 - a) * Y := by nlinarith [hY.1, hY.2]
  have u0 : 0 < u := h0.trans hu.1
  have s1 : 0 < 1 - a * Y - u * (1 - Y) := by nlinarith [hY.1, hY.2, hu.1, hu.2, mul_pos h1 hY.1]
  have n1 := s1.ne'; have n2 := m1.ne'; have n3 := G1.ne'; have n4 := h1.ne'; have n5 := u0.ne'
  have n6 : 1 - Y * a ≠ 0 := by rwa [mul_comm]
  simp only [subst2, kerD, sub_sub_cancel]
  -- the values of the old variables
  have e1 : 1 - u * ((1 - Y) / (1 - a * Y)) = (1 - a * Y - u * (1 - Y)) / (1 - a * Y) := by
    field_simp
  have e2 : 1 - (1 - Y) / (1 - a * Y) = Y * (1 - a) / (1 - a * Y) := by field_simp; ring
  have e3 : inC u ((1 - Y) / (1 - a * Y)) (a * (1 - a * Y - u * (1 - Y)) / (u * (1 - a)))
      = 1 - a * Y := by
    rw [inC, e1, e2]; field_simp
  have e4 : inDel 0 u ((1 - Y) / (1 - a * Y)) 1 (a * (1 - a * Y - u * (1 - Y)) / (u * (1 - a)))
      = (1 - a * Y - u * (1 - Y)) * (1 - (1 - a) * Y) / (1 - a) := by
    rw [inDel, e3, e1]; field_simp; ring
  have e5 : 1 - a * (1 - a * Y - u * (1 - Y)) / (u * (1 - a))
      = (1 - a * Y) * (u - a) / (u * (1 - a)) := by field_simp; ring
  rw [e3, e4, e5, e2]
  generalize hS : 1 - a * Y - u * (1 - Y) = S at n1 ⊢
  generalize hM : 1 - a * Y = M at n2 ⊢
  generalize hG : 1 - (1 - a) * Y = G at n3 ⊢
  have e6 : 1 - M = a * Y := by rw [← hM]; ring
  rw [e6]
  clear * - n1 n2 n3 n4 n5
  field_simp
  ring

private lemma integral_kerD_inner {q : ℝ × ℝ} (hq : q ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1)
    (hi : IntegrableOn (fun w : ℝ × ℝ => subst2 (kerD 0) ((w, q.1), 1 - q.2))
      (Ioo q.1 1 ×ˢ Ioo 0 1)) :
    ∫ w in Ioo q.1 1 ×ˢ Ioo (0:ℝ) 1, subst2 (kerD 0) ((w, q.1), 1 - q.2) = phiD q.1 q.2 := by
  obtain ⟨a, Y⟩ := q
  obtain ⟨ha, hY⟩ := hq
  simp only at ha hY hi ⊢
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi, setIntegral_congr_fun measurableSet_Ioo (g := fun u =>
    -a * Y * (1 - a * Y) / ((1 - a) * (1 - (1 - a) * Y)) * ((1 - u) * (u - a) / u ^ 2)
        - a * (1 - a) * Y ^ 3 / ((1 - a * Y) * (1 - (1 - a) * Y)) * (u - a)) fun u hu => ?_,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.2.le]
  · obtain ⟨i1, e1⟩ := integral_u3 ha
    obtain ⟨i2, e2⟩ := integral_u6 ha
    rw [intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, e1, e2, phiD]
    have h1 : 1 - a ≠ 0 := by linarith [ha.2]
    field_simp
  · simp only [subst2_kerD ha hY hu]
    simp

/-- **The term with `k²`** as an integral over the unit square. -/
theorem integral_kerD_zero (hi : IntegrableOn (kerD 0) openCube) :
    IntegrableOn (fun q : ℝ × ℝ => phiD q.1 q.2) (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) ∧
      ∫ x in openCube, kerD 0 x = ∫ q in Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, phiD q.1 q.2 := by
  obtain ⟨i1, e1⟩ := integral_subst2 (measurable_kerD 0) hi
  have hm : Measurable (subst2 (kerD 0)) :=
    Measurable.mul (by fun_prop) ((measurable_kerD 0).comp (by fun_prop))
  obtain ⟨i2, e2⟩ := perm mp5 measurableSet_regionA hm i1
  have eR : (fun x : (ℝ × ℝ) × ℝ × ℝ => ((x.2, x.1.1), 1 - x.1.2)) ⁻¹' regionA
      = {x : (ℝ × ℝ) × ℝ × ℝ | x.1.1 ∈ Ioo (0:ℝ) 1 ∧ x.1.2 ∈ Ioo (0:ℝ) 1 ∧
        x.2.1 ∈ Ioo x.1.1 1 ∧ x.2.2 ∈ Ioo ((fun _ => 0) x.1.2) 1} := by
    ext ⟨⟨a, Y⟩, u, U⟩
    simp only [regionA, mem_preimage, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, ⟨h4, h5⟩, h6, h7⟩
      exact ⟨⟨h4, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨h5, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩
      exact ⟨⟨by linarith, h6⟩, h7, ⟨h1, h5⟩, by linarith, by linarith⟩
  rw [eR] at i2 e2
  obtain ⟨i3, e3⟩ := integral_slice (H := fun x => subst2 (kerD 0) ((x.2, x.1.1), 1 - x.1.2))
    (lo := fun _ => 0) measurable_const i2 (h := fun q => phiD q.1 q.2)
    fun q hq hi => integral_kerD_inner hq hi
  exact ⟨i3, e1.symm.trans (e2.symm.trans e3)⟩

/-! ## The other terms -/

private lemma subst2_kerR {a p u U : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (hu : u ∈ Ioo a 1) (hU : 0 < U) : subst2 (kerR 0) (((u, U), a), p)
      = ((1 - u) * (1 - U * (1 - a * (1 - p)))
          - (1 - u) * (1 - a * (1 - p) - u * p) * U * (u - a) / (u * (1 - a))
          + (1 - u) ^ 2 * (U * (1 - a * (1 - p))) * (1 - U * (1 - a * (1 - p))))
            / (u * (1 - a * (1 - p)) * (a + U * p * (1 - a)))
        - (1 - u) * (u - a) * U / (u * (1 - a) * (a + U * p * (1 - a)))
        - (u - a) * U * (1 - U * (1 - a * (1 - p))) * (2 - 4 * u + u ^ 2) * p
            / (u ^ 2 * (1 - a * (1 - p)) * (a + U * p * (1 - a)) ^ 2) := by
  have h0 := ha.1
  have h1 : 0 < 1 - a := by linarith [ha.2]
  have p0 := hp.1
  have y1 : 0 < 1 - p := by linarith [hp.2]
  have m1 : 0 < 1 - a * (1 - p) := by nlinarith [hp.1, hp.2]
  have G1 : 0 < a + U * p * (1 - a) := by positivity
  have u0 : 0 < u := h0.trans hu.1
  have s1 : 0 < 1 - a * (1 - p) - u * p := by
    nlinarith [hp.1, hp.2, hu.1, hu.2, mul_pos h1 y1]
  have n1 := s1.ne'; have n2 := m1.ne'; have n3 := G1.ne'; have n4 := h1.ne'; have n5 := u0.ne'
  have n6 := hU.ne'; have n7 := p0.ne'
  have n8 : 1 - a * (1 - p) - p * u ≠ 0 := by rwa [mul_comm p u]
  have e1 : 1 - u * (p / (1 - a * (1 - p))) = (1 - a * (1 - p) - u * p) / (1 - a * (1 - p)) := by
    field_simp
  have e2 : 1 - p / (1 - a * (1 - p)) = (1 - p) * (1 - a) / (1 - a * (1 - p)) := by
    field_simp; ring
  have e3 : inC u (p / (1 - a * (1 - p))) (a * (1 - a * (1 - p) - u * p) / (u * (1 - a)))
      = 1 - a * (1 - p) := by
    rw [inC, e1, e2]; field_simp
  have e4 : inDel 0 u (p / (1 - a * (1 - p))) U (a * (1 - a * (1 - p) - u * p) / (u * (1 - a)))
      = U * (1 - a * (1 - p) - u * p) * (a + U * p * (1 - a)) / (1 - a) := by
    rw [inDel, e3, e1]; field_simp; ring
  have e5 : 1 - a * (1 - a * (1 - p) - u * p) / (u * (1 - a))
      = (1 - a * (1 - p)) * (u - a) / (u * (1 - a)) := by field_simp; ring
  simp only [subst2, kerR]
  rw [e3, e4, e5, e1]
  generalize 1 - a * (1 - p) - u * p = S at n1 ⊢
  generalize 1 - a * (1 - p) = M at n2 ⊢
  generalize a + U * p * (1 - a) = G at n3 ⊢
  generalize 1 - a = A at n4 ⊢
  clear * - n1 n2 n3 n4 n5 n6 n7
  field_simp
  ring

/-- The integrals over `p`. -/
private lemma integral_p {a X : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hX : X ∈ Ioo (0:ℝ) 1) (A B C : ℝ) :
    ∫ p in X..1, (A * (1 / (p * (1 - a * (1 - p)))) + B * (1 / p ^ 2)
      + C * ((1 - a * (1 - p)) / p ^ 3))
      = A * ((log (1 - a * (1 - X)) - log X) / (1 - a)) + B * ((1 - X) / X)
        + C * ((1 - a) * (1 / X ^ 2 - 1) / 2 + a * (1 / X - 1)) := by
  have h1 : 1 - a ≠ 0 := by linarith [ha.2]
  have hs : uIcc X 1 ⊆ Ioi 0 := by
    rw [uIcc_of_le hX.2.le]; exact fun u hu => hX.1.trans_le hu.1
  have hm : ∀ p : ℝ, 0 < p → 1 - a * (1 - p) ≠ 0 := fun p hp => by
    have := mul_pos ha.1 hp
    nlinarith [ha.2]
  have hd : ∀ p : ℝ, 0 < p → HasDerivAt (fun p =>
      A * ((log p - log (1 - a * (1 - p))) / (1 - a)) + B * (-p⁻¹)
        + C * (-(1 - a) / 2 * (p ^ 2)⁻¹ - a * p⁻¹))
      (A * (1 / (p * (1 - a * (1 - p)))) + B * (1 / p ^ 2)
      + C * ((1 - a * (1 - p)) / p ^ 3)) p := fun p hp => by
    have hm := hm p hp
    have hl := (((hasDerivAt_id p).const_sub 1).const_mul a).const_sub 1 |>.log hm
    have hi := hasDerivAt_inv hp.ne'
    have hi2 := (hasDerivAt_pow 2 p).inv (pow_ne_zero 2 hp.ne')
    refine ((((((hasDerivAt_log hp.ne').sub hl).div_const (1 - a)).const_mul A).add
      (hi.neg.const_mul B)).add (((hi2.const_mul (-(1 - a) / 2)).sub
        (hi.const_mul a)).const_mul C)).congr_deriv ?_
    have := hp.ne'
    simp only [id]
    congr 1
    · congr 1
      · congr 1
        field_simp; ring
      · field_simp
    · congr 1
      field_simp; norm_num; ring
  have hc : ContinuousOn (fun p => A * (1 / (p * (1 - a * (1 - p)))) + B * (1 / p ^ 2)
      + C * ((1 - a * (1 - p)) / p ^ 3)) (Ioi 0) := by
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
    · exact continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun p hp => mul_ne_zero (ne_of_gt hp) (hm p hp))
    · exact continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun p hp => pow_ne_zero 2 (ne_of_gt hp))
    · exact continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun p hp => pow_ne_zero 3 (ne_of_gt hp))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p hp => hd p (hs hp))
    (hc.mono hs).intervalIntegrable]
  have := hX.1.ne'
  simp only [log_one, sub_self, mul_zero, sub_zero]
  field_simp
  ring

/-- The integrand in the variables `((a, Y), (u, p))`. -/
private noncomputable def kerR' (x : (ℝ × ℝ) × ℝ × ℝ) : ℝ :=
  |1 / x.2.2|
    * subst2 (kerR 0) (((x.2.1, (1 - x.1.2) / x.2.2), x.1.1), x.2.2)

/-- The integrand as a combination of functions of `p`, with coefficients that depend on `u`. -/
private lemma kerR'_eq {a Y p u : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hY : Y ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Ioo (1 - Y) 1) (hu : u ∈ Ioo a 1) : kerR' ((a, Y), (u, p))
      = (1 / (1 - (1 - a) * Y) * ((1 - u) / u)
          + (1 - Y) / ((1 - a) * (1 - (1 - a) * Y)) * ((1 - u) * (u - a) / u)
          + (1 - Y) / (1 - (1 - a) * Y) ^ 2 * ((u - a) * (-2 + 4 * u - u ^ 2) / u ^ 2))
            * (1 / (p * (1 - a * (1 - p))))
        + ((1 - Y) / (1 - (1 - a) * Y) * (-((1 - u) / u) + (1 - u) ^ 2 / u
            - 1 / (1 - a) * ((1 - u) * (u - a) / u ^ 2) - 1 / (1 - a) * ((1 - u) * (u - a) / u))
          - (1 - Y) ^ 2 / (1 - (1 - a) * Y) ^ 2 * ((u - a) * (-2 + 4 * u - u ^ 2) / u ^ 2))
            * (1 / p ^ 2)
        + -(1 - Y) ^ 2 / (1 - (1 - a) * Y) * ((1 - u) ^ 2 / u) * ((1 - a * (1 - p)) / p ^ 3) := by
  have h1 : 0 < 1 - a := by linarith [ha.2]
  have y1 : 0 < 1 - Y := by linarith [hY.2]
  have p0 : 0 < p := y1.trans hp.1
  have m1 : 0 < 1 - a * (1 - p) := by nlinarith [ha.1, ha.2, p0]
  have G1 : 0 < 1 - (1 - a) * Y := by nlinarith [hY.1, hY.2, ha.1]
  have u0 : 0 < u := ha.1.trans hu.1
  have n2 := m1.ne'; have n3 := G1.ne'; have n4 := h1.ne'; have n5 := u0.ne'; have n7 := p0.ne'
  simp only [kerR']
  rw [subst2_kerR ha ⟨p0, hp.2⟩ hu (div_pos y1 p0), abs_of_pos (by positivity : 0 < 1 / p), div_mul_cancel₀ _ n7,
    show a + (1 - Y) * (1 - a) = 1 - (1 - a) * Y by ring]
  generalize hM : 1 - a * (1 - p) = M at n2 ⊢
  generalize hG : 1 - (1 - a) * Y = G at n3 ⊢
  generalize 1 - a = A at n4 ⊢
  generalize 1 - Y = X
  clear * - n2 n3 n4 n5 n7
  field_simp
  ring

private lemma integral_kerR_inner {q : ℝ × ℝ} (hq : q ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1)
    (hi : IntegrableOn (fun w : ℝ × ℝ => kerR' (q, w)) (Ioo q.1 1 ×ˢ Ioo (1 - q.2) 1)) :
    ∫ w in Ioo q.1 1 ×ˢ Ioo (1 - q.2) 1, kerR' (q, w) = phiR q.1 q.2 := by
  obtain ⟨a, Y⟩ := q
  obtain ⟨ha, hY⟩ := hq
  simp only at ha hY hi ⊢
  have hX : 1 - Y ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hY.2], by linarith [hY.1]⟩
  obtain ⟨i1, e1⟩ := integral_u1 ha
  obtain ⟨i2, e2⟩ := integral_u2 ha
  obtain ⟨i3, e3⟩ := integral_u3 ha
  obtain ⟨i4, e4⟩ := integral_u4 ha
  obtain ⟨i5, e5⟩ := integral_u5 ha
  -- the coefficients after the integral over `p`
  set I1 : ℝ := (log (1 - a * Y) - log (1 - Y)) / (1 - a)
  set I2 : ℝ := Y / (1 - Y)
  set I3 : ℝ := (1 - a) * (1 / (1 - Y) ^ 2 - 1) / 2 + a * (1 / (1 - Y) - 1)
  set G : ℝ := 1 - (1 - a) * Y
  set k1 : ℝ := 1 / G * I1 - (1 - Y) / G * I2
  set k2 : ℝ := (1 - Y) / G * I2 - (1 - Y) ^ 2 / G * I3
  set k3 : ℝ := -(1 - Y) / G / (1 - a) * I2
  set k4 : ℝ := (1 - Y) / ((1 - a) * G) * I1 - (1 - Y) / G / (1 - a) * I2
  set k5 : ℝ := (1 - Y) / G ^ 2 * I1 - (1 - Y) ^ 2 / G ^ 2 * I2
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi, setIntegral_congr_fun measurableSet_Ioo (g := fun u =>
      k1 * ((1 - u) / u) + k2 * ((1 - u) ^ 2 / u) + k3 * ((1 - u) * (u - a) / u ^ 2)
        + k4 * ((1 - u) * (u - a) / u) + k5 * ((u - a) * (-2 + 4 * u - u ^ 2) / u ^ 2))
      fun u hu => ?_,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.2.le]
  · rw [intervalIntegral.integral_add (((((i1.const_mul _).add (i2.const_mul _)).add
        (i3.const_mul _)).add (i4.const_mul _))) (i5.const_mul _),
      intervalIntegral.integral_add (((i1.const_mul _).add (i2.const_mul _)).add
        (i3.const_mul _)) (i4.const_mul _),
      intervalIntegral.integral_add ((i1.const_mul _).add (i2.const_mul _)) (i3.const_mul _),
      intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, e1, e2, e3, e4, e5]
    have n1 : 1 - a ≠ 0 := by linarith [ha.2]
    have n2 : 1 - Y ≠ 0 := by linarith [hY.2]
    have n3 : 1 - (1 - a) * Y ≠ 0 := by nlinarith [hY.1, hY.2, ha.1, ha.2]
    simp only [k1, k2, k3, k4, k5, I1, I2, I3, G, phiR]
    generalize log (1 - a * Y) = l
    generalize log (1 - Y) = l'
    generalize uInt1 a = c₁
    generalize uInt2 a = c₂
    generalize uInt3 a = c₃
    generalize uInt4 a = c₄
    generalize uInt5 a = c₅
    generalize 1 - (1 - a) * Y = G at n3 ⊢
    obtain ⟨X, rfl⟩ : ∃ X, Y = 1 - X := ⟨1 - Y, by ring⟩
    obtain ⟨A, rfl⟩ : ∃ A, a = 1 - A := ⟨1 - a, by ring⟩
    rw [sub_sub_cancel] at n1 n2
    simp only [sub_sub_cancel]
    clear * - n1 n2 n3
    field_simp
    ring
  · simp only
    rw [setIntegral_congr_fun measurableSet_Ioo fun p hp => kerR'_eq ha hY hp hu,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hX.2.le,
      integral_p ha hX, sub_sub_cancel]
    simp only [k1, k2, k3, k4, k5, I1, I2, I3, G]
    ring

/-- **The other terms** as an integral over the unit square. -/
theorem integral_kerR_zero (hi : IntegrableOn (kerR 0) openCube) :
    IntegrableOn (fun q : ℝ × ℝ => phiR q.1 q.2) (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) ∧
      ∫ x in openCube, kerR 0 x = ∫ q in Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, phiR q.1 q.2 := by
  obtain ⟨i1, e1⟩ := integral_subst2 (measurable_kerR 0) hi
  have hm : Measurable (subst2 (kerR 0)) :=
    Measurable.mul (by fun_prop) ((measurable_kerR 0).comp (by fun_prop))
  obtain ⟨i2, e2⟩ := perm mp3 measurableSet_regionA hm i1
  -- the substitution of `U`
  set T : Set (((ℝ × ℝ) × ℝ) × ℝ) := {x | x.1.1.1 ∈ Ioo (0:ℝ) 1 ∧ x.1.1.2 ∈ Ioo 0 x.1.1.1 ∧
    x.1.2 ∈ Ioo (0:ℝ) 1 ∧ x.2 ∈ Ioo 0 x.1.2}
  have hT : MeasurableSet T := by
    refine (meas_mem_Ioo ?_ ?_ ?_).inter ((meas_mem_Ioo ?_ ?_ ?_).inter
      ((meas_mem_Ioo ?_ ?_ ?_).inter (meas_mem_Ioo ?_ ?_ ?_))) <;> fun_prop
  set K : ((ℝ × ℝ) × ℝ) × ℝ → ℝ := fun x =>
    subst2 (kerR 0) (((x.1.1.1, x.2), x.1.1.2), x.1.2)
  have hK : Measurable K := hm.comp (by fun_prop)
  obtain ⟨i3, e3⟩ := integrableOn_and_integral_fiber (ν := (volume : Measure ((ℝ × ℝ) × ℝ)))
    (S := (fun x : ((ℝ × ℝ) × ℝ) × ℝ => (((x.1.1.1, x.2), x.1.1.2), x.1.2)) ⁻¹' regionA) (T := T)
    (mp3.measurable measurableSet_regionA) hT (φ := fun q X => X / q.2) (φ' := fun q _ => 1 / q.2)
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop)
    (fun q X _ => (hasDerivAt_id X).div_const q.2)
    (fun ⟨⟨u, a⟩, p⟩ X ⟨_, _, hp, _⟩ X' _ h => (div_left_inj₀ (ne_of_gt hp.1)).1 h)
    (fun ⟨⟨u, a⟩, p⟩ => by
      ext U
      simp only [mem_image, mem_ofPred_eq, mem_preimage, regionA, T]
      constructor
      · rintro ⟨X, ⟨hu, ha, hp, hX⟩, rfl⟩
        exact ⟨hu, ⟨div_pos hX.1 hp.1, (div_lt_one hp.1).2 hX.2⟩, ha, hp⟩
      · rintro ⟨hu, hU, ha, hp⟩
        refine ⟨U * p, ⟨hu, ha, hp, mul_pos hU.1 hp.1, ?_⟩, mul_div_cancel_right₀ _ hp.1.ne'⟩
        nlinarith [hU.2, hp.1])
    hK i2
  have hK' : Measurable fun x : ((ℝ × ℝ) × ℝ) × ℝ => |1 / x.1.2| * K (x.1, x.2 / x.1.2) :=
    Measurable.mul (measurable_abs.comp (by fun_prop)) (hK.comp (by fun_prop))
  obtain ⟨i4, e4⟩ := perm mp4 hT hK' i3
  have eR : (fun x : (ℝ × ℝ) × ℝ × ℝ => (((x.2.1, x.1.1), x.2.2), 1 - x.1.2)) ⁻¹' T
      = {x : (ℝ × ℝ) × ℝ × ℝ | x.1.1 ∈ Ioo (0:ℝ) 1 ∧ x.1.2 ∈ Ioo (0:ℝ) 1 ∧
        x.2.1 ∈ Ioo x.1.1 1 ∧ x.2.2 ∈ Ioo ((fun Y => 1 - Y) x.1.2) 1} := by
    ext ⟨⟨a, Y⟩, u, p⟩
    simp only [T, mem_preimage, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h4, h5⟩, ⟨h6, h7⟩, h8, h9⟩
      exact ⟨⟨h4, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨h5, h2⟩, h9, h7⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩
      exact ⟨⟨by linarith, h6⟩, ⟨h1, h5⟩, ⟨by linarith, h8⟩, by linarith, h7⟩
  rw [eR] at i4 e4
  obtain ⟨i5, e5⟩ := integral_slice (H := kerR') (lo := fun Y => 1 - Y) (by fun_prop) i4
    (h := fun q => phiR q.1 q.2) fun q hq hi => integral_kerR_inner hq hi
  exact ⟨i5, e1.symm.trans (e2.symm.trans (e3.symm.trans (e4.symm.trans e5)))⟩

/-- **The convergent part of diagram IIc.** -/
theorem integral_kerR_add_kerD (hR : IntegrableOn (kerR 0) openCube)
    (hD : IntegrableOn (kerD 0) openCube) :
    ∫ x in openCube, (kerR 0 x + kerD 0 x)
      = -37 / 24 + π ^ 2 / 18 + π ^ 2 / 3 * log 2 - 1 / 2 * li3 1 := by
  obtain ⟨i1, e1⟩ := integral_kerR_zero hR
  obtain ⟨i2, e2⟩ := integral_kerD_zero hD
  have hi : IntegrableOn (fun q : ℝ × ℝ => phiR q.1 q.2 + phiD q.1 q.2)
    (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := i1.add i2
  rw [integral_add hR hD, e1, e2, ← integral_add i1 i2]
  rw [IntegrableOn, Ioo_prod_restrict] at hi
  rw [Ioo_prod_restrict, integral_prod _ hi]
  have key : ∀ᵐ a ∂(volume.restrict (Ioo (0:ℝ) 1)),
      ∫ Y in Ioo (0:ℝ) 1, (phiR a Y + phiD a Y) = lastIIc a := by
    filter_upwards [hi.prod_right_ae, ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (Measure.ae_ne volume (1 / 2 : ℝ))] with a h1 ha h2
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact integral_phiIIc ha h2 ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 h1)
  rw [integral_congr_ae key, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact integral_lastIIc ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    (hi.integral_prod_left.congr key))

end KarplusKroll
