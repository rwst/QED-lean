/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Substitution in one variable of a multiple integral

## Main statements

* `MeasureTheory.integrableOn_and_integral_fiber`: substitution in the last variable, where the
  substitution may depend on the other variables.
-/

public section

open Set

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]

/-- Substitution in the last variable of a multiple integral. The new variable `x` runs over the
fibers of `T`, the old one is `φ a x`, and `φ' a x` is the derivative. -/
theorem integrableOn_and_integral_fiber {S T : Set (α × ℝ)} (hS : MeasurableSet S)
    (hT : MeasurableSet T) {φ φ' : α → ℝ → ℝ} (hφ : Measurable (Function.uncurry φ))
    (hφ' : Measurable (Function.uncurry φ'))
    (hd : ∀ a x, (a, x) ∈ T → HasDerivAt (φ a) (φ' a x) x)
    (hinj : ∀ a, InjOn (φ a) {x | (a, x) ∈ T})
    (him : ∀ a, φ a '' {x | (a, x) ∈ T} = {y | (a, y) ∈ S}) {F : α × ℝ → ℝ} (hF : Measurable F)
    (hi : IntegrableOn F S (ν.prod volume)) :
    IntegrableOn (fun p => |φ' p.1 p.2| * F (p.1, φ p.1 p.2)) T (ν.prod volume) ∧
      ∫ p in T, |φ' p.1 p.2| * F (p.1, φ p.1 p.2) ∂(ν.prod volume)
        = ∫ p in S, F p ∂(ν.prod volume) := by
  set G : α × ℝ → ℝ := fun p => |φ' p.1 p.2| * F (p.1, φ p.1 p.2)
  have hφ1 : Measurable fun p : α × ℝ => φ p.1 p.2 := hφ
  have hφ1' : Measurable fun p : α × ℝ => φ' p.1 p.2 := hφ'
  have hG : Measurable G := (measurable_abs.comp hφ1').mul (hF.comp (measurable_fst.prodMk hφ1))
  have hSa : ∀ a, MeasurableSet {y | (a, y) ∈ S} := fun a => measurable_prodMk_left hS
  have hTa : ∀ a, MeasurableSet {x | (a, x) ∈ T} := fun a => measurable_prodMk_left hT
  have hdw : ∀ a, ∀ x ∈ {x | (a, x) ∈ T}, HasDerivWithinAt (φ a) (φ' a x) {x | (a, x) ∈ T} x :=
    fun a x hx => (hd a x hx).hasDerivWithinAt
  have eS : ∀ (f : α × ℝ → ℝ) (a : α), (fun y => S.indicator f (a, y))
      = {y | (a, y) ∈ S}.indicator fun y => f (a, y) := fun f a => by
    funext y; rfl
  have eT : ∀ (f : α × ℝ → ℝ) (a : α), (fun y => T.indicator f (a, y))
      = {y | (a, y) ∈ T}.indicator fun y => f (a, y) := fun f a => by
    funext y; rfl
  -- the substitution in a fiber
  have hfib : ∀ (f : α × ℝ → ℝ) (a : α), ∫ y, S.indicator f (a, y)
      = ∫ x, T.indicator (fun p => |φ' p.1 p.2| * f (p.1, φ p.1 p.2)) (a, x) := fun f a => by
    rw [eS, eT, integral_indicator (hSa a), integral_indicator (hTa a), ← him a,
      integral_image_eq_integral_abs_deriv_smul (hTa a) (hdw a) (hinj a)]
    simp only [smul_eq_mul]
  have hi' := (integrable_indicator_iff hS).2 hi
  rw [← integrable_indicator_iff hT, ← integral_indicator hT, ← integral_indicator hS]
  have hint : Integrable (T.indicator G) (ν.prod volume) := by
    have hm : AEStronglyMeasurable (T.indicator G) (ν.prod volume) :=
      (hG.indicator hT).aestronglyMeasurable
    obtain ⟨h1, h2⟩ := (integrable_prod_iff hi'.aestronglyMeasurable).1 hi'
    refine (integrable_prod_iff hm).2 ⟨h1.mono fun a ha => ?_, h2.congr (ae_of_all _ fun a => ?_)⟩
    · rw [eS, integrable_indicator_iff (hSa a), ← him a,
        integrableOn_image_iff_integrableOn_abs_deriv_smul (hTa a) (hdw a) (hinj a)] at ha
      rw [eT, integrable_indicator_iff (hTa a)]
      exact ha
    · have e1 : ∀ y, ‖S.indicator F (a, y)‖ = S.indicator (fun p => ‖F p‖) (a, y) := fun y =>
        (norm_indicator_eq_indicator_norm _ _)
      have e2 : ∀ x, ‖T.indicator G (a, x)‖
          = T.indicator (fun p => |φ' p.1 p.2| * ‖F (p.1, φ p.1 p.2)‖) (a, x) := fun x => by
        rw [norm_indicator_eq_indicator_norm]
        simp only [G, norm_mul, Real.norm_eq_abs, abs_abs]
      simp only [e1, e2]
      exact hfib _ a
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint, integral_prod _ hi']
  exact integral_congr_ae (ae_of_all _ fun a => (hfib F a).symm)

end MeasureTheory
