/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.IIcVertex
public import KarplusKroll.IIcBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Diagram IIc: the denominators

Bounds for the denominator of the inner loop as a function of the loop momentum, and for the
denominator after the outer loop integration.

## Main statements

* `KarplusKroll.exists_coefC_mul_le`: the decay of the inner loop for large momenta.
* `KarplusKroll.le_outerDelta`: a bound from below for the last denominator, near zero momentum
  transfer.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace KarplusKroll

variable {n : E4} {lam L : ℝ}

/-- The interior of the unit square. -/
abbrev openSq : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

lemma coefC_pos {p : ℝ × ℝ} (hp : p ∈ openSq) : 0 < coefC p := by
  have := (one_sub_mul_bounds hp.1 hp.2).1; have := hp.2.1
  rw [coefC]; positivity

lemma massC_pos (hl : 0 < lam) {p : ℝ × ℝ} (hp : p ∈ openSq) : 0 < massC lam p := by
  have := (one_sub_mul_bounds hp.1 hp.2).1; have := hp.2.1; have := hp.1.1
  have := Lam0Sq_pos one_pos hl ⟨hp.1.1.le, hp.1.2.le⟩
  rw [massC]; positivity

lemma rhoC_nonneg {p : ℝ × ℝ} (hp : p ∈ openSq) : 0 ≤ rhoC p := by
  have := (one_sub_mul_bounds hp.1 hp.2).1
  have : 0 < 1 - p.1 := by linarith [hp.1.2]
  rw [rhoC]; positivity

lemma measurable_coefC : Measurable coefC := by unfold coefC; fun_prop
lemma measurable_massC (lam : ℝ) : Measurable (massC lam) := by unfold massC Lam0Sq; fun_prop
lemma measurable_rhoC : Measurable rhoC := by unfold rhoC; fun_prop

lemma measurable_denC (lam : ℝ) : Measurable fun x : E4 × ℝ × ℝ => denC lam x.2 x.1 := by
  have h1 := measurable_massC lam; have h2 := measurable_rhoC
  simp only [denC, shiftDen, real_inner_smul_left]; fun_prop

/-- The bound for the inner loop as a function of the parameters. -/
@[expose] noncomputable def innerBound (p : ℝ × ℝ) : ℝ :=
  (√(p.1 * p.2 * (1 - p.1 * p.2)))⁻¹

lemma innerBound_nonneg (p : ℝ × ℝ) : 0 ≤ innerBound p := by unfold innerBound; positivity

lemma integrable_innerBound : Integrable innerBound (volume.restrict unitSq) := by
  have h : Integrable (fun p : ℝ × ℝ => ((√p.1)⁻¹ * (√(1 - p.1))⁻¹) * (√p.2)⁻¹)
      (volume.restrict unitSq) := by
    rw [volume_restrict_unitSq]; exact integrableOn_inv_sqrt_mul.mul_prod integrableOn_inv_sqrt
  refine h.mono' (by unfold innerBound; fun_prop) ?_
  filter_upwards [ae_mem_unitSq] with p hp
  obtain ⟨h1, h2, -, -⟩ := one_sub_mul_bounds hp.1 hp.2
  have hu := hp.1.1; have hv := hp.2.1; have hu1 : 0 < 1 - p.1 := by linarith [hp.1.2]
  rw [Real.norm_of_nonneg (innerBound_nonneg p), innerBound, ← mul_inv, ← mul_inv,
    ← Real.sqrt_mul hu.le, ← Real.sqrt_mul (by positivity)]
  refine inv_anti₀ (by positivity) (Real.sqrt_le_sqrt ?_)
  calc p.1 * (1 - p.1) * p.2 = p.1 * p.2 * (1 - p.1) := by ring
    _ ≤ _ := by gcongr

/-- The inner loop decreases at least like `1/|k|`. -/
lemma exists_coefC_mul_le (hl : 0 < lam) : ∃ K, 0 ≤ K ∧ ∀ p ∈ openSq, ∀ k : E4,
    coefC p * ‖denC lam p k‖⁻¹ ≤ K * innerBound p * (1 + ‖k‖)⁻¹ := by
  obtain ⟨c, hc, hc1, hc'⟩ := exists_le_Lam0Sq hl
  refine ⟨2 / c, by positivity, fun p hp k => ?_⟩
  obtain ⟨h1, -, -, h4⟩ := one_sub_mul_bounds hp.1 hp.2
  have hu := hp.1.1; have hv := hp.2.1
  have hL := hc' p.1 ⟨hu.le, hp.1.2.le⟩
  have hk := norm_nonneg k
  set w := p.1 * p.2 * (1 - p.1 * p.2) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := by
    have : p.1 * p.2 ≤ 1 := by linarith
    rw [hw]; nlinarith
  have hs := Real.sqrt_pos.2 hw0
  have hs2 := Real.sq_sqrt hw0.le
  have hs1 : √w ≤ 1 := Real.sqrt_le_one.2 hw1
  have hD : c + w * ‖k‖ ^ 2 ≤ w * ‖denC lam p k‖ := by
    have h5 : ‖k‖ ^ 2 + massC lam p ≤ ‖denC lam p k‖ := by
      refine le_trans (le_of_eq ?_) (re_le_norm _)
      rw [denC, shiftDen_re]
    have h6 : w * massC lam p = Lam0Sq 1 lam p.1 := by
      rw [massC, ← hw]; field_simp
    calc c + w * ‖k‖ ^ 2 ≤ w * (‖k‖ ^ 2 + massC lam p) := by rw [mul_add, h6]; linarith
      _ ≤ _ := by gcongr
  have hDp : 0 < ‖denC lam p k‖ := by
    have : 0 < w * ‖denC lam p k‖ := lt_of_lt_of_le (by positivity) hD
    exact pos_of_mul_pos_right this hw0.le
  have e : coefC p * ‖denC lam p k‖⁻¹ = p.1 / (w * ‖denC lam p k‖) := by
    rw [coefC, hw]; field_simp
  have e2 : 2 / c * innerBound p * (1 + ‖k‖)⁻¹ = 2 / (c * √w * (1 + ‖k‖)) := by
    rw [innerBound, ← hw]; field_simp
  rw [e, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have h7 : √w * (1 + ‖k‖) ≤ 3 / 2 + w * ‖k‖ ^ 2 / 2 := by
    have h8 : (√w * ‖k‖) ^ 2 = w * ‖k‖ ^ 2 := by rw [mul_pow, hs2]
    nlinarith [sq_nonneg (√w * ‖k‖ - 1)]
  calc p.1 * (c * √w * (1 + ‖k‖)) ≤ 1 * (c * √w * (1 + ‖k‖)) := by
        gcongr; exact hp.1.2.le
    _ = c * (√w * (1 + ‖k‖)) := by ring
    _ ≤ c * (3 / 2 + w * ‖k‖ ^ 2 / 2) := by gcongr
    _ ≤ 2 * (c + w * ‖k‖ ^ 2) := by
        have : c * (w * ‖k‖ ^ 2) ≤ 1 * (w * ‖k‖ ^ 2) := by gcongr
        have : 0 ≤ w * ‖k‖ ^ 2 := by positivity
        linarith
    _ ≤ _ := by gcongr

/-! ## The denominator after the outer loop -/

/-- The momentum fraction of the external momenta. -/
lemma outer_fraction {p : ℝ × ℝ} (hp : p ∈ openSq) (t U w : ℝ) :
    U * w + U * (1 - w) * (t + (1 - t) * rhoC p) = U * inC p.1 p.2 ((1 - w) * (1 - t)) := by
  have := (one_sub_mul_bounds hp.1 hp.2).1.ne'
  rw [rhoC, inC]; field_simp; ring

/-- The last denominator is bounded below by the one of the integral over four parameters. -/
lemma le_outerDelta (hn : n ∈ nearRest) {p : ℝ × ℝ} (hp : p ∈ openSq) {t U w : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hU : U ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) (s : ℝ) :
    p.2 * (1 - p.1 * p.2) * (U ^ 2 * inC p.1 p.2 ((1 - w) * (1 - t)) ^ 2)
        + U * ((1 - w) * (1 - t)) * p.1
      ≤ 2 * (p.2 * (1 - p.1 * p.2) * outerDelta n ((t + (1 - t) * rhoC p) • restVec)
        ((1 - t) * massC lam p) (s ^ 2) U w) := by
  obtain ⟨h1, -, -, -⟩ := one_sub_mul_bounds hp.1 hp.2
  have hu := hp.1.1; have hv := hp.2.1; have hu1 : 0 < 1 - p.1 := by linarith [hp.1.2]
  have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
  have hw1 : 0 ≤ 1 - w := by linarith [hw.2]
  have hU1 : 0 ≤ 1 - U := by linarith [hU.2]
  have hr : 0 ≤ t + (1 - t) * rhoC p :=
    add_nonneg ht.1 (mul_nonneg ht1 (rhoC_nonneg hp))
  have h2 := half_sq_le_norm_outerN_sq hn hr hU.1 hw
  rw [outer_fraction hp] at h2
  have hm : p.2 * (1 - p.1 * p.2) * (U * (1 - w) * ((1 - t) * massC lam p))
      = U * ((1 - w) * (1 - t)) * (Lam0Sq 1 lam p.1 / p.1) := by
    have h1' := h1.ne'
    have h1'' : 1 - p.2 * p.1 ≠ 0 := by rwa [mul_comm]
    rw [massC]; field_simp
  have hL : p.1 ≤ Lam0Sq 1 lam p.1 / p.1 := by
    rw [le_div_iff₀ hu, Lam0Sq]
    have : 0 ≤ lam ^ 2 * (1 - p.1) := by positivity
    linarith
  have h3 : U * ((1 - w) * (1 - t)) * p.1 ≤ U * ((1 - w) * (1 - t)) * (Lam0Sq 1 lam p.1 / p.1) := by
    have := hU.1; gcongr
  have h4 : 0 ≤ U * ((1 - w) * (1 - t)) * p.1 := by have := hU.1; positivity
  have h5 : 0 ≤ p.2 * (1 - p.1 * p.2) * ((1 - U) * s ^ 2) := by positivity
  have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ p.2 * (1 - p.1 * p.2))
  rw [mul_pow] at h6
  rw [outerDelta, mul_add (p.2 * _), mul_add (p.2 * _), hm]
  linarith

end KarplusKroll
