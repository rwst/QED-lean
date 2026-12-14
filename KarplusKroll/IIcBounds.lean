/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.IIcReduction
public import KarplusKroll.ParamBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Diagram IIc: bounds for the integral over four parameters

The integrands of diagram IIc are bounded by one integrable function, uniformly in the photon mass.
So the integrals converge absolutely, and the limit of a vanishing photon mass can be taken under the
integral.

## Main statements

* `KarplusKroll.norm_kerR_le`, `KarplusKroll.norm_kerD_le`: the uniform bounds.
* `KarplusKroll.tendsto_integral_kerR_add_kerD`: the limit of a vanishing photon mass.
-/

public section

open MeasureTheory Set Filter Topology Real

namespace KarplusKroll

/-- The function that bounds all integrands of diagram IIc. -/
@[expose] noncomputable def cubeBound (x : (ℝ × ℝ) × ℝ × ℝ) : ℝ :=
  (((√x.1.1)⁻¹ * (√(1 - x.1.1))⁻¹) * ((√x.1.2)⁻¹ * (√(1 - x.1.2))⁻¹))
    * ((√x.2.1)⁻¹ * ((√x.2.2)⁻¹ * (√(1 - x.2.2))⁻¹))

lemma cubeBound_nonneg (x : (ℝ × ℝ) × ℝ × ℝ) : 0 ≤ cubeBound x := by unfold cubeBound; positivity

/-- `1/√(x(1-x))` is integrable. -/
lemma integrableOn_inv_sqrt_mul :
    IntegrableOn (fun x : ℝ => (√x)⁻¹ * (√(1 - x))⁻¹) (Icc 0 1) := by
  refine ((integrableOn_inv_sqrt.add integrableOn_inv_sqrt_one_sub).const_mul 2).mono'
    (by fun_prop) ?_
  filter_upwards [ae_mem_Ioo] with x hx
  have h0 := hx.1; have h1 : 0 < 1 - x := by linarith [hx.2]
  have a := Real.sqrt_pos.2 h0; have b := Real.sqrt_pos.2 h1
  have a2 := Real.sq_sqrt h0.le; have b2 := Real.sq_sqrt h1.le
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  have e : 2 * ((√x)⁻¹ + (√(1 - x))⁻¹) - (√x)⁻¹ * (√(1 - x))⁻¹
      = (2 * (√x + √(1 - x)) - 1) * ((√x)⁻¹ * (√(1 - x))⁻¹) := by field_simp; ring
  have h2 : 0 ≤ 2 * (√x + √(1 - x)) - 1 := by nlinarith
  have := mul_nonneg h2 (by positivity : 0 ≤ (√x)⁻¹ * (√(1 - x))⁻¹)
  linarith

lemma volume_restrict_openCube : (volume.restrict openCube : Measure ((ℝ × ℝ) × ℝ × ℝ))
    = (volume.restrict unitSq).prod (volume.restrict unitSq) := by
  have e : (volume.restrict (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) : Measure (ℝ × ℝ))
      = volume.restrict unitSq := by
    rw [volume_restrict_unitSq, Measure.volume_eq_prod, ← Measure.prod_restrict,
      restrict_Ioo_eq_restrict_Icc]
  rw [openCube, Measure.volume_eq_prod, ← Measure.prod_restrict, e]

lemma integrableOn_cubeBound : IntegrableOn cubeBound openCube := by
  rw [IntegrableOn, volume_restrict_openCube]
  refine Integrable.mul_prod (f := fun p : ℝ × ℝ => ((√p.1)⁻¹ * (√(1 - p.1))⁻¹)
    * ((√p.2)⁻¹ * (√(1 - p.2))⁻¹)) (g := fun q : ℝ × ℝ => (√q.1)⁻¹
      * ((√q.2)⁻¹ * (√(1 - q.2))⁻¹)) ?_ ?_ <;> rw [volume_restrict_unitSq]
  · exact integrableOn_inv_sqrt_mul.mul_prod integrableOn_inv_sqrt_mul
  · exact integrableOn_inv_sqrt.mul_prod integrableOn_inv_sqrt_mul

/-! ## The elementary inequalities -/

section

variable {u v U y : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hU : U ∈ Ioo (0:ℝ) 1)
  (hy : y ∈ Ioo (0:ℝ) 1)
include hu hv

lemma one_sub_mul_bounds : 0 < 1 - u * v ∧ 1 - u ≤ 1 - u * v ∧ 1 - v ≤ 1 - u * v ∧ 1 - u * v ≤ 1 := by
  have := hu.1; have := hu.2; have := hv.1; have := hv.2
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

include hy

omit hy in
lemma inC_eq : inC u v y = ((1 - u) + u * (1 - v) * (1 - y)) / (1 - u * v) := by
  have := (one_sub_mul_bounds hu hv).1.ne'
  rw [inC]; field_simp; ring

/-- Bounds for the momentum fraction. -/
lemma inC_bounds : 1 - y ≤ inC u v y ∧ (1 - u) / (1 - u * v) ≤ inC u v y ∧ 0 < inC u v y ∧
    inC u v y ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := one_sub_mul_bounds hu hv
  have hu0 := hu.1; have hv1 : 0 < 1 - v := by linarith [hv.2]
  have hy0 := hy.1; have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have e := inC_eq (y := y) hu hv
  have a : (1 - u) / (1 - u * v) ≤ inC u v y := by
    rw [e]; gcongr; have : 0 ≤ u * (1 - v) * (1 - y) := by positivity
    linarith
  refine ⟨?_, a, (div_pos hu1 h1).trans_le a, ?_⟩
  · rw [inC]
    have : u * (1 - v) / (1 - u * v) ≤ 1 := by rw [div_le_one h1]; nlinarith [hu.2]
    nlinarith
  · rw [inC]
    have : 0 ≤ y * (u * (1 - v) / (1 - u * v)) := by positivity
    linarith

/-- `c₀² s ≥ (1-y)(1-u)`. -/
private lemma inC_sqrt_ge : √(1 - y) * √(1 - u) ≤ inC u v y * √(1 - u * v) := by
  obtain ⟨h1, h2, h3, h4⟩ := one_sub_mul_bounds hu hv
  obtain ⟨c1, c2, c3, c4⟩ := inC_bounds hu hv hy
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  rw [← Real.sqrt_mul hy1.le]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt h1.le]
  have : (1 - y) * ((1 - u) / (1 - u * v)) ≤ inC u v y * inC u v y :=
    mul_le_mul c1 c2 (by positivity) c3.le
  calc (1 - y) * (1 - u) = (1 - y) * ((1 - u) / (1 - u * v)) * (1 - u * v) := by field_simp
    _ ≤ _ := by rw [pow_two]; gcongr

include hU

omit hu hv hU hy in
private lemma cubeBound_eq : cubeBound ((u, v), (U, y))
    = (√u * √(1 - u) * √v * √(1 - v) * √U * √y * √(1 - y))⁻¹ := by
  rw [cubeBound]; simp only [mul_inv]; ring

/-- The two parts of the denominator. -/
private lemma two_sqrt_le : 2 * (√v * √(1 - u * v) * U * inC u v y * (√U * √y * √u))
    ≤ v * (1 - u * v) * (U ^ 2 * inC u v y ^ 2) + U * y * u := by
  obtain ⟨h1, -⟩ := one_sub_mul_bounds hu hv
  have a1 := Real.sq_sqrt hu.1.le; have a2 := Real.sq_sqrt hv.1.le
  have a3 := Real.sq_sqrt hU.1.le; have a4 := Real.sq_sqrt hy.1.le
  have a5 := Real.sq_sqrt h1.le
  have e1 : v * (1 - u * v) * (U ^ 2 * inC u v y ^ 2)
      = (√v * √(1 - u * v) * U * inC u v y) ^ 2 := by
    simp only [mul_pow, a2, a5]; ring
  have e2 : U * y * u = (√U * √y * √u) ^ 2 := by simp only [mul_pow, a1, a3, a4]
  rw [e1, e2]
  linarith [two_mul_le_add_sq (√v * √(1 - u * v) * U * inC u v y) (√U * √y * √u)]

/-- The bound for the terms with one power of the denominator. -/
lemma bound_one {D : ℝ} (hD : v * (1 - u * v) * (U ^ 2 * inC u v y ^ 2) + U * y * u ≤ 2 * D) :
    U * (1 - u) / D ≤ cubeBound ((u, v), (U, y)) := by
  obtain ⟨h1, h2, h3, h4⟩ := one_sub_mul_bounds hu hv
  obtain ⟨c1, c2, c3, c4⟩ := inC_bounds hu hv hy
  have hu0 := hu.1; have hv0 := hv.1; have hU0 := hU.1; have hy0 := hy.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have hv1 : 0 < 1 - v := by linarith [hv.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have h := (two_sqrt_le hu hv hU hy).trans hD
  have hD0 : 0 < D := by
    have : 0 < v * (1 - u * v) * (U ^ 2 * inC u v y ^ 2) + U * y * u := by positivity
    linarith
  rw [cubeBound_eq, ← one_div, div_le_div_iff₀ hD0 (by positivity), one_mul]
  have s1 : √(1 - v) ≤ √(1 - u * v) := Real.sqrt_le_sqrt h3
  have s2 : √(1 - y) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have s3 : √(1 - u) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have c5 : 1 - u ≤ inC u v y := le_trans (by rw [le_div_iff₀ h1]; nlinarith) c2
  calc U * (1 - u) * (√u * √(1 - u) * √v * √(1 - v) * √U * √y * √(1 - y))
      = √v * √(1 - v) * U * (1 - u) * (√U * √y * √u) * (√(1 - u) * √(1 - y)) := by ring
    _ ≤ √v * √(1 - u * v) * U * inC u v y * (√U * √y * √u) * (1 * 1) := by gcongr
    _ ≤ D := by linarith

/-- The bound for the terms with the square of the denominator. -/
lemma bound_two {D : ℝ} (hD : v * (1 - u * v) * (U ^ 2 * inC u v y ^ 2) + U * y * u ≤ 2 * D) :
    (1 - y) * U ^ 3 * inC u v y * (v * (1 - u * v)) / D ^ 2 ≤ 2 * cubeBound ((u, v), (U, y)) := by
  obtain ⟨h1, h2, h3, h4⟩ := one_sub_mul_bounds hu hv
  obtain ⟨c1, c2, c3, c4⟩ := inC_bounds hu hv hy
  have hu0 := hu.1; have hv0 := hv.1; have hU0 := hU.1; have hy0 := hy.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have hv1 : 0 < 1 - v := by linarith [hv.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have h := two_sqrt_le hu hv hU hy
  set a := v * (1 - u * v) * (U ^ 2 * inC u v y ^ 2) with ha
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < U * y * u := by positivity
  have hD0 : 0 < D := by linarith
  have key : a * (2 * (√v * √(1 - u * v) * U * inC u v y * (√U * √y * √u))) ≤ 4 * D ^ 2 := by
    calc _ ≤ a * (a + U * y * u) := by gcongr
      _ ≤ (2 * D) * (2 * D) := by gcongr; linarith
      _ = _ := by ring
  rw [cubeBound_eq, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have s1 : √(1 - v) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have s2 := inC_sqrt_ge hu hv hy
  calc (1 - y) * U ^ 3 * inC u v y * (v * (1 - u * v))
        * (√u * √(1 - u) * √v * √(1 - v) * √U * √y * √(1 - y))
      = U ^ 3 * inC u v y * (v * (1 - u * v)) * (√u * √v * √U * √y) * √(1 - v)
        * ((1 - y) * (√(1 - y) * √(1 - u))) := by ring
    _ ≤ U ^ 3 * inC u v y * (v * (1 - u * v)) * (√u * √v * √U * √y) * 1
        * (inC u v y * (inC u v y * √(1 - u * v))) := by gcongr
    _ = a * (√v * √(1 - u * v) * U * inC u v y * (√U * √y * √u)) := by rw [ha]; ring
    _ ≤ 2 * D ^ 2 := by linarith

omit hU in
/-- The bound for the term without the photon propagator. -/
lemma bound_three {D : ℝ} (hD : v * (1 - u * v) * inC u v y ^ 2 + y * u ≤ 2 * D) (hU : U ∈ Ioo (0:ℝ) 1) :
    (1 - y) * inC u v y / D ≤ cubeBound ((u, v), (U, y)) := by
  obtain ⟨h1, h2, h3, h4⟩ := one_sub_mul_bounds hu hv
  obtain ⟨c1, c2, c3, c4⟩ := inC_bounds hu hv hy
  have hu0 := hu.1; have hv0 := hv.1; have hU0 := hU.1; have hy0 := hy.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have hv1 : 0 < 1 - v := by linarith [hv.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have h : 2 * (√v * √(1 - u * v) * inC u v y * (√y * √u)) ≤ 2 * D := by
    refine le_trans ?_ hD
    have a1 := Real.sq_sqrt hu.1.le; have a2 := Real.sq_sqrt hv.1.le
    have a4 := Real.sq_sqrt hy.1.le; have a5 := Real.sq_sqrt h1.le
    have e1 : v * (1 - u * v) * inC u v y ^ 2 = (√v * √(1 - u * v) * inC u v y) ^ 2 := by
      simp only [mul_pow, a2, a5]
    have e2 : y * u = (√y * √u) ^ 2 := by simp only [mul_pow, a1, a4]
    rw [e1, e2]
    linarith [two_mul_le_add_sq (√v * √(1 - u * v) * inC u v y) (√y * √u)]
  have hD0 : 0 < D := by
    have : 0 < v * (1 - u * v) * inC u v y ^ 2 + y * u := by positivity
    linarith
  rw [cubeBound_eq, ← one_div, div_le_div_iff₀ hD0 (by positivity), one_mul]
  have s1 : √(1 - v) ≤ √(1 - u * v) := Real.sqrt_le_sqrt h3
  have s2 : √(1 - y) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have s3 : √(1 - u) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have s4 : √U ≤ 1 := Real.sqrt_le_one.2 hU.2.le
  calc (1 - y) * inC u v y * (√u * √(1 - u) * √v * √(1 - v) * √U * √y * √(1 - y))
      = √v * √(1 - v) * inC u v y * (√y * √u) * ((1 - y) * √(1 - u) * √U * √(1 - y)) := by ring
    _ ≤ √v * √(1 - u * v) * inC u v y * (√y * √u) * (1 * 1 * 1 * 1) := by
        gcongr; linarith
    _ ≤ D := by linarith

/-! ## The bounds -/

lemma le_inDel (lam : ℝ) : v * (1 - u * v) * (U ^ 2 * inC u v y ^ 2) + U * y * u
    ≤ inDel lam u v U y := by
  obtain ⟨h1, -⟩ := one_sub_mul_bounds hu hv
  have hu0 := hu.1; have hv0 := hv.1; have hU0 := hU.1; have hy0 := hy.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have hU1 : 0 < 1 - U := by linarith [hU.2]
  have e : inDel lam u v U y = v * (1 - u * v) * (U ^ 2 * inC u v y ^ 2) + U * y * u
      + (v * (1 - u * v) * ((1 - U) * lam ^ 2) + U * y * (lam ^ 2 * (1 - u) / u)) := by
    rw [inDel]; field_simp; ring
  rw [e]
  have : 0 ≤ v * (1 - u * v) * ((1 - U) * lam ^ 2) + U * y * (lam ^ 2 * (1 - u) / u) := by
    positivity
  linarith

lemma inDel_pos (lam : ℝ) : 0 < inDel lam u v U y := by
  have h := le_inDel hu hv hU hy lam
  obtain ⟨h1, -⟩ := one_sub_mul_bounds hu hv
  obtain ⟨c1, c2, c3, c4⟩ := inC_bounds hu hv hy
  have hu0 := hu.1; have hv0 := hv.1; have hU0 := hU.1; have hy0 := hy.1
  have : 0 < v * (1 - u * v) * (U ^ 2 * inC u v y ^ 2) + U * y * u := by positivity
  linarith

omit hU hv in
lemma le_inDel_one (lam : ℝ) : v * (1 - u * v) * inC u v y ^ 2 + y * u ≤ inDel lam u v 1 y := by
  have hu0 := hu.1; have hy0 := hy.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have e : inDel lam u v 1 y = v * (1 - u * v) * inC u v y ^ 2 + y * u
      + y * (lam ^ 2 * (1 - u) / u) := by rw [inDel]; field_simp; ring
  rw [e]
  have : 0 ≤ y * (lam ^ 2 * (1 - u) / u) := by positivity
  linarith

omit hU in
lemma inDel_one_pos (lam : ℝ) : 0 < inDel lam u v 1 y := by
  have h := le_inDel_one (v := v) hu hy lam
  obtain ⟨h1, -⟩ := one_sub_mul_bounds hu hv
  obtain ⟨c1, c2, c3, c4⟩ := inC_bounds hu hv hy
  have hu0 := hu.1; have hv0 := hv.1; have hy0 := hy.1
  have : 0 < v * (1 - u * v) * inC u v y ^ 2 + y * u := by positivity
  linarith

end

/-- The coefficient of the `k²` term lies between `0` and `1`. -/
lemma kD_bounds {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    0 ≤ 1 - u + u ^ 2 * (1 - v) ^ 2 ∧ 1 - u + u ^ 2 * (1 - v) ^ 2 ≤ 1 := by
  have h0 := hu.1; have h1 : 0 ≤ 1 - u := by linarith [hu.2]
  refine ⟨by positivity, ?_⟩
  have h2 : (1 - v) ^ 2 ≤ 1 := pow_le_one₀ (by linarith [hv.2]) (by linarith [hv.1])
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg u)]

/-- The uniform bound for the main term. -/
lemma norm_kerR_le {lam : ℝ} {x : (ℝ × ℝ) × ℝ × ℝ} (hx : x ∈ openCube) :
    ‖kerR lam x‖ ≤ (8 + 2 * lam ^ 2) * cubeBound x := by
  obtain ⟨⟨u, v⟩, U, y⟩ := x
  obtain ⟨⟨hu, hv⟩, hU, hy⟩ := hx
  simp only at hu hv hU hy
  obtain ⟨h1, h2, h3, h4⟩ := one_sub_mul_bounds hu hv
  obtain ⟨c1, c2, c3, c4⟩ := inC_bounds hu hv hy
  have hu0 := hu.1; have hv0 := hv.1; have hU0 := hU.1; have hy0 := hy.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hU1 := hU.2
  have hD := inDel_pos hu hv hU hy lam
  have hD2 := le_inDel hu hv hU hy lam
  have b1 := bound_one hu hv hU hy (D := inDel lam u v U y) (by linarith)
  have b2 := bound_two hu hv hU hy (D := inDel lam u v U y) (by linarith)
  set D := inDel lam u v U y
  set c₀ := inC u v y
  have hc0 : 0 ≤ U * c₀ := by positivity
  have hc1 : U * c₀ ≤ 1 := by nlinarith
  have hc2 : 0 ≤ 1 - U * c₀ := by linarith
  obtain ⟨k0, k1⟩ := kD_bounds ⟨hu0.le, hu.2.le⟩ ⟨hv0.le, hv.2.le⟩
  set kD := 1 - u + u ^ 2 * (1 - v) ^ 2
  set X := U * (1 - u) / D with hX
  set Y := (1 - y) * U ^ 3 * c₀ * (v * (1 - u * v)) / D ^ 2 with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  set N := (1 - U * c₀) - (1 - u * v) * U * (1 - y) + (1 - u) * (U * c₀) * (1 - U * c₀)
    - u * (1 - y) * U
  set K := (1 - U * c₀) * (lam ^ 2 * kD - (2 - 4 * u + u ^ 2))
  have e : kerR lam ((u, v), (U, y)) = X * N + Y * K := by
    have e1 : inDel lam u v U y = D := rfl
    have e2 : inC u v y = c₀ := rfl
    simp only [kerR, hX, hY, N, K, e1, e2, kD]; field_simp
  have hN : |N| ≤ 4 := by
    have a1 : 0 ≤ (1 - u * v) * U * (1 - y) := by positivity
    have a2 : (1 - u * v) * U * (1 - y) ≤ 1 * 1 * 1 := by gcongr; linarith
    have a3 : 0 ≤ (1 - u) * (U * c₀) * (1 - U * c₀) := by positivity
    have a4 : (1 - u) * (U * c₀) * (1 - U * c₀) ≤ 1 * 1 * 1 := by gcongr <;> linarith
    have a5 : 0 ≤ u * (1 - y) * U := by positivity
    have a6 : u * (1 - y) * U ≤ 1 * 1 * 1 := by gcongr <;> linarith [hu.2]
    rw [abs_le]; constructor <;> linarith
  have hK : |K| ≤ 2 + lam ^ 2 := by
    have a1 : |lam ^ 2 * kD - (2 - 4 * u + u ^ 2)| ≤ 2 + lam ^ 2 := by
      have b0 : 0 ≤ lam ^ 2 * kD := by positivity
      have b1 : lam ^ 2 * kD ≤ lam ^ 2 * 1 := by gcongr
      rw [abs_le]; constructor <;> nlinarith [hu.2]
    rw [abs_mul, abs_of_nonneg hc2]
    calc _ ≤ 1 * (2 + lam ^ 2) := by gcongr; linarith
      _ = _ := one_mul _
  have hB := cubeBound_nonneg ((u, v), (U, y))
  rw [e, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hX0, abs_of_nonneg hY0]
  calc _ ≤ cubeBound ((u, v), (U, y)) * 4 + 2 * cubeBound ((u, v), (U, y)) * (2 + lam ^ 2) := by
        gcongr
    _ = _ := by ring

/-- The uniform bound for the term with `k²`. -/
lemma norm_kerD_le {lam : ℝ} {x : (ℝ × ℝ) × ℝ × ℝ} (hx : x ∈ openCube) :
    ‖kerD lam x‖ ≤ cubeBound x := by
  obtain ⟨⟨u, v⟩, U, y⟩ := x
  obtain ⟨⟨hu, hv⟩, hU, hy⟩ := hx
  simp only at hu hv hU hy
  obtain ⟨c1, c2, c3, c4⟩ := inC_bounds hu hv hy
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hD := inDel_one_pos hu hv hy lam
  have hD2 := le_inDel_one (v := v) hu hy lam
  have b1 := bound_three hu hv hy (D := inDel lam u v 1 y) (by linarith) hU
  obtain ⟨k0, k1⟩ := kD_bounds ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩
  have e : kerD lam ((u, v), (U, y)) = -((1 - y) * inC u v y / inDel lam u v 1 y
      * ((1 - u + u ^ 2 * (1 - v) ^ 2) * (1 - inC u v y))) := by simp only [kerD]; ring
  have h0 : 0 ≤ 1 - inC u v y := by linarith
  rw [e, norm_neg, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ cubeBound ((u, v), (U, y)) * (1 * 1) := by
        have := cubeBound_nonneg ((u, v), (U, y))
        gcongr; linarith
    _ = _ := by ring

lemma measurableSet_openCube : MeasurableSet openCube :=
  (measurableSet_Ioo.prod measurableSet_Ioo).prod (measurableSet_Ioo.prod measurableSet_Ioo)

lemma integrableOn_kerR (lam : ℝ) : IntegrableOn (kerR lam) openCube :=
  (integrableOn_cubeBound.const_mul _).mono' (measurable_kerR lam).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_openCube).mono fun _ hx => norm_kerR_le hx)

lemma integrableOn_kerD (lam : ℝ) : IntegrableOn (kerD lam) openCube :=
  integrableOn_cubeBound.mono' (measurable_kerD lam).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_openCube).mono fun _ hx => norm_kerD_le hx)

private lemma tendsto_inDel (u v U y : ℝ) :
    Tendsto (fun lam => inDel lam u v U y) (𝓝[>] 0) (𝓝 (inDel 0 u v U y)) := by
  have : Continuous fun lam => inDel lam u v U y := by unfold inDel; fun_prop
  exact (this.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **The limit of a vanishing photon mass**, except for the one-loop term. -/
theorem tendsto_integral_kerR_add_kerD :
    Tendsto (fun lam => ∫ x in openCube, (kerR lam x + kerD lam x)) (𝓝[>] 0)
      (𝓝 (-37 / 24 + π ^ 2 / 18 + π ^ 2 / 3 * log 2 - 1 / 2 * li3 1)) := by
  rw [← integral_kerR_add_kerD (integrableOn_kerR 0) (integrableOn_kerD 0)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => 11 * cubeBound x) ?_ ?_
    (integrableOn_cubeBound.const_mul 11) ?_
  · exact Eventually.of_forall fun lam =>
      ((measurable_kerR lam).add (measurable_kerD lam)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with lam hl
    filter_upwards [ae_restrict_mem measurableSet_openCube] with x hx
    have h1 := norm_kerR_le (lam := lam) hx
    have h2 := norm_kerD_le (lam := lam) hx
    have h3 : lam ^ 2 ≤ 1 := pow_le_one₀ hl.1.le hl.2.le
    have h4 := mul_le_mul_of_nonneg_right h3 (cubeBound_nonneg x)
    refine (norm_add_le _ _).trans ?_
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_openCube] with x hx
    obtain ⟨⟨u, v⟩, U, y⟩ := x
    obtain ⟨⟨hu, hv⟩, hU, hy⟩ := hx
    simp only at hu hv hU hy
    have d1 := tendsto_inDel u v U y
    have d2 := tendsto_inDel u v 1 y
    have e1 := (inDel_pos hu hv hU hy 0).ne'
    have e2 := (inDel_one_pos hu hv hy 0).ne'
    have hl : Tendsto (fun lam : ℝ => lam) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine Tendsto.add ?_ ?_
    · unfold kerR
      refine ((tendsto_const_nhds.div d1 e1).sub (tendsto_const_nhds.div d1 e1)).add
        (Tendsto.div ?_ (d1.pow 2) (pow_ne_zero 2 e1))
      exact (tendsto_const_nhds.mul (((hl.pow 2).mul_const _).sub_const _)).mul_const _
    · unfold kerD
      exact tendsto_const_nhds.div d2 e2

end KarplusKroll
