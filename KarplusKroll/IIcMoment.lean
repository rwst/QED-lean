/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.IIcIntegrable
public import KarplusKroll.IIcRegulator
public import KarplusKroll.IIdClosed

/-!
# The magnetic moment of diagram IIc

The magnetic moment of diagram IIc follows from its amplitude (42) with the corrected sign in (31). The
value in closed form is the one of Petermann.

## Main statements

* `KarplusKroll.isMagneticMoment_IIc`: the moment for a photon mass `λ > 0`.
* `KarplusKroll.magneticMoment_IIc`: the moment for `λ → 0` in closed form.
* `KarplusKroll.magneticMoment_IIc_add_IId`: the sum with diagram IId has a limit for `λ → 0`.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {n : E4} {lam L : ℝ}

/-- The magnetic moment depends only on the matrix between on-shell spinors. -/
lemma IsMagneticMoment.congr_shell {V W : ℝ → E4 → Fin 4 → A} {m : ℂ} (hV : IsMagneticMoment γ V m)
    (h : ∀ᶠ n in softLimit, ∀ᶠ L in atTop, ∀ μ, shellProj γ n * W L n μ * shellProj γ restVec
      = shellProj γ n * V L n μ * shellProj γ restVec) : IsMagneticMoment γ W m := by
  obtain ⟨F₂, G, h1, h2⟩ := hV
  refine ⟨F₂, G, ?_, h2⟩
  filter_upwards [h1, h] with n hn hn'
  refine ⟨?_, hn.2⟩
  filter_upwards [hn.1, hn'] with L hL hL'
  obtain ⟨F₁, H, hF⟩ := hL
  exact ⟨F₁, H, fun μ => (hL' μ).trans (hF μ)⟩

/-! ## The coefficients -/

private lemma measurable_coefII : Measurable coefII := by unfold coefII; fun_prop
private lemma measurable_coefE : Measurable coefE := by unfold coefE; fun_prop

private lemma abs_coefII_le {p : ℝ × ℝ} (hp : p ∈ openSq) : |coefII p| ≤ 2 := by
  have h1 := hp.1.1; have h2 := hp.1.2
  rw [coefII, abs_le]; constructor <;> nlinarith

private lemma abs_coefE_le {p : ℝ × ℝ} (hp : p ∈ openSq) : |coefE p| ≤ 2 * (1 - p.1) := by
  have h1 := hp.1.1; have h2 : 0 < 1 - p.1 := by linarith [hp.1.2]
  rw [coefE, abs_of_nonneg (by positivity)]; nlinarith

private lemma abs_coefFirst_le (lam : ℝ) {p : ℝ × ℝ} (hp : p ∈ openSq) :
    |coefII p - lam ^ 2 * coefD p| ≤ 2 + lam ^ 2 := by
  obtain ⟨d0, d1⟩ := coefD_bounds hp
  refine (abs_sub _ _).trans (add_le_add (abs_coefII_le hp) ?_)
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) d1

/-! ## The sum of the kernels -/

private lemma kerA_add_kerPair (lam : ℝ) {x : (ℝ × ℝ) × ℝ × ℝ} (hx : x ∈ openCube) :
    kerA lam x + (1 - x.2.2) * kerPair lam (fun p => coefII p - lam ^ 2 * coefD p) coefE x
      = kerR lam x := by
  obtain ⟨⟨u, v⟩, U, y⟩ := x
  obtain ⟨⟨hu, hv⟩, hU, hy⟩ := hx
  have hD := (inDel_pos hu hv hU hy lam).ne'
  simp only at hu hv hU hy hD
  simp only [kerA, kerPair, kerR, coefII, coefD, coefE]
  field_simp
  ring

private lemma integrableOn_kerA (lam : ℝ) : IntegrableOn (kerA lam) openCube := by
  refine (integrableOn_cubeBound.const_mul 3).mono' ?_ ?_
  · exact Measurable.aestronglyMeasurable (by unfold kerA inDel inC; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_openCube] with x hx
  obtain ⟨⟨u, v⟩, U, y⟩ := x
  obtain ⟨⟨hu, hv⟩, hU, hy⟩ := hx
  simp only at hu hv hU hy
  obtain ⟨h1, h2, h3, h4⟩ := one_sub_mul_bounds hu hv
  obtain ⟨c1, c2, c3, c4⟩ := inC_bounds hu hv hy
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have hy1 : 0 < 1 - y := by linarith [hy.2]
  have hU0 := hU.1
  have hD := inDel_pos hu hv hU hy lam
  have hD2 := le_inDel hu hv hU hy lam
  have b1 := bound_one hu hv hU hy (D := inDel lam u v U y) (by linarith)
  have hB := cubeBound_nonneg ((u, v), (U, y))
  have hc0 : 0 ≤ U * inC u v y := by positivity
  have hc1 : U * inC u v y ≤ 1 := by nlinarith [hU.2]
  have hc2 : 0 ≤ 1 - U * inC u v y := by linarith
  have e : kerA lam ((u, v), (U, y)) = U * (1 - u) / inDel lam u v U y * ((1 - U * inC u v y)
      - (1 - u * v) * U * (1 - y) + (1 - u) * (U * inC u v y) * (1 - U * inC u v y)) := by
    simp only [kerA]; ring
  have hN : |(1 - U * inC u v y) - (1 - u * v) * U * (1 - y)
      + (1 - u) * (U * inC u v y) * (1 - U * inC u v y)| ≤ 3 := by
    have a1 : 0 ≤ (1 - u * v) * U * (1 - y) := by positivity
    have a2 : (1 - u * v) * U * (1 - y) ≤ 1 * 1 * 1 := by gcongr <;> linarith [hU.2, hy.1]
    have a3 : 0 ≤ (1 - u) * (U * inC u v y) * (1 - U * inC u v y) := by positivity
    have a4 : (1 - u) * (U * inC u v y) * (1 - U * inC u v y) ≤ 1 * 1 * 1 := by
      gcongr <;> linarith [hu.1]
    rw [abs_le]; constructor <;> linarith
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm (3:ℝ)]
  gcongr

/-! ## The moment -/

/-- **The magnetic moment of diagram IIc for a photon mass `λ > 0`.** -/
theorem isMagneticMoment_IIc [CompleteSpace A] (h : EuclideanGamma γ) (hl : 0 < lam) :
    IsMagneticMoment γ (vertexIIc γ lam) (momentIIc lam : ℂ) := by
  set S : Measure (ℝ × ℝ) := volume.restrict unitSq
  set a₁ : ℝ × ℝ → ℝ := fun p => coefII p - lam ^ 2 * coefD p
  set K : (ℝ × ℝ) × ℝ × ℝ → ℝ := fun x => (1 - x.2.2) * kerPair lam a₁ coefE x
  have ha₁ : Measurable a₁ := measurable_coefII.sub (measurable_coefD.const_mul _)
  have hKe : ∀ᵐ x ∂(volume.restrict openCube), K x = kerR lam x - kerA lam x :=
    (ae_restrict_mem measurableSet_openCube).mono fun x hx => by
      rw [← kerA_add_kerPair lam hx]; simp only [K, a₁]; ring
  have hK : IntegrableOn K openCube :=
    ((integrableOn_kerR lam).sub (integrableOn_kerA lam)).congr (hKe.mono fun x hx => hx.symm)
  -- the six terms
  have mA := isMagneticMoment_termA h hl
  have mN := isMagneticMoment_termN h hl
  have m1 := isMagneticMoment_pair_fixed h hl ha₁ measurable_coefE (by positivity) zero_le_two
    (fun p hp => abs_coefFirst_le lam hp) (fun p hp => abs_coefE_le hp) hK
  have m2 := isMagneticMoment_pair_regulator h hl (a := fun p => -coefII p) (b := fun p => -coefE p)
    measurable_coefII.neg measurable_coefE.neg zero_le_two zero_le_two
    (fun p hp => by rw [abs_neg]; exact abs_coefII_le hp)
    (fun p hp => by rw [abs_neg]; exact abs_coefE_le hp)
  have m3 := isMagneticMoment_regulated h hl
  have mH := isMagneticMoment_termH h hl
  have hsum := ((((mA.add mN).add m1).add m2).add m3).add mH |>.smul (1 / (4 * Real.pi ^ 2) : ℂ)
  have hval : (1 / (4 * Real.pi ^ 2) : ℂ) * (((4 * Real.pi ^ 2 * ∫ x in openCube, kerA lam x : ℝ) : ℂ)
      + 0 + ((4 * Real.pi ^ 2 * ∫ x in openCube, K x : ℝ) : ℂ) + 0
      + ((4 * Real.pi ^ 2 * ∫ x in openCube, kerD lam x : ℝ) : ℂ)
      + ((4 * Real.pi ^ 2 * (infraC lam * outerInt lam) : ℝ) : ℂ)) = (momentIIc lam : ℂ) := by
    have e1 : ∫ x in openCube, (kerR lam x + kerD lam x)
        = (∫ x in openCube, kerA lam x) + (∫ x in openCube, K x) + ∫ x in openCube, kerD lam x := by
      rw [integral_add (integrableOn_kerR lam) (integrableOn_kerD lam), integral_congr_ae hKe,
        integral_sub (integrableOn_kerR lam) (integrableOn_kerA lam)]
      ring
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [momentIIc, e1]
    push_cast
    field_simp
    ring
  refine (hsum.congr_value hval).congr_shell ?_
  filter_upwards [eventually_nearRest] with n hn
  filter_upwards [eventually_ge_atTop (max lam 1)] with L hL μ
  have hLl : lam ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := hl.trans_le hLl
  -- integrability of the six terms
  have iA := integrable_termA (γ := γ) hl hLl n μ
  have iN := integrable_termN (γ := γ) hl hLl μ
  have i1 := (hasMagneticPart_termPair h hl hl hn ha₁ measurable_coefE (by positivity) zero_le_two
    (fun p hp => abs_coefFirst_le lam hp) (fun p hp => abs_coefE_le hp)).1 μ
  have i2 := (hasMagneticPart_termPair h hl hL0 hn (a := fun p => -coefII p) (b := fun p => -coefE p)
    measurable_coefII.neg measurable_coefE.neg zero_le_two zero_le_two
    (fun p hp => by rw [abs_neg]; exact abs_coefII_le hp)
    (fun p hp => by rw [abs_neg]; exact abs_coefE_le hp)).1 μ
  have i3 := (hasMagneticPart_termPair h hl hL0 hn (a := fun p => L ^ 2 * coefD p) (b := fun _ => 0)
    (Ca := L ^ 2) (Cb := 0) (measurable_coefD.const_mul _) measurable_const (by positivity) le_rfl
    (fun p hp => by
      obtain ⟨d0, d1⟩ := coefD_bounds hp
      rw [abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_right (by positivity) d1)
    (fun p _ => by simp)).1 μ
  have iH := integrable_termH (γ := γ) hl hLl hn.1 μ
  have i12 := iA.add iN
  have i123 := i12.add i1
  have i1234 := i123.add i2
  have i12345 := i1234.add i3
  have iT : Integrable (fun x => termSum γ lam L n x μ) (volume.prod S) := i12345.add iH
  -- the two sides
  have eT : ∫ k : E4, ∫ p, termSum γ lam L n (k, p) μ ∂S
      = (∫ k : E4, ∫ p, termA γ lam L n (k, p) μ ∂S) + (∫ k : E4, ∫ p, termN γ lam L (k, p) μ ∂S)
        + (∫ k : E4, ∫ p, termPair γ (photon lam) lam n a₁ coefE (k, p) μ ∂S)
        + (∫ k : E4, ∫ p, termPair γ (photon L) lam n (fun p => -coefII p) (fun p => -coefE p)
            (k, p) μ ∂S)
        + (∫ k : E4, ∫ p, termPair γ (photon L) lam n (fun p => L ^ 2 * coefD p) (fun _ => 0)
            (k, p) μ ∂S)
        + ∫ k : E4, ∫ p, termH γ lam L n (k, p) μ ∂S := by
    rw [← integral_prod _ iT, ← integral_prod _ iA, ← integral_prod _ iN, ← integral_prod _ i1,
      ← integral_prod _ i2, ← integral_prod _ i3, ← integral_prod _ iH, ← integral_add' iA iN,
      ← integral_add' i12 i1, ← integral_add' i123 i2, ← integral_add' i1234 i3,
      ← integral_add' i12345 iH]
    rfl
  have hF := integrable_vertexIIc (γ := γ) hl hLl hn.1 μ
  have e1 : shellProj γ n * (∫ k : E4, photonReg lam L k • ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
      (u : ℂ) • ∑ ν, electronLine γ 1 (extMom n) k μ ν * bracket γ (-1) 1 lam (-k) 0 ν u v)
        * shellProj γ restVec
      = shellProj γ n * (∫ k : E4, ∫ p, termSum γ lam L n (k, p) μ ∂S) * shellProj γ restVec := by
    rw [← integral_const_mul_of_integrable hF,
      ← integral_mul_const_of_integrable (hF.const_mul _),
      ← integral_const_mul_of_integrable iT.integral_prod_left,
      ← integral_mul_const_of_integrable (iT.integral_prod_left.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : E4), iT.prod_right_ae] with k hk hi
    rw [shell_integrand_eq h hn.1 hl hk μ, ← integral_const_mul_of_integrable hi,
      ← integral_mul_const_of_integrable (hi.const_mul _)]
  rw [vertexIIc, mul_smul_comm, smul_mul_assoc, e1, eT, ← smul_mul_assoc, ← mul_smul_comm]
  rfl

/-- **The magnetic moment of diagram IIc** in units of `(α/π)²`. The photon mass is `λ` and `li3 1` is
`ζ(3)`. This is the value of Petermann. -/
theorem magneticMoment_IIc {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {γ : Fin 4 → A} (h : EuclideanGamma γ) :
    ∃ m : ℝ → ℝ, (∀ lam, 0 < lam → IsMagneticMoment γ (vertexIIc γ lam) (m lam : ℂ)) ∧
      Tendsto (fun lam => m lam + 1 / 2 * Real.log (lam ^ 2)) (𝓝[>] 0)
        (𝓝 (-67 / 24 + Real.pi ^ 2 / 18 + Real.pi ^ 2 / 3 * Real.log 2
          - 1 / 2 * (riemannZeta 3).re)) :=
  ⟨momentIIc, fun _ hl => isMagneticMoment_IIc h hl, by
    rw [← Real.li3_one]; exact tendsto_momentIIc⟩

/-- **The sum of the diagrams IIc and IId** is finite for a vanishing photon mass. -/
theorem magneticMoment_IIc_add_IId {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {γ : Fin 4 → A} (h : EuclideanGamma γ) :
    ∃ m : ℝ → ℝ, (∀ lam, 0 < lam →
        IsMagneticMoment γ (vertexIIc γ lam + vertexIId γ lam) (m lam : ℂ)) ∧
      Tendsto m (𝓝[>] 0)
        (𝓝 (-7 / 3 + Real.pi ^ 2 / 3 * Real.log 2 - 1 / 2 * (riemannZeta 3).re)) := by
  obtain ⟨m₁, h1, t1⟩ := magneticMoment_IIc h
  obtain ⟨m₂, h2, t2⟩ := magneticMoment_IId h
  refine ⟨fun lam => m₁ lam + m₂ lam, fun lam hl => ?_, ?_⟩
  · rw [ofReal_add]; exact (h1 lam hl).add (h2 lam hl)
  · refine ((t1.add t2).congr fun lam => by ring).trans (le_of_eq ?_)
    congr 1; ring

end KarplusKroll
