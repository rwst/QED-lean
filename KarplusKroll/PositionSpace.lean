/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.Scales
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Diagram IIc in position space

Karplus and Kroll write a diagram as an integral over the positions of its vertices, (7)–(10). The
factors are `-i/ħc` from (1) and `-ie` from (3), (4) for each of the five vertices, `1/2` from (5)
for each of the four electron propagators `S_F`, and `ħc/2` from (6) for each of the two photon
propagators `D_F`. The `1/4!` of (2) cancels against the permutations of the internal vertices. The
propagators are Fourier integrals with the factor `-2i/(2π)⁴`, see (11), the potential is
`A(x) = ∫ e^{ipx} A(p) d⁴p` as in (14), and the wave functions are as in (38).

Doing the position integrals turns the diagram into an integral over momenta, with a constant in
front. This file proves the value of the constant. Momenta and positions are real and
`px = 𝐩·𝐱 - p₀x₀`; the component with index `3` is the time component.

The Feynman propagators themselves are not integrable, and for them the position integrals are only
formal. The theorem holds for all functions in their place for which the Fourier inversion formula
applies, for instance for all Schwartz functions (`KarplusKroll.FourierPair.of_schwartz`). The
constant does not depend on these functions.

## Main statements

* `KarplusKroll.integral_fourierM`: Fourier inversion, the source of all factors `(2π)⁴`.
* `KarplusKroll.integral_chain`: the position integrals for an electron line with five vertices and
  two photon lines, which may connect the vertices in any way. It is also used for diagram IId.
* `KarplusKroll.positionIIc_eq`: diagram IIc is `eα²/(π²ħc)` times an integral over momenta.
* `KarplusKroll.positionIIcMirror_eq`: the same constant for the mirror image of IIc, in which the
  vertex next to the outgoing electron is corrected.
-/

public section

open Complex MeasureTheory Filter Topology
open scoped FourierTransform RealInnerProductSpace

namespace KarplusKroll

/-! ## The Minkowski product and the Fourier integrals -/

/-- The product `px = 𝐩·𝐱 - p₀x₀` of real vectors; the component with index `3` is time. -/
@[expose] def mink (p x : E4) : ℝ := p 0 * x 0 + p 1 * x 1 + p 2 * x 2 - p 3 * x 3

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The Fourier integral `∫ e^{-ipx} f(p) d⁴p`. -/
@[expose] noncomputable def fourierM (f : E4 → V) (x : E4) : V :=
  ∫ p, exp (-(I * mink p x)) • f p

/-- The Fourier integral `∫ e^{ipx} f(p) d⁴p`, the convention (14), (38a) for the potential and the
incoming electron. -/
@[expose] noncomputable def waveIn (f : E4 → V) (x : E4) : V :=
  ∫ p, exp (I * mink p x) • f p

/-- The conditions under which Fourier inversion holds at every point. -/
structure FourierPair (f : E4 → V) : Prop where
  continuous : Continuous f
  integrable : Integrable f
  integrable_fourierM : Integrable (fourierM f)

/-- Reflection of the time component. -/
private noncomputable def refl : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j =>
    if j = 3 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private lemma refl_apply (j : Fin 4) (x : E4) : refl x j = if j = 3 then - x j else x j := by
  simp only [refl, LinearIsometryEquiv.piLpCongrRight_apply]
  split_ifs <;> simp

private lemma mink_eq_inner (p x : E4) : mink p x = ⟪p, refl x⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, refl_apply, mink]
  simp; ring

private lemma fourierM_eq (f : E4 → V) (x : E4) :
    fourierM f x = 𝓕 f ((2 * Real.pi)⁻¹ • refl x) := by
  rw [fourierM, Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  beta_reduce
  congr 2
  rw [mink_eq_inner, inner_smul_right]
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast; field_simp

/-- Schwartz functions satisfy the conditions. -/
lemma FourierPair.of_schwartz (f : SchwartzMap E4 V) : FourierPair f where
  continuous := f.continuous
  integrable := f.integrable
  integrable_fourierM := by
    have h : Integrable fun y : E4 => 𝓕 (f : E4 → V) ((2 * Real.pi)⁻¹ • y) := by
      refine (integrable_comp_smul_iff volume _ (by positivity)).2 ?_
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).integrable
    exact ((refl.measurePreserving.integrable_comp_emb
      refl.toHomeomorph.measurableEmbedding).2 h).congr
        (ae_of_all _ fun x => (fourierM_eq (f : E4 → V) x).symm)

/-- Fourier inversion: `∫ e^{iqx} (∫ e^{-ipx} f(p) d⁴p) d⁴x = (2π)⁴ f(q)`. -/
theorem integral_fourierM [CompleteSpace V] {f : E4 → V} (h : FourierPair f) (q : E4) :
    ∫ x, exp (I * mink q x) • fourierM f x = ((2 * Real.pi) ^ 4 : ℂ) • f q := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hi : Integrable (𝓕 f) := by
    have h1 : Integrable fun x : E4 => 𝓕 f ((2 * Real.pi)⁻¹ • refl x) :=
      h.integrable_fourierM.congr (ae_of_all _ (fourierM_eq f))
    have h2 := (refl.measurePreserving.integrable_comp_emb
      refl.toHomeomorph.measurableEmbedding (g := fun y : E4 => 𝓕 f ((2 * Real.pi)⁻¹ • y))).1 h1
    exact (integrable_comp_smul_iff volume (𝓕 f) (inv_ne_zero hpi)).1 h2
  set g : E4 → V := fun z => exp (((2 * Real.pi * ⟪z, q⟫ : ℝ) : ℂ) * I) • 𝓕 f z
  have e : ∀ x : E4, exp (I * mink q x) • fourierM f x = g ((2 * Real.pi)⁻¹ • refl x) := fun x => by
    rw [fourierM_eq, mink_eq_inner]
    simp only [g]
    congr 2
    rw [inner_smul_left, real_inner_comm]
    have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp; field_simp
  rw [integral_congr_ae (ae_of_all _ e), refl.measurePreserving.integral_comp
    refl.toHomeomorph.measurableEmbedding (fun y : E4 => g ((2 * Real.pi)⁻¹ • y)),
    Measure.integral_comp_inv_smul]
  have hinv : ∫ z, g z = f q := by
    rw [← Real.fourierInv_eq', h.continuous.fourierInv_fourier_eq h.integrable hi]
  rw [hinv, finrank_euclideanSpace_fin, abs_of_pos (by positivity), ← Complex.coe_smul]
  push_cast; rfl

/-- The product is odd in the position. -/
lemma mink_neg (p x : E4) : mink p (-x) = -mink p x := by
  simp only [mink, PiLp.neg_apply]; ring

/-- The product is additive in the position. -/
lemma mink_add (p x y : E4) : mink p (x + y) = mink p x + mink p y := by
  simp only [mink, PiLp.add_apply]; ring

/-- The product of a momentum and a difference of positions. -/
lemma mink_sub (p x y : E4) : mink p (x - y) = mink p x - mink p y := by
  simp only [mink, PiLp.sub_apply]; ring

/-- The product of a difference of momenta and a position. -/
lemma sub_mink (p q x : E4) : mink (p - q) x = mink p x - mink q x := by
  simp only [mink, PiLp.sub_apply]; ring

private lemma mink_smul (p x : E4) (c : ℝ) : mink p (c • x) = c * mink p x := by
  simp only [mink, PiLp.smul_apply, smul_eq_mul]; ring

private lemma smul_mink (p x : E4) (c : ℝ) : mink (c • p) x = c * mink p x := by
  simp only [mink, PiLp.smul_apply, smul_eq_mul]; ring

/-- The two Fourier integrals differ by a reflection. -/
lemma waveIn_eq (f : E4 → V) (x : E4) : waveIn f x = fourierM f (-x) := by
  simp only [waveIn, fourierM, mink_neg, ofReal_neg, mul_neg, neg_neg]

/-- The inversion formula for the opposite sign of the exponents. -/
lemma integral_waveIn [CompleteSpace V] {f : E4 → V} (h : FourierPair f) (q : E4) :
    ∫ x, exp (-(I * mink q x)) • waveIn f x = ((2 * Real.pi) ^ 4 : ℂ) • f q := by
  rw [← integral_fourierM h q, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [waveIn_eq, neg_neg, mink_neg, ofReal_neg, mul_neg]

/-! ## Iterated integrals -/

/-- The volume of two copies of `ℝ⁴` is s-finite. -/
lemma sFinite_two : SFinite (volume : Measure (E4 × E4)) :=
  inferInstanceAs (SFinite ((volume : Measure E4).prod (volume : Measure E4)))

private lemma sFinite_four : SFinite (volume : Measure (E4 × E4 × E4 × E4)) :=
  have := sFinite_two
  have : SFinite (volume : Measure (E4 × E4 × E4)) :=
    inferInstanceAs (SFinite ((volume : Measure E4).prod (volume : Measure (E4 × E4))))
  inferInstanceAs (SFinite ((volume : Measure E4).prod (volume : Measure (E4 × E4 × E4))))

private lemma sFinite_five : SFinite (volume : Measure (E4 × E4 × E4 × E4 × E4)) :=
  have := sFinite_four
  inferInstanceAs (SFinite ((volume : Measure E4).prod (volume : Measure (E4 × E4 × E4 × E4))))

omit [NormedSpace ℂ V] in
private lemma integral_four [NormedSpace ℝ V] {f : E4 × E4 × E4 × E4 → V} (hf : Integrable f) :
    ∫ p, f p = ∫ a, ∫ b, ∫ c, ∫ d, f (a, b, c, d) := by
  rw [Measure.volume_eq_prod] at hf ⊢
  rw [integral_prod _ hf]
  refine integral_congr_ae (hf.prod_right_ae.mono fun a ha => ?_)
  beta_reduce
  rw [Measure.volume_eq_prod] at ha ⊢
  rw [integral_prod _ ha]
  refine integral_congr_ae (ha.prod_right_ae.mono fun b hb => ?_)
  beta_reduce
  rw [Measure.volume_eq_prod] at hb ⊢
  rw [integral_prod _ hb]

omit [NormedSpace ℂ V] in
private lemma integral_five [NormedSpace ℝ V] {f : E4 × E4 × E4 × E4 × E4 → V}
    (hf : Integrable f) : ∫ p, f p = ∫ a, ∫ b, ∫ c, ∫ d, ∫ e, f (a, b, c, d, e) := by
  rw [Measure.volume_eq_prod] at hf ⊢
  rw [integral_prod _ hf]
  exact integral_congr_ae (hf.prod_right_ae.mono fun a ha => integral_four ha)

/-! ## The chain of five vertices -/

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- A phase does not change integrability. -/
lemma integrable_phase {f : E4 → V} (hf : Integrable f) (c : E4 → ℝ)
    (hc : Continuous c) : Integrable fun p => exp (I * c p) • f p := by
  refine hf.norm.mono' ((by fun_prop : Continuous fun p => exp (I * c p)).aestronglyMeasurable.smul
    hf.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  rw [norm_smul, mul_comm I, norm_exp_ofReal_mul_I, one_mul]

/-- The product is continuous in the momentum. -/
lemma continuous_mink_left (x : E4) : Continuous fun p => mink p x := by
  unfold mink; fun_prop

private lemma continuous_mink_right (p : E4) : Continuous (mink p) := by
  unfold mink; fun_prop

/-- The difference of the positions at the two ends of a photon line. The photon passes over the
`j`-th electron line if `c j = 1`, and not if `c j = 0`. -/
@[expose] noncomputable def photonSpan (c : Fin 4 → ℝ) (y₁ y₂ y₃ y₄ : E4) : E4 :=
  c 0 • y₁ + c 1 • y₂ + c 2 • y₃ + c 3 • y₄

/-- The phase of the chain. The positions are `x₀` and the differences `y₁, …, y₄` along the
electron line, and `c₁`, `c₂` describe the two photon lines. -/
private noncomputable def phase (c₁ c₂ : Fin 4 → ℝ) (y : E4 × E4 × E4 × E4 × E4)
    (p : E4 × E4 × E4 × E4) : ℝ :=
  -mink p.1 (y.1 - y.2.1) + mink p.2.1 (y.1 + y.2.2.1 + y.2.2.2.1 + y.2.2.2.2)
    - mink p.2.2.1 (photonSpan c₁ y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)
    - mink p.2.2.2 (photonSpan c₂ y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)

/-- The integrand of the chain in positions and momenta. -/
private noncomputable def joint (c₁ c₂ : Fin 4 → ℝ) (a d₁ d₂ : E4 → ℂ) (φ' F₁ F₂ F₃ F₄ φ : E4 → A)
    (y : E4 × E4 × E4 × E4 × E4) (p : E4 × E4 × E4 × E4) : A :=
  (exp (I * phase c₁ c₂ y p) * (a y.1 * d₁ p.2.2.1 * d₂ p.2.2.2))
    • (φ' p.1 * F₁ y.2.1 * F₂ y.2.2.1 * F₃ y.2.2.2.1 * F₄ y.2.2.2.2 * φ p.2.1)

variable {c₁ c₂ : Fin 4 → ℝ} {a d₁ d₂ : E4 → ℂ} {φ' F₁ F₂ F₃ F₄ φ : E4 → A}

private lemma integrable_joint_chain (ha : Integrable a) (hd₁ : Integrable d₁)
    (hd₂ : Integrable d₂) (hφ' : Integrable φ') (h₁ : Integrable F₁) (h₂ : Integrable F₂)
    (h₃ : Integrable F₃) (h₄ : Integrable F₄) (hφ : Integrable φ) :
    Integrable (Function.uncurry (joint c₁ c₂ a d₁ d₂ φ' F₁ F₂ F₃ F₄ φ)) (volume.prod volume) := by
  have hY := ha.norm.mul_prod (h₁.norm.mul_prod (h₂.norm.mul_prod (h₃.norm.mul_prod h₄.norm)))
  have hP := hφ'.norm.mul_prod (hφ.norm.mul_prod (hd₁.norm.mul_prod hd₂.norm))
  refine (hY.mul_prod hP).mono' ?_ (ae_of_all _ fun z => ?_)
  · have c : Measurable fun z : (E4 × E4 × E4 × E4 × E4) × E4 × E4 × E4 × E4 =>
        exp (I * phase c₁ c₂ z.1 z.2) := by
      unfold phase photonSpan mink; fun_prop
    unfold joint Function.uncurry
    exact (c.aestronglyMeasurable.mul ((ha.1.comp_fst.comp_fst.mul
      hd₁.1.comp_fst.comp_snd.comp_snd.comp_snd).mul
      hd₂.1.comp_snd.comp_snd.comp_snd.comp_snd)).smul
      (((((hφ'.1.comp_fst.comp_snd.mul h₁.1.comp_fst.comp_snd.comp_fst).mul
        h₂.1.comp_fst.comp_snd.comp_snd.comp_fst).mul
        h₃.1.comp_fst.comp_snd.comp_snd.comp_snd.comp_fst).mul
        h₄.1.comp_snd.comp_snd.comp_snd.comp_snd.comp_fst).mul
        hφ.1.comp_fst.comp_snd.comp_snd)
  · obtain ⟨⟨x₀, y₁, y₂, y₃, y₄⟩, p₁, p₂, k, l⟩ := z
    simp only [Function.uncurry_apply_pair, joint]
    rw [norm_smul, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul]
    calc ‖a x₀‖ * ‖d₁ k‖ * ‖d₂ l‖ * ‖φ' p₁ * F₁ y₁ * F₂ y₂ * F₃ y₃ * F₄ y₄ * φ p₂‖
        ≤ ‖a x₀‖ * ‖d₁ k‖ * ‖d₂ l‖
          * (‖φ' p₁‖ * ‖F₁ y₁‖ * ‖F₂ y₂‖ * ‖F₃ y₃‖ * ‖F₄ y₄‖ * ‖φ p₂‖) := by
          gcongr
          refine (norm_mul_le _ _).trans ?_
          gcongr
          refine (norm_mul_le _ _).trans ?_
          gcongr
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact norm_mul₃_le
      _ = _ := by ring

variable [CompleteSpace A]

/-- The momentum integrals at fixed positions give back the functions of the positions. -/
private lemma integral_joint_momenta (hφ' : Integrable φ') (hφ : Integrable φ)
    (x₀ y₁ y₂ y₃ y₄ : E4) :
    ∫ p₁, ∫ p₂, ∫ k, ∫ l, joint c₁ c₂ a d₁ d₂ φ' F₁ F₂ F₃ F₄ φ (x₀, y₁, y₂, y₃, y₄) (p₁, p₂, k, l)
      = (a x₀ * fourierM d₁ (photonSpan c₁ y₁ y₂ y₃ y₄)
        * fourierM d₂ (photonSpan c₂ y₁ y₂ y₃ y₄))
        • (fourierM φ' (x₀ - y₁) * F₁ y₁ * F₂ y₂ * F₃ y₃ * F₄ y₄
          * waveIn φ (x₀ + y₂ + y₃ + y₄)) := by
  set M := F₁ y₁ * F₂ y₂ * F₃ y₃ * F₄ y₄
  have e : ∀ p₁ p₂ k l, joint c₁ c₂ a d₁ d₂ φ' F₁ F₂ F₃ F₄ φ (x₀, y₁, y₂, y₃, y₄) (p₁, p₂, k, l)
      = ((a x₀ * (exp (-(I * mink k (photonSpan c₁ y₁ y₂ y₃ y₄))) • d₁ k))
          * (exp (-(I * mink l (photonSpan c₂ y₁ y₂ y₃ y₄))) • d₂ l))
        • ((exp (-(I * mink p₁ (x₀ - y₁))) • φ' p₁)
          * (M * (exp (I * mink p₂ (x₀ + y₂ + y₃ + y₄)) • φ p₂))) := fun p₁ p₂ k l => by
    have he : exp (I * phase c₁ c₂ (x₀, y₁, y₂, y₃, y₄) (p₁, p₂, k, l))
        = exp (-(I * mink k (photonSpan c₁ y₁ y₂ y₃ y₄))) * exp (-(I * mink l (photonSpan c₂ y₁ y₂ y₃ y₄)))
          * (exp (-(I * mink p₁ (x₀ - y₁))) * exp (I * mink p₂ (x₀ + y₂ + y₃ + y₄))) := by
      rw [← exp_add, ← exp_add, ← exp_add, phase]; congr 1; push_cast; ring
    rw [joint, he]
    simp only [M, smul_mul_assoc, mul_smul_comm, smul_smul, smul_eq_mul, mul_assoc]
    congr 1; ring
  have i₁ : Integrable fun p₁ => exp (-(I * mink p₁ (x₀ - y₁))) • φ' p₁ := by
    simpa using integrable_phase hφ' (fun p => -mink p (x₀ - y₁)) (continuous_mink_left _).neg
  have i₂ : Integrable fun p₂ => exp (I * mink p₂ (x₀ + y₂ + y₃ + y₄)) • φ p₂ :=
    integrable_phase hφ _ (continuous_mink_left _)
  simp only [e, integral_smul_const, integral_const_mul, integral_mul_const]
  simp only [integral_smul, integral_const_mul_of_integrable i₂,
    integral_const_mul_of_integrable (i₂.const_mul M), integral_mul_const_of_integrable i₁]
  simp only [M, fourierM, waveIn, mul_assoc]

/-- The position integrals at fixed momenta, by Fourier inversion at each vertex. -/
private lemma integral_joint_positions {a : E4 → ℂ} {f₁ f₂ f₃ f₄ : E4 → A} (ha : FourierPair a)
    (h₁ : FourierPair f₁) (h₂ : FourierPair f₂) (h₃ : FourierPair f₃) (h₄ : FourierPair f₄)
    (p₁ p₂ k l : E4) :
    ∫ x₀, ∫ y₁, ∫ y₂, ∫ y₃, ∫ y₄, joint c₁ c₂ (waveIn a) d₁ d₂ φ' (fourierM f₁) (fourierM f₂)
        (fourierM f₃) (fourierM f₄) φ (x₀, y₁, y₂, y₃, y₄) (p₁, p₂, k, l)
      = (((2 * Real.pi) ^ 4) ^ 5 : ℂ) • ((a (p₁ - p₂) * d₁ k * d₂ l)
        • (φ' p₁ * f₁ (p₁ - c₁ 0 • k - c₂ 0 • l) * f₂ (p₂ - c₁ 1 • k - c₂ 1 • l)
          * f₃ (p₂ - c₁ 2 • k - c₂ 2 • l) * f₄ (p₂ - c₁ 3 • k - c₂ 3 • l) * φ p₂)) := by
  -- one function for each vertex
  have i : ∀ {f : E4 → A}, FourierPair f → ∀ q : E4,
      Integrable fun y => exp (I * mink q y) • fourierM f y := fun h q =>
    integrable_phase h.integrable_fourierM _ (continuous_mink_right q)
  obtain ⟨g₁, hg₁⟩ : ∃ g, g = fun y => exp (I * mink (p₁ - c₁ 0 • k - c₂ 0 • l) y)
      • fourierM f₁ y := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g, g = fun y => exp (I * mink (p₂ - c₁ 1 • k - c₂ 1 • l) y)
      • fourierM f₂ y := ⟨_, rfl⟩
  obtain ⟨g₃, hg₃⟩ : ∃ g, g = fun y => exp (I * mink (p₂ - c₁ 2 • k - c₂ 2 • l) y)
      • fourierM f₃ y := ⟨_, rfl⟩
  obtain ⟨g₄, hg₄⟩ : ∃ g, g = fun y => exp (I * mink (p₂ - c₁ 3 • k - c₂ 3 • l) y)
      • fourierM f₄ y := ⟨_, rfl⟩
  have i₁ : Integrable g₁ := hg₁ ▸ i h₁ _
  have i₂ : Integrable g₂ := hg₂ ▸ i h₂ _
  have i₃ : Integrable g₃ := hg₃ ▸ i h₃ _
  have i₄ : Integrable g₄ := hg₄ ▸ i h₄ _
  have e : ∀ x₀ y₁ y₂ y₃ y₄, joint c₁ c₂ (waveIn a) d₁ d₂ φ' (fourierM f₁) (fourierM f₂) (fourierM f₃)
        (fourierM f₄) φ (x₀, y₁, y₂, y₃, y₄) (p₁, p₂, k, l)
      = ((exp (-(I * mink (p₁ - p₂) x₀)) • waveIn a x₀) * (d₁ k * d₂ l))
        • ((φ' p₁ * g₁ y₁ * g₂ y₂ * g₃ y₃) * (g₄ y₄ * φ p₂)) := fun x₀ y₁ y₂ y₃ y₄ => by
    have he : exp (I * phase c₁ c₂ (x₀, y₁, y₂, y₃, y₄) (p₁, p₂, k, l))
        = exp (-(I * mink (p₁ - p₂) x₀)) * (exp (I * mink (p₁ - c₁ 0 • k - c₂ 0 • l) y₁)
          * (exp (I * mink (p₂ - c₁ 1 • k - c₂ 1 • l) y₂)
          * (exp (I * mink (p₂ - c₁ 2 • k - c₂ 2 • l) y₃)
          * exp (I * mink (p₂ - c₁ 3 • k - c₂ 3 • l) y₄)))) := by
      simp only [← exp_add, phase, photonSpan, mink_add, mink_sub, sub_mink, mink_smul, smul_mink]
      congr 1; push_cast; ring
    rw [joint, he, hg₁, hg₂, hg₃, hg₄]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_eq_mul, mul_assoc]
    congr 1; ring
  have step : ∀ {g : E4 → A}, Integrable g → ∀ (c : ℂ) (X Y : A),
      ∫ y, c • (X * (g y * Y)) = c • (X * ((∫ y, g y) * Y)) := fun hg c X Y => by
    rw [integral_smul, integral_const_mul_of_integrable (hg.mul_const Y),
      integral_mul_const_of_integrable hg]
  simp only [e, step i₄]
  simp only [mul_assoc (φ' p₁ * g₁ _ * g₂ _) (g₃ _), step i₃]
  simp only [mul_assoc (φ' p₁ * g₁ _) (g₂ _), step i₂]
  simp only [mul_assoc (φ' p₁) (g₁ _), step i₁]
  rw [integral_smul_const, integral_mul_const, integral_waveIn ha, hg₁, hg₂, hg₃, hg₄,
    integral_fourierM h₁, integral_fourierM h₂, integral_fourierM h₃, integral_fourierM h₄]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_eq_mul, mul_assoc]
  congr 1; ring

/-- The momenta of the four electron lines, for the momenta `p = (p₁, p₂, k, l)`. -/
@[expose] noncomputable def lineMomentum (c₁ c₂ : Fin 4 → ℝ) (p : E4 × E4 × E4 × E4)
    (j : Fin 4) : E4 :=
  (if j = 0 then p.1 else p.2.1) - c₁ j • p.2.2.1 - c₂ j • p.2.2.2

/-- The chain of five vertices `x₁, x₀, x₃, x₂, x₄`: the integral over the positions equals `(2π)²⁰`
times the integral over the momenta. The photon lines connect points with the distances `X₁`, `X₂`,
which are sums of distances along the electron line. -/
lemma integral_chain {a : E4 → ℂ} {f₁ f₂ f₃ f₄ : E4 → A} (ha : FourierPair a)
    (hd₁ : Integrable d₁) (hd₂ : Integrable d₂) (hφ' : Integrable φ') (hφ : Integrable φ)
    (h₁ : FourierPair f₁) (h₂ : FourierPair f₂) (h₃ : FourierPair f₃) (h₄ : FourierPair f₄)
    (hwa : Integrable (waveIn a)) {X₁ X₂ : E4 → E4 → E4 → E4 → E4}
    (hX₁ : ∀ x₀ y₁ y₂ y₃ y₄, X₁ (x₀ - y₁) (x₀ + y₂) (x₀ + y₂ + y₃) (x₀ + y₂ + y₃ + y₄)
      = photonSpan c₁ y₁ y₂ y₃ y₄)
    (hX₂ : ∀ x₀ y₁ y₂ y₃ y₄, X₂ (x₀ - y₁) (x₀ + y₂) (x₀ + y₂ + y₃) (x₀ + y₂ + y₃ + y₄)
      = photonSpan c₂ y₁ y₂ y₃ y₄) :
    ∫ x₀, ∫ x₁, ∫ x₃, ∫ x₂, ∫ x₄,
        (waveIn a x₀ * fourierM d₁ (X₁ x₁ x₃ x₂ x₄) * fourierM d₂ (X₂ x₁ x₃ x₂ x₄))
        • (fourierM φ' x₁ * fourierM f₁ (x₀ - x₁) * fourierM f₂ (x₃ - x₀) * fourierM f₃ (x₂ - x₃)
          * fourierM f₄ (x₄ - x₂) * waveIn φ x₄)
      = (((2 * Real.pi) ^ 4) ^ 5 : ℂ) • ∫ p : E4 × E4 × E4 × E4,
        (a (p.1 - p.2.1) * d₁ p.2.2.1 * d₂ p.2.2.2) • (φ' p.1 * f₁ (lineMomentum c₁ c₂ p 0)
          * f₂ (lineMomentum c₁ c₂ p 1) * f₃ (lineMomentum c₁ c₂ p 2) * f₄ (lineMomentum c₁ c₂ p 3)
          * φ p.2.1) := by
  have := sFinite_four
  have := sFinite_five
  have hJ := integrable_joint_chain (c₁ := c₁) (c₂ := c₂) hwa hd₁ hd₂ hφ' h₁.integrable_fourierM h₂.integrable_fourierM
    h₃.integrable_fourierM h₄.integrable_fourierM hφ
  set J := joint c₁ c₂ (waveIn a) d₁ d₂ φ' (fourierM f₁) (fourierM f₂) (fourierM f₃) (fourierM f₄) φ
  have hswap := integral_integral_swap hJ
  -- the momentum side
  have hR : ∫ p, ∫ y, J y p = (((2 * Real.pi) ^ 4) ^ 5 : ℂ) • ∫ p : E4 × E4 × E4 × E4,
        (a (p.1 - p.2.1) * d₁ p.2.2.1 * d₂ p.2.2.2) • (φ' p.1 * f₁ (lineMomentum c₁ c₂ p 0)
          * f₂ (lineMomentum c₁ c₂ p 1) * f₃ (lineMomentum c₁ c₂ p 2) * f₄ (lineMomentum c₁ c₂ p 3)
          * φ p.2.1) := by
    rw [← integral_smul]
    refine integral_congr_ae (hJ.prod_left_ae.mono fun p hp => ?_)
    beta_reduce
    rw [integral_five (f := fun y => J y p) hp]
    exact integral_joint_positions ha h₁ h₂ h₃ h₄ _ _ _ _
  -- the position side
  have hL : ∫ y, ∫ p, J y p = ∫ x₀, ∫ y₁, ∫ y₂, ∫ y₃, ∫ y₄,
      (waveIn a x₀ * fourierM d₁ (photonSpan c₁ y₁ y₂ y₃ y₄)
        * fourierM d₂ (photonSpan c₂ y₁ y₂ y₃ y₄))
        • (fourierM φ' (x₀ - y₁) * fourierM f₁ y₁ * fourierM f₂ y₂ * fourierM f₃ y₃
          * fourierM f₄ y₄ * waveIn φ (x₀ + y₂ + y₃ + y₄)) := by
    have hG := hJ.integral_prod_left
    have hG' : ∀ᵐ y, ∫ p, J y p = (waveIn a y.1
        * fourierM d₁ (photonSpan c₁ y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)
        * fourierM d₂ (photonSpan c₂ y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)) • (fourierM φ' (y.1 - y.2.1) * fourierM f₁ y.2.1
          * fourierM f₂ y.2.2.1 * fourierM f₃ y.2.2.2.1 * fourierM f₄ y.2.2.2.2
          * waveIn φ (y.1 + y.2.2.1 + y.2.2.2.1 + y.2.2.2.2)) :=
      hJ.prod_right_ae.mono fun y hy => by
        rw [integral_four (f := J y) hy]
        exact integral_joint_momenta hφ' hφ _ _ _ _ _
    rw [integral_congr_ae hG', integral_five (hG.congr hG')]
  rw [← hR, ← hswap, hL]
  refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
  beta_reduce
  -- pass to differences of positions, one variable at a time
  rw [← integral_sub_left_eq_self _ volume x₀]
  refine integral_congr_ae (ae_of_all _ fun y₁ => ?_)
  beta_reduce
  rw [← integral_add_left_eq_self _ x₀]
  refine integral_congr_ae (ae_of_all _ fun y₂ => ?_)
  beta_reduce
  rw [← integral_add_left_eq_self _ (x₀ + y₂)]
  refine integral_congr_ae (ae_of_all _ fun y₃ => ?_)
  beta_reduce
  rw [← integral_add_left_eq_self _ (x₀ + y₂ + y₃)]
  refine integral_congr_ae (ae_of_all _ fun y₄ => ?_)
  beta_reduce
  rw [hX₁, hX₂]
  congr 3 <;> congr 1 <;> abel_nf

/-! ## The diagram -/

/-- The fine-structure constant `α = e²/4πħc`. -/
@[expose] noncomputable def fineStructure (e hc : ℝ) : ℝ := e ^ 2 / (4 * Real.pi * hc)

/-- The propagators `S_F` and `D_F` of (11) as functions of the position: `-2i/(2π)⁴` times the
Fourier integral of the propagator `f` in momentum space. -/
@[expose] noncomputable def positionProp (f : E4 → V) (x : E4) : V :=
  (-(2 * I) / (2 * Real.pi) ^ 4 : ℂ) • fourierM f x

/-- The factors of a diagram with five vertices, four electron lines and two photon lines: `-i/ħc`
from (1) and `-ie` from (3), (4) for each vertex, `1/2` from (5) for each electron line, `ħc/2` from
(6) for each photon line. -/
@[expose] noncomputable def ruleFactor (e hc : ℝ) : ℂ :=
  (-I / hc) ^ 5 * (-I * e) ^ 5 * (1 / 2) ^ 4 * (hc / 2) ^ 2

/-- The product of the factors is `-(e/ħc) α²π²/4`, the prefactor of (7) and (37). -/
lemma ruleFactor_eq {e hc : ℝ} (hhc : hc ≠ 0) :
    ruleFactor e hc = -(e / hc) * (fineStructure e hc ^ 2 * Real.pi ^ 2 / 4) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hh : (hc : ℂ) ≠ 0 := ofReal_ne_zero.2 hhc
  have h10 : I ^ 10 = -1 := by rw [show 10 = 4 * 2 + 2 from rfl, pow_add, pow_mul, I_pow_four]; simp
  rw [ruleFactor, fineStructure]
  push_cast
  field_simp
  ring_nf
  simp only [h10]
  ring

/-- The constant in front of every diagram with five vertices and two photon lines, after the
position integrals: the factors of the rules, `-2i/(2π)⁴` from (11) for each of the six lines, and
`(2π)⁴` for each vertex. -/
lemma ruleFactor_mul {e hc : ℝ} (hhc : hc ≠ 0) :
    ruleFactor e hc * ((-(2 * I) / (2 * Real.pi) ^ 4 : ℂ) ^ 6 * ((2 * Real.pi) ^ 4) ^ 5)
      = (e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hh : (hc : ℂ) ≠ 0 := ofReal_ne_zero.2 hhc
  rw [ruleFactor, fineStructure]
  push_cast
  field_simp
  ring_nf
  simp only [show I ^ 16 = 1 by rw [show 16 = 4 * 4 from rfl, pow_mul, I_pow_four, one_pow]]
  ring

/-- Diagram IIc in position space: (36c) for one of the two graphs, with (26) inserted. The outer
photon `d₁` connects `x₁` and `x₂`, the inner photon `d₂` connects `x₃` and `x₄`, and the potential
acts at `x₀`. The functions `s`, `d₁`, `d₂` are the propagators in momentum space, `a` is the
component `μ` of the potential, `ψ'` and `ψ` are the wave functions. -/
@[expose] noncomputable def positionIIc (e hc : ℝ) (γ : Fin 4 → A) (s : E4 → A) (d₁ d₂ a : E4 → ℂ)
    (ψ' ψ : E4 → A) (μ : Fin 4) : A :=
  ruleFactor e hc • ∑ ν, ∑ ρ, ∫ x₀, ∫ x₁, ∫ x₃, ∫ x₂, ∫ x₄,
    (waveIn a x₀ * positionProp d₁ (x₂ - x₁) * positionProp d₂ (x₄ - x₃))
      • (fourierM ψ' x₁ * γ ν * positionProp s (x₀ - x₁) * γ μ * positionProp s (x₃ - x₀)
        * (γ ρ * positionProp s (x₂ - x₃) * γ ν * positionProp s (x₄ - x₂) * γ ρ)
        * waveIn ψ x₄)

omit [CompleteSpace A] in
/-- Constant factors can be taken out of the Fourier integral. -/
lemma fourierM_mul_mul {s : E4 → A} (hs : Integrable s) (U W : A) (x : E4) :
    fourierM (fun p => U * s p * W) x = U * fourierM s x * W := by
  have hi : Integrable fun p => exp (-(I * mink p x)) • s p := by
    simpa using integrable_phase hs (fun p => -mink p x) (continuous_mink_left _).neg
  rw [fourierM, fourierM, ← integral_const_mul_of_integrable hi,
    ← integral_mul_const_of_integrable (hi.const_mul U)]
  simp only [mul_smul_comm, smul_mul_assoc]

omit [CompleteSpace A] in
/-- A constant factor on the right can be taken out of the Fourier integral. -/
lemma fourierM_mul {s : E4 → A} (hs : Integrable s) (W : A) (x : E4) :
    fourierM (fun p => s p * W) x = fourierM s x * W := by
  simpa using fourierM_mul_mul hs 1 W x

omit [CompleteSpace A] in
/-- Constant factors do not change the conditions for Fourier inversion. -/
lemma FourierPair.mul_mul {s : E4 → A} (hs : FourierPair s) (U W : A) :
    FourierPair fun p => U * s p * W where
  continuous := (continuous_const.mul hs.continuous).mul continuous_const
  integrable := (hs.integrable.const_mul U).mul_const W
  integrable_fourierM := ((hs.integrable_fourierM.const_mul U).mul_const W).congr
    (ae_of_all _ fun x => (fourierM_mul_mul hs.integrable U W x).symm)

/-- **The constant in front of diagram IIc.** The position integrals turn diagram IIc into
`eα²/(π²ħc)` times an integral over the momenta `p₁, p₂` of the electron, `k` of the outer photon
and `l` of the inner photon. -/
theorem positionIIc_eq {e hc : ℝ} (hhc : hc ≠ 0) (γ : Fin 4 → A) {s : E4 → A} {d₁ d₂ a : E4 → ℂ}
    {ψ' ψ : E4 → A} (hs : FourierPair s) (hd₁ : Integrable d₁) (hd₂ : Integrable d₂)
    (ha : FourierPair a) (hψ' : Integrable ψ') (hψ : Integrable ψ) (μ : Fin 4) :
    positionIIc e hc γ s d₁ d₂ a ψ' ψ μ
      = (e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ) • ∑ ν, ∑ ρ,
        ∫ p : E4 × E4 × E4 × E4, (a (p.1 - p.2.1) * d₁ p.2.2.1 * d₂ p.2.2.2)
          • (ψ' p.1 * γ ν * s (p.1 - p.2.2.1) * γ μ * s (p.2.1 - p.2.2.1)
            * (γ ρ * s (p.2.1 - p.2.2.1 - p.2.2.2) * γ ν * s (p.2.1 - p.2.2.2) * γ ρ)
            * ψ p.2.1) := by
  have hwa : Integrable (waveIn a) :=
    ha.integrable_fourierM.comp_neg.congr (ae_of_all _ fun x => (waveIn_eq a x).symm)
  set c : ℂ := -(2 * I) / (2 * Real.pi) ^ 4 with hc'
  have key : ∀ ν ρ, ∫ x₀, ∫ x₁, ∫ x₃, ∫ x₂, ∫ x₄,
      (waveIn a x₀ * positionProp d₁ (x₂ - x₁) * positionProp d₂ (x₄ - x₃))
        • (fourierM ψ' x₁ * γ ν * positionProp s (x₀ - x₁) * γ μ * positionProp s (x₃ - x₀)
          * (γ ρ * positionProp s (x₂ - x₃) * γ ν * positionProp s (x₄ - x₂) * γ ρ)
          * waveIn ψ x₄)
      = (c ^ 6 * ((2 * Real.pi) ^ 4) ^ 5) • ∫ p : E4 × E4 × E4 × E4,
        (a (p.1 - p.2.1) * d₁ p.2.2.1 * d₂ p.2.2.2)
          • (ψ' p.1 * γ ν * s (p.1 - p.2.2.1) * γ μ * s (p.2.1 - p.2.2.1)
            * (γ ρ * s (p.2.1 - p.2.2.1 - p.2.2.2) * γ ν * s (p.2.1 - p.2.2.2) * γ ρ)
            * ψ p.2.1) := fun ν ρ => by
    have h := integral_chain (c₁ := ![1, 1, 1, 0]) (c₂ := ![0, 0, 1, 1]) (φ' := ψ') (φ := ψ) ha hd₁
      hd₂ hψ' hψ (hs.mul_mul (γ ν) (γ μ)) (hs.mul_mul 1 (γ ρ)) (hs.mul_mul 1 (γ ν))
      (hs.mul_mul 1 (γ ρ)) hwa (X₁ := fun x₁ _ x₂ _ => x₂ - x₁) (X₂ := fun _ x₃ _ x₄ => x₄ - x₃)
      (fun _ _ _ _ _ => by simp [photonSpan]; abel) (fun _ _ _ _ _ => by simp [photonSpan]; abel)
    simp only [fourierM_mul_mul hs.integrable, one_mul, fourierM_mul hs.integrable, lineMomentum,
      Matrix.cons_val, Fin.isValue, Fin.reduceEq, ite_true, ite_false, one_smul, zero_smul,
      sub_zero] at h
    simp only [mul_assoc] at h ⊢
    rw [mul_smul, ← h]
    simp only [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun x₀ => integral_congr_ae (ae_of_all _ fun x₁ =>
      integral_congr_ae (ae_of_all _ fun x₃ => integral_congr_ae (ae_of_all _ fun x₂ =>
      integral_congr_ae (ae_of_all _ fun x₄ => ?_)))))
    simp only [positionProp, ← hc', smul_mul_assoc, mul_smul_comm, smul_smul, smul_eq_mul]
    congr 1; ring
  simp only [positionIIc, key, ← Finset.smul_sum, smul_smul]
  rw [hc', ruleFactor_mul hhc]

/-! ## The mirror image -/

/-- The mirror image of diagram IIc in position space: the vertex `x₂` with the inner photon lies
next to the outgoing electron. -/
@[expose] noncomputable def positionIIcMirror (e hc : ℝ) (γ : Fin 4 → A) (s : E4 → A)
    (d₁ d₂ a : E4 → ℂ) (ψ' ψ : E4 → A) (μ : Fin 4) : A :=
  ruleFactor e hc • ∑ ν, ∑ ρ, ∫ x₀, ∫ x₁, ∫ x₃, ∫ x₂, ∫ x₄,
    (waveIn a x₀ * positionProp d₁ (x₁ - x₂) * positionProp d₂ (x₃ - x₄))
      • (fourierM ψ' x₄ * (γ ρ * positionProp s (x₂ - x₄) * γ ν * positionProp s (x₃ - x₂) * γ ρ)
        * positionProp s (x₀ - x₃) * γ μ * positionProp s (x₁ - x₀) * γ ν * waveIn ψ x₁)

section Mirror

open MulOpposite

omit [CompleteSpace A] in
/-- The integral commutes with the passage to the opposite algebra. -/
lemma integral_op {X : Type*} [MeasurableSpace X] {m : Measure X} (f : X → A) :
    ∫ x, op (f x) ∂m = op (∫ x, f x ∂m) :=
  (opContinuousLinearEquiv ℂ : A ≃L[ℂ] Aᵐᵒᵖ).integral_comp_comm f

omit [CompleteSpace A] in
/-- The Fourier integral in the opposite algebra. -/
lemma fourierM_op (f : E4 → A) (x : E4) :
    fourierM (fun p => op (f p)) x = op (fourierM f x) := by
  simp only [fourierM, ← op_smul, integral_op]

omit [CompleteSpace A] in
/-- The propagator in the opposite algebra. -/
lemma positionProp_op (f : E4 → A) (x : E4) :
    positionProp (fun p => op (f p)) x = op (positionProp f x) := by
  simp only [positionProp, fourierM_op, op_smul]

omit [CompleteSpace A] in
/-- The conditions for Fourier inversion in the opposite algebra. -/
lemma FourierPair.op {f : E4 → A} (h : FourierPair f) :
    FourierPair fun p => op (f p) where
  continuous := continuous_op.comp h.continuous
  integrable := (opContinuousLinearEquiv ℂ : A ≃L[ℂ] Aᵐᵒᵖ).integrable_comp_iff.2 h.integrable
  integrable_fourierM := ((opContinuousLinearEquiv ℂ : A ≃L[ℂ] Aᵐᵒᵖ).integrable_comp_iff.2
    h.integrable_fourierM).congr (ae_of_all _ fun x => (fourierM_op f x).symm)

/-- Reflection of the momenta reflects the positions. -/
lemma fourierM_comp_neg (f : E4 → V) (x : E4) :
    fourierM (fun p => f (-p)) x = fourierM f (-x) := by
  rw [fourierM, fourierM, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have : mink (-p) x = mink p (-x) := by simp only [mink, PiLp.neg_apply]; ring
  simp only [neg_neg, this]

/-- The conditions for Fourier inversion are invariant under reflection. -/
lemma FourierPair.comp_neg {f : E4 → V} (h : FourierPair f) :
    FourierPair fun p => f (-p) where
  continuous := h.continuous.comp continuous_neg
  integrable := h.integrable.comp_neg
  integrable_fourierM := h.integrable_fourierM.comp_neg.congr
    (ae_of_all _ fun x => (fourierM_comp_neg f x).symm)

omit [CompleteSpace A] in
/-- Read backwards, with all positions reflected, the mirror image is diagram IIc. -/
private lemma op_positionIIcMirror (e hc : ℝ) (γ : Fin 4 → A) (s : E4 → A) (d₁ d₂ a : E4 → ℂ)
    (ψ' ψ : E4 → A) (μ : Fin 4) :
    op (positionIIcMirror e hc γ s d₁ d₂ a ψ' ψ μ)
      = positionIIc e hc (fun ν => op (γ ν)) (fun p => op (s p)) d₁ d₂ (fun p => a (-p))
        (fun p => op (ψ p)) (fun p => op (ψ' p)) μ := by
  simp only [positionIIcMirror, positionIIc, op_smul, Finset.op_sum, ← integral_op]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => ?_
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
  beta_reduce
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
  beta_reduce
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x₃ => ?_)
  beta_reduce
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x₂ => ?_)
  beta_reduce
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x₄ => ?_)
  simp only [waveIn_eq, fourierM_op, positionProp_op, fourierM_comp_neg, neg_neg,
    show ∀ x y : E4, -x - -y = y - x from fun x y => by abel, op_mul, mul_assoc]

omit [NormedSpace ℂ V] in
/-- The momenta `p₁` and `p₂` of the electron may be exchanged under the integral. -/
lemma integral_swapElectrons [NormedSpace ℝ V] (f : E4 × E4 × E4 × E4 → V) :
    ∫ p : E4 × E4 × E4 × E4, f (p.2.1, p.1, p.2.2) = ∫ p, f p := by
  have := sFinite_two
  let T : E4 × E4 × E4 × E4 ≃ᵐ E4 × E4 × E4 × E4 :=
    (MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _))).trans
      MeasurableEquiv.prodAssoc
  have hT : MeasurePreserving T := by
    have h1 := (measurePreserving_prodAssoc (volume : Measure E4) (volume : Measure E4)
      (volume : Measure (E4 × E4)))
    have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure E4))
      (ν := (volume : Measure E4))).prod (MeasurePreserving.id (volume : Measure (E4 × E4)))
    exact (h1.comp h2).comp (h1.symm _)
  exact hT.integral_comp T.measurableEmbedding f

/-- The constant in front of the mirror image of diagram IIc is the same. -/
theorem positionIIcMirror_eq {e hc : ℝ} (hhc : hc ≠ 0) (γ : Fin 4 → A) {s : E4 → A}
    {d₁ d₂ a : E4 → ℂ} {ψ' ψ : E4 → A} (hs : FourierPair s) (hd₁ : Integrable d₁)
    (hd₂ : Integrable d₂) (ha : FourierPair a) (hψ' : Integrable ψ') (hψ : Integrable ψ)
    (μ : Fin 4) :
    positionIIcMirror e hc γ s d₁ d₂ a ψ' ψ μ
      = (e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ) • ∑ ν, ∑ ρ,
        ∫ p : E4 × E4 × E4 × E4, (a (p.1 - p.2.1) * d₁ p.2.2.1 * d₂ p.2.2.2)
          • (ψ' p.1 * (γ ρ * s (p.1 - p.2.2.2) * γ ν * s (p.1 - p.2.2.1 - p.2.2.2) * γ ρ)
            * s (p.1 - p.2.2.1) * γ μ * s (p.2.1 - p.2.2.1) * γ ν * ψ p.2.1) := by
  have opi : ∀ {f : E4 → A}, Integrable f → Integrable fun p => op (f p) := fun h =>
    (opContinuousLinearEquiv ℂ : A ≃L[ℂ] Aᵐᵒᵖ).integrable_comp_iff.2 h
  apply op_injective
  rw [op_positionIIcMirror, positionIIc_eq hhc _ hs.op hd₁ hd₂ ha.comp_neg (opi hψ) (opi hψ')]
  simp only [op_smul, Finset.op_sum, ← integral_op]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => ?_
  rw [← integral_swapElectrons]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  obtain ⟨p₁, p₂, k, l⟩ := p
  change (a (-(p₂ - p₁)) * d₁ k * d₂ l) • _ = _
  rw [neg_sub]
  congr 1
  simp only [op_mul, mul_assoc]

end Mirror

end KarplusKroll
