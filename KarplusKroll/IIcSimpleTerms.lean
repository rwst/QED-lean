/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.IIcDenominator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Diagram IIc: the terms in which an electron propagator is cancelled

## Main statements

* `KarplusKroll.isMagneticMoment_termA`: the term without the propagator of the incoming electron.
* `KarplusKroll.isMagneticMoment_termN`: the term without the propagator of the outgoing electron has no
  magnetic moment.
* `KarplusKroll.isMagneticMoment_termH`: the renormalization term.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {n : E4} {lam L : ℝ}

/-- The numerators of the electrons after the loop momentum is shifted. -/
lemma electronNum_outerN (m : E4) (ρ U w : ℝ) :
    electronNum γ 1 (extMom m - fun i => I * outerN n (ρ • restVec) U w i)
      = -slashR γ m + ((U * w : ℝ) : ℂ) • slashR γ n
        + ((U * (1 - w) * ρ : ℝ) : ℂ) • slashR γ restVec - 1 := by
  have e : outerN n (ρ • restVec) U w = (U * w) • n + (U * (1 - w) * ρ) • restVec := by
    rw [outerN, smul_smul]
  rw [e]; exact electronNum_shifted m n restVec _ _

/-! ## The term without the incoming electron -/

/-- The magnetic part of `numA`. -/
private noncomputable def magA (p q : ℝ × ℝ) : ℝ :=
  (1 - p.1) * (-2 * (1 - (q.1 * q.2 + q.1 * (1 - q.2) * rhoC p))
    - (1 - p.1) * (2 * (q.1 * q.2 + q.1 * (1 - q.2) * rhoC p)
      * (1 - (q.1 * q.2 + q.1 * (1 - q.2) * rhoC p)))
    + 2 * (1 - p.1 * p.2) * (q.1 * q.2))

private lemma hasMagneticPart_numA (h : EuclideanGamma γ) (hn : ‖n‖ = 1) (p q : ℝ × ℝ) :
    HasMagneticPart γ n (fun μ => (numA γ n p μ).eval
      fun i => I * outerN n (rhoC p • restVec) q.1 q.2 i) (magA p q : ℂ) := by
  have h1 := magnetic_one h (n := n) ((q.1 * q.2 : ℝ) : ℂ) ((q.1 * (1 - q.2) * rhoC p : ℝ) : ℂ)
  have h2 := magnetic_two h hn ((q.1 * q.2 : ℝ) : ℂ) ((q.1 * (1 - q.2) * rhoC p : ℝ) : ℂ)
  have h3 := magnetic_slash_one h hn ((q.1 * q.2 : ℝ) : ℂ) ((q.1 * (1 - q.2) * rhoC p : ℝ) : ℂ)
  have hs := ((h1.smul (1 - p.1)).add (h2.smul (-(1 - p.1) ^ 2))).add
    (h3.smul (-2 * (1 - p.1) * (1 - p.1 * p.2)))
  convert hs using 1
  · funext μ
    rw [eval_numA, electronNum_outerN, electronNum_outerN]
    simp only [map_sub, map_smul, Pi.add_apply, Pi.smul_apply]
    module
  · rw [magA]; push_cast; ring

private lemma trace_numA (h : EuclideanGamma γ) (n : E4) (p : ℝ × ℝ) :
    HasMagneticPart γ n (fun μ => (numA γ n p μ).trace) 0 := by
  have h1 := magnetic_trace h n (-(1 - p.1) ^ 2)
  convert h1 using 1
  funext μ
  rw [numA, QuadPoly.trace_plus]
  simp [QuadPoly.trace, QuadPoly.bil]

private lemma continuous_numA (n : E4) (p : ℝ × ℝ) (μ : Fin 4) :
    Continuous fun k : E4 => (numA γ n p μ).eval fun i => (k i : ℂ) :=
  (QuadPoly.continuous_eval _).comp (by fun_prop)

/-- Bounds for the numerators. -/
lemma exists_norm_forms_le (γ : Fin 4 → A) (n : E4) (μ : Fin 4) : ∃ C, 0 ≤ C ∧ ∀ k : E4,
    ‖vertexForm γ μ (electronNum γ 1 (extMom n - fun i => (k i : ℂ))) 1‖ ≤ C * (1 + ‖k‖ ^ 2) ∧
    ‖vertexForm γ μ (electronNum γ 1 (extMom n - fun i => (k i : ℂ)))
      (electronNum γ 1 (extMom restVec - fun i => (k i : ℂ)))‖ ≤ C * (1 + ‖k‖ ^ 2) ∧
    ‖slashForm γ μ (electronNum γ 1 (extMom n - fun i => (k i : ℂ))) 1‖ ≤ C * (1 + ‖k‖ ^ 2) ∧
    ‖slashForm γ μ (electronNum γ 1 (extMom n - fun i => (k i : ℂ)))
      (electronNum γ 1 (extMom restVec - fun i => (k i : ℂ)))‖ ≤ C * (1 + ‖k‖ ^ 2) := by
  have key : ∀ B : A →ₗ[ℂ] A →ₗ[ℂ] A, (∃ C, ∀ k : E4, ‖B (electronNum γ 1 (extMom n - fun i =>
      (k i : ℂ))) 1‖ ≤ C * (1 + ‖k‖ ^ 2)) ∧ ∃ C, ∀ k : E4, ‖B (electronNum γ 1 (extMom n - fun i =>
      (k i : ℂ))) (electronNum γ 1 (extMom restVec - fun i => (k i : ℂ)))‖ ≤ C * (1 + ‖k‖ ^ 2) :=
    fun B => by
      obtain ⟨C₁, hC₁⟩ := (QuadPoly.bil B (-slashR γ n - 1) (fun i => (-I) • γ i)
        1 (fun _ => 0)).exists_norm_eval_le
      obtain ⟨C₂, hC₂⟩ := (QuadPoly.bil B (-slashR γ n - 1) (fun i => (-I) • γ i)
        (-slashR γ restVec - 1) (fun i => (-I) • γ i)).exists_norm_eval_le
      simp only [QuadPoly.eval_bil, ← electronNum_extMom_sub, smul_zero, Finset.sum_const_zero,
        add_zero] at hC₁ hC₂
      exact ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
  obtain ⟨⟨C₁, h1⟩, ⟨C₂, h2⟩⟩ := key (vertexForm γ μ)
  obtain ⟨⟨C₃, h3⟩, ⟨C₄, h4⟩⟩ := key (slashForm γ μ)
  refine ⟨max 0 (max (max C₁ C₂) (max C₃ C₄)), le_max_left _ _, fun k => ⟨(h1 k).trans ?_,
    (h2 k).trans ?_, (h3 k).trans ?_, (h4 k).trans ?_⟩⟩ <;> gcongr <;> simp

private lemma exists_numA_le (γ : Fin 4 → A) (n : E4) (μ : Fin 4) : ∃ C, 0 ≤ C ∧ ∀ p ∈ openSq,
    ∀ k : E4, ‖(numA γ n p μ).eval fun i => (k i : ℂ)‖ ≤ C * (1 + ‖k‖ ^ 2) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_forms_le γ n μ
  refine ⟨4 * C, by positivity, fun p hp k => ?_⟩
  obtain ⟨b1, b2, b3, -⟩ := hb k
  obtain ⟨h1, -, -, h4⟩ := one_sub_mul_bounds hp.1 hp.2
  have hu1 : 0 < 1 - p.1 := by linarith [hp.1.2]
  have hu2 : 1 - p.1 ≤ 1 := by linarith [hp.1.1]
  have e : (numA γ n p μ).eval (fun i => (k i : ℂ))
      = ((1 - p.1 : ℝ) : ℂ) • vertexForm γ μ (electronNum γ 1 (extMom n - fun i => (k i : ℂ))) 1
        + ((-(1 - p.1) ^ 2 : ℝ) : ℂ) • vertexForm γ μ (electronNum γ 1 (extMom n - fun i => (k i : ℂ)))
          (electronNum γ 1 (extMom restVec - fun i => (k i : ℂ)))
        + ((-2 * (1 - p.1) * (1 - p.1 * p.2) : ℝ) : ℂ)
          • slashForm γ μ (electronNum γ 1 (extMom n - fun i => (k i : ℂ))) 1 := by
    rw [eval_numA]; simp only [map_sub, map_smul]; push_cast; module
  have a1 : ‖((1 - p.1 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hu1.le]; exact hu2
  have a2 : ‖((-(1 - p.1) ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ hu1.le hu2
  have a3 : ‖((-2 * (1 - p.1) * (1 - p.1 * p.2) : ℝ) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, neg_mul, neg_mul, norm_neg, Real.norm_of_nonneg (by positivity)]
    nlinarith [mul_le_mul hu2 h4 h1.le zero_le_one]
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_smul, norm_smul, norm_smul]
  calc _ ≤ 1 * (C * (1 + ‖k‖ ^ 2)) + 1 * (C * (1 + ‖k‖ ^ 2)) + 2 * (C * (1 + ‖k‖ ^ 2)) := by gcongr
    _ = _ := by ring

private lemma sm_numA (n : E4) (μ : Fin 4) : StronglyMeasurable fun x : E4 × ℝ × ℝ =>
    (numA γ n x.2 μ).eval fun i => (x.1 i : ℂ) := by
  have h1 : Continuous fun x : E4 × ℝ × ℝ => electronNum γ 1 (extMom n - fun i => (x.1 i : ℂ)) :=
    (continuous_electronNum n).comp continuous_fst
  have h2 : Continuous fun x : E4 × ℝ × ℝ => electronNum γ 1 (extMom restVec - fun i => (x.1 i : ℂ)) :=
    (continuous_electronNum restVec).comp continuous_fst
  refine Continuous.stronglyMeasurable ?_
  simp only [eval_numA, vertexForm_apply, slashForm_apply]
  fun_prop

/-- The joint integrability of the first term. -/
lemma integrable_termA (hl : 0 < lam) (hL : lam ≤ L) (n : E4) (μ : Fin 4) :
    Integrable (fun x : E4 × ℝ × ℝ => termA γ lam L n x μ)
      (volume.prod (volume.restrict unitSq)) := by
  obtain ⟨K, hK, hd⟩ := exists_coefC_mul_le hl
  obtain ⟨C, hC, hN⟩ := exists_numA_le γ n μ
  have h := integrable_outer_family (ν := volume.restrict unitSq) (d := shiftDen n 0) hl hL
    (Φ := fun x : E4 × ℝ × ℝ => ((coefC x.2 : ℂ) * (denC lam x.2 x.1)⁻¹)
        • (numA γ n x.2 μ).eval fun i => (x.1 i : ℂ))
    (b := fun p => K * C * innerBound p) ?_ ?_ ?_ ?_ ?_
  · refine h.congr (ae_of_all _ fun x => ?_)
    simp only [termA, smul_smul, mul_inv]; congr 1; ring
  · refine Measurable.aestronglyMeasurable ?_
    unfold photonReg shiftDen; fun_prop
  · have h1 := measurable_denC lam; have h2 := measurable_coefC
    exact AEStronglyMeasurable.smul (Measurable.aestronglyMeasurable (by fun_prop))
      (sm_numA n μ).aestronglyMeasurable
  · exact fun k => norm_sq_le_norm_shiftDen n k
  · exact integrable_innerBound.const_mul _
  · filter_upwards [ae_mem_unitSq] with p hp k hk
    have hk' := norm_pos_iff.2 hk
    have h1 := hd p hp k
    have h0 := innerBound_nonneg p
    rw [norm_smul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (coefC_pos hp).le]
    calc _ ≤ K * innerBound p * (1 + ‖k‖)⁻¹ * (C * (1 + ‖k‖ ^ 2)) := by gcongr; exact hN p hp k
      _ ≤ K * innerBound p * ‖k‖⁻¹ * (C * (1 + ‖k‖ ^ 2)) := by gcongr; linarith
      _ = _ := by ring

/-- The integrand of the first term as a function of `((u, v), (U, y))`. -/
@[expose] noncomputable def kerA (lam : ℝ) (x : (ℝ × ℝ) × ℝ × ℝ) : ℝ :=
  x.2.1 * ((1 - x.1.1) * (1 - x.2.1 * inC x.1.1 x.1.2 x.2.2)
      - (1 - x.1.1) * (1 - x.1.1 * x.1.2) * x.2.1 * (1 - x.2.2)
      + (1 - x.1.1) ^ 2 * (x.2.1 * inC x.1.1 x.1.2 x.2.2) * (1 - x.2.1 * inC x.1.1 x.1.2 x.2.2))
    / inDel lam x.1.1 x.1.2 x.2.1 x.2.2

/-- The reflection `w ↦ 1 - w`. -/
private lemma mp_reflect : MeasurePreserving (fun x : (ℝ × ℝ) × ℝ × ℝ => (x.1, x.2.1, 1 - x.2.2))
    ((volume.restrict unitSq).prod (volume.restrict unitSq))
    ((volume.restrict unitSq).prod (volume.restrict unitSq)) := by
  have h1 : MeasurePreserving (fun x : ℝ => 1 - x) (volume.restrict (Icc 0 1))
      (volume.restrict (Icc 0 1)) := by
    have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
      (measurableSet_Icc (a := 0) (b := 1))
    have e : (fun x : ℝ => 1 - x) ⁻¹' Icc 0 1 = Icc 0 1 := by
      ext x; simp only [mem_preimage, mem_Icc]
      exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
    rwa [e] at h
  rw [volume_restrict_unitSq]
  exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod h1)

lemma integral_reflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (ℝ × ℝ) × ℝ × ℝ → E) :
    ∫ x : (ℝ × ℝ) × ℝ × ℝ, F (x.1, x.2.1, 1 - x.2.2)
        ∂((volume.restrict unitSq).prod (volume.restrict unitSq)) = ∫ x in openCube, F x := by
  rw [volume_restrict_openCube]
  refine mp_reflect.integral_comp ?_ F
  exact (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.prodCongr
    (MeasurableEquiv.refl _) (MeasurableEquiv.subLeft (1:ℝ)))).measurableEmbedding

/-- The last denominator for zero momentum transfer. -/
lemma outerDelta_restVec {p : ℝ × ℝ} (hp : p ∈ openSq) (t U w : ℝ) :
    p.2 * (1 - p.1 * p.2) * outerDelta restVec ((t + (1 - t) * rhoC p) • restVec)
        ((1 - t) * massC lam p) (lam ^ 2) U w
      = inDel lam p.1 p.2 U ((1 - w) * (1 - t)) := by
  have h1 := (one_sub_mul_bounds hp.1 hp.2).1.ne'
  have h2 : 1 - p.2 * p.1 ≠ 0 := by rwa [mul_comm]
  have hu := hp.1.1.ne'; have hv := hp.2.1.ne'
  rw [outerDelta, norm_outerN_restVec_sq, outer_fraction hp, inDel, massC, Lam0Sq]
  field_simp
  ring

private lemma abs_magA_le {p q : ℝ × ℝ} (hp : p ∈ openSq) (hq : q ∈ openSq) :
    |magA p q| ≤ 6 * (1 - p.1) := by
  obtain ⟨h1, -, -, h4⟩ := one_sub_mul_bounds hp.1 hp.2
  have hu1 : 0 < 1 - p.1 := by linarith [hp.1.2]
  have e := outer_fraction hp 0 q.1 q.2
  have hy : (1 - q.2) * (1 - 0) ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
  obtain ⟨-, -, c3, c4⟩ := inC_bounds hp.1 hp.2 hy
  rw [zero_add, sub_zero, one_mul] at e
  rw [magA, e, abs_mul, abs_of_pos hu1, mul_comm]
  rw [sub_zero] at c3 c4
  set c := q.1 * inC p.1 p.2 ((1 - q.2) * 1)
  have hq1 := hq.1.1; have hq2 := hq.2.1
  have hc0 : 0 ≤ c := mul_nonneg hq.1.1.le c3.le
  have hc1 : c ≤ 1 := by
    have := mul_le_mul hq.1.2.le c4 c3.le zero_le_one
    linarith
  have hc2 : 0 ≤ 1 - c := by linarith
  have a1 : 0 ≤ (1 - p.1) * (2 * c * (1 - c)) := by positivity
  have a2 : (1 - p.1) * (2 * c * (1 - c)) ≤ 1 * (2 * 1 * 1) := by
    gcongr <;> linarith [hp.1.1]
  have a3 : 0 ≤ 2 * (1 - p.1 * p.2) * (q.1 * q.2) := by positivity
  have a4 : 2 * (1 - p.1 * p.2) * (q.1 * q.2) ≤ 2 * 1 * (1 * 1) := by
    gcongr <;> linarith [hq.1.2, hq.2.2]
  gcongr
  rw [abs_le]; constructor <;> linarith

/-- **The term without the propagator of the incoming electron.** -/
theorem isMagneticMoment_termA [CompleteSpace A] (h : EuclideanGamma γ) (hl : 0 < lam) :
    IsMagneticMoment γ (fun L n μ => ∫ k : E4, ∫ p, termA γ lam L n (k, p) μ
      ∂(volume.restrict unitSq)) ((4 * Real.pi ^ 2 * ∫ x in openCube, kerA lam x : ℝ) : ℂ) := by
  have hcub : Integrable (fun x : (ℝ × ℝ) × ℝ × ℝ => 6 * cubeBound x)
      ((volume.restrict unitSq).prod (volume.restrict unitSq)) := by
    rw [← volume_restrict_openCube]; exact integrableOn_cubeBound.const_mul 6
  have hmagm : Measurable fun x : (ℝ × ℝ) × ℝ × ℝ => magA x.1 x.2 := by
    have := measurable_rhoC; unfold magA; fun_prop
  have hfam := isMagneticMoment_of_family (γ := γ) h (ν := volume.restrict unitSq) hl
    (M := massC lam) (ρ := rhoC) (c := fun p => (coefC p : ℂ))
    (Num := fun n p => numA γ n p) (g := fun p q => (magA p q : ℂ)) (measurable_massC lam)
    measurable_rhoC (ae_mem_unitSq.mono fun p hp => massC_pos hl hp)
    (fun n _ L hL μ => integrable_termA hl hL n μ)
    (fun p => continuous_ofReal.comp (by unfold magA; fun_prop))
    (by have := measurable_coefC; exact Measurable.aestronglyMeasurable (by fun_prop))
    (fun n hn => ae_of_all _ fun p q _ => hasMagneticPart_numA h hn.1 p q)
    (fun n _ => ae_of_all _ fun p => trace_numA h n p) hcub (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_mem_unitSq,
        Measure.quasiMeasurePreserving_snd.ae ae_mem_unitSq] with ⟨p, q⟩ hp hq n hn
      simp only at hp hq ⊢
      have hy : (1 - q.2) * (1 - 0) ∈ Ioo (0:ℝ) 1 :=
        ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
      have h1 := le_outerDelta (lam := lam) hn hp (t := 0) (U := q.1) (w := q.2)
        ⟨le_rfl, zero_le_one⟩ ⟨hq.1.1.le, hq.1.2.le⟩ ⟨hq.2.1.le, hq.2.2.le⟩ lam
      have h2 := bound_one hp.1 hp.2 hq.1 hy h1
      simp only [zero_add, sub_zero, one_mul, mul_one] at h2
      have h3 := abs_magA_le hp hq
      have hs := one_sub_mul_bounds hp.1 hp.2
      have hv := hp.2.1; have hs1 := hs.1; have hU := hq.1.1
      have hD : 0 < outerDelta n (rhoC p • restVec) (massC lam p) (lam ^ 2) q.1 q.2 :=
        outerDelta_pos (ne_zero_of_mem_nearRest hn) (massC_pos hl hp) (by positivity)
          ⟨hq.1.1.le, hq.1.2.le⟩ ⟨hq.2.1.le, hq.2.2.le⟩
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (coefC_pos hp).le, Real.norm_of_nonneg hU.le, Real.norm_eq_abs]
      calc _ ≤ coefC p * (q.1 * (6 * (1 - p.1)))
            * (outerDelta n (rhoC p • restVec) (massC lam p) (lam ^ 2) q.1 q.2)⁻¹ := by
            have := (coefC_pos hp).le; gcongr
        _ = 6 * (q.1 * (1 - p.1) / (p.2 * (1 - p.1 * p.2)
            * outerDelta n (rhoC p • restVec) (massC lam p) (lam ^ 2) q.1 q.2)) := by
            rw [coefC]; field_simp
        _ ≤ 6 * cubeBound (p, (q.1, 1 - q.2)) := by gcongr
        _ = _ := by simp only [cubeBound, sub_sub_cancel]; ring)
  refine IsMagneticMoment.congr_value (m := _) hfam (Eq.symm ?_)
  rw [← integral_reflect]
  push_cast
  rw [← integral_complex_ofReal, show (4 * Real.pi ^ 2 : ℂ) = -2 * Real.pi ^ 2 * (-2) by ring,
    mul_assoc (-2 * (Real.pi : ℂ) ^ 2), ← integral_const_mul, mul_assoc (-2 : ℂ)]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_mem_unitSq,
    Measure.quasiMeasurePreserving_snd.ae ae_mem_unitSq] with ⟨p, q⟩ hp hq
  simp only at hp hq ⊢
  have hs := one_sub_mul_bounds hp.1 hp.2
  have e1 := outerDelta_restVec (lam := lam) hp 0 q.1 q.2
  have e2 := outer_fraction hp 0 q.1 q.2
  have hy : 1 - q.2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
  have hD := (inDel_pos hp.1 hp.2 hq.1 hy lam).ne'
  simp only [zero_add, sub_zero, one_mul, mul_one] at e1 e2
  have hv := hp.2.1.ne'; have hs1 := hs.1.ne'
  have e3 : outerDelta restVec (rhoC p • restVec) (massC lam p) (lam ^ 2) q.1 q.2
      = inDel lam p.1 p.2 q.1 (1 - q.2) / (p.2 * (1 - p.1 * p.2)) := by
    rw [← e1, mul_div_cancel_left₀ _ (mul_ne_zero hv hs1)]
  rw [e3, magA, e2, kerA, coefC]
  simp only
  set D := inDel lam p.1 p.2 q.1 (1 - q.2)
  have e4 : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by push_cast; rfl
  rw [e4, ← ofReal_inv, ← ofReal_mul, ← ofReal_mul, ← ofReal_mul, ← ofReal_mul]
  congr 1
  field_simp
  ring

/-! ## The term without the outgoing electron -/

lemma norm_shiftDen_le (k : E4) : ‖shiftDen restVec 0 k‖ ≤ ‖k‖ ^ 2 + 2 * ‖k‖ := by
  have h1 : |⟪restVec, k⟫| ≤ ‖k‖ := by
    have := abs_real_inner_le_norm restVec k
    rwa [norm_restVec, one_mul] at this
  rw [shiftDen, add_zero]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_mul, norm_I,
    Complex.norm_real, Real.norm_eq_abs]
  simp only [Complex.norm_ofNat, mul_one]
  linarith

private lemma integrable_of_le_cube {F : Type*} [NormedAddCommGroup F] {f : E4 → F} {C : ℝ}
    (hm : AEStronglyMeasurable f) (h : ∀ k, k ≠ 0 → ‖f k‖ ≤ C * ((‖k‖ ^ 3)⁻¹ * (1 + ‖k‖ ^ 2)⁻¹)) :
    Integrable f :=
  (integrable_norm_inv_cube.const_mul C).mono' hm
    ((Measure.ae_ne volume (0 : E4)).mono fun k hk => h k hk)

lemma norm_coefN_le {p : ℝ × ℝ} (hp : p ∈ openSq) : ‖coefN p.1 p.2‖ ≤ 3 := by
  have hu := hp.1.1; have hu1 := hp.1.2; have hv := hp.2.1; have hv1 := hp.2.2
  have e : coefN p.1 p.2 = ((p.1 * ((1 + p.1) * (1 - 2 * p.2) + (1 - p.1)) : ℝ) : ℂ) := by
    rw [coefN]; push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hu]
  have h1 : |(1 + p.1) * (1 - 2 * p.2) + (1 - p.1)| ≤ 3 := by
    rw [abs_le]; constructor <;> nlinarith
  have h2 := mul_le_mul hu1.le h1 (abs_nonneg _) zero_le_one
  linarith

private lemma inv_one_add_le {r : ℝ} (hr : 0 < r) : (1 + r)⁻¹ ≤ 1 ∧ (1 + r)⁻¹ ≤ r⁻¹ :=
  ⟨inv_le_one_of_one_le₀ (by linarith), inv_anti₀ hr (by linarith)⟩

lemma measurable_photonReg (lam L : ℝ) : Measurable (photonReg lam L) := by
  unfold photonReg; fun_prop

lemma measurable_shiftDen (N : E4) (m : ℝ) : Measurable (shiftDen N m) :=
  (continuous_shiftDen N m).measurable

/-- For fixed parameters the loop depends on the momentum of one electron only. -/
private lemma hasMagneticPart_termN [CompleteSpace A] (h : EuclideanGamma γ) (hl : 0 < lam)
    (hL : lam ≤ L) {p : ℝ × ℝ} (hp : p ∈ openSq) :
    HasMagneticPart γ n (fun μ => ∫ k : E4, termN γ lam L (k, p) μ) 0 := by
  obtain ⟨K, hK, hd⟩ := exists_coefC_mul_le hl
  obtain ⟨K', hK', hph⟩ := exists_norm_photonReg_le hl hL
  set b := K * innerBound p
  have hb : 0 ≤ b := mul_nonneg hK (innerBound_nonneg p)
  have hQ : ∀ k, ‖(coefC p * (denC lam p k)⁻¹ : ℂ)‖ ≤ b * (1 + ‖k‖)⁻¹ := fun k => by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (coefC_pos hp).le]
    exact hd p hp k
  set q : E4 → ℂ := fun k => coefC p * (denC lam p k)⁻¹
  set f : E4 → ℂ := fun k => photonReg lam L k * (shiftDen restVec 0 k)⁻¹ * q k * coefN p.1 p.2
  set g : E4 → ℂ := fun k => photonReg lam L k * (shiftDen restVec 0 k)⁻¹ * q k
    * (2 * p.1 * p.2 * (1 - p.1 * p.2) * shiftDen restVec 0 k)
  have hqm : Measurable q := measurable_const.mul (measurable_shiftDen _ _).inv
  have hfm : Measurable f := (((measurable_photonReg lam L).mul
    (measurable_shiftDen _ _).inv).mul hqm).mul_const _
  have hD : ∀ k : E4, k ≠ 0 → ‖(shiftDen restVec 0 k)⁻¹‖ ≤ (‖k‖ ^ 2)⁻¹ := fun k hk => by
    have hk' := norm_pos_iff.2 hk
    rw [norm_inv]; exact inv_anti₀ (by positivity) (norm_sq_le_norm_shiftDen _ k)
  have hf0 : ∀ k : E4, k ≠ 0 → ‖f k‖ ≤ K' * ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ * (‖k‖ ^ 2)⁻¹
      * (b * (1 + ‖k‖)⁻¹) * 3 := fun k hk => by
    simp only [f]
    rw [norm_mul, norm_mul, norm_mul]
    gcongr
    exacts [hph k, hD k hk, hQ k, norm_coefN_le hp]
  have hf1 : ∀ k : E4, k ≠ 0 → ‖f k‖ ≤ K' * b * 3 * ((‖k‖ ^ 3)⁻¹ * (1 + ‖k‖ ^ 2)⁻¹) := fun k hk => by
    have hk' := norm_pos_iff.2 hk
    refine (hf0 k hk).trans ?_
    have h1 := (inv_one_add_le hk').2
    have h2 : ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ ≤ (1 + ‖k‖ ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ‖k‖])
    calc _ ≤ K' * (1 + ‖k‖ ^ 2)⁻¹ * (‖k‖ ^ 2)⁻¹ * (b * ‖k‖⁻¹) * 3 := by gcongr
      _ = _ := by field_simp
  have hf2 : ∀ (i : Fin 4) (k : E4), k ≠ 0 → ‖f k * (k i : ℂ)‖
      ≤ K' * b * 3 * ((‖k‖ ^ 3)⁻¹ * (1 + ‖k‖ ^ 2)⁻¹) := fun i k hk => by
    have hk' := norm_pos_iff.2 hk
    have h1 := (inv_one_add_le hk').1
    have h3 : ‖(k i : ℂ)‖ ≤ ‖k‖ := by rw [Complex.norm_real]; exact PiLp.norm_apply_le k i
    rw [norm_mul]
    have h4 : ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ * (‖k‖ ^ 2)⁻¹ * ‖k‖ ≤ (‖k‖ ^ 3)⁻¹ * (1 + ‖k‖ ^ 2)⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← div_eq_inv_mul, ← one_div, div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [pow_pos hk' 2, pow_pos hk' 4]
    calc _ ≤ K' * ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ * (‖k‖ ^ 2)⁻¹ * (b * 1) * 3 * ‖k‖ := by
          gcongr; exact (hf0 k hk).trans (by gcongr)
      _ = K' * b * 3 * (((1 + ‖k‖ ^ 2) ^ 2)⁻¹ * (‖k‖ ^ 2)⁻¹ * ‖k‖) := by ring
      _ ≤ _ := by gcongr
  have hgm : Measurable g := (((measurable_photonReg lam L).mul
    (measurable_shiftDen _ _).inv).mul hqm).mul ((measurable_shiftDen _ _).const_mul _)
  have hg1 : ∀ k : E4, k ≠ 0 → ‖g k‖ ≤ K' * b * 2 * ((‖k‖ ^ 3)⁻¹ * (1 + ‖k‖ ^ 2)⁻¹) := fun k hk => by
    have hk' := norm_pos_iff.2 hk
    obtain ⟨s1, -, -, s4⟩ := one_sub_mul_bounds hp.1 hp.2
    have hu := hp.1.1; have hv := hp.2.1
    have d0 : shiftDen restVec 0 k ≠ 0 := shiftDen_ne_zero hk le_rfl
    have e : g k = photonReg lam L k * q k * ((2 * (p.1 * p.2 * (1 - p.1 * p.2)) : ℝ) : ℂ) := by
      simp only [g]; push_cast; field_simp
    have h5 : ‖((2 * (p.1 * p.2 * (1 - p.1 * p.2)) : ℝ) : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : p.1 * p.2 * (1 - p.1 * p.2) ≤ 1 * 1 := by gcongr; linarith
      linarith
    have h4 : ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ * (1 + ‖k‖)⁻¹ ≤ (‖k‖ ^ 3)⁻¹ * (1 + ‖k‖ ^ 2)⁻¹ := by
      rw [← mul_inv, ← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      nlinarith [pow_pos hk' 2, pow_pos hk' 3, pow_pos hk' 4, pow_pos hk' 5]
    rw [e, norm_mul, norm_mul]
    calc _ ≤ K' * ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ * (b * (1 + ‖k‖)⁻¹) * 2 := by
          gcongr; exacts [hph k, hQ k]
      _ = K' * b * 2 * (((1 + ‖k‖ ^ 2) ^ 2)⁻¹ * (1 + ‖k‖)⁻¹) := by ring
      _ ≤ _ := by gcongr
  have hfi := integrable_of_le_cube hfm.aestronglyMeasurable hf1
  have hfi' := fun i => integrable_of_le_cube (f := fun k : E4 => f k * (k i : ℂ))
    (hfm.mul (by fun_prop)).aestronglyMeasurable (hf2 i)
  have hgi := integrable_of_le_cube hgm.aestronglyMeasurable hg1
  have hsym : ∀ k k' : E4, ‖k‖ = ‖k'‖ → ⟪restVec, k⟫ = ⟪restVec, k'⟫ → f k = f k' := fun k k' h1 h2 => by
    simp only [f, q, photonReg, denC, shiftDen, real_inner_smul_left, h1, h2]
  have hflip := (hasMagneticPart_flip (n := n) h hsym hfi hfi').add
    ((HasMagneticPart.gamma γ n).smul (∫ k, g k))
  convert hflip using 1
  · funext μ
    have hb1 : Integrable fun k : E4 => f k • (γ μ
        * electronNum γ 1 (extMom restVec - fun i => (k i : ℂ))) := by
      have e : ∀ k : E4, f k • (γ μ * electronNum γ 1 (extMom restVec - fun i => (k i : ℂ)))
          = f k • (γ μ * (-slashR γ restVec - 1)) + ∑ i, (f k * (k i : ℂ)) • (γ μ * (-I) • γ i) :=
        fun k => by
          rw [electronNum_extMom_sub, mul_add, smul_add, Finset.mul_sum, Finset.smul_sum]
          simp only [mul_smul_comm, smul_smul, mul_assoc]
      simp only [e]
      exact (hfi.smul_const _).add (integrable_finsetSum _ fun i _ => (hfi' i).smul_const _)
    rw [Pi.add_apply, Pi.smul_apply, ← integral_smul_const, ← integral_add hb1 (hgi.smul_const _)]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only [termN, f, g, q, smul_add, smul_smul]
    congr 2 <;> ring
  · ring

private lemma integrable_termN (hl : 0 < lam) (hL : lam ≤ L) (μ : Fin 4) :
    Integrable (fun x : E4 × ℝ × ℝ => termN γ lam L x μ)
      (volume.prod (volume.restrict unitSq)) := by
  obtain ⟨K, hK, hd⟩ := exists_coefC_mul_le hl
  obtain ⟨C, hC, hN⟩ := norm_electronNum_le γ 1 0
  have hN' : ∀ k : E4, ‖γ μ * electronNum γ 1 (extMom restVec - fun i => (k i : ℂ))‖
      ≤ ‖γ μ‖ * C * (1 + ‖k‖) := fun k => by
    have := hN k
    rw [zero_sub, mom_neg, ofReal_one] at this
    refine (norm_mul_le _ _).trans ?_
    rw [mul_assoc]; gcongr
  have h := integrable_outer_family (ν := volume.restrict unitSq) (d := shiftDen restVec 0) hl hL
    (Φ := fun x : E4 × ℝ × ℝ => (coefC x.2 * (denC lam x.2 x.1)⁻¹ : ℂ)
      • (coefN x.2.1 x.2.2 • (γ μ * electronNum γ 1 (extMom restVec - fun i => (x.1 i : ℂ)))
        + (2 * x.2.1 * x.2.2 * (1 - x.2.1 * x.2.2) * shiftDen restVec 0 x.1 : ℂ) • γ μ))
    (b := fun p => K * (3 * (‖γ μ‖ * C) + 6 * ‖γ μ‖) * innerBound p) ?_ ?_ ?_ ?_ ?_
  · exact h
  · exact (((measurable_photonReg lam L).comp measurable_fst).mul
      ((measurable_shiftDen _ _).comp measurable_fst).inv).aestronglyMeasurable
  · have h1 := measurable_denC lam; have h2 := measurable_coefC
    have h3 : Continuous fun x : E4 × ℝ × ℝ =>
        electronNum γ 1 (extMom restVec - fun i => (x.1 i : ℂ)) :=
      (continuous_electronNum restVec).comp continuous_fst
    have h4 : Continuous fun x : E4 × ℝ × ℝ => shiftDen restVec 0 x.1 :=
      (continuous_shiftDen _ _).comp continuous_fst
    refine AEStronglyMeasurable.smul (Measurable.aestronglyMeasurable (by fun_prop))
      (Continuous.aestronglyMeasurable ?_)
    unfold coefN; fun_prop
  · exact fun k => norm_sq_le_norm_shiftDen restVec k
  · exact integrable_innerBound.const_mul _
  · filter_upwards [ae_mem_unitSq] with p hp k hk
    have hk' := norm_pos_iff.2 hk
    obtain ⟨s1, -, -, s4⟩ := one_sub_mul_bounds hp.1 hp.2
    have hu := hp.1.1; have hv := hp.2.1
    have h0 := innerBound_nonneg p
    have h5 : ‖(2 * p.1 * p.2 * (1 - p.1 * p.2) * shiftDen restVec 0 k : ℂ)‖
        ≤ 2 * (‖k‖ ^ 2 + 2 * ‖k‖) := by
      have e : (2 * p.1 * p.2 * (1 - p.1 * p.2) * shiftDen restVec 0 k : ℂ)
          = ((2 * (p.1 * p.2 * (1 - p.1 * p.2)) : ℝ) : ℂ) * shiftDen restVec 0 k := by
        push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : p.1 * p.2 * (1 - p.1 * p.2) ≤ 1 * 1 := by gcongr; linarith
      gcongr
      · linarith
      · exact norm_shiftDen_le k
    have h6 : ‖coefN p.1 p.2 • (γ μ * electronNum γ 1 (extMom restVec - fun i => (k i : ℂ)))
        + (2 * p.1 * p.2 * (1 - p.1 * p.2) * shiftDen restVec 0 k : ℂ) • γ μ‖
        ≤ 3 * (‖γ μ‖ * C * (1 + ‖k‖)) + 2 * (‖k‖ ^ 2 + 2 * ‖k‖) * ‖γ μ‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      gcongr
      exacts [norm_coefN_le hp, hN' k]
    rw [norm_smul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (coefC_pos hp).le]
    have h7 : (1 + ‖k‖)⁻¹ * (3 * (‖γ μ‖ * C * (1 + ‖k‖)) + 2 * (‖k‖ ^ 2 + 2 * ‖k‖) * ‖γ μ‖)
        ≤ (3 * (‖γ μ‖ * C) + 6 * ‖γ μ‖) * (‖k‖⁻¹ * (1 + ‖k‖ ^ 2)) := by
      have a1 : 1 ≤ ‖k‖⁻¹ * (1 + ‖k‖ ^ 2) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hk']; nlinarith [sq_nonneg (‖k‖ - 1)]
      have a2 : (1 + ‖k‖)⁻¹ * (‖k‖ ^ 2 + 2 * ‖k‖) ≤ 3 * (‖k‖⁻¹ * (1 + ‖k‖ ^ 2)) := by
        rw [← div_eq_inv_mul, ← div_eq_inv_mul, ← mul_div_assoc,
          div_le_div_iff₀ (by positivity) hk']
        nlinarith [pow_pos hk' 2, pow_pos hk' 3]
      calc _ = 3 * (‖γ μ‖ * C) * ((1 + ‖k‖)⁻¹ * (1 + ‖k‖))
            + 2 * ‖γ μ‖ * ((1 + ‖k‖)⁻¹ * (‖k‖ ^ 2 + 2 * ‖k‖)) := by ring
        _ = 3 * (‖γ μ‖ * C) * 1 + 2 * ‖γ μ‖ * ((1 + ‖k‖)⁻¹ * (‖k‖ ^ 2 + 2 * ‖k‖)) := by
            rw [inv_mul_cancel₀ (by positivity)]
        _ ≤ 3 * (‖γ μ‖ * C) * (‖k‖⁻¹ * (1 + ‖k‖ ^ 2))
            + 2 * ‖γ μ‖ * (3 * (‖k‖⁻¹ * (1 + ‖k‖ ^ 2))) := by gcongr
        _ = _ := by ring
    calc _ ≤ K * innerBound p * (1 + ‖k‖)⁻¹
          * (3 * (‖γ μ‖ * C * (1 + ‖k‖)) + 2 * (‖k‖ ^ 2 + 2 * ‖k‖) * ‖γ μ‖) :=
          mul_le_mul (hd p hp k) h6 (norm_nonneg _) (by positivity)
      _ = K * innerBound p * ((1 + ‖k‖)⁻¹
          * (3 * (‖γ μ‖ * C * (1 + ‖k‖)) + 2 * (‖k‖ ^ 2 + 2 * ‖k‖) * ‖γ μ‖)) := by ring
      _ ≤ K * innerBound p * ((3 * (‖γ μ‖ * C) + 6 * ‖γ μ‖) * (‖k‖⁻¹ * (1 + ‖k‖ ^ 2))) := by
          gcongr
      _ = _ := by ring

end KarplusKroll
