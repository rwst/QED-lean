/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.Reflection
public import KarplusKroll.PrefactorIId

/-!
# The mirror image of IIc has the same magnetic moment

The magnetic moment is defined with the incoming electron at rest, `p₂ = i e`, and the outgoing
electron at `p₁ = i n`. Diagram IIc is `KarplusKroll.amplitudeReg` in this frame. Its mirror image,
with the corrected vertex next to the outgoing electron, is `KarplusKroll.amplitudeMirrorReg` only in
the frame where the *outgoing* electron is at rest. Here we define the mirror image for arbitrary
momenta from the Feynman rules, `KarplusKroll.amplitudeMirror`, and evaluate it in the frame of the
magnetic moment.

The reflection `R` in the hyperplane orthogonal to `n - e` exchanges `n` and `e`. The graph is
covariant: with the automorphism `φ` of `KarplusKroll.reflConj`,
`φ(G̃_μ(p₁, p₂, k)) = ∑_ν R_μν G̃_ν(R p₁, R p₂, R k)`. So the mirror image in the frame of the moment
is the mirror image in the frame of `KarplusKroll.amplitudeMirrorReg`, rotated, and that one is
diagram IIc read backwards (`KarplusKroll.Reversal.map_amplitudeMirrorReg`). After the integral over
`k`, whose measure is invariant, the mirror image is `φ(∑_ν R_μν ρ(V_ν))`, where `V` is the vertex of
IIc. Reading backwards changes the sign of `σ_μν q_ν`, and the reflection changes the sign of `q`.
So the mirror image has the form factors `F₁`, `F₂` of IIc and `-H` in place of `H`.

## Main statements

* `KarplusKroll.amplitudeMirror`: the mirror image of IIc for arbitrary electron momenta.
* `KarplusKroll.reflConj_amplitudeMirror`: its covariance under reflections.
* `KarplusKroll.HasFormFactors.mirror`: the form factors of `φ(∑_ν R_μν ρ(V_ν))`.
* `KarplusKroll.isMagneticMoment_IIc_add_mirror`: the two graphs of IIc between an outgoing electron
  `i n` and an incoming electron at rest, after the inner and the outer regulator are removed, have
  the magnetic moment of `KarplusKroll.vertexIIc` in units of `(α/π)²`.
* `KarplusKroll.magneticMoment_IIc_add_mirror_dirac`: the same for Dirac matrices, in closed form.
-/

public section

open Complex MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {κ lam M e hc : ℝ}

/-! ## The mirror image for arbitrary momenta -/

/-- The integrand of the inner vertex (27) for arbitrary electron momenta `p' - l` and `p'' - l`. -/
@[expose] noncomputable def vertexIntegrandP (γ : Fin 4 → A) (κ lam M : ℝ) (p' p'' : Fin 4 → ℂ)
    (μ : Fin 4) (l : E4) : A :=
  photonReg lam M l • ∑ ν, γ ν * electronProp γ κ (p' - fun i => (l i : ℂ)) * γ μ
    * electronProp γ κ (p'' - fun i => (l i : ℂ)) * γ ν

/-- The renormalized inner vertex for arbitrary electron momenta, as in `KarplusKroll.innerLoop`. -/
@[expose] noncomputable def innerLoopP (γ : Fin 4 → A) (κ lam M : ℝ) (p' p'' : Fin 4 → ℂ)
    (ν : Fin 4) : A :=
  I • ((∫ l, vertexIntegrandP γ κ lam M p' p'' ν l)
    - (-(2 * Real.pi ^ 2 * renormB κ lam M) : ℂ) • γ ν)

/-- **The mirror image of diagram IIc** at fixed momentum `k` of the outer photon, between an
outgoing electron of momentum `p₁` and an incoming electron of momentum `p₂`: the corrected vertex
is next to the outgoing electron. The constant is the one of `KarplusKroll.positionIIcMirror_eq`. -/
@[expose] noncomputable def amplitudeMirror (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ)
    (p₁ p₂ : Fin 4 → ℂ) (k : E4) (μ : Fin 4) : A :=
  (e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ) • ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ •
    ∑ ν, innerLoopP γ κ lam M p₁ (p₁ - fun i => (k i : ℂ)) ν
      * electronProp γ κ (p₁ - fun i => (k i : ℂ)) * γ μ
      * electronProp γ κ (p₂ - fun i => (k i : ℂ)) * γ ν

lemma mom_sub_ofReal (κ : ℝ) (a l : E4) : (mom κ a - fun i => (l i : ℂ)) = mom κ (a - l) := by
  funext i; simp only [mom, Pi.sub_apply, PiLp.sub_apply]; push_cast; ring

lemma vertexIntegrandP_mom (γ : Fin 4 → A) (κ lam M : ℝ) (a b : E4) (μ : Fin 4) (l : E4) :
    vertexIntegrandP γ κ lam M (mom κ a) (mom κ b) μ l = vertexIntegrand γ κ lam M a b μ l := by
  simp only [vertexIntegrandP, vertexIntegrand, mom_sub_ofReal]

lemma innerLoopP_mom (γ : Fin 4 → A) (κ lam M : ℝ) (a b : E4) (ν : Fin 4) :
    innerLoopP γ κ lam M (mom κ a) (mom κ b) ν = innerLoop γ κ lam M a b ν := by
  simp only [innerLoopP, innerLoop, vertexIntegrandP_mom]

/-- With the outgoing electron at rest, the mirror image is `KarplusKroll.amplitudeMirrorReg`. -/
lemma amplitudeMirror_mom (e hc : ℝ) (γ : Fin 4 → A) (κ lam M : ℝ) (p₂ : Fin 4 → ℂ) (k : E4)
    (μ : Fin 4) :
    amplitudeMirror e hc γ κ lam M (mom κ 0) p₂ k μ = amplitudeMirrorReg e hc γ κ lam M p₂ k μ := by
  simp only [amplitudeMirror, amplitudeMirrorReg, mom_sub_ofReal, zero_sub, innerLoopP_mom]

/-! ## Covariance -/

section Covariance

variable {w : E4}

lemma reflIdx_sub_ofReal (w : E4) (p : Fin 4 → ℂ) (l : E4) :
    reflIdx w (p - fun i => (l i : ℂ)) = reflIdx w p - fun i => ((reflE w l) i : ℂ) := by
  rw [reflIdx_sub, reflIdx_ofReal]

lemma photonReg_reflE (w : E4) (lam M : ℝ) (l : E4) :
    photonReg lam M (reflE w l) = photonReg lam M l := by
  simp only [photonReg, LinearIsometryEquiv.norm_map]

/-- A reflected index inside a sum of products. -/
lemma reflIdx_sum_mul_mul (c : ℂ) (P Q : Fin 4 → A) (X : Fin 4 → A) (μ : Fin 4) :
    reflIdx w (fun a => c • ∑ ν, P ν * X a * Q ν) μ = c • ∑ ν, P ν * reflIdx w X μ * Q ν := by
  let f : A →ₗ[ℂ] A := c • ∑ ν, (LinearMap.mulLeft ℂ (P ν)).comp (LinearMap.mulRight ℂ (Q ν))
  have hf : ∀ x, f x = c • ∑ ν, P ν * x * Q ν := fun x => by
    simp [f, LinearMap.sum_apply, mul_assoc]
  have := congrFun (reflIdx_map (w := w) f X) μ
  simp only [hf] at this
  exact this

variable (h : EuclideanGamma γ) (hw : w ≠ 0)
include h hw

/-- **Covariance of the integrand of the inner vertex.** -/
lemma reflConj_vertexIntegrandP (p' p'' : Fin 4 → ℂ) (μ : Fin 4) (l : E4) :
    reflConj γ w (vertexIntegrandP γ κ lam M p' p'' μ l)
      = reflIdx w (fun a => vertexIntegrandP γ κ lam M (reflIdx w p') (reflIdx w p'') a
          (reflE w l)) μ := by
  have e' := reflIdx_sum_mul_mul (w := w) (photonReg lam M l)
    (fun ν => γ ν * electronProp γ κ (reflIdx w p' - fun i => ((reflE w l) i : ℂ)))
    (fun ν => electronProp γ κ (reflIdx w p'' - fun i => ((reflE w l) i : ℂ)) * γ ν) γ μ
  simp only [vertexIntegrandP, photonReg_reflE]
  simp only [mul_assoc] at e' ⊢
  rw [e']
  simp only [map_smul, map_sum, reflConj_mul h hw, reflConj_electronProp h hw, reflIdx_sub_ofReal,
    reflConj_gamma h hw]
  congr 1
  have c := sum_reflIdx_mul_mul hw γ γ
    (electronProp γ κ (reflIdx w p' - fun i => ((reflE w l) i : ℂ)) * reflIdx w γ μ
      * electronProp γ κ (reflIdx w p'' - fun i => ((reflE w l) i : ℂ)))
  simp only [mul_assoc] at c
  exact c

/-- The automorphism as a continuous linear equivalence. -/
@[expose] noncomputable def reflConjEquiv : A ≃L[ℂ] A :=
  ContinuousLinearEquiv.ofContinuousLinearMap (reflConj γ w) (reflConj γ w)
    (ContinuousLinearMap.ext (reflConj_reflConj h hw))
    (ContinuousLinearMap.ext (reflConj_reflConj h hw))

omit h hw in
/-- The integral of a reflected index. -/
lemma integral_reflIdx [CompleteSpace A] {X : E4 → Fin 4 → A} (hX : ∀ a, Integrable fun l => X l a)
    (μ : Fin 4) : ∫ l, reflIdx w (X l) μ = reflIdx w (fun a => ∫ l, X l a) μ := by
  simp only [reflIdx]
  have hi : ∀ a ∈ Finset.univ, Integrable fun l => (w a : ℂ) • X l a :=
    fun a _ => (hX a).fun_smul _
  rw [integral_sub (hX μ) ?_, integral_smul, integral_finsetSum _ hi]
  · simp only [integral_smul]
  · exact (integrable_finsetSum _ hi).fun_smul _

/-- **Covariance of the inner vertex**, given the convergence of the reflected loop integral. -/
lemma reflConj_innerLoopP [CompleteSpace A] (p' p'' : Fin 4 → ℂ)
    (hi : ∀ a, Integrable (vertexIntegrandP γ κ lam M (reflIdx w p') (reflIdx w p'') a))
    (ν : Fin 4) :
    reflConj γ w (innerLoopP γ κ lam M p' p'' ν)
      = reflIdx w (innerLoopP γ κ lam M (reflIdx w p') (reflIdx w p'')) ν := by
  have hmp := (reflE w).measurePreserving
  have hme := (reflE w).toHomeomorph.measurableEmbedding
  have hi' : ∀ a, Integrable fun l =>
      vertexIntegrandP γ κ lam M (reflIdx w p') (reflIdx w p'') a (reflE w l) :=
    fun a => (hmp.integrable_comp_emb hme).2 (hi a)
  have e1 : reflConj γ w (∫ l, vertexIntegrandP γ κ lam M p' p'' ν l)
      = reflIdx w (fun a => ∫ l, vertexIntegrandP γ κ lam M (reflIdx w p') (reflIdx w p'') a l) ν := by
    have : ∫ l, reflConj γ w (vertexIntegrandP γ κ lam M p' p'' ν l)
        = reflConj γ w (∫ l, vertexIntegrandP γ κ lam M p' p'' ν l) :=
      (reflConjEquiv h hw).integral_comp_comm (μ := volume) _
    rw [← this]
    simp only [reflConj_vertexIntegrandP h hw]
    rw [integral_reflIdx hi']
    congr 1; funext a
    exact hmp.integral_comp hme _
  have e2 : innerLoopP γ κ lam M (reflIdx w p') (reflIdx w p'')
      = I • ((fun a => ∫ l, vertexIntegrandP γ κ lam M (reflIdx w p') (reflIdx w p'') a l)
        - (-(2 * Real.pi ^ 2 * renormB κ lam M) : ℂ) • γ) := by
    funext a; simp [innerLoopP]
  rw [e2, reflIdx_smul, reflIdx_sub, reflIdx_smul, innerLoopP, map_smul, map_sub, map_smul, e1,
    reflConj_gamma h hw]
  rfl

/-- **Covariance of the mirror image of IIc**, given the convergence of the reflected inner loop. -/
theorem reflConj_amplitudeMirror [CompleteSpace A] (p₁ p₂ : Fin 4 → ℂ) (k : E4)
    (hi : ∀ a, Integrable (vertexIntegrandP γ κ lam M (reflIdx w p₁)
      (reflIdx w p₁ - fun i => ((reflE w k) i : ℂ)) a)) (μ : Fin 4) :
    reflConj γ w (amplitudeMirror e hc γ κ lam M p₁ p₂ k μ)
      = reflIdx w (amplitudeMirror e hc γ κ lam M (reflIdx w p₁) (reflIdx w p₂) (reflE w k)) μ := by
  have hl : ∀ ν, reflConj γ w (innerLoopP γ κ lam M p₁ (p₁ - fun i => (k i : ℂ)) ν)
      = reflIdx w (innerLoopP γ κ lam M (reflIdx w p₁)
          (reflIdx w p₁ - fun i => ((reflE w k) i : ℂ))) ν := fun ν => by
    rw [reflConj_innerLoopP h hw _ _ (by rwa [reflIdx_sub_ofReal]), reflIdx_sub_ofReal]
  have e0 : amplitudeMirror e hc γ κ lam M (reflIdx w p₁) (reflIdx w p₂) (reflE w k)
      = fun a => ((e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ)
          * ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹) • ∑ ν, innerLoopP γ κ lam M (reflIdx w p₁)
            (reflIdx w p₁ - fun i => ((reflE w k) i : ℂ)) ν
          * electronProp γ κ (reflIdx w p₁ - fun i => ((reflE w k) i : ℂ)) * γ a
          * electronProp γ κ (reflIdx w p₂ - fun i => ((reflE w k) i : ℂ)) * γ ν := by
    funext a
    simp only [amplitudeMirror, LinearIsometryEquiv.norm_map, smul_smul]
  have e' := reflIdx_sum_mul_mul (w := w) ((e * fineStructure e hc ^ 2 / (Real.pi ^ 2 * hc) : ℂ)
      * ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹)
    (fun ν => innerLoopP γ κ lam M (reflIdx w p₁)
            (reflIdx w p₁ - fun i => ((reflE w k) i : ℂ)) ν
          * electronProp γ κ (reflIdx w p₁ - fun i => ((reflE w k) i : ℂ)))
    (fun ν => electronProp γ κ (reflIdx w p₂ - fun i => ((reflE w k) i : ℂ)) * γ ν) γ μ
  simp only [mul_assoc] at e0 e' ⊢
  rw [e0, e']
  simp only [amplitudeMirror, map_smul, map_sum, reflConj_mul h hw, hl, reflConj_electronProp h hw,
    reflIdx_sub_ofReal, reflConj_gamma h hw, smul_smul]
  congr 1
  have c := sum_reflIdx_mul_mul hw (innerLoopP γ κ lam M (reflIdx w p₁)
    (reflIdx w p₁ - fun i => ((reflE w k) i : ℂ))) γ
    (electronProp γ κ (reflIdx w p₁ - fun i => ((reflE w k) i : ℂ)) * reflIdx w γ μ
      * electronProp γ κ (reflIdx w p₂ - fun i => ((reflE w k) i : ℂ)))
  simp only [mul_assoc] at c ⊢
  exact c

end Covariance

/-! ## The form factors of the mirror image -/

section FormFactors

variable {ρ : A →L[ℂ] A}

/-- A reflected family of commutators. -/
lemma reflIdx_commutator (w : E4) (c : ℂ) (Q : A) (X : Fin 4 → A) (μ : Fin 4) :
    reflIdx w (fun a => c • (X a * Q - Q * X a)) μ
      = c • (reflIdx w X μ * Q - Q * reflIdx w X μ) := by
  let f : A →ₗ[ℂ] A := c • (LinearMap.mulRight ℂ Q - LinearMap.mulLeft ℂ Q)
  have := congrFun (reflIdx_map (w := w) f X) μ
  simpa [f] using this

lemma Reversal.map_shellProj (hρ : Reversal γ ρ) (n : E4) : ρ (shellProj γ n) = shellProj γ n := by
  simp only [shellProj, slashR, map_add, hρ.map_one, hρ.map_slash]

/-- **The form factors of the mirror image.** If `V` has the form factors `F₁`, `F₂`, `H`, then
`φ(∑_ν R_μν ρ(V_ν))`, with the reflection exchanging `n` and `e`, has the form factors `F₁`, `F₂`,
`-H`. -/
theorem HasFormFactors.mirror (h : EuclideanGamma γ) (hρ : Reversal γ ρ) {n : E4} (hn : ‖n‖ = 1)
    (hne : n ≠ restVec) {X : Fin 4 → A} {F₁ F₂ H : ℂ} (hX : HasFormFactors γ n X F₁ F₂ H) :
    HasFormFactors γ n (fun μ => reflConj γ (n - restVec) (reflIdx (n - restVec) (fun a => ρ (X a)) μ))
      F₁ F₂ (-H) := by
  set w := n - restVec with hw_def
  have hw : w ≠ 0 := sub_ne_zero.2 hne
  have hnn : ‖n‖ = ‖restVec‖ := by rw [hn, norm_restVec]
  set P := shellProj γ n
  set Pe := shellProj γ restVec
  have φPe : reflConj γ w Pe = P := by rw [reflConj_shellProj h hw, reflE_sub_right hnn]
  have φP : reflConj γ w P = Pe := by rw [reflConj_shellProj h hw, reflE_sub_left hnn]
  set q := extMom n - extMom restVec
  set T : Fin 4 → A := fun a => F₁ • γ a - (F₂ / 2) • sigmaQ γ q a
    + (H * (n a - restVec a)) • 1 with hT
  -- the slashed momentum transfer under the reflection
  have hq : reflConj γ w (slash γ q) = -slash γ q := by
    have e1 : q = I • fun i => (w i : ℂ) := by
      funext i; simp [q, w, extMom, mul_sub]
    have e2 : reflIdx w q = -q := by
      rw [e1, reflIdx_smul, reflIdx_ofReal, reflE_self]
      funext i; simp
    rw [reflConj_slash h hw, e2]
    simp [slash, Finset.sum_neg_distrib]
  -- the reflected and reversed decomposition
  have hρT : (fun a => ρ (T a)) = (fun a => F₁ • γ a)
      + (fun a => (F₂ / 2 * (1 / (2 * I))) • (γ a * slash γ q - slash γ q * γ a))
      + fun a => (H * (n a - restVec a)) • (1 : A) := by
    funext a
    simp only [hT, sigmaQ, map_add, map_sub, map_smul, hρ.map_one, hρ.map_mul, hρ.map_gamma,
      hρ.map_slash, Pi.add_apply, smul_smul]
    module
  have hH : reflIdx w (fun a => H * ((n a : ℂ) - (restVec a : ℂ))) = fun μ =>
      -H * ((n μ : ℂ) - (restVec μ : ℂ)) := by
    have e : (fun a => H * ((n a : ℂ) - (restVec a : ℂ))) = H • fun a => (w a : ℂ) := by
      funext a; simp [w]
    rw [e, reflIdx_smul, reflIdx_ofReal, reflE_self]
    funext μ; simp [w]; ring
  have key : ∀ μ, reflConj γ w (reflIdx w (fun a => ρ (T a)) μ)
      = F₁ • γ μ - (F₂ / 2) • sigmaQ γ q μ + (-H * (n μ - restVec μ)) • 1 := fun μ => by
    rw [hρT, reflIdx_add, reflIdx_add]
    simp only [Pi.add_apply]
    rw [show (fun a => F₁ • γ a) = F₁ • γ from rfl, reflIdx_smul, reflIdx_commutator,
      reflIdx_smul_const, hH]
    simp only [Pi.smul_apply, map_add, map_smul, map_sub, reflConj_mul h hw, reflConj_one h hw, hq,
      ← reflConj_gamma h hw, reflConj_reflConj h hw, sigmaQ]
    simp only [mul_neg, neg_mul, smul_smul]
    module
  intro μ
  have ρP : ρ P = P := hρ.map_shellProj n
  have ρPe : ρ Pe = Pe := hρ.map_shellProj restVec
  have hX' : ∀ a, Pe * ρ (X a) * P = Pe * ρ (T a) * P := fun a => by
    have e := congrArg ρ (hX a)
    rw [hρ.map_mul, hρ.map_mul, hρ.map_mul, hρ.map_mul, ρP, ρPe] at e
    simpa only [mul_assoc] using e
  calc P * reflConj γ w (reflIdx w (fun a => ρ (X a)) μ) * Pe
      = reflConj γ w (Pe * reflIdx w (fun a => ρ (X a)) μ * P) := by
        rw [reflConj_mul h hw, reflConj_mul h hw, φPe, φP]
    _ = reflConj γ w (Pe * reflIdx w (fun a => ρ (T a)) μ * P) := by
        rw [← congrFun (reflIdx_mul_mul Pe P _) μ, ← congrFun (reflIdx_mul_mul Pe P _) μ]
        simp only [hX']
    _ = P * (F₁ • γ μ - (F₂ / 2) • sigmaQ γ q μ + (-H * (n μ - restVec μ)) • 1) * Pe := by
        rw [reflConj_mul h hw, reflConj_mul h hw, φPe, φP, key]

/-- Half a vertex plus its mirror image has the magnetic moment of the vertex. -/
theorem IsMagneticMoment.add_mirror (h : EuclideanGamma γ) (hρ : Reversal γ ρ)
    {X V : ℝ → E4 → Fin 4 → A} {m : ℂ} (hX : IsMagneticMoment γ X m)
    (hV : ∀ᶠ n in softLimit, ∀ᶠ L in atTop, ∀ μ, V L n μ = (1 / 2 : ℂ) • X L n μ
      + reflConj γ (n - restVec) (reflIdx (n - restVec) (fun a => ρ ((1 / 2 : ℂ) • X L n a)) μ)) :
    IsMagneticMoment γ V m := by
  obtain ⟨F₂, G, h1, h2⟩ := hX
  refine ⟨F₂, G, ?_, h2⟩
  filter_upwards [h1, hV, self_mem_nhdsWithin] with n ⟨hn, ht⟩ hVn ⟨hn1, hne⟩
  refine ⟨?_, ht⟩
  filter_upwards [hn, hVn] with L ⟨F₁, H, hF⟩ hVL
  have hc := (hF.smul (1 / 2)).add ((hF.smul (1 / 2)).mirror h hρ hn1 hne)
  refine ⟨1 / 2 * F₁ + 1 / 2 * F₁, 1 / 2 * H + -(1 / 2 * H), ?_⟩
  rw [show V L n = _ from funext hVL]
  convert hc using 1
  ring

end FormFactors

/-! ## The mirror image in the frame of the magnetic moment -/

section Frame

variable [CompleteSpace A] {ρ : A →L[ℂ] A} {n : E4}

omit [CompleteSpace A] in
lemma tendsto_reflIdx (w : E4) {ι : Type*} {l : Filter ι} {X : ι → Fin 4 → A} {Y : Fin 4 → A}
    (hX : ∀ a, Tendsto (fun t => X t a) l (𝓝 (Y a))) (μ : Fin 4) :
    Tendsto (fun t => reflIdx w (X t) μ) l (𝓝 (reflIdx w Y μ)) :=
  (hX μ).sub ((tendsto_finsetSum _ fun a _ => (hX a).const_smul _).const_smul _)

omit [CompleteSpace A] in
lemma integrable_reflIdx (w : E4) {X : E4 → Fin 4 → A} (hX : ∀ a, Integrable fun l => X l a)
    (μ : Fin 4) : Integrable fun l => reflIdx w (X l) μ :=
  (hX μ).sub ((integrable_finsetSum _ fun a _ => (hX a).fun_smul _).fun_smul _)

/-- **The mirror image of IIc between `i n` and the electron at rest** is diagram IIc with the
electrons exchanged, read backwards and reflected. -/
theorem amplitudeMirror_extMom (h : EuclideanGamma γ) (hρ : Reversal γ ρ)
    (hρρ : ∀ x, ρ (ρ x) = x) (hl : 0 < lam) (hM : lam ≤ M) (hn : ‖n‖ = 1) (hne : n ≠ restVec)
    (e hc : ℝ) (k : E4) (μ : Fin 4) :
    amplitudeMirror e hc γ 1 lam M (extMom n) (extMom restVec) k μ
      = reflConj γ (n - restVec) (reflIdx (n - restVec)
          (fun a => ρ (amplitudeReg e hc γ 1 lam M (extMom n) (reflE (n - restVec) k) a)) μ) := by
  set w := n - restVec
  have hw : w ≠ 0 := sub_ne_zero.2 hne
  have hnn : ‖n‖ = ‖restVec‖ := by rw [hn, norm_restVec]
  have r1 : reflIdx w (extMom n) = mom 1 0 := by
    rw [reflIdx_extMom, reflE_sub_left hnn, extMom_restVec]
  have r2 : reflIdx w (extMom restVec) = extMom n := by
    rw [reflIdx_extMom, reflE_sub_right hnn]
  have hi : ∀ a, Integrable (vertexIntegrandP γ 1 lam M (reflIdx w (extMom n))
      (reflIdx w (extMom n) - fun i => ((reflE w k) i : ℂ)) a) := fun a => by
    have e0 : vertexIntegrandP γ 1 lam M (reflIdx w (extMom n))
        (reflIdx w (extMom n) - fun i => ((reflE w k) i : ℂ)) a
        = vertexIntegrand γ 1 lam M 0 (0 - reflE w k) a := by
      funext l; rw [r1, mom_sub_ofReal, vertexIntegrandP_mom]
    rw [e0]
    exact integrable_vertexIntegrand γ one_pos hl hM 0 _ a
  have cov := reflConj_amplitudeMirror (e := e) (hc := hc) h hw (extMom n) (extMom restVec) k hi μ
  rw [r1, r2] at cov
  have hm : amplitudeMirror e hc γ 1 lam M (mom 1 0) (extMom n) (reflE w k)
      = fun a => ρ (amplitudeReg e hc γ 1 lam M (extMom n) (reflE w k) a) := by
    funext a
    rw [amplitudeMirror_mom, ← hρ.map_amplitudeMirrorReg one_pos hl hM, hρρ]
  rw [hm] at cov
  rw [← cov, reflConj_reflConj h hw]

/-- **Diagram IIc with its mirror image**, between `i n` and the electron at rest, when the regulator
of the inner vertex is removed. -/
theorem tendsto_amplitudeReg_add_amplitudeMirror (h : EuclideanGamma γ) (hρ : Reversal γ ρ)
    (hρρ : ∀ x, ρ (ρ x) = x) (hl : 0 < lam) (hn : ‖n‖ = 1) (hne : n ≠ restVec) (e hc : ℝ)
    (k : E4) (μ : Fin 4) :
    Tendsto (fun M => amplitudeReg e hc γ 1 lam M (extMom n) k μ
        + amplitudeMirror e hc γ 1 lam M (extMom n) (extMom restVec) k μ) atTop
      (𝓝 ((prefactor42 e hc / 2) • integrand42 γ (-1) 1 lam (extMom n) k μ
        + reflConj γ (n - restVec) (reflIdx (n - restVec) (fun a => ρ ((prefactor42 e hc / 2)
            • integrand42 γ (-1) 1 lam (extMom n) (reflE (n - restVec) k) a)) μ))) := by
  have hp : (I * e * fineStructure e hc ^ 2 / (8 * Real.pi ^ 4 * hc) * (2 * Real.pi) ^ 4 : ℂ)
      = prefactor42 e hc / 2 := by rw [prefactor42]; ring
  have ht : ∀ k' a, Tendsto (fun M => amplitudeReg e hc γ 1 lam M (extMom n) k' a) atTop
      (𝓝 ((prefactor42 e hc / 2) • integrand42 γ (-1) 1 lam (extMom n) k' a)) := fun k' a => by
    rw [← hp]; exact tendsto_amplitudeReg h one_pos hl e hc _ k' a
  refine (ht k μ).add (Tendsto.congr' ((eventually_ge_atTop lam).mono fun M hM =>
    (amplitudeMirror_extMom h hρ hρρ hl hM hn hne e hc k μ).symm) ?_)
  exact ((reflConj γ (n - restVec)).continuous.tendsto _).comp
    (tendsto_reflIdx _ (fun a => (ρ.continuous.tendsto _).comp (ht _ a)) μ)

end Frame

/-! ## The magnetic moment -/

section Moment

variable [CompleteSpace A] {ρ : A →L[ℂ] A} {n : E4} {L : ℝ}

omit [CompleteSpace A] in
/-- The factor of the outer regulator times the integrand of (42) is the integrand of
`KarplusKroll.vertexIIc`. -/
private lemma regFactor_smul_integrand42 (hl : 0 < lam) (hL : lam ≤ L) (n k : E4) (μ : Fin 4) :
    (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • integrand42 γ (-1) 1 lam (extMom n) k μ
      = photonReg lam L k • ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
        (u : ℂ) • ∑ ν, electronLine γ 1 (extMom n) k μ ν * bracket γ (-1) 1 lam (-k) 0 ν u v := by
  have hL0 : 0 < L := hl.trans_le hL
  have h1 : ‖k‖ ^ 2 + lam ^ 2 ≠ 0 := by positivity
  have h2 : ‖k‖ ^ 2 + L ^ 2 ≠ 0 := by positivity
  rw [integrand42, smul_smul, ← ofReal_inv, ← ofReal_mul]
  congr 1
  rw [photonReg]
  congr 1
  field_simp
  ring

private lemma integrable_regFactor (hl : 0 < lam) (hL : lam ≤ L) (hn : ‖n‖ = 1) (μ : Fin 4) :
    Integrable fun k : E4 =>
      (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • integrand42 γ (-1) 1 lam (extMom n) k μ := by
  simp only [regFactor_smul_integrand42 hl hL]
  exact integrable_vertexIIc hl hL hn μ

/-- **A vertex function and its mirror image after the integral over `k`.** If `I ∫ F_a` is `Q`
times half the vertex `V_a`, then the integral of `F` plus its reflected and reversed image is `Q`
times half of `V` plus the mirror image of that half. -/
theorem integral_add_mirror_of (h : EuclideanGamma γ) (ρ : A →L[ℂ] A) (hne : n ≠ restVec)
    {F : E4 → Fin 4 → A} (hF : ∀ a, Integrable fun k => F k a) {Q : ℂ} {V : Fin 4 → A}
    (hV : ∀ a, I • ∫ k, F k a = Q • ((1 / 2 : ℂ) • V a)) (μ : Fin 4) :
    I • ∫ k : E4, (F k μ + reflConj γ (n - restVec)
        (reflIdx (n - restVec) (fun a => ρ (F (reflE (n - restVec) k) a)) μ))
      = Q • ((1 / 2 : ℂ) • V μ
        + reflConj γ (n - restVec) (reflIdx (n - restVec) (fun a => ρ ((1 / 2 : ℂ) • V a)) μ)) := by
  set w := n - restVec
  have hw : w ≠ 0 := sub_ne_zero.2 hne
  have hmp := (reflE w).measurePreserving
  have hme := (reflE w).toHomeomorph.measurableEmbedding
  have hR : ∀ a, Integrable fun k => F (reflE w k) a := fun a =>
    (hmp.integrable_comp_emb hme).2 (hF a)
  have hFR : ∀ a, Integrable fun k => ρ (F (reflE w k) a) := fun a => ρ.integrable_comp (hR a)
  rw [integral_add (hF μ) ((reflConj γ w).integrable_comp (integrable_reflIdx w hFR μ))]
  have e2 : ∫ k, reflConj γ w (reflIdx w (fun a => ρ (F (reflE w k) a)) μ)
      = reflConj γ w (reflIdx w (fun a => ρ (∫ k, F k a)) μ) := by
    have hc : ∫ k, reflConj γ w (reflIdx w (fun a => ρ (F (reflE w k) a)) μ)
        = reflConj γ w (∫ k, reflIdx w (fun a => ρ (F (reflE w k) a)) μ) :=
      (reflConjEquiv h hw).integral_comp_comm (μ := volume) _
    rw [hc, integral_reflIdx hFR]
    congr 2; funext a
    rw [ρ.integral_comp_comm (hR a), hmp.integral_comp hme (fun k => F k a)]
  rw [e2]
  have e4 : I • reflConj γ w (reflIdx w (fun a => ρ (∫ k, F k a)) μ)
      = Q • reflConj γ w (reflIdx w (fun a => ρ ((1 / 2 : ℂ) • V a)) μ) := by
    rw [← map_smul, ← map_smul]
    congr 1
    calc I • reflIdx w (fun a => ρ (∫ k, F k a)) μ
        = reflIdx w (I • fun a => ρ (∫ k, F k a)) μ := by rw [reflIdx_smul]; rfl
      _ = reflIdx w (Q • fun a => ρ ((1 / 2 : ℂ) • V a)) μ := by
          congr 1; funext a; simp only [Pi.smul_apply]; rw [← map_smul, ← map_smul, hV]
      _ = Q • reflIdx w (fun a => ρ ((1 / 2 : ℂ) • V a)) μ := by
          rw [reflIdx_smul]; rfl
  rw [smul_add, hV, e4, smul_add]

/-- The factor of the outer regulator is invariant under the reflection. -/
lemma regFactor_reflE (w : E4) (L lam : ℝ) (k : E4) :
    (((L ^ 2 - lam ^ 2) / (‖reflE w k‖ ^ 2 + L ^ 2) : ℝ) : ℂ)
      = (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) := by
  simp only [LinearIsometryEquiv.norm_map]

omit [CompleteSpace A] in
/-- Moving the factor of the outer regulator into the mirror image. -/
lemma regFactor_smul_mirror (ρ : A →L[ℂ] A) (w : E4) (L lam : ℝ) (c : ℂ)
    (X : E4 → Fin 4 → A) (k : E4) (μ : Fin 4) :
    (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • (c • X k μ
      + reflConj γ w (reflIdx w (fun a => ρ (c • X (reflE w k) a)) μ))
      = c • ((((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • X k μ)
        + reflConj γ w (reflIdx w (fun a => ρ (c • ((((L ^ 2 - lam ^ 2)
          / (‖reflE w k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • X (reflE w k) a))) μ) := by
  have e : (fun a => ρ (c • ((((L ^ 2 - lam ^ 2) / (‖reflE w k‖ ^ 2 + L ^ 2) : ℝ) : ℂ)
      • X (reflE w k) a))) = (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ)
        • fun a => ρ (c • X (reflE w k) a) := by
    funext a; simp only [regFactor_reflE, Pi.smul_apply, smul_comm c, map_smul]
  rw [e, reflIdx_smul, Pi.smul_apply, map_smul, smul_add, smul_comm _ c]

/-- **IIc with its mirror image after the integral over `k`**: half the vertex of IIc plus the
mirror image of that half, in units of `(α/π)²` times the vertex of lowest order. -/
theorem integral_add_mirror (h : EuclideanGamma γ) (ρ : A →L[ℂ] A) (hl : 0 < lam)
    (hL : lam ≤ L) (hn : ‖n‖ = 1) (hne : n ≠ restVec) (e hc : ℝ) (μ : Fin 4) :
    I • ∫ k : E4, (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) •
        ((prefactor42 e hc / 2) • integrand42 γ (-1) 1 lam (extMom n) k μ
        + reflConj γ (n - restVec) (reflIdx (n - restVec) (fun a => ρ ((prefactor42 e hc / 2)
            • integrand42 γ (-1) 1 lam (extMom n) (reflE (n - restVec) k) a)) μ))
      = (prefactorDirac e hc * ((fineStructure e hc / Real.pi) ^ 2 : ℝ))
        • ((1 / 2 : ℂ) • vertexIIc γ lam L n μ + reflConj γ (n - restVec) (reflIdx (n - restVec)
            (fun a => ρ ((1 / 2 : ℂ) • vertexIIc γ lam L n a)) μ)) := by
  simp only [regFactor_smul_mirror]
  refine integral_add_mirror_of h ρ hne (F := fun k a => (prefactor42 e hc / 2)
    • ((((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • integrand42 γ (-1) 1 lam (extMom n) k a))
    (fun a => (integrable_regFactor hl hL hn a).fun_smul _) (fun a => ?_) μ
  rw [integral_smul]
  calc I • ((prefactor42 e hc / 2) • ∫ k : E4, (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ)
        • integrand42 γ (-1) 1 lam (extMom n) k a)
      = (1 / 2 : ℂ) • (prefactor42 e hc • I • ∫ k : E4,
        (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ)
          • integrand42 γ (-1) 1 lam (extMom n) k a) := by
        simp only [smul_smul]; congr 1; ring
    _ = _ := by rw [prefactor42_smul_integral γ hl e hc L n a, smul_comm]

omit [CompleteSpace A] in
/-- The unit `(α/π)²` times the vertex of lowest order is not zero. -/
lemma prefactorDirac_mul_ne_zero {e hc : ℝ} (he : e ≠ 0) (hhc : hc ≠ 0) :
    prefactorDirac e hc * ((fineStructure e hc / Real.pi) ^ 2 : ℝ) ≠ 0 := by
  have hα : fineStructure e hc / Real.pi ≠ 0 := by
    unfold fineStructure
    exact div_ne_zero (div_ne_zero (pow_ne_zero 2 he)
      (mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) hhc)) Real.pi_ne_zero
  have hD : prefactorDirac e hc ≠ 0 := by simp [prefactorDirac, he, hhc, Real.pi_ne_zero]
  exact mul_ne_zero hD (ofReal_ne_zero.2 (pow_ne_zero 2 hα))

/-- **The magnetic moment of diagram IIc with its mirror image.** Let `g n k` be the limit, for
`M → ∞`, of the two graphs of IIc between the outgoing electron `i n` and the incoming electron at
rest. Then the vertex `∫ d⁴k g` with the outer regulator, in units of `(α/π)²` times the vertex of
lowest order, has the magnetic moment of `KarplusKroll.vertexIIc`. -/
theorem isMagneticMoment_IIc_add_mirror (h : EuclideanGamma γ) (hρ : Reversal γ ρ)
    (hρρ : ∀ x, ρ (ρ x) = x) (hl : 0 < lam) {e hc : ℝ} (he : e ≠ 0) (hhc : hc ≠ 0)
    {g : E4 → E4 → Fin 4 → A}
    (hg : ∀ n, ‖n‖ = 1 → n ≠ restVec → ∀ k μ, Tendsto (fun M => amplitudeReg e hc γ 1 lam M
      (extMom n) k μ + amplitudeMirror e hc γ 1 lam M (extMom n) (extMom restVec) k μ) atTop
        (𝓝 (g n k μ))) :
    IsMagneticMoment γ (fun L n μ => (prefactorDirac e hc * ((fineStructure e hc / Real.pi) ^ 2 : ℝ))⁻¹
      • I • ∫ k : E4, (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • g n k μ)
      (momentIIc lam : ℂ) := by
  have hQ := prefactorDirac_mul_ne_zero he hhc
  refine (isMagneticMoment_IIc h hl).add_mirror h hρ ?_
  filter_upwards [self_mem_nhdsWithin] with n ⟨hn, hne⟩
  filter_upwards [eventually_ge_atTop lam] with L hL μ
  have hg' : ∀ k, g n k μ = (prefactor42 e hc / 2) • integrand42 γ (-1) 1 lam (extMom n) k μ
      + reflConj γ (n - restVec) (reflIdx (n - restVec) (fun a => ρ ((prefactor42 e hc / 2)
          • integrand42 γ (-1) 1 lam (extMom n) (reflE (n - restVec) k) a)) μ) := fun k =>
    tendsto_nhds_unique (hg n hn hne k μ)
      (tendsto_amplitudeReg_add_amplitudeMirror h hρ hρρ hl hn hne e hc k μ)
  simp only [hg']
  rw [integral_add_mirror h ρ hl hL hn hne e hc μ, smul_smul, inv_mul_cancel₀ hQ, one_smul]

end Moment

/-! ## Dirac matrices -/

section Dirac

open scoped Matrix.Norms.Operator

private instance : CompleteSpace (Matrix (Fin 4) (Fin 4) ℂ) := FiniteDimensional.completeSpace ℂ _

/-- Reading backwards twice is the identity. -/
lemma diracReversal_diracReversal (X : Matrix (Fin 4) (Fin 4) ℂ) :
    diracReversal (diracReversal X) = X := by
  have hT : reversalMatrix.transpose = -reversalMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [reversalMatrix]
  have hCC : reversalMatrix * reversalMatrix = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [reversalMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  have hC : ∀ Y : Matrix (Fin 4) (Fin 4) ℂ, reversalMatrix * (reversalMatrix * Y) = -Y := by
    intro Y
    rw [← Matrix.mul_assoc, hCC, Matrix.neg_mul, Matrix.one_mul]
  simp only [diracReversal_apply, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose, hT, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, hC]
  rw [hCC, Matrix.mul_neg, Matrix.mul_one, neg_neg]

/-- **The magnetic moment of diagram IIc with its mirror image** in units of `(α/π)²`, for Dirac
matrices: the two graphs between the outgoing electron `i n` and the incoming electron at rest,
evaluated from the Feynman rules, give the value of Petermann. -/
theorem magneticMoment_IIc_add_mirror_dirac :
    ∃ m : ℝ → ℝ, (∀ lam, 0 < lam → ∀ e hc : ℝ, e ≠ 0 → hc ≠ 0 →
      ∀ g : E4 → E4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ,
      (∀ n, ‖n‖ = 1 → n ≠ restVec → ∀ k μ, Tendsto (fun M =>
        amplitudeReg e hc diracGamma 1 lam M (extMom n) k μ
          + amplitudeMirror e hc diracGamma 1 lam M (extMom n) (extMom restVec) k μ) atTop
        (𝓝 (g n k μ))) →
      IsMagneticMoment diracGamma (fun L n μ =>
        (prefactorDirac e hc * ((fineStructure e hc / Real.pi) ^ 2 : ℝ))⁻¹
          • I • ∫ k : E4, (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • g n k μ)
        (m lam : ℂ)) ∧
      Tendsto (fun lam => m lam + 1 / 2 * Real.log (lam ^ 2)) (𝓝[>] 0)
        (𝓝 (-67 / 24 + Real.pi ^ 2 / 18 + Real.pi ^ 2 / 3 * Real.log 2
          - 1 / 2 * (riemannZeta 3).re)) :=
  ⟨momentIIc, fun _ hl _ _ he hhc _ hg => isMagneticMoment_IIc_add_mirror euclideanGamma_diracGamma
    reversal_diracGamma diracReversal_diracReversal hl he hhc hg, by
      rw [← Real.li3_one]; exact tendsto_momentIIc⟩

end Dirac

end KarplusKroll
