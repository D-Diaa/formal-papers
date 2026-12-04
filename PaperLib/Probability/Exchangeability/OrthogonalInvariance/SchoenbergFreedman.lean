module

public import PaperLib.Probability.Exchangeability.OrthogonalInvariance.Basic
public import TauCeti.Probability.DeFinetti.Correspondence
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.MeasureTheory.Function.AEEqOfLIntegral.Mul
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Schoenberg--Freedman Scale-Mixture Representation and Finite-Dimensional Sphere Sharpness

Building on the Euclidean orthogonal actions, centered Gaussian scale mixtures, and Maxwell's
rotational characterization in
`PaperLib.Probability.Exchangeability.OrthogonalInvariance.Basic`, this module proves the
Schoenberg--Freedman representation and bijection on $\mathbb{R}^{\mathbb{N}}$, the leptokurtic
fourth-moment inequality and Rademacher separation witness, and finite-dimensional sharpness via
uniform surface measures on Euclidean unit spheres.

## Main declarations

* `PaperLib.ProbabilityTheory.isOrthogonallyInvariantTupleLaw_pi_gaussianReal`,
  `PaperLib.ProbabilityTheory.isOrthogonallyInvariantTupleLaw_finiteGaussianScaleMixture`,
  `PaperLib.ProbabilityTheory.isOrthogonallyInvariantLaw_gaussianScaleMixture`,
  `PaperLib.ProbabilityTheory.gaussianScaleMixture_injective`: orthogonal invariance and
  injectivity of centered Gaussian scale mixtures.
* `PaperLib.ProbabilityTheory.isOrthogonallyInvariantLaw_iff_existsUnique_gaussianScaleMixture`,
  `PaperLib.ProbabilityTheory.isOrthogonallyInvariantLaw_iff_exists_gaussianScaleMixture`,
  `PaperLib.ProbabilityTheory.gaussianScaleMixtureEquiv`,
  `PaperLib.ProbabilityTheory.isOrthogonallyInvariantProcess_iff_existsUnique_gaussianScaleMixture`:
  Schoenberg--Freedman representation and bundled bijection with `ProbabilityMeasure ℝ≥0`.
* `PaperLib.ProbabilityTheory.IsOrthogonallyInvariantLaw` and
  `PaperLib.ProbabilityTheory.IsOrthogonallyInvariantProcess` fourth-moment bounds
  (`three_mul_sq_integral_sq_le_integral_pow_four`),
  `PaperLib.ProbabilityTheory.rademacherProductLaw`,
  `PaperLib.ProbabilityTheory.not_isOrthogonallyInvariantLaw_rademacherProductLaw`: leptokurtic
  fourth-moment bound `3 * (𝔼[X_0^2])^2 ≤ 𝔼[X_0^4]` and symmetric Rademacher product separation
  witness.
* `PaperLib.ProbabilityTheory.uniformSphereTupleLaw`,
  `PaperLib.ProbabilityTheory.isOrthogonallyInvariantTupleLaw_uniformSphereTupleLaw`,
  `PaperLib.ProbabilityTheory.uniformSphereTupleLaw_unitSphere`,
  `PaperLib.ProbabilityTheory.finiteGaussianScaleMixture_unitSphere`,
  `PaperLib.ProbabilityTheory.uniformSphereTupleLaw_ne_finiteGaussianScaleMixture`,
  `PaperLib.ProbabilityTheory.not_exists_isOrthogonallyInvariantLaw_map_prefix_eq`:
  finite-dimensional sharpness on Euclidean unit spheres `S^{d-1}` (`d ≥ 1`).
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open Complex (I)
open scoped ENNReal NNReal RealInnerProductSpace ComplexConjugate Topology

namespace PaperLib.ProbabilityTheory

/-! ### Schoenberg--Freedman Representation of Orthogonally Invariant Sequences -/

section SchoenbergFreedman

private lemma measurable_pi_gaussianReal (n : ℕ) :
    Measurable fun v : ℝ≥0 ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 v := by
  simpa [ProbabilityMeasure.toMeasure_pi] using
    TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure (m := n)
      centeredGaussianKernel measurable_centeredGaussianKernel

/-- Every finite centered Gaussian product law `N(0, v)^{⊗n}` on `Fin n → ℝ` is orthogonally
invariant. -/
theorem isOrthogonallyInvariantTupleLaw_pi_gaussianReal (n : ℕ) (v : ℝ≥0) :
    IsOrthogonallyInvariantTupleLaw (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v) := by
  intro U
  refine (MeasurableEquiv.toLp 2 (Fin n → ℝ)).map_measurableEquiv_injective ?_
  let ν : Measure (EuclideanSpace ℝ (Fin n)) :=
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v).map (WithLp.toLp 2)
  have hchar_ν : ∀ w : EuclideanSpace ℝ (Fin n),
      MeasureTheory.charFun ν w = Complex.exp ((-(v : ℝ) * ‖w‖ ^ 2 / 2 : ℝ) : ℂ) := by
    intro w; dsimp [ν]; rw [charFun_pi]; simp_rw [charFun_gaussianReal]; rw [← Complex.exp_sum]
    congr 1
    have hnorm := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℝ) w
    simp only [Real.norm_eq_abs, sq_abs] at hnorm
    have hcast := congrArg (fun r : ℝ ↦ -(v : ℂ) * (r : ℂ) / 2) hnorm
    push_cast at hcast ⊢
    rw [hcast, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have htoLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
  have hmap_U :
      ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 v).map (euclideanTupleAct U)).map
          (MeasurableEquiv.toLp 2 (Fin n → ℝ)) = ν.map U := by
    rw [MeasurableEquiv.coe_toLp, Measure.map_map htoLp (measurable_euclideanTupleAct U),
      Measure.map_map U.continuous.measurable htoLp]; rfl
  rw [hmap_U, MeasurableEquiv.coe_toLp]
  refine Measure.ext_of_charFun <| funext fun w ↦ ?_
  rw [charFun_apply, integral_map U.continuous.measurable.aemeasurable (by fun_prop),
    show (fun x : EuclideanSpace ℝ (Fin n) ↦ Complex.exp ((inner ℝ (U x) w : ℂ) * I)) =
      fun x ↦ Complex.exp ((inner ℝ x (U.symm w) : ℂ) * I) from funext fun x ↦ by
        rw [U.inner_map_eq_flip],
    ← charFun_apply, hchar_ν (U.symm w), hchar_ν w, U.symm.norm_map]

/-- Every finite Gaussian scale mixture `finiteGaussianScaleMixture n σ` is orthogonally invariant.
-/
theorem isOrthogonallyInvariantTupleLaw_finiteGaussianScaleMixture (n : ℕ) (σ : Measure ℝ≥0) :
    IsOrthogonallyInvariantTupleLaw (finiteGaussianScaleMixture n σ) := by
  intro U
  rw [finiteGaussianScaleMixture_def,
    Measure.map_bind (measurable_pi_gaussianReal n).aemeasurable
      (measurable_euclideanTupleAct U).aemeasurable]
  congr 1; funext v; exact isOrthogonallyInvariantTupleLaw_pi_gaussianReal n v U

/-- Every infinite Gaussian scale mixture `gaussianScaleMixture σ` is an orthogonally invariant
path law on `ℕ → ℝ`. -/
theorem isOrthogonallyInvariantLaw_gaussianScaleMixture (σ : Measure ℝ≥0) :
    IsOrthogonallyInvariantLaw (gaussianScaleMixture σ) := fun n ↦ by
  rw [map_prefix_gaussianScaleMixture]
  exact isOrthogonallyInvariantTupleLaw_finiteGaussianScaleMixture n σ

/-- Injectivity of `gaussianScaleMixture` on `ProbabilityMeasure ℝ≥0`. -/
theorem gaussianScaleMixture_injective :
    Function.Injective (fun σ : ProbabilityMeasure ℝ≥0 ↦ gaussianScaleMixture (σ : Measure ℝ≥0)) :=
  by
  intro σ₁ σ₂ h
  let π₁ : ProbabilityMeasure (ProbabilityMeasure ℝ) :=
    ⟨(σ₁ : Measure ℝ≥0).map centeredGaussianKernel, inferInstance⟩
  let π₂ : ProbabilityMeasure (ProbabilityMeasure ℝ) :=
    ⟨(σ₂ : Measure ℝ≥0).map centeredGaussianKernel, inferInstance⟩
  have hbary : TauCeti.Probability.deFinettiEquiv π₁ = TauCeti.Probability.deFinettiEquiv π₂ := by
    apply Subtype.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [TauCeti.Probability.deFinettiEquiv_apply_coe, TauCeti.Probability.deFinettiEquiv_apply_coe]
    simpa [π₁, π₂, gaussianScaleMixture_def] using h
  have hmix : (σ₁ : Measure ℝ≥0).map centeredGaussianKernel =
      (σ₂ : Measure ℝ≥0).map centeredGaussianKernel :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.Probability.deFinettiEquiv.injective hbary)
  have hread := congrArg (Measure.map gaussianScaleReadout) hmix
  rw [Measure.map_map measurable_gaussianScaleReadout measurable_centeredGaussianKernel,
    Measure.map_map measurable_gaussianScaleReadout measurable_centeredGaussianKernel,
    show gaussianScaleReadout ∘ centeredGaussianKernel = id from
      funext gaussianScaleReadout_centeredGaussianKernel] at hread
  simp only [Measure.map_id] at hread
  exact ProbabilityMeasure.toMeasure_injective hread

private def blockRotFour (θ₁ θ₂ : ℝ) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := by
  let fwdL : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun u ↦ WithLp.toLp 2
        ![Real.cos θ₁ * u.ofLp 0 + Real.sin θ₁ * u.ofLp 1,
          -Real.sin θ₁ * u.ofLp 0 + Real.cos θ₁ * u.ofLp 1,
          Real.cos θ₂ * u.ofLp 2 + Real.sin θ₂ * u.ofLp 3,
          -Real.sin θ₂ * u.ofLp 2 + Real.cos θ₂ * u.ofLp 3]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp <;> ring }
  refine LinearIsometry.toLinearIsometryEquiv { toLinearMap := fwdL, norm_map' := fun u ↦ ?_ } rfl
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, fwdL]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  dsimp only [Matrix.cons_val]
  linear_combination (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * Real.cos_sq_add_sin_sq θ₁ +
    (u.ofLp 2 ^ 2 + u.ofLp 3 ^ 2) * Real.cos_sq_add_sin_sq θ₂

private theorem pi_fin_four_pair_event (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {B₁ B₂ : Set (ℝ × ℝ)} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    (Measure.pi fun _ : Fin 4 ↦ Q) {x : Fin 4 → ℝ | (x 0, x 1) ∈ B₁ ∧ (x 2, x 3) ∈ B₂} =
      (Q.prod Q) B₁ * (Q.prod Q) B₂ := by
  have mp0 := measurePreserving_eval (fun _ : Fin 1 ↦ Q) 0
  have mp1 := measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ Q) 0
  have mp2 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ Q) 0
  have mp3 := measurePreserving_piFinSuccAbove (fun _ : Fin 4 ↦ Q) 0
  have mp12 : MeasurePreserving (fun y : Fin 2 → ℝ ↦ (y 0, y 1))
      (Measure.pi fun _ : Fin 2 ↦ Q) (Q.prod Q) := by
    convert ((MeasurePreserving.id Q).prod mp0).comp mp1 using 1
    ext y <;> simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]
  have mp23 : MeasurePreserving (fun y : Fin 3 → ℝ ↦ (y 0, (y 1, y 2)))
      (Measure.pi fun _ : Fin 3 ↦ Q) (Q.prod (Q.prod Q)) := by
    convert ((MeasurePreserving.id Q).prod mp12).comp mp2 using 1
    ext y <;> simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]
  have mp34 : MeasurePreserving (fun x : Fin 4 → ℝ ↦ (x 0, (x 1, (x 2, x 3))))
      (Measure.pi fun _ : Fin 4 ↦ Q) (Q.prod (Q.prod (Q.prod Q))) := by
    convert ((MeasurePreserving.id Q).prod mp23).comp mp3 using 1
    ext x <;> simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]
  have mpassoc := (MeasureTheory.measurePreserving_prodAssoc Q Q (Q.prod Q)).symm.comp mp34
  have hev : {x : Fin 4 → ℝ | (x 0, x 1) ∈ B₁ ∧ (x 2, x 3) ∈ B₂} =
      (MeasurableEquiv.prodAssoc.symm ∘ fun x : Fin 4 → ℝ ↦ (x 0, (x 1, (x 2, x 3)))) ⁻¹'
        (B₁ ×ˢ B₂) := rfl
  rw [hev, mpassoc.measure_preimage (hB₁.prod hB₂).nullMeasurableSet, Measure.prod_prod]

private theorem forall_map_rotation_eq_of_rat (P : Measure ℝ) [IsProbabilityMeasure P]
    (hq : ∀ q : ℚ, (P.prod P).map (ContinuousLinearMap.rotation (q : ℝ)) = P.prod P) :
    ∀ θ : ℝ, (P.prod P).map (ContinuousLinearMap.rotation θ) = P.prod P := by
  intro θ
  refine (MeasurableEquiv.toLp 2 (ℝ × ℝ)).map_measurableEquiv_injective ?_
  refine Measure.ext_of_charFun <| funext fun w ↦ ?_
  let toE2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ) := WithLp.toLp 2
  have htoE2 : Measurable toE2 := (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable
  let F : ℝ → ℂ := fun α ↦ MeasureTheory.charFun
    (((P.prod P).map (ContinuousLinearMap.rotation α : ℝ × ℝ →L[ℝ] ℝ × ℝ)).map toE2) w
  have hF_eq : F = fun α ↦ ∫ p : ℝ × ℝ,
      Complex.exp ((((Real.cos α * p.1 + Real.sin α * p.2) * w.ofLp.1 +
        (-Real.sin α * p.1 + Real.cos α * p.2) * w.ofLp.2 : ℝ) : ℂ) * I)
        ∂(P.prod P) := by
    funext α
    let rot : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.rotation α
    dsimp [F]
    rw [Measure.map_map htoE2 rot.measurable, charFun_eq_integral_innerProbChar,
      integral_map (htoE2.comp rot.measurable).aemeasurable
        (BoundedContinuousFunction.innerProbChar w).continuous.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [Function.comp_apply, BoundedContinuousFunction.innerProbChar_apply]
    congr 1; congr 1; congr 1
    simp only [toE2, rot, WithLp.prod_inner_apply, ContinuousLinearMap.rotation_apply,
      smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have hw1 : w.fst = w.ofLp.1 := rfl
    have hw2 : w.snd = w.ofLp.2 := rfl
    rw [hw1, hw2]
    ring
  have hF_cont : Continuous F := by
    rw [hF_eq]
    refine continuous_of_dominated (fun α ↦ by fun_prop)
      (fun α ↦ ae_of_all (P.prod P) fun p ↦ by rw [Complex.norm_exp_ofReal_mul_I])
      (integrable_const (1 : ℝ)) (ae_of_all (P.prod P) fun p ↦ by fun_prop)
  let C : ℂ := MeasureTheory.charFun ((P.prod P).map toE2) w
  have hF_rat : (F ∘ (Rat.cast : ℚ → ℝ)) = (fun _ : ℝ ↦ C) ∘ (Rat.cast : ℚ → ℝ) :=
    funext fun q ↦ by simp [F, C, hq q]
  have heq := congrFun (Rat.denseRange_cast.equalizer hF_cont continuous_const hF_rat) θ
  simpa [F, C, toE2, MeasurableEquiv.coe_toLp] using heq

private theorem ae_centeredGaussianKernel_gaussianScaleReadout_eq
    {ρ : ProbabilityMeasure (ℕ → ℝ)}
    (hρ : IsOrthogonallyInvariantLaw (ρ : Measure (ℕ → ℝ))) :
    ∀ᵐ P ∂((TauCeti.Probability.deFinettiEquiv.symm
      ⟨ρ, hρ.exchangeableLaw⟩ : ProbabilityMeasure (ProbabilityMeasure ℝ)) :
        Measure (ProbabilityMeasure ℝ)),
      centeredGaussianKernel (gaussianScaleReadout P) = P := by
  set mix : ProbabilityMeasure (ProbabilityMeasure ℝ) :=
    TauCeti.Probability.deFinettiEquiv.symm ⟨ρ, hρ.exchangeableLaw⟩
  have hρ_bary : (ρ : Measure (ℕ → ℝ)) =
      Measure.deFinettiBarycenter (mix : Measure (ProbabilityMeasure ℝ)) :=
    (TauCeti.Probability.deFinettiBarycenter_deFinettiEquiv_symm ⟨ρ, hρ.exchangeableLaw⟩).symm
  let ρ₄ : Measure (Fin 4 → ℝ) := (ρ : Measure (ℕ → ℝ)).map fun (x : ℕ → ℝ) (i : Fin 4) ↦ x i.val
  have hρ₄_bind : ρ₄ = (mix : Measure (ProbabilityMeasure ℝ)).bind
      fun P ↦ Measure.pi fun _ : Fin 4 ↦ (P : Measure ℝ) := by
    have hproj : Measurable fun (x : ℕ → ℝ) (i : Fin 4) ↦ x i.val :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.val
    dsimp [ρ₄]
    rw [hρ_bary, Measure.deFinettiBarycenter_def,
      Measure.map_bind TauCeti.MeasureTheory.measurable_infinitePi_const.aemeasurable
        hproj.aemeasurable]
    congr 1; funext P; exact TauCeti.MeasureTheory.map_prefixProj_infinitePi_const P 4
  have hmeas_pi4 : Measurable fun P : ProbabilityMeasure ℝ ↦
      Measure.pi fun _ : Fin 4 ↦ (P : Measure ℝ) := by
    simpa [ProbabilityMeasure.toMeasure_pi] using
      TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure (m := 4)
        id measurable_id
  have hmeas_prod : Measurable fun P : ProbabilityMeasure ℝ ↦
      (P : Measure ℝ).prod (P : Measure ℝ) :=
    ProbabilityMeasure.measurable_fun_prod.comp (measurable_id.prodMk measurable_id)
  have hmoment : ∀ (θ₁ θ₂ : ℝ) {B : Set (ℝ × ℝ)}, MeasurableSet B →
      ∫⁻ P, ((P : Measure ℝ).prod (P : Measure ℝ))
          ((ContinuousLinearMap.rotation θ₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ) ⁻¹' B) *
        ((P : Measure ℝ).prod (P : Measure ℝ))
          ((ContinuousLinearMap.rotation θ₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ) ⁻¹' B)
        ∂(mix : Measure (ProbabilityMeasure ℝ)) =
        ρ₄ {x : Fin 4 → ℝ | (x 0, x 1) ∈ B ∧ (x 2, x 3) ∈ B} := by
    intro θ₁ θ₂ B hB
    let A : Set (Fin 4 → ℝ) := {x : Fin 4 → ℝ | (x 0, x 1) ∈ B ∧ (x 2, x 3) ∈ B}
    have hA : MeasurableSet A :=
      (((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) hB).inter
        (((measurable_pi_apply 2).prodMk (measurable_pi_apply 3)) hB)
    have hinv : ρ₄ (euclideanTupleAct (blockRotFour θ₁ θ₂) ⁻¹' A) = ρ₄ A := by
      rw [← Measure.map_apply (measurable_euclideanTupleAct _) hA, hρ 4 (blockRotFour θ₁ θ₂)]
    rw [← hinv, hρ₄_bind,
      Measure.bind_apply ((measurable_euclideanTupleAct _) hA) hmeas_pi4.aemeasurable]
    have hpre : euclideanTupleAct (blockRotFour θ₁ θ₂) ⁻¹' A =
        {x : Fin 4 → ℝ |
          (x 0, x 1) ∈ (ContinuousLinearMap.rotation θ₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ) ⁻¹' B ∧
          (x 2, x 3) ∈ (ContinuousLinearMap.rotation θ₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ) ⁻¹' B} := by
      ext x
      simp [A, euclideanTupleAct_apply, blockRotFour, ContinuousLinearMap.rotation_apply]
    rw [hpre]
    exact (lintegral_congr fun P : ProbabilityMeasure ℝ ↦ pi_fin_four_pair_event (P : Measure ℝ)
      ((ContinuousLinearMap.rotation θ₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ).measurable hB)
      ((ContinuousLinearMap.rotation θ₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ).measurable hB)).symm
  have hrot0_pre : ∀ B : Set (ℝ × ℝ),
      (ContinuousLinearMap.rotation 0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) ⁻¹' B = B := by
    intro B; ext p; simp [ContinuousLinearMap.rotation_apply]
  have hfixed_angle : ∀ θ : ℝ,
      ∀ᵐ (P : ProbabilityMeasure ℝ) ∂(mix : Measure (ProbabilityMeasure ℝ)),
      ((P : Measure ℝ).prod (P : Measure ℝ)).map
        (ContinuousLinearMap.rotation θ : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
        (P : Measure ℝ).prod (P : Measure ℝ) := by
    intro θ
    let rot : ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.rotation θ
    let ν : ProbabilityMeasure ℝ → ProbabilityMeasure (ℝ × ℝ) := fun P ↦
      ⟨((P : Measure ℝ).prod (P : Measure ℝ)).map rot, inferInstance⟩
    let ν' : ProbabilityMeasure ℝ → ProbabilityMeasure (ℝ × ℝ) := fun P ↦
      ⟨(P : Measure ℝ).prod (P : Measure ℝ), inferInstance⟩
    have hae_set : ∀ B : Set (ℝ × ℝ), MeasurableSet B →
        (fun P ↦ (ν P : Measure (ℝ × ℝ)) B) =ᵐ[(mix : Measure (ProbabilityMeasure ℝ))]
          fun P ↦ (ν' P : Measure (ℝ × ℝ)) B := by
      intro B hB
      let f : ProbabilityMeasure ℝ → ℝ≥0∞ :=
        fun P ↦ ((P : Measure ℝ).prod (P : Measure ℝ)) (rot ⁻¹' B)
      let g : ProbabilityMeasure ℝ → ℝ≥0∞ := fun P ↦ ((P : Measure ℝ).prod (P : Measure ℝ)) B
      have hf : Measurable f := (Measure.measurable_coe (rot.measurable hB)).comp hmeas_prod
      have hg : Measurable g := (Measure.measurable_coe hB).comp hmeas_prod
      have hff := hmoment θ θ hB
      have hfg := hmoment θ 0 hB
      have hgg := hmoment 0 0 hB
      simp only [hrot0_pre] at hfg hgg
      have hfinA : ρ₄ {x : Fin 4 → ℝ | (x 0, x 1) ∈ B ∧ (x 2, x 3) ∈ B} ≠ ∞ :=
        measure_ne_top ρ₄ _
      filter_upwards [TauCeti.ae_eq_of_lintegral_mul_eq hf.aemeasurable hg.aemeasurable
        hfinA hff hfg hgg] with P hP
      simpa [ν, ν', f, g, Measure.map_apply rot.measurable hB] using hP
    filter_upwards [ProbabilityMeasure.ae_eq_of_forall_apply_ae_eq hae_set] with P hP
    exact congrArg ProbabilityMeasure.toMeasure hP
  filter_upwards [ae_all_iff.mpr fun q : ℚ ↦ hfixed_angle (q : ℝ)] with P hP
  exact ProbabilityMeasure.toMeasure_injective
    (eq_gaussianReal_of_forall_map_rotation_prod_eq
      (forall_map_rotation_eq_of_rat (P : Measure ℝ) hP)).symm

/-- **Schoenberg--Freedman theorem (unique mixing law form)**: a Borel probability measure `ρ` on
`ℕ → ℝ` is orthogonally invariant if and only if there exists a unique Borel probability measure
`σ` on `ℝ≥0` such that `ρ = gaussianScaleMixture (σ : Measure ℝ≥0)`. -/
theorem isOrthogonallyInvariantLaw_iff_existsUnique_gaussianScaleMixture {ρ : Measure (ℕ → ℝ)}
    [IsProbabilityMeasure ρ] :
    IsOrthogonallyInvariantLaw ρ ↔
      ∃! σ : ProbabilityMeasure ℝ≥0, ρ = gaussianScaleMixture (σ : Measure ℝ≥0) := by
  refine ⟨fun hρ ↦ ?_, fun ⟨σ, hσ, _⟩ ↦ hσ ▸ isOrthogonallyInvariantLaw_gaussianScaleMixture _⟩
  let ρP : ProbabilityMeasure (ℕ → ℝ) := ⟨ρ, inferInstance⟩
  let mix := TauCeti.Probability.deFinettiEquiv.symm ⟨ρP, hρ.exchangeableLaw⟩
  let σ : ProbabilityMeasure ℝ≥0 :=
    ⟨(mix : Measure (ProbabilityMeasure ℝ)).map gaussianScaleReadout, inferInstance⟩
  have hσ_map : (σ : Measure ℝ≥0).map centeredGaussianKernel =
      (mix : Measure (ProbabilityMeasure ℝ)) := by
    dsimp [σ]
    rw [Measure.map_map measurable_centeredGaussianKernel measurable_gaussianScaleReadout,
      Function.comp_def,
      Measure.map_congr (ae_centeredGaussianKernel_gaussianScaleReadout_eq (ρ := ρP) hρ),
      Measure.map_id']
  have hρ_eq : ρ = gaussianScaleMixture (σ : Measure ℝ≥0) := by
    rw [gaussianScaleMixture_def, hσ_map,
      TauCeti.Probability.deFinettiBarycenter_deFinettiEquiv_symm]
    rfl
  exact ⟨σ, hρ_eq, fun σ' hσ' ↦ gaussianScaleMixture_injective (hσ'.symm.trans hρ_eq)⟩

/-- **Schoenberg--Freedman theorem (`∃` form)**: a Borel probability measure `ρ` on `ℕ → ℝ` is
orthogonally invariant if and only if `ρ = gaussianScaleMixture (σ : Measure ℝ≥0)` for some
`σ : ProbabilityMeasure ℝ≥0`. -/
theorem isOrthogonallyInvariantLaw_iff_exists_gaussianScaleMixture {ρ : Measure (ℕ → ℝ)}
    [IsProbabilityMeasure ρ] :
    IsOrthogonallyInvariantLaw ρ ↔
      ∃ σ : ProbabilityMeasure ℝ≥0, ρ = gaussianScaleMixture (σ : Measure ℝ≥0) :=
  ⟨fun h ↦ (isOrthogonallyInvariantLaw_iff_existsUnique_gaussianScaleMixture.mp h).exists,
   by rintro ⟨σ, rfl⟩; exact isOrthogonallyInvariantLaw_gaussianScaleMixture _⟩

/-- **The Schoenberg--Freedman scale-mixture correspondence**: explicit equivalence between mixing
probability measures `ProbabilityMeasure ℝ≥0` and orthogonally invariant Borel probability measures
on `ℕ → ℝ`. -/
@[expose] def gaussianScaleMixtureEquiv :
    ProbabilityMeasure ℝ≥0 ≃
      {ρ : ProbabilityMeasure (ℕ → ℝ) // IsOrthogonallyInvariantLaw (ρ : Measure (ℕ → ℝ))} where
  toFun σ :=
    ⟨⟨gaussianScaleMixture (σ : Measure ℝ≥0), inferInstance⟩,
      isOrthogonallyInvariantLaw_gaussianScaleMixture _⟩
  invFun ρ :=
    ⟨((TauCeti.Probability.deFinettiEquiv.symm ⟨ρ.1, ρ.2.exchangeableLaw⟩ :
        ProbabilityMeasure (ProbabilityMeasure ℝ)) : Measure (ProbabilityMeasure ℝ)).map
          gaussianScaleReadout,
      inferInstance⟩
  left_inv σ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.coe_mk]
    let π_σ : ProbabilityMeasure (ProbabilityMeasure ℝ) :=
      ⟨(σ : Measure ℝ≥0).map centeredGaussianKernel, inferInstance⟩
    have hsymm : TauCeti.Probability.deFinettiEquiv.symm
        ⟨⟨gaussianScaleMixture (σ : Measure ℝ≥0), inferInstance⟩,
          (isOrthogonallyInvariantLaw_gaussianScaleMixture _).exchangeableLaw⟩ = π_σ :=
      TauCeti.Probability.deFinettiEquiv_symm_eq rfl
    rw [hsymm]; dsimp [π_σ]
    rw [Measure.map_map measurable_gaussianScaleReadout measurable_centeredGaussianKernel,
      show gaussianScaleReadout ∘ centeredGaussianKernel = id from
        funext gaussianScaleReadout_centeredGaussianKernel,
      Measure.map_id]
  right_inv ρ := by
    apply Subtype.ext; apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.coe_mk, gaussianScaleMixture_def]
    rw [Measure.map_map measurable_centeredGaussianKernel measurable_gaussianScaleReadout,
      Function.comp_def, Measure.map_congr (ae_centeredGaussianKernel_gaussianScaleReadout_eq ρ.2),
      Measure.map_id']
    exact TauCeti.Probability.deFinettiBarycenter_deFinettiEquiv_symm ⟨ρ.1, ρ.2.exchangeableLaw⟩

/-- Coercing `gaussianScaleMixtureEquiv σ` to `Measure (ℕ → ℝ)` yields `gaussianScaleMixture σ`. -/
@[simp]
theorem gaussianScaleMixtureEquiv_apply_coe (σ : ProbabilityMeasure ℝ≥0) :
    ((gaussianScaleMixtureEquiv σ : ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)) =
      gaussianScaleMixture (σ : Measure ℝ≥0) := rfl

/-- The inverse of `gaussianScaleMixtureEquiv` pushes the de Finetti mixing law forward along
`gaussianScaleReadout`. -/
@[simp]
theorem gaussianScaleMixtureEquiv_symm_apply
    (ρ : {ρ : ProbabilityMeasure (ℕ → ℝ) // IsOrthogonallyInvariantLaw (ρ : Measure (ℕ → ℝ))}) :
    ((gaussianScaleMixtureEquiv.symm ρ : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) =
      ((TauCeti.Probability.deFinettiEquiv.symm ⟨ρ.1, ρ.2.exchangeableLaw⟩ :
        ProbabilityMeasure (ProbabilityMeasure ℝ)) : Measure (ProbabilityMeasure ℝ)).map
          gaussianScaleReadout := rfl

/-- Applying `gaussianScaleMixture` to `gaussianScaleMixtureEquiv.symm ρ` recovers `ρ`. -/
theorem gaussianScaleMixture_gaussianScaleMixtureEquiv_symm
    (ρ : {ρ : ProbabilityMeasure (ℕ → ℝ) // IsOrthogonallyInvariantLaw (ρ : Measure (ℕ → ℝ))}) :
    gaussianScaleMixture
        ((gaussianScaleMixtureEquiv.symm ρ : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) =
      (ρ : ProbabilityMeasure (ℕ → ℝ)) := by
  rw [← gaussianScaleMixtureEquiv_apply_coe, gaussianScaleMixtureEquiv.apply_symm_apply]

/-- Characterization of `gaussianScaleMixtureEquiv.symm` by the scale-mixture identity. -/
theorem gaussianScaleMixtureEquiv_symm_eq
    {ρ : {ρ : ProbabilityMeasure (ℕ → ℝ) // IsOrthogonallyInvariantLaw (ρ : Measure (ℕ → ℝ))}}
    {σ : ProbabilityMeasure ℝ≥0}
    (h : ((ρ : ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)) =
      gaussianScaleMixture (σ : Measure ℝ≥0)) :
    gaussianScaleMixtureEquiv.symm ρ = σ :=
  gaussianScaleMixtureEquiv.symm_apply_eq.mpr
    (Subtype.ext (ProbabilityMeasure.toMeasure_injective h))

/-- `gaussianScaleMixtureEquiv` maps `δ_v` to `N(0, v)^{⊗ℕ}`. -/
@[simp]
theorem gaussianScaleMixtureEquiv_dirac (v : ℝ≥0) :
    ((gaussianScaleMixtureEquiv ⟨Measure.dirac v, inferInstance⟩ : ProbabilityMeasure (ℕ → ℝ)) :
        Measure (ℕ → ℝ)) = Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 v :=
  gaussianScaleMixture_dirac v

/-- **Process-level Schoenberg--Freedman characterization**: on a probability space `(Ω, μ)`, a
sequence `X : ℕ → Ω → ℝ` of `μ`-almost everywhere measurable random variables is orthogonally
invariant under `μ` if and only if its path law equals `gaussianScaleMixture σ` for a unique
`σ : ProbabilityMeasure ℝ≥0`. -/
theorem isOrthogonallyInvariantProcess_iff_existsUnique_gaussianScaleMixture
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ m, AEMeasurable (X m) μ) :
    IsOrthogonallyInvariantProcess μ X ↔
      ∃! σ : ProbabilityMeasure ℝ≥0,
        TauCeti.Probability.pathLaw μ X = gaussianScaleMixture (σ : Measure ℝ≥0) := by
  have : IsProbabilityMeasure (TauCeti.Probability.pathLaw μ X) := by
    rw [TauCeti.Probability.pathLaw_def]; infer_instance
  rw [isOrthogonallyInvariantProcess_iff, and_iff_right hX_meas,
    isOrthogonallyInvariantLaw_iff_existsUnique_gaussianScaleMixture]

/-- **Leptokurtic fourth-moment inequality (path-law form)**: if `ρ` is an orthogonally invariant
Borel probability measure on `ℕ → ℝ` with `x ↦ x 0` in `L^4(ρ)`, then
`3 * (∫ x, x 0 ^ 2 ∂ρ) ^ 2 ≤ ∫ x, x 0 ^ 4 ∂ρ`. -/
theorem IsOrthogonallyInvariantLaw.three_mul_sq_integral_sq_le_integral_pow_four
    {ρ : Measure (ℕ → ℝ)} [IsProbabilityMeasure ρ] (hρ : IsOrthogonallyInvariantLaw ρ)
    (h4 : MemLp (fun x : ℕ → ℝ ↦ x 0) 4 ρ) :
    3 * (∫ x, x 0 ^ 2 ∂ρ) ^ 2 ≤ ∫ x, x 0 ^ 4 ∂ρ := by
  obtain ⟨σ, hσ, -⟩ := isOrthogonallyInvariantLaw_iff_existsUnique_gaussianScaleMixture.mp hρ
  let ν : Measure ℝ := (σ : Measure ℝ≥0).bind fun v ↦ gaussianReal 0 v
  have hK : Measurable fun v : ℝ≥0 ↦ gaussianReal 0 v :=
    measurable_gaussianReal.comp (measurable_const.prodMk measurable_id)
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_bind hK.aemeasurable (.of_forall fun _ ↦ inferInstance)
  have hmap0 : ρ.map (fun x : ℕ → ℝ ↦ x 0) = ν := by
    rw [show (fun x : ℕ → ℝ ↦ x 0) =
        (Function.eval (0 : Fin 1)) ∘ fun (x : ℕ → ℝ) (i : Fin 1) ↦ x i.val from rfl,
      ← Measure.map_map (measurable_pi_apply 0)
        (Measurable.of_eval fun i ↦ measurable_pi_apply i.val),
      hσ, map_prefix_gaussianScaleMixture, finiteGaussianScaleMixture_def,
      Measure.map_bind (measurable_pi_gaussianReal 1).aemeasurable
        (measurable_pi_apply 0).aemeasurable]
    congr 1; funext v; exact (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 v) 0).map_eq
  have hm4 : MemLp (id : ℝ → ℝ) 4 ν := by
    rw [← hmap0]
    exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply 0).aemeasurable).mpr
      h4
  have hint4 : Integrable (fun x : ℝ ↦ x ^ 4) ν := by
    have hpow := hm4.integrable_norm_rpow (by norm_num) (by simp)
    rwa [show (fun x : ℝ ↦ ‖id x‖ ^ (4 : ℝ≥0∞).toReal) = fun x : ℝ ↦ x ^ 4 by
      funext x; norm_num [Real.norm_eq_abs]; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul,
        sq_abs]] at hpow
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) ν := by
    simpa using (hm4.mono_exponent (by norm_num) : MemLp (id : ℝ → ℝ) 2 ν).integrable_sq
  have hE2 : ∫ x, x 0 ^ 2 ∂ρ = ∫ v : ℝ≥0, (v : ℝ) ∂(σ : Measure ℝ≥0) := by
    rw [← integral_map (φ := fun x : ℕ → ℝ ↦ x 0) (f := fun y : ℝ ↦ y ^ 2)
      (measurable_pi_apply 0).aemeasurable (by fun_prop), hmap0,
      Measure.integral_bind hK.aemeasurable hint2]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v)
  have hsub4 : ∀ v : ℝ≥0, ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := fun v ↦ by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
  have hE4 : ∫ x, x 0 ^ 4 ∂ρ = 3 * ∫ v : ℝ≥0, (v : ℝ) ^ 2 ∂(σ : Measure ℝ≥0) := by
    rw [← integral_map (φ := fun x : ℕ → ℝ ↦ x 0) (f := fun y : ℝ ↦ y ^ 4)
      (measurable_pi_apply 0).aemeasurable (by fun_prop), hmap0,
      Measure.integral_bind hK.aemeasurable hint4]
    simp_rw [hsub4]; exact integral_const_mul 3 _
  have hi3 : Integrable (fun v : ℝ≥0 ↦ ∫ y : ℝ, y ^ 4 ∂gaussianReal 0 v) (σ : Measure ℝ≥0) :=
    Measure.integrable_integral_bind hK hint4
  rw [funext hsub4] at hi3
  have hmem_v : MemLp (fun v : ℝ≥0 ↦ (v : ℝ)) 2 (σ : Measure ℝ≥0) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (by simpa [mul_inv_cancel_left₀ (three_ne_zero' ℝ)] using hi3.const_mul (3 : ℝ)⁻¹)
  have hvar := variance_nonneg (fun v : ℝ≥0 ↦ (v : ℝ)) (σ : Measure ℝ≥0)
  rw [variance_eq_sub hmem_v] at hvar
  simp only [Pi.pow_apply] at hvar
  rw [hE2, hE4]; linarith

/-- **Leptokurtic fourth-moment inequality (process form)**: if `X : ℕ → Ω → ℝ` is orthogonally
invariant under a probability measure `μ` and `X 0 ∈ L^4(μ)`, then
`3 * (∫ ω, X 0 ω ^ 2 ∂μ) ^ 2 ≤ ∫ ω, X 0 ω ^ 4 ∂μ`. -/
theorem IsOrthogonallyInvariantProcess.three_mul_sq_integral_sq_le_integral_pow_four
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : IsOrthogonallyInvariantProcess μ X) (hX4 : MemLp (X 0) 4 μ) :
    3 * (∫ ω, X 0 ω ^ 2 ∂μ) ^ 2 ≤ ∫ ω, X 0 ω ^ 4 ∂μ := by
  obtain ⟨hmeas, hlaw⟩ := isOrthogonallyInvariantProcess_iff.mp hX
  have htraj : AEMeasurable (fun ω m ↦ X m ω) μ := AEMeasurable.of_eval hmeas
  have : IsProbabilityMeasure (TauCeti.Probability.pathLaw μ X) := by
    rw [TauCeti.Probability.pathLaw_def]; infer_instance
  have hm4_ρ : MemLp (fun x : ℕ → ℝ ↦ x 0) 4 (TauCeti.Probability.pathLaw μ X) := by
    rw [TauCeti.Probability.pathLaw_def]
    exact (memLp_map_measure_iff ((measurable_pi_apply 0).aestronglyMeasurable) htraj).mpr hX4
  have hineq := hlaw.three_mul_sq_integral_sq_le_integral_pow_four hm4_ρ
  have h2_eq : ∫ x : ℕ → ℝ, x 0 ^ 2 ∂TauCeti.Probability.pathLaw μ X = ∫ ω, X 0 ω ^ 2 ∂μ := by
    rw [TauCeti.Probability.pathLaw_def]
    exact integral_map htraj (((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable)
  have h4_eq : ∫ x : ℕ → ℝ, x 0 ^ 4 ∂TauCeti.Probability.pathLaw μ X = ∫ ω, X 0 ω ^ 4 ∂μ := by
    rw [TauCeti.Probability.pathLaw_def]
    exact integral_map htraj (((measurable_pi_apply 0).pow_const 4).aestronglyMeasurable)
  rwa [h2_eq, h4_eq] at hineq

/-- Independent symmetric Rademacher product law `(1/2 δ_{-1} + 1/2 δ_1)^{⊗ℕ}` on `ℕ → ℝ`. -/
@[expose] def rademacherProductLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure

/-- Definitional expansion of `rademacherProductLaw`. -/
theorem rademacherProductLaw_def :
    rademacherProductLaw =
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure := rfl

/-- `rademacherProductLaw` is a Borel probability measure on `ℕ → ℝ`. -/
scoped instance isProbabilityMeasure_rademacherProductLaw :
    IsProbabilityMeasure rademacherProductLaw := by rw [rademacherProductLaw_def]; infer_instance

/-- `rademacherProductLaw` is an exchangeable path law on `ℕ → ℝ`. -/
theorem exchangeableLaw_rademacherProductLaw :
    TauCeti.Probability.ExchangeableLaw rademacherProductLaw :=
  TauCeti.Probability.exchangeableLaw_infinitePi_const
    ⟨TauCeti.Probability.rademacherMeasure, inferInstance⟩

/-- `rademacherProductLaw` is invariant under global coordinate negation. -/
theorem rademacherProductLaw_map_neg :
    rademacherProductLaw.map (fun x : ℕ → ℝ ↦ -x) = rademacherProductLaw := by
  rw [rademacherProductLaw_def, show (fun x : ℕ → ℝ ↦ -x) = fun x m ↦ -(x m) from rfl,
    Measure.infinitePi_map_pi _ fun _ ↦ measurable_neg]
  simp_rw [TauCeti.Probability.rademacherMeasure_map_neg]

/-- `rademacherProductLaw` is *not* orthogonally invariant (`𝔼[x_0^4] = 1 < 3 = 3 (𝔼[x_0^2])^2`). -/
theorem not_isOrthogonallyInvariantLaw_rademacherProductLaw :
    ¬ IsOrthogonallyInvariantLaw rademacherProductLaw := by
  intro h
  have hmap0 : rademacherProductLaw.map (fun x : ℕ → ℝ ↦ x 0) =
      TauCeti.Probability.rademacherMeasure := by
    rw [rademacherProductLaw_def]
    simpa using Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) 0
  have hm4 : MemLp (fun x : ℕ → ℝ ↦ x 0) 4 rademacherProductLaw := by
    refine MemLp.of_bound (measurable_pi_apply 0).aestronglyMeasurable 1 ?_
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap0]
      with x hx
    rcases hx with hx | hx <;> simp [hx]
  have hineq := h.three_mul_sq_integral_sq_le_integral_pow_four hm4
  have hE2 : ∫ x : ℕ → ℝ, x 0 ^ 2 ∂rademacherProductLaw = 1 := by
    rw [← integral_map (φ := fun x : ℕ → ℝ ↦ x 0) (f := fun y : ℝ ↦ y ^ 2)
      (measurable_pi_apply 0).aemeasurable (by fun_prop), hmap0,
      TauCeti.Probability.integral_pow_rademacherMeasure]
    simp
  have hE4 : ∫ x : ℕ → ℝ, x 0 ^ 4 ∂rademacherProductLaw = 1 := by
    rw [← integral_map (φ := fun x : ℕ → ℝ ↦ x 0) (f := fun y : ℝ ↦ y ^ 4)
      (measurable_pi_apply 0).aemeasurable (by fun_prop), hmap0,
      TauCeti.Probability.integral_pow_rademacherMeasure]
    have he4 : Even (4 : ℕ) := ⟨2, rfl⟩
    simp [he4]
  rw [hE2, hE4] at hineq; linarith

/-- Separation witness: there exists a Borel probability measure on `ℕ → ℝ` that is both
exchangeable and negation-invariant yet fails orthogonal invariance. -/
theorem exists_exchangeableLaw_negInvariant_not_isOrthogonallyInvariantLaw :
    ∃ ρ : Measure (ℕ → ℝ), IsProbabilityMeasure ρ ∧ TauCeti.Probability.ExchangeableLaw ρ ∧
      ρ.map (fun x : ℕ → ℝ ↦ -x) = ρ ∧ ¬ IsOrthogonallyInvariantLaw ρ :=
  ⟨rademacherProductLaw, inferInstance, exchangeableLaw_rademacherProductLaw,
    rademacherProductLaw_map_neg, not_isOrthogonallyInvariantLaw_rademacherProductLaw⟩

end SchoenbergFreedman

/-! ### Finite-Dimensional Sharpness on Unit Spheres -/

section SphereSharpness

/-- Pushforward `Σ_d` of the normalized `O(d)`-invariant surface measure on the Euclidean unit
sphere `S^{d-1} ⊆ EuclideanSpace ℝ (Fin d)` to coordinate tuples `Fin d → ℝ`. -/
@[expose] def uniformSphereTupleLaw (d : ℕ) : Measure (Fin d → ℝ) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
    fun u ↦ WithLp.ofLp u.1

/-- Definitional expansion of `uniformSphereTupleLaw d`. -/
theorem uniformSphereTupleLaw_def (d : ℕ) :
    uniformSphereTupleLaw d =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun u ↦ WithLp.ofLp u.1) := rfl

/-- For `d ≥ 1` (`[NeZero d]`), `uniformSphereTupleLaw d` is a Borel probability measure. -/
scoped instance isProbabilityMeasure_uniformSphereTupleLaw (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (uniformSphereTupleLaw d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨WithLp.toLp 2 fun _ : Fin d ↦ (0 : ℝ), WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ),
      fun h ↦ zero_ne_one (congrFun (congrArg WithLp.ofLp h) 0)⟩⟩
  rw [uniformSphereTupleLaw_def]; infer_instance

/-- `uniformSphereTupleLaw d` is an orthogonally invariant tuple law on `Fin d → ℝ`. -/
theorem isOrthogonallyInvariantTupleLaw_uniformSphereTupleLaw (d : ℕ) :
    IsOrthogonallyInvariantTupleLaw (uniformSphereTupleLaw d) := by
  intro U
  let inc : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → (Fin d → ℝ) := fun u ↦ WithLp.ofLp u.1
  have hinc : Measurable inc := ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).measurable
  let U_sph : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map U fun x hx ↦ by simpa using hx
  rw [uniformSphereTupleLaw_def, Measure.map_map (measurable_euclideanTupleAct U) hinc,
    show euclideanTupleAct U ∘ inc = inc ∘ U_sph from rfl,
    ← Measure.map_map hinc (U.continuous.measurable.subtype_map _), U.map_uniformSphereMeasure]

/-- For `d ≥ 1` (`[NeZero d]`), `uniformSphereTupleLaw d` assigns full mass `1` to the coordinate
unit sphere `{x : Fin d → ℝ | ∑ i, x i ^ 2 = 1}`. -/
theorem uniformSphereTupleLaw_unitSphere (d : ℕ) [NeZero d] :
    uniformSphereTupleLaw d {x : Fin d → ℝ | ∑ i : Fin d, x i ^ 2 = 1} = 1 := by
  let H : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∑ i : Fin d, x i ^ 2 = 1}
  have hH : MeasurableSet H :=
    measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).pow_const 2) measurable_const
  let inc : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → (Fin d → ℝ) := fun u ↦ WithLp.ofLp u.1
  have hinc : Measurable inc := ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).measurable
  rw [uniformSphereTupleLaw_def]
  change (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map inc H = 1
  rw [Measure.map_apply hinc hH]
  have hpre : inc ⁻¹' H = Set.univ := by
    ext u; simp only [H, inc, mem_preimage, Set.mem_ofPred_eq, mem_univ, iff_true]
    have hu_norm : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin d ↦ ℝ) (u : EuclideanSpace ℝ (Fin d))
    simp only [Real.norm_eq_abs, sq_abs, hu_norm, one_pow] at hsq
    exact hsq.symm
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨WithLp.toLp 2 fun _ : Fin d ↦ (0 : ℝ), WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ),
      fun h ↦ zero_ne_one (congrFun (congrArg WithLp.ofLp h) 0)⟩⟩
  rw [hpre, measure_univ]

private theorem pi_gaussianReal_unitSphere (d : ℕ) (v : ℝ≥0) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v) {x : Fin d → ℝ | ∑ i : Fin d, x i ^ 2 = 1} =
      0 := by
  have hmeas : Measurable fun x : Fin d → ℝ ↦ ∑ i : Fin d, x i ^ 2 :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2
  change (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v)
    ((fun x : Fin d → ℝ ↦ ∑ i : Fin d, x i ^ 2) ⁻¹' {1}) = 0
  rw [← Measure.map_apply hmeas (measurableSet_singleton 1),
    TauCeti.Probability.map_sum_sq_pi_gaussianReal v, Fintype.card_fin,
    Measure.map_apply (measurable_const_mul _) (measurableSet_singleton 1)]
  by_cases hv : (v : ℝ) = 0
  · simp [hv]
  · have hpre : ((v : ℝ) * ·) ⁻¹' {(1 : ℝ)} = {(v : ℝ)⁻¹} := by
      ext x; simp only [mem_preimage, mem_singleton_iff]
      exact ⟨eq_inv_of_mul_eq_one_right, fun h ↦ by rw [h, mul_inv_cancel₀ hv]⟩
    rw [hpre]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [TauCeti.Probability.chiSquaredMeasure_zero, hv]
    · exact TauCeti.Probability.chiSquaredMeasure_singleton (Nat.cast_pos.mpr hd) _

/-- For every dimension `d : ℕ` and every Borel measure `σ` on `ℝ≥0`, the `d`-dimensional Gaussian
scale mixture assigns mass `0` to `{x : Fin d → ℝ | ∑ i, x i ^ 2 = 1}`. -/
theorem finiteGaussianScaleMixture_unitSphere (d : ℕ) (σ : Measure ℝ≥0) :
    finiteGaussianScaleMixture d σ {x : Fin d → ℝ | ∑ i : Fin d, x i ^ 2 = 1} = 0 := by
  have hH : MeasurableSet {x : Fin d → ℝ | ∑ i : Fin d, x i ^ 2 = 1} :=
    measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).pow_const 2) measurable_const
  rw [finiteGaussianScaleMixture_def,
    Measure.bind_apply hH (measurable_pi_gaussianReal d).aemeasurable]
  simp [pi_gaussianReal_unitSphere d]

/-- **Finite-dimensional sphere sharpness**: for every `d ≥ 1` (`[NeZero d]`) and every Borel
measure `σ` on `ℝ≥0`, `uniformSphereTupleLaw d ≠ finiteGaussianScaleMixture d σ`. -/
theorem uniformSphereTupleLaw_ne_finiteGaussianScaleMixture (d : ℕ) [NeZero d] (σ : Measure ℝ≥0) :
    uniformSphereTupleLaw d ≠ finiteGaussianScaleMixture d σ := by
  intro h
  have hev := congrArg (fun μ : Measure (Fin d → ℝ) ↦ μ {x : Fin d → ℝ | ∑ i : Fin d, x i ^ 2 = 1})
    h
  rw [uniformSphereTupleLaw_unitSphere d, finiteGaussianScaleMixture_unitSphere d σ] at hev
  exact one_ne_zero hev

/-- No orthogonally invariant Borel probability measure `ρ` on `ℕ → ℝ` can have
`uniformSphereTupleLaw d` (`d ≥ 1`) as its `d`-prefix marginal. -/
theorem IsOrthogonallyInvariantLaw.map_prefix_ne_uniformSphereTupleLaw {d : ℕ} [NeZero d]
    {ρ : Measure (ℕ → ℝ)} [IsProbabilityMeasure ρ] (hρ : IsOrthogonallyInvariantLaw ρ) :
    ρ.map (fun (x : ℕ → ℝ) (i : Fin d) ↦ x i.val) ≠ uniformSphereTupleLaw d := by
  obtain ⟨σ, rfl, -⟩ := isOrthogonallyInvariantLaw_iff_existsUnique_gaussianScaleMixture.mp hρ
  rw [map_prefix_gaussianScaleMixture]
  exact (uniformSphereTupleLaw_ne_finiteGaussianScaleMixture d (σ : Measure ℝ≥0)).symm

/-- Non-extendability form of sphere sharpness: for `d ≥ 1` (`[NeZero d]`),
`uniformSphereTupleLaw d` cannot be realized as the `d`-prefix marginal of any orthogonally
invariant Borel probability law on `ℕ → ℝ`. -/
theorem not_exists_isOrthogonallyInvariantLaw_map_prefix_eq (d : ℕ) [NeZero d] :
    ¬ ∃ ρ : Measure (ℕ → ℝ), IsProbabilityMeasure ρ ∧ IsOrthogonallyInvariantLaw ρ ∧
      ρ.map (fun (x : ℕ → ℝ) (i : Fin d) ↦ x i.val) = uniformSphereTupleLaw d := by
  rintro ⟨ρ, _, hρ, heq⟩
  exact hρ.map_prefix_ne_uniformSphereTupleLaw heq

end SphereSharpness

end PaperLib.ProbabilityTheory
