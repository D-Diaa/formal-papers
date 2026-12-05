/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.EuclideanWienerGlue
public import PaperLib.Probability.Diffusion.SkorokhodProjection
public import PaperLib.Probability.Diffusion.FellerDiffusion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Multidimensional Wiener Pushforward of the Skorokhod Map and Reflected Brownian Existence

Pushing the $d$-dimensional canonical Wiener measure `PaperLib.ProbabilityTheory.euclWienerMeasure`
forward through the deterministic Skorokhod reflection map `PaperLib.ProbabilityTheory.skorokhodMap`
yields a continuous-path law family `PaperLib.ProbabilityTheory.skorokhodWienerPathLaw` on
$C(\mathbb{R}_{\ge 0}, \mathbb{R}^d)$. On any open domain $\Omega \subseteq \mathbb{R}^d$ with a
uniformly $C^{2,\alpha}$ defining-function boundary (`TauCeti.PDE.HasCkHolderDefiningBoundary`),
this family simultaneously admits a pathwise Lions–Sznitman Skorokhod SDE realization started at
every $z \in \overline{\Omega}$ and solves the Stroock–Varadhan reflected Brownian submartingale
problem.

## Main definitions
* `PaperLib.ProbabilityTheory.HasSkorokhodSDE`, `PaperLib.ProbabilityTheory.IsReflectedBrownianLaw`,
  `PaperLib.ProbabilityTheory.skorokhodWienerPathLaw`.

## Main results
* `PaperLib.ProbabilityTheory.skorokhodWienerPathLaw_of_mem_closure`,
  `PaperLib.ProbabilityTheory.skorokhodWienerPathLaw_of_notMem_closure`.
* `PaperLib.ProbabilityTheory.hasSkorokhodSDE_skorokhodWienerPathLaw`,
  `PaperLib.ProbabilityTheory.isMarkovPathLawFamily_skorokhodWienerPathLaw`,
  `PaperLib.ProbabilityTheory.isReflectedBrownianLaw_skorokhodWienerPathLaw`.

## References
* [P.-L. Lions and A.-S. Sznitman, *Stochastic differential equations with reflecting boundary
  conditions*][lionssznitman1984] (1984), Comm. Pure Appl. Math. 37 (4), 511–537.
* [D. W. Stroock and S. R. S. Varadhan, *Diffusion processes with boundary
  conditions*][stroockvaradhan1971] (1971), Comm. Pure Appl. Math. 24, 147–225.
* [Y. Saisho, *Stochastic differential equations for multi-dimensional domain with reflecting
  boundary*][saisho1987] (1987), Probab. Theory Related Fields 74 (3), 455–477.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Springer,
  doi:10.1007/978-3-030-61871-1.

## Tags
reflected Brownian motion, Skorokhod SDE, Wiener measure, Neumann submartingale problem
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set TopologicalSpace
open _root_.ProbabilityTheory TauCeti.PDE
open scoped BoundedContinuousFunction ENNReal Gradient InnerProductSpace Laplacian NNReal Topology
namespace PaperLib.ProbabilityTheory

/-! ### 1. Skorokhod SDE Predicate, Reflected Brownian Law Predicate, and Wiener Pushforward -/
section PredicatesAndSelector
variable {d : ℕ}

/-- Pathwise Lions–Sznitman Skorokhod SDE realization predicate on `Ω ⊆ ℝ^d` started at `z`. -/
@[expose] def HasSkorokhodSDE {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) (μ : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ Q : Measure (C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ×
      C(ℝ≥0, EuclideanSpace ℝ (Fin d)) × C(ℝ≥0, ℝ)),
    IsProbabilityMeasure Q ∧ Q.map Prod.fst = μ ∧
      (Q.map (fun p ↦ p.2.1)).map
          (fun w (i : Fin d) ↦ (⟨fun t ↦ w t i,
            (EuclideanSpace.proj i).continuous.comp w.continuous⟩ : C(ℝ≥0, ℝ))) =
        Measure.pi (fun _ : Fin d ↦ wienerPathLaw 0) ∧
      ∀ᵐ p ∂Q, (∀ t : ℝ≥0, p.1 t ∈ closure Ω) ∧ p.2.2 0 = 0 ∧
        ∃ hL : Monotone p.2.2,
          (∀ᵐ s ∂(monotonePathStieltjes p.2.2 hL).measure,
            0 < s → p.1 (Real.toNNReal s) ∈ frontier Ω) ∧
          ∀ (i : Fin d) (t : ℝ≥0), p.1 t i = z i + p.2.1 t i +
            ∫ s in Ioc (0 : ℝ) (t : ℝ), (inwardUnitNormal Ω (p.1 (Real.toNNReal s))) i
              ∂(monotonePathStieltjes p.2.2 hL).measure

/-- Stroock–Varadhan reflected Brownian path-law predicate on `Ω ⊆ ℝ^d`. -/
@[expose] def IsReflectedBrownianLaw {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (P : EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : Prop :=
  IsMarkovPathLawFamily P ∧ (∀ z, z ∉ closure Ω → P z = constPathLaw z) ∧
    (∀ z ∈ closure Ω, ∀ᵐ ω ∂P z, ∀ t : ℝ≥0, ω t ∈ closure Ω) ∧
    (∀ f : BoundedContinuousFunction C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ℝ,
      ContinuousOn (fun z ↦ ∫ ω, f ω ∂P z) (closure Ω)) ∧
    ∀ z ∈ closure Ω, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 φ →
      (∃ M₀, ∀ x, |φ x| ≤ M₀) → (∃ M₂, ∀ x, |Δ φ x| ≤ M₂) →
      (∀ q ∈ frontier Ω, 0 ≤ ⟪gradient φ q, inwardUnitNormal Ω q⟫_ℝ) →
      Submartingale
        (fun (t : ℝ≥0) (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦
          φ (ω t) - φ (ω 0) - (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω (Real.toNNReal s)))
        (pathFiltration (EuclideanSpace ℝ (Fin d))) (P z)

/-- **Skorokhod Wiener path-law family** on `Ω ⊆ ℝ^d`: pushes `euclWienerMeasure d` forward
through `skorokhodMap Ω z` for `z ∈ closure Ω`, and equals `constPathLaw z` outside `closure Ω`. -/
@[expose] def skorokhodWienerPathLaw {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if z ∈ closure Ω then (euclWienerMeasure d).map (skorokhodMap Ω z) else constPathLaw z

/-- On `closure Ω`, `skorokhodWienerPathLaw Ω z` is the pushforward of `euclWienerMeasure d`
along `skorokhodMap Ω z`. -/
@[simp] theorem skorokhodWienerPathLaw_of_mem_closure {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω) :
    skorokhodWienerPathLaw Ω z = (euclWienerMeasure d).map (skorokhodMap Ω z) := by
  classical exact ite_eq_left hz

/-- Outside `closure Ω`, `skorokhodWienerPathLaw Ω z` reduces to `constPathLaw z`. -/
@[simp] theorem skorokhodWienerPathLaw_of_notMem_closure {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∉ closure Ω) :
    skorokhodWienerPathLaw Ω z = constPathLaw z := by
  classical exact ite_eq_right hz

end PredicatesAndSelector

/-! ### 2. Skorokhod SDE Realization, Markov Property, and Feller Continuity -/
section SkorokhodRealizationAndMarkov
variable {d : ℕ}

private lemma continuous_skorokhodMap_right {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ closure Ω) : Continuous (skorokhodMap Ω z) :=
  (continuousOn_skorokhodMap hΩ).comp_continuous (Continuous.prodMk_right z) fun _ ↦ ⟨hz, trivial⟩

private lemma continuous_skorokhodLocalTime_right {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω) : Continuous (skorokhodLocalTime Ω z) :=
  (continuousOn_skorokhodLocalTime hΩ).comp_continuous (Continuous.prodMk_right z)
    fun _ ↦ ⟨hz, trivial⟩

private lemma skorokhodMap_congr_sub_zero {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ closure Ω) {w₁ w₂ : C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hsub : ∀ t : ℝ≥0, w₁ t - w₁ 0 = w₂ t - w₂ 0) :
    skorokhodMap Ω z w₁ = skorokhodMap Ω z w₂ := by
  obtain ⟨hZ, hL0, hLm, hae, heq⟩ :=
    isSkorokhodSolution_iff.mp (isSkorokhodSolution_skorokhodMap hΩ hz w₁)
  have hsol₂ : IsSkorokhodSolution Ω z w₂ (skorokhodMap Ω z w₁) (skorokhodLocalTime Ω z w₁) :=
    isSkorokhodSolution_iff.mpr ⟨hZ, hL0, hLm, hae, fun i t ↦ by
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hsub t)
      simp only [PiLp.sub_apply] at hi
      rw [heq i t, hi]⟩
  exact (IsSkorokhodSolution.unique hΩ hsol₂ (isSkorokhodSolution_skorokhodMap hΩ hz w₂)).1

/-- **Pathwise Skorokhod SDE realization of `skorokhodWienerPathLaw`**: on any uniformly
$C^{2,\alpha}$ defining-function domain, `skorokhodWienerPathLaw Ω z` satisfies `HasSkorokhodSDE`
for every `z ∈ closure Ω`. -/
theorem hasSkorokhodSDE_skorokhodWienerPathLaw {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω) :
    HasSkorokhodSDE Ω z (skorokhodWienerPathLaw Ω z) := by
  let Ωsk := C(ℝ≥0, EuclideanSpace ℝ (Fin d)) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) × C(ℝ≥0, ℝ)
  let Ξ : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → Ωsk :=
    fun w ↦ (skorokhodMap Ω z w, w, skorokhodLocalTime Ω z w)
  have hΞ_cont : Continuous Ξ := (continuous_skorokhodMap_right hΩ hz).prodMk
    (continuous_id.prodMk (continuous_skorokhodLocalTime_right hΩ hz))
  have hΞ_meas : Measurable Ξ := hΞ_cont.measurable
  let Q : Measure Ωsk := (euclWienerMeasure d).map Ξ
  have hQ_prob : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply hΞ_meas .univ, preimage_univ, measure_univ]⟩
  refine ⟨Q, hQ_prob, ?_, ?_, ?_⟩
  · rw [skorokhodWienerPathLaw_of_mem_closure hz]; dsimp only [Q]
    rw [Measure.map_map measurable_fst hΞ_meas]; rfl
  · have hp21 : Measurable (fun p : Ωsk ↦ p.2.1) := measurable_fst.comp measurable_snd
    dsimp only [Q]
    rw [Measure.map_map hp21 hΞ_meas, show (fun p : Ωsk ↦ p.2.1) ∘ Ξ = id from rfl, Measure.map_id]
    exact map_coords_euclWienerMeasure d
  · let G : Set Ωsk := {p | p.2.1 0 = 0 ∧ p.1 = skorokhodMap Ω z p.2.1 ∧
      p.2.2 = skorokhodLocalTime Ω z p.2.1}
    have hG_meas : MeasurableSet G :=
      (measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp
        (measurable_fst.comp measurable_snd)) measurable_const).inter
        ((measurableSet_eq_fun measurable_fst ((continuous_skorokhodMap_right hΩ hz).measurable.comp
          (measurable_fst.comp measurable_snd))).inter
          (measurableSet_eq_fun (measurable_snd.comp measurable_snd)
            ((continuous_skorokhodLocalTime_right hΩ hz).measurable.comp
              (measurable_fst.comp measurable_snd))))
    have hG_ae : ∀ᵐ p ∂Q, p ∈ G := (ae_map_iff hΞ_meas.aemeasurable hG_meas).mpr <| by
      filter_upwards [ae_eval_zero_euclWienerMeasure d] with w hw0; exact ⟨hw0, rfl, rfl⟩
    filter_upwards [hG_ae] with p ⟨hw0, hp1, hp3⟩; rw [hp1, hp3]
    obtain ⟨hZ_cl, hL0, hLm, hae, heq⟩ :=
      isSkorokhodSolution_iff.mp (isSkorokhodSolution_skorokhodMap hΩ hz p.2.1)
    refine ⟨hZ_cl, hL0, hLm, hae, fun i t ↦ ?_⟩
    have hw0i : p.2.1 0 i = 0 := by rw [hw0]; simp
    simpa [hw0i] using heq i t

private lemma continuousOn_integral_skorokhodWienerPathLaw {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω)
    (f : BoundedContinuousFunction C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ℝ) :
    ContinuousOn (fun z ↦ ∫ ω, f ω ∂skorokhodWienerPathLaw Ω z) (closure Ω) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hg_cont : Continuous ((closure Ω ×ˢ (Set.univ : Set C(ℝ≥0, E))).domRestrict
      fun p ↦ skorokhodMap Ω p.1 p.2) :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_skorokhodMap hΩ)
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro zSeq zLim hz_lim
  have hval := (continuous_subtype_val.tendsto zLim).comp hz_lim
  have heq : ∀ y : closure Ω, ∫ ω, f ω ∂skorokhodWienerPathLaw Ω y.1 =
      ∫ w, f (skorokhodMap Ω y.1 w) ∂euclWienerMeasure d := fun y ↦ by
    rw [skorokhodWienerPathLaw_of_mem_closure y.2,
      integral_map (continuous_skorokhodMap_right hΩ y.2).measurable.aemeasurable
        f.continuous.measurable.aestronglyMeasurable]
  change Tendsto (fun m ↦ ∫ ω, f ω ∂skorokhodWienerPathLaw Ω (zSeq m).1) atTop
    (𝓝 (∫ ω, f ω ∂skorokhodWienerPathLaw Ω zLim.1))
  simp_rw [heq]
  refine tendsto_integral_of_dominated_convergence
    (F := fun m w ↦ f (skorokhodMap Ω (zSeq m).1 w))
    (f := fun w ↦ f (skorokhodMap Ω zLim.1 w)) (fun _ ↦ ‖f‖)
    (fun m ↦ (f.continuous.comp
      (continuous_skorokhodMap_right hΩ (zSeq m).2)).measurable.aestronglyMeasurable)
    (integrable_const (μ := euclWienerMeasure d) ‖f‖)
    (fun _ ↦ .of_forall fun _ ↦ f.norm_coe_le_norm _)
    (.of_forall fun w ↦ ?_)
  let pSeq : ℕ → ↥(closure Ω ×ˢ (Set.univ : Set C(ℝ≥0, E))) :=
    fun m ↦ ⟨((zSeq m).1, w), ⟨(zSeq m).2, trivial⟩⟩
  let pLim : ↥(closure Ω ×ˢ (Set.univ : Set C(ℝ≥0, E))) := ⟨(zLim.1, w), ⟨zLim.2, trivial⟩⟩
  have hp_lim : Tendsto pSeq atTop (𝓝 pLim) :=
    tendsto_subtype_rng.mpr (hval.prodMk_nhds tendsto_const_nhds)
  exact (f.continuous.tendsto _).comp ((hg_cont.tendsto pLim).comp hp_lim)

private lemma measurable_skorokhodWienerPathLaw {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) :
    Measurable (skorokhodWienerPathLaw Ω) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set (E × C(ℝ≥0, E)) := closure Ω ×ˢ Set.univ
  have hS : MeasurableSet S := isClosed_closure.measurableSet.prod .univ
  let g_dom := S.domRestrict fun p ↦ skorokhodMap Ω p.1 p.2
  have hg_cont : Continuous g_dom :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_skorokhodMap hΩ)
  let cMap : E × C(ℝ≥0, E) → C(ℝ≥0, E) := fun p ↦ ContinuousMap.const ℝ≥0 p.1
  have hc_cont : Continuous cMap :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_fst.comp continuous_fst)
  let Φ : E × C(ℝ≥0, E) → C(ℝ≥0, E) :=
    fun p ↦ if p.1 ∈ closure Ω then skorokhodMap Ω p.1 p.2 else cMap p
  have hΦ_meas : Measurable Φ := fun B hB ↦ by
    obtain ⟨U, hU_meas, hU_pre⟩ := hg_cont.measurable hB
    have hpre_eq : Φ ⁻¹' B = (S ∩ U) ∪ (Sᶜ ∩ cMap ⁻¹' B) := by
      ext p; simp only [Φ, S, mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_prod,
        mem_univ, and_true]
      by_cases hp : p.1 ∈ closure Ω
      · simp only [hp, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
        have hmem : (⟨p, ⟨hp, trivial⟩⟩ : ↥S) ∈ g_dom ⁻¹' B ↔ p ∈ U := by
          rw [← hU_pre]; rfl
        exact hmem
      · simp [hp]
    rw [hpre_eq]
    exact (hS.inter hU_meas).union (hS.compl.inter (hc_cont.measurable hB))
  have hlaw_eq : ∀ z : E,
      skorokhodWienerPathLaw Ω z = (euclWienerMeasure d).map (fun w ↦ Φ (z, w)) := fun z ↦ by
    by_cases hz : z ∈ closure Ω
    · rw [skorokhodWienerPathLaw_of_mem_closure hz]
      congr 1; ext w : 1; exact (ite_eq_left hz).symm
    · rw [skorokhodWienerPathLaw_of_notMem_closure hz, constPathLaw_def]
      have hfn : (fun w : C(ℝ≥0, E) ↦ Φ (z, w)) = fun _ ↦ ContinuousMap.const ℝ≥0 z :=
        funext fun _ ↦ ite_eq_right hz
      rw [hfn, Measure.map_const, measure_univ, one_smul]
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heval : (fun z : E ↦ skorokhodWienerPathLaw Ω z A) =
      fun z ↦ ∫⁻ w, (Φ ⁻¹' A).indicator 1 (z, w) ∂euclWienerMeasure d := by
    ext z
    have hΦz : Measurable (fun w ↦ Φ (z, w)) := hΦ_meas.comp measurable_prodMk_left
    rw [hlaw_eq z, Measure.map_apply hΦz hA]
    have hind : (fun w ↦ (Φ ⁻¹' A).indicator (1 : E × C(ℝ≥0, E) → ℝ≥0∞) (z, w)) =
        ((fun w ↦ Φ (z, w)) ⁻¹' A).indicator 1 := by
      ext w; by_cases hw : Φ (z, w) ∈ A <;> simp [hw]
    rw [hind, lintegral_indicator_one (hΦz hA)]
  rw [heval]
  exact (measurable_const.indicator (hΦ_meas hA)).lintegral_prod_right'

/-- **`skorokhodWienerPathLaw Ω` is a Markov continuous-path law family** on `ℝ^d` whenever `Ω`
has a uniformly $C^{2,\alpha}$ defining-function boundary. -/
theorem isMarkovPathLawFamily_skorokhodWienerPathLaw {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) :
    IsMarkovPathLawFamily (skorokhodWienerPathLaw Ω) := by
  have hprob : ∀ z : EuclideanSpace ℝ (Fin d),
      IsProbabilityMeasure (skorokhodWienerPathLaw Ω z) := fun z ↦ by
    by_cases hz : z ∈ closure Ω
    · rw [skorokhodWienerPathLaw_of_mem_closure hz]
      exact ⟨by rw [Measure.map_apply (continuous_skorokhodMap_right hΩ hz).measurable .univ,
        preimage_univ, measure_univ]⟩
    · rw [skorokhodWienerPathLaw_of_notMem_closure hz]; infer_instance
  have hP_meas : Measurable (skorokhodWienerPathLaw Ω) := measurable_skorokhodWienerPathLaw hΩ
  refine IsMarkovPathLawFamily.mk hprob (fun z ↦ ?_) hP_meas
    fun s z G H M₁ M₂ hG hH hGb hHb ↦ ?_
  · by_cases hz : z ∈ closure Ω
    · rw [skorokhodWienerPathLaw_of_mem_closure hz]
      have hm0 : MeasurableSet {ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | ω 0 = z} :=
        measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
      rw [ae_map_iff (continuous_skorokhodMap_right hΩ hz).measurable.aemeasurable hm0]
      exact .of_forall fun w ↦ skorokhodMap_apply_zero Ω z w
    · rw [skorokhodWienerPathLaw_of_notMem_closure hz]
      exact isMarkovPathLawFamily_constPathLaw.ae_eval_zero_eq z
  · by_cases hz : z ∈ closure Ω
    · let μW := euclWienerMeasure d
      have hsk_meas := (continuous_skorokhodMap_right hΩ hz).measurable
      have hL_meas : Measurable (fun ω ↦ G (pathStop s ω) * H (pathShift s ω)) :=
        (hG.comp (measurable_pathStop s)).mul (hH.comp (measurable_pathShift s))
      let κ : Kernel (EuclideanSpace ℝ (Fin d)) C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
        ⟨skorokhodWienerPathLaw Ω, hP_meas⟩
      have : IsMarkovKernel κ := ⟨hprob⟩
      have hR_meas : Measurable
          (fun ω ↦ G (pathStop s ω) * ∫ ω', H ω' ∂skorokhodWienerPathLaw Ω (ω s)) :=
        (hG.comp (measurable_pathStop s)).mul
          ((hH.stronglyMeasurable.integral_kernel (κ := κ)).measurable.comp
            (ContinuousMap.measurable_eval s))
      rw [skorokhodWienerPathLaw_of_mem_closure hz,
        integral_map hsk_meas.aemeasurable hL_meas.aestronglyMeasurable,
        integral_map hsk_meas.aemeasurable hR_meas.aestronglyMeasurable]
      let F : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → ℝ :=
        fun w ↦ G (pathStop s (skorokhodMap Ω z w)) * H (pathShift s (skorokhodMap Ω z w))
      have hF_meas : Measurable F := hL_meas.comp hsk_meas
      have hF_bd : ∀ w, ‖F w‖ ≤ max M₁ 0 * max M₂ 0 := fun w ↦ by
        dsimp only [F]; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hGb _).trans (le_max_left _ _)) ((hHb _).trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _)
      let gGlue := fun p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ×
        C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ euclGluePath s p.1 p.2
      have hgGlue_meas : Measurable gGlue := (continuous_uncurry_euclGluePath s).measurable
      have hmap_glue : (μW.prod μW).map gGlue = μW := map_euclGluePath_euclWienerMeasure d s
      have hFg_int : Integrable (F ∘ gGlue) (μW.prod μW) :=
        Integrable.of_bound ((hF_meas.comp hgGlue_meas).aestronglyMeasurable)
          (max M₁ 0 * max M₂ 0) (.of_forall fun p ↦ hF_bd (gGlue p))
      calc ∫ w, F w ∂μW
          = ∫ w, F w ∂((μW.prod μW).map gGlue) := by rw [hmap_glue]
        _ = ∫ p, F (gGlue p) ∂(μW.prod μW) :=
            integral_map hgGlue_meas.aemeasurable hF_meas.aestronglyMeasurable
        _ = ∫ w₁, (∫ w₂, F (euclGluePath s w₁ w₂) ∂μW) ∂μW := integral_prod _ hFg_int
        _ = ∫ w₁, G (pathStop s (skorokhodMap Ω z w₁)) *
              (∫ ω', H ω' ∂skorokhodWienerPathLaw Ω (skorokhodMap Ω z w₁ s)) ∂μW := by
            refine integral_congr_ae (.of_forall fun w₁ ↦ ?_)
            have hzs_cl : skorokhodMap Ω z w₁ s ∈ closure Ω :=
              (isSkorokhodSolution_iff.mp (isSkorokhodSolution_skorokhodMap hΩ hz w₁)).1 s
            have hstep : ∀ w₂, F (euclGluePath s w₁ w₂) =
                G (pathStop s (skorokhodMap Ω z w₁)) *
                  H (skorokhodMap Ω (skorokhodMap Ω z w₁ s) w₂) := fun w₂ ↦ by
              have hstop_eq : pathStop s (skorokhodMap Ω z (euclGluePath s w₁ w₂)) =
                  pathStop s (skorokhodMap Ω z w₁) := by
                rw [← skorokhodMap_pathStop hΩ hz s (euclGluePath s w₁ w₂), pathStop_euclGluePath,
                  skorokhodMap_pathStop hΩ hz s w₁]
              have hval_s : skorokhodMap Ω z (euclGluePath s w₁ w₂) s = skorokhodMap Ω z w₁ s := by
                have h := DFunLike.congr_fun hstop_eq s
                simpa only [pathStop_apply, min_self] using h
              have hshift_eq : pathShift s (skorokhodMap Ω z (euclGluePath s w₁ w₂)) =
                  skorokhodMap Ω (skorokhodMap Ω z w₁ s) w₂ := by
                rw [skorokhodMap_pathShift hΩ hz s (euclGluePath s w₁ w₂), hval_s]
                exact skorokhodMap_congr_sub_zero hΩ hzs_cl fun u ↦ by
                  ext i; simp only [pathShift_apply, euclGluePath_apply, min_eq_right le_add_self,
                    add_tsub_cancel_right, zero_add, min_self, tsub_self, sub_self, add_zero,
                    PiLp.add_apply, PiLp.sub_apply]; ring
              dsimp only [F]; rw [hstop_eq, hshift_eq]
            simp_rw [hstep, integral_const_mul, skorokhodWienerPathLaw_of_mem_closure hzs_cl,
              integral_map (continuous_skorokhodMap_right hΩ hzs_cl).measurable.aemeasurable
                hH.aestronglyMeasurable]
            rfl
    · rw [skorokhodWienerPathLaw_of_notMem_closure hz]
      have hsmL : StronglyMeasurable (fun ω ↦ G (pathStop s ω) * H (pathShift s ω)) :=
        ((hG.comp (measurable_pathStop s)).mul
          (hH.comp (measurable_pathShift s))).stronglyMeasurable
      let κ : Kernel (EuclideanSpace ℝ (Fin d)) C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
        ⟨skorokhodWienerPathLaw Ω, hP_meas⟩
      have : IsMarkovKernel κ := ⟨hprob⟩
      have hsmR : StronglyMeasurable
          (fun ω ↦ G (pathStop s ω) * ∫ ω', H ω' ∂skorokhodWienerPathLaw Ω (ω s)) :=
        (hG.comp (measurable_pathStop s)).stronglyMeasurable.mul
          ((hH.stronglyMeasurable.integral_kernel (κ := κ)).comp_measurable
            (ContinuousMap.measurable_eval s))
      rw [constPathLaw_def, integral_dirac' _ _ hsmL, integral_dirac' _ _ hsmR,
        ContinuousMap.const_apply, skorokhodWienerPathLaw_of_notMem_closure hz,
        constPathLaw_def, integral_dirac' _ _ hH.stronglyMeasurable,
        pathStop_const, pathShift_const]

end SkorokhodRealizationAndMarkov

/-! ### 3. Dyadic Euler–Skorokhod Approximation and Neumann Submartingale Property -/
section NeumannSubmartingale
variable {d : ℕ}

private lemma norm_inwardUnitNormal_le_one {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (x : EuclideanSpace ℝ (Fin d)) :
    ‖inwardUnitNormal Ω x‖ ≤ 1 := by
  by_cases hx : x ∈ frontier Ω
  · rw [hΩ.norm_inwardUnitNormal hx]
  · rw [inwardUnitNormal_of_not_mem_frontier hx, norm_zero]; exact zero_le_one

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    obtain ⟨hint_s, hval_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s')
    simp_rw [Finset.sum_insert ha]
    exact ⟨hfa.add hint_s, (integral_add hfa hint_s).trans (by rw [hval_s])⟩

private lemma preimage_pathStop_eq_of_measurableSet_pathFiltration
    {S : Type*} [TopologicalSpace S] [SecondCountableTopology S] [MetrizableSpace S]
    [MeasurableSpace S] [BorelSpace S] (s : ℝ≥0) {A : Set C(ℝ≥0, S)}
    (hA : MeasurableSet[pathFiltration S s] A) :
    MeasurableSet A ∧ pathStop s ⁻¹' A = A := by
  have hsub : ∀ u ≤ s, MeasurableSpace.comap (fun ω : C(ℝ≥0, S) ↦ ω u) inferInstance ≤
      MeasurableSpace.comap (pathStop s) inferInstance := by
    rintro u hu _ ⟨B, hB, rfl⟩
    refine ⟨(fun ω : C(ℝ≥0, S) ↦ ω u) ⁻¹' B, (continuous_eval_const u).measurable hB, ?_⟩
    ext ω; simp [min_eq_left hu]
  have hle : pathFiltration S s ≤ MeasurableSpace.comap (pathStop s) inferInstance := by
    rw [pathFiltration_def]; exact iSup₂_le hsub
  obtain ⟨C, hC, rfl⟩ := hle A hA
  exact ⟨measurable_pathStop s hC, by ext ω; simp⟩

private lemma exists_stopped_Ico_sum_eq {Q : ℕ → Prop} [DecidablePred Q]
    (hanti : ∀ k, Q (k + 1) → Q k) (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∃ m, a ≤ m ∧ m ≤ b ∧
      ∑ k ∈ Finset.Ico a b, (if Q k then f (k + 1) - f k else 0) = f m - f a := by
  have hall_down : ∀ m, Q m → ∀ k ≤ m, Q k := fun m ↦ by
    induction m with
    | zero => intro h0 k hk; rwa [Nat.le_zero.mp hk]
    | succ m' ih_m =>
      intro hm k hk
      rcases eq_or_lt_of_le hk with rfl | hlt_m
      · exact hm
      · exact ih_m (hanti m' hm) k (Nat.lt_succ_iff.mp hlt_m)
  induction b with
  | zero =>
    rw [Nat.le_zero.mp hab, Finset.Ico_self, Finset.sum_empty]
    exact ⟨0, le_rfl, le_rfl, (sub_self _).symm⟩
  | succ b' ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [Finset.Ico_self, Finset.sum_empty]; exact ⟨b' + 1, le_rfl, le_rfl, (sub_self _).symm⟩
    · have hab' : a ≤ b' := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hab']
      by_cases hQb : Q b'
      · have hsum_all : ∑ k ∈ Finset.Ico a b', (if Q k then f (k + 1) - f k else 0) =
            ∑ k ∈ Finset.Ico a b', (f (k + 1) - f k) :=
          Finset.sum_congr rfl fun k hk ↦
            ite_eq_left (hall_down b' hQb k (Finset.mem_Ico.mp hk).2.le)
        rw [hsum_all, ite_eq_left hQb, Finset.sum_Ico_sub f hab']
        exact ⟨b' + 1, hab, le_rfl, by ring⟩
      · obtain ⟨m, ham, hmb, hsum⟩ := ih hab'
        rw [hsum, ite_eq_right hQb, add_zero]
        exact ⟨m, ham, hmb.trans (Nat.le_succ b'), rfl⟩

private lemma le_dyadicCeil (n : ℕ) (r : ℝ≥0) :
    r ≤ ((⌈r * (2 : ℝ≥0) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n) :=
  (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)

private lemma dyadicCeil_lt (n : ℕ) (r : ℝ≥0) :
    ((⌈r * (2 : ℝ≥0) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n) < r + ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [div_lt_iff₀ (by positivity), add_mul, inv_mul_cancel₀ (by positivity)]
  exact Nat.ceil_lt_add_one (by positivity)

private lemma tendsto_dyadic_ceil_grid (r : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ((⌈r * (2 : ℝ≥0) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n)) atTop (𝓝 r) := by
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n ↦ NNReal.coe_le_coe.mpr (le_dyadicCeil n r))
    (fun n ↦ (NNReal.coe_lt_coe.mpr (dyadicCeil_lt n r)).le)
  simpa [inv_pow] using (tendsto_const_nhds (x := (r : ℝ))).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num))

private lemma intervalIntegral_sum_Ico_grid {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ)
    {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b,
        ∫ u in (((k : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)..
          ((((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ), g u =
      ∫ u in (((a : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)..
        (((b : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ), g u := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]; simp
  | succ b' ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b' := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hab', ih hab']
      exact intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _)

private lemma abs_intervalIntegral_endpoints_sub_le {g : ℝ → ℝ} (hg : Continuous g) {M₂ : ℝ}
    (hM₂ : ∀ x, |g x| ≤ M₂) (a a' b b' : ℝ) :
    |(∫ u in a'..b', g u) - ∫ u in a..b, g u| ≤ M₂ * |a' - a| + M₂ * |b' - b| := by
  have hi : ∀ x y, IntervalIntegrable g volume x y := fun x y ↦ hg.intervalIntegrable x y
  have h1 := intervalIntegral.integral_interval_sub_left (hi 0 b') (hi 0 a')
  have h2 := intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)
  have h3 := intervalIntegral.integral_interval_sub_left (hi 0 b') (hi 0 b)
  have h4 := intervalIntegral.integral_interval_sub_left (hi 0 a') (hi 0 a)
  have hrew : (∫ u in a'..b', g u) - (∫ u in a..b, g u) =
      (∫ u in b..b', g u) - (∫ u in a..a', g u) := by linarith
  have hb : |∫ u in b..b', g u| ≤ M₂ * |b' - b| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦
      (Real.norm_eq_abs _).trans_le (hM₂ u)
  have ha : |∫ u in a..a', g u| ≤ M₂ * |a' - a| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦
      (Real.norm_eq_abs _).trans_le (hM₂ u)
  rw [hrew]
  linarith [abs_sub (∫ u in b..b', g u) (∫ u in a..a', g u)]

private lemma skorokhodStepLocalTime_eq_sum_range (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (n m : ℕ) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    skorokhodStepLocalTime Ω ρ z n m w =
      ∑ j ∈ Finset.range m, skorokhodStepPush Ω ρ z n j w := by
  induction m with
  | zero => simp [skorokhodStepLocalTime_zero]
  | succ m' ih => rw [skorokhodStepLocalTime_succ, Finset.sum_range_succ, ih]

private lemma step_φ_sub_ge {α r₀ M : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ closure Ω) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hbc : ∀ q ∈ frontier Ω, 0 ≤ ⟪gradient φ q, inwardUnitNormal Ω q⟫_ℝ)
    {ρ₀ R M_H η δ osc_val : ℝ} (hρ₀_pos : 0 < ρ₀) (hMH_pos : 0 < M_H)
    (hη_pos : 0 < η) (hδ_pos : 0 < δ)
    (hMH : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 2 * ρ₀),
      ‖iteratedFDeriv ℝ 2 φ y‖ ≤ M_H)
    (hδ_uc : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 2 * ρ₀),
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 2 * ρ₀),
        dist x y < δ → dist (iteratedFDeriv ℝ 2 φ x) (iteratedFDeriv ℝ 2 φ y) < η)
    (n k : ℕ) (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) {ind_val : ℝ}
    (hmin_osc :
      min ρ₀ ‖w (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)‖ ≤ osc_val)
    (hind : ind_val = 0 ∨ (ind_val = 1 ∧ ‖skorokhodStepState Ω ρ₀ z n k w‖ ≤ R)) :
    let Δw := w (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) - w ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)
    let Zk := skorokhodStepState Ω ρ₀ z n k w
    let dk := skorokhodStepPush Ω ρ₀ z n k w
    ind_val * (φ (skorokhodStepState Ω ρ₀ z n (k + 1) w) - φ Zk) ≥
      ind_val * ⟪gradient φ Zk, clampIncrement ρ₀ Δw⟫_ℝ +
        (1 / 2 : ℝ) * ind_val * iteratedFDeriv ℝ 2 φ Zk (fun _ ↦ clampIncrement ρ₀ Δw) -
        (7 / 2 : ℝ) * M_H * (ind_val * dk * osc_val) -
        (4 * η * ‖Δw‖ ^ 2 + (32 * M_H / δ ^ 2) * ‖Δw‖ ^ 4) := by
  intro Δw Zk dk
  have h4_nn : 0 ≤ 4 * η * ‖Δw‖ ^ 2 + (32 * M_H / δ ^ 2) * ‖Δw‖ ^ 4 := by positivity
  rcases hind with h0 | ⟨h1, hZk_norm⟩
  · rw [h0]; simp only [zero_mul]; linarith only [h4_nn]
  · rw [h1]; simp only [one_mul]
    let K_ball : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 (R + 2 * ρ₀)
    let Zk1 := skorokhodStepState Ω ρ₀ z n (k + 1) w
    let ΔZ := Zk1 - Zk
    let Δcl := clampIncrement ρ₀ Δw
    let νk1 := inwardUnitNormal Ω Zk1
    have hk1 : (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) = ((k : ℝ≥0) + 1) / (2 : ℝ≥0) ^ n := by
      push_cast; rfl
    have hZk_Add : Zk1 = Zk + ΔZ := (add_sub_cancel Zk Zk1).symm
    have hΔZ_eq : ΔZ = Δcl + dk • νk1 := by
      dsimp only [Δcl, Δw]; rw [hk1]; exact skorokhodStepState_succ_sub hΩ ρ₀ hz n k w
    have hdk_nn : 0 ≤ dk := skorokhodStepPush_nonneg Ω ρ₀ z n k w
    have hdk_le_min : dk ≤ min ρ₀ ‖Δw‖ := by
      dsimp only [Δw]; rw [hk1]; exact skorokhodStepPush_le hz hρ₀_pos.le n k w
    have hΔcl_le : ‖Δcl‖ ≤ min ρ₀ ‖Δw‖ :=
      le_min (norm_clampIncrement_le hρ₀_pos.le Δw) (norm_clampIncrement_le_norm hρ₀_pos.le Δw)
    have hν_le : ‖dk • νk1‖ ≤ dk := by
      rw [norm_smul, Real.norm_of_nonneg hdk_nn]
      exact mul_le_of_le_one_right hdk_nn (norm_inwardUnitNormal_le_one hΩ Zk1)
    have hΔZ_le_2min : ‖ΔZ‖ ≤ 2 * min ρ₀ ‖Δw‖ := by
      rw [hΔZ_eq]; exact (norm_add_le _ _).trans (by linarith)
    have hΔZ_le_2ρ : ‖ΔZ‖ ≤ 2 * ρ₀ :=
      hΔZ_le_2min.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)
    have hΔZ_le_2w : ‖ΔZ‖ ≤ 2 * ‖Δw‖ :=
      hΔZ_le_2min.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)
    have hΔZ_sq_le : ‖ΔZ‖ ^ 2 ≤ 4 * ‖Δw‖ ^ 2 := by
      nlinarith only [hΔZ_le_2w, norm_nonneg ΔZ, norm_nonneg Δw]
    have hseg_K : ∀ θ ∈ Icc (0 : ℝ) 1, Zk + θ • ΔZ ∈ K_ball := fun θ hθ ↦ by
      rw [mem_closedBall_zero_iff]
      have htri := norm_add_le Zk (θ • ΔZ)
      rw [norm_smul, Real.norm_of_nonneg hθ.1] at htri
      nlinarith only [htri, hZk_norm, hΔZ_le_2ρ, hθ.1, hθ.2, norm_nonneg ΔZ]
    have hZk_K : Zk ∈ K_ball := by simpa using hseg_K 0 ⟨le_rfl, zero_le_one⟩
    have hZk1_K : Zk1 ∈ K_ball := by simpa [← hZk_Add] using hseg_K 1 ⟨zero_le_one, le_rfl⟩
    have htay : |φ Zk1 - φ Zk - ⟪gradient φ Zk, ΔZ⟫_ℝ -
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 φ Zk (fun _ ↦ ΔZ)| ≤
        4 * η * ‖Δw‖ ^ 2 + (32 * M_H / δ ^ 2) * ‖Δw‖ ^ 4 := by
      rw [hZk_Add]
      by_cases hlt_δ : ‖ΔZ‖ < δ
      · have hb1 := abs_taylor_two_sub_le hφ Zk ΔZ fun θ hθ ↦ by
          have hd_θ : dist (Zk + θ • ΔZ) Zk < δ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
            exact (mul_le_of_le_one_left (norm_nonneg ΔZ) hθ.2).trans_lt hlt_δ
          rw [← dist_eq_norm]
          exact (hδ_uc _ (hseg_K θ hθ) _ hZk_K hd_θ).le
        have h2 : (0 : ℝ) ≤ (32 * M_H / δ ^ 2) * ‖Δw‖ ^ 4 := by positivity
        nlinarith only [hb1, hΔZ_sq_le, hη_pos, h2]
      · push Not at hlt_δ
        have hb2 := abs_taylor_two_sub_le hφ Zk ΔZ (η := 2 * M_H) fun θ hθ ↦
          (norm_sub_le _ _).trans (by linarith [hMH _ (hseg_K θ hθ), hMH _ hZk_K])
        have hδ2_pos : 0 < δ ^ 2 := by positivity
        have hδ_le_4w : δ ^ 2 ≤ 4 * ‖Δw‖ ^ 2 := by
          nlinarith only [hlt_δ, hδ_pos, norm_nonneg ΔZ, hΔZ_sq_le]
        have hratio : 1 ≤ 4 * ‖Δw‖ ^ 2 / δ ^ 2 := (one_le_div hδ2_pos).mpr hδ_le_4w
        have h8 : 2 * M_H * ‖ΔZ‖ ^ 2 ≤ 8 * M_H * ‖Δw‖ ^ 2 := by
          nlinarith only [hMH_pos, hΔZ_sq_le]
        have h32 : 8 * M_H * ‖Δw‖ ^ 2 ≤ (32 * M_H / δ ^ 2) * ‖Δw‖ ^ 4 :=
          (le_mul_of_one_le_right (by positivity) hratio).trans_eq
            (by field_simp [hδ2_pos.ne']; ring)
        have h4η_nn : 0 ≤ 4 * η * ‖Δw‖ ^ 2 := by positivity
        linarith only [hb2, h8, h32, h4η_nn]
    have hbc_k1 : 0 ≤ dk * ⟪gradient φ Zk1, νk1⟫_ℝ := by
      rcases eq_or_lt_of_le hdk_nn with hdk0 | hdk_pos
      · rw [← hdk0, zero_mul]
      · exact mul_nonneg hdk_nn
          (hbc Zk1 (skorokhodStepState_succ_mem_frontier_of_push_pos hΩ hz hdk_pos))
    have hgr_diff : |⟪gradient φ Zk, νk1⟫_ℝ - ⟪gradient φ Zk1, νk1⟫_ℝ| ≤
        2 * M_H * osc_val := by
      rw [← inner_sub_left]
      have hcs := (abs_real_inner_le_norm (gradient φ Zk - gradient φ Zk1) νk1).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_inwardUnitNormal_le_one hΩ Zk1))
      have hlip := norm_gradient_sub_le_of_closedBall hφ hMH hZk_K hZk1_K
      rw [show Zk - Zk1 = -ΔZ by dsimp [ΔZ]; abel, norm_neg] at hlip
      nlinarith only [hcs, hlip, hΔZ_le_2min, hmin_osc, hMH_pos]
    have hgr_lb : -2 * M_H * (dk * osc_val) ≤ dk * ⟪gradient φ Zk, νk1⟫_ℝ := by
      have hsub := neg_le_of_abs_le hgr_diff
      have hmul := mul_le_mul_of_nonneg_left
        (show -2 * M_H * osc_val ≤ ⟪gradient φ Zk, νk1⟫_ℝ - ⟪gradient φ Zk1, νk1⟫_ℝ
          by linarith only [hsub]) hdk_nn
      nlinarith only [hmul, hbc_k1]
    have h1st : ⟪gradient φ Zk, ΔZ⟫_ℝ =
        ⟪gradient φ Zk, Δcl⟫_ℝ + dk * ⟪gradient φ Zk, νk1⟫_ℝ := by
      rw [hΔZ_eq, inner_add_right, real_inner_smul_right]
    have h2nd : |iteratedFDeriv ℝ 2 φ Zk (fun _ ↦ ΔZ) -
        iteratedFDeriv ℝ 2 φ Zk (fun _ ↦ Δcl)| ≤ 3 * M_H * (dk * osc_val) := by
      have hc := cmlm_two_add_sub_le (iteratedFDeriv ℝ 2 φ Zk) Δcl (dk • νk1)
      rw [← hΔZ_eq] at hc
      have hB_le : ‖iteratedFDeriv ℝ 2 φ Zk‖ ≤ M_H := hMH Zk hZk_K
      have hcl_osc : ‖Δcl‖ ≤ osc_val := hΔcl_le.trans hmin_osc
      have hdk_osc : dk ≤ osc_val := hdk_le_min.trans hmin_osc
      have hquad : 2 * ‖Δcl‖ * ‖dk • νk1‖ + ‖dk • νk1‖ ^ 2 ≤ 3 * (dk * osc_val) := by
        nlinarith only [hcl_osc, hdk_osc, hν_le, hdk_nn, norm_nonneg Δcl, norm_nonneg (dk • νk1)]
      exact hc.trans ((mul_le_mul hB_le hquad (by positivity) hMH_pos.le).trans_eq (by ring))
    linarith only [neg_le_of_abs_le htay, neg_le_of_abs_le h2nd, h1st, hgr_lb]

/-- **Stroock–Varadhan reflected Brownian property of `skorokhodWienerPathLaw`**: on any open
domain `Ω ⊆ ℝ^d` admitting a uniformly $C^{2,\alpha}$ defining-function boundary,
`skorokhodWienerPathLaw Ω` satisfies `IsReflectedBrownianLaw Ω`. -/
theorem isReflectedBrownianLaw_skorokhodWienerPathLaw {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) :
    IsReflectedBrownianLaw Ω (skorokhodWienerPathLaw Ω) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hmarkov := isMarkovPathLawFamily_skorokhodWienerPathLaw hΩ
  refine ⟨hmarkov, fun _ hz ↦ skorokhodWienerPathLaw_of_notMem_closure hz,
    fun z hz ↦ ?_, fun f ↦ continuousOn_integral_skorokhodWienerPathLaw hΩ f,
    fun z hz φ hφ hM₀_ex hM₂_ex hbc ↦ ?_⟩
  · have hclosed : IsClosed {ω : C(ℝ≥0, E) | ∀ t : ℝ≥0, ω t ∈ closure Ω} := by
      rw [show {ω : C(ℝ≥0, E) | ∀ t : ℝ≥0, ω t ∈ closure Ω} =
          ⋂ t : ℝ≥0, (fun ω : C(ℝ≥0, E) ↦ ω t) ⁻¹' closure Ω by ext ω; simp]
      exact isClosed_iInter fun t ↦ isClosed_closure.preimage (continuous_eval_const t)
    rw [skorokhodWienerPathLaw_of_mem_closure hz,
      ae_map_iff (continuous_skorokhodMap_right hΩ hz).measurable.aemeasurable
        hclosed.measurableSet]
    exact .of_forall fun w t ↦
      (isSkorokhodSolution_iff.mp (isSkorokhodSolution_skorokhodMap hΩ hz w)).1 t
  · obtain ⟨M₀_raw, hM₀_raw⟩ := hM₀_ex; obtain ⟨M₂_raw, hM₂_raw⟩ := hM₂_ex
    let M₀ : ℝ := max M₀_raw 0; let M₂ : ℝ := max M₂_raw 0
    have hM₀_nn : 0 ≤ M₀ := le_max_right _ _; have hM₂_nn : 0 ≤ M₂ := le_max_right _ _
    have hM₀ : ∀ x, |φ x| ≤ M₀ := fun x ↦ (hM₀_raw x).trans (le_max_left _ _)
    have hM₂ : ∀ x, |Δ φ x| ≤ M₂ := fun x ↦ (hM₂_raw x).trans (le_max_left _ _)
    have hΔ_cont : Continuous (Δ φ) := continuous_laplacian_of_contDiff hφ
    let Mproc : ℝ≥0 → C(ℝ≥0, E) → ℝ := fun t ω ↦
      φ (ω t) - φ (ω 0) - (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω (Real.toNNReal s))
    have hM_meas_borel : ∀ t : ℝ≥0, Measurable (Mproc t) := fun t ↦ by
      have hint_m : Measurable (fun ω : C(ℝ≥0, E) ↦
          ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω s.toNNReal)) :=
        measurable_intervalIntegral_zero measurable_const (fun _ ↦ t.coe_nonneg)
          (hΔ_cont.comp (continuous_eval.comp
            (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))).measurable
      exact ((hφ.continuous.measurable.comp (ContinuousMap.measurable_eval t)).sub
        (hφ.continuous.measurable.comp (ContinuousMap.measurable_eval 0))).sub
        (measurable_const.mul hint_m)
    have hM_adp : StronglyAdapted (pathFiltration E) Mproc := fun t ↦ by
      have hstop_eq : Mproc t = Mproc t ∘ pathStop t := funext fun ω ↦ by
        dsimp only [Mproc, Function.comp_apply]
        have h1 : pathStop t ω t = ω t := by simp
        have h0 : pathStop t ω 0 = ω 0 := by simp
        have hint : (∫ s in (0 : ℝ)..(t : ℝ), Δ φ (pathStop t ω s.toNNReal)) =
            ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω s.toNNReal) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le t.coe_nonneg] at hs
            simp [Real.toNNReal_le_iff_le_coe.mpr hs.2]
        rw [h1, h0, hint]
      rw [hstop_eq]
      exact ((hM_meas_borel t).comp (measurable_pathStop_pathFiltration t)).stronglyMeasurable
    have hM_bd :
        ∀ (t : ℝ≥0) (ω : C(ℝ≥0, E)), |Mproc t ω| ≤ 2 * M₀ + (1 / 2 : ℝ) * M₂ * (t : ℝ) :=
      fun t ω ↦ by
        have hint_le : |∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω s.toNNReal)| ≤ M₂ * (t : ℝ) := by
          rw [← Real.norm_eq_abs]
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun s : ℝ ↦ Δ φ (ω s.toNNReal)) (a := (0 : ℝ)) (b := (t : ℝ)) (C := M₂)
            fun s _ ↦ (Real.norm_eq_abs _).trans_le (hM₂ _)
          simpa [sub_zero, abs_of_nonneg t.coe_nonneg] using h1
        dsimp only [Mproc]
        have htri1 := abs_sub (φ (ω t) - φ (ω 0))
          ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω s.toNNReal))
        have htri2 := abs_sub (φ (ω t)) (φ (ω 0))
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri1
        linarith [hM₀ (ω t), hM₀ (ω 0)]
    have hP_prob := hmarkov.isProbabilityMeasure z
    have hM_int : ∀ t : ℝ≥0, Integrable (Mproc t) (skorokhodWienerPathLaw Ω z) := fun t ↦
      Integrable.of_bound (hM_meas_borel t).aestronglyMeasurable
        (2 * M₀ + (1 / 2 : ℝ) * M₂ * (t : ℝ))
        (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hM_bd t ω))
    refine submartingale_of_setIntegral_le hM_adp hM_int fun s t hst E_set hE_filt ↦ ?_
    rcases eq_or_lt_of_le hst with rfl | hst_lt
    · exact le_rfl
    obtain ⟨hE_meas, hE_stop⟩ := preimage_pathStop_eq_of_measurableSet_pathFiltration s hE_filt
    let μW := euclWienerMeasure d
    have hsk_meas := (continuous_skorokhodMap_right hΩ hz).measurable
    let E' : Set C(ℝ≥0, E) := skorokhodMap Ω z ⁻¹' E_set
    have hE'_meas : MeasurableSet E' := hsk_meas hE_meas
    have hmem_stop : ∀ u : C(ℝ≥0, E), u ∈ E_set ↔ pathStop s u ∈ E_set := fun u ↦ by
      nth_rw 1 [← hE_stop]; rfl
    have hE'_stop_s : pathStop s ⁻¹' E' = E' := by
      ext w; simp only [E', mem_preimage]
      rw [hmem_stop (skorokhodMap Ω z (pathStop s w)), skorokhodMap_pathStop hΩ hz s w,
        ← hmem_stop (skorokhodMap Ω z w)]
    have hE'_stop_ge : ∀ {r : ℝ≥0}, s ≤ r → pathStop r ⁻¹' E' = E' := fun {r} hsr ↦ by
      ext w; nth_rw 1 [← hE'_stop_s]
      simp only [mem_preimage, pathStop_pathStop, min_eq_left hsr]
      rw [← mem_preimage, hE'_stop_s]
    have hset_eq : ∀ r : ℝ≥0, ∫ ω in E_set, Mproc r ω ∂skorokhodWienerPathLaw Ω z =
        ∫ w in E', Mproc r (skorokhodMap Ω z w) ∂μW := fun r ↦ by
      rw [skorokhodWienerPathLaw_of_mem_closure hz,
        setIntegral_map hE_meas (hM_meas_borel r).aestronglyMeasurable hsk_meas.aemeasurable]
    have hMt_on : IntegrableOn (fun w ↦ Mproc t (skorokhodMap Ω z w)) E' μW :=
      (Integrable.of_bound (f := fun w ↦ Mproc t (skorokhodMap Ω z w))
        ((hM_meas_borel t).comp hsk_meas).aestronglyMeasurable _
        (.of_forall fun w ↦ (Real.norm_eq_abs _).trans_le (hM_bd t _))).integrableOn
    have hMs_on : IntegrableOn (fun w ↦ Mproc s (skorokhodMap Ω z w)) E' μW :=
      (Integrable.of_bound (f := fun w ↦ Mproc s (skorokhodMap Ω z w))
        ((hM_meas_borel s).comp hsk_meas).aestronglyMeasurable _
        (.of_forall fun w ↦ (Real.norm_eq_abs _).trans_le (hM_bd s _))).integrableOn
    let target : C(ℝ≥0, E) → ℝ := fun w ↦
      E'.indicator (fun _ ↦ (1 : ℝ)) w *
        (Mproc t (skorokhodMap Ω z w) - Mproc s (skorokhodMap Ω z w))
    have hgoal_eq : (∫ ω in E_set, Mproc t ω ∂skorokhodWienerPathLaw Ω z) -
        (∫ ω in E_set, Mproc s ω ∂skorokhodWienerPathLaw Ω z) = ∫ w, target w ∂μW := by
      rw [hset_eq t, hset_eq s, ← integral_sub hMt_on hMs_on, ← integral_indicator hE'_meas]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      by_cases hw : w ∈ E' <;> simp [target, hw]
    rw [← sub_nonneg, hgoal_eq]
    have htarget_meas : Measurable target :=
      (measurable_const.indicator hE'_meas).mul
        (((hM_meas_borel t).comp hsk_meas).sub ((hM_meas_borel s).comp hsk_meas))
    let C_bd : ℝ := 2 * M₀ + (1 / 2 : ℝ) * M₂ * ((t : ℝ) + 2)
    have htarget_eq : ∀ w, Mproc t (skorokhodMap Ω z w) - Mproc s (skorokhodMap Ω z w) =
        (φ (skorokhodMap Ω z w t) - φ (skorokhodMap Ω z w s)) -
          (1 / 2 : ℝ) * ∫ u in (s : ℝ)..(t : ℝ), Δ φ (skorokhodMap Ω z w u.toNNReal) := fun w ↦ by
      let g_w : ℝ → ℝ := fun u ↦ Δ φ (skorokhodMap Ω z w u.toNNReal)
      have hg_w : Continuous g_w :=
        hΔ_cont.comp ((skorokhodMap Ω z w).continuous.comp continuous_real_toNNReal)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hg_w.intervalIntegrable (μ := volume) (0 : ℝ) (s : ℝ))
        (hg_w.intervalIntegrable (μ := volume) (s : ℝ) (t : ℝ))
      change (φ (skorokhodMap Ω z w t) - φ (skorokhodMap Ω z w 0) -
          (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..(t : ℝ), g_w u) -
        (φ (skorokhodMap Ω z w s) - φ (skorokhodMap Ω z w 0) -
          (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..(s : ℝ), g_w u) =
        (φ (skorokhodMap Ω z w t) - φ (skorokhodMap Ω z w s)) -
          (1 / 2 : ℝ) * ∫ u in (s : ℝ)..(t : ℝ), g_w u
      linarith
    have htarget_bd : ∀ w, |target w| ≤ C_bd := fun w ↦ by
      dsimp only [target]; rw [htarget_eq w]
      have hind_le : |E'.indicator (fun _ ↦ (1 : ℝ)) w| ≤ 1 := by
        by_cases hw : w ∈ E' <;> simp [hw]
      have hint_st : |∫ u in (s : ℝ)..(t : ℝ), Δ φ (skorokhodMap Ω z w u.toNNReal)| ≤
          M₂ * ((t : ℝ) + 2) := by
        rw [← Real.norm_eq_abs]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun u : ℝ ↦ Δ φ (skorokhodMap Ω z w u.toNNReal)) (a := (s : ℝ)) (b := (t : ℝ))
          (C := M₂) fun u _ ↦ (Real.norm_eq_abs _).trans_le (hM₂ _)
        rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [s.coe_nonneg]) hM₂_nn)
      have hdiff_le : |(φ (skorokhodMap Ω z w t) - φ (skorokhodMap Ω z w s)) -
          (1 / 2 : ℝ) * ∫ u in (s : ℝ)..(t : ℝ), Δ φ (skorokhodMap Ω z w u.toNNReal)| ≤ C_bd := by
        have ht1 := abs_sub (φ (skorokhodMap Ω z w t) - φ (skorokhodMap Ω z w s))
          ((1 / 2 : ℝ) * ∫ u in (s : ℝ)..(t : ℝ), Δ φ (skorokhodMap Ω z w u.toNNReal))
        have ht2 := abs_sub (φ (skorokhodMap Ω z w t)) (φ (skorokhodMap Ω z w s))
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht1
        dsimp only [C_bd]
        linarith [hM₀ (skorokhodMap Ω z w t), hM₀ (skorokhodMap Ω z w s)]
      rw [abs_mul]
      exact (mul_le_mul hind_le hdiff_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have htarget_int : Integrable target μW :=
      Integrable.of_bound htarget_meas.aestronglyMeasurable C_bd
        (.of_forall fun w ↦ (Real.norm_eq_abs _).trans_le (htarget_bd w))
    let ρ₀ : ℝ := (4 * (M / 2 + 2 / r₀ + 1))⁻¹
    have hρ₀_pos : 0 < ρ₀ := by have := hΩ.radius_pos; have := hΩ.bound_pos; positivity
    let ks : ℕ → ℕ := fun n ↦ ⌈s * (2 : ℝ≥0) ^ n⌉₊
    let kt : ℕ → ℕ := fun n ↦ ⌈t * (2 : ℝ≥0) ^ n⌉₊
    have hkst : ∀ n, ks n ≤ kt n :=
      fun n ↦ Nat.ceil_mono (mul_le_mul_of_nonneg_right hst (by positivity))
    let tGrid : ℕ → ℕ → ℝ≥0 := fun n k ↦ (k : ℝ≥0) / (2 : ℝ≥0) ^ n
    have htGrid_ks_ge : ∀ n, s ≤ tGrid n (ks n) := fun n ↦ le_dyadicCeil n s
    have htGrid_kt_le : ∀ n, tGrid n (kt n) ≤ t + 1 := fun n ↦
      (dyadicCeil_lt n t).le.trans (add_le_add le_rfl
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))))
    have hspan_le : ∀ n, ((kt n - ks n : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n) ≤ (t : ℝ) + 2 :=
      fun n ↦ by
        have hle := NNReal.coe_le_coe.mpr (htGrid_kt_le n)
        have hsub : ((kt n - ks n : ℕ) : ℝ) ≤ (kt n : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        calc ((kt n - ks n : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n)
            ≤ (kt n : ℝ) / (2 : ℝ) ^ n := by
              rw [mul_one_div]; exact div_le_div_of_nonneg_right hsub (by positivity)
          _ ≤ (t : ℝ) + 1 := by simpa [tGrid] using hle
          _ ≤ (t : ℝ) + 2 := by linarith
    let A_set : ℝ → Set C(ℝ≥0, E) := fun R ↦
      {w | ‖(skorokhodMap Ω z w).restrict (Icc (0 : ℝ≥0) (t + 2))‖ +
        skorokhodLocalTime Ω z w (t + 2) < R - 1}
    have hA_open : ∀ R, IsOpen (A_set R) := fun R ↦
      isOpen_lt ((((ContinuousMap.continuous_restrict (Icc (0 : ℝ≥0) (t + 2))).comp
        (continuous_skorokhodMap_right hΩ hz)).norm).add
        ((continuous_eval_const (t + 2)).comp (continuous_skorokhodLocalTime_right hΩ hz)))
        continuous_const
    have hR_bound : ∀ R : ℝ, ‖z‖ + 2 < R →
        -2 * C_bd * μW.real (A_set R)ᶜ ≤ ∫ w, target w ∂μW := fun R hR ↦ by
      classical
      suffices hη_all : ∀ ε_top : ℝ, 0 < ε_top →
          -2 * C_bd * μW.real (A_set R)ᶜ - ε_top ≤ ∫ w, target w ∂μW by
        exact le_of_forall_pos_le_add fun ε_top hε ↦ by linarith [hη_all ε_top hε]
      intro ε_top hε_top
      let η : ℝ := ε_top / (8 * ((d : ℝ) + 1) * ((t : ℝ) + 2))
      have hη_pos : 0 < η := div_pos hε_top (by positivity)
      have h4η_le : 4 * η * (d : ℝ) * ((t : ℝ) + 2) ≤ ε_top / 2 := by
        calc 4 * η * (d : ℝ) * ((t : ℝ) + 2)
            ≤ 4 * η * ((d : ℝ) + 1) * ((t : ℝ) + 2) := by nlinarith only [t.coe_nonneg, hη_pos]
          _ = ε_top / 2 := by
              dsimp only [η]
              have hden : (8 * ((d : ℝ) + 1) * ((t : ℝ) + 2)) ≠ 0 := by positivity
              field_simp [hden]; ring
      let K_ball : Set E := closedBall 0 (R + 2 * ρ₀)
      obtain ⟨M_H_raw, hMH_raw⟩ := (isCompact_closedBall (0 : E) (R + 2 * ρ₀))
        |>.exists_bound_of_continuousOn
          ((hφ.continuous_iteratedFDeriv (m := 2) (by norm_num)).continuousOn)
      let M_H : ℝ := max M_H_raw 1
      have hMH_pos : 0 < M_H := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hMH : ∀ y ∈ K_ball, ‖iteratedFDeriv ℝ 2 φ y‖ ≤ M_H := fun y hy ↦
        (hMH_raw y hy).trans (le_max_left _ _)
      obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_closedBall (0 : E) (R + 2 * ρ₀)).uniformContinuousOn_of_continuous
          (hφ.continuous_iteratedFDeriv (m := 2) (by norm_num)).continuousOn) η hη_pos
      let Pstop : ℕ → ℕ → C(ℝ≥0, E) → Prop := fun n k w ↦
        ∀ j ≤ k, ‖skorokhodStepState Ω ρ₀ z n j w‖ + skorokhodStepLocalTime Ω ρ₀ z n j w < R
      let Ind : ℕ → ℕ → C(ℝ≥0, E) → ℝ := fun n k w ↦
        if w ∈ E' ∧ Pstop n k w then 1 else 0
      have hPstop_meas : ∀ n k, MeasurableSet {w | Pstop n k w} := fun n k ↦ by
        have heq : {w : C(ℝ≥0, E) | Pstop n k w} = ⋂ j : Fin (k + 1),
            {w | ‖skorokhodStepState Ω ρ₀ z n j.1 w‖ +
              skorokhodStepLocalTime Ω ρ₀ z n j.1 w < R} := by
          ext w; simp only [mem_iInter, Fin.forall_iff, Nat.lt_succ_iff]
          exact ⟨fun h i hi ↦ h i hi, fun h j hj ↦ h j hj⟩
        rw [heq]
        exact MeasurableSet.iInter fun j ↦ (isOpen_lt
          (((continuous_skorokhodStepState hΩ hρ₀_pos le_rfl hz n j.1).norm).add
            (continuous_skorokhodStepLocalTime hΩ hρ₀_pos le_rfl hz n j.1))
          continuous_const).measurableSet
      have hInd_meas : ∀ n k, Measurable (Ind n k) := fun n k ↦ by
        have heq : Ind n k = (E' ∩ {w | Pstop n k w}).indicator 1 := by
          ext w; by_cases hw : w ∈ E' ∧ Pstop n k w <;> simp [Ind, hw]
        rw [heq]; exact measurable_const.indicator (hE'_meas.inter (hPstop_meas n k))
      have hInd_stop : ∀ n k, ks n ≤ k → ∀ w, Ind n k (pathStop (tGrid n k) w) = Ind n k w :=
        fun n k hks_le w ↦ by
          have hs_le : s ≤ tGrid n k :=
            (htGrid_ks_ge n).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hks_le)
              (by positivity))
          have hE'_eq : pathStop (tGrid n k) w ∈ E' ↔ w ∈ E' := by
            change w ∈ pathStop (tGrid n k) ⁻¹' E' ↔ w ∈ E'
            rw [hE'_stop_ge hs_le]
          have hP_eq : Pstop n k (pathStop (tGrid n k) w) ↔ Pstop n k w :=
            forall_congr' fun j ↦ imp_congr_right fun hjk ↦ by
              have hj_le : tGrid n j ≤ tGrid n k :=
                div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) (by positivity)
              rw [skorokhodStepState_pathStop_of_le Ω ρ₀ z n j hj_le w,
                skorokhodStepLocalTime_pathStop_of_le Ω ρ₀ z n j hj_le w]
          dsimp only [Ind]; simp only [hE'_eq, hP_eq]
      let Dn : ℕ → C(ℝ≥0, E) → ℝ := fun n w ↦
        (∑ k ∈ Finset.Ico (ks n) (kt n),
          Ind n k w * (φ (skorokhodStepState Ω ρ₀ z n (k + 1) w) -
            φ (skorokhodStepState Ω ρ₀ z n k w))) -
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico (ks n) (kt n),
          ((1 : ℝ) / (2 : ℝ) ^ n) * Ind n k w * Δ φ (skorokhodStepState Ω ρ₀ z n k w)
      have hDn_meas : ∀ n, Measurable (Dn n) := fun n ↦
        (Finset.measurable_sum _ fun k _ ↦ (hInd_meas n k).mul
          ((hφ.continuous.comp (continuous_skorokhodStepState hΩ hρ₀_pos le_rfl hz n
            (k + 1))).measurable.sub
            (hφ.continuous.comp (continuous_skorokhodStepState hΩ hρ₀_pos le_rfl hz n
              k)).measurable)).sub
          (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
            ((measurable_const.mul (hInd_meas n k)).mul
              (hΔ_cont.comp (continuous_skorokhodStepState hΩ hρ₀_pos le_rfl hz n k)).measurable)))
      have hDn_bd : ∀ n w, |Dn n w| ≤ C_bd := fun n w ↦ by
        have hanti : ∀ k, (w ∈ E' ∧ Pstop n (k + 1) w) → (w ∈ E' ∧ Pstop n k w) :=
          fun k ⟨hwE, hP⟩ ↦ ⟨hwE, fun j hj ↦ hP j (Nat.le_succ_of_le hj)⟩
        obtain ⟨m, _, _, htel⟩ := exists_stopped_Ico_sum_eq (Q := fun k ↦ w ∈ E' ∧ Pstop n k w)
          hanti (fun k ↦ φ (skorokhodStepState Ω ρ₀ z n k w)) (hkst n)
        have htel' : ∑ k ∈ Finset.Ico (ks n) (kt n),
            Ind n k w * (φ (skorokhodStepState Ω ρ₀ z n (k + 1) w) -
              φ (skorokhodStepState Ω ρ₀ z n k w)) =
            φ (skorokhodStepState Ω ρ₀ z n m w) - φ (skorokhodStepState Ω ρ₀ z n (ks n) w) := by
          rw [← htel]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [Ind]; split_ifs <;> ring
        have h1 : |φ (skorokhodStepState Ω ρ₀ z n m w) -
            φ (skorokhodStepState Ω ρ₀ z n (ks n) w)| ≤ 2 * M₀ := by
          have ht := abs_sub (φ (skorokhodStepState Ω ρ₀ z n m w))
            (φ (skorokhodStepState Ω ρ₀ z n (ks n) w))
          linarith [hM₀ (skorokhodStepState Ω ρ₀ z n m w),
            hM₀ (skorokhodStepState Ω ρ₀ z n (ks n) w)]
        have h2 : |(1 / 2 : ℝ) * ∑ k ∈ Finset.Ico (ks n) (kt n),
            ((1 : ℝ) / (2 : ℝ) ^ n) * Ind n k w * Δ φ (skorokhodStepState Ω ρ₀ z n k w)| ≤
            (1 / 2 : ℝ) * M₂ * ((t : ℝ) + 2) := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have hs_le : |∑ k ∈ Finset.Ico (ks n) (kt n),
              ((1 : ℝ) / (2 : ℝ) ^ n) * Ind n k w * Δ φ (skorokhodStepState Ω ρ₀ z n k w)| ≤
              M₂ * ((t : ℝ) + 2) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hterm : ∀ k ∈ Finset.Ico (ks n) (kt n),
                |((1 : ℝ) / (2 : ℝ) ^ n) * Ind n k w * Δ φ (skorokhodStepState Ω ρ₀ z n k w)| ≤
                  M₂ * ((1 : ℝ) / (2 : ℝ) ^ n) := fun k _ ↦ by
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (1 : ℝ) / (2 : ℝ) ^ n)]
              have hI : |Ind n k w| ≤ 1 := by dsimp only [Ind]; split_ifs <;> norm_num
              have hprod := mul_le_mul hI (hM₂ (skorokhodStepState Ω ρ₀ z n k w))
                (abs_nonneg _) zero_le_one
              have hmul := mul_le_mul_of_nonneg_left hprod
                (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ n)
              linarith only [hmul]
            calc ∑ k ∈ Finset.Ico (ks n) (kt n),
                  |((1 : ℝ) / (2 : ℝ) ^ n) * Ind n k w * Δ φ (skorokhodStepState Ω ρ₀ z n k w)|
                ≤ ∑ _k ∈ Finset.Ico (ks n) (kt n), M₂ * ((1 : ℝ) / (2 : ℝ) ^ n) :=
                  Finset.sum_le_sum hterm
              _ = M₂ * (((kt n - ks n : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n)) := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
              _ ≤ M₂ * ((t : ℝ) + 2) := mul_le_mul_of_nonneg_left (hspan_le n) hM₂_nn
          linarith
        dsimp only [Dn, C_bd]; rw [htel']
        linarith [abs_sub (φ (skorokhodStepState Ω ρ₀ z n m w) -
          φ (skorokhodStepState Ω ρ₀ z n (ks n) w))
          ((1 / 2 : ℝ) * ∑ k ∈ Finset.Ico (ks n) (kt n),
            ((1 : ℝ) / (2 : ℝ) ^ n) * Ind n k w * Δ φ (skorokhodStepState Ω ρ₀ z n k w))]
      have hDn_int : ∀ n, Integrable (Dn n) μW := fun n ↦
        Integrable.of_bound (hDn_meas n).aestronglyMeasurable C_bd
          (.of_forall fun w ↦ (Real.norm_eq_abs _).trans_le (hDn_bd n w))
      let osc : ℕ → C(ℝ≥0, E) → ℝ := fun n w ↦
        min ρ₀ (((Finset.range (kt n)).sup
          fun k ↦ ‖w (tGrid n (k + 1)) - w (tGrid n k)‖₊ : ℝ≥0) : ℝ)
      have hosc_cont : ∀ n, Continuous (osc n) := fun n ↦ by
        refine continuous_const.min (NNReal.continuous_coe.comp ?_)
        have hsup_eq : ∀ sFin : Finset ℕ,
            Continuous (fun w : C(ℝ≥0, E) ↦ sFin.sup
              fun k ↦ ‖w (tGrid n (k + 1)) - w (tGrid n k)‖₊) := fun sFin ↦ by
          induction sFin using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert k₀ s' _ ih =>
            simp only [Finset.sup_insert]
            exact (((continuous_eval_const _).sub (continuous_eval_const _)).nnNorm).max ih
        exact hsup_eq (Finset.range (kt n))
      have hosc_nn : ∀ n w, 0 ≤ osc n w := fun _ _ ↦ le_min hρ₀_pos.le (NNReal.coe_nonneg _)
      have hosc_le : ∀ n w, osc n w ≤ ρ₀ := fun _ _ ↦ min_le_left _ _
      have hosc_tendsto : ∀ w, Tendsto (fun n ↦ osc n w) atTop (𝓝 0) := fun w ↦ by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨δ_w, hδ_w_pos, hδ_w⟩ := Metric.uniformContinuousOn_iff.mp
          (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) (t + 2))
            w.continuous.continuousOn) (ε / 2) (half_pos hε)
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).eventually (gt_mem_nhds hδ_w_pos))
        refine ⟨N₀, fun n hn ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hosc_nn n w)]
        have hsup_nn : ((Finset.range (kt n)).sup
            fun k ↦ ‖w (tGrid n (k + 1)) - w (tGrid n k)‖₊) ≤ Real.toNNReal (ε / 2) :=
          Finset.sup_le fun k hk ↦ (Real.le_toNNReal_iff_coe_le (by positivity)).mpr <| by
            have hk_lt : k < kt n := Finset.mem_range.mp hk
            have hk1_le : tGrid n (k + 1) ≤ t + 2 :=
              ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hk_lt) (by positivity)).trans
                (htGrid_kt_le n)).trans (add_le_add le_rfl (by norm_num))
            have hk0_le : tGrid n k ≤ t + 2 :=
              (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k))
                (by positivity)).trans hk1_le
            have hd_grid : dist (tGrid n (k + 1)) (tGrid n k) < δ_w := by
              rw [NNReal.dist_eq]
              have hdiff_eq : (tGrid n (k + 1) : ℝ) - (tGrid n k : ℝ) = (1 / 2 : ℝ) ^ n := by
                dsimp only [tGrid]; push_cast; rw [add_div, add_sub_cancel_left, one_div_pow]
              rw [hdiff_eq, abs_of_pos (by positivity)]; exact hN₀ n hn
            have hw_d := hδ_w _ ⟨zero_le, hk1_le⟩ _ ⟨zero_le, hk0_le⟩ hd_grid
            rw [dist_eq_norm] at hw_d; exact hw_d.le
        have hsup_le : (((Finset.range (kt n)).sup
            fun k ↦ ‖w (tGrid n (k + 1)) - w (tGrid n k)‖₊ : ℝ≥0) : ℝ) ≤ ε / 2 :=
          (NNReal.coe_le_coe.mpr hsup_nn).trans_eq (Real.coe_toNNReal _ (by positivity))
        exact ((min_le_right _ _).trans hsup_le).trans_lt (half_lt_self hε)
      have hosc_int : ∀ n, Integrable (osc n) μW := fun n ↦
        Integrable.of_bound (hosc_cont n).measurable.aestronglyMeasurable ρ₀
          (.of_forall fun w ↦ (Real.norm_of_nonneg (hosc_nn n w)).trans_le (hosc_le n w))
      have hosc_int_lim : Tendsto (fun n ↦ ∫ w, osc n w ∂μW) atTop (𝓝 0) := by
        have hlim0 : Tendsto (fun n ↦ ∫ w, osc n w ∂μW) atTop (𝓝 (∫ _w, (0 : ℝ) ∂μW)) :=
          tendsto_integral_of_dominated_convergence (F := osc) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ ρ₀)
            (fun n ↦ (hosc_cont n).measurable.aestronglyMeasurable) (integrable_const (μ := μW) ρ₀)
            (fun n ↦ .of_forall fun w ↦ (Real.norm_of_nonneg (hosc_nn n w)).trans_le (hosc_le n w))
            (.of_forall hosc_tendsto)
        simpa using hlim0
      let C4 : ℝ := (d : ℝ) ^ 2 * ∫ u : ℝ, u ^ 4 ∂gaussianReal 0 1
      let K_err : ℝ := (M_H / ρ₀ ^ 2 + 32 * M_H / δ ^ 2) * C4
      have hR_pos : 0 < R := lt_of_le_of_lt (by positivity) hR
      have hDn_exp_lb : ∀ n,
          -4 * η * (d : ℝ) * ((t : ℝ) + 2) -
              ((7 / 2 : ℝ) * M_H * (R + ρ₀) * (∫ w, osc n w ∂μW) +
                K_err * ((t : ℝ) + 2) * ((1 : ℝ) / (2 : ℝ) ^ n)) ≤
            ∫ w, Dn n w ∂μW := fun n ↦ by
        let hn : ℝ≥0 := (1 : ℝ≥0) / (2 : ℝ≥0) ^ n
        have hhn_coe : (hn : ℝ) = (1 : ℝ) / (2 : ℝ) ^ n := by simp [hn]
        have hLk_nonneg : ∀ k w, 0 ≤ skorokhodStepLocalTime Ω ρ₀ z n k w := fun k w ↦ by
          rw [skorokhodStepLocalTime_eq_sum_range]
          exact Finset.sum_nonneg fun j _ ↦ skorokhodStepPush_nonneg Ω ρ₀ z n j w
        have hstep_pt : ∀ (k : ℕ), k ∈ Finset.Ico (ks n) (kt n) → ∀ w : C(ℝ≥0, E),
            let Δw := w (tGrid n (k + 1)) - w (tGrid n k)
            let Zk := skorokhodStepState Ω ρ₀ z n k w
            let dk := skorokhodStepPush Ω ρ₀ z n k w
            Ind n k w * (φ (skorokhodStepState Ω ρ₀ z n (k + 1) w) - φ Zk) ≥
              Ind n k w * ⟪gradient φ Zk, clampIncrement ρ₀ Δw⟫_ℝ +
                (1 / 2 : ℝ) * Ind n k w *
                  iteratedFDeriv ℝ 2 φ Zk (fun _ ↦ clampIncrement ρ₀ Δw) -
                (7 / 2 : ℝ) * M_H * (Ind n k w * dk * osc n w) -
                (4 * η * ‖Δw‖ ^ 2 + (32 * M_H / δ ^ 2) * ‖Δw‖ ^ 4) := fun k hk w ↦
          step_φ_sub_ge hΩ hz hφ hbc hρ₀_pos hMH_pos hη_pos hδ_pos hMH hδ_uc n k w
            (min_le_min_left ρ₀ (NNReal.coe_le_coe.mpr
              (Finset.le_sup (f := fun j ↦ ‖w (tGrid n (j + 1)) - w (tGrid n j)‖₊)
                (Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2))))
            (by
              by_cases hIw : w ∈ E' ∧ Pstop n k w
              · exact Or.inr ⟨ite_eq_left hIw, by linarith only [hIw.2 k le_rfl, hLk_nonneg k w]⟩
              · exact Or.inl (ite_eq_right hIw))
        have hd_sum_le : ∀ w, ∑ k ∈ Finset.Ico (ks n) (kt n),
            (Ind n k w * skorokhodStepPush Ω ρ₀ z n k w * osc n w) ≤ (R + ρ₀) * osc n w :=
          fun w ↦ by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (hosc_nn n w)
            let S_act := (Finset.Ico (ks n) (kt n)).filter fun k ↦ w ∈ E' ∧ Pstop n k w
            have hsum_eq : ∑ k ∈ Finset.Ico (ks n) (kt n),
                Ind n k w * skorokhodStepPush Ω ρ₀ z n k w =
                ∑ k ∈ S_act, skorokhodStepPush Ω ρ₀ z n k w := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
              dsimp only [Ind]; split_ifs <;> ring
            rw [hsum_eq]
            rcases S_act.eq_empty_or_nonempty with hemp | hne
            · rw [hemp, Finset.sum_empty]; positivity
            · let kMax := S_act.max' hne
              have hkMax_mem : kMax ∈ S_act := S_act.max'_mem hne
              have hsub_r : S_act ⊆ Finset.range (kMax + 1) := fun k hk ↦
                Finset.mem_range.mpr (Nat.lt_succ_of_le (S_act.le_max' k hk))
              have hle_r := Finset.sum_le_sum_of_subset_of_nonneg hsub_r
                fun j _ _ ↦ skorokhodStepPush_nonneg Ω ρ₀ z n j w
              rw [Finset.sum_range_succ, ← skorokhodStepLocalTime_eq_sum_range] at hle_r
              have hP_max : Pstop n kMax w := (Finset.mem_filter.mp hkMax_mem).2.2
              have hZ_nn : 0 ≤ ‖skorokhodStepState Ω ρ₀ z n kMax w‖ := norm_nonneg _
              have hL_lt : skorokhodStepLocalTime Ω ρ₀ z n kMax w < R := by
                linarith [hP_max kMax le_rfl]
              have hd_max : skorokhodStepPush Ω ρ₀ z n kMax w ≤ ρ₀ :=
                (skorokhodStepPush_le hz hρ₀_pos.le n kMax w).trans (min_le_left _ _)
              linarith
        let T1 : ℕ → C(ℝ≥0, E) → ℝ := fun k w ↦
          Ind n k w * ⟪gradient φ (skorokhodStepState Ω ρ₀ z n k w),
            clampIncrement ρ₀ (w (tGrid n (k + 1)) - w (tGrid n k))⟫_ℝ
        let T2 : ℕ → C(ℝ≥0, E) → ℝ := fun k w ↦
          (1 / 2 : ℝ) * Ind n k w *
            (iteratedFDeriv ℝ 2 φ (skorokhodStepState Ω ρ₀ z n k w)
              (fun _ ↦ clampIncrement ρ₀ (w (tGrid n (k + 1)) - w (tGrid n k))) -
              (hn : ℝ) * Δ φ (skorokhodStepState Ω ρ₀ z n k w))
        let T4 : ℕ → C(ℝ≥0, E) → ℝ := fun k w ↦
          4 * η * ‖w (tGrid n (k + 1)) - w (tGrid n k)‖ ^ 2 +
            (32 * M_H / δ ^ 2) * ‖w (tGrid n (k + 1)) - w (tGrid n k)‖ ^ 4
        have hDn_pt_lb : ∀ w,
            (∑ k ∈ Finset.Ico (ks n) (kt n), (T1 k w + T2 k w - T4 k w)) -
              (7 / 2 : ℝ) * M_H * (R + ρ₀) * osc n w ≤ Dn n w := fun w ↦ by
          have hsum_step := Finset.sum_le_sum fun k hk ↦ hstep_pt k hk w
          have hsum_push := mul_le_mul_of_nonneg_left (hd_sum_le w)
            (by positivity : 0 ≤ (7 / 2 : ℝ) * M_H)
          dsimp only [Dn, T1, T2, T4]
          simp only [hhn_coe, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum] at hsum_step ⊢
          have halg : ∑ x ∈ Finset.Ico (ks n) (kt n),
              1 / 2 * Ind n x w *
                (((1 : ℝ) / (2 : ℝ) ^ n) * Δ φ (skorokhodStepState Ω ρ₀ z n x w)) =
              1 / 2 * ∑ x ∈ Finset.Ico (ks n) (kt n),
                ((1 : ℝ) / (2 : ℝ) ^ n) * Ind n x w *
                  Δ φ (skorokhodStepState Ω ρ₀ z n x w) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          linarith
        have htGrid_sub : ∀ k, tGrid n k ≤ tGrid n (k + 1) ∧
            tGrid n (k + 1) - tGrid n k = hn := fun k ↦ by
          have heq_add : tGrid n (k + 1) = tGrid n k + hn := by
            dsimp only [tGrid, hn]; push_cast; rw [add_div]
          exact ⟨heq_add ▸ le_self_add, by rw [heq_add, add_tsub_cancel_left]⟩
        have hgrad_K_bd : ∀ y ∈ K_ball, ‖gradient φ y‖ ≤ ‖gradient φ 0‖ + M_H * (R + 2 * ρ₀) :=
          fun y hy ↦ by
            have h0_K : (0 : E) ∈ K_ball := mem_closedBall_self (by positivity)
            have hsub := norm_gradient_sub_le_of_closedBall hφ hMH hy h0_K
            have htri := norm_sub_norm_le (gradient φ y) (gradient φ 0)
            rw [sub_zero] at hsub
            have hy_n : ‖y‖ ≤ R + 2 * ρ₀ := mem_closedBall_zero_iff.mp hy
            nlinarith only [hsub, htri, hy_n, hMH_pos]
        have hZk_mem_K : ∀ k w, w ∈ E' ∧ Pstop n k w →
            skorokhodStepState Ω ρ₀ z n k w ∈ K_ball := fun k w hIw ↦ by
          rw [mem_closedBall_zero_iff]; linarith [hIw.2 k le_rfl, hLk_nonneg k w]
        have hT1_int_zero : ∀ k ∈ Finset.Ico (ks n) (kt n),
            Integrable (T1 k) μW ∧ ∫ w, T1 k w ∂μW = 0 := fun k hk ↦
          integral_stopped_inner_clampIncrement_eq_zero hρ₀_pos
            (by positivity : 0 ≤ ‖gradient φ 0‖ + M_H * (R + 2 * ρ₀)) (htGrid_sub k).1
            (hInd_meas n k) (hInd_stop n k (Finset.mem_Ico.mp hk).1)
            (((hφ.of_le one_le_two).continuous_gradient one_ne_zero).comp
              (continuous_skorokhodStepState hΩ hρ₀_pos le_rfl hz n k))
            (fun w ↦ congrArg (gradient φ) (skorokhodStepState_pathStop Ω ρ₀ z n k w))
            (fun w ↦ by
              by_cases hIw : w ∈ E' ∧ Pstop n k w
              · exact Or.inr ⟨ite_eq_left hIw, hgrad_K_bd _ (hZk_mem_K k w hIw)⟩
              · exact Or.inl (ite_eq_right hIw))
        have hT2_int_lb : ∀ k ∈ Finset.Ico (ks n) (kt n),
            Integrable (T2 k) μW ∧
              -(M_H / ρ₀ ^ 2) * C4 * (hn : ℝ) ^ 2 ≤ ∫ w, T2 k w ∂μW := fun k hk ↦ by
          have hres := integral_stopped_cmlm_two_clampIncrement_sub_ge hφ hρ₀_pos hMH_pos hM₂
            (htGrid_sub k).1 (hInd_meas n k) (hInd_stop n k (Finset.mem_Ico.mp hk).1)
            (continuous_skorokhodStepState hΩ hρ₀_pos le_rfl hz n k)
            (skorokhodStepState_pathStop Ω ρ₀ z n k)
            (fun w ↦ by
              by_cases hIw : w ∈ E' ∧ Pstop n k w
              · exact Or.inr ⟨ite_eq_left hIw, hMH _ (hZk_mem_K k w hIw)⟩
              · exact Or.inl (ite_eq_right hIw))
          rwa [(htGrid_sub k).2] at hres
        have hT4_int_ub : ∀ k ∈ Finset.Ico (ks n) (kt n),
            Integrable (T4 k) μW ∧
              ∫ w, T4 k w ∂μW ≤
                4 * η * (d : ℝ) * (hn : ℝ) + (32 * M_H / δ ^ 2) * C4 * (hn : ℝ) ^ 2 :=
          fun k _ ↦ by
            have hres := integral_wiener_increment_sq_four_le (d := d) (a := 4 * η)
              (b := 32 * M_H / δ ^ 2) (by positivity) (htGrid_sub k).1
            rwa [(htGrid_sub k).2] at hres
        have hterm_int : ∀ k ∈ Finset.Ico (ks n) (kt n),
            Integrable (fun w ↦ T1 k w + T2 k w - T4 k w) μW := fun k hk ↦
          (((hT1_int_zero k hk).1).add ((hT2_int_lb k hk).1)).sub ((hT4_int_ub k hk).1)
        obtain ⟨hsum_i, hsum_v⟩ := integrable_and_integral_finset_sum
          (Finset.Ico (ks n) (kt n)) hterm_int
        have hpush_i : Integrable (fun w ↦ (7 / 2 : ℝ) * M_H * (R + ρ₀) * osc n w) μW :=
          (hosc_int n).const_mul _
        have hmono : (∫ w, ((∑ i ∈ Finset.Ico (ks n) (kt n), (T1 i w + T2 i w - T4 i w)) -
            (7 / 2 : ℝ) * M_H * (R + ρ₀) * osc n w) ∂μW) ≤ ∫ w, Dn n w ∂μW :=
          integral_mono (f := fun w ↦
            (∑ i ∈ Finset.Ico (ks n) (kt n), (T1 i w + T2 i w - T4 i w)) -
              (7 / 2 : ℝ) * M_H * (R + ρ₀) * osc n w)
            (hsum_i.sub hpush_i) (hDn_int n) hDn_pt_lb
        rw [integral_sub hsum_i hpush_i, hsum_v, integral_const_mul] at hmono
        have hstep_int_lb : ∀ k ∈ Finset.Ico (ks n) (kt n),
            -4 * η * (d : ℝ) * (hn : ℝ) - K_err * (hn : ℝ) ^ 2 ≤
              ∫ w, (T1 k w + T2 k w - T4 k w) ∂μW := fun k hk ↦ by
          have h12_i : Integrable (fun w ↦ T1 k w + T2 k w) μW :=
            ((hT1_int_zero k hk).1).add ((hT2_int_lb k hk).1)
          rw [integral_sub h12_i ((hT4_int_ub k hk).1),
            integral_add ((hT1_int_zero k hk).1) ((hT2_int_lb k hk).1),
            (hT1_int_zero k hk).2, zero_add]
          dsimp only [K_err]; linarith [(hT2_int_lb k hk).2, (hT4_int_ub k hk).2]
        have hsum_lb := Finset.sum_le_sum hstep_int_lb
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_lb
        have h1_ub : ((kt n - ks n : ℕ) : ℝ) * (4 * η * (d : ℝ) * (hn : ℝ)) ≤
            4 * η * (d : ℝ) * ((t : ℝ) + 2) := by
          rw [hhn_coe,
            show ((kt n - ks n : ℕ) : ℝ) * (4 * η * (d : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n)) =
              (4 * η * (d : ℝ)) * (((kt n - ks n : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n)) by ring]
          exact mul_le_mul_of_nonneg_left (hspan_le n) (by positivity)
        have h2_ub : ((kt n - ks n : ℕ) : ℝ) * (K_err * (hn : ℝ) ^ 2) ≤
            K_err * ((t : ℝ) + 2) * ((1 : ℝ) / (2 : ℝ) ^ n) := by
          rw [hhn_coe, show ((kt n - ks n : ℕ) : ℝ) * (K_err * ((1 : ℝ) / (2 : ℝ) ^ n) ^ 2) =
            (K_err * ((1 : ℝ) / (2 : ℝ) ^ n)) *
              (((kt n - ks n : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n)) by ring]
          exact (mul_le_mul_of_nonneg_left (hspan_le n) (by positivity)).trans_eq (by ring)
        linarith
      have hDn_lim_A : ∀ w ∈ A_set R, Tendsto (fun n ↦ Dn n w) atTop (𝓝 (target w)) :=
        fun w hwA ↦ by
          let Z := skorokhodMap Ω z w; let L := skorokhodLocalTime Ω z w
          obtain ⟨_, _, hL_mono, _, _⟩ :=
            isSkorokhodSolution_iff.mp (isSkorokhodSolution_skorokhodMap hΩ hz w)
          have hZL_lt : ∀ u ∈ Icc (0 : ℝ≥0) (t + 2), ‖Z u‖ + L u < R - 1 := fun u hu ↦ by
            have hZ_u : ‖Z u‖ ≤ ‖Z.restrict (Icc (0 : ℝ≥0) (t + 2))‖ :=
              ContinuousMap.norm_coe_le_norm (Z.restrict (Icc (0 : ℝ≥0) (t + 2))) ⟨u, hu⟩
            have hL_u : L u ≤ L (t + 2) := hL_mono hu.2
            have hlt_A : ‖Z.restrict (Icc (0 : ℝ≥0) (t + 2))‖ + L (t + 2) < R - 1 := hwA
            linarith
          obtain ⟨N_st, hN_st⟩ := tendsto_skorokhodStep_uniformlyOn hΩ hρ₀_pos le_rfl hz w (t + 2)
            (by norm_num : (0 : ℝ) < 1 / 2)
          have hP_ev : ∀ n ≥ N_st, ∀ k ≤ kt n, Pstop n k w := fun n hn k hk j hj ↦ by
            have hj_le : tGrid n j ≤ t + 2 :=
              ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (hj.trans hk)) (by positivity)).trans
                (htGrid_kt_le n)).trans (add_le_add le_rfl (by norm_num))
            obtain ⟨hdZ, hdL⟩ := hN_st n hn j hj_le
            have hlt_j := hZL_lt (tGrid n j) ⟨zero_le, hj_le⟩
            dsimp only [Z, L, tGrid] at hlt_j
            linarith [norm_sub_norm_le (skorokhodStepState Ω ρ₀ z n j w)
              (skorokhodMap Ω z w ((j : ℝ≥0) / (2 : ℝ≥0) ^ n)),
              le_abs_self (skorokhodStepLocalTime Ω ρ₀ z n j w -
                skorokhodLocalTime Ω z w ((j : ℝ≥0) / (2 : ℝ≥0) ^ n))]
          have hZ_end : ∀ r : ℝ≥0, r ≤ t →
              Tendsto (fun n ↦ skorokhodStepState Ω ρ₀ z n ⌈r * (2 : ℝ≥0) ^ n⌉₊ w)
                atTop (𝓝 (Z r)) := fun r hrt ↦ by
            rw [Metric.tendsto_atTop]; intro ε hε
            obtain ⟨N1, hN1⟩ := tendsto_skorokhodStep_uniformlyOn hΩ hρ₀_pos le_rfl hz w (t + 2)
              (half_pos hε)
            obtain ⟨N2, hN2⟩ := eventually_atTop.mp
              (((Z.continuous.tendsto r).comp (tendsto_dyadic_ceil_grid r)).eventually
                (Metric.ball_mem_nhds (Z r) (half_pos hε)))
            refine ⟨max N1 N2, fun n hn ↦ ?_⟩
            have kr_le : tGrid n ⌈r * (2 : ℝ≥0) ^ n⌉₊ ≤ t + 2 :=
              ((div_le_div_of_nonneg_right
                (Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_right hrt (by positivity))))
                (by positivity)).trans (htGrid_kt_le n)).trans (add_le_add le_rfl (by norm_num))
            have hd1 := (hN1 n ((le_max_left _ _).trans hn) _ kr_le).1
            have hd2 := Metric.mem_ball.mp (hN2 n ((le_max_right _ _).trans hn))
            rw [← dist_eq_norm] at hd1; dsimp only [Z, tGrid, Function.comp_apply] at hd1 hd2 ⊢
            exact (dist_triangle _ (skorokhodMap Ω z w (↑⌈r * (2 : ℝ≥0) ^ n⌉₊ / (2 : ℝ≥0) ^ n))
              _).trans_lt (by linarith)
          have hφ_lim : Tendsto (fun n ↦ φ (skorokhodStepState Ω ρ₀ z n (kt n) w) -
              φ (skorokhodStepState Ω ρ₀ z n (ks n) w)) atTop (𝓝 (φ (Z t) - φ (Z s))) :=
            ((hφ.continuous.tendsto _).comp (hZ_end t le_rfl)).sub
              ((hφ.continuous.tendsto _).comp (hZ_end s hst))
          let g : ℝ → ℝ := fun u ↦ Δ φ (Z u.toNNReal)
          have hg_cont : Continuous g := hΔ_cont.comp (Z.continuous.comp continuous_real_toNNReal)
          have hriem_lim : Tendsto (fun n ↦ ∑ k ∈ Finset.Ico (ks n) (kt n),
              ((1 : ℝ) / (2 : ℝ) ^ n) * Δ φ (skorokhodStepState Ω ρ₀ z n k w)) atTop
              (𝓝 (∫ u in (s : ℝ)..(t : ℝ), g u)) := by
            rw [Metric.tendsto_atTop]; intro ε hε
            let η_r : ℝ := ε / (4 * ((t : ℝ) + 2))
            have hη_r_pos : 0 < η_r := div_pos hε (by positivity)
            obtain ⟨δ_Δ, hδ_Δ_pos, hδ_Δ⟩ := Metric.uniformContinuousOn_iff.mp
              ((isCompact_closedBall (0 : E) (R + 1)).uniformContinuousOn_of_continuous
                hΔ_cont.continuousOn) η_r hη_r_pos
            obtain ⟨δ_Z, hδ_Z_pos, hδ_Z⟩ := Metric.uniformContinuousOn_iff.mp
              (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) (t + 2))
                Z.continuous.continuousOn) (δ_Δ / 2) (half_pos hδ_Δ_pos)
            obtain ⟨N_u, hN_u⟩ := tendsto_skorokhodStep_uniformlyOn hΩ hρ₀_pos le_rfl hz w (t + 2)
              (lt_min (half_pos hδ_Δ_pos) zero_lt_one)
            obtain ⟨N_p, hN_p⟩ := eventually_atTop.mp
              ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num)).eventually (gt_mem_nhds hδ_Z_pos))
            have hend_lim : Tendsto (fun n ↦
                M₂ * |(tGrid n (ks n) : ℝ) - (s : ℝ)| +
                  M₂ * |(tGrid n (kt n) : ℝ) - (t : ℝ)|) atTop (𝓝 0) := by
              have hs_c : Tendsto (fun n ↦ |(tGrid n (ks n) : ℝ) - (s : ℝ)|) atTop (𝓝 0) := by
                dsimp only [tGrid, ks]
                simpa using ((NNReal.tendsto_coe.mpr (tendsto_dyadic_ceil_grid s)).sub_const
                  (s : ℝ)).abs
              have ht_c : Tendsto (fun n ↦ |(tGrid n (kt n) : ℝ) - (t : ℝ)|) atTop (𝓝 0) := by
                dsimp only [tGrid, kt]
                simpa using ((NNReal.tendsto_coe.mpr (tendsto_dyadic_ceil_grid t)).sub_const
                  (t : ℝ)).abs
              simpa using (hs_c.const_mul M₂).add (ht_c.const_mul M₂)
            obtain ⟨N_e, hN_e⟩ := eventually_atTop.mp
              (hend_lim.eventually (gt_mem_nhds (half_pos hε)))
            refine ⟨max (max N_u N_p) N_e, fun n hn ↦ ?_⟩
            have hn_u : N_u ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
            have hn_p : N_p ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
            have hn_e : N_e ≤ n := (le_max_right _ _).trans hn
            have hpart := intervalIntegral_sum_Ico_grid hg_cont n (hkst n)
            have hconst_int : ∀ k, ((1 : ℝ) / (2 : ℝ) ^ n) *
                Δ φ (skorokhodStepState Ω ρ₀ z n k w) =
                ∫ _u in (tGrid n k : ℝ)..(tGrid n (k + 1) : ℝ),
                  Δ φ (skorokhodStepState Ω ρ₀ z n k w) := fun k ↦ by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              congr 1; dsimp only [tGrid]; push_cast; rw [add_div, add_sub_cancel_left]
            have hdiff1 : |(∑ k ∈ Finset.Ico (ks n) (kt n),
                  ((1 : ℝ) / (2 : ℝ) ^ n) * Δ φ (skorokhodStepState Ω ρ₀ z n k w)) -
                ∫ u in (tGrid n (ks n) : ℝ)..(tGrid n (kt n) : ℝ), g u| ≤ ε / 4 := by
              rw [← hpart]; simp_rw [hconst_int, ← Finset.sum_sub_distrib]
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              have hsub_k : ∀ k ∈ Finset.Ico (ks n) (kt n),
                  |(∫ _u in (tGrid n k : ℝ)..(tGrid n (k + 1) : ℝ),
                      Δ φ (skorokhodStepState Ω ρ₀ z n k w)) -
                    ∫ u in (tGrid n k : ℝ)..(tGrid n (k + 1) : ℝ), g u| ≤
                    η_r * ((1 : ℝ) / (2 : ℝ) ^ n) := fun k hk ↦ by
                have hk_lt : k < kt n := (Finset.mem_Ico.mp hk).2
                have hk1_le : tGrid n (k + 1) ≤ t + 2 :=
                  ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hk_lt) (by positivity)).trans
                    (htGrid_kt_le n)).trans (add_le_add le_rfl (by norm_num))
                have hk0_le : tGrid n k ≤ t + 2 :=
                  (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k))
                    (by positivity)).trans hk1_le
                have hle_ab : (tGrid n k : ℝ) ≤ (tGrid n (k + 1) : ℝ) :=
                  NNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right
                    (Nat.cast_le.mpr (Nat.le_succ k)) (by positivity))
                rw [← intervalIntegral.integral_sub intervalIntegrable_const
                  (hg_cont.intervalIntegrable _ _), ← Real.norm_eq_abs]
                have hlen : |(tGrid n (k + 1) : ℝ) - (tGrid n k : ℝ)| = (1 : ℝ) / (2 : ℝ) ^ n := by
                  dsimp only [tGrid]; push_cast
                  rw [add_div, add_sub_cancel_left, abs_of_pos (by positivity)]
                refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η_r)
                  fun u hu ↦ ?_).trans_eq (by rw [hlen])
                rw [uIoc_of_le hle_ab] at hu
                have hu_nn : 0 ≤ u := (tGrid n k).coe_nonneg.trans hu.1.le
                have hu_mem : u.toNNReal ∈ Icc (0 : ℝ≥0) (t + 2) :=
                  ⟨zero_le, (Real.toNNReal_le_iff_le_coe.mpr hu.2).trans hk1_le⟩
                have hd_ut : dist u.toNNReal (tGrid n k) < δ_Z := by
                  rw [NNReal.dist_eq, Real.coe_toNNReal u hu_nn,
                    abs_of_nonneg (by linarith [hu.1])]
                  have hle_step : u - (tGrid n k : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
                    have : (tGrid n (k + 1) : ℝ) - (tGrid n k : ℝ) = (1 / 2 : ℝ) ^ n := by
                      dsimp only [tGrid]; push_cast; rw [add_div, add_sub_cancel_left, one_div_pow]
                    linarith [hu.2]
                  exact hle_step.trans_lt (hN_p n hn_p)
                have hZ_osc := hδ_Z _ hu_mem _ ⟨zero_le, hk0_le⟩ hd_ut
                have hst_osc := (hN_u n hn_u k hk0_le).1
                have hZk_ball : skorokhodStepState Ω ρ₀ z n k w ∈ closedBall 0 (R + 1) := by
                  rw [mem_closedBall_zero_iff]
                  have h1 := norm_sub_norm_le (skorokhodStepState Ω ρ₀ z n k w) (Z (tGrid n k))
                  have hL_nn : 0 ≤ L (tGrid n k) := by
                    have h0 : L 0 = 0 := skorokhodLocalTime_apply_zero Ω z w
                    linarith [hL_mono (zero_le : (0 : ℝ≥0) ≤ tGrid n k)]
                  linarith [hst_osc.trans_le (min_le_right _ _),
                    hZL_lt (tGrid n k) ⟨zero_le, hk0_le⟩]
                have hZu_ball : Z u.toNNReal ∈ closedBall 0 (R + 1) := by
                  rw [mem_closedBall_zero_iff]
                  have hL_nn : 0 ≤ L u.toNNReal := by
                    have h0 : L 0 = 0 := skorokhodLocalTime_apply_zero Ω z w
                    linarith [hL_mono (zero_le : (0 : ℝ≥0) ≤ u.toNNReal)]
                  linarith [hZL_lt u.toNNReal hu_mem]
                have hd_tot : dist (skorokhodStepState Ω ρ₀ z n k w) (Z u.toNNReal) < δ_Δ := by
                  rw [dist_eq_norm] at hZ_osc ⊢; rw [norm_sub_rev] at hZ_osc
                  have htri := norm_add_le (skorokhodStepState Ω ρ₀ z n k w - Z (tGrid n k))
                    (Z (tGrid n k) - Z u.toNNReal)
                  rw [sub_add_sub_cancel] at htri
                  linarith [hst_osc.trans_le (min_le_left _ _)]
                exact (Real.dist_eq _ _ ▸ (hδ_Δ _ hZk_ball _ hZu_ball hd_tot)).le
              calc ∑ k ∈ Finset.Ico (ks n) (kt n),
                    |(∫ _u in (tGrid n k : ℝ)..(tGrid n (k + 1) : ℝ),
                        Δ φ (skorokhodStepState Ω ρ₀ z n k w)) -
                      ∫ u in (tGrid n k : ℝ)..(tGrid n (k + 1) : ℝ), g u|
                  ≤ ∑ _k ∈ Finset.Ico (ks n) (kt n), η_r * ((1 : ℝ) / (2 : ℝ) ^ n) :=
                    Finset.sum_le_sum hsub_k
                _ = η_r * (((kt n - ks n : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n)) := by
                    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
                _ ≤ η_r * ((t : ℝ) + 2) := mul_le_mul_of_nonneg_left (hspan_le n) hη_r_pos.le
                _ = ε / 4 := by
                    dsimp only [η_r]
                    have hden : (4 * ((t : ℝ) + 2)) ≠ 0 := by positivity
                    field_simp [hden]
            have hdiff2 := (abs_intervalIntegral_endpoints_sub_le hg_cont
              (fun x ↦ hM₂ (Z x.toNNReal)) (s : ℝ)
              (tGrid n (ks n) : ℝ) (t : ℝ) (tGrid n (kt n) : ℝ)).trans_lt (hN_e n hn_e)
            rw [Real.dist_eq]
            linarith [abs_sub_le (∑ k ∈ Finset.Ico (ks n) (kt n),
              ((1 : ℝ) / (2 : ℝ) ^ n) * Δ φ (skorokhodStepState Ω ρ₀ z n k w))
              (∫ u in (tGrid n (ks n) : ℝ)..(tGrid n (kt n) : ℝ), g u)
              (∫ u in (s : ℝ)..(t : ℝ), g u)]
          have hcomb := (hφ_lim.sub (hriem_lim.const_mul (1 / 2 : ℝ))).const_mul
            (E'.indicator (fun _ ↦ (1 : ℝ)) w)
          rw [← htarget_eq w] at hcomb
          refine hcomb.congr' (eventually_atTop.mpr ⟨N_st, fun n hn ↦ ?_⟩)
          have hI_eq : ∀ k ∈ Finset.Ico (ks n) (kt n),
              Ind n k w = E'.indicator (fun _ ↦ (1 : ℝ)) w := fun k hk ↦ by
            have hPk := hP_ev n hn k (Finset.mem_Ico.mp hk).2.le
            by_cases hwE : w ∈ E' <;> simp [Ind, hwE, hPk]
          have hsum1 : ∑ k ∈ Finset.Ico (ks n) (kt n),
              Ind n k w * (φ (skorokhodStepState Ω ρ₀ z n (k + 1) w) -
                φ (skorokhodStepState Ω ρ₀ z n k w)) =
              E'.indicator (fun _ ↦ (1 : ℝ)) w *
                (φ (skorokhodStepState Ω ρ₀ z n (kt n) w) -
                  φ (skorokhodStepState Ω ρ₀ z n (ks n) w)) := by
            calc ∑ k ∈ Finset.Ico (ks n) (kt n),
                  Ind n k w * (φ (skorokhodStepState Ω ρ₀ z n (k + 1) w) -
                    φ (skorokhodStepState Ω ρ₀ z n k w))
                = ∑ k ∈ Finset.Ico (ks n) (kt n),
                    E'.indicator (fun _ ↦ (1 : ℝ)) w *
                      (φ (skorokhodStepState Ω ρ₀ z n (k + 1) w) -
                        φ (skorokhodStepState Ω ρ₀ z n k w)) :=
                  Finset.sum_congr rfl fun k hk ↦ by rw [hI_eq k hk]
              _ = E'.indicator (fun _ ↦ (1 : ℝ)) w *
                    (φ (skorokhodStepState Ω ρ₀ z n (kt n) w) -
                      φ (skorokhodStepState Ω ρ₀ z n (ks n) w)) := by
                  rw [← Finset.mul_sum,
                    Finset.sum_Ico_sub (fun k ↦ φ (skorokhodStepState Ω ρ₀ z n k w)) (hkst n)]
          have hsum2 : ∑ k ∈ Finset.Ico (ks n) (kt n),
              ((1 : ℝ) / (2 : ℝ) ^ n) * Ind n k w * Δ φ (skorokhodStepState Ω ρ₀ z n k w) =
              E'.indicator (fun _ ↦ (1 : ℝ)) w * ∑ k ∈ Finset.Ico (ks n) (kt n),
                ((1 : ℝ) / (2 : ℝ) ^ n) * Δ φ (skorokhodStepState Ω ρ₀ z n k w) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [hI_eq k hk]; ring
          dsimp only [Dn, target]; rw [hsum1, hsum2]; ring
      have hA_meas : MeasurableSet (A_set R) := (hA_open R).measurableSet
      have hint_A_lim : Tendsto (fun n ↦ ∫ w in A_set R, Dn n w ∂μW) atTop
          (𝓝 (∫ w in A_set R, target w ∂μW)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ C_bd)
          (fun n ↦ (hDn_meas n).aestronglyMeasurable)
          (integrable_const (μ := μW.restrict (A_set R)) C_bd)
          (fun n ↦ .of_forall fun w ↦ (Real.norm_eq_abs _).trans_le (hDn_bd n w))
          ((ae_restrict_mem hA_meas).mono fun w hw ↦ hDn_lim_A w hw)
      have herr_seq_lim : Tendsto (fun n ↦
          (7 / 2 : ℝ) * M_H * (R + ρ₀) * (∫ w, osc n w ∂μW) +
            K_err * ((t : ℝ) + 2) * ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
        have h1 := hosc_int_lim.const_mul ((7 / 2 : ℝ) * M_H * (R + ρ₀))
        have h2 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
          simpa [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simpa using h1.add (h2.const_mul (K_err * ((t : ℝ) + 2)))
      obtain ⟨N_fin, hN_fin⟩ := eventually_atTop.mp
        ((herr_seq_lim.eventually (gt_mem_nhds (by positivity : 0 < ε_top / 4))).and
          (hint_A_lim.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε_top / 4))))
      obtain ⟨herr_lt, hA_dist⟩ := hN_fin N_fin le_rfl
      rw [Real.dist_eq] at hA_dist
      have hsplit_Dn := integral_add_compl hA_meas (hDn_int N_fin)
      have hsplit_tg := integral_add_compl hA_meas htarget_int
      have hAc_fin : μW (A_set R)ᶜ < ⊤ := measure_lt_top _ _
      have hDn_Ac : |∫ w in (A_set R)ᶜ, Dn N_fin w ∂μW| ≤ C_bd * μW.real (A_set R)ᶜ := by
        rw [← Real.norm_eq_abs]
        exact norm_setIntegral_le_of_norm_le_const hAc_fin fun w _ ↦
          (Real.norm_eq_abs _).trans_le (hDn_bd N_fin w)
      have htg_Ac : |∫ w in (A_set R)ᶜ, target w ∂μW| ≤ C_bd * μW.real (A_set R)ᶜ := by
        rw [← Real.norm_eq_abs]
        exact norm_setIntegral_le_of_norm_le_const hAc_fin fun w _ ↦
          (Real.norm_eq_abs _).trans_le (htarget_bd w)
      have hlb_N := hDn_exp_lb N_fin
      linarith [abs_lt.mp hA_dist, abs_le.mp hDn_Ac, abs_le.mp htg_Ac, h4η_le]
    let R_seq : ℕ → ℝ := fun m ↦ ‖z‖ + 3 + (m : ℝ)
    have hAc_lim : Tendsto (fun m ↦ μW.real (A_set (R_seq m))ᶜ) atTop (𝓝 0) := by
      have heq_ind : ∀ m, μW.real (A_set (R_seq m))ᶜ =
          ∫ w, (A_set (R_seq m))ᶜ.indicator (fun _ ↦ (1 : ℝ)) w ∂μW := fun m ↦
        (integral_indicator_one (hA_open (R_seq m)).measurableSet.compl).symm
      simp_rw [heq_ind]
      have hlim0 : Tendsto (fun m ↦ ∫ w, (A_set (R_seq m))ᶜ.indicator (fun _ ↦ (1 : ℝ)) w ∂μW)
          atTop (𝓝 (∫ _w, (0 : ℝ) ∂μW)) :=
        tendsto_integral_of_dominated_convergence
          (F := fun m w ↦ (A_set (R_seq m))ᶜ.indicator (fun _ ↦ (1 : ℝ)) w)
          (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
          (fun m ↦ (measurable_const.indicator
            (hA_open (R_seq m)).measurableSet.compl).aestronglyMeasurable)
          (integrable_const (μ := μW) (1 : ℝ))
          (fun m ↦ .of_forall fun w ↦ by
            by_cases hw : w ∈ (A_set (R_seq m))ᶜ <;> simp [hw])
          (.of_forall fun w ↦ by
            obtain ⟨M_w, hM_w⟩ := exists_nat_gt
              (‖(skorokhodMap Ω z w).restrict (Icc (0 : ℝ≥0) (t + 2))‖ +
                skorokhodLocalTime Ω z w (t + 2))
            refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M_w, fun m hm ↦ ?_⟩)
            have hw_in : w ∈ A_set (R_seq m) := by
              change ‖(skorokhodMap Ω z w).restrict (Icc (0 : ℝ≥0) (t + 2))‖ +
                skorokhodLocalTime Ω z w (t + 2) < ‖z‖ + 3 + (m : ℝ) - 1
              have hm_ge : (M_w : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
              linarith [norm_nonneg z]
            simp [hw_in])
      simpa using hlim0
    have hlb_lim : Tendsto (fun m ↦ -2 * C_bd * μW.real (A_set (R_seq m))ᶜ) atTop (𝓝 0) := by
      simpa using hAc_lim.const_mul (-2 * C_bd)
    exact le_of_tendsto hlb_lim (Eventually.of_forall fun m ↦
      hR_bound (R_seq m) (by dsimp [R_seq]; linarith [Nat.cast_nonneg (α := ℝ) m]))

end NeumannSubmartingale
end PaperLib.ProbabilityTheory
