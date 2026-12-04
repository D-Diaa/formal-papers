module

public import PaperLib.RepresentationTheory.TwistedTraceGeometricElliptic.EllipticTwistedTrace
public import PaperLib.RepresentationTheory.TwistedTraceGeometricElliptic.GL2TwistedReducibility
public import PaperLib.RepresentationTheory.TwistedTraceGeometricElliptic.SupercuspidalParabolicKiller
public import PaperLib.Algebra.Quaternion.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simple Twisted Geometric Trace Formula and $\mathrm{GL}_2$ Siegel-Cusp Isolation

Geometric side of the simple twisted trace formula under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), covering cocompact, domain-compact, and product forms,
$\mathrm{GL}_2$ Siegel-cusp and reducible-norm isolation, compact unitary/quaternion centralizers,
and the multiplicative-integer twisted trace witness.

## Main declarations

* `AutomorphicForm.twistedGeometricTrace`, `AutomorphicForm.cocompact_twistedGeometricTrace_eq_sum`,
  `AutomorphicForm.simple_twistedGeometricTrace_cocompact`,
  `AutomorphicForm.simple_geometricTrace_cocompact`
* `AutomorphicForm.simple_twistedGeometricTrace_cocompact_pi`,
  `AutomorphicForm.simple_twistedGeometricTrace_pi_of_compactSupportOnDomain`,
  `AutomorphicForm.simple_geometricTrace_pi_of_compactSupportOnDomain`
* `AutomorphicForm.gl2_reducibleNorm_orbitalIntegral_eq_zero_of_unipotent_vanishing`,
  `AutomorphicForm.gl2_reducibleNorm_orbitalIntegral_eq_zero_of_supercuspidal`
* `AutomorphicForm.gl2_siegel_cusp_twistedGeometricTrace_eq_elliptic_integral`,
  `AutomorphicForm.simple_gl2_siegel_twistedGeometricTrace_eq_sum`
* `AutomorphicForm.compactSpace_twistedCentralizer_glStarTransposeInvAut_one`,
  `AutomorphicForm.compactSpace_quaternion_unitary_and_su2`,
  `AutomorphicForm.exists_simpleTwistedGeometricTrace_witness`
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal Matrix Pointwise Quaternion

namespace AutomorphicForm

/-! ### 1. Simple Twisted Geometric Trace Formula (Cocompact, Domain-Compact & Product Forms) -/

section TwistedGeometricTrace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G]

/-- **Twisted geometric trace** of $f \colon G \to \mathbb{C}$ relative to $\Gamma \le G$,
$\mu_G$, and $\theta \in \mathrm{Aut}(G)$, integrating $K_{f,\theta}(x, x)$ over
$\Gamma \backslash G$. -/
def twistedGeometricTrace (Γ : Subgroup G) [DiscreteTopology Γ] (μG : Measure G) (θ : G ≃* G)
    (f : G → ℂ) : ℂ := ∫ q : RightCosetQuotient Γ,
  twistedAutomorphicKernelDiag Γ θ f (borelRightCosetSection Γ q) ∂rightCosetMeasure Γ μG

/-- Unfolding formula for `AutomorphicForm.twistedGeometricTrace`. -/
theorem twistedGeometricTrace_def (Γ : Subgroup G) [DiscreteTopology Γ] (μG : Measure G)
    (θ : G ≃* G) (f : G → ℂ) : twistedGeometricTrace Γ μG θ f = ∫ q : RightCosetQuotient Γ,
      twistedAutomorphicKernelDiag Γ θ f (borelRightCosetSection Γ q)
        ∂rightCosetMeasure Γ μG := by rfl

/-- Vanishing of `AutomorphicForm.twistedGeometricTrace` at $f = 0$. -/
@[simp] theorem twistedGeometricTrace_zero (Γ : Subgroup G) [DiscreteTopology Γ] (μG : Measure G)
    (θ : G ≃* G) : twistedGeometricTrace Γ μG θ 0 = 0 := by
  simp only [twistedGeometricTrace_def, twistedAutomorphicKernelDiag_def,
    twistedAutomorphicKernel_def, Pi.zero_apply, tsum_zero]; exact integral_zero _ _

/-- Specialization of `AutomorphicForm.twistedGeometricTrace` at $\theta = \mathrm{id}$. -/
theorem twistedGeometricTrace_refl_eq (Γ : Subgroup G) [DiscreteTopology Γ] (μG : Measure G)
    (f : G → ℂ) : twistedGeometricTrace Γ μG (MulEquiv.refl G) f = ∫ q : RightCosetQuotient Γ,
      automorphicKernel Γ f (borelRightCosetSection Γ q) (borelRightCosetSection Γ q)
        ∂rightCosetMeasure Γ μG := by
  rw [twistedGeometricTrace_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
  dsimp only; rw [twistedAutomorphicKernelDiag_def, twistedAutomorphicKernel_def,
    automorphicKernel_def]; simp only [MulEquiv.refl_apply]

/-- Fundamental-domain integral identity for `AutomorphicForm.twistedGeometricTrace`. -/
theorem twistedGeometricTrace_eq_setIntegral_fundamentalDomain [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (μG : Measure G) [μG.IsMulLeftInvariant]
    {θ : G ≃* G} (hΓ : IsThetaStableSubgroup θ Γ) {E₀ : Set G} (hE₀ : IsFundamentalDomain Γ E₀ μG)
    {f : G → ℂ} (hK_meas : StronglyMeasurable (twistedAutomorphicKernelDiag Γ θ f)) :
    twistedGeometricTrace Γ μG θ f = ∫ x in E₀, twistedAutomorphicKernelDiag Γ θ f x ∂μG := by
  have _ : SMulInvariantMeasure Γ G μG := ⟨fun γ _ _ ↦ measure_preimage_mul μG (γ : G) _⟩
  exact integral_rightCosetMeasure_eq_setIntegral_fundamentalDomain Γ μG hE₀ hK_meas
    (isLeftSubgroupInvariant_twistedAutomorphicKernelDiag Γ θ
      ((isThetaStableSubgroup_iff θ Γ).mp hΓ) f)
end TwistedGeometricTrace

section CocompactTraceFormula

section CocompactSingle
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **Cocompact Twisted Geometric Trace Formula**: for discrete cocompact $\theta$-stable
$\Gamma \le G$ and $f \in C_c(G)$, the trace expands as a finite sum over $\theta|_\Gamma$-twisted
conjugacy classes of centralizer covolumes times twisted orbital integrals. -/
theorem cocompact_twistedGeometricTrace_eq_sum (Γ : Subgroup G) [DiscreteTopology Γ]
    [CompactSpace (G ⧸ Γ)] (μG : Measure G) [μG.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μG]
    (θc : TauCeti.ContinuousAut G) (hΓ : IsThetaStableSubgroup (θc : G ≃* G) Γ)
    (rep : TwistedConjClasses hΓ.restrictMulEquiv → Γ) (hrep : ∀ o,
      Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) (rep o) = o) (μH : ∀ o, Measure
      (twistedCentralizer (θc : G ≃* G) (rep o : G))) (hμH_inv : ∀ o, (μH o).IsMulLeftInvariant)
    (hμH_sf : ∀ o, SFinite (μH o)) (μOrb : ∀ o, Measure (RightCosetQuotient (twistedCentralizer
      (θc : G ≃* G) (rep o : G)))) (hμOrb_sf : ∀ o, SFinite (μOrb o)) (sOrb : ∀ o,
      RightCosetQuotient (twistedCentralizer (θc : G ≃* G) (rep o : G)) → G) (hW : ∀ o,
      IsTwistedWeilQuotientMeasure (twistedCentralizer (θc : G ≃* G) (rep o : G)) μG (μH o)
        (μOrb o) (sOrb o)) (EH : ∀ o, Set (twistedCentralizer (θc : G ≃* G) (rep o : G)))
    (hEH : ∀ o, IsFundamentalDomain (Γ.comap (twistedCentralizer (θc : G ≃* G)
      (rep o : G)).subtype) (EH o) (μH o)) (hEH_fin : ∀ o, (μH o) (EH o) ≠ ⊤)
    {f : G → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (hf_int : ∀ o,
      Integrable (fun q ↦ f (twistedConjOrbEval (θc : G ≃* G) (rep o : G) q)) (μOrb o)) :
    ∃ S : Finset (TwistedConjClasses hΓ.restrictMulEquiv),
      twistedGeometricTrace Γ μG (θc : G ≃* G) f = ∑ o ∈ S, ((μH o).real (EH o) : ℂ) *
        twistedOrbitalIntegral (θc : G ≃* G) (rep o : G) (μOrb o) f := by
  obtain ⟨E, hE_meas, hE_comp, hE_uniq⟩ := exists_strict_compact_fundamentalDomain_noncomm Γ
  have hE_fd : IsFundamentalDomain Γ E μG :=
    IsFundamentalDomain.mk' hE_meas.nullMeasurableSet hE_uniq
  obtain ⟨S, hS⟩ :=
    twistedAutomorphicKernelDiag_eq_sum_finset_classes_of_compact Γ θc hΓ hf_supp hE_comp
  refine ⟨S, ?_⟩
  rw [twistedGeometricTrace_eq_setIntegral_fundamentalDomain Γ μG hΓ hE_fd
    (continuous_twistedAutomorphicKernelDiag Γ θc hf_cont hf_supp).stronglyMeasurable,
    setIntegral_congr_fun hE_meas fun x hx ↦ hS x (subset_closure hx), integral_finsetSum S
      fun o _ ↦ ((continuousOn_twistedOrbitalKernel_of_compact Γ θc hΓ o hf_cont hf_supp
        hE_comp).integrableOn_compact hE_comp).mono_set subset_closure]
  refine Finset.sum_congr rfl fun o _ ↦ ?_; have _ := hμH_inv o; have _ := hμH_sf o
  have _ := hμOrb_sf o; exact integral_twistedOrbitalKernel_eq_vol_mul_orbitalIntegral Γ hΓ o
    (rep o) (hrep o) μG (μH o) (measurable_quotient_mk' (s := QuotientGroup.rightRel _))
    (μOrb o) (sOrb o) (hW o) hE_fd (hEH o) (hEH_fin o) f (hf_int o)

/-- **Simple Twisted Geometric Trace Formula (Elliptic-Filtered Form)**: if all twisted orbital
integrals of $f$ vanish outside `IsEllipticClass`, the trace collapses to `S.filter`. -/
theorem simple_twistedGeometricTrace_cocompact (Γ : Subgroup G) [DiscreteTopology Γ]
    [CompactSpace (G ⧸ Γ)] (μG : Measure G) [μG.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μG]
    (θc : TauCeti.ContinuousAut G) (hΓ : IsThetaStableSubgroup (θc : G ≃* G) Γ)
    (rep : TwistedConjClasses hΓ.restrictMulEquiv → Γ) (hrep : ∀ o,
      Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) (rep o) = o) (μH : ∀ o, Measure
      (twistedCentralizer (θc : G ≃* G) (rep o : G))) (hμH_inv : ∀ o, (μH o).IsMulLeftInvariant)
    (hμH_sf : ∀ o, SFinite (μH o)) (μOrb : ∀ o, Measure (RightCosetQuotient (twistedCentralizer
      (θc : G ≃* G) (rep o : G)))) (hμOrb_sf : ∀ o, SFinite (μOrb o)) (sOrb : ∀ o,
      RightCosetQuotient (twistedCentralizer (θc : G ≃* G) (rep o : G)) → G) (hW : ∀ o,
      IsTwistedWeilQuotientMeasure (twistedCentralizer (θc : G ≃* G) (rep o : G)) μG (μH o)
        (μOrb o) (sOrb o)) (EH : ∀ o, Set (twistedCentralizer (θc : G ≃* G) (rep o : G)))
    (hEH : ∀ o, IsFundamentalDomain (Γ.comap (twistedCentralizer (θc : G ≃* G)
      (rep o : G)).subtype) (EH o) (μH o)) (hEH_fin : ∀ o, (μH o) (EH o) ≠ ⊤)
    {f : G → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (hf_int : ∀ o,
      Integrable (fun q ↦ f (twistedConjOrbEval (θc : G ≃* G) (rep o : G) q)) (μOrb o))
    (IsEllipticClass : TwistedConjClasses hΓ.restrictMulEquiv → Prop)
    [dec : DecidablePred IsEllipticClass] (h_nonelliptic : ∀ o, ¬ IsEllipticClass o →
      twistedOrbitalIntegral (θc : G ≃* G) (rep o : G) (μOrb o) f = 0) :
    ∃ S : Finset (TwistedConjClasses hΓ.restrictMulEquiv),
      twistedGeometricTrace Γ μG (θc : G ≃* G) f = ∑ o ∈ S.filter IsEllipticClass,
        ((μH o).real (EH o) : ℂ) * twistedOrbitalIntegral (θc : G ≃* G) (rep o : G) (μOrb o) f := by
  obtain ⟨S, hS⟩ := cocompact_twistedGeometricTrace_eq_sum Γ μG θc hΓ rep hrep μH hμH_inv hμH_sf
    μOrb hμOrb_sf sOrb hW EH hEH hEH_fin hf_cont hf_supp hf_int
  exact ⟨S, hS.trans (Finset.sum_subset (Finset.filter_subset IsEllipticClass S)
    fun o hoS hoF ↦ by rw [h_nonelliptic o fun h ↦ hoF (Finset.mem_filter.mpr ⟨hoS, h⟩),
      mul_zero]).symm⟩

/-- **Untwisted Simple Geometric Trace Formula**: specialization to $\theta = \mathrm{id}$. -/
theorem simple_geometricTrace_cocompact (Γ : Subgroup G) [DiscreteTopology Γ]
    [CompactSpace (G ⧸ Γ)] (μG : Measure G) [μG.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μG]
    (rep : TwistedConjClasses (IsThetaStableSubgroup.refl Γ).restrictMulEquiv → Γ) (hrep : ∀ o,
      Quotient.mk (twistedConjSetoid (IsThetaStableSubgroup.refl Γ).restrictMulEquiv) (rep o) = o)
    (μH : ∀ o, Measure (twistedCentralizer (MulEquiv.refl G) (rep o : G)))
    (hμH_inv : ∀ o, (μH o).IsMulLeftInvariant) (hμH_sf : ∀ o, SFinite (μH o)) (μOrb : ∀ o,
      Measure (RightCosetQuotient (twistedCentralizer (MulEquiv.refl G) (rep o : G))))
    (hμOrb_sf : ∀ o, SFinite (μOrb o)) (sOrb : ∀ o, RightCosetQuotient
      (twistedCentralizer (MulEquiv.refl G) (rep o : G)) → G) (hW : ∀ o,
      IsTwistedWeilQuotientMeasure (twistedCentralizer (MulEquiv.refl G) (rep o : G)) μG (μH o)
        (μOrb o) (sOrb o)) (EH : ∀ o, Set (twistedCentralizer (MulEquiv.refl G) (rep o : G)))
    (hEH : ∀ o, IsFundamentalDomain (Γ.comap (twistedCentralizer (MulEquiv.refl G)
      (rep o : G)).subtype) (EH o) (μH o)) (hEH_fin : ∀ o, (μH o) (EH o) ≠ ⊤)
    {f : G → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (hf_int : ∀ o,
      Integrable (fun q ↦ f (twistedConjOrbEval (MulEquiv.refl G) (rep o : G) q)) (μOrb o))
    (IsEllipticClass : TwistedConjClasses (IsThetaStableSubgroup.refl Γ).restrictMulEquiv → Prop)
    [dec : DecidablePred IsEllipticClass] (h_nonelliptic : ∀ o, ¬ IsEllipticClass o →
      twistedOrbitalIntegral (MulEquiv.refl G) (rep o : G) (μOrb o) f = 0) :
    ∃ S : Finset (TwistedConjClasses (IsThetaStableSubgroup.refl Γ).restrictMulEquiv),
      twistedGeometricTrace Γ μG (MulEquiv.refl G) f = ∑ o ∈ S.filter IsEllipticClass,
        ((μH o).real (EH o) : ℂ) *
          twistedOrbitalIntegral (MulEquiv.refl G) (rep o : G) (μOrb o) f :=
  simple_twistedGeometricTrace_cocompact Γ μG (1 : TauCeti.ContinuousAut G)
    (IsThetaStableSubgroup.refl Γ) rep hrep μH hμH_inv hμH_sf μOrb hμOrb_sf sOrb hW EH hEH
    hEH_fin hf_cont hf_supp hf_int IsEllipticClass (dec := dec) h_nonelliptic
end CocompactSingle

private def piContinuousAut {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] (θc_i : ∀ i, TauCeti.ContinuousAut (G i)) :
    TauCeti.ContinuousAut (∀ i, G i) where
  toMulEquiv := MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i)
  continuous_toFun := continuous_pi fun i ↦ (θc_i i).continuous.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ (θc_i i).symm.continuous.comp (continuous_apply i)

private lemma continuous_pi_finsetProd {ι : Type*} [Fintype ι] (G : ι → Type*)
    [∀ i, TopologicalSpace (G i)] (f_i : ∀ i, G i → ℂ) (hf_cont : ∀ i, Continuous (f_i i)) :
    Continuous (fun g : ∀ i, G i ↦ ∏ i, f_i i (g i)) :=
  continuous_finsetProd Finset.univ fun i _ ↦ (hf_cont i).comp (continuous_apply i)

private lemma hasCompactSupport_pi_finsetProd {ι : Type*} [Fintype ι] (G : ι → Type*)
    [∀ i, TopologicalSpace (G i)] [∀ i, T2Space (G i)] (f_i : ∀ i, G i → ℂ)
    (hf_supp : ∀ i, HasCompactSupport (f_i i)) :
    HasCompactSupport (fun g : ∀ i, G i ↦ ∏ i, f_i i (g i)) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun i ↦ (hf_supp i).isCompact) fun _ hg ↦ Set.mem_univ_pi.mpr fun i ↦ by
      by_contra hnot
      exact hg (Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hnot))

/-- **Finite-Place Product Simple Twisted Geometric Trace Formula**: for $G = \prod_i G_i$ and
$f(g) = \prod_i f_i(g_i)$, if at each non-elliptic class $o$ some place $i$ kills the local
twisted orbital integral, the trace collapses to the elliptic sum of covolumes times products. -/
theorem simple_twistedGeometricTrace_cocompact_pi {ι : Type*} [Fintype ι] (G : ι → Type*)
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)] [∀ i, SecondCountableTopology (G i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)] (Γ : Subgroup (∀ i, G i))
    [DiscreteTopology Γ] [CompactSpace ((∀ i, G i) ⧸ Γ)] (μG : Measure (∀ i, G i))
    [μG.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μG]
    (θc_i : ∀ i, TauCeti.ContinuousAut (G i)) (hΓ : IsThetaStableSubgroup (MulEquiv.piCongrRight
      fun i ↦ (θc_i i : G i ≃* G i)) Γ) (rep : TwistedConjClasses hΓ.restrictMulEquiv → Γ)
    (hrep : ∀ o, Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) (rep o) = o) (μH : ∀ o,
      Measure (twistedCentralizer (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i))
        (rep o : ∀ i, G i))) (hμH_inv : ∀ o, (μH o).IsMulLeftInvariant)
    (hμH_sf : ∀ o, SFinite (μH o)) (μOrb_i : ∀ o i, Measure (RightCosetQuotient
      (twistedCentralizer (θc_i i : G i ≃* G i) ((rep o : ∀ j, G j) i))))
    (hμOrb_i_sf : ∀ o i, SigmaFinite (μOrb_i o i)) (μOrb : ∀ o, Measure (RightCosetQuotient
      (twistedCentralizer (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i))
        (rep o : ∀ i, G i)))) (hμOrb_sf : ∀ o, SFinite (μOrb o)) (he : ∀ o, Measurable
      (rightCosetQuotientTwistedCentralizerPiEquiv G (fun i ↦ (θc_i i : G i ≃* G i))
        (rep o : ∀ i, G i))) (he_symm : ∀ o, Measurable
      (rightCosetQuotientTwistedCentralizerPiEquiv G (fun i ↦ (θc_i i : G i ≃* G i))
        (rep o : ∀ i, G i)).symm) (hμOrb : ∀ o, μOrb o = (Measure.pi (μOrb_i o)).map
      (rightCosetQuotientTwistedCentralizerPiEquiv G (fun i ↦ (θc_i i : G i ≃* G i))
        (rep o : ∀ i, G i)).symm) (sOrb : ∀ o, RightCosetQuotient (twistedCentralizer
      (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i)) (rep o : ∀ i, G i)) → ∀ i, G i)
    (hW : ∀ o, IsTwistedWeilQuotientMeasure (twistedCentralizer (MulEquiv.piCongrRight fun i ↦
      (θc_i i : G i ≃* G i)) (rep o : ∀ i, G i)) μG (μH o) (μOrb o) (sOrb o)) (EH : ∀ o,
      Set (twistedCentralizer (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i))
        (rep o : ∀ i, G i))) (hEH : ∀ o, IsFundamentalDomain (Γ.comap (twistedCentralizer
      (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i)) (rep o : ∀ i, G i)).subtype)
      (EH o) (μH o)) (hEH_fin : ∀ o, (μH o) (EH o) ≠ ⊤) (f_i : ∀ i, G i → ℂ)
    (hf_cont : ∀ i, Continuous (f_i i)) (hf_supp : ∀ i, HasCompactSupport (f_i i)) (hf_int : ∀ o,
      Integrable (fun q ↦ (∏ i, f_i i (twistedConjOrbEval (MulEquiv.piCongrRight fun j ↦
        (θc_i j : G j ≃* G j)) (rep o : ∀ j, G j) q i))) (μOrb o))
    (IsEllipticClass : TwistedConjClasses hΓ.restrictMulEquiv → Prop)
    [dec : DecidablePred IsEllipticClass] (h_kill : ∀ o, ¬ IsEllipticClass o → ∃ i,
      twistedOrbitalIntegral (θc_i i : G i ≃* G i) ((rep o : ∀ j, G j) i)
        (μOrb_i o i) (f_i i) = 0) :
    ∃ S : Finset (TwistedConjClasses hΓ.restrictMulEquiv), twistedGeometricTrace Γ μG
      (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i)) (fun g ↦ ∏ i, f_i i (g i)) =
        ∑ o ∈ S.filter IsEllipticClass, ((μH o).real (EH o) : ℂ) *
          ∏ i, twistedOrbitalIntegral (θc_i i : G i ≃* G i) ((rep o : ∀ j, G j) i)
            (μOrb_i o i) (f_i i) := by
  let θπc := piContinuousAut G θc_i; let f : (∀ i, G i) → ℂ := fun g ↦ ∏ i, f_i i (g i)
  have hf_cont_prod : Continuous f := continuous_pi_finsetProd G f_i hf_cont
  have hf_supp_prod : HasCompactSupport f := hasCompactSupport_pi_finsetProd G f_i hf_supp
  have hprod (o) : twistedOrbitalIntegral (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i))
      (rep o : ∀ i, G i) (μOrb o) f = ∏ i, twistedOrbitalIntegral (θc_i i : G i ≃* G i)
        ((rep o : ∀ j, G j) i) (μOrb_i o i) (f_i i) := by
    have _ := hμOrb_i_sf o; exact twistedOrbitalIntegral_pi_prod G
      (fun i ↦ (θc_i i : G i ≃* G i)) _ (μOrb_i o) (μOrb o) (he o) (he_symm o) (hμOrb o) f_i
  have hnonell (o) (ho : ¬ IsEllipticClass o) : twistedOrbitalIntegral
      (θπc : (∀ i, G i) ≃* (∀ i, G i)) (rep o : ∀ i, G i) (μOrb o) f = 0 := by
    obtain ⟨i, hi⟩ := h_kill o ho
    exact (hprod o).trans (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  obtain ⟨S, hS⟩ := simple_twistedGeometricTrace_cocompact Γ μG θπc hΓ rep hrep μH hμH_inv hμH_sf
    μOrb hμOrb_sf sOrb hW EH hEH hEH_fin hf_cont_prod hf_supp_prod hf_int IsEllipticClass
    (dec := dec) hnonell
  exact ⟨S, hS.trans (Finset.sum_congr rfl fun o _ ↦ congrArg _ (hprod o))⟩

/-- **Non-Cocompact Product Simple Twisted Geometric Trace Formula**: for a finite product
$G = \prod_i G_i$, discrete $\theta$-stable $\Gamma \le G$, fundamental domain $E_\Gamma$,
and $f = \prod_i f_i$ whose kernel terms vanish on $E_\Gamma \setminus K_{\mathrm{dom}}$ for a
compact set $K_{\mathrm{dom}}$, the diagonal kernel is integrable on $\Gamma \backslash G$ and
the trace collapses to the elliptic-filtered sum of centralizer covolumes times local orbital
integral products. -/
theorem simple_twistedGeometricTrace_pi_of_compactSupportOnDomain {ι : Type*} [Fintype ι]
    (G : ι → Type*) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)]
    [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    (Γ : Subgroup (∀ i, G i)) [DiscreteTopology Γ] (μG : Measure (∀ i, G i))
    [μG.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μG]
    (θc_i : ∀ i, TauCeti.ContinuousAut (G i)) (hΓ : IsThetaStableSubgroup (MulEquiv.piCongrRight
      fun i ↦ (θc_i i : G i ≃* G i)) Γ) (rep : TwistedConjClasses hΓ.restrictMulEquiv → Γ)
    (hrep : ∀ o, Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) (rep o) = o) (μH : ∀ o,
      Measure (twistedCentralizer (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i))
        (rep o : ∀ i, G i))) (hμH_inv : ∀ o, (μH o).IsMulLeftInvariant)
    (hμH_sf : ∀ o, SFinite (μH o)) (μOrb_i : ∀ o i, Measure (RightCosetQuotient
      (twistedCentralizer (θc_i i : G i ≃* G i) ((rep o : ∀ j, G j) i))))
    (hμOrb_i_sf : ∀ o i, SigmaFinite (μOrb_i o i)) (μOrb : ∀ o, Measure (RightCosetQuotient
      (twistedCentralizer (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i))
        (rep o : ∀ i, G i)))) (hμOrb_sf : ∀ o, SFinite (μOrb o)) (he : ∀ o, Measurable
      (rightCosetQuotientTwistedCentralizerPiEquiv G (fun i ↦ (θc_i i : G i ≃* G i))
        (rep o : ∀ i, G i))) (he_symm : ∀ o, Measurable
      (rightCosetQuotientTwistedCentralizerPiEquiv G (fun i ↦ (θc_i i : G i ≃* G i))
        (rep o : ∀ i, G i)).symm) (hμOrb : ∀ o, μOrb o = (Measure.pi (μOrb_i o)).map
      (rightCosetQuotientTwistedCentralizerPiEquiv G (fun i ↦ (θc_i i : G i ≃* G i))
        (rep o : ∀ i, G i)).symm) (sOrb : ∀ o, RightCosetQuotient (twistedCentralizer
      (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i)) (rep o : ∀ i, G i)) → ∀ i, G i)
    (hW : ∀ o, IsTwistedWeilQuotientMeasure (twistedCentralizer (MulEquiv.piCongrRight fun i ↦
      (θc_i i : G i ≃* G i)) (rep o : ∀ i, G i)) μG (μH o) (μOrb o) (sOrb o)) (EH : ∀ o,
      Set (twistedCentralizer (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i))
        (rep o : ∀ i, G i))) (hEH : ∀ o, IsFundamentalDomain (Γ.comap (twistedCentralizer
      (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i)) (rep o : ∀ i, G i)).subtype)
      (EH o) (μH o)) (hEH_fin : ∀ o, (μH o) (EH o) ≠ ⊤)
    {EΓ K_dom : Set (∀ i, G i)} (hEΓ : IsFundamentalDomain Γ EΓ μG) (hK_dom : IsCompact K_dom)
    (f_i : ∀ i, G i → ℂ) (hf_cont : ∀ i, Continuous (f_i i))
    (hf_supp : ∀ i, HasCompactSupport (f_i i)) (hf_int : ∀ o,
      Integrable (fun q ↦ (∏ i, f_i i (twistedConjOrbEval (MulEquiv.piCongrRight fun j ↦
        (θc_i j : G j ≃* G j)) (rep o : ∀ j, G j) q i))) (μOrb o))
    (h_vanish : ∀ x ∈ EΓ \ K_dom, ∀ γ : Γ, ∏ i, f_i i ((x⁻¹ * (γ : ∀ j, G j) *
      (MulEquiv.piCongrRight fun j ↦ (θc_i j : G j ≃* G j)) x) i) = 0)
    (IsEllipticClass : TwistedConjClasses hΓ.restrictMulEquiv → Prop)
    [dec : DecidablePred IsEllipticClass] (h_kill : ∀ o, ¬ IsEllipticClass o → ∃ i,
      twistedOrbitalIntegral (θc_i i : G i ≃* G i) ((rep o : ∀ j, G j) i)
        (μOrb_i o i) (f_i i) = 0) :
    Integrable (fun q : RightCosetQuotient Γ ↦ twistedAutomorphicKernelDiag Γ
      (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i)) (fun g ↦ ∏ i, f_i i (g i))
      (borelRightCosetSection Γ q)) (rightCosetMeasure Γ μG) ∧
    ∃ S : Finset (TwistedConjClasses hΓ.restrictMulEquiv), twistedGeometricTrace Γ μG
      (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i)) (fun g ↦ ∏ i, f_i i (g i)) =
        ∑ o ∈ S.filter IsEllipticClass, ((μH o).real (EH o) : ℂ) *
          ∏ i, twistedOrbitalIntegral (θc_i i : G i ≃* G i) ((rep o : ∀ j, G j) i)
            (μOrb_i o i) (f_i i) := by
  let θπc := piContinuousAut G θc_i
  let f : (∀ i, G i) → ℂ := fun g ↦ ∏ i, f_i i (g i)
  have hf_cont_prod : Continuous f := continuous_pi_finsetProd G f_i hf_cont
  have hf_supp_prod : HasCompactSupport f := hasCompactSupport_pi_finsetProd G f_i hf_supp
  have hprod (o) : twistedOrbitalIntegral (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i))
      (rep o : ∀ i, G i) (μOrb o) f = ∏ i, twistedOrbitalIntegral (θc_i i : G i ≃* G i)
        ((rep o : ∀ j, G j) i) (μOrb_i o i) (f_i i) := by
    have _ := hμOrb_i_sf o; exact twistedOrbitalIntegral_pi_prod G
      (fun i ↦ (θc_i i : G i ≃* G i)) _ (μOrb_i o) (μOrb o) (he o) (he_symm o) (hμOrb o) f_i
  have hint_diag : Integrable (fun q : RightCosetQuotient Γ ↦
      twistedAutomorphicKernelDiag Γ (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i)) f
        (borelRightCosetSection Γ q)) (rightCosetMeasure Γ μG) :=
    integrable_twistedAutomorphicKernelDiag_quotient_of_compactSupportOnDomain Γ μG θπc hΓ hEΓ
      hK_dom hf_cont_prod hf_supp_prod h_vanish
  obtain ⟨S, hS⟩ := twistedGeometricTrace_eq_sum_of_compactSupportOnDomain Γ μG θπc hΓ rep hrep μH
    hμH_inv hμH_sf μOrb hμOrb_sf sOrb hW EH hEH hEH_fin hEΓ hK_dom hf_cont_prod hf_supp_prod
    hf_int h_vanish
  have hS_clean : ∫ q : RightCosetQuotient Γ, twistedAutomorphicKernelDiag Γ
      (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i)) f (borelRightCosetSection Γ q)
      ∂rightCosetMeasure Γ μG = ∑ o ∈ S, ((μH o).real (EH o) : ℂ) *
        twistedOrbitalIntegral (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i))
          (rep o : ∀ i, G i) (μOrb o) f := hS
  refine ⟨hint_diag, S, ?_⟩
  rw [twistedGeometricTrace_def]
  have hS' : ∫ q : RightCosetQuotient Γ, twistedAutomorphicKernelDiag Γ
      (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i)) f (borelRightCosetSection Γ q)
      ∂rightCosetMeasure Γ μG = ∑ o ∈ S.filter IsEllipticClass, ((μH o).real (EH o) : ℂ) *
        twistedOrbitalIntegral (MulEquiv.piCongrRight fun i ↦ (θc_i i : G i ≃* G i))
          (rep o : ∀ i, G i) (μOrb o) f :=
    hS_clean.trans (Finset.sum_subset (Finset.filter_subset IsEllipticClass S) fun o hoS hoF ↦ by
      obtain ⟨i, hi⟩ := h_kill o fun h ↦ hoF (Finset.mem_filter.mpr ⟨hoS, h⟩)
      rw [hprod o, Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]).symm
  exact hS'.trans (Finset.sum_congr rfl fun o _ ↦ congrArg _ (hprod o))

/-- **Non-Cocompact Product Simple Geometric Trace Formula (Untwisted)**: specialization of
`AutomorphicForm.simple_twistedGeometricTrace_pi_of_compactSupportOnDomain` to
$\theta = \mathrm{id}$. -/
theorem simple_geometricTrace_pi_of_compactSupportOnDomain {ι : Type*} [Fintype ι]
    (G : ι → Type*) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)]
    [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    (Γ : Subgroup (∀ i, G i)) [DiscreteTopology Γ] (μG : Measure (∀ i, G i))
    [μG.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μG]
    (rep : TwistedConjClasses (IsThetaStableSubgroup.refl Γ).restrictMulEquiv → Γ) (hrep : ∀ o,
      Quotient.mk (twistedConjSetoid (IsThetaStableSubgroup.refl Γ).restrictMulEquiv) (rep o) = o)
    (μH : ∀ o, Measure (twistedCentralizer (MulEquiv.refl (∀ i, G i)) (rep o : ∀ i, G i)))
    (hμH_inv : ∀ o, (μH o).IsMulLeftInvariant) (hμH_sf : ∀ o, SFinite (μH o)) (μOrb_i : ∀ o i,
      Measure (RightCosetQuotient (twistedCentralizer (MulEquiv.refl (G i))
        ((rep o : ∀ j, G j) i)))) (hμOrb_i_sf : ∀ o i, SigmaFinite (μOrb_i o i)) (μOrb : ∀ o,
      Measure (RightCosetQuotient (twistedCentralizer (MulEquiv.refl (∀ i, G i))
        (rep o : ∀ i, G i)))) (hμOrb_sf : ∀ o, SFinite (μOrb o)) (he : ∀ o, Measurable
      (rightCosetQuotientTwistedCentralizerPiEquiv G (fun i ↦ MulEquiv.refl (G i))
        (rep o : ∀ i, G i))) (he_symm : ∀ o, Measurable
      (rightCosetQuotientTwistedCentralizerPiEquiv G (fun i ↦ MulEquiv.refl (G i))
        (rep o : ∀ i, G i)).symm) (hμOrb : ∀ o, μOrb o = (Measure.pi (μOrb_i o)).map
      (rightCosetQuotientTwistedCentralizerPiEquiv G (fun i ↦ MulEquiv.refl (G i))
        (rep o : ∀ i, G i)).symm) (sOrb : ∀ o, RightCosetQuotient (twistedCentralizer
      (MulEquiv.refl (∀ i, G i)) (rep o : ∀ i, G i)) → ∀ i, G i) (hW : ∀ o,
      IsTwistedWeilQuotientMeasure (twistedCentralizer (MulEquiv.refl (∀ i, G i))
        (rep o : ∀ i, G i)) μG (μH o) (μOrb o) (sOrb o)) (EH : ∀ o, Set (twistedCentralizer
      (MulEquiv.refl (∀ i, G i)) (rep o : ∀ i, G i))) (hEH : ∀ o, IsFundamentalDomain (Γ.comap
      (twistedCentralizer (MulEquiv.refl (∀ i, G i)) (rep o : ∀ i, G i)).subtype) (EH o) (μH o))
    (hEH_fin : ∀ o, (μH o) (EH o) ≠ ⊤) {EΓ K_dom : Set (∀ i, G i)}
    (hEΓ : IsFundamentalDomain Γ EΓ μG) (hK_dom : IsCompact K_dom) (f_i : ∀ i, G i → ℂ)
    (hf_cont : ∀ i, Continuous (f_i i)) (hf_supp : ∀ i, HasCompactSupport (f_i i))
    (hf_int : ∀ o, Integrable (fun q ↦ (∏ i, f_i i (twistedConjOrbEval
      (MulEquiv.refl (∀ i, G i)) (rep o : ∀ j, G j) q i))) (μOrb o))
    (h_vanish : ∀ x ∈ EΓ \ K_dom, ∀ γ : Γ, ∏ i, f_i i ((x⁻¹ * (γ : ∀ j, G j) * x) i) = 0)
    (IsEllipticClass :
      TwistedConjClasses (IsThetaStableSubgroup.refl Γ).restrictMulEquiv → Prop)
    [dec : DecidablePred IsEllipticClass] (h_kill : ∀ o, ¬ IsEllipticClass o → ∃ i,
      twistedOrbitalIntegral (MulEquiv.refl (G i)) ((rep o : ∀ j, G j) i)
        (μOrb_i o i) (f_i i) = 0) :
    Integrable (fun q : RightCosetQuotient Γ ↦ twistedAutomorphicKernelDiag Γ
      (MulEquiv.refl (∀ i, G i)) (fun g ↦ ∏ i, f_i i (g i)) (borelRightCosetSection Γ q))
      (rightCosetMeasure Γ μG) ∧
    ∃ S : Finset (TwistedConjClasses (IsThetaStableSubgroup.refl Γ).restrictMulEquiv),
      twistedGeometricTrace Γ μG (MulEquiv.refl (∀ i, G i)) (fun g ↦ ∏ i, f_i i (g i)) =
        ∑ o ∈ S.filter IsEllipticClass, ((μH o).real (EH o) : ℂ) *
          ∏ i, twistedOrbitalIntegral (MulEquiv.refl (G i)) ((rep o : ∀ j, G j) i)
            (μOrb_i o i) (f_i i) := by
  let θc_refl : TauCeti.ContinuousAut (∀ i, G i) :=
    ⟨MulEquiv.refl (∀ i, G i), continuous_id, continuous_id⟩
  let f : (∀ i, G i) → ℂ := fun g ↦ ∏ i, f_i i (g i)
  have hf_cont_prod : Continuous f := continuous_pi_finsetProd G f_i hf_cont
  have hf_supp_prod : HasCompactSupport f := hasCompactSupport_pi_finsetProd G f_i hf_supp
  have hprod_pi (o) : twistedOrbitalIntegral (MulEquiv.piCongrRight fun i ↦ MulEquiv.refl (G i))
      (rep o : ∀ i, G i) (μOrb o) f = ∏ i, twistedOrbitalIntegral (MulEquiv.refl (G i))
        ((rep o : ∀ j, G j) i) (μOrb_i o i) (f_i i) := by
    have _ := hμOrb_i_sf o
    exact twistedOrbitalIntegral_pi_prod G (fun i ↦ MulEquiv.refl (G i))
      (rep o : ∀ i, G i) (μOrb_i o) (μOrb o) (he o) (he_symm o) (hμOrb o) f_i
  have hprod (o) : twistedOrbitalIntegral (MulEquiv.refl (∀ i, G i)) (rep o : ∀ i, G i) (μOrb o)
      f = ∏ i, twistedOrbitalIntegral (MulEquiv.refl (G i)) ((rep o : ∀ j, G j) i)
        (μOrb_i o i) (f_i i) := by
    have h_lhs : twistedOrbitalIntegral (MulEquiv.refl (∀ i, G i)) (rep o : ∀ i, G i) (μOrb o) f =
        ∫ q, f (twistedConjOrbEval (MulEquiv.refl (∀ i, G i)) (rep o : ∀ i, G i) q) ∂(μOrb o) :=
      twistedOrbitalIntegral_def _ _ _ _
    have h_rhs : twistedOrbitalIntegral (MulEquiv.piCongrRight fun i ↦ MulEquiv.refl (G i))
        (rep o : ∀ i, G i) (μOrb o) f =
        ∫ q, f (twistedConjOrbEval (MulEquiv.piCongrRight fun i ↦ MulEquiv.refl (G i))
          (rep o : ∀ i, G i) q) ∂(μOrb o) :=
      twistedOrbitalIntegral_def _ _ _ _
    have h_eq : twistedOrbitalIntegral (MulEquiv.refl (∀ i, G i)) (rep o : ∀ i, G i) (μOrb o) f =
        twistedOrbitalIntegral (MulEquiv.piCongrRight fun i ↦ MulEquiv.refl (G i))
          (rep o : ∀ i, G i) (μOrb o) f := by
      refine h_lhs.trans ((integral_congr_ae (Filter.Eventually.of_forall fun q ↦
        Quotient.inductionOn q fun x ↦ ?_)).trans h_rhs.symm)
      change f (twistedConjOrbEval (MulEquiv.refl (∀ i, G i)) (rep o : ∀ i, G i)
        (Quotient.mk _ x)) = f (twistedConjOrbEval (MulEquiv.piCongrRight fun i ↦
          MulEquiv.refl (G i)) (rep o : ∀ i, G i) (Quotient.mk _ x))
      rw [twistedConjOrbEval_mk (MulEquiv.refl (∀ i, G i)) (rep o : ∀ i, G i) x,
        twistedConjOrbEval_mk (MulEquiv.piCongrRight fun i ↦ MulEquiv.refl (G i))
          (rep o : ∀ i, G i) x]
      rfl
    exact h_eq.trans (hprod_pi o)
  have hint_diag : Integrable (fun q : RightCosetQuotient Γ ↦ twistedAutomorphicKernelDiag Γ
      (MulEquiv.refl (∀ i, G i)) f (borelRightCosetSection Γ q)) (rightCosetMeasure Γ μG) :=
    integrable_twistedAutomorphicKernelDiag_quotient_of_compactSupportOnDomain Γ μG θc_refl
      (IsThetaStableSubgroup.refl Γ) hEΓ hK_dom hf_cont_prod hf_supp_prod h_vanish
  obtain ⟨S, hS⟩ := twistedGeometricTrace_eq_sum_of_compactSupportOnDomain Γ μG θc_refl
    (IsThetaStableSubgroup.refl Γ) rep hrep μH hμH_inv hμH_sf μOrb hμOrb_sf sOrb hW EH hEH
    hEH_fin hEΓ hK_dom hf_cont_prod hf_supp_prod hf_int h_vanish
  have hS_clean : ∫ q : RightCosetQuotient Γ, twistedAutomorphicKernelDiag Γ
      (MulEquiv.refl (∀ i, G i)) f (borelRightCosetSection Γ q) ∂rightCosetMeasure Γ μG =
        ∑ o ∈ S, ((μH o).real (EH o) : ℂ) * twistedOrbitalIntegral (MulEquiv.refl (∀ i, G i))
          (rep o : ∀ i, G i) (μOrb o) f := hS
  refine ⟨hint_diag, S, ?_⟩
  rw [twistedGeometricTrace_def]
  have hS' : ∫ q : RightCosetQuotient Γ, twistedAutomorphicKernelDiag Γ
      (MulEquiv.refl (∀ i, G i)) f (borelRightCosetSection Γ q) ∂rightCosetMeasure Γ μG =
        ∑ o ∈ S.filter IsEllipticClass, ((μH o).real (EH o) : ℂ) *
          twistedOrbitalIntegral (MulEquiv.refl (∀ i, G i)) (rep o : ∀ i, G i) (μOrb o) f :=
    hS_clean.trans (Finset.sum_subset (Finset.filter_subset IsEllipticClass S) fun o hoS hoF ↦ by
      obtain ⟨i, hi⟩ := h_kill o fun h ↦ hoF (Finset.mem_filter.mpr ⟨hoS, h⟩)
      rw [hprod o, Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]).symm
  exact hS'.trans (Finset.sum_congr rfl fun o _ ↦ congrArg _ (hprod o))
end CocompactTraceFormula

/-! ### 2. `GL_2` Reducible-Norm Vanishing and Siegel-Cusp Elliptic Isolation -/

section GL2TwistedIsolation

/-- The standard Borel subgroup $B(E) \le \mathrm{GL}_2(E)$ is stable under `glGaloisAut 2 σ`. -/
theorem isThetaStableSubgroup_borelParabolic_glGaloisAut {F E : Type*} [Field F] [Field E]
    [Algebra F E] (σ : E ≃ₐ[F] E) :
    IsThetaStableSubgroup (glGaloisAut 2 σ) (blockParabolicSubgroup borelBlockPartitionTwo E) := by
  rw [IsThetaStableSubgroup.iff_forall_mem]
  intro _; simp only [mem_borelBlockPartitionTwo_iff, glGaloisAut_apply, map_eq_zero]

/-- The Borel unipotent radical $N(E) \le \mathrm{GL}_2(E)$ is stable under `glGaloisAut 2 σ`. -/
theorem isThetaStableSubgroup_borelUnipotent_glGaloisAut {F E : Type*} [Field F] [Field E]
    [Algebra F E] (σ : E ≃ₐ[F] E) :
    IsThetaStableSubgroup (glGaloisAut 2 σ) (blockUnipotentSubgroup borelBlockPartitionTwo E) := by
  rw [IsThetaStableSubgroup.iff_forall_mem]; intro _
  simp only [mem_blockUnipotentSubgroup_iff, glGaloisAut_apply]
  have hinv (u : GL (Fin 2) E) (i j : Fin 2) :
      ((glGaloisAut 2 σ u)⁻¹).val i j = σ ((u⁻¹).val i j) := by rw [← map_inv, glGaloisAut_apply]
  have hσ_one (i j : Fin 2) (a : E) : σ a = (1 : Matrix (Fin 2) (Fin 2) E) i j ↔
      a = (1 : Matrix (Fin 2) (Fin 2) E) i j := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  simp only [hinv, hσ_one, map_eq_zero]

/-- Transport bijection $G_{g^{-1}\delta\theta(g),\theta}\backslash G \simeq
G_{\delta,\theta}\backslash G$ induced by left multiplication by $g$. -/
def twistedConjRightCosetEquiv {G : Type*} [Group G] (θ : G ≃* G) (δ g : G) :
    RightCosetQuotient (twistedCentralizer θ (g⁻¹ * δ * θ g)) ≃
      RightCosetQuotient (twistedCentralizer θ δ) where
  toFun := Quotient.map' (g * ·) fun a b hab ↦ by
    rw [QuotientGroup.rightRel_apply, mem_twistedCentralizer_iff] at hab ⊢
    have hconj : a * b⁻¹ * (g⁻¹ * δ * θ g) * (θ b * (θ a)⁻¹) = g⁻¹ * δ * θ g := by
      simpa only [mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc] using hab
    simp only [mul_inv_rev, inv_inv, map_mul, map_inv]
    rw [show g * a * (b⁻¹ * g⁻¹) * δ * (θ g * θ b * ((θ a)⁻¹ * (θ g)⁻¹)) =
      g * (a * b⁻¹ * (g⁻¹ * δ * θ g) * (θ b * (θ a)⁻¹)) * (θ g)⁻¹ by group, hconj]; group
  invFun := Quotient.map' (g⁻¹ * ·) fun a b hab ↦ by
    rw [QuotientGroup.rightRel_apply, mem_twistedCentralizer_iff] at hab ⊢
    have hconj : a * b⁻¹ * δ * (θ b * (θ a)⁻¹) = δ := by
      simpa only [mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc] using hab
    simp only [mul_inv_rev, inv_inv, map_mul, map_inv]
    rw [show g⁻¹ * a * (b⁻¹ * g) * (g⁻¹ * δ * θ g) * ((θ g)⁻¹ * θ b * ((θ a)⁻¹ * θ g)) =
      g⁻¹ * (a * b⁻¹ * δ * (θ b * (θ a)⁻¹)) * θ g by group, hconj]
  left_inv q := Quotient.inductionOn q fun _ ↦ congrArg (Quotient.mk _) (by group)
  right_inv q := Quotient.inductionOn q fun _ ↦ congrArg (Quotient.mk _) (by group)

/-- Forward coset action of `AutomorphicForm.twistedConjRightCosetEquiv`. -/
@[simp, grind =] theorem twistedConjRightCosetEquiv_mk {G : Type*} [Group G] (θ : G ≃* G)
    (δ g x : G) :
    twistedConjRightCosetEquiv θ δ g (Quotient.mk _ x) = Quotient.mk _ (g * x) := by rfl

/-- Inverse coset action of `AutomorphicForm.twistedConjRightCosetEquiv`. -/
@[simp, grind =] theorem twistedConjRightCosetEquiv_symm_mk {G : Type*} [Group G] (θ : G ≃* G)
    (δ g x : G) :
    (twistedConjRightCosetEquiv θ δ g).symm (Quotient.mk _ x) = Quotient.mk _ (g⁻¹ * x) := by rfl

/-- Invariance of `AutomorphicForm.twistedOrbitalIntegral` under $\theta$-twisted conjugation. -/
theorem twistedOrbitalIntegral_twistedConj_eq {G : Type*} [Group G] (θ : G ≃* G) (δ g : G)
    [MeasurableSpace (RightCosetQuotient (twistedCentralizer θ (g⁻¹ * δ * θ g)))]
    [MeasurableSpace (RightCosetQuotient (twistedCentralizer θ δ))]
    (μOrb_b : Measure (RightCosetQuotient (twistedCentralizer θ (g⁻¹ * δ * θ g))))
    (μOrb_δ : Measure (RightCosetQuotient (twistedCentralizer θ δ)))
    (he : Measurable (twistedConjRightCosetEquiv θ δ g))
    (he_symm : Measurable (twistedConjRightCosetEquiv θ δ g).symm)
    (hμ : μOrb_δ = μOrb_b.map (twistedConjRightCosetEquiv θ δ g)) (f : G → ℂ) :
    twistedOrbitalIntegral θ δ μOrb_δ f = twistedOrbitalIntegral θ (g⁻¹ * δ * θ g) μOrb_b f := by
  let eM : RightCosetQuotient (twistedCentralizer θ (g⁻¹ * δ * θ g)) ≃ᵐ
      RightCosetQuotient (twistedCentralizer θ δ) := ⟨twistedConjRightCosetEquiv θ δ g, he, he_symm⟩
  rw [twistedOrbitalIntegral_def, twistedOrbitalIntegral_def, hμ]; change ∫ q,
    f (twistedConjOrbEval θ δ q) ∂Measure.map eM μOrb_b = _; rw [integral_map_equiv eM]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ Quotient.inductionOn q fun x ↦ ?_)
  change f (twistedConjOrbEval θ δ (twistedConjRightCosetEquiv θ δ g (Quotient.mk _ x))) =
    f (twistedConjOrbEval θ (g⁻¹ * δ * θ g) (Quotient.mk _ x))
  rw [twistedConjRightCosetEquiv_mk, twistedConjOrbEval_mk, twistedConjOrbEval_mk]; congr 1
  simp only [mul_inv_rev, map_mul]; group

/-- **$\mathrm{GL}_2$ Reducible-Norm Orbital Integral Vanishing**: if $N_2(\delta)$ has distinct
eigenvalues $\alpha \neq \beta$ with $\alpha \in F$, then $\delta$ conjugates into $B(E)$ and any
$f$ with vanishing $N_B(E)$-unipotent integrals vanishes at $\delta$. -/
theorem gl2_reducibleNorm_orbitalIntegral_eq_zero_of_unipotent_vanishing
    {F E : Type*} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) (hσ : σ^[2] = id)
    (δ : GL (Fin 2) E) {α β : E} (hαβ : α ≠ β) (hαF : α ∈ Set.range (algebraMap F E))
    (htr : Matrix.trace (δ * glGaloisAut 2 σ δ).val = α + β)
    (hdet : Matrix.det (δ * glGaloisAut 2 σ δ).val = α * β)
    [MeasurableSpace (blockUnipotentSubgroup borelBlockPartitionTwo E)]
    (μN : Measure (blockUnipotentSubgroup borelBlockPartitionTwo E))
    [MeasurableSpace (RightCosetQuotient (twistedCentralizer (glGaloisAut 2 σ) δ))]
    (μOrb : Measure (RightCosetQuotient (twistedCentralizer (glGaloisAut 2 σ) δ)))
    {f : GL (Fin 2) E → ℂ} (hf_unip : ∀ x y : GL (Fin 2) E, ∫ n :
      blockUnipotentSubgroup borelBlockPartitionTwo E, f (x * (n : GL (Fin 2) E) * y) ∂μN = 0)
    (hf_meas : ∀ x y : GL (Fin 2) E, AEStronglyMeasurable (fun n :
      blockUnipotentSubgroup borelBlockPartitionTwo E ↦ f (x * (n : GL (Fin 2) E) * y)) μN)
    (h_disint : ∀ (g : GL (Fin 2) E) (hb : g⁻¹ * δ * glGaloisAut 2 σ g ∈
        blockParabolicSubgroup borelBlockPartitionTwo E), ∃ (B : Type*) (_ : MeasurableSpace B)
        (μBase : Measure B) (sBase : B → GL (Fin 2) E) (c : ℝ≥0∞),
        Measurable (twistedUnipotentCommutator (glGaloisAut 2 σ) (g⁻¹ * δ * glGaloisAut 2 σ g) hb
          (isThetaStableSubgroup_borelUnipotent_glGaloisAut σ)
          (fun _ hp _ hn ↦ conj_mem_blockUnipotentSubgroup borelBlockPartitionTwo hp hn)) ∧
        Measure.map (twistedUnipotentCommutator (glGaloisAut 2 σ) (g⁻¹ * δ * glGaloisAut 2 σ g) hb
          (isThetaStableSubgroup_borelUnipotent_glGaloisAut σ)
          (fun _ hp _ hn ↦ conj_mem_blockUnipotentSubgroup borelBlockPartitionTwo hp hn)) μN =
          c • μN ∧ ∫ q, f (twistedConjOrbEval (glGaloisAut 2 σ) δ q) ∂μOrb =
          ∫ a : B, ∫ n : blockUnipotentSubgroup borelBlockPartitionTwo E,
            f ((g * ((n : GL (Fin 2) E) * sBase a))⁻¹ * δ *
              glGaloisAut 2 σ (g * ((n : GL (Fin 2) E) * sBase a))) ∂μN ∂μBase) :
    twistedOrbitalIntegral (glGaloisAut 2 σ) δ μOrb f = 0 := by
  let θ := glGaloisAut 2 σ; let mOrb := ‹MeasurableSpace _›
  obtain ⟨g, hb⟩ := exists_twistedConj_borel_of_norm_distinct_eigenvalues σ hσ δ hαβ hαF htr hdet
  obtain ⟨B, _, μBase, sBase, c, hκ_meas, hκ_map, h_eq⟩ := h_disint g hb
  let b := g⁻¹ * δ * θ g; let e := twistedConjRightCosetEquiv θ δ g
  let mQb := MeasurableSpace.comap e mOrb
  have he : @Measurable _ _ mQb mOrb e := fun _ hs ↦ ⟨_, hs, rfl⟩
  have he_symm : @Measurable _ _ mOrb mQb e.symm := fun _ hs ↦ by
    obtain ⟨u, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    rwa [show e.symm ⁻¹' (e ⁻¹' u) = u from Set.ext fun _ ↦ by simp]
  let eM : @MeasurableEquiv (RightCosetQuotient (twistedCentralizer θ b))
      (RightCosetQuotient (twistedCentralizer θ δ)) mQb mOrb := ⟨e, he, he_symm⟩
  let μOrb_b : @Measure (RightCosetQuotient (twistedCentralizer θ b)) mQb := μOrb.map eM.symm
  have hμ_map : μOrb = μOrb_b.map e := by
    change μOrb = (μOrb.map eM.symm).map eM; rw [Measure.map_map eM.measurable eM.symm.measurable,
      show (eM : _ → _) ∘ eM.symm = id from funext fun q ↦ eM.apply_symm_apply q, Measure.map_id]
  rw [twistedOrbitalIntegral_twistedConj_eq θ δ g μOrb_b μOrb he he_symm hμ_map]
  refine @twistedOrbitalIntegral_eq_zero_of_unipotent_vanishing _ _
    (blockUnipotentSubgroup borelBlockPartitionTwo E)
    (blockParabolicSubgroup borelBlockPartitionTwo E) θ b hb
    (isThetaStableSubgroup_borelUnipotent_glGaloisAut σ) (fun _ hp _ hn ↦
      conj_mem_blockUnipotentSubgroup borelBlockPartitionTwo hp hn) B _ μN _ μBase sBase mQb
    μOrb_b hκ_meas c hκ_map f hf_unip hf_meas ?_
  have h1 := twistedOrbitalIntegral_twistedConj_eq θ δ g μOrb_b μOrb he he_symm hμ_map f
  rw [show ∫ q, f (twistedConjOrbEval θ b q) ∂μOrb_b = ∫ q, f (twistedConjOrbEval θ δ q) ∂μOrb
    from by simpa [twistedOrbitalIntegral_def] using h1.symm, h_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ integral_congr_ae
    (Filter.Eventually.of_forall fun _ ↦ congrArg f ?_))
  simp only [b, θ, mul_inv_rev, map_mul]; group

/-- **Regular-Elliptic Siegel-Cusp Trace Isolation**: if $f$ vanishes on all $\theta$-twisted
conjugates of $B(F)$ and satisfies the Siegel-cusp height bound outside `K_dom` on `EΓ`, the
fundamental-domain integral of `twistedAutomorphicKernelDiag` isolates onto `EΓ ∩ K_dom`. -/
theorem gl2_siegel_cusp_twistedGeometricTrace_eq_elliptic_integral
    {Place F : Type*} [CommRing F] (S : Finset Place) (isArch : Place → Bool) (v : Place → F → ℝ)
    (hv0 : ∀ w ∈ S, v w 0 = 0) (hv_nonneg : ∀ w ∈ S, ∀ r : F, 0 ≤ v w r)
    (hvmul : ∀ w ∈ S, ∀ r s : F, v w (r * s) = v w r * v w s) (Γ : Subgroup (GL (Fin 2) F))
    (θ : GL (Fin 2) F ≃* GL (Fin 2) F)
    (h_det : ∀ γ : Γ, ∏ w ∈ S, v w (γ : GL (Fin 2) F).val.det ≤ 1) (h_c : ∀ γ : Γ,
      (γ : GL (Fin 2) F).val 1 0 ≠ 0 → 1 ≤ ∏ w ∈ S, v w ((γ : GL (Fin 2) F).val 1 0))
    [MeasurableSpace (GL (Fin 2) F)] (μG : Measure (GL (Fin 2) F))
    {EΓ K_dom : Set (GL (Fin 2) F)} (hEΓ : IsFundamentalDomain Γ EΓ μG) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (f : GL (Fin 2) F → ℂ) (h_dom : EΓ ∩ {x : GL (Fin 2) F |
      globalHeight S isArch v (fun _ ↦ x.val) ^ 2 ≤ c₀⁻¹} ⊆ K_dom) (h_iw : ∀ x ∈ EΓ \ K_dom,
      ∃ (z x₀ y : Place → F) (_ : ∀ w ∈ S, 0 < v w (z w)) (_ : ∀ w ∈ S, 0 < v w (y w))
        (k : Place → Matrix (Fin 2) (Fin 2) F) (_ : ∀ w ∈ S, if isArch w then
          IsArchCompactPreserve (v w) (k w) else IsNonarchCompactPreserve (v w) (k w))
        (z' x₀' y' : Place → F) (_ : ∀ w ∈ S, 0 < v w (z' w)) (_ : ∀ w ∈ S, 0 < v w (y' w))
        (k' : Place → Matrix (Fin 2) (Fin 2) F) (_ : ∀ w ∈ S, if isArch w then
          IsArchCompactPreserve (v w) (k' w) else IsNonarchCompactPreserve (v w) (k' w)),
        (∀ w ∈ S, x.val = iwasawaMatrix (z w) (x₀ w) (y w) (k w)) ∧
        (∀ w ∈ S, (θ x).val = iwasawaMatrix (z' w) (x₀' w) (y' w) (k' w)) ∧
        globalHeight S isArch v (fun _ ↦ (θ x).val) = globalHeight S isArch v (fun _ ↦ x.val) ∧
        (∀ g : GL (Fin 2) F, f g ≠ 0 → c₀ ≤ globalHeight S isArch v (fun w ↦ k w * g.val)))
    (hf_vanish : ∀ b ∈ blockParabolicSubgroup borelBlockPartitionTwo F,
      ∀ y : GL (Fin 2) F, IsTwistedConjugate θ b y → f y = 0) :
    ∫ x in EΓ, twistedAutomorphicKernelDiag Γ θ f x ∂μG =
      ∫ x in (EΓ ∩ K_dom), twistedAutomorphicKernelDiag Γ θ f x ∂μG := by
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hEΓ.nullMeasurableSet Set.inter_subset_left
    (Filter.Eventually.of_forall fun x hx ↦ ?_)
  have hx' : x ∈ EΓ \ K_dom := ⟨hx.1, fun hk ↦ hx.2 ⟨hx.1, hk⟩⟩
  have hcusp : c₀⁻¹ < globalHeight S isArch v (fun _ ↦ x.val) ^ 2 := by
    by_contra hle; exact hx'.2 (h_dom ⟨hx'.1, not_lt.mp hle⟩)
  obtain ⟨z, x₀, y, hz, hy, k, hk, z', x₀', y', hz', hy', k', hk', hx_iw, hθx_iw, hθ_ht, hsupp⟩ :=
    h_iw x hx'
  rw [twistedAutomorphicKernelDiag_def]; exact gl2_twistedKernel_eq_zero_of_siegel_cusp_of_elliptic
    S isArch v hv0 hv_nonneg hvmul z x₀ y hz hy k hk z' x₀' y' hz' hy' k' hk' Γ θ h_det h_c f x
    hx_iw hθx_iw hθ_ht hc₀ hsupp hcusp hf_vanish

/-- The `Representation.unipotentRad` of the standard block Levi projection coincides with
`blockUnipotentSubgroup`. -/
theorem unipotentRad_blockLeviProj {n : ℕ} (P : ParabolicBlockPartition n) (A : Type*)
    [CommRing A] :
    Representation.unipotentRad (blockParabolicSubgroup P A) (blockLeviProj P A) =
      blockUnipotentSubgroup P A := by
  ext u
  rw [Representation.mem_unipotentRad_iff]
  refine ⟨fun ⟨hw, h⟩ ↦ (@blockLeviProj_eq_one_iff n P A _ ⟨u, hw⟩).mp h, fun hu ↦ ?_⟩
  have hle : blockUnipotentSubgroup P A ≤ blockParabolicSubgroup P A := by
    rw [← blockLeviSubgroup_sup_blockUnipotentSubgroup (P := P) (A := A)]
    exact le_sup_right
  exact ⟨hle hu, (@blockLeviProj_eq_one_iff n P A _ ⟨u, hle hu⟩).mpr hu⟩

private lemma gl2_reducibleNorm_orbitalIntegral_eq_zero_of_supercuspidal_aux
    {F E : Type*} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) (hσ : σ^[2] = id)
    (δ : GL (Fin 2) E) {α β : E} (hαβ : α ≠ β) (hαF : α ∈ Set.range (algebraMap F E))
    (htr : Matrix.trace (δ * glGaloisAut 2 σ δ).val = α + β)
    (hdet : Matrix.det (δ * glGaloisAut 2 σ δ).val = α * β)
    [TopologicalSpace (GL (Fin 2) E)] [IsTopologicalGroup (GL (Fin 2) E)] [T2Space (GL (Fin 2) E)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin 2) E) V}
    (hρ : ρ.IsSmooth) (hsc : ρ.IsSupercuspidalAlong
      (blockParabolicSubgroup borelBlockPartitionTwo E) (blockLeviProj borelBlockPartitionTwo E))
    [MeasurableSpace (blockUnipotentSubgroup borelBlockPartitionTwo E)]
    [BorelSpace (blockUnipotentSubgroup borelBlockPartitionTwo E)]
    (μN : Measure (blockUnipotentSubgroup borelBlockPartitionTwo E))
    [IsFiniteMeasureOnCompacts μN] [μN.IsMulRightInvariant]
    [mNrad : MeasurableSpace (Representation.unipotentRad
      (blockParabolicSubgroup borelBlockPartitionTwo E) (blockLeviProj borelBlockPartitionTwo E))]
    [BorelSpace (Representation.unipotentRad
      (blockParabolicSubgroup borelBlockPartitionTwo E) (blockLeviProj borelBlockPartitionTwo E))]
    [MeasurableSpace (RightCosetQuotient (twistedCentralizer (glGaloisAut 2 σ) δ))]
    (μOrb : Measure (RightCosetQuotient (twistedCentralizer (glGaloisAut 2 σ) δ)))
    (v : V) (φ : ρ.dual.smoothSubmodule)
    (h_exhaust : ∀ (s : Finset (blockUnipotentSubgroup borelBlockPartitionTwo E))
      (x y : GL (Fin 2) E), ∃ U ≤ blockUnipotentSubgroup borelBlockPartitionTwo E,
        (∀ u ∈ s, ↑u ∈ U) ∧ CompactSpace U ∧
          ∀ n : blockUnipotentSubgroup borelBlockPartitionTwo E, ↑n ∉ U →
            (φ : Module.Dual ℂ V) (ρ (x * ↑n * y) v) = 0)
    (h_disint : ∀ (g : GL (Fin 2) E) (hb : g⁻¹ * δ * glGaloisAut 2 σ g ∈
        blockParabolicSubgroup borelBlockPartitionTwo E), ∃ (B : Type*) (_ : MeasurableSpace B)
        (μBase : Measure B) (sBase : B → GL (Fin 2) E) (c : ℝ≥0∞),
        Measurable (twistedUnipotentCommutator (glGaloisAut 2 σ) (g⁻¹ * δ * glGaloisAut 2 σ g) hb
          (isThetaStableSubgroup_borelUnipotent_glGaloisAut σ)
          (fun _ hp _ hn ↦ conj_mem_blockUnipotentSubgroup borelBlockPartitionTwo hp hn)) ∧
        Measure.map (twistedUnipotentCommutator (glGaloisAut 2 σ) (g⁻¹ * δ * glGaloisAut 2 σ g) hb
          (isThetaStableSubgroup_borelUnipotent_glGaloisAut σ)
          (fun _ hp _ hn ↦ conj_mem_blockUnipotentSubgroup borelBlockPartitionTwo hp hn)) μN =
          c • μN ∧ ∫ q, (φ : Module.Dual ℂ V) (ρ (twistedConjOrbEval (glGaloisAut 2 σ) δ q) v)
            ∂μOrb =
          ∫ a : B, ∫ n : blockUnipotentSubgroup borelBlockPartitionTwo E,
            (φ : Module.Dual ℂ V) (ρ ((g * ((n : GL (Fin 2) E) * sBase a))⁻¹ * δ *
              glGaloisAut 2 σ (g * ((n : GL (Fin 2) E) * sBase a))) v) ∂μN ∂μBase) :
    twistedOrbitalIntegral (glGaloisAut 2 σ) δ μOrb
      (fun g ↦ (φ : Module.Dual ℂ V) (ρ g v)) = 0 := by
  classical
  let θ := glGaloisAut 2 σ
  let Psub := blockParabolicSubgroup borelBlockPartitionTwo E
  let Nsub := blockUnipotentSubgroup borelBlockPartitionTwo E
  let Nrad := Representation.unipotentRad Psub (blockLeviProj borelBlockPartitionTwo E)
  have heq : Nrad = Nsub := unipotentRad_blockLeviProj borelBlockPartitionTwo E
  have hNsub : IsThetaStableSubgroup θ Nsub := isThetaStableSubgroup_borelUnipotent_glGaloisAut σ
  have hNrad : IsThetaStableSubgroup θ Nrad := heq ▸ hNsub
  let eN : Nsub ≃ₜ* Nrad :=
    { toFun := fun n ↦ ⟨n.1, heq.symm ▸ n.2⟩
      invFun := fun n ↦ ⟨n.1, heq ▸ n.2⟩
      left_inv := fun n ↦ Subtype.ext rfl
      right_inv := fun n ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let μNrad : Measure Nrad := μN.map eN
  have heN_meas : Measurable eN := eN.continuous.measurable
  have heN_symm_meas : Measurable eN.symm := eN.symm.continuous.measurable
  have _ : IsFiniteMeasureOnCompacts μNrad := ⟨fun K hK ↦ by
    rw [Measure.map_apply heN_meas hK.isClosed.measurableSet]
    have hK' : IsCompact (eN ⁻¹' K) := by
      rw [show eN ⁻¹' K = eN.symm '' K from Set.ext fun x ↦
        ⟨fun hx ↦ ⟨eN x, hx, eN.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx]⟩]
      exact hK.image eN.symm.continuous
    exact hK'.measure_lt_top⟩
  have _ : μNrad.IsMulRightInvariant := ⟨fun n₀ ↦ Measure.ext fun s hs ↦ by
    have hm : Continuous (fun x : Nrad ↦ x * n₀) := continuous_id.mul continuous_const
    rw [Measure.map_apply hm.measurable hs,
      Measure.map_apply heN_meas (hs.preimage hm.measurable), Measure.map_apply heN_meas hs]
    have hpre : eN ⁻¹' ((fun x : Nrad ↦ x * n₀) ⁻¹' s) =
        (fun x : Nsub ↦ x * eN.symm n₀) ⁻¹' (eN ⁻¹' s) := by ext x; simp [map_mul]
    rw [hpre, measure_preimage_mul_right μN (eN.symm n₀) (eN ⁻¹' s)]⟩
  obtain ⟨g, hb⟩ := exists_twistedConj_borel_of_norm_distinct_eigenvalues σ hσ δ hαβ hαF htr hdet
  obtain ⟨B, _, μBase, sBase, c, hκ_meas, hκ_map, h_eq⟩ := h_disint g hb
  let b := g⁻¹ * δ * θ g
  let e := twistedConjRightCosetEquiv θ δ g
  let mOrb := ‹MeasurableSpace (RightCosetQuotient (twistedCentralizer θ δ))›
  let mQb := MeasurableSpace.comap e mOrb
  have he : @Measurable _ _ mQb mOrb e := fun _ hs ↦ ⟨_, hs, rfl⟩
  have he_symm : @Measurable _ _ mOrb mQb e.symm := fun _ hs ↦ by
    obtain ⟨u, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    rwa [show e.symm ⁻¹' (e ⁻¹' u) = u from Set.ext fun _ ↦ by simp]
  let eM : @MeasurableEquiv (RightCosetQuotient (twistedCentralizer θ b))
      (RightCosetQuotient (twistedCentralizer θ δ)) mQb mOrb := ⟨e, he, he_symm⟩
  let μOrb_b : @Measure (RightCosetQuotient (twistedCentralizer θ b)) mQb := μOrb.map eM.symm
  have hμ_map : μOrb = μOrb_b.map e := by
    change μOrb = (μOrb.map eM.symm).map eM
    rw [Measure.map_map eM.measurable eM.symm.measurable,
      show (eM : _ → _) ∘ eM.symm = id from funext fun q ↦ eM.apply_symm_apply q, Measure.map_id]
  let κsub := twistedUnipotentCommutator θ b hb hNsub
    (fun _ hp _ hn ↦ conj_mem_blockUnipotentSubgroup borelBlockPartitionTwo hp hn)
  let κrad := twistedUnipotentCommutator θ b hb hNrad
    (fun _ hp _ hn ↦ conj_mem_unipotentRad Psub (blockLeviProj borelBlockPartitionTwo E) hp hn)
  have hκ_comp : κrad = eN ∘ κsub ∘ eN.symm := by
    funext n; apply Subtype.ext
    change (κrad n : GL (Fin 2) E) = (κsub (eN.symm n) : GL (Fin 2) E)
    rw [coe_twistedUnipotentCommutator, coe_twistedUnipotentCommutator]; rfl
  have hκrad_meas : Measurable κrad := by
    rw [hκ_comp]; exact heN_meas.comp (hκ_meas.comp heN_symm_meas)
  have hκrad_map : Measure.map κrad μNrad = c • μNrad := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hκrad_meas hs, smul_apply,
      Measure.map_apply heN_meas hs, Measure.map_apply heN_meas (hs.preimage hκrad_meas)]
    have hpre : eN ⁻¹' (κrad ⁻¹' s) = κsub ⁻¹' (eN ⁻¹' s) := by
      ext x; simp [hκ_comp]
    rw [hpre, ← Measure.map_apply hκ_meas (hs.preimage heN_meas), hκ_map, smul_apply]
  have h_exhaust_rad : ∀ (s : Finset Nrad) (x y : GL (Fin 2) E), ∃ U ≤ Nrad,
      (∀ u ∈ s, ↑u ∈ U) ∧ CompactSpace U ∧
        ∀ n : Nrad, ↑n ∉ U → (φ : Module.Dual ℂ V) (ρ (x * ↑n * y) v) = 0 := by
    intro s x y
    obtain ⟨U, hU_le, hsU, hU_comp, hU_zero⟩ := h_exhaust (s.image eN.symm) x y
    refine ⟨U, heq.symm ▸ hU_le, fun u hu ↦ ?_, hU_comp, fun n hn ↦ hU_zero (eN.symm n) hn⟩
    exact hsU (eN.symm u) (Finset.mem_image_of_mem _ hu)
  let eNM : Nsub ≃ᵐ Nrad := ⟨eN.toEquiv, heN_meas, heN_symm_meas⟩
  have h_disint_rad : ∫ q, (φ : Module.Dual ℂ V) (ρ (twistedConjOrbEval θ b q) v) ∂μOrb_b =
      ∫ a : B, ∫ n : Nrad, (φ : Module.Dual ℂ V) (ρ ((↑n * sBase a)⁻¹ * b *
        θ (↑n * sBase a)) v) ∂μNrad ∂μBase := by
    have h1 := twistedOrbitalIntegral_twistedConj_eq θ δ g μOrb_b μOrb he he_symm hμ_map
      (fun x ↦ (φ : Module.Dual ℂ V) (ρ x v))
    rw [show ∫ q, (φ : Module.Dual ℂ V) (ρ (twistedConjOrbEval θ b q) v) ∂μOrb_b =
      ∫ q, (φ : Module.Dual ℂ V) (ρ (twistedConjOrbEval θ δ q) v) ∂μOrb from by
        simpa [twistedOrbitalIntegral_def] using h1.symm, h_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
    change _ = ∫ n : Nrad, (φ : Module.Dual ℂ V) (ρ ((↑n * sBase a)⁻¹ * b *
      θ (↑n * sBase a)) v) ∂(Measure.map eNM μN)
    rw [integral_map_equiv eNM]
    refine integral_congr_ae (Filter.Eventually.of_forall fun n ↦ congrArg (φ : Module.Dual ℂ V)
      (congrArg (fun x ↦ ρ x v) ?_))
    simp only [b, mul_inv_rev, map_mul]; change _ = (↑n * sBase a)⁻¹ * (g⁻¹ * δ * θ g) *
      (θ ↑n * θ (sBase a)); simp only [mul_inv_rev]; group; rfl
  rw [twistedOrbitalIntegral_twistedConj_eq θ δ g μOrb_b μOrb he he_symm hμ_map]
  exact @twistedOrbitalIntegral_matrixCoeff_eq_zero_of_supercuspidal_exhaustion _ _ _ B _ _ _ _ _
    Psub (blockLeviProj borelBlockPartitionTwo E) _ _ ρ hρ hsc θ b hb hNrad mNrad _ μNrad _ _ _
    μBase sBase mQb μOrb_b hκrad_meas c hκrad_map v φ h_exhaust_rad h_disint_rad

/-- **$\mathrm{GL}_2$ Reducible-Norm Orbital Integral Vanishing for Supercuspidal Coefficients**:
combines the norm reducibility criterion with supercuspidal unipotent-exhaustion vanishing on
matrix coefficients of smooth supercuspidal representations. -/
theorem gl2_reducibleNorm_orbitalIntegral_eq_zero_of_supercuspidal
    {F E : Type*} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) (hσ : σ^[2] = id)
    (δ : GL (Fin 2) E) {α β : E} (hαβ : α ≠ β) (hαF : α ∈ Set.range (algebraMap F E))
    (htr : Matrix.trace (δ * glGaloisAut 2 σ δ).val = α + β)
    (hdet : Matrix.det (δ * glGaloisAut 2 σ δ).val = α * β)
    [TopologicalSpace (GL (Fin 2) E)] [IsTopologicalGroup (GL (Fin 2) E)] [T2Space (GL (Fin 2) E)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin 2) E) V}
    (hρ : ρ.IsSmooth) (hsc : ρ.IsSupercuspidalAlong
      (blockParabolicSubgroup borelBlockPartitionTwo E) (blockLeviProj borelBlockPartitionTwo E))
    [MeasurableSpace (blockUnipotentSubgroup borelBlockPartitionTwo E)]
    [BorelSpace (blockUnipotentSubgroup borelBlockPartitionTwo E)]
    (μN : Measure (blockUnipotentSubgroup borelBlockPartitionTwo E))
    [IsFiniteMeasureOnCompacts μN] [μN.IsMulRightInvariant]
    [MeasurableSpace (RightCosetQuotient (twistedCentralizer (glGaloisAut 2 σ) δ))]
    (μOrb : Measure (RightCosetQuotient (twistedCentralizer (glGaloisAut 2 σ) δ)))
    (v : V) (φ : ρ.dual.smoothSubmodule)
    (h_exhaust : ∀ (s : Finset (blockUnipotentSubgroup borelBlockPartitionTwo E))
      (x y : GL (Fin 2) E), ∃ U ≤ blockUnipotentSubgroup borelBlockPartitionTwo E,
        (∀ u ∈ s, ↑u ∈ U) ∧ CompactSpace U ∧
          ∀ n : blockUnipotentSubgroup borelBlockPartitionTwo E, ↑n ∉ U →
            (φ : Module.Dual ℂ V) (ρ (x * ↑n * y) v) = 0)
    (h_disint : ∀ (g : GL (Fin 2) E) (hb : g⁻¹ * δ * glGaloisAut 2 σ g ∈
        blockParabolicSubgroup borelBlockPartitionTwo E), ∃ (B : Type*) (_ : MeasurableSpace B)
        (μBase : Measure B) (sBase : B → GL (Fin 2) E) (c : ℝ≥0∞),
        Measurable (twistedUnipotentCommutator (glGaloisAut 2 σ) (g⁻¹ * δ * glGaloisAut 2 σ g) hb
          (isThetaStableSubgroup_borelUnipotent_glGaloisAut σ)
          (fun _ hp _ hn ↦ conj_mem_blockUnipotentSubgroup borelBlockPartitionTwo hp hn)) ∧
        Measure.map (twistedUnipotentCommutator (glGaloisAut 2 σ) (g⁻¹ * δ * glGaloisAut 2 σ g) hb
          (isThetaStableSubgroup_borelUnipotent_glGaloisAut σ)
          (fun _ hp _ hn ↦ conj_mem_blockUnipotentSubgroup borelBlockPartitionTwo hp hn)) μN =
          c • μN ∧ ∫ q, (φ : Module.Dual ℂ V) (ρ (twistedConjOrbEval (glGaloisAut 2 σ) δ q) v)
            ∂μOrb =
          ∫ a : B, ∫ n : blockUnipotentSubgroup borelBlockPartitionTwo E,
            (φ : Module.Dual ℂ V) (ρ ((g * ((n : GL (Fin 2) E) * sBase a))⁻¹ * δ *
              glGaloisAut 2 σ (g * ((n : GL (Fin 2) E) * sBase a))) v) ∂μN ∂μBase) :
    twistedOrbitalIntegral (glGaloisAut 2 σ) δ μOrb
      (fun g ↦ (φ : Module.Dual ℂ V) (ρ g v)) = 0 := by
  let mNrad : MeasurableSpace (Representation.unipotentRad
      (blockParabolicSubgroup borelBlockPartitionTwo E) (blockLeviProj borelBlockPartitionTwo E)) :=
    borel _
  exact @gl2_reducibleNorm_orbitalIntegral_eq_zero_of_supercuspidal_aux _ _ _ _ _ σ hσ δ α β hαβ
    hαF htr hdet _ _ _ _ _ _ ρ hρ hsc _ _ μN _ _ mNrad ⟨rfl⟩ _ μOrb v φ h_exhaust h_disint

/-- **Simple $\mathrm{GL}_2$ Siegel-Cusp Twisted Geometric Trace Formula**: under the Siegel-cusp
height bound outside `K_dom` and vanishing of $f$ on $\theta$-twisted conjugates of the Borel
subgroup, every kernel summand vanishes on `EΓ \ K_dom`, so `twistedAutomorphicKernelDiag` is
integrable on $\Gamma \backslash G$ and the trace expands into the finite elliptic-filtered sum. -/
theorem simple_gl2_siegel_twistedGeometricTrace_eq_sum
    {Place F : Type*} [CommRing F] (S : Finset Place) (isArch : Place → Bool) (v : Place → F → ℝ)
    (hv0 : ∀ w ∈ S, v w 0 = 0) (hv_nonneg : ∀ w ∈ S, ∀ r : F, 0 ≤ v w r)
    (hvmul : ∀ w ∈ S, ∀ r s : F, v w (r * s) = v w r * v w s)
    [TopologicalSpace (GL (Fin 2) F)] [IsTopologicalGroup (GL (Fin 2) F)]
    [LocallyCompactSpace (GL (Fin 2) F)] [T2Space (GL (Fin 2) F)]
    [SecondCountableTopology (GL (Fin 2) F)] [MeasurableSpace (GL (Fin 2) F)]
    [BorelSpace (GL (Fin 2) F)] (Γ : Subgroup (GL (Fin 2) F)) [DiscreteTopology Γ]
    (μG : Measure (GL (Fin 2) F)) [μG.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μG]
    (θc : TauCeti.ContinuousAut (GL (Fin 2) F))
    (hΓ : IsThetaStableSubgroup (θc : GL (Fin 2) F ≃* GL (Fin 2) F) Γ)
    (h_det : ∀ γ : Γ, ∏ w ∈ S, v w (γ : GL (Fin 2) F).val.det ≤ 1) (h_c : ∀ γ : Γ,
      (γ : GL (Fin 2) F).val 1 0 ≠ 0 → 1 ≤ ∏ w ∈ S, v w ((γ : GL (Fin 2) F).val 1 0))
    (rep : TwistedConjClasses hΓ.restrictMulEquiv → Γ) (hrep : ∀ o,
      Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) (rep o) = o) (μH : ∀ o,
      Measure (twistedCentralizer (θc : GL (Fin 2) F ≃* GL (Fin 2) F) (rep o : GL (Fin 2) F)))
    (hμH_inv : ∀ o, (μH o).IsMulLeftInvariant) (hμH_sf : ∀ o, SFinite (μH o)) (μOrb : ∀ o,
      Measure (RightCosetQuotient (twistedCentralizer (θc : GL (Fin 2) F ≃* GL (Fin 2) F)
        (rep o : GL (Fin 2) F)))) (hμOrb_sf : ∀ o, SFinite (μOrb o)) (sOrb : ∀ o,
      RightCosetQuotient (twistedCentralizer (θc : GL (Fin 2) F ≃* GL (Fin 2) F)
        (rep o : GL (Fin 2) F)) → GL (Fin 2) F) (hW : ∀ o,
      IsTwistedWeilQuotientMeasure (twistedCentralizer (θc : GL (Fin 2) F ≃* GL (Fin 2) F)
        (rep o : GL (Fin 2) F)) μG (μH o) (μOrb o) (sOrb o)) (EH : ∀ o, Set (twistedCentralizer
      (θc : GL (Fin 2) F ≃* GL (Fin 2) F) (rep o : GL (Fin 2) F))) (hEH : ∀ o,
      IsFundamentalDomain (Γ.comap (twistedCentralizer (θc : GL (Fin 2) F ≃* GL (Fin 2) F)
        (rep o : GL (Fin 2) F)).subtype) (EH o) (μH o)) (hEH_fin : ∀ o, (μH o) (EH o) ≠ ⊤)
    {EΓ K_dom : Set (GL (Fin 2) F)} (hEΓ : IsFundamentalDomain Γ EΓ μG) (hK_dom : IsCompact K_dom)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {f : GL (Fin 2) F → ℂ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hf_int : ∀ o, Integrable (fun q ↦ f (twistedConjOrbEval
      (θc : GL (Fin 2) F ≃* GL (Fin 2) F) (rep o : GL (Fin 2) F) q)) (μOrb o))
    (h_dom : EΓ ∩ {x : GL (Fin 2) F | globalHeight S isArch v (fun _ ↦ x.val) ^ 2 ≤ c₀⁻¹} ⊆
      K_dom) (h_iw : ∀ x ∈ EΓ \ K_dom,
      ∃ (z x₀ y : Place → F) (_ : ∀ w ∈ S, 0 < v w (z w)) (_ : ∀ w ∈ S, 0 < v w (y w))
        (k : Place → Matrix (Fin 2) (Fin 2) F) (_ : ∀ w ∈ S, if isArch w then
          IsArchCompactPreserve (v w) (k w) else IsNonarchCompactPreserve (v w) (k w))
        (z' x₀' y' : Place → F) (_ : ∀ w ∈ S, 0 < v w (z' w)) (_ : ∀ w ∈ S, 0 < v w (y' w))
        (k' : Place → Matrix (Fin 2) (Fin 2) F) (_ : ∀ w ∈ S, if isArch w then
          IsArchCompactPreserve (v w) (k' w) else IsNonarchCompactPreserve (v w) (k' w)),
        (∀ w ∈ S, x.val = iwasawaMatrix (z w) (x₀ w) (y w) (k w)) ∧
        (∀ w ∈ S, (θc x).val = iwasawaMatrix (z' w) (x₀' w) (y' w) (k' w)) ∧
        globalHeight S isArch v (fun _ ↦ (θc x).val) = globalHeight S isArch v (fun _ ↦ x.val) ∧
        (∀ g : GL (Fin 2) F, f g ≠ 0 → c₀ ≤ globalHeight S isArch v (fun w ↦ k w * g.val)))
    (hf_vanish : ∀ b ∈ blockParabolicSubgroup borelBlockPartitionTwo F,
      ∀ y : GL (Fin 2) F, IsTwistedConjugate (θc : GL (Fin 2) F ≃* GL (Fin 2) F) b y → f y = 0)
    (IsEllipticClass : TwistedConjClasses hΓ.restrictMulEquiv → Prop)
    [dec : DecidablePred IsEllipticClass] (h_nonelliptic : ∀ o, ¬ IsEllipticClass o →
      twistedOrbitalIntegral (θc : GL (Fin 2) F ≃* GL (Fin 2) F) (rep o : GL (Fin 2) F)
        (μOrb o) f = 0) :
    Integrable (fun q : RightCosetQuotient Γ ↦ twistedAutomorphicKernelDiag Γ
      (θc : GL (Fin 2) F ≃* GL (Fin 2) F) f (borelRightCosetSection Γ q))
      (rightCosetMeasure Γ μG) ∧
    ∃ S_cls : Finset (TwistedConjClasses hΓ.restrictMulEquiv),
      twistedGeometricTrace Γ μG (θc : GL (Fin 2) F ≃* GL (Fin 2) F) f =
        ∑ o ∈ S_cls.filter IsEllipticClass, ((μH o).real (EH o) : ℂ) *
          twistedOrbitalIntegral (θc : GL (Fin 2) F ≃* GL (Fin 2) F) (rep o : GL (Fin 2) F)
            (μOrb o) f := by
  have h_cusp_zero : ∀ x ∈ EΓ \ K_dom, ∀ γ : Γ, f (x⁻¹ * (γ : GL (Fin 2) F) * θc x) = 0 := by
    intro x hx
    have hcusp : c₀⁻¹ < globalHeight S isArch v (fun _ ↦ x.val) ^ 2 := by
      by_contra hle; exact hx.2 (h_dom ⟨hx.1, not_lt.mp hle⟩)
    obtain ⟨z, x₀, y, hz, hy, k, hk, z', x₀', y', hz', hy', k', hk', hx_iw, hθx_iw, hθ_ht,
      hsupp⟩ := h_iw x hx
    let f_abs : GL (Fin 2) F → ℂ := fun g ↦ (‖f g‖ : ℂ)
    have hf_abs_supp : ∀ g : GL (Fin 2) F, f_abs g ≠ 0 →
        c₀ ≤ globalHeight S isArch v (fun w ↦ k w * g.val) := fun g hg ↦
      hsupp g fun h0 ↦ hg (by simp [f_abs, h0])
    have hf_abs_vanish : ∀ b ∈ blockParabolicSubgroup borelBlockPartitionTwo F,
        ∀ y : GL (Fin 2) F, IsTwistedConjugate (θc : GL (Fin 2) F ≃* GL (Fin 2) F) b y →
          f_abs y = 0 := fun b hb y hy ↦ by simp [f_abs, hf_vanish b hb y hy]
    have hzero_tsum : twistedAutomorphicKernel Γ (θc : GL (Fin 2) F ≃* GL (Fin 2) F) f_abs x x =
        0 := gl2_twistedKernel_eq_zero_of_siegel_cusp_of_elliptic S isArch v hv0 hv_nonneg hvmul z
      x₀ y hz hy k hk z' x₀' y' hz' hy' k' hk' Γ (θc : GL (Fin 2) F ≃* GL (Fin 2) F) h_det h_c
      f_abs x hx_iw hθx_iw hθ_ht hc₀ hf_abs_supp hcusp hf_abs_vanish
    have hfin := finite_twistedKernelSupport_compact Γ θc (isCompact_singleton (x := x))
      (isCompact_singleton (x := x)) hf_supp.isCompact
    let Fs : Finset Γ := hfin.toFinset
    have hts : (∑' γ : Γ, (‖f (x⁻¹ * (γ : GL (Fin 2) F) * θc x)‖ : ℂ)) =
        ∑ γ ∈ Fs, (‖f (x⁻¹ * (γ : GL (Fin 2) F) * θc x)‖ : ℂ) :=
      tsum_eq_sum fun γ hγ ↦ by
        have hnot : x⁻¹ * (γ : GL (Fin 2) F) * θc x ∉ tsupport f := fun hm ↦
          hγ (hfin.mem_toFinset.mpr ⟨x, Set.mem_singleton x, x, Set.mem_singleton x, hm⟩)
        simp [image_eq_zero_of_notMem_tsupport hnot]
    have hsum_c : (∑ γ ∈ Fs, (‖f (x⁻¹ * (γ : GL (Fin 2) F) * θc x)‖ : ℂ)) = 0 := by
      rw [← hts]
      rw [twistedAutomorphicKernel_def] at hzero_tsum
      exact hzero_tsum
    have hsum_r : ∑ γ ∈ Fs, ‖f (x⁻¹ * (γ : GL (Fin 2) F) * θc x)‖ = 0 :=
      Complex.ofReal_eq_zero.mp (by simpa [Complex.ofReal_sum] using hsum_c)
    intro γ
    by_cases hγ : γ ∈ Fs
    · exact norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)).mp
        hsum_r γ hγ)
    · have hnot : x⁻¹ * (γ : GL (Fin 2) F) * θc x ∉ tsupport f := fun hm ↦
        hγ (hfin.mem_toFinset.mpr ⟨x, Set.mem_singleton x, x, Set.mem_singleton x, hm⟩)
      exact image_eq_zero_of_notMem_tsupport hnot
  refine ⟨integrable_twistedAutomorphicKernelDiag_quotient_of_compactSupportOnDomain Γ μG θc hΓ
    hEΓ hK_dom hf_cont hf_supp h_cusp_zero, ?_⟩
  obtain ⟨S_cls, hS_cls⟩ := twistedGeometricTrace_eq_sum_of_compactSupportOnDomain Γ μG θc hΓ rep
    hrep μH hμH_inv hμH_sf μOrb hμOrb_sf sOrb hW EH hEH hEH_fin hEΓ hK_dom hf_cont hf_supp
    hf_int h_cusp_zero
  refine ⟨S_cls, ?_⟩
  rw [twistedGeometricTrace_def]
  exact hS_cls.trans (Finset.sum_subset (Finset.filter_subset IsEllipticClass S_cls)
    fun o hoS hoF ↦ by rw [h_nonelliptic o fun h ↦ hoF (Finset.mem_filter.mpr ⟨hoS, h⟩),
      mul_zero]).symm

end GL2TwistedIsolation

/-! ### 3. Compact Unitary / Quaternion and Non-Degenerate Trace Witnesses -/

section Witnesses

/-- Over any `RCLike` field `𝕜`, the twisted centralizer of $1$ under `glStarTransposeInvAut n 𝕜`
is compact. -/
theorem compactSpace_twistedCentralizer_glStarTransposeInvAut_one
    (n : Type*) [Fintype n] [DecidableEq n] (𝕜 : Type*) [RCLike 𝕜] :
    CompactSpace (twistedCentralizer (glStarTransposeInvAut n 𝕜) 1) :=
  isCompact_iff_compactSpace.mp (by
    rw [show (twistedCentralizer (glStarTransposeInvAut n 𝕜) 1 : Set (GL n 𝕜)) = _ from rfl,
      twistedCentralizer_glStarTransposeInvAut_one_eq_unitary,
      UnitarySimilitude.U_one_eq_unitarySubgroup]
    exact Matrix.GeneralLinearGroup.isCompact_unitarySubgroup)

/-- Over $\mathbb{C}$, the twisted centralizer of $1$ under `glStarTransposeInvAut (Fin n) ℂ` is
compact for every $n$, and for $n = 2$ it is non-abelian. -/
theorem isCompact_twistedCentralizer_glStarTransposeInvAut_one_complex (n : ℕ) :
    CompactSpace (twistedCentralizer (glStarTransposeInvAut (Fin n) ℂ) 1) ∧
      ∃ a b : twistedCentralizer (glStarTransposeInvAut (Fin 2) ℂ) 1, a * b ≠ b * a := by
  refine ⟨compactSpace_twistedCentralizer_glStarTransposeInvAut_one (Fin n) ℂ, ?_⟩
  let aGL : GL (Fin 2) ℂ := ⟨!![Complex.I, 0; 0, -Complex.I], !![-Complex.I, 0; 0, Complex.I],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  let bGL : GL (Fin 2) ℂ := ⟨!![0, 1; -1, 0], !![0, -1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hU (g : GL (Fin 2) ℂ) (hg : g.val * g.valᴴ = 1) :
      g ∈ twistedCentralizer (glStarTransposeInvAut (Fin 2) ℂ) 1 := by
    rw [twistedCentralizer_glStarTransposeInvAut_one_eq_unitary, UnitarySimilitude.mem_U_iff,
      Matrix.mul_one]; exact hg
  refine ⟨⟨aGL, hU aGL (by ext i j; fin_cases i <;> fin_cases j <;> simp [aGL, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.conjTranspose_apply])⟩, ⟨bGL, hU bGL (by ext i j; fin_cases i <;>
    fin_cases j <;> simp [bGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply])⟩,
    fun hab ↦ ?_⟩
  have h01 := congrArg (fun x : twistedCentralizer (glStarTransposeInvAut (Fin 2) ℂ) 1 ↦
    ((x : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hab
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, aGL, bGL,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul, mul_zero,
    add_zero, zero_add] at h01
  exact Complex.I_ne_zero ((mul_eq_zero.mp (by linear_combination h01 :
    (2 : ℂ) * Complex.I = 0)).resolve_left two_ne_zero)

/-- **Compactness and non-commutativity of `unitary ℍ[ℝ]` and $\mathrm{SU}(2)$**: both are
compact non-abelian groups whose elements satisfy `reducedTrace x = 2 * x.re`. -/
theorem compactSpace_quaternion_unitary_and_su2 :
    CompactSpace (unitary ℍ[ℝ]) ∧ CompactSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ q : unitary ℍ[ℝ],
        QuaternionAlgebra.reducedTrace (-1 : ℝ) 0 (-1 : ℝ) (q : ℍ[ℝ]) = 2 * (q : ℍ[ℝ]).re) ∧
      (∃ a b : unitary ℍ[ℝ], a * b ≠ b * a) := by
  have _ : CompactSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) := isCompact_iff_compactSpace.mp
    (TauCeti.Matrix.isCompact_unitaryGroup.of_isClosed_subset
      TauCeti.Matrix.isClosed_specialUnitaryGroup
      fun _ hA ↦ Matrix.specialUnitaryGroup_le_unitaryGroup hA)
  let ent (j k : Fin 2) (M : Matrix.specialUnitaryGroup (Fin 2) ℂ) : ℂ :=
    (M : Matrix (Fin 2) (Fin 2) ℂ) j k
  have hent (j k : Fin 2) : Continuous (ent j k) :=
    (continuous_apply k).comp ((continuous_apply j).comp continuous_subtype_val)
  let invMap (M : Matrix.specialUnitaryGroup (Fin 2) ℂ) : ℍ[ℝ] :=
    Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2
      ![(ent 0 0 M).re, (ent 0 0 M).im, (ent 0 1 M).re, (ent 0 1 M).im])
  have hcont_invMap : Continuous invMap := Quaternion.linearIsometryEquivTuple.symm.isometry
    |>.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i <;> [exact Complex.continuous_re.comp (hent 0 0);
        exact Complex.continuous_im.comp (hent 0 0);
        exact Complex.continuous_re.comp (hent 0 1);
        exact Complex.continuous_im.comp (hent 0 1)]))
  have h_eq (M : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      ((Quaternion.unitaryEquivSpecialUnitaryGroup.symm M : unitary ℍ[ℝ]) : ℍ[ℝ]) = invMap M := by
    let q : ℍ[ℝ] := (Quaternion.unitaryEquivSpecialUnitaryGroup.symm M : unitary ℍ[ℝ])
    have hM := Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply M
    have h00 : ent 0 0 M = (q.re : ℂ) + q.imI * Complex.I := by
      simpa [ent, Quaternion.toComplexMatrix_apply] using congrFun (congrFun hM.symm 0) 0
    have h01 : ent 0 1 M = (q.imJ : ℂ) + q.imK * Complex.I := by
      simpa [ent, Quaternion.toComplexMatrix_apply] using congrFun (congrFun hM.symm 0) 1
    ext <;> simp [invMap, q, h00, h01]
  have hcomp_univ : IsCompact (Set.univ : Set (unitary ℍ[ℝ])) :=
    (Set.range_eq_univ.mpr Quaternion.unitaryEquivSpecialUnitaryGroup.symm.surjective) ▸
      isCompact_range (continuous_induced_rng.mpr (hcont_invMap.congr fun M ↦ (h_eq M).symm))
  let qi : unitary ℍ[ℝ] := ⟨⟨0, 1, 0, 0⟩, by simp [QuaternionAlgebra.normForm_apply_coordinates]⟩
  let qj : unitary ℍ[ℝ] := ⟨⟨0, 0, 1, 0⟩, by simp [QuaternionAlgebra.normForm_apply_coordinates]⟩
  refine ⟨⟨hcomp_univ⟩, inferInstance, fun q ↦ QuaternionAlgebra.reducedTrace_zero_middle (-1 : ℝ)
    (-1 : ℝ) (q : ℍ[ℝ]), ⟨qi, qj, fun hij ↦ ?_⟩⟩
  have hk := congrArg (fun x : unitary ℍ[ℝ] ↦ (x : ℍ[ℝ]).imK) hij
  simp [qi, qj] at hk; norm_num at hk

private lemma multInt_inv_conj_toAdd (g x : Multiplicative ℤ) :
    (g⁻¹ * x * g⁻¹).toAdd = x.toAdd - 2 * g.toAdd := by simp only [toAdd_mul, toAdd_inv]; ring

private lemma multInt_restrict_conj_toAdd {θ : Multiplicative ℤ ≃* Multiplicative ℤ}
    (hθ : ∀ x, θ x = x⁻¹) {Γ : Subgroup (Multiplicative ℤ)} (hΓ : IsThetaStableSubgroup θ Γ)
    (g x : Γ) : ((g⁻¹ * x * hΓ.restrictMulEquiv g : Γ) : Multiplicative ℤ).toAdd =
      (x : Multiplicative ℤ).toAdd - 2 * (g : Multiplicative ℤ).toAdd := by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    IsThetaStableSubgroup.coe_restrictMulEquiv_apply, hθ]; exact multInt_inv_conj_toAdd _ _

private lemma isTwistedWeilQuotientMeasure_of_eq_bot {G : Type*} [Group G] [MeasurableSpace G]
    (H : Subgroup G) (hH : H = ⊥) (μG : Measure G)
    (hq_meas : ∀ s : Set (RightCosetQuotient H), MeasurableSet s) :
    IsTwistedWeilQuotientMeasure H μG (Measure.dirac 1)
      (μG.map (Quotient.mk (QuotientGroup.rightRel H))) Quotient.out := by
  let qH : G → RightCosetQuotient H := Quotient.mk (QuotientGroup.rightRel H)
  have hsub (h : H) : h = 1 := Subtype.ext (Subgroup.mem_bot.mp (hH ▸ h.2))
  have hq_inj : Function.Injective qH := fun _ _ hab ↦ eq_of_mul_inv_eq_one (Subgroup.mem_bot.mp
    (hH ▸ (QuotientGroup.rightRel_apply).mp
      (@Quotient.exact _ (QuotientGroup.rightRel H) _ _ hab.symm)))
  refine ⟨fun q ↦ @Quotient.out_eq _ (QuotientGroup.rightRel H) q, fun _ _ ↦ hq_meas _,
    fun Ψ hΨ ↦ ?_⟩
  have hconst (q : RightCosetQuotient H) : ∫⁻ h : H, Ψ ((h : G) * Quotient.out q)
      ∂(Measure.dirac 1) = Ψ (Quotient.out q) := by
    rw [show (fun h : H ↦ Ψ ((h : G) * Quotient.out q)) = fun _ ↦ Ψ (Quotient.out q) from
      funext fun h ↦ by rw [hsub h, Subgroup.coe_one, one_mul], lintegral_dirac' 1 measurable_const]
  simp_rw [hconst]; rw [((⟨fun _ _ ↦ hq_meas _, rfl⟩ : MeasurePreserving qH μG
    (μG.map qH)).lintegral_comp (f := fun q ↦ Ψ (Quotient.out q))
      (hΨ.comp fun _ _ ↦ hq_meas _)).symm]
  exact (lintegral_congr_ae (Filter.Eventually.of_forall fun g ↦ congrArg Ψ
    (hq_inj (@Quotient.out_eq _ (QuotientGroup.rightRel H) (qH g))))).symm

/-- **Non-Degenerate Simple Twisted Geometric Trace Witness**: on $G = \mathrm{Multiplicative}\,
\mathbb{Z}$ with $\theta(x) = x^{-1}$, $\Gamma = \top$, counting measure, and $f =
\mathbf{1}_{\{1\}}$, $o_1 \neq o_0$ survive in $S$, $o \neq o_0$ vanish, and trace is $1$. -/
theorem exists_simpleTwistedGeometricTrace_witness :
    let θc : TauCeti.ContinuousAut (Multiplicative ℤ) := ⟨MulEquiv.inv (Multiplicative ℤ),
      continuous_of_discreteTopology, continuous_of_discreteTopology⟩
    let Γ : Subgroup (Multiplicative ℤ) := ⊤
    let f : Multiplicative ℤ → ℂ := Set.indicator {1} (fun _ ↦ (1 : ℂ))
    ∃ (hΓ : IsThetaStableSubgroup ↑θc Γ) (rep : TwistedConjClasses hΓ.restrictMulEquiv → Γ)
      (μH : ∀ o, Measure (twistedCentralizer ↑θc (rep o : Multiplicative ℤ))) (μOrb : ∀ o,
        Measure (RightCosetQuotient (twistedCentralizer ↑θc (rep o : Multiplicative ℤ))))
      (sOrb : ∀ o, RightCosetQuotient (twistedCentralizer ↑θc (rep o : Multiplicative ℤ)) →
        Multiplicative ℤ)
      (EH : ∀ o, Set (twistedCentralizer ↑θc (rep o : Multiplicative ℤ))) (o₀ o₁ :
        TwistedConjClasses hΓ.restrictMulEquiv) (dec : DecidablePred (fun o :
        TwistedConjClasses hΓ.restrictMulEquiv ↦ o = o₀)) (S : Finset
        (TwistedConjClasses hΓ.restrictMulEquiv)),
      CompactSpace (Multiplicative ℤ ⧸ Γ) ∧
      o₀ = Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) (1 : Γ) ∧
      o₁ = Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv)
        ⟨Multiplicative.ofAdd (1 : ℤ), trivial⟩ ∧
      o₁ ≠ o₀ ∧
      (∀ o, Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) (rep o) = o) ∧
      (∀ o, (μH o).IsMulLeftInvariant) ∧ (∀ o, SFinite (μH o)) ∧ (∀ o, SFinite (μOrb o)) ∧
      (∀ o, DiscreteMeasurableSpace
        (RightCosetQuotient (twistedCentralizer ↑θc (rep o : Multiplicative ℤ)))) ∧
      (∀ o, IsTwistedWeilQuotientMeasure (twistedCentralizer ↑θc (rep o : Multiplicative ℤ))
        Measure.count (μH o) (μOrb o) (sOrb o)) ∧
      (∀ o, IsFundamentalDomain (Γ.comap (twistedCentralizer ↑θc
        (rep o : Multiplicative ℤ)).subtype) (EH o) (μH o) ∧ (μH o) (EH o) ≠ ⊤) ∧
      o₀ ∈ S ∧ o₁ ∈ S ∧ (∀ o, o ≠ o₀ → twistedOrbitalIntegral ↑θc (rep o : Multiplicative ℤ)
        (μOrb o) f = 0) ∧
      twistedOrbitalIntegral ↑θc (rep o₀ : Multiplicative ℤ) (μOrb o₀) f = 1 ∧
      twistedOrbitalIntegral ↑θc (rep o₀ : Multiplicative ℤ) (μOrb o₀) f ≠ 0 ∧
      ((μH o₀).real (EH o₀) : ℂ) = 1 ∧
      twistedGeometricTrace Γ Measure.count ↑θc f = ∑ o ∈ @Finset.filter _ (fun o ↦ o = o₀) dec S,
        ((μH o).real (EH o) : ℂ) * twistedOrbitalIntegral ↑θc (rep o : Multiplicative ℤ)
          (μOrb o) f ∧ twistedGeometricTrace Γ Measure.count ↑θc f = ((μH o₀).real (EH o₀) : ℂ) *
        twistedOrbitalIntegral ↑θc (rep o₀ : Multiplicative ℤ) (μOrb o₀) f ∧
      twistedGeometricTrace Γ Measure.count ↑θc f = 1 ∧
      twistedGeometricTrace Γ Measure.count ↑θc f ≠ 0 := by
  classical
  intro θc Γ f
  have _ : Finite (Multiplicative ℤ ⧸ Γ) := Finite.of_surjective (fun _ : Unit ↦
    (QuotientGroup.mk 1 : Multiplicative ℤ ⧸ Γ)) fun q ↦ ⟨(), by
      obtain ⟨_, rfl⟩ := QuotientGroup.mk_surjective q; exact QuotientGroup.eq.mpr trivial⟩
  have _ : CompactSpace (Multiplicative ℤ ⧸ Γ) := Finite.compactSpace
  have _ : DiscreteMeasurableSpace (Multiplicative ℤ) := ⟨fun s ↦ (isOpen_discrete s).measurableSet⟩
  have _ : IsFiniteMeasureOnCompacts (Measure.count : Measure (Multiplicative ℤ)) :=
    ⟨fun _ hK ↦ (Measure.count_apply_finite _ hK.finite_of_discrete) ▸ ENNReal.natCast_lt_top _⟩
  have hθ (x : Multiplicative ℤ) : (↑θc : Multiplicative ℤ ≃* Multiplicative ℤ) x = x⁻¹ := rfl
  have hΓ : IsThetaStableSubgroup ↑θc Γ :=
    IsThetaStableSubgroup.iff_forall_mem.mpr fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  let OC := TwistedConjClasses hΓ.restrictMulEquiv; let o₀ : OC := Quotient.mk _ (1 : Γ)
  let o₁ : OC := Quotient.mk _ ⟨Multiplicative.ofAdd (1 : ℤ), trivial⟩
  let rep (o : OC) : Γ := if o = o₀ then 1 else Quotient.out o
  let tc (o : OC) := twistedCentralizer ↑θc (rep o : Multiplicative ℤ)
  have hrep (o : OC) : Quotient.mk (twistedConjSetoid hΓ.restrictMulEquiv) (rep o) = o := by
    by_cases ho : o = o₀ <;> simp [rep, ho, o₀, @Quotient.out_eq _ (twistedConjSetoid _)]
  have hH_bot (γ : Multiplicative ℤ) : twistedCentralizer ↑θc γ = ⊥ := Subgroup.ext fun _ ↦ by
    rw [mem_twistedCentralizer_iff, Subgroup.mem_bot]
    refine ⟨fun ht ↦ Multiplicative.toAdd.injective ?_, fun ht ↦ by simp [ht, hθ]⟩
    have h := congrArg Multiplicative.toAdd ht; rw [hθ, multInt_inv_conj_toAdd] at h
    rw [toAdd_one]; omega
  let μH (o : OC) : Measure (tc o) := Measure.dirac 1
  have hH_sub (o : OC) (h : tc o) : h = 1 := Subtype.ext (Subgroup.mem_bot.mp ((hH_bot _) ▸ h.2))
  let qH (o : OC) : Multiplicative ℤ → RightCosetQuotient (tc o) := Quotient.mk _
  have hq_inj (o : OC) : Function.Injective (qH o) := fun _ _ hab ↦ eq_of_mul_inv_eq_one
    (Subgroup.mem_bot.mp ((hH_bot _) ▸ (QuotientGroup.rightRel_apply).mp
      (@Quotient.exact _ (QuotientGroup.rightRel _) _ _ hab.symm)))
  let μOrb (o : OC) := (Measure.count : Measure (Multiplicative ℤ)).map (qH o)
  have hq_meas (o : OC) (s : Set (RightCosetQuotient (tc o))) : MeasurableSet s :=
    (MeasurableSet.of_discrete : MeasurableSet (qH o ⁻¹' s))
  let EH (o : OC) : Set (tc o) := Set.univ
  have ho₁_ne : o₁ ≠ o₀ := fun heq ↦ by
    obtain ⟨_, hg⟩ := (isTwistedConjugate_iff _ _ _).mp
      ((mk_twistedConjClasses_eq_iff hΓ.restrictMulEquiv _ _).mp heq.symm)
    have hval := congrArg (fun x : Γ ↦ (x : Multiplicative ℤ).toAdd) hg
    rw [multInt_restrict_conj_toAdd hθ hΓ, Subgroup.coe_one, toAdd_one, toAdd_ofAdd] at hval; omega
  have hzero_fn (o : OC) (ho : o ≠ o₀) : (fun q ↦ f (twistedConjOrbEval ↑θc
      (rep o : Multiplicative ℤ) q)) = 0 := funext fun q ↦ Quotient.inductionOn q fun g ↦ by
    rw [twistedConjOrbEval_mk]; refine Set.indicator_of_notMem (fun hm ↦ ho ?_) _
    rw [← hrep o]; exact (mk_twistedConjClasses_eq_iff hΓ.restrictMulEquiv _ _).mpr
      ((isTwistedConjugate_iff _ _ _).mpr ⟨⟨g, trivial⟩, Subtype.ext (by
        simpa [Subgroup.coe_mul, Subgroup.coe_inv,
          IsThetaStableSubgroup.coe_restrictMulEquiv_apply] using Set.mem_singleton_iff.mp hm)⟩)
  have h_vanish (o : OC) (ho : o ≠ o₀) : twistedOrbitalIntegral ↑θc (rep o : Multiplicative ℤ)
      (μOrb o) f = 0 := by rw [twistedOrbitalIntegral_def, hzero_fn o ho]; simp
  have h_o₀_sing : (fun q ↦ f (twistedConjOrbEval ↑θc (rep o₀ : Multiplicative ℤ) q)) =
      Set.indicator {qH o₀ 1} (fun _ ↦ (1 : ℂ)) ∧ (μOrb o₀) {qH o₀ 1} = 1 := by
    have h1 (g : Multiplicative ℤ) : g⁻¹ * (rep o₀ : Multiplicative ℤ) *
        (↑θc : Multiplicative ℤ ≃* Multiplicative ℤ) g = 1 ↔ g = 1 := by
      rw [show (rep o₀ : Multiplicative ℤ) = 1 by simp [rep]]; refine ⟨fun h ↦
        Multiplicative.toAdd.injective ?_, fun h ↦ by simp [h, hθ]⟩
      have ha := congrArg Multiplicative.toAdd h
      rw [hθ, multInt_inv_conj_toAdd, toAdd_one] at ha; rw [toAdd_one]; omega
    refine ⟨?_, ?_⟩
    · funext q; refine Quotient.inductionOn q fun g ↦ ?_
      rw [twistedConjOrbEval_mk]; dsimp only [f]; by_cases hg : g = 1
      · rw [(h1 g).mpr hg, hg]; dsimp only [qH]
        rw [Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_mem (Set.mem_singleton _)]
      · rw [Set.indicator_of_notMem (mt (h1 g).mp hg),
          Set.indicator_of_notMem (fun hm ↦ hg (hq_inj o₀ (Set.mem_singleton_iff.mp hm)))]
    · dsimp only [μOrb]; rw [Measure.map_apply (fun _ _ ↦ MeasurableSet.of_discrete) (hq_meas o₀ _),
        show qH o₀ ⁻¹' {qH o₀ 1} = {1} from Set.ext fun _ ↦ ⟨fun h ↦ hq_inj o₀ h,
          fun h ↦ congrArg (qH o₀) h⟩, Measure.count_singleton]
  have hf_int (o : OC) : Integrable (fun q ↦
      f (twistedConjOrbEval ↑θc (rep o : Multiplicative ℤ) q)) (μOrb o) := by
    rcases eq_or_ne o o₀ with rfl | ho
    · rw [h_o₀_sing.1]; exact (integrable_indicator_iff (hq_meas o₀ _)).mpr
        (integrableOn_const (by rw [h_o₀_sing.2]; exact ENNReal.one_ne_top))
    · rw [hzero_fn o ho]; exact integrable_zero _ _ _
  have hTO_o₀ : twistedOrbitalIntegral ↑θc (rep o₀ : Multiplicative ℤ) (μOrb o₀) f = 1 := by
    rw [twistedOrbitalIntegral_def, h_o₀_sing.1, integral_indicator (hq_meas o₀ _),
      setIntegral_const, Complex.real_smul, mul_one, measureReal_def, h_o₀_sing.2]; norm_num
  have hf_supp : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (Set.finite_singleton 1).isCompact fun _ hx ↦ by
      by_contra hnot; exact hx (Set.indicator_of_notMem hnot _)
  have htrace_eq_one : twistedGeometricTrace Γ Measure.count ↑θc f = 1 := by
    have hE_fd : IsFundamentalDomain Γ {(1 : Multiplicative ℤ)} Measure.count :=
      IsFundamentalDomain.mk' MeasurableSet.of_discrete.nullMeasurableSet fun x ↦ ⟨⟨x⁻¹, trivial⟩,
        by simp [Subgroup.smul_def], fun ⟨_, _⟩ hmem ↦ Subtype.ext
          (eq_inv_of_mul_eq_one_left (by simpa [Subgroup.smul_def] using hmem))⟩
    rw [twistedGeometricTrace_eq_setIntegral_fundamentalDomain Γ Measure.count hΓ hE_fd
      (continuous_twistedAutomorphicKernelDiag Γ θc continuous_of_discreteTopology
        hf_supp).stronglyMeasurable, show ∫ x in ({1} : Set (Multiplicative ℤ)),
        twistedAutomorphicKernelDiag Γ ↑θc f x ∂Measure.count = ∫ _ in ({1} :
        Set (Multiplicative ℤ)), twistedAutomorphicKernelDiag Γ ↑θc f 1 ∂Measure.count from
        setIntegral_congr_fun (MeasurableSet.singleton 1) fun _ hx ↦ by
          rw [Set.mem_singleton_iff.mp hx], setIntegral_const, Complex.real_smul, measureReal_def,
      Measure.count_singleton, ENNReal.toReal_one, Complex.ofReal_one, one_mul,
      twistedAutomorphicKernelDiag_def, twistedAutomorphicKernel_def, tsum_eq_single (1 : Γ)]
    · simp [f, hθ]
    · intro γ hγ; exact Set.indicator_of_notMem
        (fun hm ↦ hγ (Subtype.ext (by simpa [hθ] using hm))) _
  let dec : DecidablePred (fun o : OC ↦ o = o₀) := Classical.decPred _
  have hμH_inv (o : OC) : (μH o).IsMulLeftInvariant := ⟨fun h ↦ by rw [hH_sub o h]; simp⟩
  have hμH_sf (o : OC) : SFinite (μH o) := inferInstance
  have hμOrb_sf (o : OC) : SFinite (μOrb o) :=
    (⟨fun _ _ ↦ MeasurableSet.of_discrete, rfl⟩ :
      MeasurePreserving (qH o) Measure.count (μOrb o)).sfinite
  have hW (o : OC) : IsTwistedWeilQuotientMeasure (tc o) Measure.count (μH o) (μOrb o)
      Quotient.out :=
    isTwistedWeilQuotientMeasure_of_eq_bot _ (hH_bot _) Measure.count (hq_meas o)
  have hEH_data (o : OC) :
      IsFundamentalDomain (Γ.comap (tc o).subtype) (EH o) (μH o) ∧ (μH o) (EH o) ≠ ⊤ :=
    ⟨IsFundamentalDomain.mk' MeasurableSet.univ.nullMeasurableSet fun _ ↦
      ⟨1, trivial, fun y _ ↦ Subtype.ext (by rw [hH_sub o y.1]; rfl)⟩, by simp [μH, EH]⟩
  obtain ⟨S₀, hS₀⟩ := simple_twistedGeometricTrace_cocompact Γ Measure.count θc hΓ rep hrep μH
    hμH_inv hμH_sf μOrb hμOrb_sf _ hW EH (fun o ↦ (hEH_data o).1) (fun o ↦ (hEH_data o).2)
    continuous_of_discreteTopology hf_supp hf_int (fun o ↦ o = o₀) (dec := dec) h_vanish
  let S := insert o₀ (insert o₁ S₀)
  have hfilt_eq : @Finset.filter _ (fun o ↦ o = o₀) dec S = {o₀} := by
    ext o; rw [@Finset.mem_filter _ (fun o ↦ o = o₀) dec S o]; simp only [S, Finset.mem_insert,
      Finset.mem_singleton]; exact ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ ⟨Or.inl heq, heq⟩⟩
  have hvol_o₀ : ((μH o₀).real (EH o₀) : ℂ) = 1 := by simp [μH, EH, measureReal_def]
  refine ⟨hΓ, rep, μH, μOrb, (fun _ ↦ Quotient.out), EH, o₀, o₁, dec, S, inferInstance, rfl, rfl,
    ho₁_ne, hrep, hμH_inv, hμH_sf, hμOrb_sf, fun o ↦ ⟨hq_meas o⟩, hW, hEH_data,
    Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
    h_vanish, hTO_o₀, (by rw [hTO_o₀]; exact one_ne_zero), hvol_o₀,
    by rw [hfilt_eq, Finset.sum_singleton, htrace_eq_one, hvol_o₀, hTO_o₀, mul_one],
    by rw [htrace_eq_one, hvol_o₀, hTO_o₀, mul_one], htrace_eq_one,
    (by rw [htrace_eq_one]; exact one_ne_zero)⟩

end Witnesses

end AutomorphicForm
