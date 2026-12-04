module

public import PaperLib.AlgebraicGeometry.Analytification.Projective
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.HodgeConnectivity
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.NoriFiltration
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.UniversalIncidence
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicTopology.Cohomology.Relative

import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.VassilievResolution
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Singular.ReducedRelative

/-!
# Nori–Green Connectivity and Open Nori-Filtration Exhaustiveness

Universal complete-intersection incidence geometry in `ℙ^N_ℂ`, the Nori–Green connectivity
theorem (`AlgebraicGeometry.nori_green_connectivity`) proved under standard Lean axioms on
`Mathlib`/`TauCeti`/`PaperLib` carriers, its restriction consequences, the open
Nori-filtration exhaustiveness predicate as a (under standard Lean axioms) `Prop`, and (Lean with
standard axioms) base-case
witnesses and hypothesis-sharpness counterexamples.

## Main declarations

* Open-conjecture predicates: `TauCeti.AlgebraicGeometry.Chow.NoriFiltration.IsExhaustiveAt`,
  `IsEventuallyExhaustive`.
* Universal complete intersections (re-exported from `UniversalIncidence`):
  `AlgebraicGeometry.HomogTupleSpace`, `homogTupleIdeal`, `homogTupleSubscheme`,
  `homogTupleSubschemeι`, `projectiveZeroLocus`, `smoothCompleteIntersectionLocus`,
  `universalCIIncidence`, `universalCIPair`, `universalCIRelCohomology`, `projectiveSection`,
  `projectiveSectionι`, `smoothSectionLocus`.
* Main theorem & corollaries: `AlgebraicGeometry.nori_green_connectivity`,
  `nori_green_restriction_injective`, `nori_green_restriction_bijective`,
  `nori_green_restriction_isIso`, `nori_green_connectivity_hypersurface`,
  `nori_green_connectivity_eq_zero`, `nori_green_connectivity_finrank_eq_zero`.
* Witnesses (under standard Lean axioms) & sharpness: `subsingleton_universalCIRelCohomology_zero`,
  `subsingleton_universalCIRelCohomology_projLine_linear_zero_and_one`,
  `not_subsingleton_universalCIRelCohomology_projLine_linear_two`,
  `not_subsingleton_universalCIRelCohomology_deg_zero`, `nori_cycle_obstruction_specComplex`,
  `nori_baire_dense_compl_homogTupleSpace`, `zero_mem_noriFiltration_step_and_finAddOrder`,
  `not_hasCountableClosedCover_irrat_specRat`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Topology
open TauCeti.AlgebraicGeometry.Chow

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. standard Lean axioms Open Conjecture Predicates for Nori Filtration Exhaustiveness
-/

namespace TauCeti.AlgebraicGeometry.Chow.NoriFiltration
section Exhaustiveness
universe u
variable {X : Scheme.{u}} [IsLocallyNoetherian X] {d : ℤ}
  {algEquiv : AddSubgroup (ChowGroup X d)} (F : NoriFiltration X d algEquiv)
  {HX : Type*} [AddCommGroup HX] (clX : ChowGroup X d →+ HX)

/-- **Nori filtration exhaustiveness at level `r`** ((under standard Lean axioms) `Prop`): `ker(clX)
≤ F.step r`. -/
def IsExhaustiveAt (r : ℕ) : Prop := clX.ker ≤ F.step r
/-- Definitional unfolding of `NoriFiltration.IsExhaustiveAt`. -/
theorem isExhaustiveAt_def (r : ℕ) : F.IsExhaustiveAt clX r = (clX.ker ≤ F.step r) := by rfl
/-- Equivalence characterization of `NoriFiltration.IsExhaustiveAt`. -/
@[simp, grind =]
theorem isExhaustiveAt_iff (r : ℕ) : F.IsExhaustiveAt clX r ↔ clX.ker ≤ F.step r := Iff.rfl

/-- **Eventual Nori filtration exhaustiveness** (open Bloch–Beilinson / Nori exhaustiveness
hypothesis, formulated strictly as a (under standard Lean axioms) `Prop` predicate). -/
def IsEventuallyExhaustive : Prop := ∃ r : ℕ, F.IsExhaustiveAt clX r
/-- Definitional unfolding of `NoriFiltration.IsEventuallyExhaustive`. -/
theorem isEventuallyExhaustive_def :
    F.IsEventuallyExhaustive clX = ∃ r : ℕ, F.IsExhaustiveAt clX r := by rfl
/-- Equivalence characterization of `NoriFiltration.IsEventuallyExhaustive`. -/
@[grind =]
theorem isEventuallyExhaustive_iff :
    F.IsEventuallyExhaustive clX ↔ ∃ r : ℕ, F.IsExhaustiveAt clX r := Iff.rfl

/-- Exhaustiveness at level `r₁` persists to every higher level `r₂ ≥ r₁`. -/
theorem IsExhaustiveAt.mono {r₁ r₂ : ℕ} (h : F.IsExhaustiveAt clX r₁) (hr : r₁ ≤ r₂) :
    F.IsExhaustiveAt clX r₂ := h.trans (F.mono hr)
/-- `F` is exhaustive at level `r` iff `F.HomQuotient clX r` is subsingleton. -/
theorem isExhaustiveAt_iff_subsingleton_homQuotient (r : ℕ) :
    F.IsExhaustiveAt clX r ↔ Subsingleton (F.HomQuotient clX r) := by
  refine ⟨fun h ↦ subsingleton_of_forall_eq 0 fun q ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := F.homQuotientMk_surjective clX r q
    exact (F.homQuotientMk_eq_zero_iff clX r x).mpr (h x.2)
  · exact (F.homQuotientMk_eq_zero_iff clX r ⟨x, hx⟩).mp (Subsingleton.elim _ 0)
/-- At level `0`, exhaustiveness is equivalent to triviality of `GriffithsGroup`. -/
theorem isExhaustiveAt_zero_iff_subsingleton_griffithsGroup :
    F.IsExhaustiveAt clX 0 ↔ Subsingleton (GriffithsGroup clX algEquiv) := by
  rw [F.isExhaustiveAt_iff_subsingleton_homQuotient clX 0]
  exact ⟨fun _ ↦ (F.griffithsEquivHomQuotientZero clX).injective.subsingleton,
    fun _ ↦ (F.griffithsEquivHomQuotientZero clX).symm.injective.subsingleton⟩
/-- Under `F.IsExhaustiveAt clX r`, every homologically trivial cycle vanishes in `HomQuotient`. -/
theorem IsExhaustiveAt.homQuotientMk_eq_zero {r : ℕ} (h : F.IsExhaustiveAt clX r) (x : clX.ker) :
    F.homQuotientMk clX r x = 0 := (F.homQuotientMk_eq_zero_iff clX r x).mpr (h x.2)
/-- Under `F.IsEventuallyExhaustive clX`, some finite step has subsingleton `HomQuotient`. -/
theorem IsEventuallyExhaustive.exists_subsingleton_homQuotient (h : F.IsEventuallyExhaustive clX) :
    ∃ r : ℕ, Subsingleton (F.HomQuotient clX r) :=
  let ⟨r, hr⟩ := h; ⟨r, (F.isExhaustiveAt_iff_subsingleton_homQuotient clX r).mp hr⟩
/-- Any element of infinite additive order in `F.HomQuotient clX r` refutes `IsExhaustiveAt`. -/
theorem not_isExhaustiveAt_of_not_isOfFinAddOrder {r : ℕ} {x : clX.ker}
    (hinf : ¬ IsOfFinAddOrder (F.homQuotientMk clX r x)) : ¬ F.IsExhaustiveAt clX r := fun hexh ↦
  hinf <| (hexh.homQuotientMk_eq_zero F clX x).symm ▸
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, smul_zero 1⟩

end Exhaustiveness
end TauCeti.AlgebraicGeometry.Chow.NoriFiltration

/-! ### 2. Nori–Green Connectivity Theorem and Corollaries -/

namespace AlgebraicGeometry

section NoriGreenConnectivity

/-- **Nori–Green Connectivity Theorem for Universal Complete Intersections in `ℙ^N_ℂ`**
(Nori 1993, *Invent. Math.* 111, Theorem 4; Green 1994; Voisin 2003, *Hodge Theory and Complex
Algebraic Geometry II*, Theorem 7.18).

For `1 ≤ h ≤ N`, there exists `d₀ ≥ 1` such that for every multidegree `d : Fin h → ℕ` with
`∀ j, d₀ ≤ d j`, over `S = smoothCompleteIntersectionLocus N d`,
`H^k(S × (ℙ^N_ℂ)^{an}, Y_S; ℚ)` vanishes for every `k ≤ 2 * (N - h)`. -/
theorem nori_green_connectivity (N h : ℕ) (hh : 1 ≤ h) (hN : h ≤ N) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ∀ (d : Fin h → ℕ), (∀ j : Fin h, d₀ ≤ d j) →
        ∀ k : ℕ, k ≤ 2 * (N - h) →
          Subsingleton (universalCIRelCohomology N d (smoothCompleteIntersectionLocus N d) k) :=
  PaperLib.AlgebraicGeometry.nori_green_connectivity_proof N h hh hN

/-- **Nori–Green injectivity**: `H^k(S × (ℙ^N)^{an}; ℚ) → H^k(Y_S; ℚ)` is injective for
`k ≤ 2 * (N - h)`. -/
theorem nori_green_restriction_injective (N h : ℕ) (hh : 1 ≤ h) (hN : h ≤ N) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ∀ (d : Fin h → ℕ), (∀ j : Fin h, d₀ ≤ d j) → ∀ k : ℕ, k ≤ 2 * (N - h) →
        Function.Injective
          (universalCIRestrictionMap N d (smoothCompleteIntersectionLocus N d) k) := by
  obtain ⟨d₀, hd₀, hc⟩ := nori_green_connectivity N h hh hN
  refine ⟨d₀, hd₀, fun d hd k hk ↦ ?_⟩
  have := hc d hd k hk
  exact (ModuleCat.mono_iff_injective _).mp <|
    ((universalCIPair N d (smoothCompleteIntersectionLocus N d)).singularCohomology_exact_space
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k).mono_g
      ((ModuleCat.isZero_of_subsingleton _).eq_of_src _ _)

/-- **Nori–Green bijectivity**: `H^k(S × (ℙ^N)^{an}; ℚ) → H^k(Y_S; ℚ)` is bijective for
`k < 2 * (N - h)`. -/
theorem nori_green_restriction_bijective (N h : ℕ) (hh : 1 ≤ h) (hN : h ≤ N) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ∀ (d : Fin h → ℕ), (∀ j : Fin h, d₀ ≤ d j) → ∀ k : ℕ, k < 2 * (N - h) →
        Function.Bijective
          (universalCIRestrictionMap N d (smoothCompleteIntersectionLocus N d) k) := by
  obtain ⟨d₀, hd₀, hc⟩ := nori_green_connectivity N h hh hN
  refine ⟨d₀, hd₀, fun d hd k hk ↦ ?_⟩
  let P := universalCIPair N d (smoothCompleteIntersectionLocus N d)
  have hz₀ := have := hc d hd k hk.le; ModuleCat.isZero_of_subsingleton
    (universalCIRelCohomology N d (smoothCompleteIntersectionLocus N d) k)
  have hz₁ := have := hc d hd (k + 1) hk; ModuleCat.isZero_of_subsingleton
    (universalCIRelCohomology N d (smoothCompleteIntersectionLocus N d) (k + 1))
  exact ⟨(ModuleCat.mono_iff_injective _).mp <| (P.singularCohomology_exact_space
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k).mono_g (hz₀.eq_of_src _ _),
    (ModuleCat.epi_iff_surjective _).mp <| (P.singularCohomology_exact_subspace
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k (k + 1) rfl).epi_f (hz₁.eq_of_tgt _ _)⟩

/-- Categorical `IsIso` formulation of `nori_green_restriction_bijective` for
`k < 2 * (N - h)`. -/
theorem nori_green_restriction_isIso (N h : ℕ) (hh : 1 ≤ h) (hN : h ≤ N) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ∀ (d : Fin h → ℕ), (∀ j : Fin h, d₀ ≤ d j) → ∀ k : ℕ, k < 2 * (N - h) →
        IsIso (universalCIRestrictionMap N d (smoothCompleteIntersectionLocus N d) k) := by
  obtain ⟨d₀, hd₀, hbij⟩ := nori_green_restriction_bijective N h hh hN
  refine ⟨d₀, hd₀, fun d hd k hk ↦ ?_⟩
  have : Mono (universalCIRestrictionMap N d (smoothCompleteIntersectionLocus N d) k) :=
    (ModuleCat.mono_iff_injective _).mpr (hbij d hd k hk).1
  have : Epi (universalCIRestrictionMap N d (smoothCompleteIntersectionLocus N d) k) :=
    (ModuleCat.epi_iff_surjective _).mpr (hbij d hd k hk).2
  exact isIso_of_mono_of_epi _

/-- **Hypersurface (`h = 1`) specialization** of `nori_green_connectivity`. -/
theorem nori_green_connectivity_hypersurface (N : ℕ) (hN : 1 ≤ N) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∀ k : ℕ, k ≤ 2 * (N - 1) →
      Subsingleton (universalCIRelCohomology N (fun _ : Fin 1 ↦ d)
        (smoothCompleteIntersectionLocus N (fun _ : Fin 1 ↦ d)) k) :=
  let ⟨d₀, hd₀, hc⟩ := nori_green_connectivity N 1 le_rfl hN
  ⟨d₀, hd₀, fun d hd k hk ↦ hc (fun _ ↦ d) (fun _ ↦ hd) k hk⟩

/-- **Elementwise vanishing** corollary of `nori_green_connectivity`. -/
theorem nori_green_connectivity_eq_zero (N h : ℕ) (hh : 1 ≤ h) (hN : h ≤ N) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ∀ (d : Fin h → ℕ), (∀ j : Fin h, d₀ ≤ d j) → ∀ k : ℕ, k ≤ 2 * (N - h) →
        ∀ x : universalCIRelCohomology N d (smoothCompleteIntersectionLocus N d) k, x = 0 :=
  let ⟨d₀, hd₀, hc⟩ := nori_green_connectivity N h hh hN
  ⟨d₀, hd₀, fun d hd k hk x ↦ have := hc d hd k hk; Subsingleton.elim x 0⟩

/-- **Rational rank vanishing** corollary of `nori_green_connectivity`: `finrank ℚ H^k = 0`. -/
theorem nori_green_connectivity_finrank_eq_zero (N h : ℕ) (hh : 1 ≤ h) (hN : h ≤ N) :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧
      ∀ (d : Fin h → ℕ), (∀ j : Fin h, d₀ ≤ d j) → ∀ k : ℕ, k ≤ 2 * (N - h) →
        Module.finrank ℚ
          (universalCIRelCohomology N d (smoothCompleteIntersectionLocus N d) k) = 0 :=
  let ⟨d₀, hd₀, hc⟩ := nori_green_connectivity N h hh hN
  ⟨d₀, hd₀, fun d hd k hk ↦ have := hc d hd k hk; Module.finrank_zero_of_subsingleton⟩

end NoriGreenConnectivity

/-! ### 4. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section StandardAxiomsWitnesses

/-- **Base Case (under standard Lean axioms) 1 for `nori_green_connectivity`**: in degree `k = 0`,
for any
path-connected `S ⊆ HomogTupleSpace N d` with nonempty `universalCIIncidence N d S`,
`H^0(S × (ℙ^N_ℂ)^{an}, Y_S; ℚ)` is subsingleton. -/
theorem subsingleton_universalCIRelCohomology_zero (N : ℕ) {h : ℕ} (d : Fin h → ℕ)
    (S : Set (HomogTupleSpace N d)) [PathConnectedSpace S]
    [Nonempty (universalCIIncidence N d S)] :
    Subsingleton (universalCIRelCohomology N d S 0) := by
  let P := universalCIPair N d S
  have : PathConnectedSpace P.fst :=
    inferInstanceAs (PathConnectedSpace (S × (projectiveSpace ℂ N).Analytification ℂ))
  have : Nonempty P.snd := inferInstanceAs (Nonempty (universalCIIncidence N d S))
  have hH0 := TopPair.isZero_singularHomology_zero P (ModuleCat.of ℚ ℚ)
  exact ModuleCat.subsingleton_of_isZero <|
    P.isZero_singularCohomology_of_isZero_singularHomology (ModuleCat.of ℚ ℚ)
      (ModuleCat.of ℚ ℚ) 0 (fun j hj ↦ by rw [Nat.le_zero.mp hj]; exact hH0)

private noncomputable def singularCohomologyIsoOfHomeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (k : ℕ) :
    ratSingularCohomology (TopCat.of Y) k ≅ ratSingularCohomology (TopCat.of X) k :=
  (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k).mapIso
    (TopCat.isoOfHomeo e).op

private theorem nontrivial_universalCIRelCohomology_of_isIso_pi {N h i : ℕ} (hi : i ≤ N)
    {d : Fin h → ℕ} {S : Set (HomogTupleSpace N d)} [Unique S]
    [IsIso ((universalCIPair N d S).singularCohomologyπ (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ) (2 * i))] :
    ¬ Subsingleton (universalCIRelCohomology N d S (2 * i)) := by
  let P := universalCIPair N d S
  let e1 := singularCohomologyIsoOfHomeomorph
    (complexProjectiveSpaceAnalytificationHomeomorph N) (2 * i)
  let e2 := TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf (n := N) ℚ
    (ModuleCat.of ℚ ℚ) hi
  have : Nontrivial (analRatCohomology (projectiveSpace ℂ N) (2 * i)) :=
    (e1.symm.toLinearEquiv.trans e2).symm.injective.nontrivial
  let eComp := (asIso (P.singularCohomologyπ (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * i))) ≪≫
    (singularCohomologyIsoOfHomeomorph
      (Homeomorph.uniqueProd S ((projectiveSpace ℂ N).Analytification ℂ)) (2 * i)).symm
  have : Nontrivial (universalCIRelCohomology N d S (2 * i)) :=
    eComp.toLinearEquiv.symm.injective.nontrivial
  exact not_subsingleton _

/-- The degree-`1` linear coordinate form `Z₀` in `HomogTupleSpace 1 (fun _ : Fin 1 ↦ 1)`. -/
noncomputable def projLineLinearForm : HomogTupleSpace 1 (fun _ : Fin 1 ↦ 1) :=
  fun _ ↦ ⟨MvPolynomial.X 0, MvPolynomial.isHomogeneous_X ℂ 0⟩

@[instance_reducible]
private noncomputable def uniqueProjLineLinearFormAnalytification :
    Unique ((homogTupleSubscheme projLineLinearForm).Analytification ℂ) := by
  let I := homogTupleIdeal projLineLinearForm
  have hX0 : MvPolynomial.X (0 : Fin 2) ∈ I.toIdeal := by
    rw [homogTupleIdeal_toIdeal]; exact Ideal.subset_span ⟨0, rfl⟩
  have hker : I.toIdeal.map (TauCeti.dehomogenize (1 : Fin 2)) ≤
      RingHom.ker (MvPolynomial.aeval (R := ℂ) (0 : Fin 1 → ℂ)).toRingHom := by
    rw [Ideal.map_le_iff_le_comap, homogTupleIdeal_toIdeal, Ideal.span_le]
    rintro _ ⟨_, rfl⟩; change MvPolynomial.aeval (R := ℂ) (0 : Fin 1 → ℂ)
      (TauCeti.dehomogenize (1 : Fin 2) (MvPolynomial.X 0)) = 0
    rw [TauCeti.aeval_dehomogenize, MvPolynomial.aeval_X]; rfl
  let φ : HomogeneousLocalization.Away I.quotientGrading
      (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X 1)) →ₐ[ℂ] ℂ :=
    (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (R := ℂ) (0 : Fin 1 → ℂ))
      fun _ hq ↦ RingHom.mem_ker.mp (hker hq)).comp (I.awayEquivDehomogenize 1).toAlgHom
  let j1 := Proj.awayι I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X 1))
    (I.mk_X_mem_quotientGrading 1) Nat.one_pos
  have : Scheme.Hom.IsOver j1 (Spec (.of ℂ)) := ⟨by
    change j1 ≫ Proj.toSpecCoeff I.quotientGrading = _
    rw [Proj.awayι_toSpecCoeff, specOverSpec_over]⟩
  let p0 : (Proj I.quotientGrading).Analytification ℂ :=
    j1.analytificationMap (Spec.analytificationEquivAlgHom.symm φ)
  have hU1 : Proj.basicOpen I.quotientGrading
      (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (1 : Fin 2))) = ⊤ := by
    refine top_unique ?_; rw [← I.iSup_basicOpen_eq_top]; refine iSup_le fun i ↦ ?_; fin_cases i
    · change Proj.basicOpen I.quotientGrading
          (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (0 : Fin 2))) ≤ _
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hX0, Proj.basicOpen_zero]; exact bot_le
    · exact le_rfl
  have hj1_surj : Function.Surjective j1 := fun x ↦ by
    have hx : x ∈ Proj.basicOpen I.quotientGrading
        (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (1 : Fin 2))) := hU1.symm ▸ trivial
    rwa [← Proj.opensRange_awayι I.quotientGrading
      (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X 1))
      (I.mk_X_mem_quotientGrading 1) Nat.one_pos] at hx
  have hsub : Subsingleton ((Proj I.quotientGrading).Analytification ℂ) := ⟨fun p q ↦ by
    have hlift (r : (Proj I.quotientGrading).Analytification ℂ) :
        ∃ a : (Spec (.of (HomogeneousLocalization.Away I.quotientGrading
          (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X 1))))).Analytification ℂ,
          j1.analytificationMap a = r := by
      have hr : Set.range r.hom ⊆ Set.range j1 := fun _ ⟨_, hy⟩ ↦ hy ▸ hj1_surj _
      let g : Spec (.of ℂ) ⟶ _ := IsOpenImmersion.lift j1 r.hom hr
      have hfac := IsOpenImmersion.lift_fac j1 r.hom hr
      exact ⟨Scheme.Analytification.mk g (by
        rw [← comp_over j1 (Spec (.of ℂ)), ← Category.assoc, hfac, r.over]),
        Scheme.Analytification.ext hfac⟩
    obtain ⟨ap, rfl⟩ := hlift p; obtain ⟨aq, rfl⟩ := hlift q
    congr 1; apply Spec.analytificationEquivAlgHom.injective; apply AlgHom.ext; intro x
    let e := I.awayEquivDehomogenize (1 : Fin 2); rw [← e.symm_apply_apply x]
    obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (e x); rw [← hP]; clear hP x
    induction P using MvPolynomial.induction_on with
    | C c => rw [show e.symm (Ideal.Quotient.mk _ (MvPolynomial.C c)) = algebraMap ℂ _ c from
        e.symm.commutes c, AlgHom.commutes, AlgHom.commutes]
    | add _ _ hf hg => simp only [map_add, hf, hg]
    | mul_X _ i _ =>
      have hi : i = 0 := Subsingleton.elim i 0; subst hi
      have hX_zero : Ideal.Quotient.mk (I.toIdeal.map (TauCeti.dehomogenize (1 : Fin 2)))
          (MvPolynomial.X (R := ℂ) (0 : Fin 1)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, ← show TauCeti.dehomogenize (R := ℂ) (1 : Fin 2)
          (MvPolynomial.X 0) = MvPolynomial.X 0 from by rw [TauCeti.dehomogenize_X]; rfl]
        exact Ideal.mem_map_of_mem _ hX0
      simp only [map_mul, hX_zero, mul_zero, map_zero]⟩
  exact ⟨⟨p0⟩, fun _ ↦ hsub.elim _ _⟩

@[instance_reducible]
private noncomputable def uniqueUniversalCIIncidenceProjLineLinearForm :
    Unique (universalCIIncidence 1 (fun _ : Fin 1 ↦ 1) {projLineLinearForm}) := by
  let _ := uniqueProjLineLinearFormAnalytification
  refine ⟨⟨(⟨projLineLinearForm, rfl⟩,
    (homogTupleSubschemeι projLineLinearForm).analytificationMap (K := ℂ) default),
    (mem_universalCIIncidence_iff ..).2
      ((mem_projectiveZeroLocus_iff ..).2 ⟨default, rfl⟩)⟩, ?_⟩
  rintro ⟨⟨⟨F, hF⟩, p⟩, hp⟩; subst hF
  obtain ⟨q, hq⟩ := (mem_projectiveZeroLocus_iff ..).1 ((mem_universalCIIncidence_iff ..).1 hp)
  apply Subtype.ext
  exact Prod.ext rfl (hq.symm.trans (congrArg _ (Subsingleton.elim q default)))

/-- **Base Case (under standard Lean axioms) 2 for `nori_green_connectivity`**: for `N = 1`, `h =
  1`,
degree `1`,
and `projLineLinearForm` (`Z₀`), both `H^0` and `H^1` of the incidence pair vanish. -/
theorem subsingleton_universalCIRelCohomology_projLine_linear_zero_and_one :
    Subsingleton (universalCIRelCohomology 1 (fun _ : Fin 1 ↦ 1) {projLineLinearForm} 0) ∧
    Subsingleton (universalCIRelCohomology 1 (fun _ : Fin 1 ↦ 1) {projLineLinearForm} 1) := by
  let S : Set (HomogTupleSpace 1 (fun _ : Fin 1 ↦ 1)) := {projLineLinearForm}
  let _ : Unique S := Set.uniqueSingleton projLineLinearForm
  let _ : Unique (universalCIIncidence 1 (fun _ : Fin 1 ↦ 1) S) :=
    uniqueUniversalCIIncidenceProjLineLinearForm
  refine ⟨subsingleton_universalCIRelCohomology_zero 1 (fun _ : Fin 1 ↦ 1) S, ?_⟩
  let P := universalCIPair 1 (fun _ : Fin 1 ↦ 1) S
  have : Unique P.snd := uniqueUniversalCIIncidenceProjLineLinearForm
  have hH1 : IsZero (ratSingularCohomology P.fst 1) :=
    ((TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd (n := 1)
      (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) odd_one).of_iso (singularCohomologyIsoOfHomeomorph
        (complexProjectiveSpaceAnalytificationHomeomorph 1) 1).symm).of_iso
      (singularCohomologyIsoOfHomeomorph
        (Homeomorph.uniqueProd S ((projectiveSpace ℂ 1).Analytification ℂ)) 1).symm
  let r : P.fst ⟶ P.snd := TopCat.ofHom ⟨fun _ ↦ default, continuous_const⟩
  have hepi0 : Epi (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) P.map 0) :=
    SplitEpi.epi ⟨TopCat.singularCohomologyMap r 0, by
      rw [← TopCat.singularCohomologyMap_comp,
        show P.map ≫ r = 𝟙 P.snd from TopCat.ext fun _ ↦ Subsingleton.elim _ _,
        TopCat.singularCohomologyMap_id]⟩
  have : Mono (P.singularCohomologyπ (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 1) :=
    (P.singularCohomology_exact_relative (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 0 1 rfl).mono_g
      ((P.singularCohomology_exact_subspace (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 0 1 rfl).epi_f_iff.mp hepi0)
  have hπ0 : P.singularCohomologyπ (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 1 = 0 :=
    hH1.eq_of_tgt _ _
  have h0 : IsZero (universalCIRelCohomology 1 (fun _ : Fin 1 ↦ 1) S 1) := by
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_mono (P.singularCohomologyπ (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 1)).mp
      (by rw [Category.id_comp, zero_comp, hπ0])
  exact ModuleCat.subsingleton_of_isZero h0

/-- **Sharpness (under standard Lean axioms) Counterexample 1 for `nori_green_connectivity`**: at
  the
boundary
`k = 2 = 2 * (N - h) + 2` (`N = 1`, `h = 1`), `H^2({Z₀} × (ℙ¹)^{an}, Y_{Z₀}; ℚ) ≅ ℚ` is
nontrivial. -/
theorem not_subsingleton_universalCIRelCohomology_projLine_linear_two :
    ¬ Subsingleton (universalCIRelCohomology 1 (fun _ : Fin 1 ↦ 1) {projLineLinearForm} 2) := by
  let S : Set (HomogTupleSpace 1 (fun _ : Fin 1 ↦ 1)) := {projLineLinearForm}
  let _ : Unique S := Set.uniqueSingleton projLineLinearForm
  let P := universalCIPair 1 (fun _ : Fin 1 ↦ 1) S
  have : Unique P.snd := uniqueUniversalCIIncidenceProjLineLinearForm
  have h1 : IsZero (ratSingularCohomology P.snd 1) := TauCeti.isZero_singularCohomology_point
    (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) P.snd Nat.one_ne_zero
  have h2 : IsZero (ratSingularCohomology P.snd 2) := TauCeti.isZero_singularCohomology_point
    (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) P.snd (by decide)
  have : Mono (P.singularCohomologyπ (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) :=
    (P.singularCohomology_exact_relative (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 1 2 rfl).mono_g
      (h1.eq_of_src _ _)
  have : Epi (P.singularCohomologyπ (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) :=
    (P.singularCohomology_exact_space (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2).epi_f
      (h2.eq_of_tgt _ _)
  have : IsIso (P.singularCohomologyπ (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) :=
    isIso_of_mono_of_epi _
  exact nontrivial_universalCIRelCohomology_of_isIso_pi (N := 1) (i := 1) le_rfl

/-- Constant degree-`0` tuple `(1, …, 1)` in `HomogTupleSpace N (fun _ : Fin h ↦ 0)`. -/
noncomputable def unitDegZeroTuple (N h : ℕ) : HomogTupleSpace N (fun _ : Fin h ↦ 0) :=
  fun _ ↦ ⟨1, MvPolynomial.isHomogeneous_one (Fin (N + 1)) ℂ⟩

/-- **Sharpness (under standard Lean axioms) Counterexample 2 for `nori_green_connectivity`**:
necessity of `1 ≤ d₀`.
In degree `0` (`h ≥ 1`), `unitDegZeroTuple N h` has empty zero locus in `ℙ^N_ℂ`, so
`H^0({1} × (ℙ^N_ℂ)^{an}, ∅; ℚ) ≅ ℚ` is nontrivial. -/
theorem not_subsingleton_universalCIRelCohomology_deg_zero (N h : ℕ) (hh : 1 ≤ h) :
    ¬ Subsingleton (universalCIRelCohomology N (fun _ : Fin h ↦ 0) {unitDegZeroTuple N h} 0) := by
  let S : Set (HomogTupleSpace N (fun _ : Fin h ↦ 0)) := {unitDegZeroTuple N h}
  let _ : Unique S := Set.uniqueSingleton (unitDegZeroTuple N h)
  have : IsEmpty (universalCIPair N (fun _ : Fin h ↦ 0) S).snd := by
    refine ⟨fun ⟨⟨⟨F, hF⟩, _⟩, hp⟩ ↦ ?_⟩; subst hF
    obtain ⟨q, _⟩ := (mem_projectiveZeroLocus_iff ..).1 ((mem_universalCIIncidence_iff ..).1 hp)
    let I := homogTupleIdeal (unitDegZeroTuple N h)
    have h1 : (1 : MvPolynomial (Fin (N + 1)) ℂ) ∈ I.toIdeal := by
      rw [homogTupleIdeal_toIdeal]; exact Ideal.subset_span ⟨⟨0, hh⟩, rfl⟩
    have := Ideal.Quotient.subsingleton_iff.mpr (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    let x : Proj I.quotientGrading := q.hom (Classical.arbitrary (Spec (.of ℂ)))
    exact x.isPrime.ne_top <| Ideal.eq_top_of_isUnit_mem _
      (by rw [Subsingleton.elim (1 : MvPolynomial (Fin (N + 1)) ℂ ⧸ I.toIdeal) 0]
          exact x.asHomogeneousIdeal.toIdeal.zero_mem) isUnit_one
  exact nontrivial_universalCIRelCohomology_of_isIso_pi (N := N) (i := 0) (Nat.zero_le N)

/-- **standard Lean axioms Chow-obstruction witness**: on `Spec (.of ℂ)`, `unitPointChowClass
ℂ` avoids every
step of `const (Spec (.of ℂ)) 0 ⊥`, has infinite additive order in `HomQuotient` and
`GriffithsGroup`, and refutes `IsExhaustiveAt`. -/
theorem nori_cycle_obstruction_specComplex (r : ℕ) :
    let clX : ChowGroup (Spec (.of ℂ)) 0 →+ ℤ := 0
    let F := NoriFiltration.const (Spec (.of ℂ)) 0 ⊥
    let hhom : unitPointChowClass ℂ ∈ clX.ker := AddMonoidHom.mem_ker.mpr rfl
    (∀ c : ℤ, c ≠ 0 → c • unitPointChowClass ℂ ∉ F.step r) ∧
      ¬ IsOfFinAddOrder (F.homQuotientMk clX r ⟨unitPointChowClass ℂ, hhom⟩) ∧
      ¬ IsOfFinAddOrder (griffithsMk clX ⊥ ⟨unitPointChowClass ℂ, hhom⟩) ∧
      ¬ F.IsExhaustiveAt clX r := by
  intro clX F hhom
  let deg := (ChowGroup.equivIntOfUnique (Spec (.of ℂ))).toAddMonoidHom
  have hex : Function.Exact (0 : PUnit.{1} →+ ℤ) (AddMonoidHom.id ℤ) := fun _ ↦ by simp [eq_comm]
  have hker : F.step r ≤ deg.ker := (NoriFiltration.const_step _ _ _ r).trans_le bot_le
  have hcl : deg (unitPointChowClass ℂ) ≠ 0 := by
    change ChowGroup.equivIntOfUnique (Spec (.of ℂ)) (unitPointChowClass ℂ) ≠ 0; simp
  have hinf := not_isOfFinAddOrder_homQuotientMk F deg (AddMonoidHom.id _) clX hex deg hker rfl
    hcl hhom
  exact ⟨fun c hc ↦ zsmul_notMem_step_of_subsingleton_rel F deg (AddMonoidHom.id _) hex deg hker
      rfl hcl hc, hinf,
    not_isOfFinAddOrder_griffithsMk F deg (AddMonoidHom.id _) clX hex deg hker rfl hcl hhom,
    NoriFiltration.not_isExhaustiveAt_of_not_isOfFinAddOrder F clX hinf⟩

/-- **standard Lean axioms Baire-density witness on `HomogTupleSpace`**: on any nonempty open
`S ⊆ HomogTupleSpace N d`, any countable union of closed subsets with empty interior has a dense
and nonempty complement in `S`. -/
theorem nori_baire_dense_compl_homogTupleSpace {N h : ℕ} {d : Fin h → ℕ}
    {S : Set (HomogTupleSpace N d)} (hopen : IsOpen S) (hne : S.Nonempty)
    (C : ℕ → Set S) (hCcl : ∀ ν : ℕ, IsClosed (C ν)) (hCint : ∀ ν : ℕ, interior (C ν) = ∅) :
    Dense (⋃ ν : ℕ, C ν)ᶜ ∧ (⋃ ν : ℕ, C ν)ᶜ.Nonempty := by
  have : BaireSpace S := hopen.baireSpace
  have : Nonempty S := hne.to_subtype
  have hd : Dense (⋃ ν : ℕ, C ν)ᶜ := by
    rw [Set.compl_iUnion]; exact dense_iInter_of_isOpen_nat (fun ν ↦ (hCcl ν).isOpen_compl)
      (fun ν ↦ interior_eq_empty_iff_dense_compl.mp (hCint ν))
  exact ⟨hd, hd.nonempty⟩

/-- **Under standard Lean axioms, zero-cycle sharpness witness**: for `Z = 0`, `0 ∈ F.step r` and
its classes in
`HomQuotient` and `GriffithsGroup` have finite additive order. -/
theorem zero_mem_noriFiltration_step_and_finAddOrder
    {X : Scheme.{0}} [IsLocallyNoetherian X] {d : ℤ} {HX : Type*} [AddCommGroup HX]
    (clX : ChowGroup X d →+ HX) {algEquiv : AddSubgroup (ChowGroup X d)}
    (F : NoriFiltration X d algEquiv) (r : ℕ) :
    (0 : ChowGroup X d) ∈ F.step r ∧
      IsOfFinAddOrder (F.homQuotientMk clX r ⟨0, AddSubgroup.zero_mem _⟩) ∧
      IsOfFinAddOrder (griffithsMk clX algEquiv ⟨0, AddSubgroup.zero_mem _⟩) := by
  refine ⟨(F.step r).zero_mem, ?_, ?_⟩
  · have h0 : F.homQuotientMk clX r ⟨0, AddSubgroup.zero_mem _⟩ = 0 :=
      (F.homQuotientMk_eq_zero_iff clX r ⟨0, AddSubgroup.zero_mem _⟩).mpr (F.step r).zero_mem
    exact h0 ▸ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, smul_zero 1⟩
  · have h0 : griffithsMk clX algEquiv ⟨0, AddSubgroup.zero_mem _⟩ = 0 :=
      (griffithsMk_eq_zero_iff clX algEquiv ⟨0, AddSubgroup.zero_mem _⟩).mpr algEquiv.zero_mem
    exact h0 ▸ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, smul_zero 1⟩

/-- **Under standard Lean axioms, countable-closed-cover sharpness witness**: `irratChowSubgroup`
on `Spec (.of ℚ)`
over `ℝ` admits no countable closed cover. -/
theorem not_hasCountableClosedCover_irrat_specRat :
    ¬ HasCountableClosedCover (chowSubgroupLocus (X := fun _ : ℝ ↦ Spec (.of ℚ))
      (fun _ : ℝ ↦ AddMonoidHom.id _) irratChowSubgroup (unitPointChowClass ℚ)) :=
  not_hasCountableClosedCover_irratChowSubgroupLocus (unitPointChowClass_ne_zero ℚ)

end StandardAxiomsWitnesses

end AlgebraicGeometry

end
