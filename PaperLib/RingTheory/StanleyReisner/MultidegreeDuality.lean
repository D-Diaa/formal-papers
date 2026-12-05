module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ReducedSimplicialHomology.Basic
public import PaperLib.RingTheory.StanleyReisner.KoszulBetti

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Graded Stanley–Reisner Objects and Multidegree Koszul Decomposition

Over a field `k` and a vertex type `V`, this module packages Stanley–Reisner rings, Stanley–Reisner
ideals, graph edge rings, and graph edge ideals as internally `ℤ`-graded `MvPolynomial V k`-modules
in `GradedModuleCat` (`TauCeti.mvPolynomialGrade V k`), proves that restricting `G.indepComplex` to
`S : Set V` equals `(G.induce S).indepComplex`, and develops the multidegree Koszul homology
decomposition and linear-duality correspondence with reduced simplicial homology of vertex
restrictions `K.restrict ↑W`.

## Main declarations

* `AbstractSimplicialComplex.isHomogeneous_stanleyReisnerIdeal_mvPolynomialGrade`,
  `AbstractSimplicialComplex.stanleyReisnerQuotientObj`,
  `AbstractSimplicialComplex.stanleyReisnerIdealObj`,
  `AbstractSimplicialComplex.stanleyReisnerIdeal_ne_top`.
* `SimpleGraph.restrict_indepComplex`, `SimpleGraph.isHomogeneous_edgeIdeal_mvPolynomialGrade`,
  `SimpleGraph.edgeRingObj`, `SimpleGraph.edgeIdealObj`,
  `SimpleGraph.edgeRingObjIsoStanleyReisner`, `SimpleGraph.edgeIdealObjIsoStanleyReisner`.
* `AbstractSimplicialComplex.srSubsetPred`,
  `AbstractSimplicialComplex.finrank_koszulDegreeHomology_sr_of_two_le`,
  `AbstractSimplicialComplex.finrank_koszulDegreeHomology_sr_one`,
  `AbstractSimplicialComplex.nonempty_srMultidegreeHomologyEquiv`,
  `AbstractSimplicialComplex.srSubsetPred_upward`,
  `AbstractSimplicialComplex.polyBetti_sr_neg_piece_eq_bot`.
-/

@[expose] public section

open CategoryTheory TauCeti
open scoped BigOperators DirectSum

/-! ### 1. Graded Stanley–Reisner objects and induced independence subcomplexes -/

namespace AbstractSimplicialComplex
section GradedObjects
universe u
variable (V k : Type u) [CommRing k]
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra
/-- Every Stanley–Reisner ideal `K.stanleyReisnerIdeal k` is homogeneous for
`TauCeti.mvPolynomialGrade V k`. -/
theorem isHomogeneous_stanleyReisnerIdeal_mvPolynomialGrade (K : AbstractSimplicialComplex V) :
    (K.stanleyReisnerIdeal k).IsHomogeneous (TauCeti.mvPolynomialGrade V k) := by
  rw [K.stanleyReisnerIdeal_def k]
  exact TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
    (MvPolynomial.isMonomialIdeal_stanleyReisnerIdeal k K.faceIdeal)

/-- The Stanley–Reisner face ring `MvPolynomial V k ⧸ K.stanleyReisnerIdeal k` packaged as an
internally `ℤ`-graded `MvPolynomial V k`-module in `GradedModuleCat`. -/
noncomputable abbrev stanleyReisnerQuotientObj (K : AbstractSimplicialComplex V) :
    GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k) :=
  TauCeti.quotientIdealObj V k (K.stanleyReisnerIdeal k)
    (K.isHomogeneous_stanleyReisnerIdeal_mvPolynomialGrade V k)

/-- Definitional equation for `AbstractSimplicialComplex.stanleyReisnerQuotientObj`. -/
theorem stanleyReisnerQuotientObj_def (K : AbstractSimplicialComplex V) :
    K.stanleyReisnerQuotientObj V k =
      TauCeti.quotientIdealObj V k (K.stanleyReisnerIdeal k)
        (K.isHomogeneous_stanleyReisnerIdeal_mvPolynomialGrade V k) := rfl

/-- The Stanley–Reisner ideal `K.stanleyReisnerIdeal k` packaged as an internally `ℤ`-graded
`MvPolynomial V k`-module in `GradedModuleCat`. -/
noncomputable abbrev stanleyReisnerIdealObj (K : AbstractSimplicialComplex V) :
    GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k) :=
  TauCeti.ofIdealObj V k (K.stanleyReisnerIdeal k)
    (K.isHomogeneous_stanleyReisnerIdeal_mvPolynomialGrade V k)

/-- Definitional equation for `AbstractSimplicialComplex.stanleyReisnerIdealObj`. -/
theorem stanleyReisnerIdealObj_def (K : AbstractSimplicialComplex V) :
    K.stanleyReisnerIdealObj V k =
      TauCeti.ofIdealObj V k (K.stanleyReisnerIdeal k)
        (K.isHomogeneous_stanleyReisnerIdeal_mvPolynomialGrade V k) := rfl

/-- For any nontrivial ring `k`, `K.stanleyReisnerIdeal k` is a proper ideal (`≠ ⊤`). -/
theorem stanleyReisnerIdeal_ne_top [Nontrivial k] (K : AbstractSimplicialComplex V) :
    K.stanleyReisnerIdeal k ≠ ⊤ := by
  classical
  intro htop
  have h1 : (1 : MvPolynomial V k) ∈ MvPolynomial.stanleyReisnerIdeal k K.faceIdeal := by
    rw [← K.stanleyReisnerIdeal_def k, htop]; exact Submodule.mem_top
  have h0mem : (0 : V →₀ ℕ) ∈ (1 : MvPolynomial V k).support := by
    rw [MvPolynomial.one_def, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp
  exact (MvPolynomial.mem_stanleyReisnerIdeal_iff k).mp h1 0 h0mem
    (by rw [Finsupp.support_zero, Finset.coe_empty]; exact K.empty_mem_faceIdeal)
end GradedObjects
end AbstractSimplicialComplex
namespace SimpleGraph
section GradedObjects
universe u
/-- Restricting the independence simplicial complex `G.indepComplex` to a vertex subset `S ⊆ V`
coincides with the independence complex of the induced subgraph `G.induce S`. -/
@[simp, grind =]
theorem restrict_indepComplex {V : Type*} (G : SimpleGraph V) (S : Set V) :
    G.indepComplex.restrict S = (G.induce S).indepComplex := by
  classical
  ext σ
  change σ ∈ G.indepComplex.restrict S ↔ σ ∈ (G.induce S).indepComplex
  rw [AbstractSimplicialComplex.mem_restrict_iff, mem_indepComplex_iff, mem_indepComplex_iff]
  refine ⟨fun ⟨hne, hind⟩ ↦ ⟨Finset.image_nonempty.mp hne, fun u hu v hv hne' hadj ↦
    hind (Finset.mem_image_of_mem _ hu) (Finset.mem_image_of_mem _ hv)
      (fun h ↦ hne' (Subtype.ext h)) hadj⟩, fun ⟨hne, hind⟩ ↦ ⟨hne.image _, ?_⟩⟩
  rintro x hx y hy hne'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  exact hind hu hv (fun h ↦ hne' (congrArg Subtype.val h))
variable (V k : Type u) [CommRing k]
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra
/-- Every graph edge ideal `G.edgeIdeal k` is homogeneous for `TauCeti.mvPolynomialGrade V k`. -/
theorem isHomogeneous_edgeIdeal_mvPolynomialGrade (G : SimpleGraph V) :
    (G.edgeIdeal k).IsHomogeneous (TauCeti.mvPolynomialGrade V k) := by
  rw [G.edgeIdeal_eq_stanleyReisnerIdeal_indepComplex k]
  exact G.indepComplex.isHomogeneous_stanleyReisnerIdeal_mvPolynomialGrade V k

/-- The graph edge ring `MvPolynomial V k ⧸ G.edgeIdeal k` packaged as an internally `ℤ`-graded
`MvPolynomial V k`-module in `GradedModuleCat`. -/
noncomputable abbrev edgeRingObj (G : SimpleGraph V) :
    GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k) :=
  TauCeti.quotientIdealObj V k (G.edgeIdeal k) (G.isHomogeneous_edgeIdeal_mvPolynomialGrade V k)

/-- Definitional equation for `SimpleGraph.edgeRingObj`. -/
theorem edgeRingObj_def (G : SimpleGraph V) :
    G.edgeRingObj V k =
      TauCeti.quotientIdealObj V k (G.edgeIdeal k)
        (G.isHomogeneous_edgeIdeal_mvPolynomialGrade V k) := rfl

/-- The graph edge ideal `G.edgeIdeal k` packaged as an internally `ℤ`-graded
`MvPolynomial V k`-module in `GradedModuleCat`. -/
noncomputable abbrev edgeIdealObj (G : SimpleGraph V) :
    GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k) :=
  TauCeti.ofIdealObj V k (G.edgeIdeal k) (G.isHomogeneous_edgeIdeal_mvPolynomialGrade V k)

/-- Definitional equation for `SimpleGraph.edgeIdealObj`. -/
theorem edgeIdealObj_def (G : SimpleGraph V) :
    G.edgeIdealObj V k =
      TauCeti.ofIdealObj V k (G.edgeIdeal k)
        (G.isHomogeneous_edgeIdeal_mvPolynomialGrade V k) := rfl

/-- Canonical `GradedModuleCat` isomorphism identifying `G.edgeRingObj V k` with
`G.indepComplex.stanleyReisnerQuotientObj V k`. -/
noncomputable def edgeRingObjIsoStanleyReisner (G : SimpleGraph V) :
    G.edgeRingObj V k ≅ G.indepComplex.stanleyReisnerQuotientObj V k := by
  have heq : G.edgeIdeal k = G.indepComplex.stanleyReisnerIdeal k :=
    G.edgeIdeal_eq_stanleyReisnerIdeal_indepComplex k
  have h1 := G.isHomogeneous_edgeIdeal_mvPolynomialGrade V k
  have h2 := G.indepComplex.isHomogeneous_stanleyReisnerIdeal_mvPolynomialGrade V k
  exact
    { hom := GradedModuleCat.ofHom (Submodule.factor heq.le)
        (LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
          rw [add_zero]
          obtain ⟨a, ha, rfl⟩ := (TauCeti.mem_quotientIdealGrading_piece_iff V k h1).mp hy
          exact (TauCeti.mem_quotientIdealGrading_piece_iff V k h2).mpr ⟨a, ha, rfl⟩)
      inv := GradedModuleCat.ofHom (Submodule.factor heq.ge)
        (LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
          rw [add_zero]
          obtain ⟨a, ha, rfl⟩ := (TauCeti.mem_quotientIdealGrading_piece_iff V k h2).mp hy
          exact (TauCeti.mem_quotientIdealGrading_piece_iff V k h1).mpr ⟨a, ha, rfl⟩)
      hom_inv_id := GradedModuleCat.hom_ext <| LinearMap.ext fun y ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y; rfl
      inv_hom_id := GradedModuleCat.hom_ext <| LinearMap.ext fun y ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y; rfl }

/-- Canonical `GradedModuleCat` isomorphism identifying `G.edgeIdealObj V k` with
`G.indepComplex.stanleyReisnerIdealObj V k`. -/
noncomputable def edgeIdealObjIsoStanleyReisner (G : SimpleGraph V) :
    G.edgeIdealObj V k ≅ G.indepComplex.stanleyReisnerIdealObj V k := by
  have heq : G.edgeIdeal k = G.indepComplex.stanleyReisnerIdeal k :=
    G.edgeIdeal_eq_stanleyReisnerIdeal_indepComplex k
  have h1 := G.isHomogeneous_edgeIdeal_mvPolynomialGrade V k
  have h2 := G.indepComplex.isHomogeneous_stanleyReisnerIdeal_mvPolynomialGrade V k
  exact
    { hom := GradedModuleCat.ofHom (Submodule.inclusion heq.le)
        (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
          rw [add_zero]
          exact (GradedModuleCat.mem_ofIdeal_piece_iff h2).mpr
            ((GradedModuleCat.mem_ofIdeal_piece_iff h1).mp hx))
      inv := GradedModuleCat.ofHom (Submodule.inclusion heq.ge)
        (LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
          rw [add_zero]
          exact (GradedModuleCat.mem_ofIdeal_piece_iff h1).mpr
            ((GradedModuleCat.mem_ofIdeal_piece_iff h2).mp hx))
      hom_inv_id := GradedModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl
      inv_hom_id := GradedModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl }
end GradedObjects
end SimpleGraph

/-! ### 2. Linear-dual cohomology–homology dimension lemma and multidegree Koszul decomposition -/

namespace AbstractSimplicialComplex
section DualHomologyAndMultidegree
universe u
private theorem finrank_homology_eq_of_dual {k : Type u} [Field k]
    {C₂ C₁ C₀ D₀ D₁ D₂ : Type u} [AddCommGroup C₂] [Module k C₂]
    [AddCommGroup C₁] [Module k C₁] [FiniteDimensional k C₁]
    [AddCommGroup C₀] [Module k C₀]
    [AddCommGroup D₀] [Module k D₀] [AddCommGroup D₁] [Module k D₁] [AddCommGroup D₂] [Module k D₂]
    (d₁ : C₂ →ₗ[k] C₁) (d₀ : C₁ →ₗ[k] C₀) (hd : d₀.comp d₁ = 0)
    (f₁ : D₀ →ₗ[k] D₁) (f₂ : D₁ →ₗ[k] D₂)
    (e₀ : D₀ ≃ₗ[k] Module.Dual k C₀) (e₁ : D₁ ≃ₗ[k] Module.Dual k C₁)
    (e₂ : D₂ ≃ₗ[k] Module.Dual k C₂)
    (hf₁ : e₁.toLinearMap.comp f₁ = d₀.dualMap.comp e₀.toLinearMap)
    (hf₂ : e₂.toLinearMap.comp f₂ = d₁.dualMap.comp e₁.toLinearMap) :
    Module.finrank k (LinearMap.ker f₂ ⧸ (LinearMap.range f₁).comap (LinearMap.ker f₂).subtype) =
      Module.finrank k (LinearMap.ker d₀ ⧸ (LinearMap.range d₁).comap (LinearMap.ker d₀).subtype) :=
  by
  have hdf : f₂.comp f₁ = 0 := LinearMap.ext fun x ↦ e₂.injective <| by
    have h2 := LinearMap.congr_fun hf₂ (f₁ x); have h1 := LinearMap.congr_fun hf₁ x
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
    rw [LinearMap.comp_apply, h2, h1, ← LinearMap.comp_apply, LinearMap.dualMap_comp_dualMap, hd]
    ext y; simp
  have heqD : Module.finrank k
      (LinearMap.ker f₂ ⧸ (LinearMap.range f₁).comap (LinearMap.ker f₂).subtype) =
      Module.finrank k (LinearMap.ker d₁.dualMap ⧸
        (LinearMap.range d₀.dualMap).comap (LinearMap.ker d₁.dualMap).subtype) :=
    (MvPolynomial.homologyEquivOfChainEquiv f₁ f₂ d₀.dualMap d₁.dualMap e₀ e₁ hf₁.symm fun x ↦ by
      have h := LinearMap.congr_fun hf₂ x
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
      rw [← h]
      exact ⟨fun h0 ↦ e₂.injective (h0.trans (map_zero e₂).symm),
        fun h0 ↦ by rw [h0, map_zero]⟩).finrank_eq
  rw [heqD]
  have hd_le : LinearMap.range d₁ ≤ LinearMap.ker d₀ := LinearMap.range_le_ker_iff.mpr hd
  have hdf_le : LinearMap.range d₀.dualMap ≤ LinearMap.ker d₁.dualMap :=
    LinearMap.range_le_ker_iff.mpr (by rw [LinearMap.dualMap_comp_dualMap, hd]; ext; simp)
  have hsubC : Module.finrank k ((LinearMap.range d₁).comap (LinearMap.ker d₀).subtype) =
      Module.finrank k (LinearMap.range d₁) := by
    have hmap : (((LinearMap.range d₁).comap (LinearMap.ker d₀).subtype).map
        (LinearMap.ker d₀).subtype) = LinearMap.range d₁ :=
      Submodule.map_comap_eq_self ((Submodule.range_subtype (LinearMap.ker d₀)).symm ▸ hd_le)
    rw [← Submodule.finrank_map_subtype_eq (LinearMap.ker d₀)
      ((LinearMap.range d₁).comap (LinearMap.ker d₀).subtype), hmap]
  have hsubD : Module.finrank k
      ((LinearMap.range d₀.dualMap).comap (LinearMap.ker d₁.dualMap).subtype) =
      Module.finrank k (LinearMap.range d₀.dualMap) := by
    have hmap : (((LinearMap.range d₀.dualMap).comap (LinearMap.ker d₁.dualMap).subtype).map
        (LinearMap.ker d₁.dualMap).subtype) = LinearMap.range d₀.dualMap :=
      Submodule.map_comap_eq_self
        ((Submodule.range_subtype (LinearMap.ker d₁.dualMap)).symm ▸ hdf_le)
    rw [← Submodule.finrank_map_subtype_eq (LinearMap.ker d₁.dualMap)
      ((LinearMap.range d₀.dualMap).comap (LinearMap.ker d₁.dualMap).subtype), hmap]
  have hquotC := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range d₁).comap (LinearMap.ker d₀).subtype)
  have hquotD := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range d₀.dualMap).comap (LinearMap.ker d₁.dualMap).subtype)
  have hfr_dual := LinearMap.finrank_range_dualMap_eq_finrank_range d₀
  rw [hsubC] at hquotC
  rw [hsubD, hfr_dual] at hquotD
  have hker_ann : LinearMap.ker d₁.dualMap = (LinearMap.range d₁).dualAnnihilator :=
    LinearMap.ker_dualMap_eq_dualAnnihilator_range d₁
  have hfr_ker : Module.finrank k (LinearMap.ker d₁.dualMap) =
      Module.finrank k (LinearMap.range d₁).dualAnnihilator := by rw [hker_ann]
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range d₁)
  have hrn := LinearMap.finrank_range_add_finrank_ker d₀
  have hdualC : Module.finrank k (Module.Dual k C₁) = Module.finrank k C₁ :=
    Subspace.dual_finrank_eq
  omega

/-- Multidegree Koszul subset predicate: `s` belongs to `srSubsetPred K α` when the support of
`α - 1_s` is a face-ideal element of `K`. -/
def srSubsetPred {V : Type u} (K : AbstractSimplicialComplex V) (α : V →₀ ℕ)
    (s : Finset V) : Prop :=
  ((α - MvPolynomial.koszulMultidegreeIndicator s).support : Set V) ∈ K.faceIdeal

/-- Upward closure of `srSubsetPred K α` under subset inclusion. -/
theorem srSubsetPred_upward {V : Type u} (K : AbstractSimplicialComplex V) (α : V →₀ ℕ) :
    ∀ ⦃s t : Finset V⦄, s ⊆ t → t ⊆ α.support → srSubsetPred K α s → srSubsetPred K α t := by
  classical
  intro s t hst _ hs
  refine K.faceIdeal.lower (fun v hv ↦ ?_) hs
  have hv_mem : v ∈ (α - MvPolynomial.koszulMultidegreeIndicator t).support := Finset.mem_coe.mp hv
  rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.tsub_apply,
    MvPolynomial.koszulMultidegreeIndicator_apply]
  rw [Finsupp.mem_support_iff, Finsupp.tsub_apply,
    MvPolynomial.koszulMultidegreeIndicator_apply] at hv_mem
  by_cases hvt : v ∈ t
  · rw [ite_eq_left hvt] at hv_mem
    have : (if v ∈ s then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  · have hvs : v ∉ s := fun h ↦ hvt (hst h)
    rw [ite_eq_right hvt] at hv_mem; rw [ite_eq_right hvs]; exact hv_mem
variable {V k : Type u} [Field k]
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra
private theorem srCoord_eq_zero_of_not_mem_piece {K : AbstractSimplicialComplex V} {q : ℤ}
    {y : K.stanleyReisnerQuotientObj V k}
    (hy : y ∈ (K.stanleyReisnerQuotientObj V k).grading.piece q)
    {β : {m : V →₀ ℕ // (m.support : Set V) ∈ K.faceIdeal}} (hdeg : (β.1.degree : ℤ) ≠ q) :
    (MvPolynomial.stanleyReisnerMonomialBasis k K.faceIdeal).repr
      (Ideal.quotientEquivAlgOfEq k (K.stanleyReisnerIdeal_def k) y) β = 0 := by
  have hhom := K.isHomogeneous_stanleyReisnerIdeal_mvPolynomialGrade V k
  obtain ⟨a, ha, rfl⟩ := (TauCeti.mem_quotientIdealGrading_piece_iff V k hhom).mp hy
  have hmk : Ideal.quotientEquivAlgOfEq k (K.stanleyReisnerIdeal_def k)
      (Ideal.Quotient.mk (K.stanleyReisnerIdeal k) a) =
      MvPolynomial.stanleyReisnerMk k K.faceIdeal a := by
    rw [Ideal.quotientEquivAlgOfEq_mk, MvPolynomial.stanleyReisnerMk_def,
      Ideal.Quotient.mkₐ_eq_mk]
  rw [hmk, MvPolynomial.stanleyReisnerMonomialBasis_repr_mk_apply]
  rcases lt_or_ge q 0 with hneg | hnonneg
  · rw [TauCeti.mvPolynomialGrade_of_neg V k hneg, Submodule.mem_bot] at ha; simp [ha]
  · lift q to ℕ using hnonneg
    rw [TauCeti.mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at ha
    exact ha.coeff_eq_zero (by
      intro hw; apply hdeg
      have hw' : β.1.degree = q := by simpa [Finsupp.weight_apply] using hw
      exact congrArg Nat.cast hw')

/-- Negative graded pieces of `K.stanleyReisnerQuotientObj V k` are trivial. -/
theorem polyBetti_sr_neg_piece_eq_bot (K : AbstractSimplicialComplex V)
    {q : ℤ} (hq : q < 0) :
    (K.stanleyReisnerQuotientObj V k).grading.piece q = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro y hy
  obtain ⟨a, ha, rfl⟩ := (TauCeti.mem_quotientIdealGrading_piece_iff V k
    (K.isHomogeneous_stanleyReisnerIdeal_mvPolynomialGrade V k)).mp hy
  rw [TauCeti.mvPolynomialGrade_of_neg V k hq, Submodule.mem_bot] at ha; simp [ha]
variable [LinearOrder V]
section
variable [Fintype V]
private noncomputable def srMultidegreeChainEquiv (K : AbstractSimplicialComplex V) (m i : ℕ) :
    MvPolynomial.koszulDegreeChain (K.stanleyReisnerQuotientObj V k) (m : ℤ) i ≃ₗ[k]
      ∀ α : {α : V →₀ ℕ // α.degree = m},
        MvPolynomial.KoszulSubsetChain k α.1.support (srSubsetPred K α.1) i := by
  have : Finite {β : V →₀ ℕ // β.degree = m - i ∧ (β.support : Set V) ∈ K.faceIdeal} :=
    Finite.of_injective
      (fun β : {β : V →₀ ℕ // β.degree = m - i ∧ (β.support : Set V) ∈ K.faceIdeal} ↦
        (fun v : V ↦ (⟨β.1 v, by
          by_cases hv : v ∈ β.1.support
          · have hle : β.1 v ≤ ∑ x ∈ β.1.support, β.1 x :=
              Finset.single_le_sum (f := fun x ↦ β.1 x) (fun _ _ ↦ Nat.zero_le _) hv
            change β.1 v ≤ β.1.degree at hle; omega
          · rw [Finsupp.notMem_support_iff.mp hv]; omega⟩ : Fin (m - i + 1))))
      fun β₁ β₂ h ↦ Subtype.ext <| Finsupp.ext fun v ↦ congrArg Fin.val (congrFun h v)
  let _ : Fintype {β : V →₀ ℕ // β.degree = m - i ∧ (β.support : Set V) ∈ K.faceIdeal} :=
    Fintype.ofFinite _
  let B := MvPolynomial.stanleyReisnerMonomialBasis k K.faceIdeal
  let eAlg := Ideal.quotientEquivAlgOfEq k (K.stanleyReisnerIdeal_def k)
  have hemk : ∀ p : MvPolynomial V k,
      eAlg (Ideal.Quotient.mk (K.stanleyReisnerIdeal k) p) =
        MvPolynomial.stanleyReisnerMk k K.faceIdeal p := fun p ↦ by
    rw [Ideal.quotientEquivAlgOfEq_mk, MvPolynomial.stanleyReisnerMk_def,
      Ideal.Quotient.mkₐ_eq_mk]
  refine LinearEquiv.ofLinearMap
    { toFun := fun c α t ↦
        B.repr (eAlg (c t.1).1) ⟨α.1 - MvPolynomial.koszulMultidegreeIndicator t.1.val, t.2.2⟩
      map_add' := fun c₁ c₂ ↦ funext fun α ↦ funext fun t ↦ by
        change B.repr (eAlg ((c₁ t.1).1 + (c₂ t.1).1)) _ = _; simp
      map_smul' := fun r c ↦ funext fun α ↦ funext fun t ↦ by
        change B.repr (eAlg (r • (c t.1).1)) _ = _
        have hsmul : r • (c t.1).1 = algebraMap k _ r • (c t.1).1 := rfl
        rw [hsmul, Algebra.smul_def, map_mul, AlgEquiv.commutes, ← Algebra.smul_def, map_smul,
          Finsupp.smul_apply, smul_eq_mul]; rfl }
    { toFun := fun g t ↦ if him : i ≤ m then
          ⟨Ideal.Quotient.mk (K.stanleyReisnerIdeal k)
              (∑ β : {β : V →₀ ℕ // β.degree = m - i ∧ (β.support : Set V) ∈ K.faceIdeal},
                MvPolynomial.monomial β.1
                  (g ⟨β.1 + MvPolynomial.koszulMultidegreeIndicator t.val, by
                      rw [map_add, β.2.1, MvPolynomial.degree_koszulMultidegreeIndicator,
                        Set.powersetCard.mem_iff.mp t.prop, Nat.sub_add_cancel him]⟩
                    ⟨t, MvPolynomial.koszulMultidegreeIndicator_le_iff.mp le_add_self, by
                      rw [srSubsetPred, add_tsub_cancel_right]; exact β.2.2⟩)), by
            refine (TauCeti.mem_quotientIdealGrading_piece_iff V k
              (K.isHomogeneous_stanleyReisnerIdeal_mvPolynomialGrade V k)).mpr ⟨_, ?_, rfl⟩
            rw [show (m : ℤ) - (i : ℤ) = ((m - i : ℕ) : ℤ) by omega]
            refine Submodule.sum_mem _ fun β _ ↦ ?_
            have hdeg : (β.1.degree : ℤ) = ((m - i : ℕ) : ℤ) := congrArg Nat.cast β.2.1
            exact hdeg ▸ TauCeti.monomial_mem_mvPolynomialGrade V k β.1 _⟩ else 0
      map_add' := fun g₁ g₂ ↦ funext fun t ↦ Subtype.ext <| by
        split_ifs with him
        · change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
          rw [← map_add, ← Finset.sum_add_distrib]; congr 1
          exact Finset.sum_congr rfl fun β _ ↦ map_add (MvPolynomial.monomial β.1) _ _
        · simp
      map_smul' := fun r g ↦ funext fun t ↦ Subtype.ext <| by
        split_ifs with him
        · let mk := Ideal.Quotient.mk (K.stanleyReisnerIdeal k)
          have hq : r • mk (∑ β :
                {β : V →₀ ℕ // β.degree = m - i ∧ (β.support : Set V) ∈ K.faceIdeal},
                MvPolynomial.monomial β.1
                  (g ⟨β.1 + MvPolynomial.koszulMultidegreeIndicator t.val, by
                      rw [map_add, β.2.1, MvPolynomial.degree_koszulMultidegreeIndicator,
                        Set.powersetCard.mem_iff.mp t.prop, Nat.sub_add_cancel him]⟩
                    ⟨t, MvPolynomial.koszulMultidegreeIndicator_le_iff.mp le_add_self, by
                      rw [srSubsetPred, add_tsub_cancel_right]; exact β.2.2⟩)) =
              mk (algebraMap k (MvPolynomial V k) r * ∑ β :
                {β : V →₀ ℕ // β.degree = m - i ∧ (β.support : Set V) ∈ K.faceIdeal},
                MvPolynomial.monomial β.1
                  (g ⟨β.1 + MvPolynomial.koszulMultidegreeIndicator t.val, by
                      rw [map_add, β.2.1, MvPolynomial.degree_koszulMultidegreeIndicator,
                        Set.powersetCard.mem_iff.mp t.prop, Nat.sub_add_cancel him]⟩
                    ⟨t, MvPolynomial.koszulMultidegreeIndicator_le_iff.mp le_add_self, by
                      rw [srSubsetPred, add_tsub_cancel_right]; exact β.2.2⟩)) := by
            rw [Algebra.smul_def]
            have ha : algebraMap k (MvPolynomial V k ⧸ K.stanleyReisnerIdeal k) r =
                mk (algebraMap k (MvPolynomial V k) r) := rfl
            change algebraMap k (MvPolynomial V k ⧸ K.stanleyReisnerIdeal k) r *
                (mk _ : MvPolynomial V k ⧸ K.stanleyReisnerIdeal k) = _
            rw [ha, ← map_mul]
          change mk _ = r • mk _
          rw [hq, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [← Algebra.smul_def, MvPolynomial.smul_monomial, smul_eq_mul]; rfl
        · simp }
    (LinearMap.ext fun g ↦ funext fun α ↦ funext fun t ↦ by
      have him : i ≤ m := calc i = t.1.val.card := (Set.powersetCard.mem_iff.mp t.1.prop).symm
        _ ≤ α.1.support.card := Finset.card_le_card t.2.1
        _ = ∑ _ ∈ α.1.support, 1 := by simp
        _ ≤ ∑ v ∈ α.1.support, α.1 v :=
          Finset.sum_le_sum fun v hv ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        _ = m := α.2
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      rw [dite_eq_left him, hemk, MvPolynomial.stanleyReisnerMonomialBasis_repr_mk_apply,
        MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      have hle : MvPolynomial.koszulMultidegreeIndicator t.1.val ≤ α.1 :=
        MvPolynomial.koszulMultidegreeIndicator_le_iff.mpr t.2.1
      let β₀ : {β : V →₀ ℕ // β.degree = m - i ∧ (β.support : Set V) ∈ K.faceIdeal} :=
        ⟨α.1 - MvPolynomial.koszulMultidegreeIndicator t.1.val, ⟨by
          have hd := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
          rw [map_add, MvPolynomial.degree_koszulMultidegreeIndicator,
            Set.powersetCard.mem_iff.mp t.1.prop, α.2] at hd
          omega, t.2.2⟩⟩
      rw [Finset.sum_eq_single β₀]
      · rw [ite_eq_left rfl]
        have hdeg0 : (β₀.1 + MvPolynomial.koszulMultidegreeIndicator t.1.val).degree = m := by
          rw [map_add, β₀.2.1, MvPolynomial.degree_koszulMultidegreeIndicator,
            Set.powersetCard.mem_iff.mp t.1.prop, Nat.sub_add_cancel him]
        have hαeq : (⟨β₀.1 + MvPolynomial.koszulMultidegreeIndicator t.1.val, hdeg0⟩ :
            {α : V →₀ ℕ // α.degree = m}) = α := Subtype.ext (tsub_add_cancel_of_le hle)
        exact Eq.ndrec (motive := fun α' : {α : V →₀ ℕ // α.degree = m} ↦
          ∀ (h1 : t.1.val ⊆ α'.1.support) (h2 : srSubsetPred K α'.1 t.1.val),
            g α' ⟨t.1, h1, h2⟩ = g α t)
          (fun _ _ ↦ congrArg (g α) (Subtype.ext rfl)) hαeq.symm
          (MvPolynomial.koszulMultidegreeIndicator_le_iff.mp le_add_self)
          (by rw [srSubsetPred, add_tsub_cancel_right]; exact β₀.2.2)
      · exact fun β _ hne ↦ ite_eq_right fun h ↦ hne (Subtype.ext h)
      · exact fun h ↦ absurd (Finset.mem_univ β₀) h)
    (LinearMap.ext fun c ↦ funext fun t ↦ Subtype.ext <| eAlg.injective <| B.repr.injective <|
      Finsupp.ext fun d ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      by_cases him : i ≤ m
      · rw [dite_eq_left him, hemk, MvPolynomial.stanleyReisnerMonomialBasis_repr_mk_apply,
          MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        by_cases hd : d.1.degree = m - i
        · let d₀ : {β : V →₀ ℕ // β.degree = m - i ∧ (β.support : Set V) ∈ K.faceIdeal} :=
            ⟨d.1, hd, d.2⟩
          rw [Finset.sum_eq_single d₀]
          · simp only [d₀, ↓reduceIte]; congr 1; apply Subtype.ext
            exact add_tsub_cancel_right d.1 (MvPolynomial.koszulMultidegreeIndicator t.val)
          · exact fun β _ hne ↦ ite_eq_right fun h ↦ hne (Subtype.ext h)
          · exact fun h ↦ absurd (Finset.mem_univ d₀) h
        · rw [Finset.sum_eq_zero fun β _ ↦ ite_eq_right fun h : β.1 = d.1 ↦ hd (h ▸ β.2.1)]
          exact (srCoord_eq_zero_of_not_mem_piece (c t).2 (by omega)).symm
      · rw [dite_eq_right him, Submodule.coe_zero, map_zero, map_zero, Finsupp.zero_apply]
        exact (srCoord_eq_zero_of_not_mem_piece (c t).2 (by omega)).symm)

private theorem srMultidegreeChainEquiv_boundary (K : AbstractSimplicialComplex V) (m i : ℕ)
    (c : MvPolynomial.koszulDegreeChain (K.stanleyReisnerQuotientObj V k) (m : ℤ) (i + 1))
    (α : {α : V →₀ ℕ // α.degree = m}) :
    MvPolynomial.koszulSubsetBoundary k α.1.support (srSubsetPred_upward K α.1) i
        (srMultidegreeChainEquiv (V := V) (k := k) K m (i + 1) c α) =
      srMultidegreeChainEquiv (V := V) (k := k) K m i
        (MvPolynomial.koszulDegreeBoundary (K.stanleyReisnerQuotientObj V k) (m : ℤ) i c) α := by
  classical
  let B := MvPolynomial.stanleyReisnerMonomialBasis k K.faceIdeal
  let eAlg := Ideal.quotientEquivAlgOfEq k (K.stanleyReisnerIdeal_def k)
  funext t
  dsimp only [srMultidegreeChainEquiv, LinearEquiv.ofLinearMap, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.koszulSubsetBoundary_apply]
  let γ : {d : V →₀ ℕ // (d.support : Set V) ∈ K.faceIdeal} :=
    ⟨α.1 - MvPolynomial.koszulMultidegreeIndicator t.1.val, t.2.2⟩
  change _ = B.repr
    (eAlg (MvPolynomial.koszulDegreeBoundary (K.stanleyReisnerQuotientObj V k) (m : ℤ) i c t.1).1) γ
  rw [MvPolynomial.coe_koszulDegreeBoundary_apply, map_sum, map_sum, Finsupp.finsetSum_apply]
  have hsub : (α.1.support.filter (· ∉ t.1.val)) ⊆ Finset.univ.filter (· ∉ t.1.val) :=
    fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
  symm
  trans ∑ v ∈ (Finset.univ.filter (· ∉ t.1.val)).attach,
      if hv : v.1 ∈ α.1.support then
        MvPolynomial.koszulFinsetSign k t.1.val v.1 *
          B.repr (eAlg (c (MvPolynomial.powersetCardInsert t.1 (Finset.mem_filter.mp v.2).2)).1)
            ⟨α.1 - MvPolynomial.koszulMultidegreeIndicator (insert v.1 t.1.val),
              srSubsetPred_upward K α.1 (Finset.subset_insert v.1 t.1.val)
                (Finset.insert_subset_iff.mpr ⟨hv, t.2.1⟩) t.2.2⟩
      else 0
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hvnot : v.1 ∉ t.1.val := (Finset.mem_filter.mp v.2).2
    have hsmul_k : MvPolynomial.koszulFinsetSign k t.1.val v.1 •
        ((MvPolynomial.X v.1 : MvPolynomial V k) •
          (c (MvPolynomial.powersetCardInsert t.1 hvnot)).1) =
        algebraMap k _ (MvPolynomial.koszulFinsetSign k t.1.val v.1) •
          ((MvPolynomial.X v.1 : MvPolynomial V k) •
            (c (MvPolynomial.powersetCardInsert t.1 hvnot)).1) := rfl
    rw [hsmul_k, Algebra.smul_def, map_mul, AlgEquiv.commutes, ← Algebra.smul_def,
      map_smul, Finsupp.smul_apply, smul_eq_mul]
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (c (MvPolynomial.powersetCardInsert t.1 hvnot)).1
    have hemk : ∀ p : MvPolynomial V k,
        eAlg (Ideal.Quotient.mk (K.stanleyReisnerIdeal k) p) =
          MvPolynomial.stanleyReisnerMk k K.faceIdeal p := fun p ↦ by
      rw [Ideal.quotientEquivAlgOfEq_mk, MvPolynomial.stanleyReisnerMk_def,
        Ideal.Quotient.mkₐ_eq_mk]
    have hsmul : eAlg ((MvPolynomial.X v.1 : MvPolynomial V k) •
        (c (MvPolynomial.powersetCardInsert t.1 hvnot)).1) =
        MvPolynomial.stanleyReisnerMk k K.faceIdeal (MvPolynomial.X v.1 * f) := by
      rw [← hf]
      change eAlg (Ideal.Quotient.mk (K.stanleyReisnerIdeal k) (MvPolynomial.X v.1 * f)) = _
      exact hemk _
    rw [hsmul, MvPolynomial.stanleyReisnerMonomialBasis_repr_mk_apply, MvPolynomial.X,
      MvPolynomial.coeff_monomial_mul']
    have hγv : γ.1 v.1 = α.1 v.1 := by
      simp [γ, Finsupp.tsub_apply, MvPolynomial.koszulMultidegreeIndicator_apply, hvnot]
    have hsub_eq : γ.1 - Finsupp.single v.1 1 =
        α.1 - MvPolynomial.koszulMultidegreeIndicator (insert v.1 t.1.val) := by
      rw [MvPolynomial.koszulMultidegreeIndicator_insert hvnot, add_comm (Finsupp.single v.1 1),
        tsub_add_eq_tsub_tsub]
    by_cases hvα : v.1 ∈ α.1.support
    · have hle1 : Finsupp.single v.1 1 ≤ γ.1 :=
        Finsupp.single_le_iff.mpr (hγv ▸ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvα))
      rw [ite_eq_left hle1, dite_eq_left hvα, one_mul]; congr 1
      rw [← hf, hemk f, MvPolynomial.stanleyReisnerMonomialBasis_repr_mk_apply, hsub_eq]
    · have hnotle : ¬ Finsupp.single v.1 1 ≤ γ.1 := by
        rw [Finsupp.single_le_iff, hγv, Finsupp.notMem_support_iff.mp hvα]; omega
      rw [ite_eq_right hnotle, dite_eq_right hvα, mul_zero]
  · simp_rw [← Finset.sum_coe_sort_eq_attach]
    have hflt_eq : (∑ v : {x // x ∈ Finset.univ.filter (· ∉ t.1.val)},
          if hv : v.1 ∈ α.1.support then
            MvPolynomial.koszulFinsetSign k t.1.val v.1 *
              B.repr (eAlg (c (MvPolynomial.powersetCardInsert t.1 (Finset.mem_filter.mp v.2).2)).1)
                ⟨α.1 - MvPolynomial.koszulMultidegreeIndicator (insert v.1 t.1.val),
                  srSubsetPred_upward K α.1 (Finset.subset_insert v.1 t.1.val)
                    (Finset.insert_subset_iff.mpr ⟨hv, t.2.1⟩) t.2.2⟩
          else 0) =
        ∑ v ∈ ((Finset.univ : Finset {x // x ∈ Finset.univ.filter (· ∉ t.1.val)}).filter
            (fun v ↦ v.1 ∈ α.1.support)).attach,
          MvPolynomial.koszulFinsetSign k t.1.val v.1.1 *
            B.repr (eAlg (c (MvPolynomial.powersetCardInsert t.1 (Finset.mem_filter.mp v.1.2).2)).1)
              ⟨α.1 - MvPolynomial.koszulMultidegreeIndicator (insert v.1.1 t.1.val),
                srSubsetPred_upward K α.1 (Finset.subset_insert v.1.1 t.1.val)
                  (Finset.insert_subset_iff.mpr ⟨(Finset.mem_filter.mp v.2).2, t.2.1⟩)
                  t.2.2⟩ := by
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset {x // x ∈ Finset.univ.filter (· ∉ t.1.val)}))
        (p := fun v ↦ v.1 ∈ α.1.support)
        (fun v ↦ if hv : v.1 ∈ α.1.support then
            MvPolynomial.koszulFinsetSign k t.1.val v.1 *
              B.repr (eAlg (c (MvPolynomial.powersetCardInsert t.1 (Finset.mem_filter.mp v.2).2)).1)
                ⟨α.1 - MvPolynomial.koszulMultidegreeIndicator (insert v.1 t.1.val),
                  srSubsetPred_upward K α.1 (Finset.subset_insert v.1 t.1.val)
                    (Finset.insert_subset_iff.mpr ⟨hv, t.2.1⟩) t.2.2⟩
          else 0)
      have hzero : (∑ v ∈ (Finset.univ : Finset {x // x ∈ Finset.univ.filter (· ∉ t.1.val)}).filter
          (fun v ↦ ¬ v.1 ∈ α.1.support),
          if hv : v.1 ∈ α.1.support then
            MvPolynomial.koszulFinsetSign k t.1.val v.1 *
              B.repr (eAlg (c (MvPolynomial.powersetCardInsert t.1 (Finset.mem_filter.mp v.2).2)).1)
                ⟨α.1 - MvPolynomial.koszulMultidegreeIndicator (insert v.1 t.1.val),
                  srSubsetPred_upward K α.1 (Finset.subset_insert v.1 t.1.val)
                    (Finset.insert_subset_iff.mpr ⟨hv, t.2.1⟩) t.2.2⟩
          else 0) = 0 := Finset.sum_eq_zero fun v hv ↦ dite_eq_right (Finset.mem_filter.mp hv).2
      rw [← hsplit, hzero, add_zero, ← Finset.sum_attach
        ((Finset.univ : Finset {x // x ∈ Finset.univ.filter (· ∉ t.1.val)}).filter
          (fun v ↦ v.1 ∈ α.1.support))]
      refine Finset.sum_congr rfl fun v _ ↦ dite_eq_left (Finset.mem_filter.mp v.2).2
    refine hflt_eq.trans <| Finset.sum_bij
      (fun v _ ↦ ⟨v.1.1, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp v.2).2, (Finset.mem_filter.mp v.1.2).2⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
      (fun w _ ↦ ⟨⟨⟨w.1, hsub w.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp w.2).1⟩⟩, Finset.mem_attach _ _, rfl⟩)
      fun _ _ ↦ by congr 1

/-- Multidegree product decomposition of internal-degree Koszul homology of
`K.stanleyReisnerQuotientObj V k`. -/
theorem nonempty_srMultidegreeHomologyEquiv (K : AbstractSimplicialComplex V) (m i : ℕ) :
    Nonempty (MvPolynomial.koszulDegreeHomology (K.stanleyReisnerQuotientObj V k) (m : ℤ) i ≃ₗ[k]
      ∀ α : {α : V →₀ ℕ // α.degree = m},
        MvPolynomial.KoszulSubsetHomology k α.1.support (srSubsetPred_upward K α.1) i) :=
  ⟨MvPolynomial.homologyEquivPi
    (MvPolynomial.koszulDegreeBoundary (K.stanleyReisnerQuotientObj V k) (m : ℤ) i)
    (MvPolynomial.koszulDegreeOutBoundary (K.stanleyReisnerQuotientObj V k) (m : ℤ) i)
    (fun α : {α : V →₀ ℕ // α.degree = m} ↦
      MvPolynomial.koszulSubsetBoundary k α.1.support (srSubsetPred_upward K α.1) i)
    (fun α : {α : V →₀ ℕ // α.degree = m} ↦
      MvPolynomial.koszulSubsetOutBoundary k α.1.support (srSubsetPred_upward K α.1) i)
    (srMultidegreeChainEquiv (V := V) (k := k) K m (i + 1))
    (srMultidegreeChainEquiv (V := V) (k := k) K m i)
    (srMultidegreeChainEquiv_boundary (V := V) (k := k) K m i) fun x ↦ by
      cases i with
      | zero =>
          refine ⟨fun _ ↦ funext fun p ↦ PEmpty.elim p,
            fun _ _ ↦ funext fun p ↦ PEmpty.elim p⟩
      | succ q =>
          change (∀ α : {α : V →₀ ℕ // α.degree = m},
              MvPolynomial.koszulSubsetBoundary k α.1.support (srSubsetPred_upward K α.1) q
                (srMultidegreeChainEquiv (V := V) (k := k) K m (q + 1) x α) = 0) ↔
            MvPolynomial.koszulDegreeBoundary (K.stanleyReisnerQuotientObj V k) (m : ℤ) q x = 0
          simp_rw [srMultidegreeChainEquiv_boundary (V := V) (k := k) K m q x]
          let e := srMultidegreeChainEquiv (V := V) (k := k) K m q
          refine ⟨fun h0 ↦ e.injective ((funext h0).trans (map_zero e).symm), fun h0 α ↦ ?_⟩
          have h0' :
              e (MvPolynomial.koszulDegreeBoundary (K.stanleyReisnerQuotientObj V k) (m : ℤ) q x) =
                0 := by rw [h0, map_zero]
          exact congrFun h0' α⟩
end
private theorem subsingleton_koszulSubsetHomology_of_not_squarefree
    (K : AbstractSimplicialComplex V) {α : V →₀ ℕ} (hnsq : ∃ v₀, 2 ≤ α v₀) (i : ℕ) :
    Subsingleton (MvPolynomial.KoszulSubsetHomology k α.support (srSubsetPred_upward K α) i) := by
  obtain ⟨v₀, hv₀2⟩ := hnsq
  have hv₀mem : v₀ ∈ α.support := Finsupp.mem_support_iff.mpr (by omega)
  refine MvPolynomial.subsingleton_koszulSubsetHomology_of_mem k (srSubsetPred_upward K α) hv₀mem
    (fun s _ hs ↦ ?_) i
  refine K.faceIdeal.lower (fun w hw ↦ ?_) hs
  have h1 : (α - MvPolynomial.koszulMultidegreeIndicator s) w ≠ 0 :=
    Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hw)
  rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.tsub_apply]; rw [Finsupp.tsub_apply] at h1
  by_cases hwv : w = v₀
  · subst hwv
    have hind : MvPolynomial.koszulMultidegreeIndicator (insert w s) w ≤ 1 := by
      rw [MvPolynomial.koszulMultidegreeIndicator_apply]; split_ifs <;> omega
    omega
  · have heq : MvPolynomial.koszulMultidegreeIndicator (insert v₀ s) w =
        MvPolynomial.koszulMultidegreeIndicator s w := by
      simp [MvPolynomial.koszulMultidegreeIndicator_apply, hwv]
    omega

private theorem exists_two_le_or_eq_indicator {m : ℕ}
    (α : {α : V →₀ ℕ // α.degree = m}) :
    (∃ v₀, 2 ≤ α.1 v₀) ∨
      (α.1.support ∈ Set.powersetCard V m ∧
        α.1 = MvPolynomial.koszulMultidegreeIndicator α.1.support) := by
  classical
  by_cases h2 : ∃ v₀, 2 ≤ α.1 v₀
  · exact Or.inl h2
  · push Not at h2
    have h1 : ∀ v ∈ α.1.support, α.1 v = 1 := fun v hv ↦ by
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv); have hlt := h2 v; omega
    have hcard : α.1.support.card = m := by
      calc α.1.support.card = ∑ _ ∈ α.1.support, 1 := by simp
        _ = ∑ v ∈ α.1.support, α.1 v := Finset.sum_congr rfl fun v hv ↦ (h1 v hv).symm
        _ = m := α.2
    refine Or.inr ⟨Set.powersetCard.mem_iff.mpr hcard, ?_⟩
    ext v; rw [MvPolynomial.koszulMultidegreeIndicator_apply]; split_ifs with hv
    · exact h1 v hv
    · exact Finsupp.notMem_support_iff.mp hv

/-! ### 3. Subset Koszul homology on `W` vs. reduced simplicial homology of `K.restrict ↑W` -/

private theorem sdiff_support_indicator {W s : Finset V}
    (hs : s ⊆ W) :
    (MvPolynomial.koszulMultidegreeIndicator W -
      MvPolynomial.koszulMultidegreeIndicator s).support = W \ s := by
  ext v; rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finset.mem_sdiff,
    MvPolynomial.koszulMultidegreeIndicator_apply, MvPolynomial.koszulMultidegreeIndicator_apply]
  by_cases hW : v ∈ W <;> by_cases hvs : v ∈ s
  · simp [hW, hvs]
  · simp [hW, hvs]
  · exact absurd (hs hvs) hW
  · simp [hW, hvs]

private theorem srSubsetPred_indicator_iff
    (K : AbstractSimplicialComplex V) {W s : Finset V} (hs : s ⊆ W) :
    srSubsetPred K (MvPolynomial.koszulMultidegreeIndicator W) s ↔
      ((W \ s : Finset V) : Set V) ∈ K.faceIdeal := by
  rw [srSubsetPred, sdiff_support_indicator hs]

private theorem koszulFinsetSign_sdiff_mul
    {W σ : Finset V} {v : V} (hσW : σ ⊆ W) (_hvσ : v ∈ σ) :
    MvPolynomial.koszulFinsetSign k (W \ σ) v * MvPolynomial.koszulFinsetSign k σ v =
      MvPolynomial.koszulFinsetSign k W v := by
  have hdisj : Disjoint ((W \ σ).filter (· < v)) (σ.filter (· < v)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 (Finset.mem_filter.mp hx2).1
  have hunion : (W \ σ).filter (· < v) ∪ σ.filter (· < v) = W.filter (· < v) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    refine ⟨fun h ↦ h.elim (fun ⟨⟨hxW, _⟩, hxv⟩ ↦ ⟨hxW, hxv⟩)
        (fun ⟨hxσ, hxv⟩ ↦ ⟨hσW hxσ, hxv⟩), fun ⟨hxW, hxv⟩ ↦ ?_⟩
    by_cases hxσ : x ∈ σ
    · exact Or.inr ⟨hxσ, hxv⟩
    · exact Or.inl ⟨⟨hxW, hxσ⟩, hxv⟩
  rw [MvPolynomial.koszulFinsetSign_def, MvPolynomial.koszulFinsetSign_def,
    MvPolynomial.koszulFinsetSign_def, ← pow_add, ← Finset.card_union_of_disjoint hdisj, hunion]

private theorem card_lt_vertexEmbedding {U : Type*} [LinearOrder U]
    {K' : AbstractSimplicialComplex U} {n : ℕ}
    (c : K'.RealizationCell n) (r : Fin (n + 1)) :
    (c.1.1.filter (· < c.vertexEmbedding r)).card = (r : ℕ) := by
  have himg : c.1.1.filter (· < c.vertexEmbedding r) =
      (Finset.univ.filter (· < r)).image c.vertexEmbedding := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hx, hlt⟩ ↦ ?_, fun ⟨q, hqr, hqx⟩ ↦
      ⟨hqx ▸ c.vertexEmbedding_mem q, hqx ▸ c.strictMono_vertexEmbedding hqr⟩⟩
    rw [← c.image_vertexEmbedding, Finset.mem_image] at hx
    obtain ⟨q, -, hqx⟩ := hx
    exact ⟨q, c.strictMono_vertexEmbedding.lt_iff_lt.mp (hqx ▸ hlt), hqx⟩
  rw [himg, Finset.card_image_of_injective _ c.vertexEmbedding.injective]
  have hcard : (Finset.univ.filter (· < r)).card = (Finset.Iio r).card := by
    congr 1; ext q; simp
  rw [hcard, Fin.card_Iio]

private noncomputable def srComplementCellEquiv
    (K : AbstractSimplicialComplex V) {j : ℕ} (W : Set.powersetCard V j) (r m : ℕ)
    (_hm : r + m = j) :
    MvPolynomial.KoszulSubsetIdx W.val
        (srSubsetPred K (MvPolynomial.koszulMultidegreeIndicator W.val)) r ≃
      PaperLib.AbstractSimplicialComplex.AugmentedCell (K.restrict (W.val : Set V)) m :=
  have hWcard : W.val.card = j := Set.powersetCard.mem_iff.mp W.prop
  let P := srSubsetPred K (MvPolynomial.koszulMultidegreeIndicator W.val)
  have hP_iff : ∀ s ⊆ W.val, P s ↔ ((W.val \ s : Finset V) : Set V) ∈ K.faceIdeal :=
    fun s hs ↦ srSubsetPred_indicator_iff K hs
  let toSub (σ : Finset V) : Finset (W.val : Set V) := σ.subtype (· ∈ (W.val : Set V))
  have htoSub_img (σ : Finset V) (hσ : σ ⊆ W.val) : (toSub σ).image Subtype.val = σ := by
    ext x; simp only [toSub, Finset.mem_image, Finset.mem_subtype, Subtype.exists]
    exact ⟨fun ⟨y, _, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hσ hx, hx, rfl⟩⟩
  have htoSub_card (σ : Finset V) (hσ : σ ⊆ W.val) : (toSub σ).card = σ.card := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, htoSub_img σ hσ]
  match m with
  | 0 =>
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦
        ⟨⟨W.val, Set.powersetCard.mem_iff.mpr (by omega)⟩, Finset.Subset.rfl,
          (hP_iff W.val Finset.Subset.rfl).mpr <| by
            have hemp : ((W.val \ W.val : Finset V) : Set V) = (∅ : Set V) := by
              simp [sdiff_self]
            rw [hemp]
            exact PreAbstractSimplicialComplex.empty_mem_faceIdeal K.toPreAbstractSimplicialComplex⟩
      left_inv := fun t ↦ Subtype.ext <| Subtype.ext <|
        (Finset.eq_of_subset_of_card_le t.2.1
          (by rw [hWcard, Set.powersetCard.mem_iff.mp t.1.prop]; omega)).symm
      right_inv := fun u ↦ PUnit.ext _ _ }
  | n + 1 =>
    { toFun := fun t ↦
        let σ := W.val \ t.1.val
        have hσW : σ ⊆ W.val := Finset.sdiff_subset
        have hσcard : σ.card = n + 1 := by
          rw [Finset.card_sdiff_of_subset t.2.1, Set.powersetCard.mem_iff.mp t.1.prop, hWcard]
          omega
        have hσne : σ.Nonempty := Finset.card_pos.mp (by omega)
        have hσK : σ ∈ K :=
          (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp
            ((hP_iff t.1.val t.2.1).mp t.2.2)).resolve_left hσne.ne_empty
        ⟨⟨toSub σ, (K.mem_restrict_iff (W.val : Set V) (toSub σ)).mpr <| by
          convert hσK using 1
          ext x; simp only [Finset.mem_image, Subtype.exists, toSub, Finset.mem_subtype]
          exact ⟨fun ⟨y, _, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hσW hx, hx, rfl⟩⟩⟩,
          (htoSub_card σ hσW).trans hσcard⟩
      invFun := fun c ↦
        let σ : Finset V := c.1.1.image Subtype.val
        have hσW : σ ⊆ W.val := by
          rintro x hx; obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx; exact w.2
        have hσcard : σ.card = n + 1 := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, c.2]
        have hσK : σ ∈ K := by
          have hc := (K.mem_restrict_iff (W.val : Set V) c.1.1).mp c.1.2
          convert hc using 1
          ext x; simp [σ]
        let s := W.val \ σ
        have hsW : s ⊆ W.val := Finset.sdiff_subset
        have hscard : s.card = r := by
          rw [Finset.card_sdiff_of_subset hσW, hWcard, hσcard]; omega
        ⟨⟨s, Set.powersetCard.mem_iff.mpr hscard⟩, hsW, (hP_iff s hsW).mpr <| by
          rw [Finset.sdiff_sdiff_eq_self hσW]
          exact PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (Or.inr hσK)⟩
      left_inv := fun t ↦ Subtype.ext <| Subtype.ext <| by
        dsimp only
        rw [htoSub_img (W.val \ t.1.val) Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self t.2.1]
      right_inv := fun c ↦ RealizationCell.ext <| by
        have hsub : c.1.1.image Subtype.val ⊆ W.val := by
          rintro x hx; obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx; exact w.2
        ext ⟨v, hvW⟩
        simp only [toSub, Finset.mem_subtype, Finset.sdiff_sdiff_eq_self hsub,
          Finset.mem_image, Subtype.exists]
        exact ⟨fun ⟨x, _, hxc, hxv⟩ ↦ hxv ▸ hxc, fun hc ↦ ⟨v, hvW, hc, rfl⟩⟩ }

private theorem finrank_koszulSubsetHomology_indicator
    (K : AbstractSimplicialComplex V) {j : ℕ} (hj : 2 ≤ j) (W : Set.powersetCard V j)
    (i : ℕ) :
    Module.finrank k
      (MvPolynomial.KoszulSubsetHomology k W.val
        (fun ⦃_ _ : Finset V⦄ hst ht ↦
          srSubsetPred_upward K (MvPolynomial.koszulMultidegreeIndicator W.val) hst
            ((MvPolynomial.support_koszulMultidegreeIndicator W.val).symm ▸ ht)) i) =
      if 1 ≤ i ∧ i < j then
        PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
          (K.restrict (W.val : Set V)) k (j - i - 1)
      else 0 := by
  classical
  have hWcard : W.val.card = j := Set.powersetCard.mem_iff.mp W.prop
  let P := srSubsetPred K (MvPolynomial.koszulMultidegreeIndicator W.val)
  let hPup : ∀ ⦃s t : Finset V⦄, s ⊆ t → t ⊆ W.val → P s → P t :=
    fun ⦃_ _ : Finset V⦄ hst ht ↦
      srSubsetPred_upward K (MvPolynomial.koszulMultidegreeIndicator W.val) hst
        ((MvPolynomial.support_koszulMultidegreeIndicator W.val).symm ▸ ht)
  have hP_iff : ∀ s ⊆ W.val, P s ↔ ((W.val \ s : Finset V) : Set V) ∈ K.faceIdeal :=
    fun s hs ↦ srSubsetPred_indicator_iff K hs
  by_cases hij : 1 ≤ i ∧ i < j
  · rw [ite_eq_left hij]
    obtain ⟨h1i, hij_lt⟩ := hij
    obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
    let d : ℕ := j - (q + 1) - 1
    let L : AbstractSimplicialComplex (W.val : Set V) := K.restrict (W.val : Set V)
    rw [PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber L k d,
      PaperLib.AbstractSimplicialComplex.reducedBettiNumber_def L k d,
      (PaperLib.AbstractSimplicialComplex.reducedSimplicialHomologyEquivQuotient L k d).finrank_eq]
    let twistSign (s : Finset V) : k := ∏ v ∈ s, MvPolynomial.koszulFinsetSign k W.val v
    have htwist_sq : ∀ s : Finset V, twistSign s * twistSign s = 1 := fun s ↦ by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun v _ ↦ MvPolynomial.koszulFinsetSign_mul_self k W.val v
    let eIdx (r m : ℕ) (hm : r + m = j) := srComplementCellEquiv K W r m hm
    let dualEquiv (r m : ℕ) (hm : r + m = j) :
        MvPolynomial.KoszulSubsetChain k W.val P r ≃ₗ[k]
          Module.Dual k (PaperLib.AbstractSimplicialComplex.AugmentedChain L k m) :=
      LinearEquiv.ofLinearMap
        { toFun := fun f ↦ Finsupp.linearCombination k fun c ↦
            twistSign ((eIdx r m hm).symm c).1.val * f ((eIdx r m hm).symm c)
          map_add' := fun f₁ f₂ ↦ Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring <| by
            rw [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
              one_smul]
            change _ = (Finsupp.linearCombination k
                (fun c ↦ twistSign ((eIdx r m hm).symm c).1.val * f₁ ((eIdx r m hm).symm c)) +
              Finsupp.linearCombination k
                (fun c ↦ twistSign ((eIdx r m hm).symm c).1.val * f₂ ((eIdx r m hm).symm c)))
                (Finsupp.single c 1)
            rw [LinearMap.add_apply, Finsupp.linearCombination_single,
              Finsupp.linearCombination_single, one_smul, one_smul, Pi.add_apply, mul_add]
          map_smul' := fun a f ↦ Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring <| by
            rw [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
              one_smul]
            change _ = ((RingHom.id k) a • Finsupp.linearCombination k
                (fun c ↦ twistSign ((eIdx r m hm).symm c).1.val * f ((eIdx r m hm).symm c)))
                (Finsupp.single c 1)
            rw [LinearMap.smul_apply, RingHom.id_apply, Finsupp.linearCombination_single,
              one_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
        { toFun := fun φ t ↦ twistSign t.1.val * φ (Finsupp.single (eIdx r m hm t) 1)
          map_add' := fun φ₁ φ₂ ↦ funext fun t ↦ by rw [Pi.add_apply, LinearMap.add_apply, mul_add]
          map_smul' := fun a φ ↦ funext fun t ↦ by
            rw [Pi.smul_apply, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, smul_eq_mul,
              mul_left_comm] }
        (LinearMap.ext fun φ ↦ Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring <| by
          rw [LinearMap.comp_apply, Finsupp.lsingle_apply]
          change Finsupp.linearCombination k
              (fun c' ↦ twistSign ((eIdx r m hm).symm c').1.val *
                (twistSign ((eIdx r m hm).symm c').1.val *
                  φ (Finsupp.single (eIdx r m hm ((eIdx r m hm).symm c')) 1)))
              (Finsupp.single c 1) = φ (Finsupp.single c 1)
          rw [Finsupp.linearCombination_single, one_smul, Equiv.apply_symm_apply,
            ← mul_assoc, htwist_sq, one_mul])
        (LinearMap.ext fun f ↦ funext fun t ↦ by
          change twistSign t.1.val *
              Finsupp.linearCombination k _ (Finsupp.single (eIdx r m hm t) 1) = f t
          rw [Finsupp.linearCombination_single, one_smul, Equiv.symm_apply_apply,
            ← mul_assoc, htwist_sq, one_mul])
    have hdual_comm (r m : ℕ) (hm : (r + 1) + m = j) :
        (dualEquiv r (m + 1) (by omega)).toLinearMap.comp
            (MvPolynomial.koszulSubsetBoundary k W.val hPup r) =
          (PaperLib.AbstractSimplicialComplex.augmentedChainBoundary L k m).dualMap.comp
            (dualEquiv (r + 1) m hm).toLinearMap := by
      refine LinearMap.ext fun f ↦ Finsupp.lhom_ext' fun (c : L.RealizationCell m) ↦
        LinearMap.ext_ring ?_
      rw [LinearMap.comp_apply, Finsupp.lsingle_apply]
      change Finsupp.linearCombination k _ (Finsupp.single c 1) =
        (dualEquiv (r + 1) m hm).toLinearMap f
          (PaperLib.AbstractSimplicialComplex.augmentedChainBoundary L k m (Finsupp.single c 1))
      rw [Finsupp.linearCombination_single, one_smul]
      let eIdx_r := eIdx r (m + 1) (by omega)
      let eIdx_r1 := eIdx (r + 1) m hm
      let t₀ : MvPolynomial.KoszulSubsetIdx W.val P r := eIdx_r.symm c
      have ht₀_val : t₀.1.val = W.val \ (c.1.1.image Subtype.val) := rfl
      have hc_sub : c.1.1.image Subtype.val ⊆ W.val := by
        rintro x hx; obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hx; exact w.2
      have hcompl_t₀ : W.val.filter (· ∉ t₀.1.val) = c.1.1.image Subtype.val := by
        rw [ht₀_val]; ext x
        simp only [Finset.mem_filter, Finset.mem_sdiff, not_and, Classical.not_not]
        exact ⟨fun ⟨hxW, h⟩ ↦ h hxW, fun hx ↦ ⟨hc_sub hx, fun _ ↦ hx⟩⟩
      change twistSign t₀.1.val * MvPolynomial.koszulSubsetBoundary k W.val hPup r f t₀ = _
      rw [MvPolynomial.koszulSubsetBoundary_apply, Finset.mul_sum]
      cases m with
      | zero =>
        rw [PaperLib.AbstractSimplicialComplex.augmentedChainBoundary_zero L k,
          Finsupp.linearCombination_single, one_smul]
        let w₀ : (W.val : Set V) := c.vertexEmbedding 0
        have hc_eq : c.1.1 = {w₀} := by rw [c.eq_vertex, RealizationCell.vertex_val]
        have himg_eq : c.1.1.image Subtype.val = {w₀.1} := by simp [hc_eq]
        have he1_val : (eIdx_r1.symm PUnit.unit).1.val = W.val := rfl
        have hw₀_not : w₀.1 ∉ t₀.1.val := by
          have hmem : w₀.1 ∈ W.val.filter (· ∉ t₀.1.val) := by rw [hcompl_t₀, himg_eq]; simp
          exact (Finset.mem_filter.mp hmem).2
        have hinsert_W : insert w₀.1 t₀.1.val = W.val := by
          rw [ht₀_val, himg_eq]; ext x
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          refine ⟨fun h ↦ h.elim (fun hxw ↦ hxw ▸ w₀.2) And.left, fun hxW ↦ ?_⟩
          by_cases hxw : x = w₀.1
          · exact Or.inl hxw
          · exact Or.inr ⟨hxW, hxw⟩
        have hflt_eq : W.val.filter (fun v ↦ v ∉ t₀.1.val) = {w₀.1} := by rw [hcompl_t₀, himg_eq]
        have hv_mem : w₀.1 ∈ W.val.filter (fun v ↦ v ∉ t₀.1.val) := by rw [hflt_eq]; simp
        rw [Finset.sum_eq_single ⟨w₀.1, hv_mem⟩
          (fun b _ hb ↦ absurd (Subtype.ext ((Finset.mem_singleton.mp (hflt_eq ▸ b.2)).trans
            (Finset.mem_singleton.mp (hflt_eq ▸ hv_mem)).symm)) hb)
          (fun h ↦ absurd (Finset.mem_attach _ _) h)]
        have hidx_eq : MvPolynomial.koszulSubsetInsert hPup t₀ w₀.2 hw₀_not =
            eIdx_r1.symm PUnit.unit :=
          Subtype.ext (Subtype.ext (hinsert_W.trans he1_val.symm))
        have hsign : twistSign t₀.1.val * MvPolynomial.koszulFinsetSign k t₀.1.val w₀.1 =
            twistSign W.val := by
          dsimp only [twistSign]
          have h1 := koszulFinsetSign_sdiff_mul (k := k) (W := W.val) (σ := {w₀.1})
            (Finset.singleton_subset_iff.mpr w₀.2) (Finset.mem_singleton_self w₀.1)
          have hks_self : MvPolynomial.koszulFinsetSign k ({w₀.1} : Finset V) w₀.1 = 1 := by
            rw [MvPolynomial.koszulFinsetSign_def]
            have hemp : ({w₀.1} : Finset V).filter (· < w₀.1) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro y hy
              rw [Finset.mem_singleton.mp hy]; exact lt_irrefl _
            rw [hemp, Finset.card_empty, pow_zero]
          rw [hks_self, mul_one] at h1
          have ht₀_sdiff : t₀.1.val = W.val \ {w₀.1} := by rw [ht₀_val, himg_eq]
          rw [← ht₀_sdiff] at h1
          have hprod : (∏ v ∈ t₀.1.val, MvPolynomial.koszulFinsetSign k W.val v) *
              MvPolynomial.koszulFinsetSign k W.val w₀.1 =
              ∏ v ∈ W.val, MvPolynomial.koszulFinsetSign k W.val v := by
            rw [mul_comm, ← Finset.prod_insert (s := t₀.1.val) hw₀_not, hinsert_W]
          rw [← h1] at hprod; exact hprod
        change twistSign t₀.1.val * (MvPolynomial.koszulFinsetSign k t₀.1.val w₀.1 *
            f (MvPolynomial.koszulSubsetInsert hPup t₀ w₀.2 hw₀_not)) =
          Finsupp.linearCombination k (fun c ↦ twistSign (eIdx_r1.symm c).1.val *
            f (eIdx_r1.symm c)) (Finsupp.single PUnit.unit 1)
        rw [Finsupp.linearCombination_single, one_smul, ← mul_assoc, hsign, hidx_eq, he1_val]
      | succ n =>
        rw [PaperLib.AbstractSimplicialComplex.augmentedChainBoundary_succ L k n,
          TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
        let σ : Finset V := c.1.1.image Subtype.val
        have hP_insert : ∀ idx : Fin (n + 2),
            (c.vertexEmbedding idx).1 ∈ W.val ∧ (c.vertexEmbedding idx).1 ∉ t₀.1.val :=
          fun idx ↦ by
          let w := c.vertexEmbedding idx
          have hw_not : w.1 ∉ t₀.1.val := by
            have hm : w.1 ∈ W.val.filter (· ∉ t₀.1.val) := by
              rw [hcompl_t₀]; exact Finset.mem_image.mpr ⟨w, c.vertexEmbedding_mem idx, rfl⟩
            exact (Finset.mem_filter.mp hm).2
          exact ⟨w.2, hw_not⟩
        symm
        refine Finset.sum_bij
          (fun idx _ ↦ ⟨(c.vertexEmbedding idx).1,
            Finset.mem_filter.mpr ⟨(hP_insert idx).1, (hP_insert idx).2⟩⟩)
          (fun _ _ ↦ Finset.mem_attach _ _)
          (fun idx₁ _ idx₂ _ h ↦ c.vertexEmbedding.injective (Subtype.ext (Subtype.mk.inj h)))
          (fun v _ ↦ by
            have hv_flt := Finset.mem_filter.mp v.2
            have hv_σ : v.1 ∈ c.1.1.image Subtype.val := by
              rw [← hcompl_t₀]; exact Finset.mem_filter.mpr ⟨hv_flt.1, hv_flt.2⟩
            obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp hv_σ
            have hw' : w ∈ Finset.image c.vertexEmbedding Finset.univ := by
              have himg := c.image_vertexEmbedding
              convert (himg.symm ▸ hw)
            obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hw'
            exact ⟨idx, Finset.mem_univ idx, Subtype.ext hweq⟩)
          fun idx _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        change (-1 : k) ^ (idx : ℕ) * Finsupp.linearCombination k
            (fun c ↦ twistSign (eIdx_r1.symm c).1.val * f (eIdx_r1.symm c))
            (Finsupp.single (c.face idx) 1) = _
        rw [Finsupp.linearCombination_single, one_smul]
        let w := c.vertexEmbedding idx; have hw_ins := hP_insert idx
        have he1_face_val : (eIdx_r1.symm (c.face idx)).1.val = insert w.1 t₀.1.val := by
          change W.val \ ((c.face idx).1.1.image Subtype.val) = insert w.1 t₀.1.val
          rw [ht₀_val]
          have hfv : (c.face idx).1.1 = c.1.1.erase w := by convert RealizationCell.face_val c idx
          rw [hfv]; ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
            Subtype.exists]
          constructor
          · rintro ⟨hxW, hnc⟩; by_cases hxw : x = w.1
            · exact Or.inl hxw
            · refine Or.inr ⟨hxW, fun ⟨a, ha, hac, hax⟩ ↦ hnc ⟨a, ha, ⟨?_, hac⟩, hax⟩⟩
              intro heq; exact hxw (hax.symm.trans (congrArg Subtype.val heq))
          · rintro (rfl | ⟨hxW, hnc⟩)
            · refine ⟨w.2, fun ⟨a, ha, ⟨hne, _⟩, haw⟩ ↦ hne (Subtype.ext haw)⟩
            · refine ⟨hxW, fun ⟨a, ha, ⟨_, hac⟩, hax⟩ ↦ hnc ⟨a, ha, hac, hax⟩⟩
        have hidx_eq : eIdx_r1.symm (c.face idx) =
            MvPolynomial.koszulSubsetInsert hPup t₀ w.2 hw_ins.2 :=
          Subtype.ext (Subtype.ext he1_face_val)
        rw [hidx_eq]
        change (-1 : k) ^ (idx : ℕ) * (twistSign (insert w.1 t₀.1.val) * f _) =
          twistSign t₀.1.val * (MvPolynomial.koszulFinsetSign k t₀.1.val w.1 * f _)
        have htw : twistSign (insert w.1 t₀.1.val) =
            MvPolynomial.koszulFinsetSign k W.val w.1 * twistSign t₀.1.val :=
          Finset.prod_insert hw_ins.2
        rw [htw, ← mul_assoc, ← mul_assoc, ← mul_assoc]; congr 1
        have hcard_lt : (σ.filter (· < w.1)).card = (idx : ℕ) := by
          have hbij : (σ.filter (· < w.1)).card = (c.1.1.filter (· < w)).card :=
            Finset.card_bij (fun x hx ↦ ⟨x, hc_sub (Finset.mem_filter.mp hx).1⟩)
              (fun x hx ↦ by
                obtain ⟨hxσ, hlt⟩ := Finset.mem_filter.mp hx
                obtain ⟨u, huc, hux⟩ := Finset.mem_image.mp hxσ
                exact Finset.mem_filter.mpr
                  ⟨(Subtype.ext hux : u = ⟨x, hc_sub hxσ⟩) ▸ huc, hlt⟩)
              (fun _ _ _ _ h ↦ Subtype.mk.inj h)
              (fun u hu ↦ ⟨u.1, Finset.mem_filter.mpr
                ⟨Finset.mem_image.mpr ⟨u, (Finset.mem_filter.mp hu).1, rfl⟩,
                  (Finset.mem_filter.mp hu).2⟩, rfl⟩)
          rw [hbij]; exact card_lt_vertexEmbedding c idx
        have hsign_σ : (-1 : k) ^ (idx : ℕ) = MvPolynomial.koszulFinsetSign k σ w.1 := by
          rw [MvPolynomial.koszulFinsetSign_def, hcard_lt]
        have hw_σ : w.1 ∈ σ := Finset.mem_image.mpr ⟨w, c.vertexEmbedding_mem idx, rfl⟩
        have hsdiff_mul :
            MvPolynomial.koszulFinsetSign k t₀.1.val w.1 * MvPolynomial.koszulFinsetSign k σ w.1 =
              MvPolynomial.koszulFinsetSign k W.val w.1 := by
          change MvPolynomial.koszulFinsetSign k (eIdx_r.symm c).1.val w.1 *
              MvPolynomial.koszulFinsetSign k σ w.1 = MvPolynomial.koszulFinsetSign k W.val w.1
          have hσ_val : (eIdx_r.symm c).1.val = W.val \ σ := ht₀_val
          rw [hσ_val]; exact koszulFinsetSign_sdiff_mul hc_sub hw_σ
        rw [hsign_σ, ← hsdiff_mul]
        calc MvPolynomial.koszulFinsetSign k σ w.1 *
              (MvPolynomial.koszulFinsetSign k t₀.1.val w.1 *
                MvPolynomial.koszulFinsetSign k σ w.1) * twistSign t₀.1.val
            = (MvPolynomial.koszulFinsetSign k σ w.1 * MvPolynomial.koszulFinsetSign k σ w.1) *
                (twistSign t₀.1.val * MvPolynomial.koszulFinsetSign k t₀.1.val w.1) := by ring
          _ = twistSign t₀.1.val * MvPolynomial.koszulFinsetSign k t₀.1.val w.1 := by
              rw [MvPolynomial.koszulFinsetSign_mul_self, one_mul]
    let hd_q2 : (q + 2) + d = j := by omega
    let hd_q1 : (q + 1) + (d + 1) = j := by omega
    let hd_q : q + (d + 2) = j := by omega
    have hfin_pow : Finite (MvPolynomial.KoszulSubsetIdx W.val P (q + 1)) :=
      Finite.of_injective (fun t ↦ (⟨t.1.val, Finset.mem_powerset.mpr t.2.1⟩ : W.val.powerset))
        fun t₁ t₂ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    have : Finite (PaperLib.AbstractSimplicialComplex.AugmentedCell L (d + 1)) :=
      @Finite.of_equiv _ _ hfin_pow (srComplementCellEquiv K W (q + 1) (d + 1) hd_q1)
    exact finrank_homology_eq_of_dual
      (PaperLib.AbstractSimplicialComplex.augmentedChainBoundary L k (d + 1))
      (PaperLib.AbstractSimplicialComplex.augmentedChainBoundary L k d)
      (PaperLib.AbstractSimplicialComplex.augmentedChainBoundary_comp L k d)
      (MvPolynomial.koszulSubsetBoundary k W.val hPup (q + 1))
      (MvPolynomial.koszulSubsetBoundary k W.val hPup q) (dualEquiv (q + 2) d hd_q2)
      (dualEquiv (q + 1) (d + 1) hd_q1) (dualEquiv q (d + 2) hd_q)
      (hdual_comm (q + 1) d hd_q2) (hdual_comm q (d + 1) hd_q1)
  · rw [ite_eq_right hij]
    have hsub : Subsingleton (MvPolynomial.KoszulSubsetHomology k W.val hPup i) := by
      rcases eq_or_ne i 0 with rfl | hi0
      · by_cases hW_mem : (W.val : Set V) ∈ K.faceIdeal
        · have hWne : W.val.Nonempty := Finset.card_pos.mp (by omega)
          let v₀ := hWne.choose; have hv₀ : v₀ ∈ W.val := hWne.choose_spec
          have hsub0 : Subsingleton (MvPolynomial.KoszulSubsetHomology k W.val hPup 0) :=
            MvPolynomial.subsingleton_koszulSubsetHomology_of_mem k hPup hv₀ (fun s hs _ ↦ by
              change ((MvPolynomial.koszulMultidegreeIndicator W.val -
                MvPolynomial.koszulMultidegreeIndicator s).support : Set V) ∈ K.faceIdeal
              rw [sdiff_support_indicator hs]
              exact K.faceIdeal.lower (fun x hx ↦ (Finset.mem_sdiff.mp hx).1) hW_mem) 0
          exact hsub0
        · have hempty : IsEmpty (MvPolynomial.KoszulSubsetIdx W.val P 0) := ⟨fun t ↦ by
            have ht0 : t.1.val = ∅ :=
              Finset.card_eq_zero.mp (Set.powersetCard.mem_iff.mp t.1.prop)
            have hmem := (hP_iff t.1.val t.2.1).mp t.2.2
            rw [ht0, Finset.sdiff_empty] at hmem; exact hW_mem hmem⟩
          exact ⟨fun a b ↦ by
            obtain ⟨xa, rfl⟩ := Submodule.Quotient.mk_surjective _ a
            obtain ⟨xb, rfl⟩ := Submodule.Quotient.mk_surjective _ b
            exact congrArg _ (Subsingleton.elim xa xb)⟩
      · rcases lt_or_ge j i with hgt | hij_le
        · have hempty : IsEmpty (MvPolynomial.KoszulSubsetIdx W.val P i) := ⟨fun t ↦ by
            have hc := Finset.card_le_card t.2.1
            rw [Set.powersetCard.mem_iff.mp t.1.prop, hWcard] at hc; omega⟩
          exact ⟨fun a b ↦ by
            obtain ⟨xa, rfl⟩ := Submodule.Quotient.mk_surjective _ a
            obtain ⟨xb, rfl⟩ := Submodule.Quotient.mk_surjective _ b
            exact congrArg _ (Subsingleton.elim xa xb)⟩
        · have hij_eq : i = j := by omega
          subst hij_eq
          obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
          have hWne : W.val.Nonempty := Finset.card_pos.mp (by omega)
          let v₀ := hWne.choose; have hv₀ : v₀ ∈ W.val := hWne.choose_spec
          have hker_bot :
              LinearMap.ker (MvPolynomial.koszulSubsetOutBoundary k W.val hPup (q + 1)) = ⊥ := by
            rw [eq_bot_iff]; intro f hf
            have hf0 : MvPolynomial.koszulSubsetBoundary k W.val hPup q f = 0 :=
              LinearMap.mem_ker.mp hf
            funext t
            have htW : t.1.val = W.val := Finset.eq_of_subset_of_card_le t.2.1
              (by rw [hWcard, Set.powersetCard.mem_iff.mp t.1.prop])
            let s₀ := W.val.erase v₀
            have hs₀W : s₀ ⊆ W.val := Finset.erase_subset v₀ W.val
            have hs₀card : s₀.card = q := by rw [Finset.card_erase_of_mem hv₀, hWcard]; omega
            have hsdiff_s₀ : W.val \ s₀ = {v₀} := by
              ext x; simp only [s₀, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
              exact ⟨fun ⟨hxW, h⟩ ↦ by by_contra hne; exact h ⟨hne, hxW⟩,
                fun hxv ↦ ⟨hxv ▸ hv₀, fun ⟨hne, _⟩ ↦ hne hxv⟩⟩
            have hPs₀ : P s₀ := (hP_iff s₀ hs₀W).mpr <| by
              rw [hsdiff_s₀]
              have hmem : (({v₀} : Finset V) : Set V) ∈ K.faceIdeal :=
                PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (Or.inr (K.singleton_mem v₀))
              simpa only [Finset.coe_singleton] using hmem
            let t₀ : MvPolynomial.KoszulSubsetIdx W.val P q :=
              ⟨⟨s₀, Set.powersetCard.mem_iff.mpr hs₀card⟩, hs₀W, hPs₀⟩
            have hval := congrFun hf0 t₀
            change MvPolynomial.koszulSubsetBoundary k W.val hPup q f t₀ = 0 at hval
            rw [MvPolynomial.koszulSubsetBoundary_apply] at hval
            have hv₀not : v₀ ∉ t₀.1.val := Finset.notMem_erase v₀ W.val
            have hins_W : insert v₀ t₀.1.val = W.val := Finset.insert_erase hv₀
            have hflt : W.val.filter (fun v ↦ v ∉ t₀.1.val) = {v₀} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
              refine ⟨fun ⟨hxW, hxnot⟩ ↦ ?_, fun hxv ↦ ?_⟩
              · by_contra hne; exact hxnot (Finset.mem_erase.mpr ⟨hne, hxW⟩)
              · subst hxv; exact ⟨hv₀, hv₀not⟩
            have hv₀_flt : v₀ ∈ W.val.filter (fun v ↦ v ∉ t₀.1.val) := by rw [hflt]; simp
            rw [Finset.sum_eq_single ⟨v₀, hv₀_flt⟩
              (fun b _ hb ↦ absurd (Subtype.ext ((Finset.mem_singleton.mp (hflt ▸ b.2)).trans
                (Finset.mem_singleton.mp (hflt ▸ hv₀_flt)).symm)) hb)
              (fun h ↦ absurd (Finset.mem_attach _ _) h)] at hval
            have ht_eq : MvPolynomial.koszulSubsetInsert hPup t₀ hv₀ hv₀not = t :=
              Subtype.ext (Subtype.ext (hins_W.trans htW.symm))
            rw [ht_eq] at hval
            have hmul := congrArg (MvPolynomial.koszulFinsetSign k t₀.1.val v₀ * ·) hval
            rw [mul_zero, ← mul_assoc, MvPolynomial.koszulFinsetSign_mul_self, one_mul] at hmul
            exact hmul
          exact ⟨fun a b ↦ by
            obtain ⟨xa, rfl⟩ := Submodule.Quotient.mk_surjective _ a
            obtain ⟨xb, rfl⟩ := Submodule.Quotient.mk_surjective _ b
            have hxa : xa = 0 := Subtype.ext ((Submodule.eq_bot_iff _).mp hker_bot xa.1 xa.2)
            have hxb : xb = 0 := Subtype.ext ((Submodule.eq_bot_iff _).mp hker_bot xb.1 xb.2)
            rw [hxa, hxb]⟩
    exact Module.finrank_zero_of_subsingleton
section
variable [Fintype V]
/-- Koszul homology dimension formula at internal degrees `j ≥ 2` via linear duality against
reduced simplicial homology of vertex restrictions `K.restrict ↑W`. -/
theorem finrank_koszulDegreeHomology_sr_of_two_le (K : AbstractSimplicialComplex V)
    {j : ℕ} (hj : 2 ≤ j) (i : ℕ) :
    Module.finrank k
        (MvPolynomial.koszulDegreeHomology (K.stanleyReisnerQuotientObj V k) (j : ℤ) i) =
      if 1 ≤ i ∧ i < j then
        ∑ W : Set.powersetCard V j,
          PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
            (K.restrict (W.val : Set V)) k (j - i - 1)
      else 0 := by
  have : Finite {α : V →₀ ℕ // α.degree = j} :=
    Finite.of_injective
      (fun α : {α : V →₀ ℕ // α.degree = j} ↦
        (fun v : V ↦ (⟨α.1 v, by
          by_cases hv : v ∈ α.1.support
          · have hle : α.1 v ≤ ∑ x ∈ α.1.support, α.1 x :=
              Finset.single_le_sum (f := fun x ↦ α.1 x) (fun _ _ ↦ Nat.zero_le _) hv
            change α.1 v ≤ α.1.degree at hle; omega
          · rw [Finsupp.notMem_support_iff.mp hv]; omega⟩ : Fin (j + 1))))
      fun α₁ α₂ h ↦ Subtype.ext <| Finsupp.ext fun v ↦ congrArg Fin.val (congrFun h v)
  let _ : Fintype {α : V →₀ ℕ // α.degree = j} := Fintype.ofFinite _
  obtain ⟨eH⟩ := nonempty_srMultidegreeHomologyEquiv (V := V) (k := k) K j i
  have hfin_α : ∀ α : {α : V →₀ ℕ // α.degree = j},
      Module.Finite k
        (MvPolynomial.KoszulSubsetHomology k α.1.support (srSubsetPred_upward K α.1) i) :=
    fun α ↦ by
      have : Finite (MvPolynomial.KoszulSubsetIdx α.1.support (srSubsetPred K α.1) i) :=
        inferInstance
      let _ : Fintype (MvPolynomial.KoszulSubsetIdx α.1.support (srSubsetPred K α.1) i) :=
        Fintype.ofFinite _
      exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.Quotient.mk_surjective _)
  rw [eH.finrank_eq, Module.finrank_pi_fintype k]
  let embW (W : Set.powersetCard V j) : {α : V →₀ ℕ // α.degree = j} :=
    ⟨MvPolynomial.koszulMultidegreeIndicator W.val, by
      rw [MvPolynomial.degree_koszulMultidegreeIndicator, Set.powersetCard.mem_iff.mp W.prop]⟩
  have hemb_inj : Function.Injective embW := fun W₁ W₂ h ↦ Subtype.ext <| by
    have h' := congrArg (fun α : {α : V →₀ ℕ // α.degree = j} ↦ α.1.support) h
    simpa [embW] using h'
  have hsum_eq : (∑ α : {α : V →₀ ℕ // α.degree = j},
      Module.finrank k
        (MvPolynomial.KoszulSubsetHomology k α.1.support (srSubsetPred_upward K α.1) i)) =
      ∑ W : Set.powersetCard V j,
        Module.finrank k
          (MvPolynomial.KoszulSubsetHomology k (embW W).1.support
            (srSubsetPred_upward K (embW W).1) i) := by
    rw [← Finset.sum_image (f := fun α : {α : V →₀ ℕ // α.degree = j} ↦
      Module.finrank k
        (MvPolynomial.KoszulSubsetHomology k α.1.support (srSubsetPred_upward K α.1) i))
      (s := Finset.univ) (g := embW) (fun _ _ _ _ h ↦ hemb_inj h)]
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun α _ hnot ↦ ?_
    rcases exists_two_le_or_eq_indicator α with hnsq | ⟨hpow, hind⟩
    · have : Subsingleton
          (MvPolynomial.KoszulSubsetHomology k α.1.support (srSubsetPred_upward K α.1) i) :=
        subsingleton_koszulSubsetHomology_of_not_squarefree (k := k) K hnsq i
      exact Module.finrank_zero_of_subsingleton
    · exfalso; apply hnot
      exact Finset.mem_image.mpr ⟨⟨α.1.support, hpow⟩, Finset.mem_univ _, Subtype.ext hind.symm⟩
  rw [hsum_eq]
  have hterm : ∀ W : Set.powersetCard V j,
      Module.finrank k
        (MvPolynomial.KoszulSubsetHomology k (embW W).1.support
          (srSubsetPred_upward K (embW W).1) i) =
      if 1 ≤ i ∧ i < j then
        PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
          (K.restrict (W.val : Set V)) k (j - i - 1)
      else 0 := fun W ↦ by
    have hsupp : (embW W).1.support = W.val := MvPolynomial.support_koszulMultidegreeIndicator W.val
    have hEq : Nonempty
        (MvPolynomial.KoszulSubsetHomology k (embW W).1.support (srSubsetPred_upward K (embW W).1) i
          ≃ₗ[k]
        MvPolynomial.KoszulSubsetHomology k W.val
          (fun ⦃_ _ : Finset V⦄ hst ht ↦
            srSubsetPred_upward K (MvPolynomial.koszulMultidegreeIndicator W.val) hst
              ((MvPolynomial.support_koszulMultidegreeIndicator W.val).symm ▸ ht)) i) := by
      dsimp only [embW]
      exact Eq.ndrec (motive := fun S : Finset V ↦
        ∀ hup : ∀ ⦃s t : Finset V⦄, s ⊆ t → t ⊆ S →
            srSubsetPred K (MvPolynomial.koszulMultidegreeIndicator W.val) s →
            srSubsetPred K (MvPolynomial.koszulMultidegreeIndicator W.val) t,
          Nonempty (MvPolynomial.KoszulSubsetHomology k S hup i ≃ₗ[k]
            MvPolynomial.KoszulSubsetHomology k W.val
              (fun ⦃_ _ : Finset V⦄ hst ht ↦
                srSubsetPred_upward K (MvPolynomial.koszulMultidegreeIndicator W.val) hst
                  ((MvPolynomial.support_koszulMultidegreeIndicator W.val).symm ▸ ht)) i))
        (fun _ ↦ ⟨LinearEquiv.refl k _⟩) hsupp.symm
        (srSubsetPred_upward K (MvPolynomial.koszulMultidegreeIndicator W.val))
    obtain ⟨eW⟩ := hEq
    exact eW.finrank_eq.trans (finrank_koszulSubsetHomology_indicator (k := k) K hj W i)
  simp_rw [hterm]; split_ifs with hij <;> simp

/-- Vanishing of internal-degree-`1` Koszul homology of `K.stanleyReisnerQuotientObj V k`. -/
theorem finrank_koszulDegreeHomology_sr_one (K : AbstractSimplicialComplex V) (i : ℕ) :
    Module.finrank k
        (MvPolynomial.koszulDegreeHomology (K.stanleyReisnerQuotientObj V k) 1 i) = 0 := by
  have : Finite {α : V →₀ ℕ // α.degree = 1} :=
    Finite.of_injective
      (fun α : {α : V →₀ ℕ // α.degree = 1} ↦
        (fun v : V ↦ (⟨α.1 v, by
          by_cases hv : v ∈ α.1.support
          · have hle : α.1 v ≤ ∑ x ∈ α.1.support, α.1 x :=
              Finset.single_le_sum (f := fun x ↦ α.1 x) (fun _ _ ↦ Nat.zero_le _) hv
            change α.1 v ≤ α.1.degree at hle; omega
          · rw [Finsupp.notMem_support_iff.mp hv]; omega⟩ : Fin 2)))
      fun α₁ α₂ h ↦ Subtype.ext <| Finsupp.ext fun v ↦ congrArg Fin.val (congrFun h v)
  let _ : Fintype {α : V →₀ ℕ // α.degree = 1} := Fintype.ofFinite _
  obtain ⟨eH⟩ := nonempty_srMultidegreeHomologyEquiv (V := V) (k := k) K 1 i
  have : ∀ α : {α : V →₀ ℕ // α.degree = 1},
      Subsingleton
        (MvPolynomial.KoszulSubsetHomology k α.1.support (srSubsetPred_upward K α.1) i) :=
    fun α ↦ by
      rcases exists_two_le_or_eq_indicator α with ⟨v, hv⟩ | ⟨hpow, hind⟩
      · have hmem : v ∈ α.1.support := Finsupp.mem_support_iff.mpr (by omega)
        have hle : α.1 v ≤ ∑ x ∈ α.1.support, α.1 x :=
          Finset.single_le_sum (f := fun x ↦ α.1 x) (fun _ _ ↦ Nat.zero_le _) hmem
        change α.1 v ≤ α.1.degree at hle; omega
      · have hcard : α.1.support.card = 1 := Set.powersetCard.mem_iff.mp hpow
        obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcard
        refine MvPolynomial.subsingleton_koszulSubsetHomology_of_mem k (srSubsetPred_upward K α.1)
          (hv₀ ▸ Finset.mem_singleton_self v₀) (fun s hs _ ↦ ?_) i
        change ((α.1 - MvPolynomial.koszulMultidegreeIndicator s).support : Set V) ∈ K.faceIdeal
        rw [hind]
        have hsub_s : (MvPolynomial.koszulMultidegreeIndicator α.1.support -
            MvPolynomial.koszulMultidegreeIndicator s).support ⊆ {v₀} := by
          rw [sdiff_support_indicator hs, hv₀]; exact Finset.sdiff_subset
        rcases Finset.subset_singleton_iff.mp hsub_s with h0 | h1
        · rw [h0, Finset.coe_empty]
          exact PreAbstractSimplicialComplex.empty_mem_faceIdeal K.toPreAbstractSimplicialComplex
        · rw [h1]
          have hmem : (({v₀} : Finset V) : Set V) ∈ K.faceIdeal :=
            PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (Or.inr (K.singleton_mem v₀))
          simpa only [Finset.coe_singleton] using hmem
  have : Subsingleton (MvPolynomial.koszulDegreeHomology (K.stanleyReisnerQuotientObj V k) 1 i) :=
    eH.toEquiv.subsingleton
  exact Module.finrank_zero_of_subsingleton
end
end DualHomologyAndMultidegree
end AbstractSimplicialComplex
