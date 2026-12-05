module

public import PaperLib.AlgebraicTopology.SimplicialComplex.WeightedSimplicialComplex
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Equivariant Weighted Simplicial Complex Decompositions of Tensors and Matrices

This module develops generalized `(Ω, G)` decompositions of multiway tensors and multipartite
matrices indexed by a weighted simplicial complex `Ω` and a compatible group action
`A : WSCAction G Ω`, together with their `ℕ∞`-valued ranks inside `namespace Matrix`.

## Main declarations

* `Matrix.HasOmegaTensorDecomp`, `Matrix.eOmegaTensorRank`: heterogeneous `Ω`-tensor decomposition
  and extended rank for multiway coordinate arrays `(∀ i, α i) → R`.
* `Matrix.HasOmegaGDecomp`, `Matrix.HasNonnegOmegaGDecomp`, `Matrix.HasPSDOmegaGDecomp`,
  `Matrix.HasMatOmegaGDecomp`, `Matrix.HasSepOmegaGDecomp`, `Matrix.HasPuriOmegaGDecomp`: the six
  `(Ω, G)` decomposition predicates.
* `Matrix.eOmegaGRank`, `Matrix.eNonnegOmegaGRank`, `Matrix.ePSDOmegaGRank`,
  `Matrix.eMatOmegaGRank`, `Matrix.eSepOmegaGRank`, `Matrix.ePuriOmegaGRank`: corresponding
  `ℕ∞`-valued ranks.
* Structural API: trivial-action bridge, rank monotonicity, `ℕ∞` rank thresholds, zero-element
  characterizations, order/positivity implications, positive scalar invariance, CP-rank bridges on
  `fullSimplexWSC`, and non-vacuity/sharpness witnesses.
-/

public section

namespace Matrix

open AlgebraicTopology
open scoped ComplexOrder MatrixOrder

/-! ### Private Combinatorial, Matrix, and Order Helpers -/

section Helpers

private lemma nonempty_facetCopy {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Ω : WeightedSimplicialComplex V) : Nonempty Ω.FacetCopy := by
  obtain ⟨i⟩ := ‹Nonempty V›
  obtain ⟨F, hF⟩ := Ω.exists_mem_incidentFacets i
  obtain ⟨hFf, _⟩ := Ω.mem_incidentFacets_iff_mem_facets.mp hF
  have hw := (Ω.isSimplex_iff F).mp (Ω.mem_facets_iff.mp hFf).isSimplex
  exact ⟨⟨⟨F, hFf⟩, ⟨0, Nat.pos_of_ne_zero hw⟩⟩⟩

private lemma isEmpty_facetCopy_to_fin_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (Ω : WeightedSimplicialComplex V) : IsEmpty (Ω.FacetCopy → Fin 0) :=
  ⟨fun α ↦ Fin.elim0 (α (nonempty_facetCopy Ω).some)⟩

private lemma sInf_natPred_le_iff {P : ℕ → Prop}
    (hmono : ∀ ⦃r₁ r₂ : ℕ⦄, r₁ ≤ r₂ → P r₁ → P r₂) {r : ℕ} :
    sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ P m} ≤ (r : ℕ∞) ↔ P r := by
  refine ⟨fun hle ↦ ?_, fun hr ↦ csInf_le (OrderBot.bddBelow _) ⟨r, rfl, hr⟩⟩
  by_contra hnr
  have hlb : ((r + 1 : ℕ) : ℕ∞) ≤ sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ P m} := by
    refine le_sInf ?_
    rintro _ ⟨m, rfl, hm⟩
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun hmr ↦ hnr (hmono hmr hm)))
  exact absurd (Nat.cast_le.mp (hlb.trans hle)) (by omega)

private lemma sInf_natPred_zero_iff {P : ℕ → Prop}
    (hmono : ∀ ⦃r₁ r₂ : ℕ⦄, r₁ ≤ r₂ → P r₁ → P r₂) :
    sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ P m} = 0 ↔ P 0 :=
  le_zero_iff.symm.trans (sInf_natPred_le_iff hmono)

private lemma sInf_natPred_mono {P Q : ℕ → Prop} (hpq : ∀ m : ℕ, P m → Q m) :
    sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ Q m} ≤ sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ P m} :=
  sInf_le_sInf fun _ ⟨m, hm, hp⟩ ↦ ⟨m, hm, hpq m hp⟩

private lemma ne_top_exists_natPred {P : ℕ → Prop}
    (hne : sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ P m} ≠ ⊤) : ∃ m : ℕ, P m := by
  by_contra hnone
  apply hne
  have hempty : {s : ℕ∞ | ∃ m : ℕ, s = m ∧ P m} = ∅ := by
    ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨m, _, hm⟩; exact hnone ⟨m, hm⟩
  rw [hempty, sInf_empty]

private lemma trivialWSCAction_equivariant {V G I R : Type*} [Fintype V] [DecidableEq V]
    [Group G] (Ω : WeightedSimplicialComplex V) (v : ∀ i : V, (Ω.IncidentCopy i → I) → R)
    (g : G) (i : V) (β : Ω.IncidentCopy i → I) :
    v ((trivialWSCAction G Ω).actV g i) ((trivialWSCAction G Ω).actIncidentFun g β) = v i β := by
  have hfun : ∀ {i₁ i₂ : V} (hi : i₁ = i₂) (β₁ : Ω.IncidentCopy i₁ → I)
      (β₂ : Ω.IncidentCopy i₂ → I),
      (∀ y : Ω.IncidentCopy i₁, β₁ y = β₂ ⟨y.1, hi ▸ y.2⟩) → v i₁ β₁ = v i₂ β₂ := by
    rintro i₁ _ rfl β₁ β₂ h; exact congrArg (v i₁) (funext h)
  refine hfun (trivialWSCAction_actV G Ω g i) _ _ fun y ↦ ?_
  rw [WSCAction.actIncidentFun_apply]
  exact congrArg β (Subtype.ext (by
    rw [WSCAction.actIncident_symm_apply_val, trivialWSCAction_actF]))

private def restrictSub {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : WeightedSimplicialComplex V} {r₁ r₂ : ℕ} {i : V}
    (β : Ω.IncidentCopy i → Fin r₂) (h : ∀ x, (β x).1 < r₁) : Ω.IncidentCopy i → Fin r₁ :=
  fun x ↦ ⟨(β x).1, h x⟩

private lemma forall_lt_actIncidentFun_iff {V G : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) {r₁ r₂ : ℕ} (g : G) {i : V}
    (β : Ω.IncidentCopy i → Fin r₂) :
    (∀ y : Ω.IncidentCopy (A.actV g i), (A.actIncidentFun g β y).1 < r₁) ↔
      (∀ x : Ω.IncidentCopy i, (β x).1 < r₁) := by
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · simpa [WSCAction.actIncidentFun_apply] using h (A.actIncident g x)
  · simpa [WSCAction.actIncidentFun_apply] using h ((A.actIncident g).symm y)

private lemma restrictSub_actIncidentFun {V G : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) {r₁ r₂ : ℕ} (g : G) {i : V}
    (β : Ω.IncidentCopy i → Fin r₂) (h : ∀ x, (β x).1 < r₁)
    (h' : ∀ y, (A.actIncidentFun g β y).1 < r₁) :
    restrictSub (A.actIncidentFun g β) h' = A.actIncidentFun g (restrictSub β h) := by
  ext y; simp [restrictSub, WSCAction.actIncidentFun_apply]

private lemma restrictSub_restrict {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : WeightedSimplicialComplex V} {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (α : Ω.FacetCopy → Fin r₁)
    (i : V) (h : ∀ x, (Ω.restrict i (Fin.castLE hle ∘ α) x).1 < r₁) :
    restrictSub (Ω.restrict i (Fin.castLE hle ∘ α)) h = Ω.restrict i α := by
  ext x; simp [restrictSub]

private def extendFac {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : WeightedSimplicialComplex V} {Y : V → Type*} [∀ i, Zero (Y i)] {r₁ r₂ : ℕ}
    (f : ∀ i : V, (Ω.IncidentCopy i → Fin r₁) → Y i) (i : V)
    (β : Ω.IncidentCopy i → Fin r₂) : Y i :=
  if h : ∀ x, (β x).1 < r₁ then f i (restrictSub β h) else 0

private lemma extendFac_equivariant {V G : Type*} [Fintype V] [DecidableEq V] [Group G]
    {Ω : WeightedSimplicialComplex V} (A : WSCAction G Ω) {Z : Type*} [Zero Z] {r₁ r₂ : ℕ}
    {f : ∀ i : V, (Ω.IncidentCopy i → Fin r₁) → Z}
    (heq : ∀ g i β, f (A.actV g i) (A.actIncidentFun g β) = f i β) (g : G) (i : V)
    (β : Ω.IncidentCopy i → Fin r₂) :
    extendFac f (A.actV g i) (A.actIncidentFun g β) = extendFac f i β := by
  classical
  by_cases hlt : ∀ x, (β x).1 < r₁
  · have hlt' := (forall_lt_actIncidentFun_iff A g β).mpr hlt
    rw [extendFac, extendFac, dite_eq_left hlt', dite_eq_left hlt,
      restrictSub_actIncidentFun A g β hlt hlt']
    exact heq g i (restrictSub β hlt)
  · have hlt' : ¬ ∀ y, (A.actIncidentFun g β y).1 < r₁ :=
      mt (forall_lt_actIncidentFun_iff A g β).mp hlt
    rw [extendFac, extendFac, dite_eq_right hlt', dite_eq_right hlt]

private lemma extendFac_restrict_castLE {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : WeightedSimplicialComplex V} {Y : V → Type*} [∀ i, Zero (Y i)] {r₁ r₂ : ℕ}
    (hle : r₁ ≤ r₂) (f : ∀ i : V, (Ω.IncidentCopy i → Fin r₁) → Y i)
    (α : Ω.FacetCopy → Fin r₁) (i : V) :
    extendFac (r₂ := r₂) f i (Ω.restrict i (Fin.castLE hle ∘ α)) = f i (Ω.restrict i α) := by
  classical
  have hlt : ∀ x, (Ω.restrict i (Fin.castLE hle ∘ α) x).1 < r₁ := fun x ↦ by
    rw [Ω.restrict_apply]; exact (α x.1).isLt
  rw [extendFac, dite_eq_left hlt, restrictSub_restrict]

private lemma extendFac_eq_zero_of_not {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : WeightedSimplicialComplex V} {Y : V → Type*} [∀ i, Zero (Y i)] {r₁ r₂ : ℕ}
    (f : ∀ i : V, (Ω.IncidentCopy i → Fin r₁) → Y i) {i : V} {α' : Ω.FacetCopy → Fin r₂}
    (hnot : ¬ ∀ x, (Ω.restrict i α' x).1 < r₁) :
    extendFac (r₂ := r₂) f i (Ω.restrict i α') = 0 := by
  classical
  rw [extendFac, dite_eq_right hnot]

private lemma exists_incident_ge_of_not_forall_lt {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {Ω : WeightedSimplicialComplex V} {r₁ r₂ : ℕ} {α' : Ω.FacetCopy → Fin r₂}
    (hnot : ¬ ∀ y : Ω.FacetCopy, (α' y).1 < r₁) :
    ∃ i : V, ¬ ∀ x : Ω.IncidentCopy i, (Ω.restrict i α' x).1 < r₁ := by
  push Not at hnot
  obtain ⟨y, hy⟩ := hnot
  obtain ⟨i, hi⟩ := Ω.nonempty_of_mem_facets y.1.2
  exact ⟨i, fun h ↦ not_lt.mpr hy ((Ω.restrict_apply i α' ⟨y, hi⟩) ▸ h ⟨y, hi⟩)⟩

private lemma finFun_sum_extend {I R : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R]
    {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (f : (I → Fin r₁) → R) (g : (I → Fin r₂) → R)
    (hzero : ∀ α' : I → Fin r₂, (¬ ∀ y, (α' y).1 < r₁) → g α' = 0)
    (heq : ∀ α : I → Fin r₁, g (Fin.castLE hle ∘ α) = f α) :
    ∑ α' : I → Fin r₂, g α' = ∑ α : I → Fin r₁, f α := by
  classical
  let emb : (I → Fin r₁) ↪ (I → Fin r₂) :=
    ⟨fun α ↦ Fin.castLE hle ∘ α,
      fun _ _ h ↦ funext fun y ↦ Fin.castLE_injective hle (congr_fun h y)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun α _ ↦ heq α
  · intro α' _ hnot
    refine hzero α' fun hlt ↦ hnot (Finset.mem_map.mpr ?_)
    exact ⟨fun y ↦ ⟨(α' y).1, hlt y⟩, Finset.mem_univ _, rfl⟩

private lemma sum_prod_extendFac {V R : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Ω : WeightedSimplicialComplex V} {Y : V → Type*} [∀ i, Zero (Y i)] [CommSemiring R]
    {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (v : ∀ i : V, (Ω.IncidentCopy i → Fin r₁) → Y i)
    (eval : ∀ i, Y i → R) (h0 : ∀ i, eval i 0 = 0) :
    (∑ α' : Ω.FacetCopy → Fin r₂, ∏ i : V, eval i (extendFac v i (Ω.restrict i α'))) =
      ∑ α : Ω.FacetCopy → Fin r₁, ∏ i : V, eval i (v i (Ω.restrict i α)) := by
  refine finFun_sum_extend hle _ _ (fun α' hnot ↦ ?_) (fun α ↦ Finset.prod_congr rfl fun i _ ↦ ?_)
  · obtain ⟨i, hi⟩ := exists_incident_ge_of_not_forall_lt hnot
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [extendFac_eq_zero_of_not v hi, h0 i])
  · rw [extendFac_restrict_castLE]

private lemma sum_piKronecker_extendFac {V ι R : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Ω : WeightedSimplicialComplex V} [CommSemiring R] {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    (M : ∀ i : V, (Ω.IncidentCopy i → Fin r₁) → Matrix ι ι R) :
    (∑ α' : Ω.FacetCopy → Fin r₂,
        Matrix.piKronecker (fun i ↦ extendFac M i (Ω.restrict i α'))) =
      ∑ α : Ω.FacetCopy → Fin r₁, Matrix.piKronecker (fun i ↦ M i (Ω.restrict i α)) := by
  refine finFun_sum_extend hle _ _ (fun α' hnot ↦ ?_) (fun α ↦ ?_)
  · obtain ⟨i, hi⟩ := exists_incident_ge_of_not_forall_lt hnot
    ext σ τ; rw [piKronecker_apply, Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [extendFac_eq_zero_of_not M hi, Matrix.zero_apply])
  · ext σ τ; simp only [piKronecker_apply, extendFac_restrict_castLE]

private lemma sum_finFun_dite {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid 𝕜]
    {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (f : ∀ β : I → Fin r₂, (∀ x, (β x).1 < r₁) → 𝕜) :
    (∑ β : I → Fin r₂, if h : ∀ x, (β x).1 < r₁ then f β h else 0) =
      ∑ β : I → Fin r₁, f (Fin.castLE hle ∘ β) (fun x ↦ (β x).isLt) := by
  classical
  refine finFun_sum_extend hle (fun β ↦ f (Fin.castLE hle ∘ β) fun x ↦ (β x).isLt)
    (fun β ↦ if h : ∀ x, (β x).1 < r₁ then f β h else 0) (fun β h ↦ dite_eq_right h) fun β ↦ ?_
  exact dite_eq_left fun x ↦ (β x).isLt

private def extendMat {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : WeightedSimplicialComplex V} {𝕜 : Type*} [Zero 𝕜] {r₁ r₂ : ℕ} {i : V}
    (E : Matrix (Ω.IncidentCopy i → Fin r₁) (Ω.IncidentCopy i → Fin r₁) 𝕜) :
    Matrix (Ω.IncidentCopy i → Fin r₂) (Ω.IncidentCopy i → Fin r₂) 𝕜 :=
  Matrix.of fun β₁ β₂ ↦
    if h₁ : ∀ x, (β₁ x).1 < r₁ then
      if h₂ : ∀ x, (β₂ x).1 < r₁ then E (restrictSub β₁ h₁) (restrictSub β₂ h₂) else 0
    else 0

private lemma extendMat_apply_lt {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : WeightedSimplicialComplex V} {𝕜 : Type*} [Zero 𝕜] {r₁ r₂ : ℕ} {i : V}
    (E : Matrix (Ω.IncidentCopy i → Fin r₁) (Ω.IncidentCopy i → Fin r₁) 𝕜)
    {β₁ β₂ : Ω.IncidentCopy i → Fin r₂} (h₁ : ∀ x, (β₁ x).1 < r₁) (h₂ : ∀ x, (β₂ x).1 < r₁) :
    extendMat E β₁ β₂ = E (restrictSub β₁ h₁) (restrictSub β₂ h₂) := by
  rw [extendMat, of_apply, dite_eq_left h₁, dite_eq_left h₂]

private lemma extendMat_apply_zero_left {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : WeightedSimplicialComplex V} {𝕜 : Type*} [Zero 𝕜] {r₁ r₂ : ℕ} {i : V}
    (E : Matrix (Ω.IncidentCopy i → Fin r₁) (Ω.IncidentCopy i → Fin r₁) 𝕜)
    {β₁ β₂ : Ω.IncidentCopy i → Fin r₂} (h₁ : ¬ ∀ x, (β₁ x).1 < r₁) :
    extendMat E β₁ β₂ = 0 := by
  rw [extendMat, of_apply, dite_eq_right h₁]

private lemma extendMat_apply_zero_right {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : WeightedSimplicialComplex V} {𝕜 : Type*} [Zero 𝕜] {r₁ r₂ : ℕ} {i : V}
    (E : Matrix (Ω.IncidentCopy i → Fin r₁) (Ω.IncidentCopy i → Fin r₁) 𝕜)
    {β₁ β₂ : Ω.IncidentCopy i → Fin r₂} (h₂ : ¬ ∀ x, (β₂ x).1 < r₁) :
    extendMat E β₁ β₂ = 0 := by
  by_cases h₁ : ∀ x, (β₁ x).1 < r₁
  · rw [extendMat, of_apply, dite_eq_left h₁, dite_eq_right h₂]
  · exact extendMat_apply_zero_left E h₁

private lemma posSemidef_extendMat {V : Type*} [Fintype V] [DecidableEq V]
    {Ω : WeightedSimplicialComplex V} {𝕜 : Type*} [RCLike 𝕜] {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    {i : V} {E : Matrix (Ω.IncidentCopy i → Fin r₁) (Ω.IncidentCopy i → Fin r₁) 𝕜}
    (hE : E.PosSemidef) : (extendMat (r₂ := r₂) E).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · ext β₁ β₂; rw [conjTranspose_apply]
    by_cases h₁ : ∀ x, (β₁ x).1 < r₁ <;> by_cases h₂ : ∀ x, (β₂ x).1 < r₁
    · rw [extendMat_apply_lt _ h₂ h₁, extendMat_apply_lt _ h₁ h₂]
      exact congr_fun₂ hE.isHermitian.eq (restrictSub β₁ h₁) (restrictSub β₂ h₂)
    · rw [extendMat_apply_zero_left _ h₂, extendMat_apply_zero_right _ h₂, star_zero]
    · rw [extendMat_apply_zero_right _ h₁, extendMat_apply_zero_left _ h₁, star_zero]
    · rw [extendMat_apply_zero_left _ h₂, extendMat_apply_zero_left _ h₁, star_zero]
  · let z₀ : (Ω.IncidentCopy i → Fin r₁) → 𝕜 := fun β ↦ z (Fin.castLE hle ∘ β)
    have hdot : star z ⬝ᵥ (extendMat (r₂ := r₂) E *ᵥ z) = star z₀ ⬝ᵥ (E *ᵥ z₀) := by
      simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
      have hrow : ∀ β₁ : Ω.IncidentCopy i → Fin r₂,
          (∑ β₂, star (z β₁) * (extendMat (r₂ := r₂) E β₁ β₂ * z β₂)) =
          if h₁ : ∀ x, (β₁ x).1 < r₁ then
            ∑ β₂ : Ω.IncidentCopy i → Fin r₂,
              if h₂ : ∀ x, (β₂ x).1 < r₁ then
                star (z β₁) * (E (restrictSub β₁ h₁) (restrictSub β₂ h₂) * z β₂)
              else 0
          else 0 := by
        intro β₁
        by_cases h₁ : ∀ x, (β₁ x).1 < r₁
        · rw [dite_eq_left h₁]
          refine Finset.sum_congr rfl fun β₂ _ ↦ ?_
          by_cases h₂ : ∀ x, (β₂ x).1 < r₁
          · rw [dite_eq_left h₂, extendMat_apply_lt _ h₁ h₂]
          · rw [dite_eq_right h₂, extendMat_apply_zero_right _ h₂, zero_mul, mul_zero]
        · rw [dite_eq_right h₁]
          exact Finset.sum_eq_zero fun β₂ _ ↦ by
            rw [extendMat_apply_zero_left _ h₁, zero_mul, mul_zero]
      simp_rw [hrow]
      rw [sum_finFun_dite hle]
      refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
      rw [sum_finFun_dite hle]; rfl
    rw [hdot]; exact hE.dotProduct_mulVec_nonneg z₀

private lemma prod_rpow_inv_card_rclike {V 𝕜 : Type*} [Fintype V] [Nonempty V] [RCLike 𝕜]
    {c : ℝ} (hc : 0 < c) :
    ∏ _i : V, ((c ^ (1 / (Fintype.card V : ℝ)) : ℝ) : 𝕜) = ((c : ℝ) : 𝕜) := by
  rw [← RCLike.ofReal_prod, Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
    ← Real.rpow_mul hc.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    Real.rpow_one]

private lemma iff_of_pos_rclike {α 𝕜 : Type*} [RCLike 𝕜] [MulAction 𝕜 α] (P : α → Prop)
    (hsmul : ∀ {c : ℝ} {x : α}, 0 < c → P x → P (((c : ℝ) : 𝕜) • x))
    {c : ℝ} (hc : 0 < c) {x : α} : P (((c : ℝ) : 𝕜) • x) ↔ P x :=
  ⟨fun h ↦ by
    have h' := hsmul (inv_pos.mpr hc) h
    rwa [smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hc.ne',
      RCLike.ofReal_one, one_smul] at h',
   hsmul hc⟩

private lemma posSemidef_ones {ι : Type*} [Finite ι] :
    (Matrix.of fun _ _ : ι ↦ (1 : ℝ)).PosSemidef := by
  have := Fintype.ofFinite ι
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp) fun z ↦ ?_
  have hsq : star z ⬝ᵥ ((Matrix.of fun _ _ : ι ↦ (1 : ℝ)) *ᵥ z) =
      (∑ k, z k) * (∑ k, z k) := by simp [dotProduct, mulVec, ← Finset.sum_mul]
  rw [hsq]; exact mul_self_nonneg _

end Helpers

/-! ### 1. Heterogeneous `Ω`-Tensor Decomposition and Rank -/

section OmegaTensor

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Heterogeneous `Ω`-tensor decomposition of rank `r` for `T : (∀ i, α i) → R`. -/
def HasOmegaTensorDecomp (Ω : WeightedSimplicialComplex V) {α : V → Type*} {R : Type*}
    [CommSemiring R] (T : (∀ i, α i) → R) (r : ℕ) : Prop :=
  ∃ v : ∀ i : V, (Ω.IncidentCopy i → Fin r) → (α i → R),
    T = fun j ↦ ∑ α_idx : Ω.FacetCopy → Fin r, ∏ i : V, v i (Ω.restrict i α_idx) (j i)

/-- Definitional equation for `Matrix.HasOmegaTensorDecomp`. -/
theorem hasOmegaTensorDecomp_def (Ω : WeightedSimplicialComplex V) {α : V → Type*} {R : Type*}
    [CommSemiring R] (T : (∀ i, α i) → R) :
    HasOmegaTensorDecomp Ω T = fun r ↦
      ∃ v : ∀ i : V, (Ω.IncidentCopy i → Fin r) → (α i → R),
        T = fun j ↦ ∑ α_idx : Ω.FacetCopy → Fin r, ∏ i : V, v i (Ω.restrict i α_idx) (j i) := by
  rfl

/-- Characterization of `Matrix.HasOmegaTensorDecomp`. -/
@[simp, grind =]
theorem hasOmegaTensorDecomp_iff (Ω : WeightedSimplicialComplex V) {α : V → Type*} {R : Type*}
    [CommSemiring R] (T : (∀ i, α i) → R) (r : ℕ) :
    HasOmegaTensorDecomp Ω T r ↔
      ∃ v : ∀ i : V, (Ω.IncidentCopy i → Fin r) → (α i → R),
        T = fun j ↦ ∑ α_idx : Ω.FacetCopy → Fin r, ∏ i : V, v i (Ω.restrict i α_idx) (j i) := by
  rfl

/-- Extended (`ℕ∞`-valued) `Ω`-tensor rank of `T : (∀ i, α i) → R`. -/
noncomputable def eOmegaTensorRank (Ω : WeightedSimplicialComplex V) {α : V → Type*}
    {R : Type*} [CommSemiring R] (T : (∀ i, α i) → R) : ℕ∞ :=
  sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ HasOmegaTensorDecomp Ω T m}

/-- Definitional equation for `Matrix.eOmegaTensorRank`. -/
theorem eOmegaTensorRank_def (Ω : WeightedSimplicialComplex V) {α : V → Type*} {R : Type*}
    [CommSemiring R] (T : (∀ i, α i) → R) :
    eOmegaTensorRank Ω T = sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ HasOmegaTensorDecomp Ω T m} := by rfl

end OmegaTensor

/-! ### 2. Six `(Ω, G)` Decomposition Predicates and Ranks -/

section OmegaGDefs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Type*} [Group G]
variable {Ω : WeightedSimplicialComplex V}

/-- Equivariant `(Ω, G)` decomposition of rank `r` for `T : (V → ι) → R`. -/
def HasOmegaGDecomp (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    (T : (V → ι) → R) (r : ℕ) : Prop :=
  ∃ v : ∀ i : V, (Ω.IncidentCopy i → Fin r) → (ι → R),
    (∀ g i β, v (A.actV g i) (A.actIncidentFun g β) = v i β) ∧
      T = fun j ↦ ∑ α_idx : Ω.FacetCopy → Fin r, ∏ i : V, v i (Ω.restrict i α_idx) (j i)

/-- Definitional equation for `Matrix.HasOmegaGDecomp`. -/
theorem hasOmegaGDecomp_def (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    (T : (V → ι) → R) :
    HasOmegaGDecomp A T = fun r ↦
      ∃ v : ∀ i : V, (Ω.IncidentCopy i → Fin r) → (ι → R),
        (∀ g i β, v (A.actV g i) (A.actIncidentFun g β) = v i β) ∧
          T = fun j ↦ ∑ α_idx : Ω.FacetCopy → Fin r, ∏ i : V, v i (Ω.restrict i α_idx) (j i) := by
  rfl

/-- Characterization of `Matrix.HasOmegaGDecomp`. -/
@[simp, grind =]
theorem hasOmegaGDecomp_iff (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    (T : (V → ι) → R) (r : ℕ) :
    HasOmegaGDecomp A T r ↔
      ∃ v : ∀ i : V, (Ω.IncidentCopy i → Fin r) → (ι → R),
        (∀ g i β, v (A.actV g i) (A.actIncidentFun g β) = v i β) ∧
          T = fun j ↦ ∑ α_idx : Ω.FacetCopy → Fin r, ∏ i : V, v i (Ω.restrict i α_idx) (j i) := by
  rfl

/-- Nonnegative equivariant `(Ω, G)` decomposition of rank `r` for `T : (V → ι) → R`. -/
def HasNonnegOmegaGDecomp (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R] [PartialOrder R]
    (T : (V → ι) → R) (r : ℕ) : Prop :=
  ∃ v : ∀ i : V, (Ω.IncidentCopy i → Fin r) → (ι → R),
    (∀ g i β, v (A.actV g i) (A.actIncidentFun g β) = v i β) ∧ (∀ i β k, 0 ≤ v i β k) ∧
      T = fun j ↦ ∑ α_idx : Ω.FacetCopy → Fin r, ∏ i : V, v i (Ω.restrict i α_idx) (j i)

/-- Definitional equation for `Matrix.HasNonnegOmegaGDecomp`. -/
theorem hasNonnegOmegaGDecomp_def (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    [PartialOrder R] (T : (V → ι) → R) :
    HasNonnegOmegaGDecomp A T = fun r ↦
      ∃ v : ∀ i : V, (Ω.IncidentCopy i → Fin r) → (ι → R),
        (∀ g i β, v (A.actV g i) (A.actIncidentFun g β) = v i β) ∧ (∀ i β k, 0 ≤ v i β k) ∧
          T = fun j ↦ ∑ α_idx : Ω.FacetCopy → Fin r, ∏ i : V, v i (Ω.restrict i α_idx) (j i) := by
  rfl

/-- Characterization of `Matrix.HasNonnegOmegaGDecomp`. -/
@[simp, grind =]
theorem hasNonnegOmegaGDecomp_iff (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    [PartialOrder R] (T : (V → ι) → R) (r : ℕ) :
    HasNonnegOmegaGDecomp A T r ↔
      ∃ v : ∀ i : V, (Ω.IncidentCopy i → Fin r) → (ι → R),
        (∀ g i β, v (A.actV g i) (A.actIncidentFun g β) = v i β) ∧ (∀ i β k, 0 ≤ v i β k) ∧
          T = fun j ↦ ∑ α_idx : Ω.FacetCopy → Fin r, ∏ i : V, v i (Ω.restrict i α_idx) (j i) := by
  rfl

/-- Positive semidefinite equivariant `(Ω, G)` decomposition of rank `r` for `T : (V → ι) → 𝕜`. -/
def HasPSDOmegaGDecomp (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (T : (V → ι) → 𝕜) (r : ℕ) : Prop :=
  ∃ E : ∀ i : V, ι → Matrix (Ω.IncidentCopy i → Fin r) (Ω.IncidentCopy i → Fin r) 𝕜,
    (∀ i j, (E i j).PosSemidef) ∧
    (∀ g i j β β',
      E (A.actV g i) j (A.actIncidentFun g β) (A.actIncidentFun g β') = E i j β β') ∧
    ∀ j, T j = ∑ α₁ : Ω.FacetCopy → Fin r, ∑ α₂ : Ω.FacetCopy → Fin r,
      ∏ i : V, E i (j i) (Ω.restrict i α₁) (Ω.restrict i α₂)

/-- Definitional equation for `Matrix.HasPSDOmegaGDecomp`. -/
theorem hasPSDOmegaGDecomp_def (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (T : (V → ι) → 𝕜) :
    HasPSDOmegaGDecomp A T = fun r ↦
      ∃ E : ∀ i : V, ι → Matrix (Ω.IncidentCopy i → Fin r) (Ω.IncidentCopy i → Fin r) 𝕜,
        (∀ i j, (E i j).PosSemidef) ∧
        (∀ g i j β β',
          E (A.actV g i) j (A.actIncidentFun g β) (A.actIncidentFun g β') = E i j β β') ∧
        ∀ j, T j = ∑ α₁ : Ω.FacetCopy → Fin r, ∑ α₂ : Ω.FacetCopy → Fin r,
          ∏ i : V, E i (j i) (Ω.restrict i α₁) (Ω.restrict i α₂) := by rfl

/-- Characterization of `Matrix.HasPSDOmegaGDecomp`. -/
@[simp, grind =]
theorem hasPSDOmegaGDecomp_iff (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (T : (V → ι) → 𝕜) (r : ℕ) :
    HasPSDOmegaGDecomp A T r ↔
      ∃ E : ∀ i : V, ι → Matrix (Ω.IncidentCopy i → Fin r) (Ω.IncidentCopy i → Fin r) 𝕜,
        (∀ i j, (E i j).PosSemidef) ∧
        (∀ g i j β β',
          E (A.actV g i) j (A.actIncidentFun g β) (A.actIncidentFun g β') = E i j β β') ∧
        ∀ j, T j = ∑ α₁ : Ω.FacetCopy → Fin r, ∑ α₂ : Ω.FacetCopy → Fin r,
          ∏ i : V, E i (j i) (Ω.restrict i α₁) (Ω.restrict i α₂) := by rfl

/-- Matrix-valued equivariant `(Ω, G)` decomposition of rank `r`. -/
def HasMatOmegaGDecomp (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    (ρ : Matrix (V → ι) (V → ι) R) (r : ℕ) : Prop :=
  ∃ M : ∀ i : V, (Ω.IncidentCopy i → Fin r) → Matrix ι ι R,
    (∀ g i β, M (A.actV g i) (A.actIncidentFun g β) = M i β) ∧
      ρ = ∑ α_idx : Ω.FacetCopy → Fin r, Matrix.piKronecker (fun i ↦ M i (Ω.restrict i α_idx))

/-- Definitional equation for `Matrix.HasMatOmegaGDecomp`. -/
theorem hasMatOmegaGDecomp_def (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    (ρ : Matrix (V → ι) (V → ι) R) :
    HasMatOmegaGDecomp A ρ = fun r ↦
      ∃ M : ∀ i : V, (Ω.IncidentCopy i → Fin r) → Matrix ι ι R,
        (∀ g i β, M (A.actV g i) (A.actIncidentFun g β) = M i β) ∧
          ρ = ∑ α_idx : Ω.FacetCopy → Fin r,
            Matrix.piKronecker (fun i ↦ M i (Ω.restrict i α_idx)) := by rfl

/-- Characterization of `Matrix.HasMatOmegaGDecomp`. -/
@[simp, grind =]
theorem hasMatOmegaGDecomp_iff (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    (ρ : Matrix (V → ι) (V → ι) R) (r : ℕ) :
    HasMatOmegaGDecomp A ρ r ↔
      ∃ M : ∀ i : V, (Ω.IncidentCopy i → Fin r) → Matrix ι ι R,
        (∀ g i β, M (A.actV g i) (A.actIncidentFun g β) = M i β) ∧
          ρ = ∑ α_idx : Ω.FacetCopy → Fin r,
            Matrix.piKronecker (fun i ↦ M i (Ω.restrict i α_idx)) := by rfl

/-- Separable PSD equivariant `(Ω, G)` decomposition of rank `r`. -/
def HasSepOmegaGDecomp (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) (r : ℕ) : Prop :=
  ∃ M : ∀ i : V, (Ω.IncidentCopy i → Fin r) → Matrix ι ι 𝕜,
    (∀ g i β, M (A.actV g i) (A.actIncidentFun g β) = M i β) ∧ (∀ i β, (M i β).PosSemidef) ∧
      ρ = ∑ α_idx : Ω.FacetCopy → Fin r, Matrix.piKronecker (fun i ↦ M i (Ω.restrict i α_idx))

/-- Definitional equation for `Matrix.HasSepOmegaGDecomp`. -/
theorem hasSepOmegaGDecomp_def (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) :
    HasSepOmegaGDecomp A ρ = fun r ↦
      ∃ M : ∀ i : V, (Ω.IncidentCopy i → Fin r) → Matrix ι ι 𝕜,
        (∀ g i β, M (A.actV g i) (A.actIncidentFun g β) = M i β) ∧
        (∀ i β, (M i β).PosSemidef) ∧
          ρ = ∑ α_idx : Ω.FacetCopy → Fin r,
            Matrix.piKronecker (fun i ↦ M i (Ω.restrict i α_idx)) := by rfl

/-- Characterization of `Matrix.HasSepOmegaGDecomp`. -/
@[simp, grind =]
theorem hasSepOmegaGDecomp_iff (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) (r : ℕ) :
    HasSepOmegaGDecomp A ρ r ↔
      ∃ M : ∀ i : V, (Ω.IncidentCopy i → Fin r) → Matrix ι ι 𝕜,
        (∀ g i β, M (A.actV g i) (A.actIncidentFun g β) = M i β) ∧
        (∀ i β, (M i β).PosSemidef) ∧
          ρ = ∑ α_idx : Ω.FacetCopy → Fin r,
            Matrix.piKronecker (fun i ↦ M i (Ω.restrict i α_idx)) := by rfl

/-- Purification equivariant `(Ω, G)` decomposition of rank `r`, factoring `ρ = L * Lᴴ`. -/
def HasPuriOmegaGDecomp (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) (r : ℕ) : Prop :=
  ∃ (d' : ℕ) (Lfac : ∀ i : V, (Ω.IncidentCopy i → Fin r) → Matrix ι (Fin d') 𝕜),
    (∀ g i β, Lfac (A.actV g i) (A.actIncidentFun g β) = Lfac i β) ∧
      ρ = (∑ α_idx : Ω.FacetCopy → Fin r,
          Matrix.piIsometry (fun i ↦ Lfac i (Ω.restrict i α_idx))) *
        (∑ α_idx : Ω.FacetCopy → Fin r,
          Matrix.piIsometry (fun i ↦ Lfac i (Ω.restrict i α_idx)))ᴴ

/-- Definitional equation for `Matrix.HasPuriOmegaGDecomp`. -/
theorem hasPuriOmegaGDecomp_def (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) :
    HasPuriOmegaGDecomp A ρ = fun r ↦
      ∃ (d' : ℕ) (Lfac : ∀ i : V, (Ω.IncidentCopy i → Fin r) → Matrix ι (Fin d') 𝕜),
        (∀ g i β, Lfac (A.actV g i) (A.actIncidentFun g β) = Lfac i β) ∧
          ρ = (∑ α_idx : Ω.FacetCopy → Fin r,
              Matrix.piIsometry (fun i ↦ Lfac i (Ω.restrict i α_idx))) *
            (∑ α_idx : Ω.FacetCopy → Fin r,
              Matrix.piIsometry (fun i ↦ Lfac i (Ω.restrict i α_idx)))ᴴ := by rfl

/-- Characterization of `Matrix.HasPuriOmegaGDecomp`. -/
@[simp, grind =]
theorem hasPuriOmegaGDecomp_iff (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) (r : ℕ) :
    HasPuriOmegaGDecomp A ρ r ↔
      ∃ (d' : ℕ) (Lfac : ∀ i : V, (Ω.IncidentCopy i → Fin r) → Matrix ι (Fin d') 𝕜),
        (∀ g i β, Lfac (A.actV g i) (A.actIncidentFun g β) = Lfac i β) ∧
          ρ = (∑ α_idx : Ω.FacetCopy → Fin r,
              Matrix.piIsometry (fun i ↦ Lfac i (Ω.restrict i α_idx))) *
            (∑ α_idx : Ω.FacetCopy → Fin r,
              Matrix.piIsometry (fun i ↦ Lfac i (Ω.restrict i α_idx)))ᴴ := by rfl

/-- Extended `(Ω, G)` tensor rank in `ℕ∞`. -/
noncomputable def eOmegaGRank (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    (T : (V → ι) → R) : ℕ∞ :=
  sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ HasOmegaGDecomp A T m}

/-- Definitional equation for `Matrix.eOmegaGRank`. -/
theorem eOmegaGRank_def (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R] (T : (V → ι) → R) :
    eOmegaGRank A T = sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ HasOmegaGDecomp A T m} := by rfl

/-- Extended nonnegative `(Ω, G)` tensor rank in `ℕ∞`. -/
noncomputable def eNonnegOmegaGRank (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    [PartialOrder R] (T : (V → ι) → R) : ℕ∞ :=
  sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ HasNonnegOmegaGDecomp A T m}

/-- Definitional equation for `Matrix.eNonnegOmegaGRank`. -/
theorem eNonnegOmegaGRank_def (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R] [PartialOrder R]
    (T : (V → ι) → R) :
    eNonnegOmegaGRank A T = sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ HasNonnegOmegaGDecomp A T m} := by
  rfl

/-- Extended PSD `(Ω, G)` tensor rank in `ℕ∞`. -/
noncomputable def ePSDOmegaGRank (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (T : (V → ι) → 𝕜) : ℕ∞ :=
  sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ HasPSDOmegaGDecomp A T m}

/-- Definitional equation for `Matrix.ePSDOmegaGRank`. -/
theorem ePSDOmegaGRank_def (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜] (T : (V → ι) → 𝕜) :
    ePSDOmegaGRank A T = sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ HasPSDOmegaGDecomp A T m} := by rfl

/-- Extended matrix `(Ω, G)` rank in `ℕ∞`. -/
noncomputable def eMatOmegaGRank (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    (ρ : Matrix (V → ι) (V → ι) R) : ℕ∞ :=
  sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ HasMatOmegaGDecomp A ρ m}

/-- Definitional equation for `Matrix.eMatOmegaGRank`. -/
theorem eMatOmegaGRank_def (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    (ρ : Matrix (V → ι) (V → ι) R) :
    eMatOmegaGRank A ρ = sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ HasMatOmegaGDecomp A ρ m} := by rfl

/-- Extended separable `(Ω, G)` rank in `ℕ∞`. -/
noncomputable def eSepOmegaGRank (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) : ℕ∞ :=
  sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ HasSepOmegaGDecomp A ρ m}

/-- Definitional equation for `Matrix.eSepOmegaGRank`. -/
theorem eSepOmegaGRank_def (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) :
    eSepOmegaGRank A ρ = sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ HasSepOmegaGDecomp A ρ m} := by rfl

/-- Extended purification `(Ω, G)` rank in `ℕ∞`. -/
noncomputable def ePuriOmegaGRank (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) : ℕ∞ :=
  sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ HasPuriOmegaGDecomp A ρ m}

/-- Definitional equation for `Matrix.ePuriOmegaGRank`. -/
theorem ePuriOmegaGRank_def (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) :
    ePuriOmegaGRank A ρ = sInf {s : ℕ∞ | ∃ m : ℕ, s = m ∧ HasPuriOmegaGDecomp A ρ m} := by rfl

end OmegaGDefs

/-! ### 3. Trivial Action Bridge, Rank Monotonicity, `ℕ∞` Thresholds, and Zero Elements -/

section Structural

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under the trivial group action, `HasOmegaGDecomp` coincides with `HasOmegaTensorDecomp`. -/
theorem hasOmegaTensorDecomp_iff_hasOmegaGDecomp_trivial (Ω : WeightedSimplicialComplex V)
    (G : Type*) [Group G] {ι R : Type*} [CommSemiring R] (T : (V → ι) → R) (r : ℕ) :
    HasOmegaTensorDecomp Ω T r ↔ HasOmegaGDecomp (trivialWSCAction G Ω) T r := by
  simp only [hasOmegaTensorDecomp_iff, hasOmegaGDecomp_iff]
  exact ⟨fun ⟨v, hT⟩ ↦ ⟨v, trivialWSCAction_equivariant Ω v, hT⟩, fun ⟨v, _, hT⟩ ↦ ⟨v, hT⟩⟩

/-- Under the trivial group action, `eOmegaGRank` coincides with `eOmegaTensorRank`. -/
theorem eOmegaTensorRank_eq_eOmegaGRank_trivial (Ω : WeightedSimplicialComplex V) (G : Type*)
    [Group G] {ι R : Type*} [CommSemiring R] (T : (V → ι) → R) :
    eOmegaTensorRank Ω T = eOmegaGRank (trivialWSCAction G Ω) T := by
  simp only [eOmegaTensorRank_def, eOmegaGRank_def,
    hasOmegaTensorDecomp_iff_hasOmegaGDecomp_trivial Ω G T]

/-- Monotonicity of `HasOmegaTensorDecomp` in `r` when `V` is nonempty. -/
theorem HasOmegaTensorDecomp.mono [Nonempty V] {Ω : WeightedSimplicialComplex V}
    {α : V → Type*} {R : Type*} [CommSemiring R] {T : (∀ i, α i) → R} {r₁ r₂ : ℕ}
    (h : HasOmegaTensorDecomp Ω T r₁) (hle : r₁ ≤ r₂) : HasOmegaTensorDecomp Ω T r₂ := by
  rcases (hasOmegaTensorDecomp_iff _ _ _).mp h with ⟨v, rfl⟩
  refine (hasOmegaTensorDecomp_iff _ _ _).mpr ⟨extendFac v, funext fun j ↦ ?_⟩
  exact (sum_prod_extendFac hle v (fun i f ↦ f (j i)) (fun _ ↦ rfl)).symm

variable {G : Type*} [Group G] {Ω : WeightedSimplicialComplex V}

/-- Monotonicity of `HasOmegaGDecomp` in `r` when `V` is nonempty. -/
theorem HasOmegaGDecomp.mono [Nonempty V] {A : WSCAction G Ω} {ι R : Type*} [CommSemiring R]
    {T : (V → ι) → R} {r₁ r₂ : ℕ} (h : HasOmegaGDecomp A T r₁) (hle : r₁ ≤ r₂) :
    HasOmegaGDecomp A T r₂ := by
  rcases (hasOmegaGDecomp_iff _ _ _).mp h with ⟨v, heq, rfl⟩
  refine (hasOmegaGDecomp_iff _ _ _).mpr
    ⟨extendFac v, extendFac_equivariant A heq, funext fun j ↦ ?_⟩
  exact (sum_prod_extendFac hle v (fun i f ↦ f (j i)) (fun _ ↦ rfl)).symm

/-- Monotonicity of `HasNonnegOmegaGDecomp` in `r` when `V` is nonempty. -/
theorem HasNonnegOmegaGDecomp.mono [Nonempty V] {A : WSCAction G Ω} {ι R : Type*}
    [CommSemiring R] [PartialOrder R] {T : (V → ι) → R} {r₁ r₂ : ℕ}
    (h : HasNonnegOmegaGDecomp A T r₁) (hle : r₁ ≤ r₂) : HasNonnegOmegaGDecomp A T r₂ := by
  classical
  rcases (hasNonnegOmegaGDecomp_iff _ _ _).mp h with ⟨v, heq, hnn, rfl⟩
  refine (hasNonnegOmegaGDecomp_iff _ _ _).mpr
    ⟨extendFac v, extendFac_equivariant A heq, fun i β k ↦ ?_, funext fun j ↦ ?_⟩
  · by_cases hlt : ∀ x, (β x).1 < r₁
    · rw [extendFac, dite_eq_left hlt]; exact hnn i _ k
    · rw [extendFac, dite_eq_right hlt]; rfl
  · exact (sum_prod_extendFac hle v (fun i f ↦ f (j i)) (fun _ ↦ rfl)).symm

/-- Monotonicity of `HasPSDOmegaGDecomp` in `r` when `V` is nonempty. -/
theorem HasPSDOmegaGDecomp.mono [Nonempty V] {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {T : (V → ι) → 𝕜} {r₁ r₂ : ℕ} (h : HasPSDOmegaGDecomp A T r₁) (hle : r₁ ≤ r₂) :
    HasPSDOmegaGDecomp A T r₂ := by
  classical
  rcases (hasPSDOmegaGDecomp_iff _ _ _).mp h with ⟨E, hpsd, heq, hT⟩
  refine (hasPSDOmegaGDecomp_iff _ _ _).mpr
    ⟨fun i k ↦ extendMat (r₂ := r₂) (E i k), fun i k ↦ posSemidef_extendMat hle (hpsd i k),
      fun g i k β₁ β₂ ↦ ?_, fun j ↦ ?_⟩
  · dsimp only
    by_cases h₁ : ∀ x, (β₁ x).1 < r₁ <;> by_cases h₂ : ∀ x, (β₂ x).1 < r₁
    · have h₁' := (forall_lt_actIncidentFun_iff A g β₁).mpr h₁
      have h₂' := (forall_lt_actIncidentFun_iff A g β₂).mpr h₂
      rw [extendMat_apply_lt _ h₁' h₂', extendMat_apply_lt _ h₁ h₂,
        restrictSub_actIncidentFun A g β₁ h₁ h₁', restrictSub_actIncidentFun A g β₂ h₂ h₂']
      exact heq g i k (restrictSub β₁ h₁) (restrictSub β₂ h₂)
    · have h₂' : ¬ ∀ y, (A.actIncidentFun g β₂ y).1 < r₁ :=
        mt (forall_lt_actIncidentFun_iff A g β₂).mp h₂
      rw [extendMat_apply_zero_right _ h₂', extendMat_apply_zero_right _ h₂]
    · have h₁' : ¬ ∀ y, (A.actIncidentFun g β₁ y).1 < r₁ :=
        mt (forall_lt_actIncidentFun_iff A g β₁).mp h₁
      rw [extendMat_apply_zero_left _ h₁', extendMat_apply_zero_left _ h₁]
    · have h₁' : ¬ ∀ y, (A.actIncidentFun g β₁ y).1 < r₁ :=
        mt (forall_lt_actIncidentFun_iff A g β₁).mp h₁
      rw [extendMat_apply_zero_left _ h₁', extendMat_apply_zero_left _ h₁]
  · rw [hT j]; symm
    refine finFun_sum_extend hle _ _ (fun α₁' hnot₁ ↦ ?_) (fun α₁ ↦ ?_)
    · obtain ⟨i, hi⟩ := exists_incident_ge_of_not_forall_lt hnot₁
      exact Finset.sum_eq_zero fun α₂' _ ↦ Finset.prod_eq_zero (Finset.mem_univ i)
        (extendMat_apply_zero_left _ hi)
    · refine finFun_sum_extend hle _ _ (fun α₂' hnot₂ ↦ ?_) (fun α₂ ↦ ?_)
      · obtain ⟨i, hi⟩ := exists_incident_ge_of_not_forall_lt hnot₂
        exact Finset.prod_eq_zero (Finset.mem_univ i) (extendMat_apply_zero_right _ hi)
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have h₁ : ∀ x, (Ω.restrict i (Fin.castLE hle ∘ α₁) x).1 < r₁ := fun x ↦ by
          rw [Ω.restrict_apply]; exact (α₁ x.1).isLt
        have h₂ : ∀ x, (Ω.restrict i (Fin.castLE hle ∘ α₂) x).1 < r₁ := fun x ↦ by
          rw [Ω.restrict_apply]; exact (α₂ x.1).isLt
        dsimp only
        rw [extendMat_apply_lt _ h₁ h₂, restrictSub_restrict, restrictSub_restrict]

/-- Monotonicity of `HasMatOmegaGDecomp` in `r` when `V` is nonempty. -/
theorem HasMatOmegaGDecomp.mono [Nonempty V] {A : WSCAction G Ω} {ι R : Type*} [CommSemiring R]
    {ρ : Matrix (V → ι) (V → ι) R} {r₁ r₂ : ℕ} (h : HasMatOmegaGDecomp A ρ r₁) (hle : r₁ ≤ r₂) :
    HasMatOmegaGDecomp A ρ r₂ := by
  rcases (hasMatOmegaGDecomp_iff _ _ _).mp h with ⟨M, heq, rfl⟩
  exact (hasMatOmegaGDecomp_iff _ _ _).mpr
    ⟨extendFac M, extendFac_equivariant A heq, (sum_piKronecker_extendFac hle M).symm⟩

/-- Monotonicity of `HasSepOmegaGDecomp` in `r` when `V` is nonempty. -/
theorem HasSepOmegaGDecomp.mono [Nonempty V] {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {ρ : Matrix (V → ι) (V → ι) 𝕜} {r₁ r₂ : ℕ} (h : HasSepOmegaGDecomp A ρ r₁) (hle : r₁ ≤ r₂) :
    HasSepOmegaGDecomp A ρ r₂ := by
  classical
  rcases (hasSepOmegaGDecomp_iff _ _ _).mp h with ⟨M, heq, hpsd, rfl⟩
  refine (hasSepOmegaGDecomp_iff _ _ _).mpr ⟨extendFac M, extendFac_equivariant A heq,
    fun i β ↦ ?_, (sum_piKronecker_extendFac hle M).symm⟩
  by_cases hlt : ∀ x, (β x).1 < r₁
  · rw [extendFac, dite_eq_left hlt]; exact hpsd i _
  · rw [extendFac, dite_eq_right hlt]; exact PosSemidef.zero

/-- Monotonicity of `HasPuriOmegaGDecomp` in `r` when `V` is nonempty. -/
theorem HasPuriOmegaGDecomp.mono [Nonempty V] {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {ρ : Matrix (V → ι) (V → ι) 𝕜} {r₁ r₂ : ℕ} (h : HasPuriOmegaGDecomp A ρ r₁) (hle : r₁ ≤ r₂) :
    HasPuriOmegaGDecomp A ρ r₂ := by
  rcases (hasPuriOmegaGDecomp_iff _ _ _).mp h with ⟨d', Lfac, heq, rfl⟩
  refine (hasPuriOmegaGDecomp_iff _ _ _).mpr
    ⟨d', extendFac Lfac, extendFac_equivariant A heq, ?_⟩
  have hL :
      (∑ α' : Ω.FacetCopy → Fin r₂,
        Matrix.piIsometry (fun i ↦ extendFac Lfac i (Ω.restrict i α'))) =
      ∑ α : Ω.FacetCopy → Fin r₁, Matrix.piIsometry (fun i ↦ Lfac i (Ω.restrict i α)) := by
    refine finFun_sum_extend hle _ _ (fun α' hnot ↦ ?_) (fun α ↦ ?_)
    · obtain ⟨i, hi⟩ := exists_incident_ge_of_not_forall_lt hnot
      ext σ τ; rw [piIsometry_apply, Matrix.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [extendFac_eq_zero_of_not Lfac hi, Matrix.zero_apply])
    · ext σ τ; simp only [piIsometry_apply, extendFac_restrict_castLE]
  rw [hL]

/-- Upper-bound equivalence for `eOmegaTensorRank` when `V` is nonempty. -/
theorem eOmegaTensorRank_le_iff [Nonempty V] (Ω : WeightedSimplicialComplex V) {α : V → Type*}
    {R : Type*} [CommSemiring R] (T : (∀ i, α i) → R) (r : ℕ) :
    eOmegaTensorRank Ω T ≤ (r : ℕ∞) ↔ HasOmegaTensorDecomp Ω T r :=
  sInf_natPred_le_iff fun _ _ hle h ↦ h.mono hle

/-- Upper-bound equivalence for `eOmegaGRank` when `V` is nonempty. -/
theorem eOmegaGRank_le_iff [Nonempty V] (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    (T : (V → ι) → R) (r : ℕ) :
    eOmegaGRank A T ≤ (r : ℕ∞) ↔ HasOmegaGDecomp A T r :=
  sInf_natPred_le_iff fun _ _ hle h ↦ h.mono hle

/-- Upper-bound equivalence for `eNonnegOmegaGRank` when `V` is nonempty. -/
theorem eNonnegOmegaGRank_le_iff [Nonempty V] (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    [PartialOrder R] (T : (V → ι) → R) (r : ℕ) :
    eNonnegOmegaGRank A T ≤ (r : ℕ∞) ↔ HasNonnegOmegaGDecomp A T r :=
  sInf_natPred_le_iff fun _ _ hle h ↦ h.mono hle

/-- Upper-bound equivalence for `ePSDOmegaGRank` when `V` is nonempty. -/
theorem ePSDOmegaGRank_le_iff [Nonempty V] (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (T : (V → ι) → 𝕜) (r : ℕ) :
    ePSDOmegaGRank A T ≤ (r : ℕ∞) ↔ HasPSDOmegaGDecomp A T r :=
  sInf_natPred_le_iff fun _ _ hle h ↦ h.mono hle

/-- Upper-bound equivalence for `eMatOmegaGRank` when `V` is nonempty. -/
theorem eMatOmegaGRank_le_iff [Nonempty V] (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    (ρ : Matrix (V → ι) (V → ι) R) (r : ℕ) :
    eMatOmegaGRank A ρ ≤ (r : ℕ∞) ↔ HasMatOmegaGDecomp A ρ r :=
  sInf_natPred_le_iff fun _ _ hle h ↦ h.mono hle

/-- Upper-bound equivalence for `eSepOmegaGRank` when `V` is nonempty. -/
theorem eSepOmegaGRank_le_iff [Nonempty V] (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) (r : ℕ) :
    eSepOmegaGRank A ρ ≤ (r : ℕ∞) ↔ HasSepOmegaGDecomp A ρ r :=
  sInf_natPred_le_iff fun _ _ hle h ↦ h.mono hle

/-- Upper-bound equivalence for `ePuriOmegaGRank` when `V` is nonempty. -/
theorem ePuriOmegaGRank_le_iff [Nonempty V] (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) (r : ℕ) :
    ePuriOmegaGRank A ρ ≤ (r : ℕ∞) ↔ HasPuriOmegaGDecomp A ρ r :=
  sInf_natPred_le_iff fun _ _ hle h ↦ h.mono hle

/-- When `V` is nonempty, `HasOmegaTensorDecomp Ω T 0` characterizes `T = 0`. -/
theorem hasOmegaTensorDecomp_zero_iff [Nonempty V] (Ω : WeightedSimplicialComplex V)
    {α : V → Type*} {R : Type*} [CommSemiring R] (T : (∀ i, α i) → R) :
    HasOmegaTensorDecomp Ω T 0 ↔ T = 0 := by
  have := isEmpty_facetCopy_to_fin_zero Ω
  exact ⟨fun h ↦ by rcases (hasOmegaTensorDecomp_iff _ _ _).mp h with ⟨_, rfl⟩; ext j; simp,
    fun h ↦ h ▸ (hasOmegaTensorDecomp_iff _ _ _).mpr ⟨fun _ _ _ ↦ 0, by ext j; simp⟩⟩

/-- When `V` is nonempty, `eOmegaTensorRank Ω T = 0 ↔ T = 0`. -/
@[simp, grind =]
theorem eOmegaTensorRank_eq_zero_iff [Nonempty V] (Ω : WeightedSimplicialComplex V)
    {α : V → Type*} {R : Type*} [CommSemiring R] (T : (∀ i, α i) → R) :
    eOmegaTensorRank Ω T = 0 ↔ T = 0 :=
  (sInf_natPred_zero_iff fun _ _ hle h ↦ h.mono hle).trans (hasOmegaTensorDecomp_zero_iff Ω T)

/-- When `V` is nonempty, `eOmegaTensorRank Ω 0 = 0`. -/
@[simp, grind =]
theorem eOmegaTensorRank_zero [Nonempty V] (Ω : WeightedSimplicialComplex V)
    {α : V → Type*} {R : Type*} [CommSemiring R] :
    eOmegaTensorRank Ω (0 : (∀ i, α i) → R) = 0 :=
  (eOmegaTensorRank_eq_zero_iff Ω 0).mpr rfl

/-- When `V` is nonempty, `HasOmegaGDecomp A T 0 ↔ T = 0`. -/
theorem hasOmegaGDecomp_zero_iff [Nonempty V] (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    (T : (V → ι) → R) : HasOmegaGDecomp A T 0 ↔ T = 0 := by
  have := isEmpty_facetCopy_to_fin_zero Ω
  exact ⟨fun h ↦ by rcases (hasOmegaGDecomp_iff _ _ _).mp h with ⟨_, _, rfl⟩; ext j; simp,
    fun h ↦ h ▸ (hasOmegaGDecomp_iff _ _ _).mpr ⟨fun _ _ _ ↦ 0, fun _ _ _ ↦ rfl, by ext j; simp⟩⟩

/-- When `V` is nonempty, `eOmegaGRank A T = 0 ↔ T = 0`. -/
@[simp, grind =]
theorem eOmegaGRank_eq_zero_iff [Nonempty V] (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    (T : (V → ι) → R) : eOmegaGRank A T = 0 ↔ T = 0 :=
  (sInf_natPred_zero_iff fun _ _ hle h ↦ h.mono hle).trans (hasOmegaGDecomp_zero_iff A T)

/-- When `V` is nonempty, `eOmegaGRank A 0 = 0`. -/
@[simp, grind =]
theorem eOmegaGRank_zero [Nonempty V] (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R] :
    eOmegaGRank A (0 : (V → ι) → R) = 0 :=
  (eOmegaGRank_eq_zero_iff A 0).mpr rfl

/-- When `V` is nonempty, `HasNonnegOmegaGDecomp A T 0 ↔ T = 0`. -/
theorem hasNonnegOmegaGDecomp_zero_iff [Nonempty V] (A : WSCAction G Ω) {ι R : Type*}
    [CommSemiring R] [PartialOrder R] (T : (V → ι) → R) :
    HasNonnegOmegaGDecomp A T 0 ↔ T = 0 := by
  have := isEmpty_facetCopy_to_fin_zero Ω
  exact ⟨fun h ↦ by rcases (hasNonnegOmegaGDecomp_iff _ _ _).mp h with ⟨_, _, _, rfl⟩; ext j; simp,
    fun h ↦ h ▸ (hasNonnegOmegaGDecomp_iff _ _ _).mpr
      ⟨fun _ _ _ ↦ 0, fun _ _ _ ↦ rfl, fun _ _ _ ↦ le_rfl, by ext j; simp⟩⟩

/-- When `V` is nonempty, `eNonnegOmegaGRank A T = 0 ↔ T = 0`. -/
@[simp, grind =]
theorem eNonnegOmegaGRank_eq_zero_iff [Nonempty V] (A : WSCAction G Ω) {ι R : Type*}
    [CommSemiring R] [PartialOrder R] (T : (V → ι) → R) :
    eNonnegOmegaGRank A T = 0 ↔ T = 0 :=
  (sInf_natPred_zero_iff fun _ _ hle h ↦ h.mono hle).trans (hasNonnegOmegaGDecomp_zero_iff A T)

/-- When `V` is nonempty, `eNonnegOmegaGRank A 0 = 0`. -/
@[simp, grind =]
theorem eNonnegOmegaGRank_zero [Nonempty V] (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    [PartialOrder R] : eNonnegOmegaGRank A (0 : (V → ι) → R) = 0 :=
  (eNonnegOmegaGRank_eq_zero_iff A 0).mpr rfl

/-- When `V` is nonempty, `HasPSDOmegaGDecomp A T 0 ↔ T = 0`. -/
theorem hasPSDOmegaGDecomp_zero_iff [Nonempty V] (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (T : (V → ι) → 𝕜) : HasPSDOmegaGDecomp A T 0 ↔ T = 0 := by
  have := isEmpty_facetCopy_to_fin_zero Ω
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ (hasPSDOmegaGDecomp_iff _ _ _).mpr
      ⟨fun _ _ ↦ 0, fun _ _ ↦ PosSemidef.zero, fun _ _ _ _ _ ↦ rfl, fun j ↦ by simp⟩⟩
  rcases (hasPSDOmegaGDecomp_iff _ _ _).mp h with ⟨_, _, _, hT⟩; ext j; simp [hT j]

/-- When `V` is nonempty, `ePSDOmegaGRank A T = 0 ↔ T = 0`. -/
@[simp, grind =]
theorem ePSDOmegaGRank_eq_zero_iff [Nonempty V] (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (T : (V → ι) → 𝕜) : ePSDOmegaGRank A T = 0 ↔ T = 0 :=
  (sInf_natPred_zero_iff fun _ _ hle h ↦ h.mono hle).trans (hasPSDOmegaGDecomp_zero_iff A T)

/-- When `V` is nonempty, `ePSDOmegaGRank A 0 = 0`. -/
@[simp, grind =]
theorem ePSDOmegaGRank_zero [Nonempty V] (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜] :
    ePSDOmegaGRank A (0 : (V → ι) → 𝕜) = 0 :=
  (ePSDOmegaGRank_eq_zero_iff A 0).mpr rfl

/-- When `V` is nonempty, `HasMatOmegaGDecomp A ρ 0 ↔ ρ = 0`. -/
theorem hasMatOmegaGDecomp_zero_iff [Nonempty V] (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    (ρ : Matrix (V → ι) (V → ι) R) : HasMatOmegaGDecomp A ρ 0 ↔ ρ = 0 := by
  have := isEmpty_facetCopy_to_fin_zero Ω
  exact ⟨fun h ↦ by rcases (hasMatOmegaGDecomp_iff _ _ _).mp h with ⟨_, _, rfl⟩; simp,
    fun h ↦ h ▸ (hasMatOmegaGDecomp_iff _ _ _).mpr ⟨fun _ _ ↦ 0, fun _ _ _ ↦ rfl, by simp⟩⟩

/-- When `V` is nonempty, `eMatOmegaGRank A ρ = 0 ↔ ρ = 0`. -/
@[simp, grind =]
theorem eMatOmegaGRank_eq_zero_iff [Nonempty V] (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    (ρ : Matrix (V → ι) (V → ι) R) : eMatOmegaGRank A ρ = 0 ↔ ρ = 0 :=
  (sInf_natPred_zero_iff fun _ _ hle h ↦ h.mono hle).trans (hasMatOmegaGDecomp_zero_iff A ρ)

/-- When `V` is nonempty, `eMatOmegaGRank A 0 = 0`. -/
@[simp, grind =]
theorem eMatOmegaGRank_zero [Nonempty V] (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R] :
    eMatOmegaGRank A (0 : Matrix (V → ι) (V → ι) R) = 0 :=
  (eMatOmegaGRank_eq_zero_iff A 0).mpr rfl

/-- When `V` is nonempty, `HasSepOmegaGDecomp A ρ 0 ↔ ρ = 0`. -/
theorem hasSepOmegaGDecomp_zero_iff [Nonempty V] (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) : HasSepOmegaGDecomp A ρ 0 ↔ ρ = 0 := by
  have := isEmpty_facetCopy_to_fin_zero Ω
  exact ⟨fun h ↦ by rcases (hasSepOmegaGDecomp_iff _ _ _).mp h with ⟨_, _, _, rfl⟩; simp,
    fun h ↦ h ▸ (hasSepOmegaGDecomp_iff _ _ _).mpr
      ⟨fun _ _ ↦ 0, fun _ _ _ ↦ rfl, fun _ _ ↦ PosSemidef.zero, by simp⟩⟩

/-- When `V` is nonempty, `eSepOmegaGRank A ρ = 0 ↔ ρ = 0`. -/
@[simp, grind =]
theorem eSepOmegaGRank_eq_zero_iff [Nonempty V] (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) : eSepOmegaGRank A ρ = 0 ↔ ρ = 0 :=
  (sInf_natPred_zero_iff fun _ _ hle h ↦ h.mono hle).trans (hasSepOmegaGDecomp_zero_iff A ρ)

/-- When `V` is nonempty, `eSepOmegaGRank A 0 = 0`. -/
@[simp, grind =]
theorem eSepOmegaGRank_zero [Nonempty V] (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜] :
    eSepOmegaGRank A (0 : Matrix (V → ι) (V → ι) 𝕜) = 0 :=
  (eSepOmegaGRank_eq_zero_iff A 0).mpr rfl

/-- When `V` is nonempty, `HasPuriOmegaGDecomp A ρ 0 ↔ ρ = 0`. -/
theorem hasPuriOmegaGDecomp_zero_iff [Nonempty V] (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) : HasPuriOmegaGDecomp A ρ 0 ↔ ρ = 0 := by
  have := isEmpty_facetCopy_to_fin_zero Ω
  exact ⟨fun h ↦ by rcases (hasPuriOmegaGDecomp_iff _ _ _).mp h with ⟨_, _, _, rfl⟩; simp,
    fun h ↦ h ▸ (hasPuriOmegaGDecomp_iff _ _ _).mpr ⟨0, fun _ _ ↦ 0, fun _ _ _ ↦ rfl, by simp⟩⟩

/-- When `V` is nonempty, `ePuriOmegaGRank A ρ = 0 ↔ ρ = 0`. -/
@[simp, grind =]
theorem ePuriOmegaGRank_eq_zero_iff [Nonempty V] (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) : ePuriOmegaGRank A ρ = 0 ↔ ρ = 0 :=
  (sInf_natPred_zero_iff fun _ _ hle h ↦ h.mono hle).trans (hasPuriOmegaGDecomp_zero_iff A ρ)

/-- When `V` is nonempty, `ePuriOmegaGRank A 0 = 0`. -/
@[simp, grind =]
theorem ePuriOmegaGRank_zero [Nonempty V] (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜] :
    ePuriOmegaGRank A (0 : Matrix (V → ι) (V → ι) 𝕜) = 0 :=
  (ePuriOmegaGRank_eq_zero_iff A 0).mpr rfl

end Structural

/-! ### 4. Inclusion Relations and Positivity Guarantees -/

section Inclusions

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Type*} [Group G]
variable {Ω : WeightedSimplicialComplex V}

/-- Every nonnegative `(Ω, G)` decomposition is an unconstrained `(Ω, G)` decomposition. -/
theorem HasNonnegOmegaGDecomp.hasOmegaGDecomp {A : WSCAction G Ω} {ι R : Type*}
    [CommSemiring R] [PartialOrder R] {T : (V → ι) → R} {r : ℕ}
    (h : HasNonnegOmegaGDecomp A T r) : HasOmegaGDecomp A T r := by
  rcases (hasNonnegOmegaGDecomp_iff _ _ _).mp h with ⟨v, heq, _, hT⟩
  exact (hasOmegaGDecomp_iff _ _ _).mpr ⟨v, heq, hT⟩

/-- Ordering between unconstrained and nonnegative `(Ω, G)` ranks. -/
theorem eOmegaGRank_le_eNonnegOmegaGRank (A : WSCAction G Ω) {ι R : Type*} [CommSemiring R]
    [PartialOrder R] (T : (V → ι) → R) : eOmegaGRank A T ≤ eNonnegOmegaGRank A T :=
  sInf_natPred_mono fun _ h ↦ h.hasOmegaGDecomp

/-- Any tensor admitting a PSD `(Ω, G)` decomposition is entrywise nonnegative. -/
theorem HasPSDOmegaGDecomp.nonneg {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {T : (V → ι) → 𝕜} {r : ℕ} (h : HasPSDOmegaGDecomp A T r) (j : V → ι) : 0 ≤ T j := by
  rcases (hasPSDOmegaGDecomp_iff _ _ _).mp h with ⟨E, hpsd, _, hT⟩
  have hsub := (PosSemidef.piKronecker fun i : V ↦ hpsd i (j i)).submatrix
    (fun (α : Ω.FacetCopy → Fin r) i ↦ Ω.restrict i α)
  simpa only [dotProduct, mulVec, Pi.one_apply, star_one, one_mul, mul_one,
    submatrix_apply, piKronecker_apply, ← hT j] using
    hsub.dotProduct_mulVec_nonneg (1 : (Ω.FacetCopy → Fin r) → 𝕜)

/-- Any tensor with finite `ePSDOmegaGRank` is entrywise nonnegative. -/
theorem nonneg_of_ePSDOmegaGRank_ne_top {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {T : (V → ι) → 𝕜} (hne : ePSDOmegaGRank A T ≠ ⊤) (j : V → ι) : 0 ≤ T j :=
  (ne_top_exists_natPred hne).choose_spec.nonneg j

/-- Every separable `(Ω, G)` decomposition is a matrix `(Ω, G)` decomposition. -/
theorem HasSepOmegaGDecomp.hasMatOmegaGDecomp {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {ρ : Matrix (V → ι) (V → ι) 𝕜} {r : ℕ} (h : HasSepOmegaGDecomp A ρ r) :
    HasMatOmegaGDecomp A ρ r := by
  rcases (hasSepOmegaGDecomp_iff _ _ _).mp h with ⟨M, heq, _, hρ⟩
  exact (hasMatOmegaGDecomp_iff _ _ _).mpr ⟨M, heq, hρ⟩

/-- Ordering between matrix and separable `(Ω, G)` ranks. -/
theorem eMatOmegaGRank_le_eSepOmegaGRank (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜]
    (ρ : Matrix (V → ι) (V → ι) 𝕜) : eMatOmegaGRank A ρ ≤ eSepOmegaGRank A ρ :=
  sInf_natPred_mono fun _ h ↦ h.hasMatOmegaGDecomp

/-- Any matrix admitting a separable `(Ω, G)` decomposition is positive semidefinite. -/
theorem HasSepOmegaGDecomp.posSemidef {A : WSCAction G Ω} {ι 𝕜 : Type*} [Finite ι] [RCLike 𝕜]
    {ρ : Matrix (V → ι) (V → ι) 𝕜} {r : ℕ} (h : HasSepOmegaGDecomp A ρ r) : ρ.PosSemidef := by
  rcases (hasSepOmegaGDecomp_iff _ _ _).mp h with ⟨M, _, hpsd, rfl⟩
  exact Matrix.posSemidef_sum Finset.univ fun α _ ↦
    PosSemidef.piKronecker fun i ↦ hpsd i (Ω.restrict i α)

/-- Any matrix with finite `eSepOmegaGRank` is positive semidefinite. -/
theorem posSemidef_of_eSepOmegaGRank_ne_top {A : WSCAction G Ω} {ι 𝕜 : Type*} [Finite ι]
    [RCLike 𝕜] {ρ : Matrix (V → ι) (V → ι) 𝕜} (hne : eSepOmegaGRank A ρ ≠ ⊤) :
    ρ.PosSemidef :=
  (ne_top_exists_natPred hne).choose_spec.posSemidef

/-- Any matrix admitting a purification `(Ω, G)` decomposition is positive semidefinite. -/
theorem HasPuriOmegaGDecomp.posSemidef {A : WSCAction G Ω} {ι 𝕜 : Type*} [Finite ι] [RCLike 𝕜]
    {ρ : Matrix (V → ι) (V → ι) 𝕜} {r : ℕ} (h : HasPuriOmegaGDecomp A ρ r) : ρ.PosSemidef := by
  rcases (hasPuriOmegaGDecomp_iff _ _ _).mp h with ⟨_, Lfac, _, rfl⟩
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Any matrix with finite `ePuriOmegaGRank` is positive semidefinite. -/
theorem posSemidef_of_ePuriOmegaGRank_ne_top {A : WSCAction G Ω} {ι 𝕜 : Type*} [Finite ι]
    [RCLike 𝕜] {ρ : Matrix (V → ι) (V → ι) 𝕜} (hne : ePuriOmegaGRank A ρ ≠ ⊤) :
    ρ.PosSemidef :=
  (ne_top_exists_natPred hne).choose_spec.posSemidef

end Inclusions

/-! ### 5. Positive Scalar Invariance via Uniform `|V|`-th Root Scaling -/

section Scaling

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {G : Type*} [Group G] {Ω : WeightedSimplicialComplex V}

/-- Positive real scaling preserves `HasOmegaTensorDecomp` over `[RCLike 𝕜]`. -/
theorem HasOmegaTensorDecomp.smul_of_pos {Ω : WeightedSimplicialComplex V} {α : V → Type*}
    {𝕜 : Type*} [RCLike 𝕜] {T : (∀ i, α i) → 𝕜} {r : ℕ} {c : ℝ} (hc : 0 < c)
    (h : HasOmegaTensorDecomp Ω T r) : HasOmegaTensorDecomp Ω (((c : ℝ) : 𝕜) • T) r := by
  rcases (hasOmegaTensorDecomp_iff _ _ _).mp h with ⟨v, rfl⟩
  refine (hasOmegaTensorDecomp_iff _ _ _).mpr
    ⟨fun i β a ↦ ((c ^ (1 / (Fintype.card V : ℝ)) : ℝ) : 𝕜) * v i β a, funext fun j ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α_idx _ ↦ by
    rw [Finset.prod_mul_distrib, prod_rpow_inv_card_rclike hc]

/-- Equivalence of `HasOmegaTensorDecomp` under positive real scaling over `[RCLike 𝕜]`. -/
theorem hasOmegaTensorDecomp_smul_iff_of_pos {Ω : WeightedSimplicialComplex V} {α : V → Type*}
    {𝕜 : Type*} [RCLike 𝕜] {T : (∀ i, α i) → 𝕜} {r : ℕ} {c : ℝ} (hc : 0 < c) :
    HasOmegaTensorDecomp Ω (((c : ℝ) : 𝕜) • T) r ↔ HasOmegaTensorDecomp Ω T r :=
  iff_of_pos_rclike (fun X ↦ HasOmegaTensorDecomp Ω X r) (fun hc h ↦ h.smul_of_pos hc) hc

/-- Invariance of `eOmegaTensorRank` under positive real scaling over `[RCLike 𝕜]`. -/
theorem eOmegaTensorRank_smul_of_pos (Ω : WeightedSimplicialComplex V) {α : V → Type*}
    {𝕜 : Type*} [RCLike 𝕜] {c : ℝ} (hc : 0 < c) (T : (∀ i, α i) → 𝕜) :
    eOmegaTensorRank Ω (((c : ℝ) : 𝕜) • T) = eOmegaTensorRank Ω T := by
  simp only [eOmegaTensorRank_def, hasOmegaTensorDecomp_smul_iff_of_pos hc]

/-- Equivalence of `HasOmegaTensorDecomp` under positive scaling over `ℝ`. -/
theorem hasOmegaTensorDecomp_smul_iff_of_pos_real {Ω : WeightedSimplicialComplex V} {α : V → Type*}
    {T : (∀ i, α i) → ℝ} {r : ℕ} {c : ℝ} (hc : 0 < c) :
    HasOmegaTensorDecomp Ω (c • T) r ↔ HasOmegaTensorDecomp Ω T r :=
  hasOmegaTensorDecomp_smul_iff_of_pos hc

/-- Invariance of `eOmegaTensorRank` under positive scaling over `ℝ`. -/
theorem eOmegaTensorRank_smul_of_pos_real (Ω : WeightedSimplicialComplex V) {α : V → Type*}
    {c : ℝ} (hc : 0 < c) (T : (∀ i, α i) → ℝ) :
    eOmegaTensorRank Ω (c • T) = eOmegaTensorRank Ω T :=
  eOmegaTensorRank_smul_of_pos Ω hc T

/-- Positive real scaling preserves `HasOmegaGDecomp` over `[RCLike 𝕜]`. -/
theorem HasOmegaGDecomp.smul_of_pos {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {T : (V → ι) → 𝕜} {r : ℕ} {c : ℝ} (hc : 0 < c) (h : HasOmegaGDecomp A T r) :
    HasOmegaGDecomp A (((c : ℝ) : 𝕜) • T) r := by
  rcases (hasOmegaGDecomp_iff _ _ _).mp h with ⟨v, heq, rfl⟩
  let s : 𝕜 := ((c ^ (1 / (Fintype.card V : ℝ)) : ℝ) : 𝕜)
  refine (hasOmegaGDecomp_iff _ _ _).mpr ⟨fun i β k ↦ s * v i β k,
    fun g i β ↦ by ext k; dsimp only; rw [heq g i β], funext fun j ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α_idx _ ↦ by
    rw [Finset.prod_mul_distrib, prod_rpow_inv_card_rclike hc]

/-- Equivalence of `HasOmegaGDecomp` under positive real scaling over `[RCLike 𝕜]`. -/
theorem hasOmegaGDecomp_smul_iff_of_pos {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {T : (V → ι) → 𝕜} {r : ℕ} {c : ℝ} (hc : 0 < c) :
    HasOmegaGDecomp A (((c : ℝ) : 𝕜) • T) r ↔ HasOmegaGDecomp A T r :=
  iff_of_pos_rclike (fun X ↦ HasOmegaGDecomp A X r) (fun hc h ↦ h.smul_of_pos hc) hc

/-- Invariance of `eOmegaGRank` under positive real scaling over `[RCLike 𝕜]`. -/
theorem eOmegaGRank_smul_of_pos (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜] {c : ℝ}
    (hc : 0 < c) (T : (V → ι) → 𝕜) :
    eOmegaGRank A (((c : ℝ) : 𝕜) • T) = eOmegaGRank A T := by
  simp only [eOmegaGRank_def, hasOmegaGDecomp_smul_iff_of_pos hc]

/-- Equivalence of `HasOmegaGDecomp` under positive scaling over `ℝ`. -/
theorem hasOmegaGDecomp_smul_iff_of_pos_real {A : WSCAction G Ω} {ι : Type*} {T : (V → ι) → ℝ}
    {r : ℕ} {c : ℝ} (hc : 0 < c) : HasOmegaGDecomp A (c • T) r ↔ HasOmegaGDecomp A T r :=
  hasOmegaGDecomp_smul_iff_of_pos hc

/-- Invariance of `eOmegaGRank` under positive scaling over `ℝ`. -/
theorem eOmegaGRank_smul_of_pos_real (A : WSCAction G Ω) {ι : Type*} {c : ℝ} (hc : 0 < c)
    (T : (V → ι) → ℝ) : eOmegaGRank A (c • T) = eOmegaGRank A T :=
  eOmegaGRank_smul_of_pos A hc T

/-- Positive real scaling preserves `HasNonnegOmegaGDecomp` over `[RCLike 𝕜]`. -/
theorem HasNonnegOmegaGDecomp.smul_of_pos {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {T : (V → ι) → 𝕜} {r : ℕ} {c : ℝ} (hc : 0 < c) (h : HasNonnegOmegaGDecomp A T r) :
    HasNonnegOmegaGDecomp A (((c : ℝ) : 𝕜) • T) r := by
  rcases (hasNonnegOmegaGDecomp_iff _ _ _).mp h with ⟨v, heq, hnn, rfl⟩
  let s : 𝕜 := ((c ^ (1 / (Fintype.card V : ℝ)) : ℝ) : 𝕜)
  have hs : 0 ≤ s := RCLike.ofReal_nonneg.mpr (Real.rpow_nonneg hc.le _)
  refine (hasNonnegOmegaGDecomp_iff _ _ _).mpr ⟨fun i β k ↦ s * v i β k,
    fun g i β ↦ by ext k; dsimp only; rw [heq g i β],
    fun i β k ↦ mul_nonneg hs (hnn i β k), funext fun j ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α_idx _ ↦ by
    rw [Finset.prod_mul_distrib, prod_rpow_inv_card_rclike hc]

/-- Equivalence of `HasNonnegOmegaGDecomp` under positive real scaling over `[RCLike 𝕜]`. -/
theorem hasNonnegOmegaGDecomp_smul_iff_of_pos {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {T : (V → ι) → 𝕜} {r : ℕ} {c : ℝ} (hc : 0 < c) :
    HasNonnegOmegaGDecomp A (((c : ℝ) : 𝕜) • T) r ↔ HasNonnegOmegaGDecomp A T r :=
  iff_of_pos_rclike (fun X ↦ HasNonnegOmegaGDecomp A X r) (fun hc h ↦ h.smul_of_pos hc) hc

/-- Invariance of `eNonnegOmegaGRank` under positive real scaling over `[RCLike 𝕜]`. -/
theorem eNonnegOmegaGRank_smul_of_pos (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜] {c : ℝ}
    (hc : 0 < c) (T : (V → ι) → 𝕜) :
    eNonnegOmegaGRank A (((c : ℝ) : 𝕜) • T) = eNonnegOmegaGRank A T := by
  simp only [eNonnegOmegaGRank_def, hasNonnegOmegaGDecomp_smul_iff_of_pos hc]

/-- Equivalence of `HasNonnegOmegaGDecomp` under positive scaling over `ℝ`. -/
theorem hasNonnegOmegaGDecomp_smul_iff_of_pos_real {A : WSCAction G Ω} {ι : Type*}
    {T : (V → ι) → ℝ} {r : ℕ} {c : ℝ} (hc : 0 < c) :
    HasNonnegOmegaGDecomp A (c • T) r ↔ HasNonnegOmegaGDecomp A T r :=
  hasNonnegOmegaGDecomp_smul_iff_of_pos hc

/-- Invariance of `eNonnegOmegaGRank` under positive scaling over `ℝ`. -/
theorem eNonnegOmegaGRank_smul_of_pos_real (A : WSCAction G Ω) {ι : Type*} {c : ℝ}
    (hc : 0 < c) (T : (V → ι) → ℝ) : eNonnegOmegaGRank A (c • T) = eNonnegOmegaGRank A T :=
  eNonnegOmegaGRank_smul_of_pos A hc T

/-- Positive real scaling preserves `HasPSDOmegaGDecomp` over `[RCLike 𝕜]`. -/
theorem HasPSDOmegaGDecomp.smul_of_pos {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {T : (V → ι) → 𝕜} {r : ℕ} {c : ℝ} (hc : 0 < c) (h : HasPSDOmegaGDecomp A T r) :
    HasPSDOmegaGDecomp A (((c : ℝ) : 𝕜) • T) r := by
  rcases (hasPSDOmegaGDecomp_iff _ _ _).mp h with ⟨E, hpsd, heq, hT⟩
  let s : 𝕜 := ((c ^ (1 / (Fintype.card V : ℝ)) : ℝ) : 𝕜)
  have hs : 0 ≤ s := RCLike.ofReal_nonneg.mpr (Real.rpow_nonneg hc.le _)
  refine (hasPSDOmegaGDecomp_iff _ _ _).mpr
    ⟨fun i k ↦ s • E i k, fun i k ↦ (hpsd i k).smul hs, fun g i k β β' ↦ ?_, fun j ↦ ?_⟩
  · dsimp only; rw [Matrix.smul_apply, Matrix.smul_apply, heq g i k β β']
  · simp only [Pi.smul_apply, smul_eq_mul, hT j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α₁ _ ↦ Finset.sum_congr rfl fun α₂ _ ↦ ?_
    simp_rw [Matrix.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, prod_rpow_inv_card_rclike hc]

/-- Equivalence of `HasPSDOmegaGDecomp` under positive real scaling over `[RCLike 𝕜]`. -/
theorem hasPSDOmegaGDecomp_smul_iff_of_pos {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {T : (V → ι) → 𝕜} {r : ℕ} {c : ℝ} (hc : 0 < c) :
    HasPSDOmegaGDecomp A (((c : ℝ) : 𝕜) • T) r ↔ HasPSDOmegaGDecomp A T r :=
  iff_of_pos_rclike (fun X ↦ HasPSDOmegaGDecomp A X r) (fun hc h ↦ h.smul_of_pos hc) hc

/-- Invariance of `ePSDOmegaGRank` under positive real scaling over `[RCLike 𝕜]`. -/
theorem ePSDOmegaGRank_smul_of_pos (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜] {c : ℝ}
    (hc : 0 < c) (T : (V → ι) → 𝕜) :
    ePSDOmegaGRank A (((c : ℝ) : 𝕜) • T) = ePSDOmegaGRank A T := by
  simp only [ePSDOmegaGRank_def, hasPSDOmegaGDecomp_smul_iff_of_pos hc]

/-- Equivalence of `HasPSDOmegaGDecomp` under positive scaling over `ℝ`. -/
theorem hasPSDOmegaGDecomp_smul_iff_of_pos_real {A : WSCAction G Ω} {ι : Type*}
    {T : (V → ι) → ℝ} {r : ℕ} {c : ℝ} (hc : 0 < c) :
    HasPSDOmegaGDecomp A (c • T) r ↔ HasPSDOmegaGDecomp A T r :=
  hasPSDOmegaGDecomp_smul_iff_of_pos hc

/-- Invariance of `ePSDOmegaGRank` under positive scaling over `ℝ`. -/
theorem ePSDOmegaGRank_smul_of_pos_real (A : WSCAction G Ω) {ι : Type*} {c : ℝ} (hc : 0 < c)
    (T : (V → ι) → ℝ) : ePSDOmegaGRank A (c • T) = ePSDOmegaGRank A T :=
  ePSDOmegaGRank_smul_of_pos A hc T

/-- Positive real scaling preserves `HasMatOmegaGDecomp` over `[RCLike 𝕜]`. -/
theorem HasMatOmegaGDecomp.smul_of_pos {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {ρ : Matrix (V → ι) (V → ι) 𝕜} {r : ℕ} {c : ℝ} (hc : 0 < c) (h : HasMatOmegaGDecomp A ρ r) :
    HasMatOmegaGDecomp A (((c : ℝ) : 𝕜) • ρ) r := by
  rcases (hasMatOmegaGDecomp_iff _ _ _).mp h with ⟨M, heq, rfl⟩
  let s : 𝕜 := ((c ^ (1 / (Fintype.card V : ℝ)) : ℝ) : 𝕜)
  refine (hasMatOmegaGDecomp_iff _ _ _).mpr
    ⟨fun i β ↦ s • M i β, fun g i β ↦ congrArg (s • ·) (heq g i β), ?_⟩
  ext σ τ
  simp only [Matrix.smul_apply, Matrix.sum_apply, piKronecker_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α_idx _ ↦ by
    rw [Finset.prod_mul_distrib, prod_rpow_inv_card_rclike hc]

/-- Equivalence of `HasMatOmegaGDecomp` under positive real scaling over `[RCLike 𝕜]`. -/
theorem hasMatOmegaGDecomp_smul_iff_of_pos {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {ρ : Matrix (V → ι) (V → ι) 𝕜} {r : ℕ} {c : ℝ} (hc : 0 < c) :
    HasMatOmegaGDecomp A (((c : ℝ) : 𝕜) • ρ) r ↔ HasMatOmegaGDecomp A ρ r :=
  iff_of_pos_rclike (fun X ↦ HasMatOmegaGDecomp A X r) (fun hc h ↦ h.smul_of_pos hc) hc

/-- Invariance of `eMatOmegaGRank` under positive real scaling over `[RCLike 𝕜]`. -/
theorem eMatOmegaGRank_smul_of_pos (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜] {c : ℝ}
    (hc : 0 < c) (ρ : Matrix (V → ι) (V → ι) 𝕜) :
    eMatOmegaGRank A (((c : ℝ) : 𝕜) • ρ) = eMatOmegaGRank A ρ := by
  simp only [eMatOmegaGRank_def, hasMatOmegaGDecomp_smul_iff_of_pos hc]

/-- Equivalence of `HasMatOmegaGDecomp` under positive scaling over `ℝ`. -/
theorem hasMatOmegaGDecomp_smul_iff_of_pos_real {A : WSCAction G Ω} {ι : Type*}
    {ρ : Matrix (V → ι) (V → ι) ℝ} {r : ℕ} {c : ℝ} (hc : 0 < c) :
    HasMatOmegaGDecomp A (c • ρ) r ↔ HasMatOmegaGDecomp A ρ r :=
  hasMatOmegaGDecomp_smul_iff_of_pos hc

/-- Invariance of `eMatOmegaGRank` under positive scaling over `ℝ`. -/
theorem eMatOmegaGRank_smul_of_pos_real (A : WSCAction G Ω) {ι : Type*} {c : ℝ} (hc : 0 < c)
    (ρ : Matrix (V → ι) (V → ι) ℝ) : eMatOmegaGRank A (c • ρ) = eMatOmegaGRank A ρ :=
  eMatOmegaGRank_smul_of_pos A hc ρ

/-- Positive real scaling preserves `HasSepOmegaGDecomp` over `[RCLike 𝕜]`. -/
theorem HasSepOmegaGDecomp.smul_of_pos {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {ρ : Matrix (V → ι) (V → ι) 𝕜} {r : ℕ} {c : ℝ} (hc : 0 < c) (h : HasSepOmegaGDecomp A ρ r) :
    HasSepOmegaGDecomp A (((c : ℝ) : 𝕜) • ρ) r := by
  rcases (hasSepOmegaGDecomp_iff _ _ _).mp h with ⟨M, heq, hpsd, rfl⟩
  let s : 𝕜 := ((c ^ (1 / (Fintype.card V : ℝ)) : ℝ) : 𝕜)
  have hs : 0 ≤ s := RCLike.ofReal_nonneg.mpr (Real.rpow_nonneg hc.le _)
  refine (hasSepOmegaGDecomp_iff _ _ _).mpr ⟨fun i β ↦ s • M i β,
    fun g i β ↦ congrArg (s • ·) (heq g i β), fun i β ↦ (hpsd i β).smul hs, ?_⟩
  ext σ τ
  simp only [Matrix.smul_apply, Matrix.sum_apply, piKronecker_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α_idx _ ↦ by
    rw [Finset.prod_mul_distrib, prod_rpow_inv_card_rclike hc]

/-- Equivalence of `HasSepOmegaGDecomp` under positive real scaling over `[RCLike 𝕜]`. -/
theorem hasSepOmegaGDecomp_smul_iff_of_pos {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {ρ : Matrix (V → ι) (V → ι) 𝕜} {r : ℕ} {c : ℝ} (hc : 0 < c) :
    HasSepOmegaGDecomp A (((c : ℝ) : 𝕜) • ρ) r ↔ HasSepOmegaGDecomp A ρ r :=
  iff_of_pos_rclike (fun X ↦ HasSepOmegaGDecomp A X r) (fun hc h ↦ h.smul_of_pos hc) hc

/-- Invariance of `eSepOmegaGRank` under positive real scaling over `[RCLike 𝕜]`. -/
theorem eSepOmegaGRank_smul_of_pos (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜] {c : ℝ}
    (hc : 0 < c) (ρ : Matrix (V → ι) (V → ι) 𝕜) :
    eSepOmegaGRank A (((c : ℝ) : 𝕜) • ρ) = eSepOmegaGRank A ρ := by
  simp only [eSepOmegaGRank_def, hasSepOmegaGDecomp_smul_iff_of_pos hc]

/-- Equivalence of `HasSepOmegaGDecomp` under positive scaling over `ℝ`. -/
theorem hasSepOmegaGDecomp_smul_iff_of_pos_real {A : WSCAction G Ω} {ι : Type*}
    {ρ : Matrix (V → ι) (V → ι) ℝ} {r : ℕ} {c : ℝ} (hc : 0 < c) :
    HasSepOmegaGDecomp A (c • ρ) r ↔ HasSepOmegaGDecomp A ρ r :=
  hasSepOmegaGDecomp_smul_iff_of_pos hc

/-- Invariance of `eSepOmegaGRank` under positive scaling over `ℝ`. -/
theorem eSepOmegaGRank_smul_of_pos_real (A : WSCAction G Ω) {ι : Type*} {c : ℝ} (hc : 0 < c)
    (ρ : Matrix (V → ι) (V → ι) ℝ) : eSepOmegaGRank A (c • ρ) = eSepOmegaGRank A ρ :=
  eSepOmegaGRank_smul_of_pos A hc ρ

/-- Positive real scaling preserves `HasPuriOmegaGDecomp` over `[RCLike 𝕜]`, scaling each site
factor by `(√c) ^ (1 / |V|)`. -/
theorem HasPuriOmegaGDecomp.smul_of_pos {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {ρ : Matrix (V → ι) (V → ι) 𝕜} {r : ℕ} {c : ℝ} (hc : 0 < c)
    (h : HasPuriOmegaGDecomp A ρ r) : HasPuriOmegaGDecomp A (((c : ℝ) : 𝕜) • ρ) r := by
  rcases (hasPuriOmegaGDecomp_iff _ _ _).mp h with ⟨d', Lfac, heq, rfl⟩
  let s : 𝕜 := (((Real.sqrt c) ^ (1 / (Fintype.card V : ℝ)) : ℝ) : 𝕜)
  let L := ∑ α_idx : Ω.FacetCopy → Fin r,
    Matrix.piIsometry (fun i ↦ Lfac i (Ω.restrict i α_idx))
  have hL' : (∑ α_idx : Ω.FacetCopy → Fin r,
        Matrix.piIsometry (fun i ↦ s • Lfac i (Ω.restrict i α_idx))) =
      ((Real.sqrt c : ℝ) : 𝕜) • L := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun α_idx _ ↦ ?_
    ext σ τ; simp only [piIsometry_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, prod_rpow_inv_card_rclike (Real.sqrt_pos.mpr hc)]
  refine (hasPuriOmegaGDecomp_iff _ _ _).mpr
    ⟨d', fun i β ↦ s • Lfac i β, fun g i β ↦ congrArg (s • ·) (heq g i β), ?_⟩
  change ((c : ℝ) : 𝕜) • (L * Lᴴ) = _
  rw [hL', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, Real.mul_self_sqrt hc.le]

/-- Equivalence of `HasPuriOmegaGDecomp` under positive real scaling over `[RCLike 𝕜]`. -/
theorem hasPuriOmegaGDecomp_smul_iff_of_pos {A : WSCAction G Ω} {ι 𝕜 : Type*} [RCLike 𝕜]
    {ρ : Matrix (V → ι) (V → ι) 𝕜} {r : ℕ} {c : ℝ} (hc : 0 < c) :
    HasPuriOmegaGDecomp A (((c : ℝ) : 𝕜) • ρ) r ↔ HasPuriOmegaGDecomp A ρ r :=
  iff_of_pos_rclike (fun X ↦ HasPuriOmegaGDecomp A X r) (fun hc h ↦ h.smul_of_pos hc) hc

/-- Invariance of `ePuriOmegaGRank` under positive real scaling over `[RCLike 𝕜]`. -/
theorem ePuriOmegaGRank_smul_of_pos (A : WSCAction G Ω) {ι 𝕜 : Type*} [RCLike 𝕜] {c : ℝ}
    (hc : 0 < c) (ρ : Matrix (V → ι) (V → ι) 𝕜) :
    ePuriOmegaGRank A (((c : ℝ) : 𝕜) • ρ) = ePuriOmegaGRank A ρ := by
  simp only [ePuriOmegaGRank_def, hasPuriOmegaGDecomp_smul_iff_of_pos hc]

/-- Equivalence of `HasPuriOmegaGDecomp` under positive scaling over `ℝ`. -/
theorem hasPuriOmegaGDecomp_smul_iff_of_pos_real {A : WSCAction G Ω} {ι : Type*}
    {ρ : Matrix (V → ι) (V → ι) ℝ} {r : ℕ} {c : ℝ} (hc : 0 < c) :
    HasPuriOmegaGDecomp A (c • ρ) r ↔ HasPuriOmegaGDecomp A ρ r :=
  hasPuriOmegaGDecomp_smul_iff_of_pos hc

/-- Invariance of `ePuriOmegaGRank` under positive scaling over `ℝ`. -/
theorem ePuriOmegaGRank_smul_of_pos_real (A : WSCAction G Ω) {ι : Type*} {c : ℝ} (hc : 0 < c)
    (ρ : Matrix (V → ι) (V → ι) ℝ) : ePuriOmegaGRank A (c • ρ) = ePuriOmegaGRank A ρ :=
  ePuriOmegaGRank_smul_of_pos A hc ρ

end Scaling

/-! ### 6. Bridges to `Matrix.IsCPDecomp` and `Matrix.eCPRank` on `fullSimplexWSC` -/

section CPBridge

/-- On `fullSimplexWSC (Fin n)` with `0 < n`, `HasOmegaTensorDecomp` coincides with
`Matrix.IsCPDecomp`. -/
theorem hasOmegaTensorDecomp_fullSimplexWSC_iff_isCPDecomp {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ}
    {R : Type*} [CommSemiring R] (T : ((k : Fin n) → Fin (d k)) → R) (r : ℕ) :
    HasOmegaTensorDecomp (fullSimplexWSC (Fin n)) T r ↔ IsCPDecomp T r := by
  rw [hasOmegaTensorDecomp_iff, isCPDecomp_iff_unweighted hn]
  let eF : ((fullSimplexWSC (Fin n)).FacetCopy → Fin r) ≃ Fin r :=
    Equiv.funUnique (fullSimplexWSC (Fin n)).FacetCopy (Fin r)
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun t k ↦ v k (fun _ ↦ t), funext fun j ↦ ?_⟩
    simp only [Finset.sum_apply, outerProd_apply]
    rw [← Equiv.sum_comp eF.symm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    congr 1; ext x; rw [WeightedSimplicialComplex.restrict_apply]; rfl
  · rintro ⟨u, rfl⟩
    refine ⟨fun k β ↦ u (β default) k, funext fun j ↦ ?_⟩
    simp only [Finset.sum_apply, outerProd_apply]
    rw [← Equiv.sum_comp eF.symm]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    simp [eF, WeightedSimplicialComplex.restrict_apply]

/-- On `fullSimplexWSC (Fin n)` with `0 < n`, `eOmegaTensorRank` equals `Matrix.eCPRank`. -/
theorem eOmegaTensorRank_fullSimplexWSC_eq_eCPRank {n : ℕ} (hn : 0 < n) {d : Fin n → ℕ}
    {R : Type*} [CommSemiring R] (T : ((k : Fin n) → Fin (d k)) → R) :
    eOmegaTensorRank (fullSimplexWSC (Fin n)) T = eCPRank T := by
  simp only [eOmegaTensorRank_def, eCPRank_def,
    hasOmegaTensorDecomp_fullSimplexWSC_iff_isCPDecomp hn]

/-- For any group `G` acting trivially on `fullSimplexWSC (Fin n)` (`0 < n`), `HasOmegaGDecomp`
coincides with `Matrix.IsCPDecomp`. -/
theorem hasOmegaGDecomp_trivial_fullSimplexWSC_iff_isCPDecomp (G : Type*) [Group G] {n d : ℕ}
    (hn : 0 < n) {R : Type*} [CommSemiring R] (T : (Fin n → Fin d) → R) (r : ℕ) :
    HasOmegaGDecomp (trivialWSCAction G (fullSimplexWSC (Fin n))) T r ↔
      IsCPDecomp (n := fun _ ↦ d) T r :=
  (hasOmegaTensorDecomp_iff_hasOmegaGDecomp_trivial (fullSimplexWSC (Fin n)) G T r).symm.trans
    (hasOmegaTensorDecomp_fullSimplexWSC_iff_isCPDecomp hn T r)

/-- For any group `G` acting trivially on `fullSimplexWSC (Fin n)` (`0 < n`), `eOmegaGRank` equals
`Matrix.eCPRank`. -/
theorem eOmegaGRank_trivial_fullSimplexWSC_eq_eCPRank (G : Type*) [Group G] {n d : ℕ}
    (hn : 0 < n) {R : Type*} [CommSemiring R] (T : (Fin n → Fin d) → R) :
    eOmegaGRank (trivialWSCAction G (fullSimplexWSC (Fin n))) T =
      eCPRank (n := fun _ ↦ d) T := by
  simp only [← eOmegaTensorRank_eq_eOmegaGRank_trivial (fullSimplexWSC (Fin n)) G T,
    eOmegaTensorRank_fullSimplexWSC_eq_eCPRank hn]

/-- For `trivialWSCAction PUnit (fullSimplexWSC (Fin n))` (`0 < n`), `HasOmegaGDecomp` coincides
with `Matrix.IsCPDecomp`. -/
theorem hasOmegaGDecomp_fullSimplexWSC_iff_isCPDecomp {n d : ℕ} (hn : 0 < n) {R : Type*}
    [CommSemiring R] (T : (Fin n → Fin d) → R) (r : ℕ) :
    HasOmegaGDecomp (trivialWSCAction PUnit (fullSimplexWSC (Fin n))) T r ↔
      IsCPDecomp (n := fun _ ↦ d) T r :=
  hasOmegaGDecomp_trivial_fullSimplexWSC_iff_isCPDecomp PUnit hn T r

/-- For `trivialWSCAction PUnit (fullSimplexWSC (Fin n))` (`0 < n`), `eOmegaGRank` equals
`Matrix.eCPRank`. -/
theorem eOmegaGRank_fullSimplexWSC_eq_eCPRank {n d : ℕ} (hn : 0 < n) {R : Type*} [CommSemiring R]
    (T : (Fin n → Fin d) → R) :
    eOmegaGRank (trivialWSCAction PUnit (fullSimplexWSC (Fin n))) T =
      eCPRank (n := fun _ ↦ d) T :=
  eOmegaGRank_trivial_fullSimplexWSC_eq_eCPRank PUnit hn T

end CPBridge

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: on `fullSimplexWSC (Fin 2)` with `permWSCAction (Fin 2)`, the constant-`1`
tensor has rank `1` in `HasOmegaGDecomp`, `HasNonnegOmegaGDecomp`, and `HasPSDOmegaGDecomp`. -/
theorem exists_omegaGDecomp_rank_one_fin_two :
    ∃ T : (Fin 2 → Fin 2) → ℝ, T ≠ 0 ∧
      HasNonnegOmegaGDecomp (permWSCAction (Fin 2)) T 1 ∧
      HasOmegaGDecomp (permWSCAction (Fin 2)) T 1 ∧
      HasPSDOmegaGDecomp (permWSCAction (Fin 2)) T 1 ∧
      eOmegaGRank (permWSCAction (Fin 2)) T = 1 := by
  let A := permWSCAction (Fin 2)
  let T : (Fin 2 → Fin 2) → ℝ := fun _ ↦ 1
  have hTne : T ≠ 0 := fun h ↦ by simpa [T] using congr_fun h (fun _ ↦ 0)
  have hnn : HasNonnegOmegaGDecomp A T 1 := (hasNonnegOmegaGDecomp_iff _ _ _).mpr
    ⟨fun _ _ _ ↦ 1, fun _ _ _ ↦ rfl, fun _ _ _ ↦ zero_le_one, funext fun j ↦ by simp [T]⟩
  have hgen := hnn.hasOmegaGDecomp
  have hpsd : HasPSDOmegaGDecomp A T 1 := (hasPSDOmegaGDecomp_iff _ _ _).mpr
    ⟨fun _ _ ↦ Matrix.of fun _ _ ↦ 1, fun _ _ ↦ posSemidef_ones,
      fun _ _ _ _ _ ↦ rfl, fun j ↦ by simp [T]⟩
  have hrank : eOmegaGRank A T = 1 := by
    refine le_antisymm ((eOmegaGRank_le_iff A T 1).mpr hgen) ?_
    by_contra hlt
    have hle0 : eOmegaGRank A T ≤ (0 : ℕ∞) := Order.le_of_lt_add_one (by simpa using not_le.mp hlt)
    exact hTne ((eOmegaGRank_eq_zero_iff A T).mp (le_zero_iff.mp hle0))
  exact ⟨T, hTne, hnn, hgen, hpsd, hrank⟩

/-- Negative witness: `fun _ : Fin 2 → Fin 2 ↦ (-1 : ℝ)` admits neither a nonnegative nor a PSD
`(Ω, G)` decomposition of any rank. -/
theorem exists_not_nonneg_psd_omegaGDecomp_fin_two :
    ∃ T : (Fin 2 → Fin 2) → ℝ,
      (∀ r, ¬ HasNonnegOmegaGDecomp (permWSCAction (Fin 2)) T r) ∧
      (∀ r, ¬ HasPSDOmegaGDecomp (permWSCAction (Fin 2)) T r) ∧
      eNonnegOmegaGRank (permWSCAction (Fin 2)) T = ⊤ ∧
      ePSDOmegaGRank (permWSCAction (Fin 2)) T = ⊤ := by
  let A := permWSCAction (Fin 2)
  let T : (Fin 2 → Fin 2) → ℝ := fun _ ↦ -1
  have hnot_nn : ∀ r, ¬ HasNonnegOmegaGDecomp A T r := fun r h ↦ by
    rcases (hasNonnegOmegaGDecomp_iff _ _ _).mp h with ⟨v, _, hnn, hT⟩
    have hval := congr_fun hT (fun _ ↦ 0)
    dsimp only [T] at hval
    have hnonneg : (0 : ℝ) ≤ ∑ α_idx : (fullSimplexWSC (Fin 2)).FacetCopy → Fin r,
        ∏ i : Fin 2, v i ((fullSimplexWSC (Fin 2)).restrict i α_idx) 0 :=
      Finset.sum_nonneg fun α_idx _ ↦ Finset.prod_nonneg fun i _ ↦ hnn i _ 0
    linarith
  have hnot_psd : ∀ r, ¬ HasPSDOmegaGDecomp A T r := fun r h ↦ by
    have : (0 : ℝ) ≤ -1 := h.nonneg (fun _ ↦ 0); linarith
  exact ⟨T, hnot_nn, hnot_psd,
    by by_contra hne; exact hnot_nn _ (ne_top_exists_natPred hne).choose_spec,
    by by_contra hne; exact hnot_psd _ (ne_top_exists_natPred hne).choose_spec⟩

/-- Positive witness for separable and purification `(Ω, G)` decompositions of rank `1`. -/
theorem exists_sep_puri_omegaGDecomp_rank_one_fin_two :
    ∃ ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ, ρ ≠ 0 ∧
      HasSepOmegaGDecomp (permWSCAction (Fin 2)) ρ 1 ∧
      HasPuriOmegaGDecomp (permWSCAction (Fin 2)) ρ 1 := by
  let A := permWSCAction (Fin 2)
  let ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hne : ρ ≠ 0 := fun h ↦ by simpa [ρ] using congr_fun₂ h (fun _ ↦ 0) (fun _ ↦ 0)
  have hsep : HasSepOmegaGDecomp A ρ 1 := (hasSepOmegaGDecomp_iff _ _ _).mpr
    ⟨fun _ _ ↦ Matrix.of fun _ _ ↦ 1, fun _ _ _ ↦ rfl, fun _ _ ↦ posSemidef_ones,
      by ext σ τ; simp [ρ]⟩
  have hpuri : HasPuriOmegaGDecomp A ρ 1 := (hasPuriOmegaGDecomp_iff _ _ _).mpr
    ⟨1, fun _ _ ↦ Matrix.of fun _ _ ↦ 1, fun _ _ _ ↦ rfl,
      by ext σ τ; simp [ρ, Matrix.mul_apply, piIsometry_apply]⟩
  exact ⟨ρ, hne, hsep, hpuri⟩

/-- Negative witness: `-1` admits neither a separable nor a purification `(Ω, G)` decomposition
of any rank. -/
theorem exists_not_sep_puri_omegaGDecomp_fin_two :
    ∃ ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ,
      (∀ r, ¬ HasSepOmegaGDecomp (permWSCAction (Fin 2)) ρ r) ∧
      (∀ r, ¬ HasPuriOmegaGDecomp (permWSCAction (Fin 2)) ρ r) := by
  let ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℝ := -1
  have hnot_psd : ¬ ρ.PosSemidef := fun h ↦ by
    have hd := h.diag_nonneg (i := fun _ ↦ 0)
    simp [ρ] at hd; norm_num at hd
  exact ⟨ρ, fun r h ↦ hnot_psd h.posSemidef, fun r h ↦ hnot_psd h.posSemidef⟩

/-- Rank-`2` witness via the CP-rank bridge: `idTensorFinTwo` has `eOmegaTensorRank` equal to `2`
on `fullSimplexWSC (Fin 2)`. -/
theorem eOmegaTensorRank_fullSimplexWSC_idTensorFinTwo :
    eOmegaTensorRank (fullSimplexWSC (Fin 2)) idTensorFinTwo = 2 := by
  rw [eOmegaTensorRank_fullSimplexWSC_eq_eCPRank (by omega), ← coe_cpRank_eq_eCPRank,
    cpRank_idTensorFinTwo]
  rfl

end Witnesses

end Matrix
