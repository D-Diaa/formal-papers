/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Geometry.HyperplaneArrangement.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Vector Matroids, Uniformity, and Co-Covering Partitions of Hyperplane Arrangements

Linear-algebraic and matroid-theoretic bridge for finite central hyperplane arrangements
`A : Finset (ℙ K (Module.Dual K V))` over an arbitrary field `K` and `K`-vector space `V`
(without `[Module.Finite K V]` or `DecidableEq` assumptions unless explicitly required by
`Finset` set-algebra operations).

## Main declarations

- **Arrangement matroid & codimension rank**: `matroid`, `matroid_def`, `matroid_ground`,
  `matroid_indep_iff`, `matroid_isRepresentableOver`, `matroid_restrict_subset`,
  `matroid_delete_coe`, `instFiniteMatroid`, `instRankFiniteMatroid`, `instSimpleMatroid`,
  `matroid_loopless`, `vectorMatroid_eq_matroid_of_forall_smul_rep`,
  `vectorMatroid_eq_matroid_of_mk_eq`, `dualCoannihilator_span_rep`,
  `span_rep_eq_dualAnnihilator_center`, `finrank_span_rep_eq_rank`, `matroid_rk_coe_subset`,
  `matroid_rk_eq`, `matroid_rk_coe_inter`, `matroid_rk_eq_toFinset`, `matroid_rank`,
  `matroid_corank_coe_subset`, `matroid_corank_empty`, `matroid_nullity_coe_subset`,
  `matroid_nullity_ground`, `card_sub_rank_eq_nullity`, `matroid_indep_coe_iff_rank_eq_card`,
  `matroid_mapEquiv_mapDual`, `matroidMapCentralIso`, `matroid_isIso_mapCentral`.
- **Uniform arrangements**: `IsUniformArrangement`, `isUniformArrangement_def`,
  `isUniformArrangement_iff`, `isUniformArrangement_mapCentral_iff`,
  `isUniformArrangement_of_rank_eq_card`, `isUniformArrangement_of_rank_le_two`,
  `rank_lt_of_isFlat_of_ne`, `IsUniformArrangement.indep_of_rank_lt`,
  `IsUniformArrangement.nullity_eq_zero_of_rank_lt`,
  `IsUniformArrangement.indep_of_isFlat_of_ne`,
  `IsUniformArrangement.nullity_eq_zero_of_isFlat_of_ne`.
- **Flats, point realizations, contraction nullity, and co-covering partitions**:
  `matroid_closure_coe_subset`, `isFlat_localize`, `isFlat_iff_eq_localize_center`,
  `flatOrderIsoMatroidFlat`, `coe_flatOrderIsoMatroidFlat_apply`,
  `subspace_flatOrderIsoMatroidFlat_symm`, `rk_flatOrderIsoMatroidFlat`,
  `exists_localize_span_singleton_of_isFlat_ne`,
  `exists_localize_span_singleton_of_flat_ne_top`, `matroid_contractElem_rk_add_one`,
  `matroid_contractElem_rk_coe_add_one`, `matroid_contractElem_nullity`,
  `matroid_contractElem_nullity_coe`, `matroid_nullity_union_of_rk_eq`,
  `matroid_nullity_coe_union_of_rk_eq`, `covFlats`, `covFlats_def`, `mem_covFlats_iff`,
  `mem_covFlats_iff_rank`, `localize_inf_hyperplane_mem_covFlats`,
  `eq_localize_inf_hyperplane_of_mem_covFlats`, `covFlats_nonempty`,
  `disjoint_sdiff_of_mem_covFlats`, `biUnion_sdiff_covFlats`, `sum_card_sdiff_covFlats`,
  `rank_add_finrank_center_quotient`, `finrank_center_quotient_of_mem_covFlats`,
  `ssubset_of_mem_covFlats`, `center_lt_of_mem_covFlats`.
- **Examples**: `isUniformArrangement_coordPlanesCentral`,
  `isUniformArrangement_braidCentral_three`, `not_isUniformArrangement_braidCentral_four`,
  `exists_proper_flat_no_point_localization_zmod_two`.
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset Matroid
open Module (Dual finrank)
open PaperLib.Projectivization (hyperplane hyperplane_mk hyperplane_injective
  mem_hyperplane_iff_rep)

/-! ### 1. Matroid of a central hyperplane arrangement and codimension rank -/

section ArrangementMatroid

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The vector matroid of a finite central hyperplane arrangement `A` in `V`, represented over
`K` on ground set `(A : Set (ℙ K (Dual K V)))` via `Projectivization.rep`. -/
noncomputable def matroid (A : Finset (ℙ K (Dual K V))) : Matroid (ℙ K (Dual K V)) :=
  Matroid.vectorMatroid K Projectivization.rep (A : Set (ℙ K (Dual K V)))

lemma matroid_def (A : Finset (ℙ K (Dual K V))) :
    matroid A = Matroid.vectorMatroid K Projectivization.rep (A : Set (ℙ K (Dual K V))) := by
  rfl

@[simp, grind =]
theorem matroid_ground (A : Finset (ℙ K (Dual K V))) :
    (matroid A).E = (A : Set (ℙ K (Dual K V))) := by rfl

@[simp, grind =]
theorem matroid_indep_iff {A : Finset (ℙ K (Dual K V))} {I : Set (ℙ K (Dual K V))} :
    (matroid A).Indep I ↔
      I ⊆ (A : Set (ℙ K (Dual K V))) ∧ LinearIndependent K (fun H : I ↦ H.1.rep) := by rfl

/-- The matroid of any central arrangement over `K` is `K`-representable. -/
theorem matroid_isRepresentableOver (A : Finset (ℙ K (Dual K V))) :
    (matroid A).IsRepresentableOver K :=
  Matroid.vectorMatroid_isRepresentableOver K Projectivization.rep _

/-- Restricting `matroid A` to a subarrangement `B ⊆ A` recovers `matroid B`. -/
theorem matroid_restrict_subset {A B : Finset (ℙ K (Dual K V))} (hBA : B ⊆ A) :
    (matroid A) ↾ (B : Set (ℙ K (Dual K V))) = matroid B :=
  Matroid.vectorMatroid_restrict K Projectivization.rep (Finset.coe_subset.mpr hBA)

/-- Deleting `(D : Set _)` from `matroid A` recovers `matroid (A \ D)`. -/
theorem matroid_delete_coe [DecidableEq (ℙ K (Dual K V))]
    (A D : Finset (ℙ K (Dual K V))) :
    (matroid A) ＼ (D : Set (ℙ K (Dual K V))) = matroid (A \ D) := by
  rw [matroid_def, Matroid.vectorMatroid_delete, ← Finset.coe_sdiff, ← matroid_def]

/-- The matroid of a finite central hyperplane arrangement is finite. -/
instance instFiniteMatroid (A : Finset (ℙ K (Dual K V))) : (matroid A).Finite :=
  ⟨A.finite_toSet⟩

/-- The matroid of a finite central hyperplane arrangement has finite rank. -/
instance instRankFiniteMatroid (A : Finset (ℙ K (Dual K V))) :
    Matroid.RankFinite (matroid A) :=
  inferInstance

private lemma linearIndepOn_singleton_rep (H : ℙ K (Dual K V)) :
    LinearIndepOn K Projectivization.rep {H} := by
  simpa using (linearIndepOn_insert (s := (∅ : Set (ℙ K (Dual K V)))) (Set.notMem_empty H)).mpr
    ⟨linearIndepOn_empty K Projectivization.rep, by simp [H.rep_ne_zero]⟩

/-- Every central hyperplane arrangement matroid is simple (loopless with no parallel pairs). -/
instance instSimpleMatroid (A : Finset (ℙ K (Dual K V))) : (matroid A).Simple := by
  rw [Matroid.simple_iff_loopless_and_forall_pair_indep]
  have hL : (matroid A).Loopless := by
    rw [Matroid.loopless_iff_forall_isNonloop]
    intro H hHA
    rw [← Matroid.indep_singleton, matroid_def, Matroid.vectorMatroid_indep_iff_linearIndepOn]
    exact ⟨Set.singleton_subset_iff.mpr hHA, linearIndepOn_singleton_rep H⟩
  refine ⟨hL, fun H₁ H₂ h₁ h₂ ↦ ?_⟩
  rw [matroid_def, Matroid.vectorMatroid_indep_iff_linearIndepOn]
  refine ⟨Set.pair_subset h₁ h₂, ?_⟩
  rcases eq_or_ne H₁ H₂ with rfl | hne
  · rw [Set.pair_eq_singleton]; exact linearIndepOn_singleton_rep H₁
  · rw [linearIndepOn_insert (Set.mem_singleton_iff.not.mpr hne)]
    refine ⟨linearIndepOn_singleton_rep H₂, fun hmem ↦ hne ?_⟩
    rw [Set.image_singleton, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [← H₁.mk_rep, ← H₂.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨c, hc⟩

/-- Every central hyperplane arrangement matroid is loopless. -/
theorem matroid_loopless (A : Finset (ℙ K (Dual K V))) : (matroid A).Loopless :=
  inferInstance

private lemma linearIndependent_units_smul_iff {ι : Type*} {v : ι → Dual K V} (c : ι → Kˣ) :
    LinearIndependent K (fun i ↦ c i • v i) ↔ LinearIndependent K v := by
  rw [linearIndependent_iff', linearIndependent_iff']
  refine ⟨fun h s g hsum i his ↦ ?_, fun h s g hsum i his ↦ ?_⟩
  · have hsum' : ∑ j ∈ s, (g j * (((c j)⁻¹ : Kˣ) : K)) • (c j • v j) = 0 := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Units.smul_def, smul_smul, mul_assoc, Units.inv_mul, mul_one]
    have h0 := h s (fun j ↦ g j * (((c j)⁻¹ : Kˣ) : K)) hsum' i his
    exact (mul_eq_zero.mp h0).resolve_right (Units.ne_zero _)
  · have hsum' : ∑ j ∈ s, (g j * (c j : K)) • v j = 0 := by
      simpa [mul_smul, Units.smul_def] using hsum
    have h0 := h s (fun j ↦ g j * (c j : K)) hsum' i his
    exact (mul_eq_zero.mp h0).resolve_right (Units.ne_zero _)

/-- Representative-invariance: scaling `Projectivization.rep` on `A` by arbitrary units in `Kˣ`
produces the exact same vector matroid `matroid A`. -/
theorem vectorMatroid_eq_matroid_of_forall_smul_rep (A : Finset (ℙ K (Dual K V)))
    {f : ℙ K (Dual K V) → Dual K V} (hf : ∀ H ∈ A, ∃ c : Kˣ, f H = c • H.rep) :
    Matroid.vectorMatroid K f (A : Set (ℙ K (Dual K V))) = matroid A := by
  refine Matroid.ext_indep rfl fun I hIA ↦ ?_
  rw [Matroid.vectorMatroid_ground] at hIA
  rw [Matroid.vectorMatroid_indep_iff, matroid_indep_iff, and_iff_right hIA,
    and_iff_right hIA]
  choose c hc using fun x : I ↦ hf x.1 (hIA x.2)
  have hfun : (fun x : I ↦ f x.1) = fun x : I ↦ c x • x.1.rep := funext hc
  rw [hfun, linearIndependent_units_smul_iff]

/-- Representative-invariance in `Projectivization.mk` form: any choice of nonzero linear
forms `f H` representing `H` for each `H ∈ A` yields `matroid A`. -/
theorem vectorMatroid_eq_matroid_of_mk_eq (A : Finset (ℙ K (Dual K V)))
    {f : ℙ K (Dual K V) → Dual K V} (hf0 : ∀ H ∈ A, f H ≠ 0)
    (hmk : ∀ H (hH : H ∈ A), Projectivization.mk K (f H) (hf0 H hH) = H) :
    Matroid.vectorMatroid K f (A : Set (ℙ K (Dual K V))) = matroid A := by
  refine vectorMatroid_eq_matroid_of_forall_smul_rep A fun H hH ↦ ?_
  have heq : Projectivization.mk K (f H) (hf0 H hH) =
      Projectivization.mk K H.rep H.rep_ne_zero := (hmk H hH).trans H.mk_rep.symm
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp heq
  exact ⟨c, hc.symm⟩

/-- The dual coannihilator of the dual subspace spanned by `Projectivization.rep '' B` is the
arrangement center `center B`. -/
theorem dualCoannihilator_span_rep (B : Finset (ℙ K (Dual K V))) :
    (Submodule.span K
      (Projectivization.rep '' (B : Set (ℙ K (Dual K V))))).dualCoannihilator = center B := by
  ext v
  rw [Submodule.mem_dualCoannihilator, mem_center_iff]
  refine ⟨fun h H hHB ↦ mem_hyperplane_iff_rep.mpr
    (h H.rep (Submodule.subset_span (Set.mem_image_of_mem _ hHB))), fun hv φ hφ ↦ ?_⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hφ
  rintro _ ⟨H, hHB, rfl⟩
  exact mem_hyperplane_iff_rep.mp (hv H hHB)

private instance instFiniteSpanRep (B : Finset (ℙ K (Dual K V))) :
    Module.Finite K
      ↥(Submodule.span K (Projectivization.rep '' (B : Set (ℙ K (Dual K V))))) :=
  Module.Finite.span_of_finite K (B.finite_toSet.image Projectivization.rep)

/-- The dual subspace spanned by `Projectivization.rep '' B` equals `(center B).dualAnnihilator`
without any finite-dimensionality assumption on `V`. -/
theorem span_rep_eq_dualAnnihilator_center (B : Finset (ℙ K (Dual K V))) :
    Submodule.span K (Projectivization.rep '' (B : Set (ℙ K (Dual K V)))) =
      (center B).dualAnnihilator := by
  let S := Submodule.span K (Projectivization.rep '' (B : Set (ℙ K (Dual K V))))
  change S = (center B).dualAnnihilator
  rw [← dualCoannihilator_span_rep B]
  exact (Subspace.dualCoannihilator_dualAnnihilator_eq (W := S)).symm

/-- Exact dual-span dimension identity: `finrank K (span K (rep '' B)) = rank B` for any finite
arrangement `B` in an arbitrary `K`-vector space `V`. -/
theorem finrank_span_rep_eq_rank (B : Finset (ℙ K (Dual K V))) :
    finrank K ↥(Submodule.span K (Projectivization.rep '' (B : Set (ℙ K (Dual K V))))) =
      rank B := by
  let S := Submodule.span K (Projectivization.rep '' (B : Set (ℙ K (Dual K V))))
  have heq := (LinearEquiv.ofBijective S.quotDualCoannihilatorToDual
    (Subspace.quotDualCoannihilatorToDual_bijective S)).finrank_eq
  rw [Subspace.dual_finrank_eq, dualCoannihilator_span_rep B, ← rank_def] at heq
  exact heq.symm

/-- Rank-codimension theorem on subarrangements: for `B ⊆ A`, `(matroid A).rk B = rank B`. -/
theorem matroid_rk_coe_subset {A B : Finset (ℙ K (Dual K V))} (hBA : B ⊆ A) :
    (matroid A).rk (B : Set (ℙ K (Dual K V))) = rank B := by
  let EA : Set (ℙ K (Dual K V)) := (A : Set (ℙ K (Dual K V)))
  let EB : Set (ℙ K (Dual K V)) := (B : Set (ℙ K (Dual K V)))
  have hinter : EB ∩ EA = EB :=
    Set.inter_eq_self_of_subset_left (Finset.coe_subset.mpr hBA)
  have : Module.Finite K ↥(Submodule.span K (Projectivization.rep '' (EB ∩ EA))) := by
    rw [hinter]; exact instFiniteSpanRep B
  rw [matroid_def, Matroid.vectorMatroid_rk_eq_finrank K Projectivization.rep EA EB, hinter,
    finrank_span_rep_eq_rank]

/-- Subset rank formula for arbitrary `S : Set (ℙ K (Dual K V))` via `Finset.filter`. -/
theorem matroid_rk_eq (A : Finset (ℙ K (Dual K V))) (S : Set (ℙ K (Dual K V)))
    [DecidablePred (· ∈ S)] :
    (matroid A).rk S = rank (A.filter (· ∈ S)) := by
  have hset : ((A.filter (· ∈ S) : Finset (ℙ K (Dual K V))) : Set (ℙ K (Dual K V))) =
      S ∩ (A : Set (ℙ K (Dual K V))) := by
    ext H; simp [and_comm]
  rw [← (matroid A).rk_inter_ground S, matroid_ground, ← hset,
    matroid_rk_coe_subset (Finset.filter_subset _ A)]

/-- Subset rank formula for `B : Finset (ℙ K (Dual K V))` via `A ∩ B`. -/
theorem matroid_rk_coe_inter [DecidableEq (ℙ K (Dual K V))]
    (A B : Finset (ℙ K (Dual K V))) :
    (matroid A).rk (B : Set (ℙ K (Dual K V))) = rank (A ∩ B) := by
  rw [← (matroid A).rk_inter_ground (B : Set (ℙ K (Dual K V))), matroid_ground, Set.inter_comm,
    ← Finset.coe_inter, matroid_rk_coe_subset Finset.inter_subset_left]

/-- Decidability-free subset rank formula for arbitrary `S : Set (ℙ K (Dual K V))`. -/
theorem matroid_rk_eq_toFinset (A : Finset (ℙ K (Dual K V))) (S : Set (ℙ K (Dual K V))) :
    (matroid A).rk S = rank (A.finite_toSet.inter_of_left S).toFinset := by
  let B := (A.finite_toSet.inter_of_left S).toFinset
  have hsub : B ⊆ A := fun H hH ↦ ((Set.Finite.mem_toFinset _).mp hH).1
  have hBcoe : (B : Set (ℙ K (Dual K V))) = S ∩ (A : Set (ℙ K (Dual K V))) := by
    rw [Set.Finite.coe_toFinset, Set.inter_comm]
  rw [← (matroid A).rk_inter_ground S, matroid_ground, ← hBcoe, matroid_rk_coe_subset hsub]

/-- The matroid rank `(matroid A).rank` equals the geometric codimension rank `rank A`. -/
@[simp]
theorem matroid_rank (A : Finset (ℙ K (Dual K V))) : (matroid A).rank = rank A := by
  rw [← (matroid A).rk_ground, matroid_ground, matroid_rk_coe_subset Finset.Subset.rfl]

/-- Corank of a subarrangement `B ⊆ A` in `matroid A`. -/
theorem matroid_corank_coe_subset {A B : Finset (ℙ K (Dual K V))} (hBA : B ⊆ A) :
    (matroid A).corank (B : Set (ℙ K (Dual K V))) = rank A - rank B := by
  rw [Matroid.corank_def, matroid_rank, matroid_rk_coe_subset hBA]

/-- The corank of `∅` in `matroid A` equals `rank A`. -/
theorem matroid_corank_empty (A : Finset (ℙ K (Dual K V))) :
    (matroid A).corank ∅ = rank A := by
  rw [Matroid.corank_empty, matroid_rank]

/-- Nullity of a subarrangement `B ⊆ A` in `matroid A`: `B.card - rank B`. -/
theorem matroid_nullity_coe_subset {A B : Finset (ℙ K (Dual K V))} (hBA : B ⊆ A) :
    (matroid A).nullity (B : Set (ℙ K (Dual K V))) = B.card - rank B := by
  rw [Matroid.nullity_def, matroid_ground,
    Set.inter_eq_self_of_subset_left (Finset.coe_subset.mpr hBA),
    Set.ncard_coe_finset, matroid_rk_coe_subset hBA]

/-- Nullity of the full ground set `(A : Set _)` in `matroid A`. -/
theorem matroid_nullity_ground (A : Finset (ℙ K (Dual K V))) :
    (matroid A).nullity (A : Set (ℙ K (Dual K V))) = A.card - rank A :=
  matroid_nullity_coe_subset Finset.Subset.rfl

/-- `A.card - rank A` equals the ground-set nullity `(matroid A).nullity (A : Set _)`. -/
theorem card_sub_rank_eq_nullity (A : Finset (ℙ K (Dual K V))) :
    A.card - rank A = (matroid A).nullity (A : Set (ℙ K (Dual K V))) :=
  (matroid_nullity_ground A).symm

/-- A subarrangement `B ⊆ A` is independent in `matroid A` iff `rank B = B.card`. -/
theorem matroid_indep_coe_iff_rank_eq_card {A B : Finset (ℙ K (Dual K V))} (hBA : B ⊆ A) :
    (matroid A).Indep (B : Set (ℙ K (Dual K V))) ↔ rank B = B.card := by
  rw [← (matroid A).nullity_eq_zero_iff_indep (Finset.coe_subset.mpr hBA) B.finite_toSet,
    matroid_nullity_coe_subset hBA, Nat.sub_eq_zero_iff_le]
  exact ⟨le_antisymm (rank_le_card B), fun h ↦ h.ge⟩

/-- Transport along `mapDual e` maps `matroid A` onto `matroid (mapCentral e A)`. -/
theorem matroid_mapEquiv_mapDual (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) :
    (matroid A).mapEquiv (mapDual e) = matroid (mapCentral e A) := by
  have hground : ((matroid A).mapEquiv (mapDual e)).E = (matroid (mapCentral e A)).E := by
    simp [matroid_ground, mapCentral_def]
  refine Matroid.ext_indep hground fun J hJE ↦ ?_
  rw [Matroid.mapEquiv_indep_iff]
  have hJE' : J ⊆ (mapCentral e A : Set (ℙ K (Dual K W))) := by
    rwa [hground, matroid_ground] at hJE
  let Jfin := ((mapCentral e A).finite_toSet.subset hJE').toFinset
  have hJfin_sub : Jfin ⊆ mapCentral e A := fun x hx ↦
    hJE' ((Set.Finite.mem_toFinset _).mp hx)
  have hJfin_coe : (Jfin : Set (ℙ K (Dual K W))) = J := Set.Finite.coe_toFinset _
  let Ifin := Jfin.map (mapDual e.symm).toEmbedding
  have hIfin_sub : Ifin ⊆ A := by
    intro H hH
    obtain ⟨H', hH', rfl⟩ := Finset.mem_map.mp hH
    exact (mem_mapCentral_iff e).mp (hJfin_sub hH')
  have hIfin_coe : (Ifin : Set (ℙ K (Dual K V))) = (mapDual e).symm '' J := by
    rw [Finset.coe_map, hJfin_coe, mapDual_symm]; rfl
  have hmap_eq : mapCentral e Ifin = Jfin := by
    ext H'; simp [Ifin, mapCentral_def, ← mapDual_symm]
  rw [← hIfin_coe, ← hJfin_coe, matroid_indep_coe_iff_rank_eq_card hIfin_sub,
    matroid_indep_coe_iff_rank_eq_card hJfin_sub, ← hmap_eq, rank_mapCentral, card_mapCentral]

/-- Bundled matroid isomorphism between `matroid A` and `matroid (mapCentral e A)` induced by
a linear equivalence `e : V ≃ₗ[K] W`. -/
noncomputable def matroidMapCentralIso (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) :
    (matroid A).Iso (matroid (mapCentral e A)) :=
  Matroid.Iso.ofEquiv (matroid_mapEquiv_mapDual e A)

@[simp]
theorem matroidMapCentralIso_apply_coe (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V)))
    (H : (matroid A).E) :
    ((matroidMapCentralIso e A).toEquiv H : ℙ K (Dual K W)) = mapDual e H.1 := by rfl

@[simp]
theorem matroidMapCentralIso_image_coe (e : V ≃ₗ[K] W) {A B : Finset (ℙ K (Dual K V))}
    (hBA : B ⊆ A) :
    (matroidMapCentralIso e A).image (B : Set (ℙ K (Dual K V))) =
      (mapCentral e B : Set (ℙ K (Dual K W))) := by
  ext H'
  simp only [Matroid.Iso.image_def, matroid_ground, Set.mem_image, Set.mem_preimage,
    Subtype.exists, Finset.mem_coe, mem_mapCentral_iff_exists]
  refine ⟨fun ⟨_, _, ⟨H, hHA, hHB, hEq⟩, rfl⟩ ↦ ?_, fun ⟨H, hHB, h⟩ ↦ ?_⟩
  · refine ⟨H, hHB, ?_⟩
    simpa [matroidMapCentralIso_apply_coe] using congrArg Subtype.val hEq
  · refine ⟨mapDual e H, ⟨H, hBA hHB, rfl⟩, ⟨H, hBA hHB, hHB, Subtype.ext ?_⟩, h⟩
    exact matroidMapCentralIso_apply_coe e A ⟨H, hBA hHB⟩

/-- Linear equivalences induce isomorphic arrangement matroids (`Matroid.IsIso`). -/
theorem matroid_isIso_mapCentral (e : V ≃ₗ[K] W) (A : Finset (ℙ K (Dual K V))) :
    (matroid A).IsIso (matroid (mapCentral e A)) :=
  ⟨matroidMapCentralIso e A⟩

end ArrangementMatroid

/-! ### 2. Uniform central hyperplane arrangements -/

section UniformArrangement

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A finite central hyperplane arrangement `A` is *uniform* if its matroid `matroid A`
coincides with the uniform matroid `Matroid.unifOn (A : Set _) (rank A)`. -/
def IsUniformArrangement (A : Finset (ℙ K (Dual K V))) : Prop :=
  matroid A = Matroid.unifOn (A : Set (ℙ K (Dual K V))) (rank A)

lemma isUniformArrangement_def (A : Finset (ℙ K (Dual K V))) :
    IsUniformArrangement A ↔
      matroid A = Matroid.unifOn (A : Set (ℙ K (Dual K V))) (rank A) := by rfl

/-- Subset-rank characterization of uniform arrangements: `A` is uniform if and only if
every subarrangement `B ⊆ A` has `rank B = min B.card (rank A)`. -/
theorem isUniformArrangement_iff {A : Finset (ℙ K (Dual K V))} :
    IsUniformArrangement A ↔ ∀ B ⊆ A, rank B = min B.card (rank A) := by
  rw [isUniformArrangement_def]
  refine ⟨fun h B hBA ↦ ?_, fun h ↦ Matroid.ext_indep (by simp) fun I hIA ↦ ?_⟩
  · rw [← matroid_rk_coe_subset hBA, h, Matroid.unifOn_rk_eq A.finite_toSet,
      Set.inter_eq_self_of_subset_left (Finset.coe_subset.mpr hBA), Set.ncard_coe_finset]
  · rw [matroid_ground] at hIA
    let B := (A.finite_toSet.subset hIA).toFinset
    have hBA : B ⊆ A := fun x hx ↦ hIA ((Set.Finite.mem_toFinset _).mp hx)
    have hBcoe : (B : Set (ℙ K (Dual K V))) = I := Set.Finite.coe_toFinset _
    rw [← hBcoe, matroid_indep_coe_iff_rank_eq_card hBA, Matroid.unifOn_indep_iff,
      and_iff_right (Finset.coe_subset.mpr hBA), h B hBA, min_eq_left_iff,
      ← B.finite_toSet.cast_ncard_eq, Set.ncard_coe_finset, Nat.cast_le]

/-- Uniformity of central hyperplane arrangements is invariant under linear equivalence. -/
theorem isUniformArrangement_mapCentral_iff (e : V ≃ₗ[K] W)
    (A : Finset (ℙ K (Dual K V))) :
    IsUniformArrangement (mapCentral e A) ↔ IsUniformArrangement A := by
  rw [isUniformArrangement_iff, isUniformArrangement_iff]
  refine ⟨fun h B hBA ↦ ?_, fun h B' hB'A ↦ ?_⟩
  · have hsub : mapCentral e B ⊆ mapCentral e A := fun _ hH' ↦ by
      rw [mem_mapCentral_iff] at hH' ⊢; exact hBA hH'
    simpa [rank_mapCentral, card_mapCentral] using h (mapCentral e B) hsub
  · have hsub : mapCentral e.symm B' ⊆ A := fun H hH ↦ by
      rw [mem_mapCentral_iff, LinearEquiv.symm_symm] at hH
      have hH' := (mem_mapCentral_iff e).mp (hB'A hH)
      rwa [← mapDual_symm, Equiv.symm_apply_apply] at hH'
    have h1 := h (mapCentral e.symm B') hsub
    rw [rank_mapCentral, card_mapCentral] at h1
    rw [rank_mapCentral e A]
    exact h1

/-- Any independent arrangement (`rank A = A.card`) is uniform. -/
theorem isUniformArrangement_of_rank_eq_card {A : Finset (ℙ K (Dual K V))}
    (h : rank A = A.card) : IsUniformArrangement A := by
  rw [isUniformArrangement_iff]
  intro B hBA
  have hindA : (matroid A).Indep (A : Set (ℙ K (Dual K V))) :=
    (matroid_indep_coe_iff_rank_eq_card Finset.Subset.rfl).mpr h
  have hrk : rank B = B.card := (matroid_indep_coe_iff_rank_eq_card hBA).mp
    (hindA.subset (Finset.coe_subset.mpr hBA))
  rw [hrk, h, min_eq_left (Finset.card_le_card hBA)]

/-- Because `matroid A` is always simple, every central arrangement of rank at most `2` is
automatically uniform. -/
theorem isUniformArrangement_of_rank_le_two {A : Finset (ℙ K (Dual K V))}
    (h : rank A ≤ 2) : IsUniformArrangement A := by
  rw [isUniformArrangement_iff]
  intro B hBA
  rcases le_or_gt B.card 2 with hB2 | hB2
  · have hind : (matroid A).Indep (B : Set (ℙ K (Dual K V))) :=
      (matroid A).indep_of_encard_le_two (Finset.coe_subset.mpr hBA) (by
        rw [← B.finite_toSet.cast_ncard_eq, Set.ncard_coe_finset]
        exact Nat.cast_le.mpr hB2)
    have hrk : rank B = B.card := (matroid_indep_coe_iff_rank_eq_card hBA).mp hind
    have hle : B.card ≤ rank A := hrk ▸ rank_mono hBA
    rw [hrk, min_eq_left hle]
  · obtain ⟨C, hCB, hCcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hB2)
    have hindC : (matroid A).Indep (C : Set (ℙ K (Dual K V))) :=
      (matroid A).indep_of_encard_le_two (Finset.coe_subset.mpr (hCB.trans hBA)) (by
        rw [← C.finite_toSet.cast_ncard_eq, Set.ncard_coe_finset, hCcard]; rfl)
    have hrkC : rank C = 2 :=
      ((matroid_indep_coe_iff_rank_eq_card (hCB.trans hBA)).mp hindC).trans hCcard
    have hle1 : 2 ≤ rank B := hrkC ▸ rank_mono hCB
    have hle2 : rank B ≤ rank A := rank_mono hBA
    have hrkA : rank A = 2 := by omega
    have hrkB : rank B = 2 := by omega
    rw [hrkB, hrkA, min_eq_right (Nat.le_of_lt hB2)]

/-- In any central arrangement `A`, every proper flat `F ⊂ A` (`F ⊆ A`, `(matroid A).IsFlat F`,
`F ≠ A`) has strictly smaller rank `rank F < rank A`. -/
theorem rank_lt_of_isFlat_of_ne {A F : Finset (ℙ K (Dual K V))} (hFA : F ⊆ A)
    (hF : (matroid A).IsFlat (F : Set (ℙ K (Dual K V)))) (hne : F ≠ A) : rank F < rank A := by
  refine lt_of_le_of_ne (rank_mono hFA) fun heq ↦ hne ?_
  have hcorank : (matroid A).corank (F : Set (ℙ K (Dual K V))) = 0 := by
    rw [matroid_corank_coe_subset hFA, heq, Nat.sub_self]
  have hsp : (matroid A).Spanning (F : Set (ℙ K (Dual K V))) :=
    ((matroid A).corank_eq_zero_iff_spanning (Finset.coe_subset.mpr hFA)).mp hcorank
  have hcl : (F : Set (ℙ K (Dual K V))) = (A : Set (ℙ K (Dual K V))) := by
    rw [← hF.closure, hsp.closure_eq, matroid_ground]
  exact Finset.coe_inj.mp hcl

/-- In a uniform arrangement `A`, every subarrangement `B ⊆ A` with `rank B < rank A` is
independent in `matroid A`. -/
theorem IsUniformArrangement.indep_of_rank_lt {A B : Finset (ℙ K (Dual K V))}
    (hA : IsUniformArrangement A) (hBA : B ⊆ A) (hrk : rank B < rank A) :
    (matroid A).Indep (B : Set (ℙ K (Dual K V))) := by
  have hmin := (isUniformArrangement_iff.mp hA) B hBA
  rw [matroid_indep_coe_iff_rank_eq_card hBA]
  omega

/-- In a uniform arrangement `A`, every subarrangement `B ⊆ A` with `rank B < rank A` has
nullity `0` in `matroid A`. -/
theorem IsUniformArrangement.nullity_eq_zero_of_rank_lt {A B : Finset (ℙ K (Dual K V))}
    (hA : IsUniformArrangement A) (hBA : B ⊆ A) (hrk : rank B < rank A) :
    (matroid A).nullity (B : Set (ℙ K (Dual K V))) = 0 :=
  ((matroid A).nullity_eq_zero_iff_indep (Finset.coe_subset.mpr hBA) B.finite_toSet).mpr
    (hA.indep_of_rank_lt hBA hrk)

/-- In a uniform arrangement `A`, every proper flat `F ⊂ A` (`F ⊆ A`, `(matroid A).IsFlat F`,
`F ≠ A`) is independent in `matroid A`. -/
theorem IsUniformArrangement.indep_of_isFlat_of_ne {A F : Finset (ℙ K (Dual K V))}
    (hA : IsUniformArrangement A) (hFA : F ⊆ A)
    (hF : (matroid A).IsFlat (F : Set (ℙ K (Dual K V)))) (hne : F ≠ A) :
    (matroid A).Indep (F : Set (ℙ K (Dual K V))) :=
  hA.indep_of_rank_lt hFA (rank_lt_of_isFlat_of_ne hFA hF hne)

/-- In a uniform arrangement `A`, every proper flat `F ⊂ A` (`F ⊆ A`, `(matroid A).IsFlat F`,
`F ≠ A`) has nullity `0` in `matroid A`. -/
theorem IsUniformArrangement.nullity_eq_zero_of_isFlat_of_ne {A F : Finset (ℙ K (Dual K V))}
    (hA : IsUniformArrangement A) (hFA : F ⊆ A)
    (hF : (matroid A).IsFlat (F : Set (ℙ K (Dual K V)))) (hne : F ≠ A) :
    (matroid A).nullity (F : Set (ℙ K (Dual K V))) = 0 :=
  hA.nullity_eq_zero_of_rank_lt hFA (rank_lt_of_isFlat_of_ne hFA hF hne)

end UniformArrangement

/-! ### 3. Flats, point realizations, contraction nullity, and co-covering partitions -/

section FlatsAndCovering

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The matroid closure of a subarrangement `B ⊆ A` equals the localization of `A` at
`center B`. -/
theorem matroid_closure_coe_subset {A B : Finset (ℙ K (Dual K V))} (hBA : B ⊆ A) :
    (matroid A).closure (B : Set (ℙ K (Dual K V))) =
      (localize A (center B) : Set (ℙ K (Dual K V))) := by
  ext H
  rw [matroid_def, Matroid.mem_vectorMatroid_closure_iff,
    Set.inter_eq_self_of_subset_left (Finset.coe_subset.mpr hBA),
    span_rep_eq_dualAnnihilator_center, Finset.mem_coe, Finset.mem_coe, mem_localize_iff,
    Submodule.mem_dualAnnihilator]
  exact and_congr_right fun _ ↦
    ⟨fun h _ hv ↦ mem_hyperplane_iff_rep.mpr (h _ hv),
      fun h _ hv ↦ mem_hyperplane_iff_rep.mp (h hv)⟩

/-- Every subspace localization `localize A X` is a flat of `matroid A`. -/
theorem isFlat_localize (A : Finset (ℙ K (Dual K V))) (X : Submodule K V) :
    (matroid A).IsFlat (localize A X : Set (ℙ K (Dual K V))) := by
  rw [Matroid.isFlat_iff_closure_eq, matroid_closure_coe_subset (localize_subset A X),
    Finset.coe_inj]
  exact Finset.Subset.antisymm (localize_antitone A (le_center_localize A X)) fun H hH ↦
    mem_localize_iff.mpr ⟨(mem_localize_iff.mp hH).1, center_le_hyperplane hH⟩

/-- A subarrangement `F ⊆ A` is a flat of `matroid A` if and only if `localize A (center F) = F`. -/
theorem isFlat_iff_eq_localize_center {A F : Finset (ℙ K (Dual K V))} (hFA : F ⊆ A) :
    (matroid A).IsFlat (F : Set (ℙ K (Dual K V))) ↔ localize A (center F) = F := by
  rw [Matroid.isFlat_iff_closure_eq, matroid_closure_coe_subset hFA, Finset.coe_inj]

private noncomputable def finsetOfMatroidFlat {A : Finset (ℙ K (Dual K V))}
    (F : (matroid A).Flat) : Finset (ℙ K (Dual K V)) :=
  (A.finite_toSet.subset F.subset_ground).toFinset

private lemma finsetOfMatroidFlat_subset {A : Finset (ℙ K (Dual K V))}
    (F : (matroid A).Flat) : finsetOfMatroidFlat F ⊆ A := fun _ hH ↦
  F.subset_ground ((Set.Finite.mem_toFinset _).mp hH)

private lemma coe_finsetOfMatroidFlat {A : Finset (ℙ K (Dual K V))}
    (F : (matroid A).Flat) :
    (finsetOfMatroidFlat F : Set (ℙ K (Dual K V))) = (F : Set (ℙ K (Dual K V))) :=
  Set.Finite.coe_toFinset _

/-- Canonical order isomorphism between the geometric intersection lattice `Flat A` (ordered by
reverse subspace inclusion) and the matroid flat lattice `(matroid A).Flat` (ordered by set
inclusion). -/
noncomputable def flatOrderIsoMatroidFlat (A : Finset (ℙ K (Dual K V))) :
    Flat A ≃o (matroid A).Flat where
  toFun X := ⟨(localize A X.subspace : Set (ℙ K (Dual K V))), isFlat_localize A X.subspace⟩
  invFun F := ⟨OrderDual.toDual (center (finsetOfMatroidFlat F)),
    mem_flatFinset_iff.mpr ⟨finsetOfMatroidFlat F, finsetOfMatroidFlat_subset F, rfl⟩⟩
  left_inv X := Flat.ext <| by
    have hEq : finsetOfMatroidFlat ⟨(localize A X.subspace : Set (ℙ K (Dual K V))),
        isFlat_localize A X.subspace⟩ = localize A X.subspace :=
      Finset.coe_inj.mp (coe_finsetOfMatroidFlat _)
    change center (finsetOfMatroidFlat _) = X.subspace
    rw [hEq, center_localize_flat X]
  right_inv F := Matroid.Flat.ext fun H ↦ by
    have hflat : (matroid A).IsFlat (finsetOfMatroidFlat F : Set (ℙ K (Dual K V))) := by
      rw [coe_finsetOfMatroidFlat]; exact F.isFlat
    have hloc : localize A (center (finsetOfMatroidFlat F)) = finsetOfMatroidFlat F :=
      (isFlat_iff_eq_localize_center (finsetOfMatroidFlat_subset F)).mp hflat
    change H ∈ (localize A (center (finsetOfMatroidFlat F)) : Set (ℙ K (Dual K V))) ↔ H ∈ F
    rw [hloc, ← SetLike.mem_coe, ← coe_finsetOfMatroidFlat]
  map_rel_iff' := fun {X Y} ↦ by
    change (localize A X.subspace : Set (ℙ K (Dual K V))) ⊆
      (localize A Y.subspace : Set (ℙ K (Dual K V))) ↔ X ≤ Y
    rw [Finset.coe_subset, Flat.le_iff]
    refine ⟨fun h ↦ ?_, localize_antitone A⟩
    rw [← center_localize_flat X, ← center_localize_flat Y]
    exact center_mono h

lemma flatOrderIsoMatroidFlat_def (A : Finset (ℙ K (Dual K V))) (X : Flat A) :
    flatOrderIsoMatroidFlat A X =
      ⟨(localize A X.subspace : Set (ℙ K (Dual K V))), isFlat_localize A X.subspace⟩ := by rfl

@[simp]
theorem coe_flatOrderIsoMatroidFlat_apply (A : Finset (ℙ K (Dual K V))) (X : Flat A) :
    ((flatOrderIsoMatroidFlat A X : (matroid A).Flat) : Set (ℙ K (Dual K V))) =
      (localize A X.subspace : Set (ℙ K (Dual K V))) := by rfl

@[simp, grind =]
theorem mem_flatOrderIsoMatroidFlat_iff {A : Finset (ℙ K (Dual K V))} {X : Flat A}
    {H : ℙ K (Dual K V)} :
    H ∈ flatOrderIsoMatroidFlat A X ↔ H ∈ localize A X.subspace := by rfl

/-- The inverse of `flatOrderIsoMatroidFlat A` sends a bundled matroid flat `F` with underlying
`Finset` `S` to the intersection subspace `center S`. -/
theorem subspace_flatOrderIsoMatroidFlat_symm {A : Finset (ℙ K (Dual K V))}
    {F : (matroid A).Flat} {S : Finset (ℙ K (Dual K V))}
    (hS : (S : Set (ℙ K (Dual K V))) = (F : Set (ℙ K (Dual K V)))) :
    ((flatOrderIsoMatroidFlat A).symm F).subspace = center S := by
  have hEq : finsetOfMatroidFlat F = S :=
    Finset.coe_inj.mp ((coe_finsetOfMatroidFlat F).trans hS.symm)
  change center (finsetOfMatroidFlat F) = center S
  rw [hEq]

/-- `flatOrderIsoMatroidFlat A` intertwines `Flat.rank` with matroid subset rank `rk`. -/
theorem rk_flatOrderIsoMatroidFlat (A : Finset (ℙ K (Dual K V))) (X : Flat A) :
    (matroid A).rk (flatOrderIsoMatroidFlat A X : Set (ℙ K (Dual K V))) = X.rank := by
  rw [coe_flatOrderIsoMatroidFlat_apply, matroid_rk_coe_subset (localize_subset A X.subspace),
    rank_def, center_localize_flat X, Flat.rank_def]

private lemma exists_mem_avoid_hyperplanes [Infinite K] (U : Submodule K V)
    (S : Finset (ℙ K (Dual K V))) (hS : ∀ H ∈ S, ¬ (U ≤ hyperplane H)) :
    ∃ v ∈ U, ∀ H ∈ S, H.rep v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, U.zero_mem, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert H S _ ih =>
    obtain ⟨v, hvU, hvS⟩ := ih fun J hJ ↦ hS J (Finset.mem_insert_of_mem hJ)
    obtain ⟨w, hwU, hwH⟩ : ∃ w ∈ U, H.rep w ≠ 0 := by
      have hle := hS H (Finset.mem_insert_self H S)
      by_contra hall; push Not at hall
      exact hle fun x hx ↦ mem_hyperplane_iff_rep.mpr (hall x hx)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert H S).image fun J ↦ -J.rep v / J.rep w)
    refine ⟨v + t • w, U.add_mem hvU (U.smul_mem t hwU), fun J hJ hzero ↦ ?_⟩
    rw [map_add, map_smul, smul_eq_mul] at hzero
    by_cases hwJ : J.rep w = 0
    · rw [hwJ, mul_zero, add_zero] at hzero
      rcases Finset.mem_insert.mp hJ with rfl | hJS
      · exact hwH hwJ
      · exact hvS J hJS hzero
    · refine ht (Finset.mem_image.mpr ⟨J, hJ, ?_⟩)
      rw [div_eq_iff hwJ, neg_eq_iff_add_eq_zero]
      exact hzero

/-- **Point realization of proper flats over an infinite field**: for any proper flat `F ⊂ A`
(`F ⊆ A`, `(matroid A).IsFlat (F : Set _)`, `F ≠ A`) over an infinite field `K`, there exists a
nonzero vector `v ∈ center F` (`v ≠ 0`) such that `F = localize A (K ∙ v)`. -/
theorem exists_localize_span_singleton_of_isFlat_ne [Infinite K]
    {A F : Finset (ℙ K (Dual K V))} (hFA : F ⊆ A)
    (hF : (matroid A).IsFlat (F : Set (ℙ K (Dual K V)))) (hne : F ≠ A) :
    ∃ v ∈ center F, v ≠ 0 ∧ localize A (K ∙ v) = F := by
  classical
  have hloc : localize A (center F) = F := (isFlat_iff_eq_localize_center hFA).mp hF
  have hnot_sub : ¬ A ⊆ F := fun hAF ↦ hne (Finset.Subset.antisymm hFA hAF)
  obtain ⟨H₀, hH₀A, hH₀F⟩ := Finset.not_subset.mp hnot_sub
  have havoid : ∀ H ∈ A \ F, ¬ (center F ≤ hyperplane H) := by
    intro H hH hle
    have ⟨hHA, hHF⟩ := Finset.mem_sdiff.mp hH
    exact hHF (hloc ▸ mem_localize_iff.mpr ⟨hHA, hle⟩)
  obtain ⟨v, hvF, hv_ne⟩ := exists_mem_avoid_hyperplanes (center F) (A \ F) havoid
  have hv0 : v ≠ 0 := by
    intro rfl
    exact hv_ne H₀ (Finset.mem_sdiff.mpr ⟨hH₀A, hH₀F⟩) (map_zero H₀.rep)
  refine ⟨v, hvF, hv0, ?_⟩
  ext H
  rw [mem_localize_iff, Submodule.span_singleton_le_iff_mem]
  refine ⟨fun ⟨hHA, hvH⟩ ↦ ?_, fun hHF ↦ ⟨hFA hHF, mem_center_iff.mp hvF H hHF⟩⟩
  by_contra hHF
  exact hv_ne H (Finset.mem_sdiff.mpr ⟨hHA, hHF⟩) (mem_hyperplane_iff_rep.mp hvH)

/-- Bundled proper-flat point realization over `[Infinite K]`: for any `F : (matroid A).Flat`
with `F ≠ ⊤`, there exists a nonzero vector `v` in its center realizing `F` as
`(localize A (K ∙ v) : Set _)`. -/
theorem exists_localize_span_singleton_of_flat_ne_top [Infinite K]
    {A : Finset (ℙ K (Dual K V))} {F : (matroid A).Flat} (hF : F ≠ ⊤) :
    ∃ v ∈ ((flatOrderIsoMatroidFlat A).symm F).subspace,
      v ≠ 0 ∧ (localize A (K ∙ v) : Set (ℙ K (Dual K V))) = (F : Set (ℙ K (Dual K V))) := by
  let S := finsetOfMatroidFlat F
  have hSA : S ⊆ A := finsetOfMatroidFlat_subset F
  have hScoe : (S : Set (ℙ K (Dual K V))) = (F : Set (ℙ K (Dual K V))) :=
    coe_finsetOfMatroidFlat F
  have hne : S ≠ A := fun hEq ↦ hF <| Matroid.Flat.ext fun H ↦ by
    rw [← SetLike.mem_coe, ← hScoe, hEq, Matroid.Flat.mem_top_iff, matroid_ground]
  obtain ⟨v, hv, hv0, hloc⟩ :=
    exists_localize_span_singleton_of_isFlat_ne hSA (hScoe ▸ F.isFlat) hne
  rw [subspace_flatOrderIsoMatroidFlat_symm hScoe]
  exact ⟨v, hv, hv0, by rw [hloc, hScoe]⟩

/-- Single-hyperplane contraction rank identity on `matroid A`: for `H ∈ A` and any subset `S`,
`((matroid A) ／ {H}).rk S + 1 = (matroid A).rk (insert H S)`. -/
theorem matroid_contractElem_rk_add_one {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) (S : Set (ℙ K (Dual K V))) :
    ((matroid A) ／ {H}).rk S + 1 = (matroid A).rk (insert H S) := by
  have hrkH : (matroid A).rk ({H} : Set (ℙ K (Dual K V))) = 1 := by
    rw [← Finset.coe_singleton, matroid_rk_coe_subset (Finset.singleton_subset_iff.mpr hH),
      rank_singleton]
  have h := (matroid A).contract_rk_add_rk_eq {H} S
  rwa [hrkH, Set.union_singleton] at h

/-- `Finset` form of single-hyperplane contraction rank on `matroid A`. -/
theorem matroid_contractElem_rk_coe_add_one [DecidableEq (ℙ K (Dual K V))]
    {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)} (hH : H ∈ A)
    (S : Finset (ℙ K (Dual K V))) :
    ((matroid A) ／ {H}).rk (S : Set (ℙ K (Dual K V))) + 1 =
      (matroid A).rk ((insert H S : Finset (ℙ K (Dual K V))) : Set (ℙ K (Dual K V))) := by
  rw [Finset.coe_insert]
  exact matroid_contractElem_rk_add_one hH (S : Set (ℙ K (Dual K V)))

/-- Single-hyperplane contraction nullity identity: for `H ∈ A` and `S ⊆ (A : Set _)` with
`H ∉ S`, `((matroid A) ／ {H}).nullity S = (matroid A).nullity (insert H S)`. -/
theorem matroid_contractElem_nullity {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)}
    (hH : H ∈ A) {S : Set (ℙ K (Dual K V))} (hSA : S ⊆ (A : Set (ℙ K (Dual K V))))
    (hHS : H ∉ S) :
    ((matroid A) ／ {H}).nullity S = (matroid A).nullity (insert H S) := by
  have hSsub : S ⊆ ((matroid A) ／ {H}).E := by
    rw [Matroid.contract_ground, matroid_ground]
    exact fun x hx ↦ ⟨hSA hx, fun hEq ↦ hHS (hEq ▸ hx)⟩
  have hins_sub : insert H S ⊆ (matroid A).E := by
    rw [matroid_ground]; exact Set.insert_subset hH hSA
  have hSfin : S.Finite := A.finite_toSet.subset hSA
  have hrk := matroid_contractElem_rk_add_one hH S
  rw [Matroid.nullity_def, Matroid.nullity_def, Set.inter_eq_self_of_subset_left hSsub,
    Set.inter_eq_self_of_subset_left hins_sub, Set.ncard_insert_of_notMem hHS hSfin, ← hrk]
  omega

/-- `Finset` form of single-hyperplane contraction nullity on `matroid A`. -/
theorem matroid_contractElem_nullity_coe [DecidableEq (ℙ K (Dual K V))]
    {A : Finset (ℙ K (Dual K V))} {H : ℙ K (Dual K V)} (hH : H ∈ A)
    {S : Finset (ℙ K (Dual K V))} (hSA : S ⊆ A) (hHS : H ∉ S) :
    ((matroid A) ／ {H}).nullity (S : Set (ℙ K (Dual K V))) =
      (matroid A).nullity ((insert H S : Finset (ℙ K (Dual K V))) : Set (ℙ K (Dual K V))) := by
  rw [Finset.coe_insert]
  exact matroid_contractElem_nullity hH (Finset.coe_subset.mpr hSA) hHS

/-- Decidability-free additive nullity under a rank-preserving disjoint union in `matroid A`. -/
theorem matroid_nullity_union_of_rk_eq {A T J : Finset (ℙ K (Dual K V))} (hTA : T ⊆ A)
    (hJA : J ⊆ A) (hdisj : Disjoint (T : Set (ℙ K (Dual K V))) (J : Set (ℙ K (Dual K V))))
    (hrk : (matroid A).rk ((T : Set (ℙ K (Dual K V))) ∪ (J : Set (ℙ K (Dual K V)))) =
      (matroid A).rk (T : Set (ℙ K (Dual K V)))) :
    (matroid A).nullity ((T : Set (ℙ K (Dual K V))) ∪ (J : Set (ℙ K (Dual K V)))) =
      (matroid A).nullity (T : Set (ℙ K (Dual K V))) + J.card := by
  have hunion_sub : (T : Set (ℙ K (Dual K V))) ∪ (J : Set (ℙ K (Dual K V))) ⊆ (matroid A).E := by
    rw [matroid_ground]
    exact Set.union_subset (Finset.coe_subset.mpr hTA) (Finset.coe_subset.mpr hJA)
  have hTA' : (T : Set (ℙ K (Dual K V))) ⊆ (matroid A).E := by
    rw [matroid_ground]; exact Finset.coe_subset.mpr hTA
  have hle : (matroid A).rk (T : Set (ℙ K (Dual K V))) ≤ T.card := by
    rw [matroid_rk_coe_subset hTA]; exact rank_le_card T
  rw [Matroid.nullity_def, Matroid.nullity_def, Set.inter_eq_self_of_subset_left hunion_sub,
    Set.inter_eq_self_of_subset_left hTA',
    Set.ncard_union_eq hdisj T.finite_toSet J.finite_toSet, Set.ncard_coe_finset,
    Set.ncard_coe_finset, hrk]
  omega

/-- `Finset`-union additive nullity identity: if `T ⊆ A`, `J ⊆ A`, `Disjoint T J`, and
`(matroid A).rk (T ∪ J) = (matroid A).rk T`, then
`(matroid A).nullity (T ∪ J) = (matroid A).nullity T + J.card`. -/
theorem matroid_nullity_coe_union_of_rk_eq [DecidableEq (ℙ K (Dual K V))]
    {A T J : Finset (ℙ K (Dual K V))} (hTA : T ⊆ A) (hJA : J ⊆ A) (hdisj : Disjoint T J)
    (hrk : (matroid A).rk ((T ∪ J : Finset (ℙ K (Dual K V))) : Set (ℙ K (Dual K V))) =
      (matroid A).rk (T : Set (ℙ K (Dual K V)))) :
    (matroid A).nullity ((T ∪ J : Finset (ℙ K (Dual K V))) : Set (ℙ K (Dual K V))) =
      (matroid A).nullity (T : Set (ℙ K (Dual K V))) + J.card := by
  rw [Finset.coe_union] at hrk ⊢
  exact matroid_nullity_union_of_rk_eq hTA hJA (Finset.disjoint_coe.mpr hdisj) hrk

/-- The finite set of co-covering flats of `F` in `matroid A`: subsets `F' ⊆ A` that are flats
of `matroid A`, contain `F`, and satisfy `(matroid A).rk F' = (matroid A).rk F + 1`. -/
noncomputable def covFlats (A F : Finset (ℙ K (Dual K V))) :
    Finset (Finset (ℙ K (Dual K V))) := by
  classical
  exact A.powerset.filter fun F' ↦
    (matroid A).IsFlat (F' : Set (ℙ K (Dual K V))) ∧ F ⊆ F' ∧
      (matroid A).rk (F' : Set (ℙ K (Dual K V))) =
        (matroid A).rk (F : Set (ℙ K (Dual K V))) + 1

lemma covFlats_def (A F : Finset (ℙ K (Dual K V))) :
    covFlats A F = @Finset.filter _ (fun F' : Finset (ℙ K (Dual K V)) ↦
      (matroid A).IsFlat (F' : Set (ℙ K (Dual K V))) ∧ F ⊆ F' ∧
        (matroid A).rk (F' : Set (ℙ K (Dual K V))) =
          (matroid A).rk (F : Set (ℙ K (Dual K V))) + 1)
      (Classical.decPred _) A.powerset := by
  classical ext F'; simp [covFlats]

@[simp, grind =]
theorem mem_covFlats_iff {A F F' : Finset (ℙ K (Dual K V))} :
    F' ∈ covFlats A F ↔
      F' ⊆ A ∧ (matroid A).IsFlat (F' : Set (ℙ K (Dual K V))) ∧ F ⊆ F' ∧
        (matroid A).rk (F' : Set (ℙ K (Dual K V))) =
          (matroid A).rk (F : Set (ℙ K (Dual K V))) + 1 := by
  classical simp [covFlats]

/-- Geometric rank reformulation of membership in `covFlats A F` when `F ⊆ A`. -/
theorem mem_covFlats_iff_rank {A F F' : Finset (ℙ K (Dual K V))} (hFA : F ⊆ A) :
    F' ∈ covFlats A F ↔
      F' ⊆ A ∧ (matroid A).IsFlat (F' : Set (ℙ K (Dual K V))) ∧ F ⊆ F' ∧
        rank F' = rank F + 1 := by
  rw [mem_covFlats_iff]
  refine and_congr_right fun hF'A ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [matroid_rk_coe_subset hF'A, matroid_rk_coe_subset hFA]

/-- For a flat `F ⊆ A` and any hyperplane `H ∈ A` with `H ∉ F`, the localization
`localize A (center F ⊓ hyperplane H)` belongs to `covFlats A F` and equals the matroid closure
of `insert H (F : Set _)`. -/
theorem localize_inf_hyperplane_mem_covFlats {A F : Finset (ℙ K (Dual K V))} (hFA : F ⊆ A)
    (hF : (matroid A).IsFlat (F : Set (ℙ K (Dual K V)))) {H : ℙ K (Dual K V)} (hHA : H ∈ A)
    (hHF : H ∉ F) :
    localize A (center F ⊓ hyperplane H) ∈ covFlats A F ∧
      (localize A (center F ⊓ hyperplane H) : Set (ℙ K (Dual K V))) =
        (matroid A).closure (insert H (F : Set (ℙ K (Dual K V)))) := by
  classical
  have hcent : center F ⊓ hyperplane H = center (insert H F) := by
    rw [center_insert, inf_comm]
  have hcl : (localize A (center F ⊓ hyperplane H) : Set (ℙ K (Dual K V))) =
      (matroid A).closure (insert H (F : Set (ℙ K (Dual K V)))) := by
    rw [hcent, ← matroid_closure_coe_subset (Finset.insert_subset hHA hFA), Finset.coe_insert]
  have hsubF : F ⊆ localize A (center F ⊓ hyperplane H) := by
    have hloc := (isFlat_iff_eq_localize_center hFA).mp hF
    conv_lhs => rw [← hloc]
    exact localize_antitone A inf_le_left
  have hrk : (matroid A).rk (localize A (center F ⊓ hyperplane H) : Set (ℙ K (Dual K V))) =
      (matroid A).rk (F : Set (ℙ K (Dual K V))) + 1 := by
    rw [hcl, Matroid.rk_closure_eq]
    have hle := Matroid.rk_insert_le ((matroid A).isRkFinite_set (F : Set (ℙ K (Dual K V)))) H
    have hge : (matroid A).rk (F : Set (ℙ K (Dual K V))) ≤
        (matroid A).rk (insert H (F : Set (ℙ K (Dual K V)))) :=
      (matroid A).rk_mono (Set.subset_insert H _)
    have hHA' : H ∈ (matroid A).E := by rw [matroid_ground]; exact hHA
    have hne : (matroid A).rk (insert H (F : Set (ℙ K (Dual K V)))) ≠
        (matroid A).rk (F : Set (ℙ K (Dual K V))) := by
      intro heq
      have hmem := (Matroid.mem_closure_iff_rk_insert_eq
        ((matroid A).isRkFinite_set (F : Set (ℙ K (Dual K V)))) hHA').mpr heq
      rw [hF.closure, Finset.mem_coe] at hmem
      exact hHF hmem
    omega
  exact ⟨mem_covFlats_iff.mpr ⟨localize_subset A _, isFlat_localize A _, hsubF, hrk⟩, hcl⟩

/-- Uniqueness of co-covering flats: if `F ⊆ A` is a flat of `matroid A` and `F' ∈ covFlats A F`
contains `H ∉ F`, then `F' = localize A (center F ⊓ hyperplane H)`. -/
theorem eq_localize_inf_hyperplane_of_mem_covFlats {A F F' : Finset (ℙ K (Dual K V))}
    (hFA : F ⊆ A) (hF : (matroid A).IsFlat (F : Set (ℙ K (Dual K V))))
    (hF' : F' ∈ covFlats A F) {H : ℙ K (Dual K V)} (hHF' : H ∈ F') (hHF : H ∉ F) :
    F' = localize A (center F ⊓ hyperplane H) := by
  obtain ⟨hF'A, hF'flat, hFF', hrkF'⟩ := mem_covFlats_iff.mp hF'
  obtain ⟨hcov₀, hcl₀⟩ := localize_inf_hyperplane_mem_covFlats hFA hF (hF'A hHF') hHF
  obtain ⟨_, hflat₀, _, hrk₀⟩ := mem_covFlats_iff.mp hcov₀
  let L := localize A (center F ⊓ hyperplane H)
  have hLF' : L ⊆ F' := by
    rw [← Finset.coe_subset, hcl₀, ← hF'flat.closure]
    exact (matroid A).closure_subset_closure
      (Set.insert_subset hHF' (Finset.coe_subset.mpr hFF'))
  by_contra hne
  obtain ⟨e, heF', heL⟩ := Finset.not_subset.mp fun hF'L ↦ hne (Finset.Subset.antisymm hF'L hLF')
  have heA : e ∈ (matroid A).E := by rw [matroid_ground]; exact hF'A heF'
  have hrk_ne : (matroid A).rk (insert e (L : Set (ℙ K (Dual K V)))) ≠
      (matroid A).rk (L : Set (ℙ K (Dual K V))) := by
    intro heq
    have hmem := (Matroid.mem_closure_iff_rk_insert_eq
      ((matroid A).isRkFinite_set (L : Set (ℙ K (Dual K V)))) heA).mpr heq
    rw [hflat₀.closure, Finset.mem_coe] at hmem
    exact heL hmem
  have hgt : (matroid A).rk (L : Set (ℙ K (Dual K V))) <
      (matroid A).rk (insert e (L : Set (ℙ K (Dual K V)))) :=
    lt_of_le_of_ne ((matroid A).rk_mono (Set.subset_insert e _)) hrk_ne.symm
  have hle : (matroid A).rk (insert e (L : Set (ℙ K (Dual K V)))) ≤
      (matroid A).rk (F' : Set (ℙ K (Dual K V))) :=
    (matroid A).rk_mono (Set.insert_subset heF' (Finset.coe_subset.mpr hLF'))
  change (matroid A).rk (L : Set (ℙ K (Dual K V))) =
    (matroid A).rk (F : Set (ℙ K (Dual K V))) + 1 at hrk₀
  omega

/-- Every flat `F ⊆ A` of `matroid A` with `(matroid A).rk F < rank A` has at least one
co-covering flat in `covFlats A F`. -/
theorem covFlats_nonempty {A F : Finset (ℙ K (Dual K V))} (hFA : F ⊆ A)
    (hF : (matroid A).IsFlat (F : Set (ℙ K (Dual K V))))
    (hrk : (matroid A).rk (F : Set (ℙ K (Dual K V))) < rank A) :
    (covFlats A F).Nonempty := by
  have hne : F ≠ A := by
    rintro rfl; rw [matroid_rk_coe_subset Finset.Subset.rfl] at hrk; exact lt_irrefl _ hrk
  obtain ⟨H, hHA, hHF⟩ := Finset.not_subset.mp fun hAF ↦ hne (Finset.Subset.antisymm hFA hAF)
  exact ⟨localize A (center F ⊓ hyperplane H),
    (localize_inf_hyperplane_mem_covFlats hFA hF hHA hHF).1⟩

/-- Pairwise disjointness of `(F₁ \ F)` and `(F₂ \ F)` across distinct co-covering flats in
`covFlats A F`. -/
theorem disjoint_sdiff_of_mem_covFlats [DecidableEq (ℙ K (Dual K V))]
    {A F F₁ F₂ : Finset (ℙ K (Dual K V))} (hFA : F ⊆ A)
    (hF : (matroid A).IsFlat (F : Set (ℙ K (Dual K V))))
    (h₁ : F₁ ∈ covFlats A F) (h₂ : F₂ ∈ covFlats A F) (hne : F₁ ≠ F₂) :
    Disjoint (F₁ \ F) (F₂ \ F) := by
  rw [Finset.disjoint_left]
  intro H hH₁ hH₂
  obtain ⟨hHF₁, hHF⟩ := Finset.mem_sdiff.mp hH₁
  have ⟨hHF₂, _⟩ := Finset.mem_sdiff.mp hH₂
  exact hne ((eq_localize_inf_hyperplane_of_mem_covFlats hFA hF h₁ hHF₁ hHF).trans
    (eq_localize_inf_hyperplane_of_mem_covFlats hFA hF h₂ hHF₂ hHF).symm)

/-- Co-covering flat partition: for any flat `F ⊆ A` of `matroid A`, the sets `F' \ F` over
`F' ∈ covFlats A F` partition `A \ F`. -/
theorem biUnion_sdiff_covFlats [DecidableEq (ℙ K (Dual K V))]
    {A F : Finset (ℙ K (Dual K V))} (hFA : F ⊆ A)
    (hF : (matroid A).IsFlat (F : Set (ℙ K (Dual K V)))) :
    ((covFlats A F).biUnion fun F' ↦ F' \ F) = A \ F := by
  ext H
  rw [Finset.mem_biUnion, Finset.mem_sdiff]
  refine ⟨fun ⟨F', hF', hH⟩ ↦ ⟨(mem_covFlats_iff.mp hF').1 (Finset.mem_sdiff.mp hH).1,
      (Finset.mem_sdiff.mp hH).2⟩, fun ⟨hHA, hHF⟩ ↦ ?_⟩
  refine ⟨localize A (center F ⊓ hyperplane H),
    (localize_inf_hyperplane_mem_covFlats hFA hF hHA hHF).1, Finset.mem_sdiff.mpr ⟨?_, hHF⟩⟩
  exact mem_localize_iff.mpr ⟨hHA, inf_le_right⟩

/-- Co-covering flat cardinality identity: `∑ F' ∈ covFlats A F, (F' \ F).card = A.card - F.card`
for any flat `F ⊆ A` of `matroid A`. -/
theorem sum_card_sdiff_covFlats [DecidableEq (ℙ K (Dual K V))]
    {A F : Finset (ℙ K (Dual K V))} (hFA : F ⊆ A)
    (hF : (matroid A).IsFlat (F : Set (ℙ K (Dual K V)))) :
    ∑ F' ∈ covFlats A F, (F' \ F).card = A.card - F.card := by
  rw [← Finset.card_biUnion (fun _ h₁ _ h₂ hne ↦ disjoint_sdiff_of_mem_covFlats hFA hF h₁ h₂ hne),
    biUnion_sdiff_covFlats hFA hF, Finset.card_sdiff_of_subset hFA]

/-- Exact relative-codimension identity for any inclusion `F ⊆ F'` of central arrangements
(without `[Module.Finite K V]`):
`rank F + finrank K (center F ⧸ (center F').comap (center F).subtype) = rank F'`. -/
theorem rank_add_finrank_center_quotient {F F' : Finset (ℙ K (Dual K V))} (hFF' : F ⊆ F') :
    rank F + finrank K (↥(center F) ⧸ (center F').comap (center F).subtype) = rank F' := by
  let π : (V ⧸ center F') →ₗ[K] (V ⧸ center F) := Submodule.factor (center_mono hFF')
  let φ : ↥(center F) →ₗ[K] (V ⧸ center F') := (center F').mkQ.comp (center F).subtype
  have hkerφ : LinearMap.ker φ = (center F').comap (center F).subtype := by
    ext x; simp [φ]
  have hrangeφ : LinearMap.range φ = LinearMap.ker π := by
    ext q
    induction q using Submodule.Quotient.induction_on with | H v =>
    change (∃ x : ↥(center F), (center F').mkQ x.1 = Submodule.Quotient.mk v) ↔
      (center F).mkQ v = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩
    have hdiff : x.1 - v ∈ center F' := (Submodule.Quotient.eq (center F')).mp hx
    have hsub := (center F).sub_mem x.2 (center_mono hFF' hdiff)
    simpa using hsub
  have hequiv : (↥(center F) ⧸ (center F').comap (center F).subtype) ≃ₗ[K]
      ↥(LinearMap.ker π) :=
    (Submodule.quotEquivOfEq _ _ hkerφ.symm).trans
      (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrangeφ))
  have hπ : finrank K ↥(LinearMap.range π) + finrank K ↥(LinearMap.ker π) =
      finrank K (V ⧸ center F') := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.mpr (Submodule.factor_surjective (center_mono hFF')),
    finrank_top, ← rank_def, ← rank_def, ← hequiv.finrank_eq] at hπ
  exact hπ

/-- Every co-covering flat `F' ∈ covFlats A F` (`F ⊆ A`) cuts out a codimension-`1` subspace
`(center F').comap (center F).subtype` inside `center F`. -/
theorem finrank_center_quotient_of_mem_covFlats {A F F' : Finset (ℙ K (Dual K V))}
    (hFA : F ⊆ A) (hF' : F' ∈ covFlats A F) :
    finrank K (↥(center F) ⧸ (center F').comap (center F).subtype) = 1 := by
  obtain ⟨_, _, hFF', hrk⟩ := (mem_covFlats_iff_rank hFA).mp hF'
  have hadd := rank_add_finrank_center_quotient hFF'
  omega

/-- When `(matroid A).rk F + 2 ≤ rank A`, every co-covering flat `F' ∈ covFlats A F` is a
strict proper subarrangement `F' ⊂ A`. -/
theorem ssubset_of_mem_covFlats {A F F' : Finset (ℙ K (Dual K V))}
    (hrk : (matroid A).rk (F : Set (ℙ K (Dual K V))) + 2 ≤ rank A) (hF' : F' ∈ covFlats A F) :
    F' ⊂ A := by
  obtain ⟨hF'A, _, _, hrk'⟩ := mem_covFlats_iff.mp hF'
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hF'A, fun hEq ↦ ?_⟩
  rw [hEq, matroid_rk_coe_subset Finset.Subset.rfl] at hrk'
  omega

/-- When `(matroid A).rk F + 2 ≤ rank A`, every co-covering flat `F' ∈ covFlats A F` satisfies
strict center containment `center A < center F'`. -/
theorem center_lt_of_mem_covFlats {A F F' : Finset (ℙ K (Dual K V))}
    (hrk : (matroid A).rk (F : Set (ℙ K (Dual K V))) + 2 ≤ rank A) (hF' : F' ∈ covFlats A F) :
    center A < center F' := by
  obtain ⟨hF'A, _, _, hrk'⟩ := mem_covFlats_iff.mp hF'
  rw [matroid_rk_coe_subset hF'A] at hrk'
  refine lt_of_le_of_ne (center_mono hF'A) fun hEq ↦ ?_
  have hrkA : rank A = rank F' := by rw [rank_def, rank_def, hEq]
  omega

end FlatsAndCovering

/-! ### 4. Concrete examples -/

section Witnesses

variable (K : Type*) [Field K]

private lemma rank_braidCentral_succ (n : ℕ) : rank (braidCentral K (n + 1)) = n := by
  let e : K ≃ₗ[K] ↥(center (braidCentral K (n + 1))) :=
    { toFun := fun c ↦ ⟨fun _ ↦ c, (mem_center_braidCentral_iff K).mpr fun _ _ ↦ rfl⟩
      invFun := fun x ↦ x.1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (funext fun i ↦
        (mem_center_braidCentral_iff K).mp x.2 0 i) }
  have hadd := rank_add_finrank_center (braidCentral K (n + 1))
  rw [← e.finrank_eq, Module.finrank_self, Module.finrank_fin_fun] at hadd
  omega

/-- Example ($U_{2,2}$): `coordPlanesCentral K` in `Fin 2 → K` is uniform. -/
theorem isUniformArrangement_coordPlanesCentral :
    IsUniformArrangement (coordPlanesCentral K) :=
  isUniformArrangement_of_rank_eq_card
    ((rank_coordPlanesCentral K).trans (coordPlanesCentral_card K).symm)

/-- Dependent uniform example ($U_{2,3}$): `braidCentral K 3` has `3` hyperplanes of rank `2`
and is a uniform arrangement over every field `K`. -/
theorem isUniformArrangement_braidCentral_three :
    IsUniformArrangement (braidCentral K 3) :=
  isUniformArrangement_of_rank_le_two (by rw [rank_braidCentral_succ K 2])

/-- Non-uniform example ($M(K_4)$): `braidCentral K 4` has rank `3` and contains the rank-`2`
triangle `{x₀ - x₁ = 0, x₁ - x₂ = 0, x₀ - x₂ = 0}`, so it is not uniform over any field `K`. -/
theorem not_isUniformArrangement_braidCentral_four :
    ¬ IsUniformArrangement (braidCentral K 4) := by
  classical
  intro hunif
  let H01 : ℙ K (Dual K (Fin 4 → K)) :=
    Projectivization.mk K (braidForm K 0 1) (braidForm_ne_zero K (by decide))
  let H12 : ℙ K (Dual K (Fin 4 → K)) :=
    Projectivization.mk K (braidForm K 1 2) (braidForm_ne_zero K (by decide))
  let H02 : ℙ K (Dual K (Fin 4 → K)) :=
    Projectivization.mk K (braidForm K 0 2) (braidForm_ne_zero K (by decide))
  have hne01_12 : H01 ≠ H12 := fun h ↦ by
    have hker := congrArg hyperplane h
    have hm : (Pi.single 2 (1 : K) : Fin 4 → K) ∈ hyperplane H01 := by
      simp [H01, hyperplane_mk]
    rw [hker] at hm
    simp [H12, hyperplane_mk, Pi.single_eq_same] at hm
  have hne01_02 : H01 ≠ H02 := fun h ↦ by
    have hker := congrArg hyperplane h
    have hm : (Pi.single 2 (1 : K) : Fin 4 → K) ∈ hyperplane H01 := by
      simp [H01, hyperplane_mk]
    rw [hker] at hm
    simp [H02, hyperplane_mk, Pi.single_eq_same] at hm
  have hne12_02 : H12 ≠ H02 := fun h ↦ by
    have hker := congrArg hyperplane h
    have hm : (Pi.single 0 (1 : K) : Fin 4 → K) ∈ hyperplane H12 := by
      simp [H12, hyperplane_mk]
    rw [hker] at hm
    simp [H02, hyperplane_mk, Pi.single_eq_same] at hm
  let B : Finset (ℙ K (Dual K (Fin 4 → K))) := {H01, H12, H02}
  have hBsub : B ⊆ braidCentral K 4 := by
    intro H hH
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl | rfl
    · exact (mem_braidCentral_iff K).mpr ⟨0, 1, by decide, rfl⟩
    · exact (mem_braidCentral_iff K).mpr ⟨1, 2, by decide, rfl⟩
    · exact (mem_braidCentral_iff K).mpr ⟨0, 2, by decide, rfl⟩
  have hBcard : B.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne01_12, hne01_02]),
      Finset.card_pair hne12_02]
  have hcent : center B = center ({H01, H12} : Finset (ℙ K (Dual K (Fin 4 → K)))) := by
    ext x
    simp only [B, mem_center_iff, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, H01, H12, H02, hyperplane_mk, LinearMap.mem_ker, braidForm_apply]
    refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
    rw [sub_eq_zero] at h1 h2 ⊢
    exact h1.trans h2
  have hrkB_le : rank B ≤ 2 := by
    rw [rank_def, hcent, ← rank_def]
    exact (rank_le_card {H01, H12}).trans Finset.card_le_two
  have hrkB_eq := (isUniformArrangement_iff.mp hunif) B hBsub
  rw [hBcard, rank_braidCentral_succ K 3, min_self] at hrkB_eq
  omega

/-- Sharpness of `[Infinite K]` in `exists_localize_span_singleton_of_isFlat_ne`: over `ZMod 2`,
the `3`-line arrangement `{x₀ = 0, x₁ = 0, x₀ - x₁ = 0}` in `Fin 2 → ZMod 2` has proper flat
`∅` (`∅ ≠ A`), yet no vector `v : Fin 2 → ZMod 2` satisfies `localize A (ZMod 2 ∙ v) = ∅`. -/
theorem exists_proper_flat_no_point_localization_zmod_two :
    ∃ A : Finset (ℙ (ZMod 2) (Dual (ZMod 2) (Fin 2 → ZMod 2))),
      IsEssentialCentral A ∧
        (matroid A).IsFlat (∅ : Set (ℙ (ZMod 2) (Dual (ZMod 2) (Fin 2 → ZMod 2)))) ∧
        (∅ : Finset (ℙ (ZMod 2) (Dual (ZMod 2) (Fin 2 → ZMod 2)))) ≠ A ∧
        ∀ v : Fin 2 → ZMod 2, localize A (ZMod 2 ∙ v) ≠ ∅ := by
  classical
  have hp0 : (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 ↦ ZMod 2) 0) ≠ 0 := fun h ↦ by
    simpa [Pi.single_eq_same] using LinearMap.congr_fun h (Pi.single 0 (1 : ZMod 2))
  have hp1 : (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 ↦ ZMod 2) 1) ≠ 0 := fun h ↦ by
    simpa [Pi.single_eq_same] using LinearMap.congr_fun h (Pi.single 1 (1 : ZMod 2))
  let H0 : ℙ (ZMod 2) (Dual (ZMod 2) (Fin 2 → ZMod 2)) :=
    Projectivization.mk (ZMod 2) (LinearMap.proj 0) hp0
  let H1 : ℙ (ZMod 2) (Dual (ZMod 2) (Fin 2 → ZMod 2)) :=
    Projectivization.mk (ZMod 2) (LinearMap.proj 1) hp1
  let Hdiag : ℙ (ZMod 2) (Dual (ZMod 2) (Fin 2 → ZMod 2)) :=
    Projectivization.mk (ZMod 2) (braidForm (ZMod 2) 0 1)
      (braidForm_ne_zero (ZMod 2) (by decide))
  let A : Finset (ℙ (ZMod 2) (Dual (ZMod 2) (Fin 2 → ZMod 2))) := {H0, H1, Hdiag}
  have hess : IsEssentialCentral A := by
    rw [isEssentialCentral_def, Submodule.eq_bot_iff]
    intro x hx
    have hx0 : x 0 = 0 := by
      simpa [H0, hyperplane_mk] using mem_center_iff.mp hx H0 (by simp [A])
    have hx1 : x 1 = 0 := by
      simpa [H1, hyperplane_mk] using mem_center_iff.mp hx H1 (by simp [A])
    ext i; fin_cases i <;> assumption
  have hflat : (matroid A).IsFlat (∅ : Set (ℙ (ZMod 2) (Dual (ZMod 2) (Fin 2 → ZMod 2)))) := by
    simpa only [localize_top, Finset.coe_empty] using isFlat_localize A ⊤
  refine ⟨A, hess, hflat, (Finset.insert_nonempty _ _).ne_empty.symm, fun v hempty ↦ ?_⟩
  have hnot : ∀ H ∈ A, v ∉ hyperplane H := fun H hHA hvH ↦ by
    have hmem : H ∈ localize A (ZMod 2 ∙ v) :=
      mem_localize_iff.mpr ⟨hHA, (Submodule.span_singleton_le_iff_mem v (hyperplane H)).mpr hvH⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty H hmem
  have hv0 : v 0 ≠ 0 := fun h0 ↦
    hnot H0 (by simp [A]) (by simp [H0, hyperplane_mk, h0])
  have hv1 : v 1 ≠ 0 := fun h1 ↦
    hnot H1 (by simp [A]) (by simp [H1, hyperplane_mk, h1])
  have hv01 : v 0 = 1 := by
    rcases (show v 0 = 0 ∨ v 0 = 1 by
      generalize v 0 = a; fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]) with h | h
    · exact (hv0 h).elim
    · exact h
  have hv11 : v 1 = 1 := by
    rcases (show v 1 = 0 ∨ v 1 = 1 by
      generalize v 1 = a; fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]) with h | h
    · exact (hv1 h).elim
    · exact h
  exact hnot Hdiag (by simp [A]) (by
    simp [Hdiag, hyperplane_mk, braidForm_apply, hv01, hv11])

end Witnesses

end HyperplaneArrangement
