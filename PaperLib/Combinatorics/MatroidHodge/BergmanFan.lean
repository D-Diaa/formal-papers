module

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.MatroidHodge.FanProd
public import PaperLib.Combinatorics.MatroidHodge.FanBalancing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bergman Fans of Matroids

Constructs the Bergman simplicial fan `Matroid.bergmanFan M` of a finite loopless nonempty matroid
`M` on a finite ambient type `α`, and establishes its balancing, star product decomposition
`(bergmanFan M).star F ≅ bergmanFan (M ↾ F) × bergmanFan (M ／ F)`, and rank-2 ray equality.

## Main declarations
- `SimplicialFan.liftChowHom`, `SimplicialFan.liftChowHom_mem_piece`: universal algebra
  homomorphism out of a simplicial fan Chow ring.
- `Matroid.groundFinset` and flat/rank/minor helpers.
- `Matroid.BergmanRay`, `Matroid.bergmanFan`, `Matroid.isBalanced_bergmanFan`,
  `Matroid.bergmanFanStarIso`, `Matroid.bergmanFan_rayClass_eq_of_rank_eq_two`.
-/

@[expose] public section

open BigOperators Finset

/-! ### 1. Universal Algebra Homomorphism Out of a Simplicial Fan Chow Ring -/

namespace SimplicialFan

lemma liftChowHom_mem_piece {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (S : SimplicialFan V) (T : SimplicialFan W)
    (φ : V → T.ChowRing)
    (hsr : ∀ τ : Finset V, τ ∉ S.cones → ∏ v ∈ τ, φ v = 0)
    (hlin : ∀ f : V → ℝ, f ∈ S.linForms → ∑ v : V, f v • φ v = 0)
    (h1 : ∀ v, φ v ∈ T.piece 1) {k : ℕ} {x : S.ChowRing} (hx : x ∈ S.piece k) :
    S.liftChowHom φ hsr hlin x ∈ T.piece k := by
  rw [S.piece_eq_span_coneMonomial k] at hx
  refine Submodule.span_induction (fun _ ⟨σ, _, hcard, hEq⟩ ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact (T.piece k).add_mem ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact (T.piece k).smul_mem r ha) hx
  rw [hEq, S.liftChowHom_coneMonomial]
  have hprod : ∀ s : Finset V, (∏ v ∈ s, φ v) ∈ T.piece s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty]
      exact SetLike.GradedOne.one_mem
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
      exact SetLike.GradedMul.mul_mem (h1 a) ih
  rw [← hcard]
  exact hprod σ

end SimplicialFan

/-! ### 2. Matroid Flat, Rank, and Minor Helpers -/

namespace Matroid

section MinorFlatHelpers

variable {α : Type}

lemma restrict_isFlat_iff_of_isFlat {M : Matroid α} {F G : Set α} (hF : M.IsFlat F) :
    (M ↾ F).IsFlat G ↔ M.IsFlat G ∧ G ⊆ F := by
  constructor
  · intro hG
    have hGF : G ⊆ F := hG.subset_ground
    refine ⟨?_, hGF⟩
    rw [isFlat_iff_closure_eq]
    have hcl := hG.closure
    rw [M.restrict_closure_eq hGF hF.subset_ground] at hcl
    have hsub : M.closure G ⊆ F := by
      rw [← hF.closure]; exact M.closure_subset_closure hGF
    rwa [Set.inter_eq_left.mpr hsub] at hcl
  · rintro ⟨hG, hGF⟩
    rw [isFlat_iff_closure_eq, M.restrict_closure_eq hGF hF.subset_ground, hG.closure,
      Set.inter_eq_left.mpr hGF]

lemma contract_isFlat_iff_of_isFlat {M : Matroid α} {F K : Set α} (hF : M.IsFlat F) :
    (M ／ F).IsFlat K ↔ M.IsFlat (F ∪ K) ∧ Disjoint F K := by
  constructor
  · intro hK
    have hsub : K ⊆ M.E \ F := hK.subset_ground
    have hdisj : Disjoint F K := Set.disjoint_left.mpr fun x hxF hxK ↦ (hsub hxK).2 hxF
    refine ⟨?_, hdisj⟩
    rw [isFlat_iff_closure_eq]
    have hcl := hK.closure
    rw [contract_closure_eq, Set.union_comm K F] at hcl
    have hFsub : F ⊆ M.closure (F ∪ K) :=
      Set.subset_union_left.trans
        (M.subset_closure _ (Set.union_subset hF.subset_ground (hsub.trans Set.sdiff_subset)))
    ext x
    constructor
    · intro hx
      by_cases hxF : x ∈ F
      · exact Or.inl hxF
      · exact Or.inr (hcl ▸ ⟨hx, hxF⟩)
    · rintro (hxF | hxK)
      · exact hFsub hxF
      · exact (hcl ▸ hxK).1
  · rintro ⟨hFK, hdisj⟩
    rw [isFlat_iff_closure_eq, contract_closure_eq, Set.union_comm K F, hFK.closure]
    ext x
    simp only [Set.mem_sdiff, Set.mem_union]
    exact ⟨fun ⟨hx, hxF⟩ ↦ hx.resolve_left hxF,
      fun hxK ↦ ⟨Or.inr hxK, fun hxF ↦ Set.disjoint_left.mp hdisj hxF hxK⟩⟩

lemma restr_is_loopless (M : Matroid α) [M.Loopless] {R : Set α} (hR : R ⊆ M.E) :
    (M ↾ R).Loopless := by
  rw [loopless_iff_forall_not_isLoop]
  intro e heR hl
  rw [restrict_isLoop_iff] at hl
  exact (loopless_iff_forall_not_isLoop.mp ‹M.Loopless›) e (hR heR)
    (hl.2.resolve_right (not_not.mpr (hR heR)))

lemma contract_loopless_of_isFlat (M : Matroid α) {F : Set α} (hF : M.IsFlat F) :
    (M ／ F).Loopless := by
  rw [loopless_iff_forall_not_isLoop]
  intro e _ hl
  rw [contract_isLoop_iff_mem_closure, hF.closure] at hl
  exact hl.2 hl.1

lemma restrict_rank_eq (M : Matroid α) {R : Set α} :
    (M ↾ R).rank = M.rk R := by
  rw [← rk_ground (M ↾ R), restrict_ground_eq, M.restrict_rk_eq Set.Subset.rfl]

end MinorFlatHelpers

section FlatHelpers

variable {α : Type} [Finite α]

/-- The ground set of a matroid on a finite ambient type, bundled as a `Finset`. -/
noncomputable def groundFinset (M : Matroid α) : Finset α :=
  M.ground_finite.toFinset

@[simp] lemma mem_groundFinset {M : Matroid α} {e : α} :
    e ∈ groundFinset M ↔ e ∈ M.E :=
  Set.Finite.mem_toFinset _

@[simp] lemma coe_groundFinset (M : Matroid α) :
    (groundFinset M : Set α) = M.E :=
  Set.Finite.coe_toFinset _

lemma card_groundFinset (M : Matroid α) :
    (groundFinset M).card = M.E.ncard := by
  rw [← Set.ncard_coe_finset, coe_groundFinset]

lemma rk_lt_rk_of_isFlat_ssubset {M : Matroid α} {F₁ F₂ : Set α}
    (hF₁ : M.IsFlat F₁) (hF₂ : F₂ ⊆ M.E) (hss : F₁ ⊂ F₂) :
    M.rk F₁ < M.rk F₂ := by
  obtain ⟨e, he₂, he₁⟩ := Set.exists_of_ssubset hss
  have heE : e ∈ M.E := hF₂ he₂
  have hne : M.rk (insert e F₁) ≠ M.rk F₁ := by
    intro heq
    have hmem : e ∈ M.closure F₁ :=
      (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set F₁) heE).mpr heq
    rw [hF₁.closure] at hmem
    exact he₁ hmem
  have hle1 : M.rk F₁ ≤ M.rk (insert e F₁) := M.rk_mono (Set.subset_insert e F₁)
  have hle2 : M.rk (insert e F₁) ≤ M.rk F₂ := M.rk_mono (Set.insert_subset he₂ hss.subset)
  omega

lemma rk_lt_rank_of_isFlat_ssubset {M : Matroid α} {F : Set α}
    (hF : M.IsFlat F) (hss : F ⊂ M.E) :
    M.rk F < M.rank := by
  have h := rk_lt_rk_of_isFlat_ssubset hF Set.Subset.rfl hss
  simpa using h

lemma one_le_rk_of_nonempty {M : Matroid α} [M.Loopless] {X : Set α}
    (hXE : X ⊆ M.E) (hne : X.Nonempty) : 1 ≤ M.rk X := by
  obtain ⟨e, heX⟩ := hne
  have henl : M.IsNonloop e :=
    (loopless_iff_forall_isNonloop.mp ‹M.Loopless›) e (hXE heX)
  have h1 : M.rk {e} = 1 := by
    rw [henl.indep.rk_eq_ncard, Set.ncard_singleton]
  have hle : M.rk {e} ≤ M.rk X := M.rk_mono (Set.singleton_subset_iff.mpr heX)
  omega

lemma one_le_rank_of_loopless_nonempty (M : Matroid α) [M.Loopless] [M.Nonempty] :
    1 ≤ M.rank := by
  have h := one_le_rk_of_nonempty (M := M) (X := M.E) Set.Subset.rfl M.ground_nonempty
  simpa using h

lemma isFlat_empty_of_loopless (M : Matroid α) [M.Loopless] : M.IsFlat ∅ := by
  rw [isFlat_iff_closure_eq]
  ext e
  simp only [Set.mem_empty_iff_false, iff_false]
  intro he
  have heE : e ∈ M.E := M.closure_subset_ground ∅ he
  have hreq := (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set ∅) heE).mp he
  have h1 := one_le_rk_of_nonempty (M := M) (X := {e})
    (Set.singleton_subset_iff.mpr heE) (Set.singleton_nonempty e)
  have h0 : M.rk {e} = 0 := by simpa [rk_empty] using hreq
  omega

lemma rk_insert_eq_add_one_of_isFlat {M : Matroid α} {F : Set α} (hF : M.IsFlat F)
    {e : α} (heE : e ∈ M.E) (heF : e ∉ F) :
    M.rk (insert e F) = M.rk F + 1 := by
  have hle : M.rk (insert e F) ≤ M.rk F + 1 := M.rk_insert_le (M.isRkFinite_set F) e
  have hlt : M.rk F < M.rk (insert e F) :=
    rk_lt_rk_of_isFlat_ssubset hF (Set.insert_subset heE hF.subset_ground)
      (Set.ssubset_insert heF)
  omega

lemma eq_of_isFlat_subset_of_rk_eq {M : Matroid α} {F₁ F₂ : Set α}
    (hF₁ : M.IsFlat F₁) (hF₂ : M.IsFlat F₂) (hsub : F₁ ⊆ F₂) (hrk : M.rk F₁ = M.rk F₂) :
    F₁ = F₂ := by
  by_contra hne
  have hlt := rk_lt_rk_of_isFlat_ssubset hF₁ hF₂.subset_ground
    ⟨hsub, fun h ↦ hne (hsub.antisymm h)⟩
  omega

/-- Steinitz flat insertion: if `F₁ ⊂ F₂` are flats with `M.rk F₁ + 2 ≤ M.rk F₂`, there is a flat
`W` with `F₁ ⊂ W ⊂ F₂` and `M.rk W = M.rk F₁ + 1`. -/
lemma exists_isFlat_between_of_rk_add_two_le {M : Matroid α} {F₁ F₂ : Set α}
    (hF₁ : M.IsFlat F₁) (hF₂ : M.IsFlat F₂) (hsub : F₁ ⊆ F₂) (hgap : M.rk F₁ + 2 ≤ M.rk F₂) :
    ∃ W : Set α, M.IsFlat W ∧ F₁ ⊂ W ∧ W ⊂ F₂ ∧ M.rk W = M.rk F₁ + 1 := by
  have hss : F₁ ⊂ F₂ := by
    refine ⟨hsub, fun h ↦ ?_⟩
    have : F₁ = F₂ := hsub.antisymm h
    subst this; omega
  obtain ⟨e, he₂, he₁⟩ := Set.exists_of_ssubset hss
  have hinsE : insert e F₁ ⊆ M.E := Set.insert_subset (hF₂.subset_ground he₂) hF₁.subset_ground
  refine ⟨M.closure (insert e F₁), M.isFlat_closure _, ?_, ?_, ?_⟩
  · exact ⟨(Set.subset_insert e F₁).trans (M.subset_closure _ hinsE),
      fun h ↦ he₁ (h (M.mem_closure_of_mem (Set.mem_insert e F₁) hinsE))⟩
  · have hWsub : M.closure (insert e F₁) ⊆ F₂ := by
      rw [← hF₂.closure]
      exact M.closure_subset_closure (Set.insert_subset he₂ hsub)
    have hWrk : M.rk (M.closure (insert e F₁)) = M.rk F₁ + 1 := by
      rw [rk_closure_eq, rk_insert_eq_add_one_of_isFlat hF₁ (hF₂.subset_ground he₂) he₁]
    refine ⟨hWsub, fun h ↦ ?_⟩
    have hEq : M.closure (insert e F₁) = F₂ := hWsub.antisymm h
    rw [hEq] at hWrk; omega
  · rw [rk_closure_eq, rk_insert_eq_add_one_of_isFlat hF₁ (hF₂.subset_ground he₂) he₁]

/-- Partition property in a rank-2 flat interval: if `F₁ ⊆ F₂` are flats with
`M.rk F₂ = M.rk F₁ + 2`, then every `e ∈ F₂ \ F₁` lies in a unique flat `W` strictly between
`F₁` and `F₂`. -/
lemma exists_unique_isFlat_between_of_rk_add_two_eq {M : Matroid α} {F₁ F₂ : Set α}
    (hF₁ : M.IsFlat F₁) (hF₂ : M.IsFlat F₂) (hsub : F₁ ⊆ F₂) (hgap : M.rk F₂ = M.rk F₁ + 2)
    {e : α} (he₂ : e ∈ F₂) (he₁ : e ∉ F₁) :
    ∃! W : Set α, M.IsFlat W ∧ F₁ ⊂ W ∧ W ⊂ F₂ ∧ e ∈ W := by
  let W₀ := M.closure (insert e F₁)
  have hinsE : insert e F₁ ⊆ M.E := Set.insert_subset (hF₂.subset_ground he₂) hF₁.subset_ground
  have hW₀_flat : M.IsFlat W₀ := M.isFlat_closure _
  have hW₀_rk : M.rk W₀ = M.rk F₁ + 1 := by
    rw [rk_closure_eq, rk_insert_eq_add_one_of_isFlat hF₁ (hF₂.subset_ground he₂) he₁]
  have hW₀_e : e ∈ W₀ := M.mem_closure_of_mem (Set.mem_insert e F₁) hinsE
  have hW₀_lo : F₁ ⊂ W₀ :=
    ⟨(Set.subset_insert e F₁).trans (M.subset_closure _ hinsE), fun h ↦ he₁ (h hW₀_e)⟩
  have hW₀_hi : W₀ ⊂ F₂ := by
    have hle : W₀ ⊆ F₂ := by
      rw [← hF₂.closure]; exact M.closure_subset_closure (Set.insert_subset he₂ hsub)
    refine ⟨hle, fun h ↦ ?_⟩
    have hEq := hle.antisymm h
    rw [hEq] at hW₀_rk; omega
  refine ⟨W₀, ⟨hW₀_flat, hW₀_lo, hW₀_hi, hW₀_e⟩, fun W ⟨hW_flat, hW_lo, hW_hi, hW_e⟩ ↦ ?_⟩
  have hsub' : W₀ ⊆ W := by
    rw [← hW_flat.closure]; exact M.closure_subset_closure (Set.insert_subset hW_e hW_lo.subset)
  have hlt1 : M.rk F₁ < M.rk W := rk_lt_rk_of_isFlat_ssubset hF₁ hW_flat.subset_ground hW_lo
  have hlt2 : M.rk W < M.rk F₂ := rk_lt_rk_of_isFlat_ssubset hW_flat hF₂.subset_ground hW_hi
  exact (eq_of_isFlat_subset_of_rk_eq hW₀_flat hW_flat hsub' (by omega)).symm

lemma contract_rank_add_rk_eq (M : Matroid α) (C : Set α) :
    (M ／ C).rank + M.rk C = M.rank := by
  have h := M.contract_rk_add_rk_eq C (M.E \ C)
  have h1 : (M ／ C).rk (M.E \ C) = (M ／ C).rank := by
    rw [← contract_ground, rk_ground]
  have h2 : (M.E \ C) ∪ C = M.E ∪ C := Set.sdiff_union_self
  have h3 : M.rk (M.E ∪ C) = M.rank := by
    have heq : (M.E ∪ C) ∩ M.E = M.E := Set.inter_eq_right.mpr Set.subset_union_left
    rw [rk_def, ← eRk_inter_ground, heq, eRk_ground, ← rank_def]
  rw [h1, h2, h3] at h
  exact h

end FlatHelpers

/-! ### 3. Bergman Simplicial Fan, Balancing, Star Decomposition, and Rank-2 Structure -/

section BergmanFanDef

variable {α : Type}

/-- A ray of the Bergman fan of `M`: a nonempty proper flat of `M`, stored as a `Finset α`. -/
@[ext]
structure BergmanRay (M : Matroid α) where
  /-- The underlying finite set of elements of the proper flat. -/
  val : Finset α
  /-- `val` is a flat of `M`. -/
  isFlat : M.IsFlat (val : Set α)
  /-- `val` is nonempty. -/
  nonempty : val.Nonempty
  /-- `val` is a proper subset of `M.E`. -/
  ssubset_ground : (val : Set α) ⊂ M.E

instance instDecidableEqBergmanRay [DecidableEq α] {M : Matroid α} :
    DecidableEq (BergmanRay M) :=
  fun F G ↦ decidable_of_iff (F.val = G.val) ⟨BergmanRay.ext, congrArg BergmanRay.val⟩

noncomputable instance instFintypeBergmanRay [Finite α] {M : Matroid α} :
    Fintype (BergmanRay M) :=
  let _ : Finite (BergmanRay M) :=
    Finite.of_injective BergmanRay.val fun _ _ h ↦ BergmanRay.ext h
  Fintype.ofFinite (BergmanRay M)

lemma BergmanRay.subset_ground {M : Matroid α} (F : BergmanRay M) :
    (F.val : Set α) ⊆ M.E :=
  F.ssubset_ground.subset

/-- Predicate characterizing chains (flags) of proper flats of `M`. -/
def IsFlatChain {M : Matroid α} (σ : Finset (BergmanRay M)) : Prop :=
  ∀ F ∈ σ, ∀ G ∈ σ, F.val ⊆ G.val ∨ G.val ⊆ F.val

instance instDecidablePredIsFlatChain [DecidableEq α] {M : Matroid α} :
    DecidablePred (IsFlatChain (M := M)) := fun σ ↦ by
  unfold IsFlatChain; infer_instance

section BergmanFinite

variable [Finite α]

lemma BergmanRay.val_subset_groundFinset {M : Matroid α} (F : BergmanRay M) :
    F.val ⊆ groundFinset M :=
  fun _ hx ↦ mem_groundFinset.mpr (F.subset_ground hx)

lemma BergmanRay.val_ssubset_groundFinset {M : Matroid α} (F : BergmanRay M) :
    F.val ⊂ groundFinset M := by
  rw [← Finset.coe_ssubset, coe_groundFinset]
  exact F.ssubset_ground

lemma BergmanRay.rk_pos {M : Matroid α} [M.Loopless] (F : BergmanRay M) :
    1 ≤ M.rk (F.val : Set α) :=
  one_le_rk_of_nonempty F.subset_ground (Finset.coe_nonempty.mpr F.nonempty)

lemma BergmanRay.rk_lt_rank {M : Matroid α} (F : BergmanRay M) :
    M.rk (F.val : Set α) < M.rank :=
  rk_lt_rank_of_isFlat_ssubset F.isFlat F.ssubset_ground

lemma isFlatChain_subset_of_rk_le {M : Matroid α} {σ : Finset (BergmanRay M)}
    (hσ : IsFlatChain σ) {F G : BergmanRay M} (hF : F ∈ σ) (hG : G ∈ σ)
    (hrk : M.rk (F.val : Set α) ≤ M.rk (G.val : Set α)) : F.val ⊆ G.val := by
  rcases hσ F hF G hG with h | h
  · exact h
  · by_cases heq : G.val = F.val
    · exact heq.symm.subset
    · have hss : (G.val : Set α) ⊂ (F.val : Set α) :=
        ⟨Finset.coe_subset.mpr h, fun h' ↦
          heq (Finset.coe_injective ((Finset.coe_subset.mpr h).antisymm h'))⟩
      have hlt := rk_lt_rk_of_isFlat_ssubset G.isFlat F.subset_ground hss
      omega

lemma isFlatChain_eq_of_rk_eq {M : Matroid α} {σ : Finset (BergmanRay M)}
    (hσ : IsFlatChain σ) {F G : BergmanRay M} (hF : F ∈ σ) (hG : G ∈ σ)
    (hrk : M.rk (F.val : Set α) = M.rk (G.val : Set α)) : F = G :=
  BergmanRay.ext (Finset.Subset.antisymm
    (isFlatChain_subset_of_rk_le hσ hF hG hrk.le)
    (isFlatChain_subset_of_rk_le hσ hG hF hrk.ge))

/-- In any nonempty flat chain `σ`, there is a maximum element under inclusion. -/
lemma exists_max_of_isFlatChain {M : Matroid α} {σ : Finset (BergmanRay M)}
    (hσ : IsFlatChain σ) (hne : σ.Nonempty) :
    ∃ F ∈ σ, ∀ G ∈ σ, G.val ⊆ F.val := by
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image σ (fun G ↦ M.rk (G.val : Set α)) hne
  exact ⟨F, hF, fun G hG ↦ isFlatChain_subset_of_rk_le hσ hG hF (hmax G hG)⟩

/-- Submodule of linear forms on `BergmanRay M` coming from zero-sum weightings on `M.E`. -/
noncomputable def bergmanLinForms (M : Matroid α) : Submodule ℝ (BergmanRay M → ℝ) where
  carrier := {f | ∃ c : α → ℝ,
    (∑ i ∈ groundFinset M, c i = 0) ∧ ∀ F : BergmanRay M, f F = ∑ i ∈ F.val, c i}
  add_mem' := fun {f g} ⟨c₁, h1, hf⟩ ⟨c₂, h2, hg⟩ ↦
    ⟨c₁ + c₂, by simp [Finset.sum_add_distrib, h1, h2],
      fun F ↦ by simp [hf F, hg F, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, by simp, fun _ ↦ by simp⟩
  smul_mem' := fun r {f} ⟨c, hc, hf⟩ ↦
    ⟨r • c, by simp [← Finset.mul_sum, hc],
      fun F ↦ by simp [hf F, Finset.mul_sum]⟩

lemma mem_bergmanLinForms_iff {M : Matroid α} {f : BergmanRay M → ℝ} :
    f ∈ bergmanLinForms M ↔
      ∃ c : α → ℝ, (∑ i ∈ groundFinset M, c i = 0) ∧
        ∀ F : BergmanRay M, f F = ∑ i ∈ F.val, c i :=
  Iff.rfl

/-- Every flat chain has cardinality at most `M.rank - 1`. -/
lemma isFlatChain_card_le {M : Matroid α} [M.Loopless] {σ : Finset (BergmanRay M)}
    (hσ : IsFlatChain σ) : σ.card ≤ M.rank - 1 := by
  classical
  have hinj : Set.InjOn (fun F : BergmanRay M ↦ M.rk (F.val : Set α)) σ :=
    fun F hF G hG hEq ↦ isFlatChain_eq_of_rk_eq hσ hF hG hEq
  have hmap : σ.image (fun F : BergmanRay M ↦ M.rk (F.val : Set α)) ⊆
      Finset.Ico 1 M.rank := by
    intro r hr
    obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_Ico.mpr ⟨F.rk_pos, F.rk_lt_rank⟩
  calc σ.card = (σ.image (fun F : BergmanRay M ↦ M.rk (F.val : Set α))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ico 1 M.rank).card := Finset.card_le_card hmap
    _ = M.rank - 1 := Nat.card_Ico 1 M.rank

/-- Given a flat chain `σ` and a missing rank `r ∈ [1, M.rank - 1]`, find the largest flat `G_lo`
in `{∅} ∪ σ` of rank `< r` and the smallest flat `G_hi` in `{M.E} ∪ σ` of rank `> r`. -/
private lemma exists_flat_bracket {M : Matroid α} [M.Loopless]
    {σ : Finset (BergmanRay M)} (hσ : IsFlatChain σ) {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r < M.rank) (_hmiss : ∀ F ∈ σ, M.rk (F.val : Set α) ≠ r) :
    ∃ G_lo G_hi : Finset α,
      M.IsFlat (G_lo : Set α) ∧ M.IsFlat (G_hi : Set α) ∧ G_lo ⊆ G_hi ∧
      M.rk (G_lo : Set α) < r ∧ r < M.rk (G_hi : Set α) ∧
      (G_lo = ∅ ∨ ∃ F ∈ σ, F.val = G_lo) ∧
      (G_hi = groundFinset M ∨ ∃ F ∈ σ, F.val = G_hi) ∧
      (∀ F ∈ σ, M.rk (F.val : Set α) < r → F.val ⊆ G_lo) ∧
      (∀ F ∈ σ, r < M.rk (F.val : Set α) → G_hi ⊆ F.val) := by
  classical
  let below := σ.filter fun F ↦ M.rk (F.val : Set α) < r
  let above := σ.filter fun F ↦ r < M.rk (F.val : Set α)
  by_cases hbe : below.Nonempty
  · obtain ⟨F₁, hF₁, hmax⟩ := Finset.exists_max_image below (fun G ↦ M.rk (G.val : Set α)) hbe
    have hF₁σ : F₁ ∈ σ := (Finset.mem_filter.mp hF₁).1
    have hF₁rk : M.rk (F₁.val : Set α) < r := (Finset.mem_filter.mp hF₁).2
    by_cases hab : above.Nonempty
    · obtain ⟨F₂, hF₂, hmin⟩ := Finset.exists_min_image above (fun G ↦ M.rk (G.val : Set α)) hab
      have hF₂σ : F₂ ∈ σ := (Finset.mem_filter.mp hF₂).1
      have hF₂rk : r < M.rk (F₂.val : Set α) := (Finset.mem_filter.mp hF₂).2
      refine ⟨F₁.val, F₂.val, F₁.isFlat, F₂.isFlat,
        isFlatChain_subset_of_rk_le hσ hF₁σ hF₂σ (by omega), hF₁rk, hF₂rk,
        Or.inr ⟨F₁, hF₁σ, rfl⟩, Or.inr ⟨F₂, hF₂σ, rfl⟩, ?_, ?_⟩
      · intro F hF hFrk
        exact isFlatChain_subset_of_rk_le hσ hF hF₁σ (hmax F (Finset.mem_filter.mpr ⟨hF, hFrk⟩))
      · intro F hF hFrk
        exact isFlatChain_subset_of_rk_le hσ hF₂σ hF (hmin F (Finset.mem_filter.mpr ⟨hF, hFrk⟩))
    · rw [Finset.not_nonempty_iff_eq_empty] at hab
      refine ⟨F₁.val, groundFinset M, F₁.isFlat, by rw [coe_groundFinset]; exact M.ground_isFlat,
        F₁.val_subset_groundFinset, hF₁rk, by rw [coe_groundFinset, rk_ground]; exact hr2,
        Or.inr ⟨F₁, hF₁σ, rfl⟩, Or.inl rfl, ?_, ?_⟩
      · intro F hF hFrk
        exact isFlatChain_subset_of_rk_le hσ hF hF₁σ (hmax F (Finset.mem_filter.mpr ⟨hF, hFrk⟩))
      · intro F hF hFrk
        have : F ∈ above := Finset.mem_filter.mpr ⟨hF, hFrk⟩
        rw [hab] at this; exact absurd this (Finset.notMem_empty F)
  · rw [Finset.not_nonempty_iff_eq_empty] at hbe
    by_cases hab : above.Nonempty
    · obtain ⟨F₂, hF₂, hmin⟩ := Finset.exists_min_image above (fun G ↦ M.rk (G.val : Set α)) hab
      have hF₂σ : F₂ ∈ σ := (Finset.mem_filter.mp hF₂).1
      have hF₂rk : r < M.rk (F₂.val : Set α) := (Finset.mem_filter.mp hF₂).2
      refine ⟨∅, F₂.val, by simpa using isFlat_empty_of_loopless M, F₂.isFlat,
        Finset.empty_subset _, by simp; omega, hF₂rk,
        Or.inl rfl, Or.inr ⟨F₂, hF₂σ, rfl⟩, ?_, ?_⟩
      · intro F hF hFrk
        have : F ∈ below := Finset.mem_filter.mpr ⟨hF, hFrk⟩
        rw [hbe] at this; exact absurd this (Finset.notMem_empty F)
      · intro F hF hFrk
        exact isFlatChain_subset_of_rk_le hσ hF₂σ hF (hmin F (Finset.mem_filter.mpr ⟨hF, hFrk⟩))
    · rw [Finset.not_nonempty_iff_eq_empty] at hab
      refine ⟨∅, groundFinset M, by simpa using isFlat_empty_of_loopless M,
        by rw [coe_groundFinset]; exact M.ground_isFlat, Finset.empty_subset _,
        by simp; omega, by rw [coe_groundFinset, rk_ground]; exact hr2,
        Or.inl rfl, Or.inl rfl, ?_, ?_⟩
      · intro F hF hFrk
        have : F ∈ below := Finset.mem_filter.mpr ⟨hF, hFrk⟩
        rw [hbe] at this; exact absurd this (Finset.notMem_empty F)
      · intro F hF hFrk
        have : F ∈ above := Finset.mem_filter.mpr ⟨hF, hFrk⟩
        rw [hab] at this; exact absurd this (Finset.notMem_empty F)

/-- Every non-maximal flat chain extends by at least one proper flat. -/
private lemma exists_insert_isFlatChain [DecidableEq α] {M : Matroid α} [M.Loopless]
    {σ : Finset (BergmanRay M)} (hσ : IsFlatChain σ) (hcard : σ.card < M.rank - 1) :
    ∃ W : BergmanRay M, W ∉ σ ∧ IsFlatChain (insert W σ) := by
  classical
  have hsub : σ.image (fun F : BergmanRay M ↦ M.rk (F.val : Set α)) ⊆ Finset.Ico 1 M.rank := by
    intro r hr
    obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_Ico.mpr ⟨F.rk_pos, F.rk_lt_rank⟩
  have himg_lt : (σ.image (fun F : BergmanRay M ↦ M.rk (F.val : Set α))).card <
      (Finset.Ico 1 M.rank).card := by
    rw [Nat.card_Ico]; exact Finset.card_image_le.trans_lt hcard
  obtain ⟨r, hrIco, hr_not⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ by rw [hEq] at himg_lt; omega⟩)
  rw [Finset.mem_Ico] at hrIco
  have hmiss : ∀ F ∈ σ, M.rk (F.val : Set α) ≠ r := fun F hF hEq ↦
    hr_not (Finset.mem_image.mpr ⟨F, hF, hEq⟩)
  obtain ⟨G_lo, G_hi, hGlo_flat, hGhi_flat, hsub_lh, hGlo_rk, hGhi_rk, _, _, hbel, habv⟩ :=
    exists_flat_bracket hσ hrIco.1 hrIco.2 hmiss
  obtain ⟨W_set, hW_flat, hW_lo, hW_hi, hW_rk⟩ := exists_isFlat_between_of_rk_add_two_le
    hGlo_flat hGhi_flat (Finset.coe_subset.mpr hsub_lh) (by omega)
  let W_fin : Finset α := (Set.toFinite W_set).toFinset
  have hW_coe : (W_fin : Set α) = W_set := Set.Finite.coe_toFinset _
  have hW_ne : W_fin.Nonempty := by
    rw [← Finset.coe_nonempty, hW_coe]
    obtain ⟨e, heW, _⟩ := Set.exists_of_ssubset hW_lo
    exact ⟨e, heW⟩
  have hW_ss : (W_fin : Set α) ⊂ M.E := by
    rw [hW_coe]
    exact lt_of_lt_of_le hW_hi hGhi_flat.subset_ground
  let W : BergmanRay M := ⟨W_fin, hW_coe.symm ▸ hW_flat, hW_ne, hW_ss⟩
  have hW_sub_hi : W.val ⊆ G_hi := by
    rw [← Finset.coe_subset, hW_coe]; exact hW_hi.subset
  have hlo_sub_W : G_lo ⊆ W.val := by
    rw [← Finset.coe_subset, hW_coe]; exact hW_lo.subset
  have hW_not : W ∉ σ := fun hWσ ↦ by
    have hne : M.rk (W.val : Set α) ≠ r := hmiss W hWσ
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsubW : W.val ⊆ G_lo := hbel W hWσ hlt
      exact hW_lo.2 (by rw [← hW_coe]; exact Finset.coe_subset.mpr hsubW)
    · have hsubW : G_hi ⊆ W.val := habv W hWσ hgt
      exact hW_hi.2 (by rw [← hW_coe]; exact Finset.coe_subset.mpr hsubW)
  refine ⟨W, hW_not, fun A hA B hB ↦ ?_⟩
  rcases Finset.mem_insert.mp hA with rfl | hAσ
  · rcases Finset.mem_insert.mp hB with rfl | hBσ
    · exact Or.inl Subset.rfl
    · rcases lt_or_gt_of_ne (hmiss B hBσ) with hlt | hgt
      · exact Or.inr ((hbel B hBσ hlt).trans hlo_sub_W)
      · exact Or.inl (hW_sub_hi.trans (habv B hBσ hgt))
  · rcases Finset.mem_insert.mp hB with rfl | hBσ
    · rcases lt_or_gt_of_ne (hmiss A hAσ) with hlt | hgt
      · exact Or.inl ((hbel A hAσ hlt).trans hlo_sub_W)
      · exact Or.inr (hW_sub_hi.trans (habv A hAσ hgt))
    · exact hσ A hAσ B hBσ

/-- Simpliciality of `bergmanLinForms` on every flat chain. -/
private lemma bergman_simplicial {M : Matroid α} {σ : Finset (BergmanRay M)}
    (hσ : IsFlatChain σ) (t : BergmanRay M → ℝ) :
    ∃ f ∈ bergmanLinForms M, ∀ F ∈ σ, f F = t F := by
  classical
  suffices h : ∀ n (s : Finset (BergmanRay M)), s.card = n → IsFlatChain s →
      ∃ c : α → ℝ, (∑ i ∈ groundFinset M, c i = 0) ∧ ∀ F ∈ s, ∑ i ∈ F.val, c i = t F by
    obtain ⟨c, hsum, heq⟩ := h σ.card σ rfl hσ
    exact ⟨fun F ↦ ∑ i ∈ F.val, c i, ⟨c, hsum, fun _ ↦ rfl⟩, heq⟩
  intro n
  induction n with
  | zero =>
    intro s hs _
    rw [Finset.card_eq_zero] at hs; subst hs
    exact ⟨0, by simp, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | succ m ih =>
    intro s hs hchain
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨Fmax, hFmax, hmax⟩ := exists_max_of_isFlatChain hchain hne
    let s' := s.erase Fmax
    have hs'card : s'.card = m := by
      dsimp only [s']; rw [Finset.card_erase_of_mem hFmax, hs]; simp
    have hs'chain : IsFlatChain s' := fun A hA B hB ↦
      hchain A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB)
    obtain ⟨c', hc'_sum, hc'_eq⟩ := ih s' hs'card hs'chain
    have hex_a : ∃ a ∈ Fmax.val, ∀ F ∈ s', a ∉ F.val := by
      by_cases hs'ne : s'.Nonempty
      · obtain ⟨Gprev, hGprev, hgmax⟩ := exists_max_of_isFlatChain hs'chain hs'ne
        have hsub : Gprev.val ⊆ Fmax.val := hmax Gprev (Finset.mem_of_mem_erase hGprev)
        have hneG : Gprev.val ≠ Fmax.val := fun hEq ↦
          (Finset.ne_of_mem_erase hGprev) (BergmanRay.ext hEq)
        obtain ⟨a, haF, haG⟩ := Finset.exists_of_ssubset
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneG⟩)
        exact ⟨a, haF, fun F hF ha ↦ haG (hgmax F hF ha)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hs'ne
        obtain ⟨a, ha⟩ := Fmax.nonempty
        exact ⟨a, ha, fun F hF ↦ by simp [hs'ne] at hF⟩
    obtain ⟨a, haF, ha_out⟩ := hex_a
    obtain ⟨b, hbE, hbF⟩ := Finset.exists_of_ssubset Fmax.val_ssubset_groundFinset
    have haE : a ∈ groundFinset M := Fmax.val_subset_groundFinset haF
    have hab : a ≠ b := fun h ↦ hbF (h ▸ haF)
    let δ : ℝ := t Fmax - ∑ i ∈ Fmax.val, c' i
    let c : α → ℝ := fun i ↦ c' i + (if i = a then δ else 0) - (if i = b then δ else 0)
    refine ⟨c, ?_, fun F hF ↦ ?_⟩
    · simp only [c, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        haE, hbE, ↓reduceIte, hc'_sum]
      ring
    · by_cases hFeq : F = Fmax
      · subst hFeq
        simp only [c, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          haF, hbF, ↓reduceIte, δ]
        ring
      · have hFs' : F ∈ s' := Finset.mem_erase.mpr ⟨hFeq, hF⟩
        have haF' : a ∉ F.val := ha_out F hFs'
        have hbF' : b ∉ F.val := fun hb ↦ hbF (hmax F hF hb)
        simp only [c, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          haF', hbF', ↓reduceIte, add_zero, sub_zero]
        exact hc'_eq F hFs'

variable [DecidableEq α]

/-- The **Bergman simplicial fan** `Σ_M` of a finite loopless matroid `M`. -/
noncomputable def bergmanFan (M : Matroid α) [M.Loopless] :
    SimplicialFan (BergmanRay M) where
  dim := M.rank - 1
  cones := Finset.univ.filter (IsFlatChain (M := M))
  empty_mem := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro _ h; exact absurd h (Finset.notMem_empty _)
  singleton_mem F := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro A hA B hB
    rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB]
    exact Or.inl Subset.rfl
  down_closed {σ τ} hσ hτσ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro A hA B hB
    exact hσ A (hτσ hA) B (hτσ hB)
  card_le_dim {σ} hσ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact isFlatChain_card_le hσ
  pure {σ} hσ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    suffices h : ∀ k (s : Finset (BergmanRay M)), IsFlatChain s → M.rank - 1 - s.card = k →
        ∃ τ : Finset (BergmanRay M), IsFlatChain τ ∧ s ⊆ τ ∧ τ.card = M.rank - 1 by
      obtain ⟨τ, hτ, hsub, hcard⟩ := h (M.rank - 1 - σ.card) σ hσ rfl
      exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩, hsub, hcard⟩
    intro k
    induction k with
    | zero =>
      intro s hs h0
      have hle := isFlatChain_card_le hs
      exact ⟨s, hs, Subset.rfl, by omega⟩
    | succ m ih =>
      intro s hs hgap
      obtain ⟨W, hW_not, hW_chain⟩ := exists_insert_isFlatChain hs (by omega)
      have hcard' : (insert W s).card = s.card + 1 := Finset.card_insert_of_notMem hW_not
      obtain ⟨τ, hτ, hsub, hcard⟩ := ih (insert W s) hW_chain (by omega)
      exact ⟨τ, hτ, (Finset.subset_insert W s).trans hsub, hcard⟩
  linForms := bergmanLinForms M
  simplicial {σ} hσ t := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact bergman_simplicial hσ t

@[simp] lemma bergmanFan_dim (M : Matroid α) [M.Loopless] :
    (bergmanFan M).dim = M.rank - 1 := rfl

@[simp] lemma mem_bergmanFan_cones_iff (M : Matroid α) [M.Loopless]
    {σ : Finset (BergmanRay M)} :
    σ ∈ (bergmanFan M).cones ↔ IsFlatChain σ := by
  simp [bergmanFan]

@[simp] lemma mem_bergmanFan_linForms_iff (M : Matroid α) [M.Loopless]
    {f : BergmanRay M → ℝ} :
    f ∈ (bergmanFan M).linForms ↔
      ∃ c : α → ℝ, (∑ i ∈ groundFinset M, c i = 0) ∧
        ∀ F : BergmanRay M, f F = ∑ i ∈ F.val, c i :=
  Iff.rfl

/-- Every Bergman fan is balanced (with constant weight `1`). -/
theorem isBalanced_bergmanFan (M : Matroid α) [M.Loopless] :
    (bergmanFan M).IsBalanced := by
  classical
  intro τ hτ hcard f hf hfz
  rw [mem_bergmanFan_cones_iff] at hτ
  rw [bergmanFan_dim] at hcard
  obtain ⟨c, hc_sum, hfc⟩ := (mem_bergmanFan_linForms_iff M).mp hf
  -- Find the unique missing rank `r ∈ [1, M.rank - 1]` omitted by `τ`.
  have hinj : Set.InjOn (fun F : BergmanRay M ↦ M.rk (F.val : Set α)) τ :=
    fun A hA B hB hEq ↦ isFlatChain_eq_of_rk_eq hτ hA hB hEq
  have hsub : τ.image (fun F : BergmanRay M ↦ M.rk (F.val : Set α)) ⊆ Finset.Ico 1 M.rank := by
    intro k hk
    obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Ico.mpr ⟨F.rk_pos, F.rk_lt_rank⟩
  have hcard_img : (τ.image (fun F : BergmanRay M ↦ M.rk (F.val : Set α))).card = M.rank - 2 := by
    rw [Finset.card_image_of_injOn hinj]; omega
  have hcard_diff : (Finset.Ico 1 M.rank \
      τ.image (fun F : BergmanRay M ↦ M.rk (F.val : Set α))).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.card_Ico, hcard_img]; omega
  obtain ⟨r, hr_sdiff⟩ := Finset.card_eq_one.mp hcard_diff
  have hr_mem : r ∈ Finset.Ico 1 M.rank \
      τ.image (fun F : BergmanRay M ↦ M.rk (F.val : Set α)) := by rw [hr_sdiff]; simp
  obtain ⟨hrIco, hr_not⟩ := Finset.mem_sdiff.mp hr_mem
  rw [Finset.mem_Ico] at hrIco
  have hmiss : ∀ F ∈ τ, M.rk (F.val : Set α) ≠ r := fun F hF hEq ↦
    hr_not (Finset.mem_image.mpr ⟨F, hF, hEq⟩)
  -- Every other rank in `[1, M.rank - 1]` is attained in `τ`.
  have hhit : ∀ k : ℕ, 1 ≤ k → k < M.rank → k ≠ r →
      ∃ F ∈ τ, M.rk (F.val : Set α) = k := by
    intro k hk1 hk2 hne
    by_contra hnone
    have hk_sdiff : k ∈ Finset.Ico 1 M.rank \
        τ.image (fun F : BergmanRay M ↦ M.rk (F.val : Set α)) := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, hk2⟩, fun hm ↦ ?_⟩
      obtain ⟨F, hF, hEq⟩ := Finset.mem_image.mp hm
      exact hnone ⟨F, hF, hEq⟩
    rw [hr_sdiff, Finset.mem_singleton] at hk_sdiff
    exact hne hk_sdiff
  obtain ⟨G_lo, G_hi, hGlo_flat, hGhi_flat, hsub_lh, hGlo_rk, hGhi_rk, hGlo_src, hGhi_src,
      hbel, habv⟩ := exists_flat_bracket hτ hrIco.1 hrIco.2 hmiss
  have hGlo_rk_eq : M.rk (G_lo : Set α) = r - 1 := by
    by_cases hr1 : r = 1
    · omega
    · obtain ⟨F, hF, hFrk⟩ := hhit (r - 1) (by omega) (by omega) (by omega)
      have hle : M.rk (F.val : Set α) ≤ M.rk (G_lo : Set α) :=
        M.rk_mono (Finset.coe_subset.mpr (hbel F hF (by omega)))
      omega
  have hGhi_rk_eq : M.rk (G_hi : Set α) = r + 1 := by
    by_cases hrmax : r + 1 = M.rank
    · have hle : M.rk (G_hi : Set α) ≤ M.rank := M.rk_le_rank _
      omega
    · obtain ⟨F, hF, hFrk⟩ := hhit (r + 1) (by omega) (by omega) (by omega)
      have hle : M.rk (G_hi : Set α) ≤ M.rk (F.val : Set α) :=
        M.rk_mono (Finset.coe_subset.mpr (habv F hF (by omega)))
      omega
  have hgap : M.rk (G_hi : Set α) = M.rk (G_lo : Set α) + 2 := by omega
  have hsum_lo : ∑ i ∈ G_lo, c i = 0 := by
    rcases hGlo_src with rfl | ⟨F, hF, rfl⟩
    · simp
    · rw [← hfc F]; exact hfz F hF
  have hsum_hi : ∑ i ∈ G_hi, c i = 0 := by
    rcases hGhi_src with rfl | ⟨F, hF, rfl⟩
    · exact hc_sum
    · rw [← hfc F]; exact hfz F hF
  let rays := Finset.univ.filter fun W : BergmanRay M ↦
    W ∉ τ ∧ insert W τ ∈ (bergmanFan M).cones
  -- Characterize `W ∈ rays` as `G_lo ⊂ W.val ⊂ G_hi`.
  have hmem_rays : ∀ W : BergmanRay M, W ∈ rays ↔ G_lo ⊂ W.val ∧ W.val ⊂ G_hi := by
    intro W
    simp only [rays, Finset.mem_filter, Finset.mem_univ, true_and, mem_bergmanFan_cones_iff]
    constructor
    · rintro ⟨hWnot, hWins⟩
      have hWrk : M.rk (W.val : Set α) = r := by
        by_contra hne
        obtain ⟨F, hF, hFrk⟩ := hhit (M.rk (W.val : Set α)) W.rk_pos W.rk_lt_rank hne
        have hWF : W = F := isFlatChain_eq_of_rk_eq hWins (Finset.mem_insert_self W τ)
          (Finset.mem_insert_of_mem hF) hFrk.symm
        exact hWnot (hWF ▸ hF)
      constructor
      · rcases hGlo_src with rfl | ⟨F, hF, rfl⟩
        · exact Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.empty_subset _, fun h ↦ W.nonempty.ne_empty h.symm⟩
        · have hsubW : F.val ⊆ W.val := isFlatChain_subset_of_rk_le hWins
            (Finset.mem_insert_of_mem hF) (Finset.mem_insert_self W τ) (by omega)
          exact Finset.ssubset_iff_subset_ne.mpr
            ⟨hsubW, fun h ↦ hWnot (BergmanRay.ext h.symm ▸ hF)⟩
      · rcases hGhi_src with rfl | ⟨F, hF, rfl⟩
        · exact W.val_ssubset_groundFinset
        · have hsubW : W.val ⊆ F.val := isFlatChain_subset_of_rk_le hWins
            (Finset.mem_insert_self W τ) (Finset.mem_insert_of_mem hF) (by omega)
          exact Finset.ssubset_iff_subset_ne.mpr
            ⟨hsubW, fun h ↦ hWnot (BergmanRay.ext h ▸ hF)⟩
    · rintro ⟨hloW, hWhi⟩
      have hWnot : W ∉ τ := fun hWτ ↦ by
        rcases lt_or_gt_of_ne (hmiss W hWτ) with hlt | hgt
        · exact hloW.2 (hbel W hWτ hlt)
        · exact hWhi.2 (habv W hWτ hgt)
      refine ⟨hWnot, fun A hA B hB ↦ ?_⟩
      rcases Finset.mem_insert.mp hA with rfl | hAτ
      · rcases Finset.mem_insert.mp hB with rfl | hBτ
        · exact Or.inl Subset.rfl
        · rcases lt_or_gt_of_ne (hmiss B hBτ) with hlt | hgt
          · exact Or.inr ((hbel B hBτ hlt).trans hloW.1)
          · exact Or.inl (hWhi.1.trans (habv B hBτ hgt))
      · rcases Finset.mem_insert.mp hB with rfl | hBτ
        · rcases lt_or_gt_of_ne (hmiss A hAτ) with hlt | hgt
          · exact Or.inl ((hbel A hAτ hlt).trans hloW.1)
          · exact Or.inr (hWhi.1.trans (habv A hAτ hgt))
        · exact hτ A hAτ B hBτ
  -- Each `W ∈ rays` has `f W = ∑ i ∈ W.val \ G_lo, c i`.
  have hsum_step : ∑ W ∈ rays, f W = ∑ W ∈ rays, ∑ i ∈ W.val \ G_lo, c i := by
    refine Finset.sum_congr rfl fun W hW ↦ ?_
    have hsubW : G_lo ⊆ W.val := ((hmem_rays W).mp hW).1.1
    rw [hfc W, ← Finset.sum_sdiff hsubW, hsum_lo, add_zero]
  rw [hsum_step]
  -- The sets `W.val \ G_lo` (`W ∈ rays`) partition `G_hi \ G_lo`.
  have hdisj : (rays : Set (BergmanRay M)).PairwiseDisjoint (fun W ↦ W.val \ G_lo) := by
    intro W₁ hW₁ W₂ hW₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨heW₁, heGlo⟩ := Finset.mem_sdiff.mp he₁
    obtain ⟨heW₂, _⟩ := Finset.mem_sdiff.mp he₂
    obtain ⟨hlo₁, hhi₁⟩ := (hmem_rays W₁).mp hW₁
    obtain ⟨hlo₂, hhi₂⟩ := (hmem_rays W₂).mp hW₂
    have heGhi : e ∈ (G_hi : Set α) := Finset.mem_coe.mpr (hhi₁.1 heW₁)
    obtain ⟨_, _, huniq⟩ := exists_unique_isFlat_between_of_rk_add_two_eq
      hGlo_flat hGhi_flat (Finset.coe_subset.mpr hsub_lh) hgap heGhi
      (by simpa using heGlo)
    have h1 := huniq (W₁.val : Set α)
      ⟨W₁.isFlat, Finset.coe_ssubset.mpr hlo₁, Finset.coe_ssubset.mpr hhi₁, heW₁⟩
    have h2 := huniq (W₂.val : Set α)
      ⟨W₂.isFlat, Finset.coe_ssubset.mpr hlo₂, Finset.coe_ssubset.mpr hhi₂, heW₂⟩
    exact hne (BergmanRay.ext (Finset.coe_injective (h1.trans h2.symm)))
  have hbiUnion : rays.biUnion (fun W ↦ W.val \ G_lo) = G_hi \ G_lo := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨W, hW, heW, heGlo⟩
      exact ⟨((hmem_rays W).mp hW).2.1 heW, heGlo⟩
    · rintro ⟨heGhi, heGlo⟩
      obtain ⟨W_set, ⟨hW_flat, hW_lo, hW_hi, heW⟩, _⟩ :=
        exists_unique_isFlat_between_of_rk_add_two_eq
          hGlo_flat hGhi_flat (Finset.coe_subset.mpr hsub_lh) hgap heGhi (by simpa using heGlo)
      let W_fin : Finset α := (Set.toFinite W_set).toFinset
      have hW_coe : (W_fin : Set α) = W_set := Set.Finite.coe_toFinset _
      have heW' : e ∈ W_fin := by rw [← Finset.mem_coe, hW_coe]; exact heW
      let W : BergmanRay M := ⟨W_fin, hW_coe.symm ▸ hW_flat, ⟨e, heW'⟩,
        hW_coe.symm ▸ lt_of_lt_of_le hW_hi hGhi_flat.subset_ground⟩
      have hW_mem : W ∈ rays := (hmem_rays W).mpr
        ⟨Finset.coe_ssubset.mp (hW_coe.symm ▸ hW_lo), Finset.coe_ssubset.mp (hW_coe.symm ▸ hW_hi)⟩
      exact ⟨W, hW_mem, heW', heGlo⟩
  rw [← Finset.sum_biUnion hdisj, hbiUnion]
  have htot := Finset.sum_sdiff hsub_lh (f := c)
  linarith

/-- Star isomorphism: for every proper flat `F : BergmanRay M`, the star `(bergmanFan M).star F`
is isomorphic as a simplicial fan to `(bergmanFan (M ↾ F)) × (bergmanFan (M ／ F))`. -/
noncomputable def bergmanFanStarIso (M : Matroid α) [M.Loopless]
    (F : BergmanRay M) :
    let _ : (M ↾ (F.val : Set α)).Loopless := restr_is_loopless M F.subset_ground
    let _ : (M ／ (F.val : Set α)).Loopless := contract_loopless_of_isFlat M F.isFlat
    SimplicialFan.FanIso ((bergmanFan M).star F)
      ((bergmanFan (M ↾ (F.val : Set α))).prod (bergmanFan (M ／ (F.val : Set α)))) := by
  let _ : (M ↾ (F.val : Set α)).Loopless := restr_is_loopless M F.subset_ground
  let _ : (M ／ (F.val : Set α)).Loopless := contract_loopless_of_isFlat M F.isFlat
  let toFun : (bergmanFan M).StarVert F →
      BergmanRay (M ↾ (F.val : Set α)) ⊕ BergmanRay (M ／ (F.val : Set α)) := fun w ↦
    if h : w.1.val ⊆ F.val then
      Sum.inl ⟨w.1.val,
        (restrict_isFlat_iff_of_isFlat F.isFlat).mpr ⟨w.1.isFlat, Finset.coe_subset.mpr h⟩,
        w.1.nonempty,
        by
          rw [restrict_ground_eq]
          exact ⟨Finset.coe_subset.mpr h, fun h' ↦
            w.2.1 (BergmanRay.ext (Finset.Subset.antisymm h (Finset.coe_subset.mp h')))⟩⟩
    else
      have hFw : F.val ⊆ w.1.val := by
        have hch : IsFlatChain ({F, w.1} : Finset (BergmanRay M)) :=
          (mem_bergmanFan_cones_iff M).mp w.2.2
        exact (hch F (by simp) w.1 (by simp)).resolve_right h
      Sum.inr ⟨w.1.val \ F.val,
        (contract_isFlat_iff_of_isFlat F.isFlat).mpr
          ⟨by
            rw [Finset.coe_sdiff, Set.union_sdiff_cancel (Finset.coe_subset.mpr hFw)]
            exact w.1.isFlat,
           Set.disjoint_left.mpr fun x hxF hx ↦ (Finset.mem_sdiff.mp hx).2 hxF⟩,
        by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
          exact h hne,
        by
          rw [contract_ground, Finset.coe_sdiff]
          refine ⟨fun x ⟨hx1, hx2⟩ ↦ ⟨w.1.subset_ground hx1, hx2⟩, fun hsub ↦ ?_⟩
          obtain ⟨e, heE, hew⟩ := Set.exists_of_ssubset w.1.ssubset_ground
          have heF : e ∉ (F.val : Set α) := fun hF ↦ hew (Finset.coe_subset.mpr hFw hF)
          exact hew (hsub ⟨heE, heF⟩).1⟩
  let invFun : BergmanRay (M ↾ (F.val : Set α)) ⊕ BergmanRay (M ／ (F.val : Set α)) →
      (bergmanFan M).StarVert F :=
    Sum.elim
      (fun G ↦
        have hG := (restrict_isFlat_iff_of_isFlat F.isFlat).mp G.isFlat
        have hGss : (G.val : Set α) ⊂ (F.val : Set α) := by
          simpa [restrict_ground_eq] using G.ssubset_ground
        let R : BergmanRay M := ⟨G.val, hG.1, G.nonempty,
          lt_of_lt_of_le hGss F.subset_ground⟩
        ⟨R, fun hEq ↦ hGss.2 (by rw [congrArg BergmanRay.val hEq]),
          (mem_bergmanFan_cones_iff M).mpr fun A hA B hB ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
            rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
            · exact Or.inl Subset.rfl
            · exact Or.inr (Finset.coe_subset.mp hG.2)
            · exact Or.inl (Finset.coe_subset.mp hG.2)
            · exact Or.inl Subset.rfl⟩)
      (fun K ↦
        have hK := (contract_isFlat_iff_of_isFlat F.isFlat).mp K.isFlat
        have hKss : (K.val : Set α) ⊂ M.E \ (F.val : Set α) := by
          simpa [contract_ground] using K.ssubset_ground
        let R : BergmanRay M := ⟨F.val ∪ K.val,
          by simpa only [Finset.coe_union] using hK.1,
          F.nonempty.mono Finset.subset_union_left,
          by
            rw [Finset.coe_union]
            refine ⟨Set.union_subset F.subset_ground (hKss.subset.trans fun _ hx ↦ hx.1),
              fun hE ↦ ?_⟩
            obtain ⟨e, ⟨heE, heF⟩, heK⟩ := Set.exists_of_ssubset hKss
            rcases hE heE with hF | hK'
            · exact heF hF
            · exact heK hK'⟩
        ⟨R, fun hEq ↦ by
            obtain ⟨e, heK⟩ := K.nonempty
            have heF : e ∈ F.val := by
              have : e ∈ F.val ∪ K.val := Finset.mem_union_right F.val heK
              rwa [show F.val ∪ K.val = F.val from congrArg BergmanRay.val hEq] at this
            exact Set.disjoint_left.mp hK.2 heF heK,
          (mem_bergmanFan_cones_iff M).mpr fun A hA B hB ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
            rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
            · exact Or.inl Subset.rfl
            · exact Or.inl Finset.subset_union_left
            · exact Or.inr Finset.subset_union_left
            · exact Or.inl Subset.rfl⟩)
  have hleft : Function.LeftInverse invFun toFun := by
    intro w
    dsimp only [toFun]
    split_ifs with h
    · apply Subtype.ext; apply BergmanRay.ext; rfl
    · have hFw : F.val ⊆ w.1.val := by
        have hch := (mem_bergmanFan_cones_iff M).mp w.2.2
        exact (hch F (by simp) w.1 (by simp)).resolve_right h
      apply Subtype.ext; apply BergmanRay.ext
      exact Finset.union_sdiff_of_subset hFw
  have hright : Function.RightInverse invFun toFun := by
    intro x
    cases x with
    | inl G =>
      have hG : G.val ⊆ F.val :=
        Finset.coe_subset.mp ((restrict_isFlat_iff_of_isFlat F.isFlat).mp G.isFlat).2
      dsimp only [toFun, invFun, Sum.elim]
      simp only [hG, ↓reduceDIte]
    | inr K =>
      have hK := (contract_isFlat_iff_of_isFlat F.isFlat).mp K.isFlat
      have hnot : ¬ (F.val ∪ K.val ⊆ F.val) := by
        intro hsub
        obtain ⟨e, heK⟩ := K.nonempty
        exact Set.disjoint_left.mp hK.2 (hsub (Finset.mem_union_right F.val heK)) heK
      dsimp only [toFun, invFun, Sum.elim]
      simp only [hnot, ↓reduceDIte]
      congr 1; apply BergmanRay.ext
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2,
        fun heK ↦ ⟨Or.inr heK, fun heF ↦ Set.disjoint_left.mp hK.2 heF heK⟩⟩
  let eqv : (bergmanFan M).StarVert F ≃
      BergmanRay (M ↾ (F.val : Set α)) ⊕ BergmanRay (M ／ (F.val : Set α)) :=
    ⟨toFun, invFun, hleft, hright⟩
  refine
    { toEquiv := eqv
      dim_eq := ?_
      cones_iff := ?_
      linForms_iff := ?_ }
  · simp only [SimplicialFan.star_dim, SimplicialFan.prod_dim, bergmanFan_dim]
    have hr1 : (M ↾ (F.val : Set α)).rank = M.rk (F.val : Set α) :=
      restrict_rank_eq M
    have hr2 : (M ／ (F.val : Set α)).rank + M.rk (F.val : Set α) = M.rank :=
      contract_rank_add_rk_eq M (F.val : Set α)
    have hpos := F.rk_pos
    have hlt := F.rk_lt_rank
    omega
  · intro σ
    rw [SimplicialFan.mem_star_cones_iff, mem_bergmanFan_cones_iff,
      SimplicialFan.mem_prod_cones_iff, mem_bergmanFan_cones_iff, mem_bergmanFan_cones_iff]
    constructor
    · intro hchain
      constructor
      · intro G₁ hG₁ G₂ hG₂
        rw [SimplicialFan.mem_leftPart, Finset.mem_map] at hG₁ hG₂
        obtain ⟨w₁, hw₁, heq₁⟩ := hG₁
        obtain ⟨w₂, hw₂, heq₂⟩ := hG₂
        have hw₁' : w₁ = invFun (Sum.inl G₁) := by
          rw [← hleft w₁]; exact congrArg invFun heq₁
        have hw₂' : w₂ = invFun (Sum.inl G₂) := by
          rw [← hleft w₂]; exact congrArg invFun heq₂
        have h1 : w₁.1.val = G₁.val := by rw [hw₁']; rfl
        have h2 : w₂.1.val = G₂.val := by rw [hw₂']; rfl
        rw [← h1, ← h2]
        exact hchain w₁.1
          (Finset.mem_insert_of_mem (((bergmanFan M).mem_starLift_iff F σ w₁.1).mpr ⟨w₁, hw₁, rfl⟩))
          w₂.1
          (Finset.mem_insert_of_mem (((bergmanFan M).mem_starLift_iff F σ w₂.1).mpr ⟨w₂, hw₂, rfl⟩))
      · intro K₁ hK₁ K₂ hK₂
        rw [SimplicialFan.mem_rightPart, Finset.mem_map] at hK₁ hK₂
        obtain ⟨w₁, hw₁, heq₁⟩ := hK₁
        obtain ⟨w₂, hw₂, heq₂⟩ := hK₂
        have hw₁' : w₁ = invFun (Sum.inr K₁) := by
          rw [← hleft w₁]; exact congrArg invFun heq₁
        have hw₂' : w₂ = invFun (Sum.inr K₂) := by
          rw [← hleft w₂]; exact congrArg invFun heq₂
        have h1 : w₁.1.val = F.val ∪ K₁.val := by rw [hw₁']; rfl
        have h2 : w₂.1.val = F.val ∪ K₂.val := by rw [hw₂']; rfl
        have hdj₁ := ((contract_isFlat_iff_of_isFlat F.isFlat).mp K₁.isFlat).2
        have hdj₂ := ((contract_isFlat_iff_of_isFlat F.isFlat).mp K₂.isFlat).2
        rcases hchain w₁.1
            (Finset.mem_insert_of_mem
              (((bergmanFan M).mem_starLift_iff F σ w₁.1).mpr ⟨w₁, hw₁, rfl⟩))
            w₂.1
            (Finset.mem_insert_of_mem
              (((bergmanFan M).mem_starLift_iff F σ w₂.1).mpr ⟨w₂, hw₂, rfl⟩)) with h | h
        · left; intro e he
          rw [h1, h2] at h
          rcases Finset.mem_union.mp (h (Finset.mem_union_right F.val he)) with heF | heK₂
          · exact absurd he (Set.disjoint_left.mp hdj₁ heF)
          · exact heK₂
        · right; intro e he
          rw [h1, h2] at h
          rcases Finset.mem_union.mp (h (Finset.mem_union_right F.val he)) with heF | heK₁
          · exact absurd he (Set.disjoint_left.mp hdj₂ heF)
          · exact heK₁
    · rintro ⟨hL, hR⟩ A hA B hB
      have hcmpF : ∀ w ∈ σ, w.1.val ⊆ F.val ∨ F.val ⊆ w.1.val := fun w _ ↦
        (mem_bergmanFan_cones_iff M).mp w.2.2 w.1 (by simp) F (by simp)
      rcases Finset.mem_insert.mp hA with hAF | hA'
      · rcases Finset.mem_insert.mp hB with hBF | hB'
        · rw [hAF, hBF]; exact Or.inl Subset.rfl
        · obtain ⟨w, hw, hwB⟩ := ((bergmanFan M).mem_starLift_iff F σ B).mp hB'
          rw [hAF, ← hwB]; exact (hcmpF w hw).symm
      · rcases Finset.mem_insert.mp hB with hBF | hB'
        · obtain ⟨w, hw, hwA⟩ := ((bergmanFan M).mem_starLift_iff F σ A).mp hA'
          rw [hBF, ← hwA]; exact hcmpF w hw
        · obtain ⟨w₁, hw₁, hwA⟩ := ((bergmanFan M).mem_starLift_iff F σ A).mp hA'
          obtain ⟨w₂, hw₂, hwB⟩ := ((bergmanFan M).mem_starLift_iff F σ B).mp hB'
          rw [← hwA, ← hwB]
          cases h1 : eqv w₁ with
          | inl G₁ =>
            have hw₁_val : w₁.1.val = G₁.val := by
              have := hleft w₁; rw [show toFun w₁ = Sum.inl G₁ from h1] at this
              rw [← this]; rfl
            have hG₁F : G₁.val ⊆ F.val :=
              Finset.coe_subset.mp ((restrict_isFlat_iff_of_isFlat F.isFlat).mp G₁.isFlat).2
            cases h2 : eqv w₂ with
            | inl G₂ =>
              have hw₂_val : w₂.1.val = G₂.val := by
                have := hleft w₂; rw [show toFun w₂ = Sum.inl G₂ from h2] at this
                rw [← this]; rfl
              rw [hw₁_val, hw₂_val]
              exact hL G₁ (SimplicialFan.mem_leftPart.mpr (Finset.mem_map.mpr ⟨w₁, hw₁, h1⟩))
                G₂ (SimplicialFan.mem_leftPart.mpr (Finset.mem_map.mpr ⟨w₂, hw₂, h2⟩))
            | inr K₂ =>
              have hw₂_val : w₂.1.val = F.val ∪ K₂.val := by
                have := hleft w₂; rw [show toFun w₂ = Sum.inr K₂ from h2] at this
                rw [← this]; rfl
              rw [hw₁_val, hw₂_val]
              exact Or.inl (hG₁F.trans Finset.subset_union_left)
          | inr K₁ =>
            have hw₁_val : w₁.1.val = F.val ∪ K₁.val := by
              have := hleft w₁; rw [show toFun w₁ = Sum.inr K₁ from h1] at this
              rw [← this]; rfl
            cases h2 : eqv w₂ with
            | inl G₂ =>
              have hw₂_val : w₂.1.val = G₂.val := by
                have := hleft w₂; rw [show toFun w₂ = Sum.inl G₂ from h2] at this
                rw [← this]; rfl
              have hG₂F : G₂.val ⊆ F.val :=
                Finset.coe_subset.mp ((restrict_isFlat_iff_of_isFlat F.isFlat).mp G₂.isFlat).2
              rw [hw₁_val, hw₂_val]
              exact Or.inr (hG₂F.trans Finset.subset_union_left)
            | inr K₂ =>
              have hw₂_val : w₂.1.val = F.val ∪ K₂.val := by
                have := hleft w₂; rw [show toFun w₂ = Sum.inr K₂ from h2] at this
                rw [← this]; rfl
              rw [hw₁_val, hw₂_val]
              rcases hR K₁ (SimplicialFan.mem_rightPart.mpr (Finset.mem_map.mpr ⟨w₁, hw₁, h1⟩))
                  K₂ (SimplicialFan.mem_rightPart.mpr (Finset.mem_map.mpr ⟨w₂, hw₂, h2⟩)) with
                  h | h
              · exact Or.inl (Finset.union_subset_union_right h)
              · exact Or.inr (Finset.union_subset_union_right h)
  · intro f
    rw [SimplicialFan.mem_prod_linForms_iff, SimplicialFan.mem_star_linForms_iff,
      mem_bergmanFan_linForms_iff, mem_bergmanFan_linForms_iff]
    have hgR : groundFinset (M ↾ (F.val : Set α)) = F.val := by
      ext i; simp only [mem_groundFinset, restrict_ground_eq, Finset.mem_coe]
    have hgC : groundFinset (M ／ (F.val : Set α)) = groundFinset M \ F.val := by
      ext i; simp only [mem_groundFinset, contract_ground, Set.mem_sdiff, Finset.mem_sdiff,
        Finset.mem_coe]
    constructor
    · rintro ⟨⟨c₁, hc₁_sum, hc₁_eq⟩, ⟨c₂, hc₂_sum, hc₂_eq⟩⟩
      rw [hgR] at hc₁_sum
      rw [hgC] at hc₂_sum
      let c : α → ℝ := fun i ↦ if i ∈ F.val then c₁ i else c₂ i
      refine ⟨fun R ↦ ∑ i ∈ R.val, c i, ⟨c, ?_, fun _ ↦ rfl⟩, ?_, ?_⟩
      · rw [← Finset.sum_sdiff F.val_subset_groundFinset]
        have h1 : ∑ i ∈ F.val, c i = 0 := by
          rw [← hc₁_sum]; exact Finset.sum_congr rfl fun i hi ↦ by simp [c, hi]
        have h2 : ∑ i ∈ groundFinset M \ F.val, c i = 0 := by
          rw [← hc₂_sum]
          exact Finset.sum_congr rfl fun i hi ↦ by simp [c, (Finset.mem_sdiff.mp hi).2]
        linarith
      · rw [← hc₁_sum]; exact Finset.sum_congr rfl fun i hi ↦ by simp [c, hi]
      · intro w
        simp only [Function.comp_apply]
        cases h : eqv w with
        | inl G =>
          have hw_val : w.1.val = G.val := by
            have := hleft w; rw [show toFun w = Sum.inl G from h] at this; rw [← this]; rfl
          have hGF : G.val ⊆ F.val :=
            Finset.coe_subset.mp ((restrict_isFlat_iff_of_isFlat F.isFlat).mp G.isFlat).2
          rw [hw_val, show f (Sum.inl G) = (f ∘ Sum.inl) G from rfl, hc₁_eq G]
          exact Finset.sum_congr rfl fun i hi ↦ by simp [c, hGF hi]
        | inr K =>
          have hw_val : w.1.val = F.val ∪ K.val := by
            have := hleft w; rw [show toFun w = Sum.inr K from h] at this; rw [← this]; rfl
          have hdj : Disjoint F.val K.val :=
            Finset.disjoint_coe.mp ((contract_isFlat_iff_of_isFlat F.isFlat).mp K.isFlat).2
          rw [hw_val, Finset.sum_union hdj, show f (Sum.inr K) = (f ∘ Sum.inr) K from rfl, hc₂_eq K]
          have h1 : ∑ i ∈ F.val, c i = 0 := by
            rw [← hc₁_sum]; exact Finset.sum_congr rfl fun i hi ↦ by simp [c, hi]
          have h2 : ∑ i ∈ K.val, c i = ∑ i ∈ K.val, c₂ i :=
            Finset.sum_congr rfl fun i hi ↦ by simp [c, Finset.disjoint_right.mp hdj hi]
          rw [h1, zero_add, h2]
    · rintro ⟨g, hg, hgF, hgf⟩
      obtain ⟨c, hc_sum, hgc⟩ := (mem_bergmanFan_linForms_iff M).mp hg
      have hsumF : ∑ i ∈ F.val, c i = 0 := by rw [← hgc F]; exact hgF
      have hsumC : ∑ i ∈ groundFinset M \ F.val, c i = 0 := by
        have := Finset.sum_sdiff F.val_subset_groundFinset (f := c)
        linarith
      refine ⟨⟨c, by rw [hgR]; exact hsumF, fun G ↦ ?_⟩, ⟨c, by rw [hgC]; exact hsumC, fun K ↦ ?_⟩⟩
      · have hw := hgf (invFun (Sum.inl G))
        simp only [Function.comp_apply, eqv, Equiv.coe_fn_mk, hright (Sum.inl G)] at hw
        change f (Sum.inl G) = ∑ i ∈ G.val, c i
        rw [hw, hgc]
        rfl
      · have hw := hgf (invFun (Sum.inr K))
        simp only [Function.comp_apply, eqv, Equiv.coe_fn_mk, hright (Sum.inr K)] at hw
        have hdj : Disjoint F.val K.val :=
          Finset.disjoint_coe.mp ((contract_isFlat_iff_of_isFlat F.isFlat).mp K.isFlat).2
        change f (Sum.inr K) = ∑ i ∈ K.val, c i
        rw [hw, hgc]
        change ∑ i ∈ F.val ∪ K.val, c i = ∑ i ∈ K.val, c i
        rw [Finset.sum_union hdj, hsumF, zero_add]

/-- When `M.rank = 2`, all ray classes in `(bergmanFan M).ChowRing` are equal. -/
theorem bergmanFan_rayClass_eq_of_rank_eq_two (M : Matroid α) [M.Loopless]
    (hr : M.rank = 2) (F G : BergmanRay M) :
    (bergmanFan M).rayClass F = (bergmanFan M).rayClass G := by
  by_cases hFG : F = G
  · subst hFG; rfl
  · have hFrk : M.rk (F.val : Set α) = 1 := by have := F.rk_pos; have := F.rk_lt_rank; omega
    have hGrk : M.rk (G.val : Set α) = 1 := by have := G.rk_pos; have := G.rk_lt_rank; omega
    have hdisj_rk1 : ∀ A B : BergmanRay M, A ≠ B → Disjoint A.val B.val := fun A B hAB ↦ by
      rw [Finset.disjoint_left]
      intro e heA heB
      have hAr : M.rk (A.val : Set α) = 1 := by have := A.rk_pos; have := A.rk_lt_rank; omega
      have hBr : M.rk (B.val : Set α) = 1 := by have := B.rk_pos; have := B.rk_lt_rank; omega
      have henl : M.IsNonloop e :=
        (loopless_iff_forall_isNonloop.mp ‹M.Loopless›) e (A.subset_ground heA)
      have hclr : M.rk (M.closure {e}) = 1 := by
        rw [rk_closure_eq, henl.indep.rk_eq_ncard, Set.ncard_singleton]
      have hsubA : M.closure {e} ⊆ (A.val : Set α) := by
        rw [← A.isFlat.closure]; exact M.closure_subset_closure (Set.singleton_subset_iff.mpr heA)
      have hsubB : M.closure {e} ⊆ (B.val : Set α) := by
        rw [← B.isFlat.closure]; exact M.closure_subset_closure (Set.singleton_subset_iff.mpr heB)
      have hEqA := eq_of_isFlat_subset_of_rk_eq (M.isFlat_closure {e}) A.isFlat hsubA (by omega)
      have hEqB := eq_of_isFlat_subset_of_rk_eq (M.isFlat_closure {e}) B.isFlat hsubB (by omega)
      exact hAB (BergmanRay.ext (Finset.coe_injective (hEqA.symm.trans hEqB)))
    obtain ⟨a, haF⟩ := F.nonempty
    obtain ⟨b, hbG⟩ := G.nonempty
    have haE : a ∈ groundFinset M := F.val_subset_groundFinset haF
    have hbE : b ∈ groundFinset M := G.val_subset_groundFinset hbG
    let c : α → ℝ := fun i ↦ (if i = a then 1 else 0) - (if i = b then 1 else 0)
    have hf_mem : (fun H : BergmanRay M ↦ ∑ i ∈ H.val, c i) ∈ (bergmanFan M).linForms :=
      ⟨c, by simp [c, haE, hbE], fun _ ↦ rfl⟩
    have hsum0 := (bergmanFan M).sum_smul_rayClass_eq_zero hf_mem
    have hcoeff : ∀ H : BergmanRay M,
        (∑ i ∈ H.val, c i) = (if H = F then 1 else 0) - (if H = G then 1 else 0) := fun H ↦ by
      have haH : a ∈ H.val ↔ H = F := ⟨fun h ↦ by
        by_contra hne; exact Finset.disjoint_left.mp (hdisj_rk1 H F hne) h haF, fun h ↦ h ▸ haF⟩
      have hbH : b ∈ H.val ↔ H = G := ⟨fun h ↦ by
        by_contra hne; exact Finset.disjoint_left.mp (hdisj_rk1 H G hne) h hbG, fun h ↦ h ▸ hbG⟩
      simp only [c, Finset.sum_sub_distrib, Finset.sum_ite_eq', haH, hbH]
    simp only [hcoeff, sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum0
    exact sub_eq_zero.mp hsum0

end BergmanFinite

end BergmanFanDef

end Matroid
