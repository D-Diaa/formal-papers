module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Cables

import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Models

/-!
# Patch Restoration and Patch Removal on Surface Triangulations

Combinatorial patch restoration $T \mapsto T^*$ (`patchCone`) and patch removal $R \mapsto R - p$
(`vertexDelete`) on `AbstractSimplicialComplex`, round-trip simplicial equivalences, and
preservation of Euler characteristic, combinatorial orientability, and surface type.

## Main declarations

- Boundary helpers: `oneSkeleton_pseudomanifoldBoundary_adj_iff`,
  `mem_vertices_pseudomanifoldBoundary_iff`,
  `IsSurfaceTriangulation.isBoundaryEdge_iff_vertexLink_deg_one`,
  `IsSurfaceTriangulation.isBoundaryVertex_iff_exists_isBoundaryEdge`,
  `IsSurfaceTriangulation.isBoundaryVertex_iff_mem_vertices_pseudomanifoldBoundary`.
- `patchCone`, `patchConeEquiv`,
  `IsOncePuncturedSurfaceTriangulation.isClosedSurfaceTriangulation_patchCone`,
  `IsOncePuncturedSurfaceTriangulation.eulerChar_patchCone`,
  `IsOncePuncturedSurfaceTriangulation.isCombinatoriallyOrientable_patchCone_iff`,
  `IsMobiusBandTriangulation.isProjectivePlaneTriangulation_patchCone`,
  `IsDiskTriangulation.isSphereTriangulation_patchCone`.
- `vertexDelete`, `vertexDeleteEquiv`, `vertexDeletePatchConeEquiv`, `patchConeVertexDeleteEquiv`,
  `IsClosedSurfaceTriangulation.isBoundaryEdge_vertexDelete_iff`,
  `IsClosedSurfaceTriangulation.isOncePuncturedSurfaceTriangulation_vertexDelete`,
  `IsClosedSurfaceTriangulation.eulerChar_vertexDelete`,
  `IsClosedSurfaceTriangulation.isCombinatoriallyOrientable_vertexDelete_iff`,
  `IsProjectivePlaneTriangulation.isMobiusBandTriangulation_vertexDelete`,
  `IsSphereTriangulation.isDiskTriangulation_vertexDelete`.
- Witnesses: `exists_patchCone_isClosedSurfaceTriangulation_and_not`,
  `exists_vertexDelete_isOncePuncturedSurfaceTriangulation_and_not`.
-/

public section

namespace AbstractSimplicialComplex

open PreAbstractSimplicialComplex (isLinkCycle_iff isLinkPath_iff isFinite_def isPure_iff
  mem_vertices mem_vertices_of_oneSkeleton_adj isRidge_iff mem_incidentFacets_iff
  finite_oneSkeleton_neighborSet vertices_nonempty_iff mem_map_iff isPure_map_iff
  finite_incidentFacets_of_finite_faces mem_vertices_of_mem)

/-! ### 1. Internal `Finset`, link, and boundary helpers -/

section Helpers

variable {ι κ : Type*} {K : AbstractSimplicialComplex ι}

private lemma card_triple [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma pair_eq_pair_iff [DecidableEq ι] {a b c d : ι} :
    ({a, b} : Finset ι) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp [Finset.Subset.antisymm_iff, Finset.insert_subset_iff]; tauto

private lemma exists_some_map {τ : Finset (Option ι)} (hn : none ∉ τ) :
    ∃ σ : Finset ι, σ.map Function.Embedding.some = τ :=
  ⟨τ.preimage some (Option.some_injective ι).injOn, by ext y; cases y <;> simp [hn]⟩

private lemma exists_subtype_map {P : ι → Prop} {τ : Finset ι} (hP : ∀ x ∈ τ, P x) :
    ∃ σ : Finset (Subtype P), σ.map (Function.Embedding.subtype P) = τ :=
  ⟨τ.preimage Subtype.val Subtype.val_injective.injOn, by
    ext y; by_cases h : P y <;> [simp [h]; exact ⟨by simp [h], fun hy ↦ (h (hP y hy)).elim⟩]⟩

private lemma ne_map_some_of_none_mem {σ : Finset ι} {τ : Finset (Option ι)}
    (h : none ∈ τ) (hEq : τ = σ.map Function.Embedding.some) : False := by simp [hEq] at h

private lemma map_some_pair [DecidableEq ι] (u v : ι) :
    ({u, v} : Finset ι).map Function.Embedding.some = {some u, some v} := by ext x; simp

private lemma map_some_triple [DecidableEq ι] (a b c : ι) :
    ({a, b, c} : Finset ι).map Function.Embedding.some = {some a, some b, some c} := by ext x; simp

private lemma map_subtype_pair [DecidableEq ι] {P : ι → Prop} (u v : Subtype P) :
    ({u, v} : Finset (Subtype P)).map (Function.Embedding.subtype P) = {u.1, v.1} := by ext x; simp

private lemma sum_deg_eq_two_mul_restrict (L : PreAbstractSimplicialComplex ι) (V : Finset ι)
    (hV : ∀ x ∈ V, x ∈ L.vertices) (hclosed : ∀ x ∈ V, ∀ y, L.oneSkeleton.Adj x y → y ∈ V) :
    ∃ k : ℕ, ∑ x ∈ V, ({y : ι | L.oneSkeleton.Adj x y}).ncard = 2 * k ∧
      ((∀ τ ∈ L, τ.card = 2 → ∀ x ∈ τ, x ∈ V) → k = L.faceCount 1) := by
  classical
  let A : AbstractSimplicialComplex V :=
    { faces := {σ | σ.map (Function.Embedding.subtype _) ∈ L}
      isRelLowerSet_faces := fun {_} hσ ↦ ⟨Finset.map_nonempty.mp (L.isRelLowerSet_faces hσ).1,
        fun {_} hsub hne ↦ (L.isRelLowerSet_faces hσ).2 (Finset.map_subset_map.mpr hsub)
          (Finset.map_nonempty.mpr hne)⟩
      singleton_mem := fun v ↦ by
        change ({v} : Finset V).map (Function.Embedding.subtype _) ∈ L
        rw [Finset.map_singleton]; exact mem_vertices.mp (hV v.1 v.2) }
  have hadjA : ∀ u v : V, A.oneSkeleton.Adj u v ↔ L.oneSkeleton.Adj u.1 v.1 := fun u v ↦ by
    rw [oneSkeleton_adj, PreAbstractSimplicialComplex.oneSkeleton_adj, Subtype.coe_ne_coe.symm]
    exact and_congr_right fun _ ↦ by change _ ∈ L ↔ _; rw [map_subtype_pair]
  refine ⟨A.faceCount 1, ?_, fun hsub ↦ ?_⟩
  · rw [← sum_ncard_oneSkeleton_neighbors_eq_two_mul_faceCount_one A, ← Finset.sum_coe_sort V]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]; congr 1; ext y
    exact ⟨fun hy ↦ ⟨⟨y, hclosed v.1 v.2 y hy⟩, (hadjA v _).mpr hy, rfl⟩,
      fun ⟨w, hw, hEq⟩ ↦ hEq ▸ (hadjA v w).mp hw⟩
  · rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def,
      PreAbstractSimplicialComplex.faceCount_def, ← Set.ncard_image_of_injective _
        (Finset.map_injective (Function.Embedding.subtype (· ∈ V)))]
    congr 1; ext τ
    refine ⟨fun ⟨σ, ⟨hσ, hc⟩, hEq⟩ ↦ hEq ▸ ⟨hσ, by simpa using hc⟩, fun ⟨hτ, hc⟩ ↦ ?_⟩
    obtain ⟨σ, hσeq⟩ := exists_subtype_map (P := (· ∈ V)) (hsub τ hτ hc)
    exact ⟨σ, ⟨show σ.map (Function.Embedding.subtype _) ∈ L from hσeq.symm ▸ hτ,
      by simpa [← hσeq] using hc⟩, hσeq⟩

private lemma isLinkCycle_faceCount_one_eq_ncard_vertices {L : PreAbstractSimplicialComplex ι}
    (hL : L.IsLinkCycle) : L.faceCount 1 = L.vertices.ncard := by
  classical
  obtain ⟨hfin, -, -, -, hdeg⟩ := isLinkCycle_iff.mp hL
  obtain ⟨k, h2, hk⟩ := sum_deg_eq_two_mul_restrict L hfin.toFinset
    (fun _ hx ↦ (Set.Finite.mem_toFinset hfin).mp hx)
    fun _ _ _ hy ↦ (Set.Finite.mem_toFinset hfin).mpr (mem_vertices_of_oneSkeleton_adj hy)
  have hsum : ∑ x ∈ hfin.toFinset, ({y : ι | L.oneSkeleton.Adj x y}).ncard =
      2 * hfin.toFinset.card := by
    rw [Finset.sum_congr rfl fun x hx ↦ hdeg x ((Set.Finite.mem_toFinset hfin).mp hx),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hkEq := hk fun _ hτ _ _ hx ↦ (Set.Finite.mem_toFinset hfin).mpr (mem_vertices_of_mem hτ hx)
  have hV : L.vertices.ncard = hfin.toFinset.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; exact (Set.Finite.mem_toFinset hfin).symm
  omega

private lemma isLinkCycle_of_emb {L : PreAbstractSimplicialComplex ι}
    {M : PreAbstractSimplicialComplex κ} (f : ι ↪ κ)
    (hmap : ∀ ρ : Finset κ, ρ ∈ M ↔ ∃ σ ∈ L, σ.map f = ρ) : M.IsLinkCycle ↔ L.IsLinkCycle := by
  classical
  have hMeq : M = L.map f := SetLike.ext fun ρ ↦ by
    rw [hmap, mem_map_iff]; simp only [Finset.map_eq_image]
  have hverts : M.vertices = f '' L.vertices := Set.ext fun y ↦ by
    rw [mem_vertices, hmap]
    refine ⟨fun ⟨σ, hσ, hEq⟩ ↦ ?_, fun ⟨x, hx, hxy⟩ ↦
      ⟨{x}, mem_vertices.mp hx, by rw [Finset.map_singleton, hxy]⟩⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by simpa using congrArg Finset.card hEq)
    rw [Finset.map_singleton, Finset.singleton_inj] at hEq; exact ⟨x, mem_vertices.mpr hσ, hEq⟩
  have hadj : ∀ u v : ι, M.oneSkeleton.Adj (f u) (f v) ↔ L.oneSkeleton.Adj u v := fun u v ↦ by
    rw [PreAbstractSimplicialComplex.oneSkeleton_adj, PreAbstractSimplicialComplex.oneSkeleton_adj,
      hmap, f.injective.ne_iff]
    exact and_congr_right fun _ ↦ ⟨fun ⟨σ, hσ, hEq⟩ ↦
      (by ext x; rw [← Finset.mem_map' f, hEq]; simp [f.injective.eq_iff] : σ = {u, v}) ▸ hσ,
      fun h ↦ ⟨{u, v}, h, by ext y; simp⟩⟩
  have himg : ∀ {x y : κ}, M.oneSkeleton.Adj x y →
      ∃ u v : ι, f u = x ∧ f v = y ∧ L.oneSkeleton.Adj u v := fun hxy ↦ by
    obtain ⟨u, _, rfl⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hxy.symm
    obtain ⟨v, _, rfl⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hxy
    exact ⟨u, v, rfl, rfl, (hadj u v).mp hxy⟩
  have hreach : ∀ u v : ι, M.oneSkeleton.Reachable (f u) (f v) ↔ L.oneSkeleton.Reachable u v :=
    fun u v ↦ ⟨fun ⟨w⟩ ↦ by
      suffices ∀ {x y} (q : M.oneSkeleton.Walk x y), ∀ a b, f a = x → f b = y →
          L.oneSkeleton.Reachable a b from this w u v rfl rfl
      intro _ _ q; induction q with
      | nil => intro a b ha hb; exact f.injective (ha.trans hb.symm) ▸ .refl a
      | @cons _ _ _ hs _ ih =>
        intro a c ha hc; obtain ⟨_, v', hu', hv', hLuv⟩ := himg hs
        exact (f.injective (ha.trans hu'.symm) ▸ hLuv.reachable).trans (ih v' c hv' hc),
      fun ⟨w⟩ ↦ ⟨w.map ⟨f, fun {a b} h ↦ (hadj a b).mpr h⟩⟩⟩
  have hdeg : ∀ v : ι, ({w : κ | M.oneSkeleton.Adj (f v) w}).ncard =
      ({w : ι | L.oneSkeleton.Adj v w}).ncard := fun v ↦ by
    rw [show {w | M.oneSkeleton.Adj (f v) w} = f '' {w | L.oneSkeleton.Adj v w} from Set.ext
      fun y ↦ ⟨fun hy ↦ let ⟨_, w, hu, hvy, hLw⟩ := himg hy; ⟨w, f.injective hu ▸ hLw, hvy⟩,
        fun ⟨w, hw, hwy⟩ ↦ hwy ▸ (hadj v w).mpr hw⟩, Set.ncard_image_of_injective _ f.injective]
  rw [isLinkCycle_iff, isLinkCycle_iff, isFinite_def, isFinite_def, ← vertices_nonempty_iff,
    ← vertices_nonempty_iff, hMeq, isPure_map_iff f f.injective, ← hMeq, hverts,
    Set.finite_image_iff f.injective.injOn, Set.image_nonempty]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨hr, hd⟩ ↦ ⟨fun u hu v hv ↦ (hreach u v).mp (hr _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩),
      fun v hv ↦ hdeg v ▸ hd _ ⟨v, hv, rfl⟩⟩,
     fun ⟨hr, hd⟩ ↦ ⟨by rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; exact (hreach u v).mpr (hr u hu v hv),
      by rintro _ ⟨v, hv, rfl⟩; exact (hdeg v).trans (hd v hv)⟩⟩

private lemma isLinkCycle_closeLinkPath [DecidableEq ι] {L : PreAbstractSimplicialComplex ι}
    {M : PreAbstractSimplicialComplex (Option ι)} (hL : L.IsLinkPath)
    (hmap : ∀ ρ : Finset (Option ι), ρ ∈ M ↔
      (∃ σ ∈ L, ρ = σ.map Function.Embedding.some) ∨ ρ = {none} ∨
      ∃ v ∈ L.vertices, ({w : ι | L.oneSkeleton.Adj v w}).ncard = 1 ∧ ρ = {none, some v}) :
    M.IsLinkCycle := by
  obtain ⟨hfin, hpure, -, hreachL, hdeg12, hdeg1_card⟩ := isLinkPath_iff.mp hL
  let D : Set ι := {v ∈ L.vertices | ({w : ι | L.oneSkeleton.Adj v w}).ncard = 1}
  have hDne : D.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hdeg1_card]; decide)
  have hverts : M.vertices = insert none (Option.some '' L.vertices) := Set.ext fun x ↦ by
    rw [mem_vertices, hmap]; cases x with
    | none => simp
    | some v =>
      simp only [Set.mem_insert_iff, reduceCtorEq, Set.mem_image, Option.some.injEq,
        exists_eq_right, false_or]
      refine ⟨fun h ↦ ?_, fun hv ↦ Or.inl ⟨{v}, mem_vertices.mp hv, by simp⟩⟩
      rcases h with ⟨σ, hσ, hEq⟩ | h0 | ⟨_, -, -, hEq⟩
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (by simpa using congrArg Finset.card hEq.symm)
        simp only [Finset.map_singleton, Function.Embedding.some_apply, Finset.singleton_inj,
          Option.some.injEq] at hEq; exact hEq ▸ mem_vertices.mpr hσ
      · simp at h0
      · exact absurd (hEq ▸ Finset.mem_insert_self none _ : (none : Option ι) ∈ _) (by simp)
  have hadj_some : ∀ u v : ι, M.oneSkeleton.Adj (some u) (some v) ↔ L.oneSkeleton.Adj u v :=
    fun u v ↦ by
      rw [PreAbstractSimplicialComplex.oneSkeleton_adj,
        PreAbstractSimplicialComplex.oneSkeleton_adj, hmap, (Option.some_injective ι).ne_iff]
      refine and_congr_right fun _ ↦
        ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨{u, v}, h, (map_some_pair u v).symm⟩⟩
      rcases h with ⟨σ, hσ, hEq⟩ | h0 | ⟨_, -, -, hEq⟩
      · exact (by ext x; rw [← Finset.mem_map' Function.Embedding.some, ← hEq]; simp :
          σ = {u, v}) ▸ hσ
      · exact absurd (h0 ▸ Finset.mem_insert_self (some u) _ : (some u : Option ι) ∈ _) (by simp)
      · exact absurd (hEq ▸ Finset.mem_insert_self none _ : (none : Option ι) ∈ _) (by simp)
  have hadj_none : ∀ u : ι, M.oneSkeleton.Adj none (some u) ↔ u ∈ D := fun u ↦ by
    rw [PreAbstractSimplicialComplex.oneSkeleton_adj, hmap]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    refine ⟨fun h ↦ ?_, fun ⟨huV, hu1⟩ ↦ Or.inr (Or.inr ⟨u, huV, hu1, rfl⟩)⟩
    rcases h with ⟨_, -, hEq⟩ | h0 | ⟨_, hwV, hw1, hEq⟩
    · exact (ne_map_some_of_none_mem (by simp) hEq).elim
    · exact absurd (h0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (some u)) :
        (some u : Option ι) ∈ _) (by simp)
    · exact (pair_eq_pair_iff.mp hEq).elim (fun ⟨_, h⟩ ↦ Option.some.inj h ▸ ⟨hwV, hw1⟩)
        fun ⟨h, _⟩ ↦ absurd h (by simp)
  refine isLinkCycle_iff.mpr ⟨by rw [isFinite_def, hverts]; exact (hfin.image Option.some).insert _,
    isPure_iff.mpr fun ρ hρ ↦ ?_, vertices_nonempty_iff.mp ⟨none, hverts ▸ Set.mem_insert _ _⟩,
    ?_, ?_⟩
  · rcases (hmap ρ).mp hρ with ⟨σ, hσ, rfl⟩ | rfl | ⟨v, -, -, rfl⟩
    · obtain ⟨τ, hτL, hsub, hc⟩ := hpure.exists_coface hσ
      exact ⟨τ.map Function.Embedding.some, (hmap _).mpr (Or.inl ⟨τ, hτL, rfl⟩),
        Finset.map_subset_map.mpr hsub, by simpa using hc⟩
    · obtain ⟨a, haV, ha1⟩ := hDne
      exact ⟨{none, some a}, (hmap _).mpr (Or.inr (Or.inr ⟨a, haV, ha1, rfl⟩)),
        by simp, Finset.card_pair (by simp)⟩
    · exact ⟨{none, some v}, hρ, Finset.Subset.rfl, Finset.card_pair (by simp)⟩
  · obtain ⟨a, ha⟩ := hDne
    have hto : ∀ x ∈ M.vertices, M.oneSkeleton.Reachable x none := fun x hx ↦ by
      rw [hverts] at hx; rcases hx with rfl | ⟨v, hv, rfl⟩
      · exact .refl none
      · obtain ⟨w⟩ := hreachL v hv a ha.1
        exact SimpleGraph.Reachable.trans
          ⟨w.map ⟨some, fun {p q} h ↦ (hadj_some p q).mpr h⟩⟩ ((hadj_none a).mpr ha).symm.reachable
    exact fun x hx y hy ↦ (hto x hx).trans (hto y hy).symm
  · intro x hx; rw [hverts] at hx; rcases hx with rfl | ⟨v, hv, rfl⟩
    · rw [show {y | M.oneSkeleton.Adj none y} = Option.some '' D by
        ext y; cases y with | none => simp | some u => exact (hadj_none u).trans (by simp),
        Set.ncard_image_of_injective _ (Option.some_injective ι), hdeg1_card]
    · have hfinN := finite_oneSkeleton_neighborSet hfin v
      rcases hdeg12 v hv with h1 | h2
      · rw [show {y | M.oneSkeleton.Adj (some v) y} =
            insert none (Option.some '' {w | L.oneSkeleton.Adj v w}) by
          ext y; cases y with
          | none => simpa using ((hadj_none v).mpr ⟨hv, h1⟩).symm
          | some w => exact (hadj_some v w).trans (by simp),
          Set.ncard_insert_of_notMem (by simp) (hfinN.image Option.some),
          Set.ncard_image_of_injective _ (Option.some_injective ι), h1]
      · rw [show {y | M.oneSkeleton.Adj (some v) y} =
            Option.some '' {w | L.oneSkeleton.Adj v w} by
          ext y; cases y with
          | some w => exact (hadj_some v w).trans (by simp)
          | none => simp only [Set.mem_ofPred_eq, Set.mem_image, reduceCtorEq, and_false,
              exists_false, iff_false]; intro h; have := ((hadj_none v).mp h.symm).2; omega,
          Set.ncard_image_of_injective _ (Option.some_injective ι), h2]

private lemma isLinkPath_deleteVertex_of_isLinkCycle {L : PreAbstractSimplicialComplex ι}
    (hL : L.IsLinkCycle) {p : ι} (hp : p ∈ L.vertices)
    {M : PreAbstractSimplicialComplex {v : ι // v ≠ p}}
    (hmap : ∀ ρ : Finset {v : ι // v ≠ p}, ρ ∈ M ↔ ρ.map (Function.Embedding.subtype _) ∈ L) :
    M.IsLinkPath := by
  classical
  obtain ⟨hfin, hpure, -, hreachL, hdegL⟩ := isLinkCycle_iff.mp hL
  obtain ⟨a, b, hab, hnbp⟩ := Set.ncard_eq_two.mp (hdegL p hp)
  have hadj_a : L.oneSkeleton.Adj p a := by change a ∈ {w | L.oneSkeleton.Adj p w}; rw [hnbp]; simp
  have hadj_b : L.oneSkeleton.Adj p b := by change b ∈ {w | L.oneSkeleton.Adj p w}; rw [hnbp]; simp
  let a' : {v : ι // v ≠ p} := ⟨a, fun h ↦ L.oneSkeleton.loopless.irrefl p (h ▸ hadj_a)⟩
  let b' : {v : ι // v ≠ p} := ⟨b, fun h ↦ L.oneSkeleton.loopless.irrefl p (h ▸ hadj_b)⟩
  have hverts : ∀ v : {x : ι // x ≠ p}, v ∈ M.vertices ↔ v.1 ∈ L.vertices := fun v ↦ by
    rw [mem_vertices, mem_vertices, hmap, Finset.map_singleton]; rfl
  have hadj : ∀ u v : {x : ι // x ≠ p}, M.oneSkeleton.Adj u v ↔ L.oneSkeleton.Adj u.1 v.1 :=
    fun u v ↦ by rw [PreAbstractSimplicialComplex.oneSkeleton_adj,
      PreAbstractSimplicialComplex.oneSkeleton_adj, hmap, Subtype.coe_ne_coe.symm, map_subtype_pair]
  have hfinM : M.IsFinite :=
    (hfin.preimage Subtype.val_injective.injOn).subset fun v hv ↦ (hverts v).mp hv
  have hdegM : ∀ v ∈ M.vertices, ({w | M.oneSkeleton.Adj v w}).ncard =
      if L.oneSkeleton.Adj p v.1 then 1 else 2 := fun v hv ↦ by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
      show Subtype.val '' {w | M.oneSkeleton.Adj v w} = {w | L.oneSkeleton.Adj v.1 w} \ {p} by
        ext y; exact ⟨fun ⟨w, hw, hEq⟩ ↦ hEq ▸ ⟨(hadj v w).mp hw, w.2⟩,
          fun ⟨hy, hyp⟩ ↦ ⟨⟨y, hyp⟩, (hadj v ⟨y, hyp⟩).mpr hy, rfl⟩⟩]
    split_ifs with hpv
    · have := Set.ncard_sdiff_singleton_add_one (a := p) hpv.symm
        (finite_oneSkeleton_neighborSet hfin v.1)
      have := hdegL v.1 ((hverts v).mp hv); omega
    · rw [Set.sdiff_singleton_eq_self (fun (h : L.oneSkeleton.Adj v.1 p) ↦ hpv h.symm),
        hdegL v.1 ((hverts v).mp hv)]
  have ha'V := (hverts a').mpr (mem_vertices_of_oneSkeleton_adj hadj_a)
  have hb'V := (hverts b').mpr (mem_vertices_of_oneSkeleton_adj hadj_b)
  have hda' : ({y | M.oneSkeleton.Adj a' y}).ncard = 1 := by
    rw [hdegM a' ha'V]; simp only [show L.oneSkeleton.Adj p a'.1 from hadj_a, ↓reduceIte]
  have hdb' : ({y | M.oneSkeleton.Adj b' y}).ncard = 1 := by
    rw [hdegM b' hb'V]; simp only [show L.oneSkeleton.Adj p b'.1 from hadj_b, ↓reduceIte]
  have hmem_ab : ∀ {x : ι}, L.oneSkeleton.Adj p x → x = a ∨ x = b := fun {x} hpx ↦ by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using (hnbp ▸ hpx : x ∈ ({a, b} : Set ι))
  have hreach_ab : M.oneSkeleton.Reachable a' b' := by
    by_contra hnot
    have hSfin : {v ∈ M.vertices | M.oneSkeleton.Reachable a' v}.Finite :=
      hfinM.subset fun _ h ↦ h.1
    obtain ⟨k, h2, -⟩ := sum_deg_eq_two_mul_restrict M hSfin.toFinset
      (fun _ hx ↦ ((Set.Finite.mem_toFinset hSfin).mp hx).1)
      fun _ hx _ hxy ↦ (Set.Finite.mem_toFinset hSfin).mpr ⟨mem_vertices_of_oneSkeleton_adj hxy,
        ((Set.Finite.mem_toFinset hSfin).mp hx).2.trans hxy.reachable⟩
    have hsum : ∑ x ∈ hSfin.toFinset, ({y | M.oneSkeleton.Adj x y}).ncard =
        1 + 2 * (hSfin.toFinset.erase a').card := by
      rw [← Finset.add_sum_erase _ _ ((Set.Finite.mem_toFinset hSfin).mpr ⟨ha'V, .refl a'⟩), hda',
        Finset.sum_congr rfl fun x hx ↦ ?_, Finset.sum_const, smul_eq_mul, mul_comm]
      obtain ⟨hxa, hxV⟩ := Finset.mem_erase.mp hx
      have hxS := (Set.Finite.mem_toFinset hSfin).mp hxV
      have hnpx : ¬ L.oneSkeleton.Adj p x.1 := fun hpx ↦ (hmem_ab hpx).elim
        (fun h ↦ hxa (Subtype.ext h)) fun h ↦ hnot ((Subtype.ext h : x = b') ▸ hxS.2)
      rw [hdegM x hxS.1]; simp only [hnpx, ↓reduceIte]
    omega
  have hto_a : ∀ u ∈ M.vertices, M.oneSkeleton.Reachable u a' := fun u hu ↦ by
    obtain ⟨w⟩ := hreachL u.1 ((hverts u).mp hu) a ((hverts a').mp ha'V)
    suffices ∀ {x y : ι} (q : L.oneSkeleton.Walk x y), y = a → ∀ hx : x ≠ p,
        M.oneSkeleton.Reachable ⟨x, hx⟩ a' from this w rfl u.2
    intro _ _ q; induction q with
    | nil => rintro rfl _; exact .refl a'
    | @cons u₁ u₂ _ hxy _ ih =>
      intro hy hx; by_cases hyp : u₂ = p
      · rcases hmem_ab (hyp ▸ hxy.symm) with rfl | rfl <;> [exact .refl a'; exact hreach_ab.symm]
      · exact ((hadj ⟨u₁, hx⟩ ⟨u₂, hyp⟩).mpr hxy).reachable.trans (ih hy hyp)
  refine isLinkPath_iff.mpr ⟨hfinM, isPure_iff.mpr fun ρ hρ ↦ ?_,
    vertices_nonempty_iff.mp ⟨a', ha'V⟩, fun u hu v hv ↦ (hto_a u hu).trans (hto_a v hv).symm,
    fun v hv ↦ by rw [hdegM v hv]; split_ifs <;> simp, ?_⟩
  · have hle2 : ρ.card ≤ 2 := by simpa using hpure.card_le ((hmap ρ).mp hρ)
    have hpos := Finset.card_pos.mpr (M.isRelLowerSet_faces hρ).1
    by_cases hc2 : ρ.card = 2
    · exact ⟨ρ, hρ, Finset.Subset.rfl, hc2⟩
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : ρ.card = 1)
      obtain ⟨w, hvw⟩ := Set.nonempty_of_ncard_ne_zero
        (by rw [hdegM v (mem_vertices.mpr hρ)]; split_ifs <;> decide :
          ({w | M.oneSkeleton.Adj v w}).ncard ≠ 0)
      obtain ⟨hneq, hedge⟩ := PreAbstractSimplicialComplex.oneSkeleton_adj.mp hvw
      exact ⟨{v, w}, hedge, by simp, Finset.card_pair hneq⟩
  · rw [show {v ∈ M.vertices | ({w | M.oneSkeleton.Adj v w}).ncard = 1} = {a', b'} by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hv, h1⟩ ↦ ?_,
        fun h ↦ h.elim (fun h ↦ h ▸ ⟨ha'V, hda'⟩) (fun h ↦ h ▸ ⟨hb'V, hdb'⟩)⟩
      rw [hdegM v hv] at h1
      exact (hmem_ab (by split_ifs at h1 with h <;> first | exact h | omega)).imp
        Subtype.ext Subtype.ext,
      Set.ncard_pair fun h ↦ hab (congrArg Subtype.val h)]

/-- Edges of the $2$-dimensional pseudomanifold boundary are precisely the boundary edges of `K`. -/
theorem oneSkeleton_pseudomanifoldBoundary_adj_iff {u v : ι} :
    (K.pseudomanifoldBoundary 2).oneSkeleton.Adj u v ↔ K.IsBoundaryEdge u v := by
  classical
  rw [PreAbstractSimplicialComplex.oneSkeleton_adj, mem_pseudomanifoldBoundary_iff,
    isBoundaryEdge_iff_isBoundaryRidge]
  refine ⟨fun ⟨huv, _, ρ, hρ, hsub⟩ ↦ isBoundaryRidge_iff.mp ((Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair huv, (isRidge_iff.mp
        (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp
          (isBoundaryRidge_iff.mp hρ)).1).2])) ▸ hρ), fun h ↦ ?_⟩
  have hc := (isRidge_iff.mp (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp h).1).2
  exact ⟨fun heq ↦ by subst heq; simp at hc, Finset.insert_nonempty u {v}, {u, v},
    isBoundaryRidge_iff.mpr h, Finset.Subset.rfl⟩

/-- Active vertices of `K.pseudomanifoldBoundary 2` are precisely endpoints of boundary edges. -/
theorem mem_vertices_pseudomanifoldBoundary_iff {u : ι} :
    u ∈ (K.pseudomanifoldBoundary 2).vertices ↔ ∃ v, K.IsBoundaryEdge u v := by
  classical
  rw [mem_vertices, mem_pseudomanifoldBoundary_iff]
  refine ⟨fun ⟨_, ρ, hρ, hsub⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨Finset.singleton_nonempty u, {u, v},
    isBoundaryRidge_iff.mpr (isBoundaryEdge_iff_isBoundaryRidge.mp hv), by simp⟩⟩
  obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (isRidge_iff.mp
    (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp (isBoundaryRidge_iff.mp hρ)).1).2
  rcases (by simpa using Finset.singleton_subset_iff.mp hsub : u = a ∨ u = b) with rfl | rfl
  · exact ⟨b, isBoundaryEdge_iff_isBoundaryRidge.mpr (isBoundaryRidge_iff.mp hρ)⟩
  · exact ⟨a, isBoundaryEdge_comm.mp
      (isBoundaryEdge_iff_isBoundaryRidge.mpr (isBoundaryRidge_iff.mp hρ))⟩

/-- On a surface triangulation, `{u, v}` is a boundary edge iff `v` is a degree-$1$ vertex of
`K.vertexLink u`. -/
theorem IsSurfaceTriangulation.isBoundaryEdge_iff_vertexLink_deg_one
    (hK : K.IsSurfaceTriangulation) {u v : ι} :
    K.IsBoundaryEdge u v ↔ v ∈ (K.vertexLink u).vertices ∧
      ({w : ι | (K.vertexLink u).oneSkeleton.Adj v w}).ncard = 1 := by
  classical
  have hfin := (hK.vertexLink_isLinkCycle_or_isLinkPath u).elim
    (fun h ↦ (isLinkCycle_iff.mp h).1) fun h ↦ (isLinkPath_iff.mp h).1
  rw [isBoundaryEdge_iff_isBoundaryRidge, PreAbstractSimplicialComplex.isBoundaryRidge_iff,
    isRidge_iff, mem_vertices_vertexLink_iff, oneSkeleton_adj, mem_toPreAbstractSimplicialComplex]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ne_eq, not_false_eq_true, Finset.card_pair, and_true, true_and]
    refine and_congr_right fun _ ↦ ?_
    rw [← encard_neighbors_vertexLink_eq_incidentFacets huv,
      ← (finite_oneSkeleton_neighborSet hfin v).cast_ncard_eq]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by rw [h]; rfl⟩

/-- On a surface triangulation, a vertex is a boundary vertex iff it is incident to a boundary
edge. -/
theorem IsSurfaceTriangulation.isBoundaryVertex_iff_exists_isBoundaryEdge
    (hK : K.IsSurfaceTriangulation) {u : ι} : K.IsBoundaryVertex u ↔ ∃ v, K.IsBoundaryEdge u v := by
  refine ⟨fun hu ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (by
      rw [(isLinkPath_iff.mp (isBoundaryVertex_iff.mp hu)).2.2.2.2.2]; decide :
      ({v ∈ (K.vertexLink u).vertices |
        ({w : ι | (K.vertexLink u).oneSkeleton.Adj v w}).ncard = 1}).ncard ≠ 0)
    exact ⟨v, hK.isBoundaryEdge_iff_vertexLink_deg_one.mpr hv⟩
  · obtain ⟨hv_lk, hdeg1⟩ := hK.isBoundaryEdge_iff_vertexLink_deg_one.mp hv
    exact isBoundaryVertex_iff.mpr ((hK.vertexLink_isLinkCycle_or_isLinkPath u).resolve_left
      fun hcyc ↦ by have := (isLinkCycle_iff.mp hcyc).2.2.2.2 v hv_lk; omega)

/-- On a surface triangulation, the boundary vertices coincide with the active vertices of
`K.pseudomanifoldBoundary 2`. -/
theorem IsSurfaceTriangulation.isBoundaryVertex_iff_mem_vertices_pseudomanifoldBoundary
    (hK : K.IsSurfaceTriangulation) {u : ι} :
    K.IsBoundaryVertex u ↔ u ∈ (K.pseudomanifoldBoundary 2).vertices :=
  hK.isBoundaryVertex_iff_exists_isBoundaryEdge.trans mem_vertices_pseudomanifoldBoundary_iff.symm

end Helpers

/-! ### 2. Patch restoration (`patchCone`) -/

section PatchCone

variable {ι κ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- Patch restoration $T \mapsto T^*$ on `Option ι`: adds a central patch vertex `none` coned over
the boundary vertices and boundary edges of `K`. -/
def patchCone (K : AbstractSimplicialComplex ι) : AbstractSimplicialComplex (Option ι) where
  faces := {τ : Finset (Option ι) |
    (∃ σ ∈ K.faces, τ = σ.map Function.Embedding.some) ∨ τ = {none} ∨
    (∃ u : ι, (K.IsBoundaryVertex u ∨ ∃ v, K.IsBoundaryEdge u v) ∧
      (τ : Set (Option ι)) = {none, some u}) ∨
    (∃ u v : ι, K.IsBoundaryEdge u v ∧ (τ : Set (Option ι)) = {none, some u, some v})}
  isRelLowerSet_faces := by
    classical
    have hno_none : ∀ {σ : Finset ι} {ρ : Finset (Option ι)}, σ ∈ K →
        ρ ⊆ σ.map Function.Embedding.some → ρ.Nonempty → none ∉ ρ →
        ∃ σ' ∈ K, ρ = σ'.map Function.Embedding.some := fun {σ ρ} hσ hsub hne hn ↦ by
      obtain ⟨σ', rfl⟩ := exists_some_map hn
      exact ⟨σ', (K.isRelLowerSet_faces hσ).2 (Finset.map_subset_map.mp hsub)
        (Finset.map_nonempty.mp hne), rfl⟩
    rintro τ (⟨σ, hσ, rfl⟩ | rfl | ⟨u, hu, hEq⟩ | ⟨u, v, huv, hEq⟩)
    · exact ⟨Finset.map_nonempty.mpr (K.isRelLowerSet_faces hσ).1, fun {ρ} hsub hne ↦
        Or.inl (hno_none hσ hsub hne fun hn ↦ by simpa using hsub hn)⟩
    · exact ⟨Finset.singleton_nonempty none, fun {ρ} hsub ⟨x, hx⟩ ↦
        Or.inr (Or.inl (Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_singleton.mp (hsub hx) ▸ hx, fun _ hy ↦ Finset.mem_singleton.mp (hsub hy)⟩))⟩
    · obtain rfl : τ = {none, some u} := Finset.coe_inj.mp (by simpa using hEq)
      refine ⟨Finset.insert_nonempty _ _, fun {ρ} hsub hne ↦ ?_⟩
      by_cases hn : (none : Option ι) ∈ ρ
      · by_cases hsu : (some u : Option ι) ∈ ρ
        · exact Or.inr (Or.inr (Or.inl ⟨u, hu, by
            rw [Finset.Subset.antisymm hsub (by simp [Finset.insert_subset_iff, hn, hsu])]; simp⟩))
        · exact Or.inr (Or.inl (Finset.eq_singleton_iff_unique_mem.mpr ⟨hn, fun y hy ↦ by
            rcases (by simpa using hsub hy : y = none ∨ y = some u) with rfl | rfl <;> simp_all⟩))
      · exact Or.inl (hno_none (K.singleton_mem u)
          (fun x hx ↦ by rcases (by simpa using hsub hx : x = none ∨ x = some u) with rfl | rfl <;>
            simp_all) hne hn)
    · obtain rfl : τ = {none, some u, some v} := Finset.coe_inj.mp (by simpa using hEq)
      refine ⟨Finset.insert_nonempty _ _, fun {ρ} hsub hne ↦ ?_⟩
      have hmem : ∀ y ∈ ρ, y = none ∨ y = some u ∨ y = some v := fun y hy ↦ by simpa using hsub hy
      by_cases hn : (none : Option ι) ∈ ρ
      · by_cases hsu : (some u : Option ι) ∈ ρ <;> by_cases hsv : (some v : Option ι) ∈ ρ
        · exact Or.inr (Or.inr (Or.inr ⟨u, v, huv, by
            rw [Finset.Subset.antisymm hsub (by simp [Finset.insert_subset_iff, hn, hsu, hsv])]
            simp⟩))
        · have hρ : ρ = {none, some u} := Finset.Subset.antisymm (fun y hy ↦ by
            rcases hmem y hy with rfl | rfl | rfl <;> simp_all)
            (by simp [Finset.insert_subset_iff, hn, hsu])
          exact Or.inr (Or.inr (Or.inl ⟨u, Or.inr ⟨v, huv⟩, by simp [hρ]⟩))
        · have hρ : ρ = {none, some v} := Finset.Subset.antisymm (fun y hy ↦ by
            rcases hmem y hy with rfl | rfl | rfl <;> simp_all)
            (by simp [Finset.insert_subset_iff, hn, hsv])
          exact Or.inr (Or.inr (Or.inl ⟨v, Or.inr ⟨u, isBoundaryEdge_comm.mp huv⟩, by simp [hρ]⟩))
        · exact Or.inr (Or.inl (Finset.eq_singleton_iff_unique_mem.mpr ⟨hn, fun y hy ↦ by
            rcases hmem y hy with rfl | rfl | rfl <;> simp_all⟩))
      · exact Or.inl (hno_none (oneSkeleton_adj.mp (isBoundaryEdge_iff.mp huv).1).2
          (fun x hx ↦ by rcases hmem x hx with rfl | rfl | rfl <;> simp_all) hne hn)
  singleton_mem x := by
    cases x with
    | none => exact Or.inr (Or.inl rfl)
    | some u => exact Or.inl ⟨{u}, K.singleton_mem u, by simp⟩

theorem patchCone_def (K : AbstractSimplicialComplex ι) :
    K.patchCone.faces = {τ : Finset (Option ι) |
      (∃ σ ∈ K.faces, τ = σ.map Function.Embedding.some) ∨ τ = {none} ∨
      (∃ u : ι, (K.IsBoundaryVertex u ∨ ∃ v, K.IsBoundaryEdge u v) ∧
        (τ : Set (Option ι)) = {none, some u}) ∨
      (∃ u v : ι, K.IsBoundaryEdge u v ∧ (τ : Set (Option ι)) = {none, some u, some v})} := by rfl

@[simp, grind =]
theorem mem_patchCone_iff {τ : Finset (Option ι)} :
    τ ∈ K.patchCone ↔
      (∃ σ ∈ K, τ = σ.map Function.Embedding.some) ∨ τ = {none} ∨
      (∃ u : ι, (K.IsBoundaryVertex u ∨ ∃ v, K.IsBoundaryEdge u v) ∧
        (τ : Set (Option ι)) = {none, some u}) ∨
      (∃ u v : ι, K.IsBoundaryEdge u v ∧ (τ : Set (Option ι)) = {none, some u, some v}) := by rfl

private lemma mem_patchCone_iff_finset [DecidableEq ι] {τ : Finset (Option ι)} :
    τ ∈ K.patchCone ↔
      (∃ σ ∈ K, τ = σ.map Function.Embedding.some) ∨ τ = {none} ∨
      (∃ u : ι, (K.IsBoundaryVertex u ∨ ∃ v, K.IsBoundaryEdge u v) ∧ τ = {none, some u}) ∨
      (∃ u v : ι, K.IsBoundaryEdge u v ∧ τ = {none, some u, some v}) := by
  have h2 : ∀ u : ι, (τ : Set (Option ι)) = {none, some u} ↔ τ = {none, some u} := fun _ ↦
    ⟨fun h ↦ Finset.coe_inj.mp (by simpa using h), fun h ↦ by simp [h]⟩
  have h3 : ∀ u v : ι, (τ : Set (Option ι)) = {none, some u, some v} ↔
      τ = {none, some u, some v} := fun _ _ ↦
    ⟨fun h ↦ Finset.coe_inj.mp (by simpa using h), fun h ↦ by simp [h]⟩
  simp_rw [mem_patchCone_iff, h2, h3]

theorem map_some_mem_patchCone_iff {σ : Finset ι} :
    σ.map Function.Embedding.some ∈ K.patchCone ↔ σ ∈ K := by
  classical
  rw [mem_patchCone_iff_finset]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨σ, h, rfl⟩⟩
  rcases h with ⟨σ', hσ', hEq⟩ | h0 | ⟨_, -, hEq⟩ | ⟨_, _, -, hEq⟩
  · exact Finset.map_injective Function.Embedding.some hEq ▸ hσ'
  · exact (ne_map_some_of_none_mem (by simp) h0.symm).elim
  · exact (ne_map_some_of_none_mem (by simp) hEq.symm).elim
  · exact (ne_map_some_of_none_mem (by simp) hEq.symm).elim

theorem pair_none_some_mem_patchCone_iff [DecidableEq ι] {u : ι} :
    ({none, some u} : Finset (Option ι)) ∈ K.patchCone ↔
      K.IsBoundaryVertex u ∨ ∃ v, K.IsBoundaryEdge u v := by
  rw [mem_patchCone_iff_finset]
  refine ⟨fun h ↦ ?_, fun hu ↦ Or.inr (Or.inr (Or.inl ⟨u, hu, rfl⟩))⟩
  rcases h with ⟨_, -, hEq⟩ | h0 | ⟨_, hw, hEq⟩ | ⟨_, _, hab, hEq⟩
  · exact (ne_map_some_of_none_mem (by simp) hEq).elim
  · exact absurd (h0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (some u)) :
      (some u : Option ι) ∈ _) (by simp)
  · exact (pair_eq_pair_iff.mp hEq).elim (fun ⟨_, h⟩ ↦ Option.some.inj h ▸ hw)
      fun ⟨h, _⟩ ↦ absurd h (by simp)
  · have hc := congrArg Finset.card hEq
    rw [Finset.card_pair (by simp), card_triple (by simp) (by simp)
      ((Option.some_injective ι).ne (oneSkeleton_adj.mp (isBoundaryEdge_iff.mp hab).1).1)] at hc
    omega

theorem triple_none_some_mem_patchCone_iff [DecidableEq ι] {u v : ι} (huv : u ≠ v) :
    ({none, some u, some v} : Finset (Option ι)) ∈ K.patchCone ↔ K.IsBoundaryEdge u v := by
  rw [mem_patchCone_iff_finset]
  refine ⟨fun h ↦ ?_, fun hbe ↦ Or.inr (Or.inr (Or.inr ⟨u, v, hbe, rfl⟩))⟩
  rcases h with ⟨_, -, hEq⟩ | h0 | ⟨_, -, hEq⟩ | ⟨a, b, hab, hEq⟩
  · exact (ne_map_some_of_none_mem (by simp) hEq).elim
  · exact absurd (h0 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self (some u) _) :
      (some u : Option ι) ∈ _) (by simp)
  · have hc := congrArg Finset.card hEq
    rw [card_triple (by simp) (by simp) ((Option.some_injective ι).ne huv),
      Finset.card_pair (by simp)] at hc; omega
  · have hpair : ({some u, some v} : Finset (Option ι)) = {some a, some b} := by
      simpa [Finset.erase_insert] using congrArg (·.erase none) hEq
    exact (pair_eq_pair_iff.mp hpair).elim
      (fun ⟨h1, h2⟩ ↦ Option.some.inj h1 ▸ Option.some.inj h2 ▸ hab)
      fun ⟨h1, h2⟩ ↦ Option.some.inj h1 ▸ Option.some.inj h2 ▸ isBoundaryEdge_comm.mp hab

@[simp, grind =]
theorem oneSkeleton_patchCone_adj_some_some {u v : ι} :
    K.patchCone.oneSkeleton.Adj (some u) (some v) ↔ K.oneSkeleton.Adj u v := by
  classical
  rw [oneSkeleton_adj, oneSkeleton_adj, (Option.some_injective ι).ne_iff,
    ← map_some_pair u v, map_some_mem_patchCone_iff]

@[simp, grind =]
theorem oneSkeleton_patchCone_adj_none_some {u : ι} :
    K.patchCone.oneSkeleton.Adj none (some u) ↔
      K.IsBoundaryVertex u ∨ ∃ v, K.IsBoundaryEdge u v := by
  classical
  rw [oneSkeleton_adj, pair_none_some_mem_patchCone_iff]; simp

private lemma insert_none_mem_patchCone_iff [DecidableEq ι] (hsurf : K.IsSurfaceTriangulation)
    {ρ : Finset (Option ι)} (hρne : ρ.Nonempty) (hnone : none ∉ ρ) :
    insert none ρ ∈ K.patchCone ↔
      ∃ σ ∈ K.pseudomanifoldBoundary 2, σ.map Function.Embedding.some = ρ := by
  refine ⟨fun hins ↦ ?_, fun ⟨σ, hσ, hEq⟩ ↦ ?_⟩
  · rcases mem_patchCone_iff_finset.mp hins with ⟨_, -, hEq⟩ | h0 | ⟨u, hu, hEq⟩ | ⟨u, v, huv, hEq⟩
    · exact (ne_map_some_of_none_mem (by simp) hEq).elim
    · obtain ⟨x, hx⟩ := hρne
      exact absurd ((Finset.mem_singleton.mp (h0 ▸ Finset.mem_insert_of_mem hx)) ▸ hx) hnone
    · have hρeq : ρ = {some u} := by
        simpa [Finset.erase_insert hnone] using congrArg (·.erase none) hEq
      exact ⟨{u}, mem_vertices.mp (mem_vertices_pseudomanifoldBoundary_iff.mpr
        (hu.elim hsurf.isBoundaryVertex_iff_exists_isBoundaryEdge.mp id)), by simp [hρeq]⟩
    · have hρeq : ρ = {some u, some v} := by
        simpa [Finset.erase_insert hnone] using congrArg (·.erase none) hEq
      exact ⟨{u, v}, (PreAbstractSimplicialComplex.oneSkeleton_adj.mp
        (oneSkeleton_pseudomanifoldBoundary_adj_iff.mpr huv)).2, hρeq ▸ map_some_pair u v⟩
  · subst hEq
    obtain ⟨-, e, he, hsub⟩ := mem_pseudomanifoldBoundary_iff.mp hσ
    have hle2 := (Finset.card_le_card hsub).trans (isRidge_iff.mp
      (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp (isBoundaryRidge_iff.mp he)).1).2.le
    have hpos := Finset.card_pos.mpr (Finset.map_nonempty.mp hρne)
    by_cases hc2 : σ.card = 2
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc2
      exact (map_some_pair u v).symm ▸ (triple_none_some_mem_patchCone_iff huv).mpr
        (oneSkeleton_pseudomanifoldBoundary_adj_iff.mp
          (PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huv, hσ⟩))
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (by omega : σ.card = 1)
      simpa using pair_none_some_mem_patchCone_iff.mpr
        (Or.inr (mem_vertices_pseudomanifoldBoundary_iff.mp (mem_vertices.mpr hσ)))

private lemma patchCone_map_mem_of_equiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    {τ : Finset (Option ι)} (hτ : τ ∈ K.patchCone) :
    τ.map (Equiv.optionCongr e.toEquiv).toEmbedding ∈ L.patchCone := by
  classical
  rcases mem_patchCone_iff_finset.mp hτ with ⟨σ, hσ, rfl⟩ | rfl | ⟨u, hu, rfl⟩ | ⟨u, v, huv, rfl⟩
  · exact mem_patchCone_iff_finset.mpr (Or.inl ⟨σ.map e.toEquiv.toEmbedding,
      (e.map_mem_iff σ).mpr hσ, by rw [Finset.map_map, Finset.map_map]; congr 1⟩)
  · exact mem_patchCone_iff_finset.mpr (Or.inr (Or.inl (by simp)))
  · exact mem_patchCone_iff_finset.mpr (Or.inr (Or.inr (Or.inl ⟨e u,
      hu.elim (fun h ↦ Or.inl ((isBoundaryVertex_iff_of_simplicialEquiv e u).mpr h))
        fun ⟨v, h⟩ ↦ Or.inr ⟨e v, (isBoundaryEdge_iff_of_simplicialEquiv e u v).mpr h⟩,
      by ext y; cases y <;> simp [eq_comm]⟩)))
  · exact mem_patchCone_iff_finset.mpr (Or.inr (Or.inr (Or.inr ⟨e u, e v,
      (isBoundaryEdge_iff_of_simplicialEquiv e u v).mpr huv,
      by ext y; cases y <;> simp [eq_comm]⟩)))

/-- A simplicial equivalence $K \simeq L$ induces a simplicial equivalence $K^* \simeq L^*$
fixing the central patch vertex `none`. -/
def patchConeEquiv
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex) :
    K.patchCone.toPreAbstractSimplicialComplex.SimplicialEquiv
      L.patchCone.toPreAbstractSimplicialComplex where
  toEquiv := Equiv.optionCongr e.toEquiv
  map_mem_iff' τ := ⟨fun h ↦ by
    have hid : (τ.map (Equiv.optionCongr e.toEquiv).toEmbedding).map
        (Equiv.optionCongr e.symm.toEquiv).toEmbedding = τ := by
      rw [Finset.map_map]; convert Finset.map_refl (s := τ); ext x; cases x <;> simp
    exact hid ▸ patchCone_map_mem_of_equiv e.symm h, patchCone_map_mem_of_equiv e⟩

@[simp]
theorem patchConeEquiv_apply
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (x : Option ι) : patchConeEquiv e x = Option.map e x := by rfl

@[simp]
theorem patchConeEquiv_symm_apply
    (e : K.toPreAbstractSimplicialComplex.SimplicialEquiv L.toPreAbstractSimplicialComplex)
    (y : Option κ) : (patchConeEquiv e).symm y = Option.map e.symm y := by rfl

/-- Restoring the patch on a once-punctured surface triangulation produces a closed surface
triangulation. -/
theorem IsOncePuncturedSurfaceTriangulation.isClosedSurfaceTriangulation_patchCone
    (hK : K.IsOncePuncturedSurfaceTriangulation) : K.patchCone.IsClosedSurfaceTriangulation := by
  classical
  have hsurf := hK.isSurfaceTriangulation; have hbdry := hK.pseudomanifoldBoundary_isLinkCycle
  have _ : Finite ι := hsurf.finite
  have hlk_none : K.patchCone.IsInteriorVertex none := isInteriorVertex_iff.mpr
    ((isLinkCycle_of_emb Function.Embedding.some fun ρ ↦ by
      rw [mem_vertexLink_iff]
      refine ⟨fun ⟨hne, hn, hi⟩ ↦ (insert_none_mem_patchCone_iff hsurf hne hn).mp hi,
        fun ⟨σ, hσ, hEq⟩ ↦ hEq ▸ ?_⟩
      have hne : (σ.map Function.Embedding.some).Nonempty :=
        Finset.map_nonempty.mpr ((K.pseudomanifoldBoundary 2).isRelLowerSet_faces hσ).1
      exact ⟨hne, by simp, (insert_none_mem_patchCone_iff hsurf hne (by simp)).mpr
        ⟨σ, hσ, rfl⟩⟩).mpr hbdry)
  have hlk_some : ∀ u : ι, K.patchCone.IsInteriorVertex (some u) := fun u ↦ by
    rw [isInteriorVertex_iff]
    have hnone_not : ∀ {ρ : Finset (Option ι)}, none ∉ ρ →
        (ρ ∈ K.patchCone.vertexLink (some u) ↔
          ∃ σ ∈ K.vertexLink u, ρ = σ.map Function.Embedding.some) := fun {ρ} hnone ↦ by
      obtain ⟨σ, rfl⟩ := exists_some_map hnone
      rw [mem_vertexLink_iff, Finset.map_nonempty,
        show insert (some u) (σ.map Function.Embedding.some) =
          (insert u σ).map Function.Embedding.some by ext y; cases y <;> simp,
        show some u ∉ σ.map Function.Embedding.some ↔ u ∉ σ by simp,
        map_some_mem_patchCone_iff, ← mem_vertexLink_iff]
      exact ⟨fun h ↦ ⟨σ, h, rfl⟩, fun ⟨_, hτ, hEq⟩ ↦ Finset.map_injective _ hEq ▸ hτ⟩
    have hnone_in : ∀ {ρ : Finset (Option ι)}, none ∈ ρ →
        (ρ ∈ K.patchCone.vertexLink (some u) ↔ (K.IsBoundaryVertex u ∧ ρ = {none}) ∨
          ∃ v, K.IsBoundaryEdge u v ∧ ρ = {none, some v}) := fun {ρ} hnone ↦ by
      obtain ⟨τ, hτeq⟩ := exists_some_map (Finset.notMem_erase none ρ)
      have hρeq : ρ = insert none (τ.map Function.Embedding.some) := by
        rw [hτeq, Finset.insert_erase hnone]
      rw [mem_vertexLink_iff, show insert (some u) ρ = insert none
        ((insert u τ).map Function.Embedding.some) by rw [hρeq]; ext y; cases y <;> simp,
        insert_none_mem_patchCone_iff hsurf (by simp) (by simp)]
      have hnotu : some u ∉ ρ ↔ u ∉ τ := by rw [hρeq]; simp
      refine ⟨fun ⟨_, hsu, σ, hσ, hσeq⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hsu' := hnotu.mp hsu
        obtain rfl : σ = insert u τ := Finset.map_injective Function.Embedding.some hσeq
        have hle2 := (isLinkCycle_iff.mp hbdry).2.1.card_le hσ
        rw [Finset.card_insert_of_notMem hsu'] at hle2
        by_cases hc : τ.card = 0
        · rw [Finset.card_eq_zero.mp hc] at hσ hρeq
          exact Or.inl ⟨hsurf.isBoundaryVertex_iff_mem_vertices_pseudomanifoldBoundary.mpr
            (mem_vertices.mpr hσ), by simpa using hρeq⟩
        · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : τ.card = 1)
          exact Or.inr ⟨v, oneSkeleton_pseudomanifoldBoundary_adj_iff.mp
            (PreAbstractSimplicialComplex.oneSkeleton_adj.mpr
              ⟨fun h ↦ hsu' (h ▸ Finset.mem_singleton_self v), hσ⟩), by simpa using hρeq⟩
      · rcases h with ⟨hbu, hρ0⟩ | ⟨v, hbe, hρ2⟩
        · have hτ0 : τ = ∅ := by
            simpa [Finset.erase_insert] using congrArg (·.erase none) (hρeq.symm.trans hρ0)
          exact ⟨by simp [hρ0], by simp [hρ0], {u}, mem_vertices.mp
            (hsurf.isBoundaryVertex_iff_mem_vertices_pseudomanifoldBoundary.mp hbu), by simp [hτ0]⟩
        · have hτv : τ = {v} := by
            have h1 := congrArg (·.erase none) (hρeq.symm.trans hρ2)
            rw [Finset.erase_insert (by simp), Finset.erase_insert (by simp)] at h1
            ext a; simpa using congrArg (some a ∈ ·) h1
          exact ⟨by simp [hρ2], by simp [hρ2, (oneSkeleton_adj.mp (isBoundaryEdge_iff.mp hbe).1).1],
            {u, v}, (PreAbstractSimplicialComplex.oneSkeleton_adj.mp
              (oneSkeleton_pseudomanifoldBoundary_adj_iff.mpr hbe)).2, by simp [hτv]⟩
    rcases hsurf.vertexLink_isLinkCycle_or_isLinkPath u with hcyc | hpath
    · have hnotb := (isInteriorVertex_iff.mpr hcyc).not_isBoundaryVertex
      refine (isLinkCycle_of_emb Function.Embedding.some fun ρ ↦ ?_).mpr hcyc
      by_cases hnone : (none : Option ι) ∈ ρ
      · rw [hnone_in hnone]
        exact ⟨fun h ↦ (h.elim (fun ⟨hb, _⟩ ↦ hnotb hb) fun ⟨v, hbe, _⟩ ↦
            hnotb (hsurf.isBoundaryVertex_iff_exists_isBoundaryEdge.mpr ⟨v, hbe⟩)).elim,
          fun ⟨_, _, hEq⟩ ↦ (ne_map_some_of_none_mem hnone hEq.symm).elim⟩
      · rw [hnone_not hnone]; simp [eq_comm]
    · refine isLinkCycle_closeLinkPath hpath fun ρ ↦ ?_
      by_cases hnone : (none : Option ι) ∈ ρ
      · rw [hnone_in hnone]
        have hno : ¬ ∃ σ ∈ K.vertexLink u, ρ = σ.map Function.Embedding.some :=
          fun ⟨_, _, hEq⟩ ↦ ne_map_some_of_none_mem hnone hEq
        simp only [hno, false_or, isBoundaryVertex_iff.mpr hpath, true_and,
          hsurf.isBoundaryEdge_iff_vertexLink_deg_one, and_assoc]
      · rw [hnone_not hnone]
        have h1 : ρ ≠ {none} := fun h ↦ hnone (h ▸ Finset.mem_singleton_self none)
        have h2 : ¬ ∃ v ∈ (K.vertexLink u).vertices,
            ({w | (K.vertexLink u).oneSkeleton.Adj v w}).ncard = 1 ∧ ρ = {none, some v} :=
          fun ⟨_, _, _, h⟩ ↦ hnone (h ▸ Finset.mem_insert_self none _)
        simp only [h1, h2, or_false]
  have hconn : K.patchCone.oneSkeleton.Connected := by
    have _ : Nonempty (Option ι) := ⟨none⟩
    obtain ⟨u₀, hu₀⟩ := vertices_nonempty_iff.mpr (isLinkCycle_iff.mp hbdry).2.2.1
    have hadj0 := oneSkeleton_patchCone_adj_none_some.mpr
      (Or.inr (mem_vertices_pseudomanifoldBoundary_iff.mp hu₀))
    have hto : ∀ x : Option ι, K.patchCone.oneSkeleton.Reachable x none
      | none => .refl none
      | some u => let ⟨w⟩ := hsurf.oneSkeleton_connected.preconnected u u₀
        SimpleGraph.Reachable.trans
          ⟨w.map ⟨some, fun {p q} h ↦ oneSkeleton_patchCone_adj_some_some.mpr h⟩⟩
          hadj0.symm.reachable
    exact ⟨fun x y ↦ (hto x).trans (hto y).symm⟩
  exact isClosedSurfaceTriangulation_iff.mpr ⟨isSurfaceTriangulation_iff.mpr ⟨inferInstance, hconn,
    fun x ↦ Or.inl (isInteriorVertex_iff.mp (by cases x <;> [exact hlk_none; exact hlk_some _]))⟩,
    fun x ↦ by cases x <;> [exact hlk_none; exact hlk_some _]⟩

/-- Patch restoration increases the Euler characteristic of a once-punctured surface triangulation
by `1`: $\chi(K^*) = \chi(K) + 1$. -/
theorem IsOncePuncturedSurfaceTriangulation.eulerChar_patchCone
    (hK : K.IsOncePuncturedSurfaceTriangulation) : K.patchCone.eulerChar = K.eulerChar + 1 := by
  classical
  have hsurf := hK.isSurfaceTriangulation; have hbdry := hK.pseudomanifoldBoundary_isLinkCycle
  have _ : Finite ι := hsurf.finite; let _ := Fintype.ofFinite ι
  have hf0 : K.patchCone.faceCount 0 = K.faceCount 0 + 1 := by
    rw [faceCount_zero_eq_natCard, faceCount_zero_eq_natCard, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]; exact Fintype.card_option
  have hf_succ : ∀ k : ℕ, K.patchCone.faceCount (k + 1) =
      K.faceCount (k + 1) + (K.pseudomanifoldBoundary 2).faceCount k := fun k ↦ by
    let S₁ := (fun σ : Finset ι ↦ σ.map Function.Embedding.some) ''
      {σ | σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = k + 2}
    let S₂ := (fun σ : Finset ι ↦ insert none (σ.map Function.Embedding.some)) ''
      {σ | σ ∈ K.pseudomanifoldBoundary 2 ∧ σ.card = k + 1}
    have hunion : {τ | τ ∈ K.patchCone.toPreAbstractSimplicialComplex ∧ τ.card = k + 2} =
        S₁ ∪ S₂ := Set.ext fun τ ↦ ⟨fun ⟨hτ, hc⟩ ↦ by
      by_cases hnone : (none : Option ι) ∈ τ
      · have hne : (τ.erase none).Nonempty := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hnone, hc]; omega)
        obtain ⟨σ, hσ, hEq⟩ := (insert_none_mem_patchCone_iff hsurf hne
          (Finset.notMem_erase none τ)).mp (by rwa [Finset.insert_erase hnone])
        have hcard := congrArg Finset.card hEq
        rw [Finset.card_map, Finset.card_erase_of_mem hnone, hc] at hcard
        exact Or.inr ⟨σ, ⟨hσ, by omega⟩, by dsimp only; rw [hEq, Finset.insert_erase hnone]⟩
      · obtain ⟨σ, rfl⟩ := exists_some_map hnone
        exact Or.inl ⟨σ, ⟨map_some_mem_patchCone_iff.mp hτ, by simpa using hc⟩, rfl⟩,
      fun h ↦ h.elim (fun ⟨σ, ⟨hσ, hc⟩, hEq⟩ ↦ hEq ▸
          ⟨map_some_mem_patchCone_iff.mpr hσ, by simpa using hc⟩)
        fun ⟨σ, ⟨hσ, hc⟩, hEq⟩ ↦ hEq ▸ ⟨(insert_none_mem_patchCone_iff hsurf
          (Finset.map_nonempty.mpr (Finset.card_pos.mp (by omega))) (by simp)).mpr ⟨σ, hσ, rfl⟩,
          by rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hc]⟩⟩
    have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ by
      dsimp only at h1 h2; exact ne_map_some_of_none_mem (by simp) (h2.trans h1.symm)
    rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def, hunion,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Finset.map_injective Function.Embedding.some),
      Set.ncard_image_of_injective _ (fun _ _ h ↦ by
        simpa [Finset.erase_insert] using congrArg (·.erase none) h),
      ← PreAbstractSimplicialComplex.faceCount_def, toPreAbstractSimplicialComplex_faceCount,
      ← PreAbstractSimplicialComplex.faceCount_def]
  have hB0 : (K.pseudomanifoldBoundary 2).faceCount 0 =
      (K.pseudomanifoldBoundary 2).vertices.ncard := by
    rw [PreAbstractSimplicialComplex.faceCount_def,
      show {σ : Finset ι | σ ∈ K.pseudomanifoldBoundary 2 ∧ σ.card = 1} =
        (fun v : ι ↦ ({v} : Finset ι)) '' (K.pseudomanifoldBoundary 2).vertices from
        Set.ext fun σ ↦ ⟨fun ⟨hσ, hc⟩ ↦ let ⟨v, hv⟩ := Finset.card_eq_one.mp hc
          ⟨v, mem_vertices.mpr (hv ▸ hσ), hv.symm⟩,
          fun ⟨v, hv, hEq⟩ ↦ hEq ▸ ⟨mem_vertices.mp hv, Finset.card_singleton v⟩⟩,
      Set.ncard_image_of_injective _ Finset.singleton_injective]
  have hf1 : K.patchCone.faceCount 1 =
      K.faceCount 1 + (K.pseudomanifoldBoundary 2).faceCount 0 := hf_succ 0
  have hf2 : K.patchCone.faceCount 2 =
      K.faceCount 2 + (K.pseudomanifoldBoundary 2).faceCount 1 := hf_succ 1
  have hB1 := isLinkCycle_faceCount_one_eq_ncard_vertices hbdry
  rw [hK.isClosedSurfaceTriangulation_patchCone.isSurfaceTriangulation.eulerChar_eq,
    hsurf.eulerChar_eq, hf0, hf1, hf2, hB0, hB1]
  omega

private lemma orient_const_along_vertexLink_path [DecidableEq ι] {u : ι} {o : ι → ι → ι → Bool}
    (halt : ∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → ({a, b, c} : Finset ι) ∈ K →
      o b a c = !o a b c ∧ o a c b = !o a b c)
    (hcompat : ∀ a b c d : ι, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
      ({a, b, c} : Finset ι) ∈ K → ({a, b, d} : Finset ι) ∈ K → o a b c ≠ o a b d)
    {a b x : ι} (hax : (K.vertexLink u).oneSkeleton.Adj a x)
    (q : (K.vertexLink u).oneSkeleton.Walk x b) (hp : (SimpleGraph.Walk.cons hax q).IsPath) :
    ∃ y : ι, (K.vertexLink u).oneSkeleton.Adj y b ∧ o u a x = o u y b := by
  induction q generalizing a with
  | nil => exact ⟨a, hax, rfl⟩
  | @cons x z b hxz r ih =>
    obtain ⟨hq_path, ha_not⟩ := (SimpleGraph.Walk.cons_isPath_iff hax _).mp hp
    have haz : a ≠ z := by
      rintro rfl; exact ha_not (by simp [SimpleGraph.Walk.support_cons, r.start_mem_support])
    obtain ⟨hax_ne, hua, hux, hmem1⟩ := oneSkeleton_vertexLink_adj_iff.mp hax
    obtain ⟨hxz_ne, -, huz, hmem2⟩ := oneSkeleton_vertexLink_adj_iff.mp hxz
    have hne := hcompat u x a z hux hua hax_ne.symm huz hxz_ne haz
      (by convert hmem1 using 1; ext t; simp; tauto) hmem2
    have hswap : o u a x = !o u x a := by rw [(halt u a x hua hax_ne hux hmem1).2, Bool.not_not]
    have heq : o u a x = o u x z := by
      rw [hswap]; cases h1 : o u x a <;> cases h2 : o u x z <;> simp_all
    obtain ⟨y, hyb, hoy⟩ := ih hxz hq_path; exact ⟨y, hyb, heq.trans hoy⟩

/-- Patch restoration preserves and reflects combinatorial orientability on every once-punctured
surface triangulation. -/
theorem IsOncePuncturedSurfaceTriangulation.isCombinatoriallyOrientable_patchCone_iff
    (hK : K.IsOncePuncturedSurfaceTriangulation) :
    K.patchCone.IsCombinatoriallyOrientable ↔ K.IsCombinatoriallyOrientable := by
  classical
  have hsurf := hK.isSurfaceTriangulation
  have hneS : ∀ {a b : ι}, a ≠ b → (some a : Option ι) ≠ some b := (Option.some_injective ι).ne
  have hneS' : ∀ {a b : ι}, (some a : Option ι) ≠ some b → a ≠ b := fun h e ↦ h (congrArg some e)
  have hmem_some : ∀ a b c : ι, ({some a, some b, some c} : Finset (Option ι)) ∈ K.patchCone ↔
      ({a, b, c} : Finset ι) ∈ K := fun _ _ _ ↦ by
    rw [← map_some_triple, map_some_mem_patchCone_iff]
  rw [isCombinatoriallyOrientable_iff_finset, isCombinatoriallyOrientable_iff_finset]
  refine ⟨fun ⟨o, halt, hcompat⟩ ↦ ⟨fun a b c ↦ o (some a) (some b) (some c),
      fun _ _ _ hab hbc hac hm ↦
        halt _ _ _ (hneS hab) (hneS hbc) (hneS hac) ((hmem_some _ _ _).mpr hm),
      fun _ _ _ _ hab hac hbc had hbd hcd h1 h2 ↦
        hcompat _ _ _ _ (hneS hab) (hneS hac) (hneS hbc) (hneS had) (hneS hbd) (hneS hcd)
          ((hmem_some _ _ _).mpr h1) ((hmem_some _ _ _).mpr h2)⟩, ?_⟩
  rintro ⟨o, halt, hcompat⟩
  have hex_w : ∀ u v : ι, K.IsBoundaryEdge u v →
      ∃! w : ι, w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset ι) ∈ K := fun u v hbe ↦ by
    have huv := (oneSkeleton_adj.mp (isBoundaryEdge_iff.mp hbe).1).1
    obtain ⟨w, ⟨hwu, hwv, σ, hσ, hc, huσ, hvσ, hwσ⟩, huniq⟩ := (isBoundaryEdge_iff.mp hbe).2
    have hσeq : ({u, v, w} : Finset ι) = σ := Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, huσ, hvσ, hwσ])
      (by rw [hc, card_triple huv hwu.symm hwv.symm])
    exact ⟨w, ⟨hwu, hwv, hσeq.symm ▸ hσ⟩, fun w' ⟨h1, h2, h3⟩ ↦
      huniq w' ⟨h1, h2, {u, v, w'}, h3, card_triple huv h1.symm h2.symm,
        by simp, by simp, by simp⟩⟩
  let third : ι → ι → ι := fun u v ↦
    if h : K.IsBoundaryEdge u v then (hex_w u v h).exists.choose else u
  have hthird_spec : ∀ {u v : ι} (h : K.IsBoundaryEdge u v),
      third u v ≠ u ∧ third u v ≠ v ∧ ({u, v, third u v} : Finset ι) ∈ K := fun h ↦ by
    simp only [third, dite_eq_left_of_eq_true (eq_true h)]; exact (hex_w _ _ h).exists.choose_spec
  have hthird_uniq : ∀ {u v w : ι} (h : K.IsBoundaryEdge u v),
      w ≠ u → w ≠ v → ({u, v, w} : Finset ι) ∈ K → w = third u v := fun h h1 h2 h3 ↦ by
    simp only [third, dite_eq_left_of_eq_true (eq_true h)]
    exact (hex_w _ _ h).unique ⟨h1, h2, h3⟩ (hex_w _ _ h).exists.choose_spec
  have hcone_swap : ∀ {u v : ι}, u ≠ v → K.IsBoundaryEdge u v →
      o v u (third v u) = !o u v (third u v) := fun {u v} huv hbe ↦ by
    obtain ⟨hwu, hwv, htri⟩ := hthird_spec hbe
    rw [← hthird_uniq (isBoundaryEdge_comm.mp hbe) hwv hwu
      (by convert htri using 1; ext t; simp; tauto)]
    exact (halt u v (third u v) huv hwv.symm hwu.symm htri).1
  have hbe_r : ∀ {u v : ι}, u ≠ v →
      ({some u, some v, none} : Finset (Option ι)) ∈ K.patchCone → K.IsBoundaryEdge u v :=
    fun huv hm ↦ (triple_none_some_mem_patchCone_iff huv).mp
      (by convert hm using 1; ext t; simp; tauto)
  have hbe_m : ∀ {u v : ι}, u ≠ v →
      ({some u, none, some v} : Finset (Option ι)) ∈ K.patchCone → K.IsBoundaryEdge u v :=
    fun huv hm ↦ (triple_none_some_mem_patchCone_iff huv).mp
      (by convert hm using 1; ext t; simp; tauto)
  let o' : Option ι → Option ι → Option ι → Bool := fun x y z ↦ match x, y, z with
    | some a, some b, some c => o a b c
    | some u, some v, none | none, some u, some v => !o u v (third u v)
    | some u, none, some v => o u v (third u v)
    | _, _, _ => false
  have hspoke : ∀ u v₁ v₂ : ι, v₁ ≠ v₂ → K.IsBoundaryEdge u v₁ → K.IsBoundaryEdge u v₂ →
      o u v₁ (third u v₁) ≠ o u v₂ (third u v₂) := fun u v₁ v₂ hv₁₂ hbe₁ hbe₂ ↦ by
    have hpath : (K.vertexLink u).IsLinkPath :=
      isBoundaryVertex_iff.mp (hsurf.isBoundaryVertex_iff_exists_isBoundaryEdge.mpr ⟨v₁, hbe₁⟩)
    obtain ⟨w⟩ := (isLinkPath_iff.mp hpath).2.2.2.1
      v₁ (hsurf.isBoundaryEdge_iff_vertexLink_deg_one.mp hbe₁).1
      v₂ (hsurf.isBoundaryEdge_iff_vertexLink_deg_one.mp hbe₂).1
    obtain ⟨p, hp⟩ := w.toPath
    cases p with
    | nil => exact (hv₁₂ rfl).elim
    | @cons _ _ _ hax q =>
      obtain ⟨y, hyv₂, hoy⟩ := orient_const_along_vertexLink_path halt hcompat hax q hp
      obtain ⟨hx_ne, _, hu_x, htri_x⟩ := oneSkeleton_vertexLink_adj_iff.mp hax
      obtain ⟨hy_ne, hu_y, hu_v₂, htri_y⟩ := oneSkeleton_vertexLink_adj_iff.mp hyv₂
      rw [← hthird_uniq hbe₁ hu_x.symm hx_ne.symm htri_x, hoy,
        ← hthird_uniq hbe₂ hu_y.symm hy_ne (by convert htri_y using 1; ext t; simp; tauto),
        (halt u y v₂ hu_y hy_ne hu_v₂ htri_y).2]
      cases o u y v₂ <;> decide
  refine ⟨o', fun x y z hxy hyz hxz hmem ↦ ?_,
    fun x y z₁ z₂ hxy hxz₁ hyz₁ hxz₂ hyz₂ hz₁₂ hm₁ hm₂ ↦ ?_⟩
  · cases x <;> cases y <;> cases z <;>
      (try exact (hxy rfl).elim) <;> (try exact (hyz rfl).elim) <;> (try exact (hxz rfl).elim)
    · simp [o', hcone_swap (hneS' hyz) ((triple_none_some_mem_patchCone_iff (hneS' hyz)).mp hmem)]
    · simp [o']
    · simp only [o', hcone_swap (hneS' hxy) (hbe_r (hneS' hxy) hmem), Bool.not_not, and_self]
    · exact halt _ _ _ (hneS' hxy) (hneS' hyz) (hneS' hxz) ((hmem_some _ _ _).mp hmem)
  · cases x <;> cases y <;> cases z₁ <;> cases z₂ <;>
      (try exact (hxy rfl).elim) <;> (try exact (hxz₁ rfl).elim) <;>
      (try exact (hyz₁ rfl).elim) <;> (try exact (hxz₂ rfl).elim) <;>
      (try exact (hyz₂ rfl).elim) <;> (try exact (hz₁₂ rfl).elim)
    · simp [o', hspoke _ _ _ (hneS' hz₁₂)
        ((triple_none_some_mem_patchCone_iff (hneS' hyz₁)).mp hm₁)
        ((triple_none_some_mem_patchCone_iff (hneS' hyz₂)).mp hm₂)]
    · exact hspoke _ _ _ (hneS' hz₁₂) (hbe_m (hneS' hxz₁) hm₁) (hbe_m (hneS' hxz₂) hm₂)
    · simp [o', ← hthird_uniq (hbe_r (hneS' hxy) hm₁)
        (hneS' hxz₂).symm (hneS' hyz₂).symm ((hmem_some _ _ _).mp hm₂)]
    · simp [o', ← hthird_uniq (hbe_r (hneS' hxy) hm₂)
        (hneS' hxz₁).symm (hneS' hyz₁).symm ((hmem_some _ _ _).mp hm₁)]
    · exact hcompat _ _ _ _ (hneS' hxy) (hneS' hxz₁) (hneS' hyz₁) (hneS' hxz₂) (hneS' hyz₂)
        (hneS' hz₁₂) ((hmem_some _ _ _).mp hm₁) ((hmem_some _ _ _).mp hm₂)

/-- Patch restoration sends every Möbius band triangulation to a real projective plane
triangulation. -/
theorem IsMobiusBandTriangulation.isProjectivePlaneTriangulation_patchCone
    (hK : K.IsMobiusBandTriangulation) : K.patchCone.IsProjectivePlaneTriangulation := by
  obtain ⟨hop, hno, hχ⟩ := isMobiusBandTriangulation_iff.mp hK
  exact isProjectivePlaneTriangulation_iff.mpr ⟨hop.isClosedSurfaceTriangulation_patchCone,
    mt hop.isCombinatoriallyOrientable_patchCone_iff.mp hno,
    by rw [hop.eulerChar_patchCone, hχ]; rfl⟩

/-- Patch restoration sends every disk triangulation to a sphere triangulation. -/
theorem IsDiskTriangulation.isSphereTriangulation_patchCone
    (hK : K.IsDiskTriangulation) : K.patchCone.IsSphereTriangulation := by
  obtain ⟨hop, ho, hχ⟩ := isDiskTriangulation_iff.mp hK
  exact isSphereTriangulation_iff.mpr ⟨hop.isClosedSurfaceTriangulation_patchCone,
    hop.isCombinatoriallyOrientable_patchCone_iff.mpr ho,
    by rw [hop.eulerChar_patchCone, hχ]; rfl⟩

end PatchCone

/-! ### 3. Patch removal (`vertexDelete`) and round-trip equivalences -/

section VertexDelete

variable {ι κ : Type*} {R : AbstractSimplicialComplex ι} {R₂ : AbstractSimplicialComplex κ}

/-- Patch removal (vertex deletion) $R \mapsto R - p$ on `{v : ι // v ≠ p}`: retains precisely the
faces of `R` not containing `p`. -/
def vertexDelete (R : AbstractSimplicialComplex ι) (p : ι) :
    AbstractSimplicialComplex {v : ι // v ≠ p} where
  faces := {σ | σ.map (Function.Embedding.subtype _) ∈ R}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨Finset.map_nonempty.mp (R.isRelLowerSet_faces hσ).1, fun {_} hτσ hτne ↦
      (R.isRelLowerSet_faces hσ).2 (Finset.map_subset_map.mpr hτσ) (Finset.map_nonempty.mpr hτne)⟩
  singleton_mem v := by
    change ({v} : Finset {x : ι // x ≠ p}).map (Function.Embedding.subtype _) ∈ R
    rw [Finset.map_singleton]; exact R.singleton_mem v.1

theorem vertexDelete_def (R : AbstractSimplicialComplex ι) (p : ι) :
    (R.vertexDelete p).faces = {σ | σ.map (Function.Embedding.subtype _) ∈ R} := by rfl

@[simp, grind =]
theorem mem_vertexDelete_iff {p : ι} {σ : Finset {v : ι // v ≠ p}} :
    σ ∈ R.vertexDelete p ↔ σ.map (Function.Embedding.subtype _) ∈ R := by rfl

@[simp, grind =]
theorem oneSkeleton_vertexDelete_adj_iff {p : ι} {u v : {x : ι // x ≠ p}} :
    (R.vertexDelete p).oneSkeleton.Adj u v ↔ R.oneSkeleton.Adj u.1 v.1 := by
  classical
  rw [oneSkeleton_adj, oneSkeleton_adj, mem_vertexDelete_iff, Subtype.coe_ne_coe.symm,
    map_subtype_pair]

/-- A simplicial equivalence $R \simeq R_2$ restricts to a simplicial equivalence
$(R - p) \simeq (R_2 - e(p))$. -/
def vertexDeleteEquiv
    (e : R.toPreAbstractSimplicialComplex.SimplicialEquiv R₂.toPreAbstractSimplicialComplex)
    (p : ι) :
    (R.vertexDelete p).toPreAbstractSimplicialComplex.SimplicialEquiv
      (R₂.vertexDelete (e p)).toPreAbstractSimplicialComplex where
  toEquiv := Equiv.subtypeEquiv e.toEquiv fun x ↦
    ((EquivLike.injective e).ne_iff (x := x) (y := p)).symm
  map_mem_iff' σ := by
    change (σ.map _).map (Function.Embedding.subtype _) ∈ R₂ ↔
      σ.map (Function.Embedding.subtype _) ∈ R
    rw [show (σ.map (Equiv.subtypeEquiv e.toEquiv (p := (· ≠ p)) (q := (· ≠ e p))
        fun x ↦ e.toEquiv.injective.ne_iff.symm).toEmbedding).map (Function.Embedding.subtype _) =
        (σ.map (Function.Embedding.subtype _)).map e.toEquiv.toEmbedding by
      rw [Finset.map_map, Finset.map_map]; congr 1]
    exact e.map_mem_iff _

@[simp]
theorem vertexDeleteEquiv_apply
    (e : R.toPreAbstractSimplicialComplex.SimplicialEquiv R₂.toPreAbstractSimplicialComplex)
    (p : ι) (v : {x : ι // x ≠ p}) : (vertexDeleteEquiv e p v).1 = e v.1 := by rfl

@[simp]
theorem vertexDeleteEquiv_symm_apply
    (e : R.toPreAbstractSimplicialComplex.SimplicialEquiv R₂.toPreAbstractSimplicialComplex)
    (p : ι) (w : {y : κ // y ≠ e p}) : ((vertexDeleteEquiv e p).symm w).1 = e.symm w.1 := by rfl

private def optionNeNoneEquiv (ι : Type*) : {x : Option ι // x ≠ none} ≃ ι where
  toFun x := Option.get x.1 (Option.isSome_iff_ne_none.mpr x.2)
  invFun v := ⟨some v, Option.some_ne_none v⟩
  left_inv := fun ⟨x, hx⟩ ↦ by cases x with | none => exact (hx rfl).elim | some _ => rfl
  right_inv _ := rfl

/-- Deleting the central patch vertex `none` from `K.patchCone` recovers `K` up to canonical
simplicial equivalence. -/
def vertexDeletePatchConeEquiv (K : AbstractSimplicialComplex ι) :
    (K.patchCone.vertexDelete none).toPreAbstractSimplicialComplex.SimplicialEquiv
      K.toPreAbstractSimplicialComplex where
  toEquiv := optionNeNoneEquiv ι
  map_mem_iff' σ := by
    change σ.map (optionNeNoneEquiv ι).toEmbedding ∈ K ↔
      σ.map (Function.Embedding.subtype _) ∈ K.patchCone
    rw [← map_some_mem_patchCone_iff, show (σ.map (optionNeNoneEquiv ι).toEmbedding).map
        Function.Embedding.some = σ.map (Function.Embedding.subtype _) by
      rw [Finset.map_map]; congr 1; ext ⟨x, hx⟩
      cases x with | none => exact (hx rfl).elim | some _ => rfl]

@[simp]
theorem vertexDeletePatchConeEquiv_apply (K : AbstractSimplicialComplex ι)
    (x : {y : Option ι // y ≠ none}) : some (vertexDeletePatchConeEquiv K x) = x.1 := by
  rcases x with ⟨x, hx⟩; cases x with | none => exact (hx rfl).elim | some _ => rfl

@[simp]
theorem vertexDeletePatchConeEquiv_symm_apply (K : AbstractSimplicialComplex ι) (v : ι) :
    ((vertexDeletePatchConeEquiv K).symm v).1 = some v := by rfl

/-- On a closed surface triangulation, the boundary edges of `R.vertexDelete p` are precisely the
edges of the link cycle `R.vertexLink p`. -/
theorem IsClosedSurfaceTriangulation.isBoundaryEdge_vertexDelete_iff
    (hR : R.IsClosedSurfaceTriangulation) (p : ι) {u v : {x : ι // x ≠ p}} :
    (R.vertexDelete p).IsBoundaryEdge u v ↔ (R.vertexLink p).oneSkeleton.Adj u.1 v.1 := by
  classical
  have hfin := hR.isSurfaceTriangulation.finite_faces
  rw [isBoundaryEdge_iff_isBoundaryRidge, PreAbstractSimplicialComplex.isBoundaryRidge_iff,
    isRidge_iff, oneSkeleton_vertexLink_adj_iff, mem_toPreAbstractSimplicialComplex,
    mem_vertexDelete_iff, map_subtype_pair]
  by_cases huv : u = v
  · subst huv; simp
  · have huv1 : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    have hpu : p ≠ u.1 := u.2.symm; have hpv : p ≠ v.1 := v.2.symm
    simp only [huv, huv1, hpu, hpv, ne_eq, not_false_eq_true, Finset.card_pair, and_true, true_and]
    let incR := R.toPreAbstractSimplicialComplex.incidentFacets 2 {u.1, v.1}
    have himg : (fun σ : Finset {x : ι // x ≠ p} ↦ σ.map (Function.Embedding.subtype _)) ''
        (R.vertexDelete p).toPreAbstractSimplicialComplex.incidentFacets 2 {u, v} =
        incR \ {{p, u.1, v.1}} := by
      ext τ; simp only [incR, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
        mem_incidentFacets_iff, mem_toPreAbstractSimplicialComplex, mem_vertexDelete_iff]
      refine ⟨fun ⟨σ, ⟨hσR, hsub, hc⟩, hEq⟩ ↦ hEq ▸ ⟨⟨hσR,
          map_subtype_pair u v ▸ Finset.map_subset_map.mpr hsub, by simpa using hc⟩, fun hEq' ↦ by
            obtain ⟨a, _, hap⟩ := Finset.mem_map.mp (hEq'.symm ▸ Finset.mem_insert_self p _)
            exact a.2 hap⟩, fun ⟨⟨hτR, hsub, hc⟩, hne⟩ ↦ ?_⟩
      obtain ⟨σ, hσeq⟩ := exists_subtype_map (P := (· ≠ p)) (τ := τ) fun x hx hxp ↦
        hne (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hxp ▸ hx,
          hsub (by simp : u.1 ∈ _), hsub (by simp : v.1 ∈ _)])
          (by rw [hc, card_triple hpu hpv huv1])).symm
      exact ⟨σ, ⟨hσeq ▸ hτR, Finset.map_subset_map.mp (by rw [map_subtype_pair, hσeq]; exact hsub),
        by rw [← Finset.card_map (Function.Embedding.subtype _), hσeq, hc]⟩, hσeq⟩
    have hfin_inc : incR.Finite := finite_incidentFacets_of_finite_faces hfin 2 {u.1, v.1}
    have hinc2_of : ({u.1, v.1} : Finset ι) ∈ R → incR.ncard = 2 := fun hedge ↦ by
      have h2 : incR.encard = 2 := by
        rw [← encard_neighbors_vertexLink_eq_incidentFacets huv1]
        exact (isInteriorVertex_iff.mp (hR.isInteriorVertex u.1)).encard_neighbors_eq_two
          (mem_vertices_vertexLink_iff.mpr (oneSkeleton_adj.mpr ⟨huv1, hedge⟩))
      simpa [Set.ncard_def] using congrArg ENat.toNat h2
    rw [← (Finset.map_injective (Function.Embedding.subtype _)).injOn.encard_image, himg,
      ← hfin_inc.sdiff.cast_ncard_eq]
    refine ⟨fun ⟨hedge, h1⟩ ↦ ?_, fun htri ↦ ?_⟩
    · have hnc1 : (incR \ {{p, u.1, v.1}}).ncard = 1 := by exact_mod_cast h1
      have hnc2 := hinc2_of hedge; by_contra hnot
      have hself : (incR \ {{p, u.1, v.1}}).ncard = incR.ncard :=
        congrArg Set.ncard (Set.sdiff_singleton_eq_self fun hm ↦
          hnot (mem_incidentFacets_iff.mp hm).1)
      omega
    · have hedge : ({u.1, v.1} : Finset ι) ∈ R := (R.isRelLowerSet_faces htri).2 (by simp) (by simp)
      have hadd : (incR \ {{p, u.1, v.1}}).ncard + 1 = incR.ncard :=
        Set.ncard_sdiff_singleton_add_one
          (mem_incidentFacets_iff.mpr ⟨htri, by simp, card_triple hpu hpv huv1⟩) hfin_inc
      have hnc2 := hinc2_of hedge
      exact ⟨hedge, by rw [show (incR \ {{p, u.1, v.1}}).ncard = 1 by omega]; rfl⟩

private lemma vertexDelete_pseudomanifoldBoundary_iff (hR : R.IsClosedSurfaceTriangulation) (p : ι)
    (τ : Finset ι) : τ ∈ R.vertexLink p ↔
      ∃ ρ ∈ (R.vertexDelete p).pseudomanifoldBoundary 2,
        ρ.map (Function.Embedding.subtype _) = τ := by
  classical
  have hcyc_p : (R.vertexLink p).IsLinkCycle := isInteriorVertex_iff.mp (hR.isInteriorVertex p)
  refine ⟨fun hτ ↦ ?_, fun ⟨ρ, hρ, hEq⟩ ↦ ?_⟩
  · have hp_not := (mem_vertexLink_iff.mp hτ).2.1
    have hle2 := (isLinkCycle_iff.mp hcyc_p).2.1.card_le hτ
    have hpos := Finset.card_pos.mpr (mem_vertexLink_iff.mp hτ).1
    by_cases hc2 : τ.card = 2
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
      have hap : a ≠ p := fun h ↦ hp_not (h ▸ by simp)
      have hbp : b ≠ p := fun h ↦ hp_not (h ▸ by simp)
      exact ⟨{⟨a, hap⟩, ⟨b, hbp⟩}, (PreAbstractSimplicialComplex.oneSkeleton_adj.mp
        (oneSkeleton_pseudomanifoldBoundary_adj_iff.mpr
          ((hR.isBoundaryEdge_vertexDelete_iff p (u := ⟨a, hap⟩) (v := ⟨b, hbp⟩)).mpr
            (PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab, hτ⟩)))).2, map_subtype_pair _ _⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : τ.card = 1)
      have hap : a ≠ p := fun h ↦ hp_not (h ▸ by simp)
      obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (by
        rw [(isLinkCycle_iff.mp hcyc_p).2.2.2.2 a (mem_vertices.mpr hτ)]; decide :
        ({w | (R.vertexLink p).oneSkeleton.Adj a w}).ncard ≠ 0)
      have hbp := (oneSkeleton_vertexLink_adj_iff.mp hb).2.2.1.symm
      exact ⟨{⟨a, hap⟩}, mem_vertices.mp (mem_vertices_pseudomanifoldBoundary_iff.mpr ⟨⟨b, hbp⟩,
        (hR.isBoundaryEdge_vertexDelete_iff p (u := ⟨a, hap⟩) (v := ⟨b, hbp⟩)).mpr hb⟩), by simp⟩
  · subst hEq
    obtain ⟨-, e, he, hsub⟩ := mem_pseudomanifoldBoundary_iff.mp hρ
    have hle2 := (Finset.card_le_card hsub).trans (isRidge_iff.mp
      (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp (isBoundaryRidge_iff.mp he)).1).2.le
    have hpos := Finset.card_pos.mpr
      (((R.vertexDelete p).pseudomanifoldBoundary 2).isRelLowerSet_faces hρ).1
    by_cases hc2 : ρ.card = 2
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc2
      rw [map_subtype_pair]
      exact (PreAbstractSimplicialComplex.oneSkeleton_adj.mp
        ((hR.isBoundaryEdge_vertexDelete_iff p).mp (oneSkeleton_pseudomanifoldBoundary_adj_iff.mp
          (PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huv, hρ⟩)))).2
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (by omega : ρ.card = 1)
      obtain ⟨_, hv⟩ := mem_vertices_pseudomanifoldBoundary_iff.mp (mem_vertices.mpr hρ)
      simpa [Finset.map_singleton] using mem_vertices.mp
        (mem_vertices_of_oneSkeleton_adj ((hR.isBoundaryEdge_vertexDelete_iff p).mp hv).symm)

/-- Deleting any vertex from a closed surface triangulation produces a once-punctured surface
triangulation. -/
theorem IsClosedSurfaceTriangulation.isOncePuncturedSurfaceTriangulation_vertexDelete
    (hR : R.IsClosedSurfaceTriangulation) (p : ι) :
    (R.vertexDelete p).IsOncePuncturedSurfaceTriangulation := by
  classical
  have hsurf := hR.isSurfaceTriangulation; have _ : Finite ι := hsurf.finite
  have hcyc_p : (R.vertexLink p).IsLinkCycle := isInteriorVertex_iff.mp (hR.isInteriorVertex p)
  have hconn : (R.vertexDelete p).oneSkeleton.Connected := by
    obtain ⟨u₀, hu₀⟩ := vertices_nonempty_iff.mpr (isLinkCycle_iff.mp hcyc_p).2.2.1
    have _ : Nonempty {v : ι // v ≠ p} :=
      ⟨⟨u₀, (oneSkeleton_adj.mp (mem_vertices_vertexLink_iff.mp hu₀)).1.symm⟩⟩
    have hdetour : ∀ {a b : ι}, R.oneSkeleton.Adj p a → R.oneSkeleton.Adj p b →
        ∀ (ha : a ≠ p) (hb : b ≠ p),
        (R.vertexDelete p).oneSkeleton.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := fun {a b} hpa hpb ha hb ↦ by
      obtain ⟨w⟩ := (isLinkCycle_iff.mp hcyc_p).2.2.2.1 a (mem_vertices_vertexLink_iff.mpr hpa)
        b (mem_vertices_vertexLink_iff.mpr hpb)
      suffices ∀ {x y : ι} (q : (R.vertexLink p).oneSkeleton.Walk x y) (hx : x ≠ p) (hy : y ≠ p),
          (R.vertexDelete p).oneSkeleton.Reachable ⟨x, hx⟩ ⟨y, hy⟩ from this w ha hb
      intro _ _ q; induction q with
      | nil => exact fun _ _ ↦ .refl _
      | @cons _ _ _ hxy _ ih =>
        intro hx hy; obtain ⟨hxy_ne, _, hpy, htri⟩ := oneSkeleton_vertexLink_adj_iff.mp hxy
        exact (oneSkeleton_vertexDelete_adj_iff.mpr (oneSkeleton_adj.mpr
          ⟨hxy_ne, (R.isRelLowerSet_faces htri).2 (by simp) (by simp)⟩)).reachable.trans
          (ih hpy.symm hy)
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨w⟩ := hsurf.oneSkeleton_connected.preconnected u.1 v.1
    suffices ∀ {a b : ι} (q : R.oneSkeleton.Walk a b) (hb : b ≠ p),
        (∀ ha : a ≠ p, (R.vertexDelete p).oneSkeleton.Reachable ⟨a, ha⟩ ⟨b, hb⟩) ∧
        (a = p → ∀ c, R.oneSkeleton.Adj p c → ∀ hc : c ≠ p,
          (R.vertexDelete p).oneSkeleton.Reachable ⟨c, hc⟩ ⟨b, hb⟩) from (this w v.2).1 u.2
    intro _ _ q; induction q with
    | nil => exact fun hb ↦ ⟨fun _ ↦ .refl _, fun h _ _ _ ↦ (hb h).elim⟩
    | @cons a x b hax _ ih =>
      intro hb; obtain ⟨ih1, ih2⟩ := ih hb
      refine ⟨fun ha ↦ ?_, fun hap c hpc hc ↦ ?_⟩
      · by_cases hxp : x = p
        · exact ih2 hxp a (hxp ▸ hax.symm) ha
        · exact (oneSkeleton_vertexDelete_adj_iff.mpr hax).reachable.trans (ih1 hxp)
      · subst hap; have hxp := (oneSkeleton_adj.mp hax).1.symm
        exact (hdetour hpc hax hc hxp).trans (ih1 hxp)
  have hlinks : ∀ v : {x : ι // x ≠ p}, ((R.vertexDelete p).vertexLink v).IsLinkCycle ∨
      ((R.vertexDelete p).vertexLink v).IsLinkPath := fun v ↦ by
    have hcyc_v : (R.vertexLink v.1).IsLinkCycle :=
      isInteriorVertex_iff.mp (hR.isInteriorVertex v.1)
    have hmap_v : ∀ ρ : Finset {x : ι // x ≠ p}, ρ ∈ (R.vertexDelete p).vertexLink v ↔
        ρ.map (Function.Embedding.subtype _) ∈ R.vertexLink v.1 := fun ρ ↦ by
      rw [mem_vertexLink_iff, mem_vertexLink_iff, mem_vertexDelete_iff, Finset.map_nonempty,
        show (insert v ρ).map (Function.Embedding.subtype _) =
          insert v.1 (ρ.map (Function.Embedding.subtype _)) by ext x; simp,
        show v.1 ∉ ρ.map (Function.Embedding.subtype _) ↔ v ∉ ρ by simp [v.2]]
    by_cases hpv : R.oneSkeleton.Adj p v.1
    · exact Or.inr (isLinkPath_deleteVertex_of_isLinkCycle hcyc_v
        (mem_vertices_vertexLink_iff.mpr hpv.symm) hmap_v)
    · refine Or.inl ((isLinkCycle_of_emb (Function.Embedding.subtype _) fun τ ↦ ?_).mp hcyc_v)
      refine ⟨fun hτ ↦ ?_, fun ⟨ρ, hρ, hEq⟩ ↦ hEq ▸ (hmap_v ρ).mp hρ⟩
      obtain ⟨ρ, hρeq⟩ := exists_subtype_map (P := (· ≠ p)) (τ := τ) fun x hx hxp ↦
        hpv (oneSkeleton_adj.mpr ⟨v.2.symm, (R.isRelLowerSet_faces (mem_vertexLink_iff.mp hτ).2.2).2
          (by simp [Finset.insert_subset_iff, hxp ▸ hx]) (by simp)⟩)
      exact ⟨ρ, (hmap_v ρ).mpr (hρeq ▸ hτ), hρeq⟩
  exact isOncePuncturedSurfaceTriangulation_iff.mpr
    ⟨isSurfaceTriangulation_iff.mpr ⟨inferInstance, hconn, hlinks⟩,
      (isLinkCycle_of_emb (Function.Embedding.subtype _)
        (vertexDelete_pseudomanifoldBoundary_iff hR p)).mp hcyc_p⟩

private noncomputable def optionSubtypeNeEquiv (p : ι) : Option {v : ι // v ≠ p} ≃ ι where
  toFun x := Option.elim x p Subtype.val
  invFun y := @dite _ (y = p) (Classical.dec _) (fun _ ↦ none) (fun h ↦ some ⟨y, h⟩)
  left_inv x := by cases x with | none => simp | some v => simp [v.2]
  right_inv y := by by_cases h : y = p <;> simp [h]

/-- Restoring the patch after deleting a vertex `p` from a closed surface triangulation recovers
`R` up to simplicial equivalence. -/
noncomputable def patchConeVertexDeleteEquiv (hR : R.IsClosedSurfaceTriangulation) (p : ι) :
    (R.vertexDelete p).patchCone.toPreAbstractSimplicialComplex.SimplicialEquiv
      R.toPreAbstractSimplicialComplex where
  toEquiv := optionSubtypeNeEquiv p
  map_mem_iff' τ := by
    classical
    change τ.map (optionSubtypeNeEquiv p).toEmbedding ∈ R ↔ τ ∈ (R.vertexDelete p).patchCone
    have hKsurf := (hR.isOncePuncturedSurfaceTriangulation_vertexDelete p).isSurfaceTriangulation
    by_cases hnone : (none : Option {v : ι // v ≠ p}) ∈ τ
    · by_cases h0 : (τ.erase none).Nonempty
      · obtain ⟨σ, hσeq⟩ := exists_some_map (Finset.notMem_erase none τ)
        have hτeq : τ = insert none (σ.map Function.Embedding.some) := by
          rw [hσeq, Finset.insert_erase hnone]
        have hlink : insert p (σ.map (Function.Embedding.subtype _)) ∈ R ↔
            σ.map (Function.Embedding.subtype _) ∈ R.vertexLink p :=
          ⟨fun h ↦ mem_vertexLink_iff.mpr
              ⟨Finset.map_nonempty.mpr (Finset.map_nonempty.mp (hσeq.symm ▸ h0)),
                by simp only [Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
                   exact fun v _ ↦ v.2, h⟩,
            fun h ↦ (mem_vertexLink_iff.mp h).2.2⟩
        rw [show τ.map (optionSubtypeNeEquiv p).toEmbedding =
            insert p (σ.map (Function.Embedding.subtype _)) by
            rw [hτeq, Finset.map_insert, Finset.map_map]; congr 1,
          hlink, vertexDelete_pseudomanifoldBoundary_iff hR p, hτeq,
          insert_none_mem_patchCone_iff hKsurf (hσeq.symm ▸ h0) (by simp)]
        exact ⟨fun ⟨ρ, hρ, hEq⟩ ↦ ⟨ρ, hρ, congrArg (·.map Function.Embedding.some)
            (Finset.map_injective (Function.Embedding.subtype _) hEq)⟩,
          fun ⟨ρ, hρ, hEq⟩ ↦ ⟨ρ, hρ, congrArg (·.map (Function.Embedding.subtype _))
            (Finset.map_injective Function.Embedding.some hEq)⟩⟩
      · rw [show τ = {none} by
          rw [← Finset.insert_erase hnone, Finset.not_nonempty_iff_eq_empty.mp h0]; rfl,
          Finset.map_singleton]
        exact ⟨fun _ ↦ (R.vertexDelete p).patchCone.singleton_mem none, fun _ ↦ R.singleton_mem p⟩
    · obtain ⟨σ, hσeq⟩ := exists_some_map hnone
      rw [show τ.map (optionSubtypeNeEquiv p).toEmbedding =
        σ.map (Function.Embedding.subtype _) by rw [← hσeq, Finset.map_map]; congr 1,
        ← hσeq, map_some_mem_patchCone_iff, mem_vertexDelete_iff]

@[simp]
theorem patchConeVertexDeleteEquiv_apply_none (hR : R.IsClosedSurfaceTriangulation) (p : ι) :
    patchConeVertexDeleteEquiv hR p none = p := by rfl

@[simp]
theorem patchConeVertexDeleteEquiv_apply_some (hR : R.IsClosedSurfaceTriangulation) (p : ι)
    (v : {x : ι // x ≠ p}) : patchConeVertexDeleteEquiv hR p (some v) = v.1 := by rfl

/-- Deleting a vertex from a closed surface triangulation decreases its Euler characteristic by
`1`: $\chi(R - p) = \chi(R) - 1$. -/
theorem IsClosedSurfaceTriangulation.eulerChar_vertexDelete
    (hR : R.IsClosedSurfaceTriangulation) (p : ι) :
    (R.vertexDelete p).eulerChar = R.eulerChar - 1 := by
  have heq := eulerChar_eq_of_simplicialEquiv (patchConeVertexDeleteEquiv hR p)
  have hcone := (hR.isOncePuncturedSurfaceTriangulation_vertexDelete p).eulerChar_patchCone; omega

/-- Deleting a vertex from a closed surface triangulation preserves and reflects combinatorial
orientability. -/
theorem IsClosedSurfaceTriangulation.isCombinatoriallyOrientable_vertexDelete_iff
    (hR : R.IsClosedSurfaceTriangulation) (p : ι) :
    (R.vertexDelete p).IsCombinatoriallyOrientable ↔ R.IsCombinatoriallyOrientable :=
  (hR.isOncePuncturedSurfaceTriangulation_vertexDelete p).isCombinatoriallyOrientable_patchCone_iff
    |>.symm.trans (isCombinatoriallyOrientable_iff_of_simplicialEquiv
      (patchConeVertexDeleteEquiv hR p).symm)

/-- Deleting any vertex from a real projective plane triangulation yields a Möbius band
triangulation. -/
theorem IsProjectivePlaneTriangulation.isMobiusBandTriangulation_vertexDelete
    (hR : R.IsProjectivePlaneTriangulation) (p : ι) :
    (R.vertexDelete p).IsMobiusBandTriangulation := by
  obtain ⟨hc, hno, hχ⟩ := isProjectivePlaneTriangulation_iff.mp hR
  exact isMobiusBandTriangulation_iff.mpr ⟨hc.isOncePuncturedSurfaceTriangulation_vertexDelete p,
    mt (hc.isCombinatoriallyOrientable_vertexDelete_iff p).mp hno,
    by rw [hc.eulerChar_vertexDelete p, hχ]; rfl⟩

/-- Deleting any vertex from a sphere triangulation yields a disk triangulation. -/
theorem IsSphereTriangulation.isDiskTriangulation_vertexDelete
    (hR : R.IsSphereTriangulation) (p : ι) : (R.vertexDelete p).IsDiskTriangulation := by
  obtain ⟨hc, ho, hχ⟩ := isSphereTriangulation_iff.mp hR
  exact isDiskTriangulation_iff.mpr ⟨hc.isOncePuncturedSurfaceTriangulation_vertexDelete p,
    (hc.isCombinatoriallyOrientable_vertexDelete_iff p).mpr ho,
    by rw [hc.eulerChar_vertexDelete p, hχ]; rfl⟩

end VertexDelete

/-! ### 4. Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive and negative witnesses for `patchCone` on `Fin 3`: `diskSingleTriangle.patchCone` is a
closed surface triangulation while `(⊥ : AbstractSimplicialComplex (Fin 3)).patchCone` is not. -/
theorem exists_patchCone_isClosedSurfaceTriangulation_and_not :
    (∃ K : AbstractSimplicialComplex (Fin 3), K.patchCone.IsClosedSurfaceTriangulation) ∧
      (∃ K : AbstractSimplicialComplex (Fin 3), ¬ K.patchCone.IsClosedSurfaceTriangulation) := by
  refine ⟨⟨diskSingleTriangle, (isDiskTriangulation_iff.mp
      isDiskTriangulation_diskSingleTriangle).1.isClosedSurfaceTriangulation_patchCone⟩,
    ⟨⊥, fun h ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := vertices_nonempty_iff.mpr
    (isLinkCycle_iff.mp (isInteriorVertex_iff.mp (h.isInteriorVertex none))).2.2.1
  have hadj := mem_vertices_vertexLink_iff.mp hx
  cases x with
  | none => exact hadj.ne rfl
  | some u =>
    rcases oneSkeleton_patchCone_adj_none_some.mp hadj with hbv | ⟨v, hbe⟩
    · exact (isLinkPath_iff.mp (isBoundaryVertex_iff.mp hbv)).2.2.1
        (by rw [vertexLink_eq_link]; exact link_bot_singleton u)
    · obtain ⟨huv, hmem⟩ := oneSkeleton_adj.mp (isBoundaryEdge_iff.mp hbe).1
      obtain ⟨z, hz⟩ : ∃ z, ({u, v} : Finset (Fin 3)) = {z} := by simpa using hmem
      have hc := congrArg Finset.card hz; simp [Finset.card_pair huv] at hc

/-- Positive and negative witnesses for `vertexDelete` on `Fin 4`: `sphereTetrahedron.vertexDelete
0` is a once-punctured surface triangulation while `⊥.vertexDelete 0` is not. -/
theorem exists_vertexDelete_isOncePuncturedSurfaceTriangulation_and_not :
    (∃ R : AbstractSimplicialComplex (Fin 4),
        (R.vertexDelete 0).IsOncePuncturedSurfaceTriangulation) ∧
      (∃ R : AbstractSimplicialComplex (Fin 4),
        ¬ (R.vertexDelete 0).IsOncePuncturedSurfaceTriangulation) := by
  refine ⟨⟨sphereTetrahedron, (isSphereTriangulation_iff.mp
      isSphereTriangulation_sphereTetrahedron).1.isOncePuncturedSurfaceTriangulation_vertexDelete
        0⟩, ⟨⊥, fun h ↦ ?_⟩⟩
  obtain ⟨w⟩ := h.isSurfaceTriangulation.oneSkeleton_connected.preconnected
    ⟨1, by decide⟩ ⟨2, by decide⟩
  cases w with
  | @cons _ y _ hadj _ =>
    obtain ⟨hne, hmem⟩ := oneSkeleton_adj.mp (oneSkeleton_vertexDelete_adj_iff.mp hadj)
    obtain ⟨z, hz⟩ : ∃ z, ({(1 : Fin 4), y.1} : Finset (Fin 4)) = {z} := by simpa using hmem
    have hc := congrArg Finset.card hz; simp [Finset.card_pair hne] at hc

end Witnesses

end AbstractSimplicialComplex
