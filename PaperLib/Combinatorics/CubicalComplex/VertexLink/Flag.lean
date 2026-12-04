module

public import PaperLib.Combinatorics.CubicalComplex.VertexLink.Basic

/-!
# Product-Link Joins, Gromov Flag Permanence, Roller–Chepoi Completion, and Witnesses

This module establishes the product-link simplicial join identity, permanence of Gromov's flag-link
condition under intersections and Cartesian products, two-skeleton rigidity under `HasFlagLinks`,
the Roller–Chepoi median cube-completion theorem over arbitrary coordinate index types `ι`, and
concrete `Fin 3` separating witnesses.

## Main declarations

- `CubicalComplex.vertexLink_prod`, `CubicalComplex.HasFlagLinks.inf`,
  `CubicalComplex.HasFlagLinks.prod`, `CubicalComplex.skeleton_two_eq_iff_of_hasFlagLinks`:
  product-link simplicial join identity, flag-link permanence, and two-skeleton rigidity.
- `Subcube.IsMedianClosed.hasFlagLinks_ofVerts`: Roller–Chepoi median cube-completion theorem.
- `CubicalComplex.puncturedThreeCubeVerts`, `CubicalComplex.threeStarVerts`: concrete `Fin 3`
  hollow-cube, punctured-cube, and `3`-star separation witnesses.
-/

@[expose] public section

namespace CubicalComplex

section ProductLinksFlagPermanenceRigidity
variable {ι κ : Type*}

private theorem isFlag_bot_precomplex {α : Type*} :
    (⊥ : PreAbstractSimplicialComplex α).IsFlag := by
  rw [PreAbstractSimplicialComplex.isFlag_iff]
  intro σ hσ hsub
  obtain ⟨v, hv⟩ := hσ
  exact @hsub {v} (Finset.singleton_nonempty v)
    (Finset.singleton_subset_iff.mpr hv) (by rw [Finset.card_singleton]; decide)

private lemma ofVertexFinset_sumElim_eq_sumEquivProd_symm
    (x : ι → Bool) (y : κ → Bool) (ω : Finset (ι ⊕ κ)) :
    Subcube.ofVertexFinset (Sum.elim x y) ω =
      Subcube.sumEquivProd.symm
        (Subcube.ofVertexFinset x ω.toLeft, Subcube.ofVertexFinset y ω.toRight) := by
  ext s
  cases s with
  | inl i =>
    by_cases hi : i ∈ ω.toLeft
    · have hiω : Sum.inl i ∈ ω := Finset.mem_toLeft.mp hi
      simp [hi, hiω]
    · have hiω : Sum.inl i ∉ ω := fun h ↦ hi (Finset.mem_toLeft.mpr h)
      simp [hi, hiω]
  | inr j =>
    by_cases hj : j ∈ ω.toRight
    · have hjω : Sum.inr j ∈ ω := Finset.mem_toRight.mp hj
      simp [hj, hjω]
    · have hjω : Sum.inr j ∉ ω := fun h ↦ hj (Finset.mem_toRight.mpr h)
      simp [hj, hjω]

/-- Product-link join identity: for `x ∈ K.vertexSet` and `y ∈ L.vertexSet`, the vertex link of
`K.prod L` at `Sum.elim x y` equals the simplicial join `(K.vertexLink x).join (L.vertexLink y)`. -/
theorem vertexLink_prod {K : CubicalComplex ι} {L : CubicalComplex κ}
    {x : ι → Bool} {y : κ → Bool} (hx : x ∈ K.vertexSet) (hy : y ∈ L.vertexSet) :
    (K.prod L).vertexLink (Sum.elim x y) = (K.vertexLink x).join (L.vertexLink y) := by
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_vertexLink_iff, PreAbstractSimplicialComplex.mem_join_iff,
    ofVertexFinset_sumElim_eq_sumEquivProd_symm, sumEquivProd_symm_mem_prod_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · by_cases hl : ω.toLeft = ∅
    · simp [hl, K.mem_vertexSet_iff.mp hx]
    · simp [hl, Finset.nonempty_iff_ne_empty.mpr hl]
  · by_cases hr : ω.toRight = ∅
    · simp [hr, L.mem_vertexSet_iff.mp hy]
    · simp [hr, Finset.nonempty_iff_ne_empty.mpr hr]

/-- The empty cubical complex `⊥` satisfies Gromov's flag-link condition. -/
instance hasFlagLinks_bot : (⊥ : CubicalComplex ι).HasFlagLinks :=
  ⟨fun x ↦ by rw [vertexLink_bot]; exact isFlag_bot_precomplex⟩

/-- The full finite-dimensional cubical complex `⊤` satisfies Gromov's flag-link condition. -/
instance hasFlagLinks_top : (⊤ : CubicalComplex ι).HasFlagLinks :=
  ⟨fun x ↦ by
    rw [vertexLink_top, PreAbstractSimplicialComplex.isFlag_iff]
    exact fun _ hσ _ ↦ hσ⟩

/-- Every principal closed cube `cube c hc` satisfies Gromov's flag-link condition. -/
theorem hasFlagLinks_cube (c : Subcube ι) (hc : c.IsFiniteDim) :
    (cube c hc).HasFlagLinks := by
  rw [hasFlagLinks_iff_forall_mem_vertexSet]
  intro x hx
  rw [vertexSet_cube] at hx
  rw [PreAbstractSimplicialComplex.isFlag_iff]
  intro σ hσ hsub
  rw [mem_vertexLink_iff, mem_cube_iff, ← Subcube.ofVertexFinset_mem_verts_freeFinset hx hc,
    Subcube.ofVertexFinset_le_ofVertexFinset_iff]
  refine ⟨hσ, fun i hi ↦ ?_⟩
  have hsing : ({i} : Finset ι) ∈ (cube c hc).vertexLink x :=
    hsub (Finset.singleton_nonempty i) (Finset.singleton_subset_iff.mpr hi) (by simp)
  rw [mem_vertexLink_iff, mem_cube_iff, ← Subcube.ofVertexFinset_mem_verts_freeFinset hx hc,
    Subcube.ofVertexFinset_le_ofVertexFinset_iff, Finset.singleton_subset_iff] at hsing
  exact hsing.2

/-- Binary intersection of cubical complexes preserves `HasFlagLinks`. -/
theorem HasFlagLinks.inf {K K' : CubicalComplex ι} (hK : K.HasFlagLinks) (hK' : K'.HasFlagLinks) :
    (K ⊓ K').HasFlagLinks := by
  refine ⟨fun x ↦ ?_⟩
  rw [vertexLink_inf, PreAbstractSimplicialComplex.isFlag_iff]
  intro σ hσ hsub
  exact ⟨PreAbstractSimplicialComplex.isFlag_iff.mp (hK.isFlag_vertexLink x) hσ
      fun τ hτne hτσ hcard ↦ (hsub hτne hτσ hcard).1,
    PreAbstractSimplicialComplex.isFlag_iff.mp (hK'.isFlag_vertexLink x) hσ
      fun τ hτne hτσ hcard ↦ (hsub hτne hτσ hcard).2⟩

private theorem isFlag_join {α β : Type*}
    {A : PreAbstractSimplicialComplex α} {B : PreAbstractSimplicialComplex β}
    (hA : A.IsFlag) (hB : B.IsFlag) : (A.join B).IsFlag := by
  rw [PreAbstractSimplicialComplex.isFlag_iff] at hA hB ⊢
  intro ω hω hsub
  rw [PreAbstractSimplicialComplex.mem_join_iff]
  refine ⟨hω, ?_, ?_⟩
  · by_cases hl : ω.toLeft = ∅
    · exact Or.inl hl
    · refine Or.inr (hA (Finset.nonempty_iff_ne_empty.mpr hl) fun τ hτne hτω hτcard ↦ ?_)
      let τ' : Finset (α ⊕ β) := τ.map Function.Embedding.inl
      have hτ'_ne : τ'.Nonempty := hτne.map
      have hτ'_sub : τ' ⊆ ω := by
        intro s hs
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hs
        exact Finset.mem_toLeft.mp (hτω ha)
      have hτ'_card : τ'.card ≤ 2 := by simpa [τ'] using hτcard
      have hmem := (PreAbstractSimplicialComplex.mem_join_iff.mp (hsub hτ'_ne hτ'_sub hτ'_card)).2.1
      have hleft : τ'.toLeft = τ := by
        ext a
        simp [τ']
      rw [hleft] at hmem
      exact hmem.resolve_left hτne.ne_empty
  · by_cases hr : ω.toRight = ∅
    · exact Or.inl hr
    · refine Or.inr (hB (Finset.nonempty_iff_ne_empty.mpr hr) fun τ hτne hτω hτcard ↦ ?_)
      let τ' : Finset (α ⊕ β) := τ.map Function.Embedding.inr
      have hτ'_ne : τ'.Nonempty := hτne.map
      have hτ'_sub : τ' ⊆ ω := by
        intro s hs
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hs
        exact Finset.mem_toRight.mp (hτω hb)
      have hτ'_card : τ'.card ≤ 2 := by simpa [τ'] using hτcard
      have hmem := (PreAbstractSimplicialComplex.mem_join_iff.mp (hsub hτ'_ne hτ'_sub hτ'_card)).2.2
      have hright : τ'.toRight = τ := by
        ext b
        simp [τ']
      rw [hright] at hmem
      exact hmem.resolve_left hτne.ne_empty

/-- Cartesian product of cubical complexes preserves `HasFlagLinks`. -/
theorem HasFlagLinks.prod {K : CubicalComplex ι} {L : CubicalComplex κ}
    (hK : K.HasFlagLinks) (hL : L.HasFlagLinks) : (K.prod L).HasFlagLinks := by
  rw [hasFlagLinks_iff_forall_mem_vertexSet]
  intro z hz
  have hsum : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    ext s
    cases s <;> rfl
  have hmem : Subcube.vertex (z ∘ Sum.inl) ∈ K ∧ Subcube.vertex (z ∘ Sum.inr) ∈ L := by
    have hv : Subcube.sumEquivProd (Subcube.vertex z) =
        (Subcube.vertex (z ∘ Sum.inl), Subcube.vertex (z ∘ Sum.inr)) := by
      ext <;> rfl
    have hzK := (K.prod L).mem_vertexSet_iff.mp hz
    rwa [mem_prod_iff, hv] at hzK
  rw [hsum, vertexLink_prod (K.mem_vertexSet_iff.mpr hmem.1) (L.mem_vertexSet_iff.mpr hmem.2)]
  exact isFlag_join (hK.isFlag_vertexLink _) (hL.isFlag_vertexLink _)

private lemma le_of_skeleton_two_le_of_hasFlagLinks {K K' : CubicalComplex ι} [K'.HasFlagLinks]
    (hsk : K.skeleton 2 ≤ K'.skeleton 2) : K ≤ K' := by
  intro c hcK
  have hc_fin : c.IsFiniteDim := K.isFiniteDim_of_mem hcK
  let x : ι → Bool := c.lowerVertex
  have hx : x ∈ c.verts := c.lowerVertex_mem_verts
  let σ : Finset ι := hc_fin.freeFinset
  have hc_eq : Subcube.ofVertexFinset x σ = c :=
    Subcube.ofVertexFinset_mem_verts_freeFinset hx hc_fin
  by_cases hσ : σ.Nonempty
  · have hflag : σ ∈ K'.vertexLink x := by
      refine PreAbstractSimplicialComplex.isFlag_iff.mp
        (HasFlagLinks.isFlag_vertexLink (K := K') x) hσ fun τ hτne hτσ hτcard ↦ ?_
      have hτ_le : Subcube.ofVertexFinset x τ ≤ c :=
        hc_eq ▸ Subcube.ofVertexFinset_le_ofVertexFinset_iff.mpr hτσ
      have hτ_mem_sk : Subcube.ofVertexFinset x τ ∈ K.skeleton 2 := by
        rw [mem_skeleton_iff]
        exact ⟨K.mem_of_le hcK hτ_le, by rw [Subcube.dim_ofVertexFinset]; exact hτcard⟩
      exact ⟨hτne, (mem_skeleton_iff.mp (hsk hτ_mem_sk)).1⟩
    exact hc_eq ▸ (mem_vertexLink_iff.mp hflag).2
  · rw [Finset.not_nonempty_iff_eq_empty] at hσ
    have hdim0 : c.dim ≤ 2 := by
      rw [← hc_eq, hσ, Subcube.ofVertexFinset_empty, Subcube.dim_vertex]
      omega
    exact (mem_skeleton_iff.mp (hsk (mem_skeleton_iff.mpr ⟨hcK, hdim0⟩))).1

/-- Two-skeleton rigidity under Gromov's flag-link condition: two cubical complexes satisfying
`HasFlagLinks` coincide if and only if their `2`-skeleta coincide. -/
theorem skeleton_two_eq_iff_of_hasFlagLinks {K K' : CubicalComplex ι}
    [K.HasFlagLinks] [K'.HasFlagLinks] :
    K.skeleton 2 = K'.skeleton 2 ↔ K = K' :=
  ⟨fun h ↦ le_antisymm (le_of_skeleton_two_le_of_hasFlagLinks h.le)
    (le_of_skeleton_two_le_of_hasFlagLinks h.ge), fun h ↦ h ▸ rfl⟩

end ProductLinksFlagPermanenceRigidity

end CubicalComplex

namespace Subcube

/-- **Roller–Chepoi median cube-completion theorem**: for any median-closed subset
`M ⊆ {false, true} ^ ι` (over an arbitrary index set `ι` without finiteness assumptions), the
vertex-induced cubical complex `CubicalComplex.ofVerts M` satisfies Gromov's flag-link condition. -/
theorem IsMedianClosed.hasFlagLinks_ofVerts {ι : Type*} {M : Set (ι → Bool)}
    (hM : IsMedianClosed M) : (CubicalComplex.ofVerts M).HasFlagLinks := by
  classical
  refine ⟨fun x ↦ ?_⟩
  rw [PreAbstractSimplicialComplex.isFlag_iff]
  suffices h_ind : ∀ n : ℕ, ∀ σ : Finset ι, σ.card = n → σ.Nonempty →
      (∀ ⦃τ : Finset ι⦄, τ.Nonempty → τ ⊆ σ → τ.card ≤ 2 →
        τ ∈ (CubicalComplex.ofVerts M).vertexLink x) →
      σ ∈ (CubicalComplex.ofVerts M).vertexLink x by
    exact fun σ hσ hsub ↦ h_ind σ.card σ rfl hσ hsub
  intro n
  induction n with
  | zero =>
    intro σ hcard hσ
    exact (Nat.ne_of_gt (Finset.card_pos.mpr hσ) hcard).elim
  | succ k ih =>
    intro σ hcard hσ hsub
    by_cases hk2 : k + 1 ≤ 2
    · exact hsub hσ Finset.Subset.rfl (hcard ▸ hk2)
    · have h3 : 3 ≤ σ.card := by omega
      obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < σ.card)
      have hcard_er1 : (σ.erase i₁).card = k := by
        rw [Finset.card_erase_of_mem hi₁, hcard]
        omega
      obtain ⟨i₂, hi₂_er⟩ := Finset.card_pos.mp (by omega : 0 < (σ.erase i₁).card)
      have hi₂ : i₂ ∈ σ := Finset.mem_of_mem_erase hi₂_er
      have hne12 : i₂ ≠ i₁ := Finset.ne_of_mem_erase hi₂_er
      have hcard_er2 : ((σ.erase i₁).erase i₂).card = k - 1 := by
        rw [Finset.card_erase_of_mem hi₂_er, hcard_er1]
      obtain ⟨i₃, hi₃_er2⟩ := Finset.card_pos.mp (by omega : 0 < ((σ.erase i₁).erase i₂).card)
      have hi₃_er1 : i₃ ∈ σ.erase i₁ := Finset.mem_of_mem_erase hi₃_er2
      have hi₃ : i₃ ∈ σ := Finset.mem_of_mem_erase hi₃_er1
      have hne23 : i₃ ≠ i₂ := Finset.ne_of_mem_erase hi₃_er2
      have hne13 : i₃ ≠ i₁ := Finset.ne_of_mem_erase hi₃_er1
      have herase_mem : ∀ i ∈ σ, (ofVertexFinset x (σ.erase i)).verts ⊆ M := by
        intro i hi
        have her_card : (σ.erase i).card = k := by
          rw [Finset.card_erase_of_mem hi, hcard]
          omega
        have her_ne : (σ.erase i).Nonempty := Finset.card_pos.mp (by omega)
        have hmem := ih (σ.erase i) her_card her_ne fun τ hτne hτsub hτle ↦
          hsub hτne (hτsub.trans (Finset.erase_subset i σ)) hτle
        exact (CubicalComplex.mem_ofVerts_iff.mp (CubicalComplex.mem_vertexLink_iff.mp hmem).2).2
      rw [CubicalComplex.mem_vertexLink_iff, CubicalComplex.mem_ofVerts_iff]
      refine ⟨hσ, isFiniteDim_ofVertexFinset x σ, fun y hy ↦ ?_⟩
      let y₁ : ι → Bool := Function.update y i₁ (x i₁)
      let y₂ : ι → Bool := Function.update y i₂ (x i₂)
      let y₃ : ι → Bool := Function.update y i₃ (x i₃)
      have hupdate_mem : ∀ i ∈ σ, Function.update y i (x i) ∈ M := by
        intro i hi
        refine herase_mem i hi (mem_verts_ofVertexFinset_iff.mpr fun j hj ↦ ?_)
        by_cases hji : j = i
        · subst hji
          exact Function.update_self j (x j) y
        · rw [Function.update_of_ne hji]
          have hjσ : j ∉ σ := fun hj_in ↦ hj (Finset.mem_erase.mpr ⟨hji, hj_in⟩)
          exact mem_verts_ofVertexFinset_iff.mp hy j hjσ
      have hy_med : y = median y₁ y₂ y₃ := by
        ext j
        by_cases hj1 : j = i₁
        · subst hj1
          have hy2 : y₂ j = y j := Function.update_of_ne hne12.symm _ _
          have hy3 : y₃ j = y j := Function.update_of_ne hne13.symm _ _
          rw [median_apply, hy2, hy3, Bool.median3_self_right]
        · by_cases hj2 : j = i₂
          · subst hj2
            have hy1 : y₁ j = y j := Function.update_of_ne hj1 _ _
            have hy3 : y₃ j = y j := Function.update_of_ne hne23.symm _ _
            rw [median_apply, hy1, hy3, Bool.median3_self_mid]
          · have hy1 : y₁ j = y j := Function.update_of_ne hj1 _ _
            have hy2 : y₂ j = y j := Function.update_of_ne hj2 _ _
            rw [median_apply, hy1, hy2, Bool.median3_self_left]
      rw [hy_med]
      exact hM (hupdate_mem i₁ hi₁) (hupdate_mem i₂ hi₂) (hupdate_mem i₃ hi₃)

end Subcube

namespace CubicalComplex

section Witnesses

/-- On `Fin 3`, the hollow `3`-cube `cubeBoundary ⊤ _` and the solid `3`-cube `cube ⊤ _` have
identical `2`-skeleta. -/
theorem skeleton_two_cubeBoundary_top_fin_three :
    (cubeBoundary (⊤ : Subcube (Fin 3)) (Subcube.isFiniteDim_of_finite ⊤)).skeleton 2 =
      (cube (⊤ : Subcube (Fin 3)) (Subcube.isFiniteDim_of_finite ⊤)).skeleton 2 := by
  have hdim : (⊤ : Subcube (Fin 3)).dim = 2 + 1 := by simp [Subcube.dim_top]
  rw [cubeBoundary_eq_skeleton_cube _ hdim, skeleton_idem]

/-- On `Fin 3`, the hollow `3`-cube `cubeBoundary ⊤ _` is distinct from the solid `3`-cube
`cube ⊤ _`. -/
theorem cubeBoundary_top_ne_cube_top_fin_three :
    cubeBoundary (⊤ : Subcube (Fin 3)) (Subcube.isFiniteDim_of_finite ⊤) ≠
      cube (⊤ : Subcube (Fin 3)) (Subcube.isFiniteDim_of_finite ⊤) :=
  (cubeBoundary_lt_cube ⊤ (Subcube.isFiniteDim_of_finite ⊤)).ne

/-- On `Fin 3`, the hollow `3`-cube `cubeBoundary ⊤ _` fails Gromov's flag-link condition (showing
that `HasFlagLinks` cannot be omitted in `skeleton_two_eq_iff_of_hasFlagLinks`). -/
theorem not_hasFlagLinks_cubeBoundary_top_fin_three :
    ¬ (cubeBoundary (⊤ : Subcube (Fin 3)) (Subcube.isFiniteDim_of_finite ⊤)).HasFlagLinks := by
  intro hflag
  have hcube : (cube (⊤ : Subcube (Fin 3)) (Subcube.isFiniteDim_of_finite ⊤)).HasFlagLinks :=
    hasFlagLinks_cube ⊤ (Subcube.isFiniteDim_of_finite ⊤)
  exact cubeBoundary_top_ne_cube_top_fin_three
    ((@skeleton_two_eq_iff_of_hasFlagLinks (Fin 3) _ _ hflag hcube).mp
      skeleton_two_cubeBoundary_top_fin_three)

/-- The `7`-element punctured `3`-cube vertex set `{false, true} ^ 3 \ {(true, true, true)}`. -/
def puncturedThreeCubeVerts : Set (Fin 3 → Bool) :=
  {x | x ≠ fun _ ↦ true}

/-- Definitional expansion of `CubicalComplex.puncturedThreeCubeVerts`. -/
lemma puncturedThreeCubeVerts_def :
    puncturedThreeCubeVerts = {x : Fin 3 → Bool | x ≠ fun _ ↦ true} := rfl

/-- Membership characterization for `CubicalComplex.puncturedThreeCubeVerts`. -/
@[simp, grind =] theorem mem_puncturedThreeCubeVerts_iff {x : Fin 3 → Bool} :
    x ∈ puncturedThreeCubeVerts ↔ x ≠ fun _ ↦ true := Iff.rfl

/-- The punctured `3`-cube vertex set `puncturedThreeCubeVerts` is not median-closed. -/
theorem not_isMedianClosed_puncturedThreeCubeVerts :
    ¬ Subcube.IsMedianClosed puncturedThreeCubeVerts := by
  intro hmed
  let u₁ : Fin 3 → Bool := ![true, true, false]
  let u₂ : Fin 3 → Bool := ![true, false, true]
  let u₃ : Fin 3 → Bool := ![false, true, true]
  have hu₁ : u₁ ∈ puncturedThreeCubeVerts := by
    rw [mem_puncturedThreeCubeVerts_iff]
    intro h
    have h2 := congrArg (fun f ↦ f 2) h
    simp [u₁] at h2
  have hu₂ : u₂ ∈ puncturedThreeCubeVerts := by
    rw [mem_puncturedThreeCubeVerts_iff]
    intro h
    have h1 := congrArg (fun f ↦ f 1) h
    simp [u₂] at h1
  have hu₃ : u₃ ∈ puncturedThreeCubeVerts := by
    rw [mem_puncturedThreeCubeVerts_iff]
    intro h
    have h0 := congrArg (fun f ↦ f 0) h
    simp [u₃] at h0
  have hmem := hmed hu₁ hu₂ hu₃
  rw [mem_puncturedThreeCubeVerts_iff] at hmem
  refine hmem (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- The vertex-induced cubical complex `ofVerts puncturedThreeCubeVerts` fails Gromov's flag-link
condition (demonstrating sharpness of `IsMedianClosed` in `IsMedianClosed.hasFlagLinks_ofVerts`). -/
theorem not_hasFlagLinks_ofVerts_puncturedThreeCubeVerts :
    ¬ (ofVerts puncturedThreeCubeVerts).HasFlagLinks := by
  intro hflag
  let x₀ : Fin 3 → Bool := fun _ ↦ false
  have hl := hflag.isFlag_vertexLink x₀
  rw [PreAbstractSimplicialComplex.isFlag_iff] at hl
  have huniv_mem :
      (Finset.univ : Finset (Fin 3)) ∈ (ofVerts puncturedThreeCubeVerts).vertexLink x₀ := by
    refine hl Finset.univ_nonempty fun τ hτne _ hτle ↦ ?_
    rw [mem_vertexLink_iff, mem_ofVerts_iff]
    refine ⟨hτne, Subcube.isFiniteDim_ofVertexFinset x₀ τ, fun y hy ↦ ?_⟩
    rw [mem_puncturedThreeCubeVerts_iff]
    intro hy_true
    have hsub_univ : (Finset.univ : Finset (Fin 3)) ⊆ τ := by
      intro i _
      by_contra hiτ
      have hyi := Subcube.mem_verts_ofVertexFinset_iff.mp hy i hiτ
      rw [hy_true] at hyi
      simp [x₀] at hyi
    have hcard3 : 3 ≤ τ.card := by
      have hc := Finset.card_le_card hsub_univ
      simpa using hc
    omega
  rw [mem_vertexLink_iff, mem_ofVerts_iff] at huniv_mem
  have htrue_in : (fun _ : Fin 3 ↦ true) ∈
      (Subcube.ofVertexFinset x₀ (Finset.univ : Finset (Fin 3))).verts := by
    rw [Subcube.mem_verts_ofVertexFinset_iff]
    intro i hi
    exact (hi (Finset.mem_univ i)).elim
  exact mem_puncturedThreeCubeVerts_iff.mp (huniv_mem.2.2 htrue_in) rfl

/-- The `4`-vertex star subset `{(0,0,0), (1,0,0), (0,1,0), (0,0,1)}` of `{false, true} ^ 3`,
consisting of all vertices with at most one `true` coordinate. -/
def threeStarVerts : Set (Fin 3 → Bool) :=
  {x | (Finset.univ.filter fun i : Fin 3 ↦ x i = true).card ≤ 1}

/-- Definitional expansion of `CubicalComplex.threeStarVerts`. -/
lemma threeStarVerts_def :
    threeStarVerts = {x : Fin 3 → Bool | (Finset.univ.filter fun i ↦ x i = true).card ≤ 1} := rfl

/-- Membership characterization for `CubicalComplex.threeStarVerts`. -/
@[simp, grind =] theorem mem_threeStarVerts_iff {x : Fin 3 → Bool} :
    x ∈ threeStarVerts ↔ (Finset.univ.filter fun i : Fin 3 ↦ x i = true).card ≤ 1 := Iff.rfl

/-- The `4`-vertex star subset `threeStarVerts` on `Fin 3` is median-closed. -/
theorem isMedianClosed_threeStarVerts : Subcube.IsMedianClosed threeStarVerts := by
  intro x y z hx hy hz
  rw [mem_threeStarVerts_iff] at hx hy hz ⊢
  by_contra hgt
  have h1lt : 1 < (Finset.univ.filter fun i : Fin 3 ↦ Subcube.median x y z i = true).card := by
    omega
  obtain ⟨i, j, hi, hj, hij⟩ := Finset.one_lt_card_iff.mp h1lt
  rw [Finset.mem_filter, Subcube.median_apply] at hi hj
  have hi_med : Bool.median3 (x i) (y i) (z i) = true := hi.2
  have hj_med : Bool.median3 (x j) (y j) (z j) = true := hj.2
  have hsum_ge : ∀ k : Fin 3, Bool.median3 (x k) (y k) (z k) = true →
      (if x k = true then 1 else 0) + (if y k = true then 1 else 0) +
        (if z k = true then 1 else 0) ≥ 2 := by
    intro k hk
    cases hxk : x k <;> cases hyk : y k <;> cases hzk : z k <;> simp_all
  have hcard_eq : ∀ u : Fin 3 → Bool,
      (Finset.univ.filter fun k : Fin 3 ↦ u k = true).card =
        ∑ k : Fin 3, if u k = true then 1 else 0 := by
    intro u
    rw [Finset.card_filter]
  have htot_le :
      (∑ k : Fin 3, if x k = true then 1 else 0) +
        (∑ k : Fin 3, if y k = true then 1 else 0) +
        (∑ k : Fin 3, if z k = true then 1 else 0) ≤ 3 := by
    rw [← hcard_eq x, ← hcard_eq y, ← hcard_eq z]
    omega
  have hpair :
      4 ≤ ∑ k ∈ ({i, j} : Finset (Fin 3)),
        ((if x k = true then 1 else 0) + (if y k = true then 1 else 0) +
          (if z k = true then 1 else 0)) := by
    rw [Finset.sum_pair hij]
    have hi2 := hsum_ge i hi_med
    have hj2 := hsum_ge j hj_med
    omega
  have hle_univ :
      ∑ k ∈ ({i, j} : Finset (Fin 3)),
        ((if x k = true then 1 else 0) + (if y k = true then 1 else 0) +
          (if z k = true then 1 else 0)) ≤
      ∑ k : Fin 3,
        ((if x k = true then 1 else 0) + (if y k = true then 1 else 0) +
          (if z k = true then 1 else 0)) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have huniv_split :
      ∑ k : Fin 3,
        ((if x k = true then 1 else 0) + (if y k = true then 1 else 0) +
          (if z k = true then 1 else 0)) =
      (∑ k : Fin 3, if x k = true then 1 else 0) +
        (∑ k : Fin 3, if y k = true then 1 else 0) +
        (∑ k : Fin 3, if z k = true then 1 else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  omega

/-- By Roller–Chepoi cube completion, the `3`-edge star complex `ofVerts threeStarVerts` on `Fin 3`
satisfies Gromov's flag-link condition. -/
theorem hasFlagLinks_ofVerts_threeStarVerts :
    (ofVerts threeStarVerts).HasFlagLinks :=
  isMedianClosed_threeStarVerts.hasFlagLinks_ofVerts

/-- Nontrivial positive witness on `Fin 3`: there exists a nonempty cubical complex satisfying
`HasFlagLinks` that is neither `⊥` nor `⊤`. -/
theorem exists_hasFlagLinks_fin_three :
    ∃ K : CubicalComplex (Fin 3), K ≠ ⊥ ∧ K ≠ ⊤ ∧ K.HasFlagLinks := by
  refine ⟨ofVerts threeStarVerts, ?_, ?_, hasFlagLinks_ofVerts_threeStarVerts⟩
  · intro hbot
    have h0 : (fun _ : Fin 3 ↦ false) ∈ (ofVerts threeStarVerts).vertexSet := by
      rw [vertexSet_ofVerts, mem_threeStarVerts_iff]
      decide
    rw [hbot, vertexSet_bot] at h0
    exact h0
  · intro htop
    have h1 : (fun _ : Fin 3 ↦ true) ∈ (ofVerts threeStarVerts).vertexSet := by
      rw [htop, vertexSet_top]
      exact Set.mem_univ _
    rw [vertexSet_ofVerts, mem_threeStarVerts_iff] at h1
    revert h1
    decide

/-- Nontrivial negative witness on `Fin 3`: there exists a nonempty cubical complex failing
`HasFlagLinks`. -/
theorem exists_not_hasFlagLinks_fin_three :
    ∃ K : CubicalComplex (Fin 3), K ≠ ⊥ ∧ ¬ K.HasFlagLinks := by
  refine ⟨ofVerts puncturedThreeCubeVerts, ?_, not_hasFlagLinks_ofVerts_puncturedThreeCubeVerts⟩
  intro hbot
  have h0 : (fun _ : Fin 3 ↦ false) ∈ (ofVerts puncturedThreeCubeVerts).vertexSet := by
    rw [vertexSet_ofVerts, mem_puncturedThreeCubeVerts_iff]
    intro h
    have hf := congrArg (fun f ↦ f 0) h
    simp at hf
  rw [hbot, vertexSet_bot] at h0
  exact h0

/-- Nontrivial positive witness on `Fin 3`: there exists a proper nonempty subset of
`{false, true} ^ 3` that is median-closed. -/
theorem exists_isMedianClosed_fin_three :
    ∃ M : Set (Fin 3 → Bool), M.Nonempty ∧ M ≠ Set.univ ∧ Subcube.IsMedianClosed M := by
  refine ⟨threeStarVerts, ⟨fun _ ↦ false, by rw [mem_threeStarVerts_iff]; decide⟩, ?_,
    isMedianClosed_threeStarVerts⟩
  intro huniv
  have h1 : (fun _ : Fin 3 ↦ true) ∈ threeStarVerts := huniv.symm ▸ Set.mem_univ _
  rw [mem_threeStarVerts_iff] at h1
  revert h1
  decide

/-- Nontrivial negative witness on `Fin 3`: there exists a nonempty subset of `{false, true} ^ 3`
that is not median-closed. -/
theorem exists_not_isMedianClosed_fin_three :
    ∃ M : Set (Fin 3 → Bool), M.Nonempty ∧ ¬ Subcube.IsMedianClosed M := by
  refine ⟨puncturedThreeCubeVerts, ⟨fun _ ↦ false, ?_⟩,
    not_isMedianClosed_puncturedThreeCubeVerts⟩
  rw [mem_puncturedThreeCubeVerts_iff]
  intro h
  have hf := congrArg (fun f ↦ f 0) h
  simp at hf

end Witnesses

end CubicalComplex
