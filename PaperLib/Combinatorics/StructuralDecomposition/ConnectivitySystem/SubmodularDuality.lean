module

public import PaperLib.Combinatorics.StructuralDecomposition.ConnectivitySystem.BranchPruning

/-!
# Submodular and Maximum-Submodular Tangle--Branch-Width Duality

Exactness for pre-decompositions under maximum-submodular and submodular symmetric connectivity
functions, general duality over downwards closed leaf-atom families, `tangleNumber = branchWidth`
for `2 ≤ |U|`, and sharpness/domain witnesses under standard Lean axioms:

1. **Exactness (`Connectivity`)**: `IsMaxSubmodular` (`_def`/`_iff`/`.apply`),
   `IsMaxSubmodular.exists_decomposition_of_isPreDecomposition`,
   `IsSubmodular.exists_decomposition_of_isPreDecomposition`, and
   `IsSubmodularConnectivity.exists_decomposition_of_isPreDecomposition`.
2. **General symmetric duality (`Connectivity`)**: `IsTangle.not_exists_decomposition_over`,
   `duality_over_of_exactness`, and `tangleNumber_eq_branchWidth_of_exactness`.
3. **Maximum-submodular and submodular duality (`Connectivity`)**: `duality_maxSubmodular`,
   `duality_maxSubmodular_of_nonempty`, `tangleNumber_eq_branchWidth_of_isMaxSubmodular`,
   `duality_submodular`, `duality_submodular_of_nonempty`, and
   `tangleNumber_eq_branchWidth_of_isSubmodular`.
4. **Sharpness and concrete witnesses (`Connectivity`)**:
   `tangleNumber_ne_branchWidth_of_card_le_one`, `duality_sharpness_witnesses`,
   `exists_maxSubmodular_tangleNumber_eq_branchWidth_fin_four`, and
   `exists_submodular_tangleNumber_eq_branchWidth`.
-/

public section

namespace Connectivity

open SimpleGraph

/-! ### 1. Maximum-Submodular Functions and Exactness Lemmas -/

section Exactness

variable {U I : Type*}

/-- A set function `κ : Finset U → ℝ` is *maximum-submodular* if
`max (κ (X ∩ Y)) (κ (X ∪ Y)) ≤ max (κ X) (κ Y)` for all subsets `X` and `Y`. -/
def IsMaxSubmodular [DecidableEq U] (κ : Finset U → ℝ) : Prop :=
  ∀ X Y : Finset U, max (κ (X ∩ Y)) (κ (X ∪ Y)) ≤ max (κ X) (κ Y)

/-- Definitional expansion of `Connectivity.IsMaxSubmodular`. -/
theorem isMaxSubmodular_def [DecidableEq U] (κ : Finset U → ℝ) :
    IsMaxSubmodular κ = ∀ X Y : Finset U, max (κ (X ∩ Y)) (κ (X ∪ Y)) ≤ max (κ X) (κ Y) :=
  propext Iff.rfl

/-- Characterization of `Connectivity.IsMaxSubmodular`. -/
@[simp, grind =]
theorem isMaxSubmodular_iff [DecidableEq U] {κ : Finset U → ℝ} :
    IsMaxSubmodular κ ↔ ∀ X Y : Finset U, max (κ (X ∩ Y)) (κ (X ∪ Y)) ≤ max (κ X) (κ Y) :=
  Iff.rfl

/-- Extract the maximum-submodular inequality at a pair `X`, `Y`. -/
theorem IsMaxSubmodular.apply [DecidableEq U] {κ : Finset U → ℝ} (hκ : IsMaxSubmodular κ)
    (X Y : Finset U) : max (κ (X ∩ Y)) (κ (X ∪ Y)) ≤ max (κ X) (κ Y) := hκ X Y

/-- **Maximum-submodular exactness**: every pre-decomposition `(T, γ)` for a symmetric
maximum-submodular function `κ` refines to a decomposition `(T, γ')` on `T` without increasing
width and shrinking every leaf atom. -/
theorem IsMaxSubmodular.exists_decomposition_of_isPreDecomposition [Fintype U] [DecidableEq U]
    {κ : Finset U → ℝ} (hsym : IsSymmetric κ) (hmax : IsMaxSubmodular κ)
    {T : SimpleGraph I} {γ : I → I → Finset U} (hP : IsPreDecomposition T γ) :
    ∃ γ' : I → I → Finset U,
      IsDecomposition T γ' ∧ decompWidth κ T γ' ≤ decompWidth κ T γ ∧
        ∀ ℓ : I, (T.neighborSet ℓ).ncard = 1 → leafAtom T γ' ℓ ⊆ leafAtom T γ ℓ := by
  let P : Finset U → Prop := fun X ↦ κ X ≤ decompWidth κ T γ
  have hcompl : ∀ X : Finset U, P X → P Xᶜ := fun X hX ↦ by
    dsimp only [P] at hX ⊢; rwa [hsym.map_compl X]
  have hsdiff : ∀ A B : Finset U, P A → P B → P (A \ B) := fun A B hA hB ↦ by
    dsimp only [P] at hA hB ⊢; rw [Finset.sdiff_eq_inter_compl]
    exact (le_max_left _ _).trans
      ((hmax.apply A Bᶜ).trans (max_le hA (by rwa [hsym.map_compl B])))
  obtain ⟨γ', hD', hP', hleaf'⟩ := hP.exists_decomposition_of_closed_sdiff P hcompl hsdiff
    fun _ _ huv ↦ apply_le_decompWidth_of_isTernaryTree hP.isTernaryTree huv
  exact ⟨γ', hD', (decompWidth_le_iff_of_isTernaryTree hP.isTernaryTree).mpr hP', hleaf'⟩

private def replaceEdge {U I : Type*} [Fintype U] [DecidableEq U] [DecidableEq I]
    (g : I → I → Finset U) (u v : I) (S : Finset U) : I → I → Finset U :=
  fun x y ↦ if x = u ∧ y = v then S else if x = v ∧ y = u then Sᶜ else g x y

private lemma isPreDecomposition_replaceEdge [Fintype U] [DecidableEq U] [DecidableEq I]
    {T : SimpleGraph I} {g : I → I → Finset U} (hg : IsPreDecomposition T g)
    {u v w : I} (huv : T.Adj u v) (huw : T.Adj u w) (hvw : v ≠ w) :
    let g' := replaceEdge g u v (g u v \ g u w)
    IsPreDecomposition T g' ∧
      (∀ ⦃x y : I⦄, T.Adj x y → (x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨ g' x y = g x y) ∧
      (∀ ℓ : I, (T.neighborSet ℓ).ncard = 1 → leafAtom T g' ℓ ⊆ leafAtom T g ℓ) := by
  classical
  have : Finite I := hg.isTernaryTree.finite; let _ : Fintype I := Fintype.ofFinite I
  let S := g u v \ g u w; let g' := replaceEdge g u v S
  have hedge : ∀ ⦃x y : I⦄, T.Adj x y →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨ g' x y = g x y := fun x y _ ↦ by
    by_cases h1 : x = u ∧ y = v
    · exact Or.inl h1
    · by_cases h2 : x = v ∧ y = u
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by simp [g', replaceEdge, h1, h2]))
  have hcompl' : ∀ ⦃x y : I⦄, T.Adj x y → g' y x = (g' x y)ᶜ := fun x y hxy ↦ by
    by_cases h1 : x = u ∧ y = v
    · simp [g', replaceEdge, h1.1, h1.2, huv.ne, huv.ne.symm]
    · by_cases h2 : x = v ∧ y = u
      · simp [g', replaceEdge, h2.1, h2.2, huv.ne, huv.ne.symm]
      · have h3 : ¬(y = u ∧ x = v) := fun h ↦ h2 ⟨h.2, h.1⟩
        have h4 : ¬(y = v ∧ x = u) := fun h ↦ h1 ⟨h.2, h.1⟩
        simp only [g', replaceEdge, h1, h2, h3, h4, ↓reduceIte]; exact hg.compl_adj hxy
  have hcov' : ∀ s : I, T.degree s = 3 → (T.neighborFinset s).biUnion (g' s) = Finset.univ := by
    intro s hs; rw [Finset.eq_univ_iff_forall]; intro x
    have hcov_orig := ((isPreDecomposition_iff_biUnion T g).mp hg).2.2 s hs
    obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp (hcov_orig ▸ Finset.mem_univ x)
    rw [mem_neighborFinset] at ht; rw [Finset.mem_biUnion]
    by_cases h1 : s = u ∧ t = v
    · by_cases hxw : x ∈ g u w
      · exact ⟨w, (mem_neighborFinset _ _ _).mpr (h1.1 ▸ huw),
          by simpa [g', replaceEdge, h1.1, hvw.symm, huv.ne] using hxw⟩
      · exact ⟨v, (mem_neighborFinset _ _ _).mpr (h1.1 ▸ huv), by
          simp only [g', replaceEdge, h1.1, and_self, ↓reduceIte, S, Finset.mem_sdiff]
          exact ⟨h1.1 ▸ h1.2 ▸ hxt, hxw⟩⟩
    · by_cases h2 : s = v ∧ t = u
      · refine ⟨u, (mem_neighborFinset _ _ _).mpr (h2.1 ▸ huv.symm), ?_⟩
        simp only [g', replaceEdge, h2.1, huv.ne.symm, false_and, ↓reduceIte, and_self, S,
          Finset.mem_compl]
        have hc : x ∉ g u v := by
          rw [← Finset.mem_compl, ← hg.compl_adj huv]; exact h2.1 ▸ h2.2 ▸ hxt
        exact fun hm ↦ hc (Finset.sdiff_subset hm)
      · exact ⟨t, (mem_neighborFinset _ _ _).mpr ht, by simpa [g', replaceEdge, h1, h2] using hxt⟩
  have hleaf' : ∀ ℓ : I, (T.neighborSet ℓ).ncard = 1 → leafAtom T g' ℓ ⊆ leafAtom T g ℓ := by
    intro ℓ hℓ; obtain ⟨z, hz, hat'⟩ := exists_adj_leafAtom_eq (γ := g') hℓ
    rw [hat', leafAtom_eq_of_adj hℓ hz]
    have hℓu : ℓ ≠ u := by
      rintro rfl
      have h2 : 2 ≤ T.degree ℓ := by
        rw [← T.card_neighborFinset_eq_degree]
        have hsub : ({v, w} : Finset I) ⊆ T.neighborFinset ℓ := fun a ha ↦ by
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact (mem_neighborFinset _ _ _).mpr huv
          · rw [Finset.mem_singleton.mp ha']; exact (mem_neighborFinset _ _ _).mpr huw
        exact (Finset.card_pair hvw).symm.trans_le (Finset.card_le_card hsub)
      rw [← T.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, hℓ] at h2; omega
    by_cases hℓv : ℓ = v
    · have hzu : z = u := by
        obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hℓ
        have h1 : z ∈ T.neighborSet ℓ := hz; have h2 : u ∈ T.neighborSet ℓ := hℓv ▸ huv.symm
        rw [ha, Set.mem_singleton_iff] at h1 h2; exact h1.trans h2.symm
      rw [hℓv, hzu]; simp only [g', replaceEdge, and_self, ↓reduceIte, S]
      exact Finset.sdiff_subset
    · simp [g', replaceEdge, hℓv, hℓu]
  exact ⟨(isPreDecomposition_iff_biUnion T g').mpr ⟨hg.isTernaryTree, hcompl', hcov'⟩,
    hedge, hleaf'⟩

/-- **Submodular exactness**: every pre-decomposition `(T, γ)` for a symmetric submodular
function `κ` refines to a decomposition `(T, γ')` on the same tree without increasing width and
shrinking every leaf atom. -/
theorem IsSubmodular.exists_decomposition_of_isPreDecomposition [Fintype U] [DecidableEq U]
    {κ : Finset U → ℝ} (hsym : IsSymmetric κ) (hsub : TauCeti.IsSubmodular κ)
    {T : SimpleGraph I} {γ : I → I → Finset U} (hP : IsPreDecomposition T γ) :
    ∃ γ' : I → I → Finset U,
      IsDecomposition T γ' ∧ decompWidth κ T γ' ≤ decompWidth κ T γ ∧
        ∀ ℓ : I, (T.neighborSet ℓ).ncard = 1 → leafAtom T γ' ℓ ⊆ leafAtom T γ ℓ := by
  classical
  have : Finite I := hP.isTernaryTree.finite
  let _ : Fintype I := Fintype.ofFinite I
  let hT := hP.isTernaryTree; let hTr := hT.isTree
  obtain ⟨r, hr⟩ := hT.exists_leaf
  let W := decompWidth κ T γ
  let Cand : Finset (I → I → Finset U) := Finset.univ.filter fun g ↦
    IsPreDecomposition T g ∧ decompWidth κ T g ≤ W ∧
      ∀ ℓ : I, (T.neighborSet ℓ).ncard = 1 → leafAtom T g ℓ ⊆ leafAtom T γ ℓ
  have hγ_mem : γ ∈ Cand := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hP, le_rfl, fun _ _ ↦ Finset.Subset.rfl⟩
  let score₁ : (I → I → Finset U) → ℝ :=
    fun g ↦ ∑ u : I, ∑ v ∈ T.neighborFinset u, κ (g u v)
  let score₂ : (I → I → Finset U) → ℕ :=
    fun g ↦ ∑ c ∈ Finset.univ.erase r, (g (hTr.treeParent r c) c).card
  obtain ⟨g₁, hg₁_mem, hg₁_min⟩ := Finset.exists_min_image Cand score₁ ⟨γ, hγ_mem⟩
  let Cand₁ := Cand.filter fun g ↦ score₁ g = score₁ g₁
  obtain ⟨γ', hγ'_mem, hγ'_min⟩ := Finset.exists_min_image Cand₁ score₂
    ⟨g₁, Finset.mem_filter.mpr ⟨hg₁_mem, rfl⟩⟩
  obtain ⟨hP', hW', hleaf'⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ'_mem).1).2
  have hs1' : score₁ γ' = score₁ g₁ := (Finset.mem_filter.mp hγ'_mem).2
  by_cases hD : IsDecomposition T γ'
  · exact ⟨γ', hD, hW', hleaf'⟩
  · exfalso
    obtain ⟨s, -, hnex⟩ : ∃ s : I, (T.neighborSet s).ncard = 3 ∧ ¬ IsExactAt T γ' s := by
      by_contra hall; push Not at hall; exact hD (isDecomposition_iff.mpr ⟨hP', hall⟩)
    rw [isExactAt_iff] at hnex; push Not at hnex
    obtain ⟨u₁, u₂, hu1, hu2, h12, hnd⟩ := hnex
    let p := hTr.treeParent r s
    have hstep : ∃ a b : I, a ≠ b ∧ a ≠ p ∧ T.Adj s a ∧ T.Adj s b ∧
        (γ' s a ∩ γ' s b).Nonempty := by
      rw [Finset.not_disjoint_iff_nonempty_inter] at hnd
      by_cases h1p : u₁ = p
      · exact ⟨u₂, u₁, h12.symm, h1p ▸ h12.symm, hu2, hu1, by rwa [Finset.inter_comm]⟩
      · exact ⟨u₁, u₂, h12, h1p, hu1, hu2, hnd⟩
    obtain ⟨a, b, hab, hap, hsa, hsb, hinter⟩ := hstep
    have hchild_a : hTr.IsChild r s a := by
      rcases (hTr.adj_iff_isChild_or_isChild (o := r)).mp hsa with h | h
      · exact h
      · exact (hap (hTr.isAncestor_treeParent_of_isChild h).symm).elim
    have ha_ne_r : a ≠ r := hchild_a.ne_root
    have ha_par : hTr.treeParent r a = s := hTr.isAncestor_treeParent_of_isChild hchild_a
    have hposim := (⟨hsym.map_compl, hsub⟩ : TauCeti.IsSymmSubmodular κ).sdiff_add_sdiff_le
      (γ' s a) (γ' s b)
    have hstep_cand : ∀ {u v w : I} (huv : T.Adj u v) (huw : T.Adj u w) (hvw : v ≠ w),
        κ (γ' u v \ γ' u w) ≤ κ (γ' u v) →
        let g' := replaceEdge γ' u v (γ' u v \ γ' u w)
        g' ∈ Cand ∧ score₁ g' ≤ score₁ γ' ∧
          (κ (γ' u v \ γ' u w) < κ (γ' u v) → score₁ g' < score₁ γ') := by
      intro u v w huv huw hvw hκle
      obtain ⟨hPg', hedge, hleafg'⟩ := isPreDecomposition_replaceEdge hP' huv huw hvw
      have hval_le : ∀ ⦃x y : I⦄, T.Adj x y →
          κ (replaceEdge γ' u v (γ' u v \ γ' u w) x y) ≤ κ (γ' x y) := fun x y hxy ↦ by
        rcases hedge hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | heq
        · rw [h1, h2]; simpa [replaceEdge] using hκle
        · rw [h1, h2, show replaceEdge γ' u v (γ' u v \ γ' u w) v u = (γ' u v \ γ' u w)ᶜ by
            simp [replaceEdge, huv.ne.symm], hsym.map_compl, hP'.compl_adj huv, hsym.map_compl]
          exact hκle
        · rw [heq]
      have hW_le : decompWidth κ T (replaceEdge γ' u v (γ' u v \ γ' u w)) ≤ W :=
        le_trans ((decompWidth_le_iff_of_isTernaryTree hT).mpr fun x y hxy ↦
          (hval_le hxy).trans (apply_le_decompWidth_of_isTernaryTree hT hxy)) hW'
      refine ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hPg', hW_le, fun ℓ hℓ ↦ (hleafg' ℓ hℓ).trans (hleaf' ℓ hℓ)⟩,
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y hy ↦
          hval_le ((mem_neighborFinset _ _ _).mp hy),
        fun hlt ↦ Finset.sum_lt_sum (fun x _ ↦
          Finset.sum_le_sum fun y hy ↦ hval_le ((mem_neighborFinset _ _ _).mp hy))
          ⟨u, Finset.mem_univ u, Finset.sum_lt_sum (fun y hy ↦
            hval_le ((mem_neighborFinset _ _ _).mp hy))
            ⟨v, (mem_neighborFinset _ _ _).mpr huv, by simpa [replaceEdge] using hlt⟩⟩⟩
    by_cases hκa : κ (γ' s a \ γ' s b) ≤ κ (γ' s a)
    · obtain ⟨hg'_mem, hg'_s1, _⟩ := hstep_cand hsa hsb hab hκa
      let g' := replaceEdge γ' s a (γ' s a \ γ' s b)
      have hle_s2 := hγ'_min g' (Finset.mem_filter.mpr
        ⟨hg'_mem, le_antisymm (hg'_s1.trans hs1'.le) (hg₁_min g' hg'_mem)⟩)
      have hlt_s2 : score₂ g' < score₂ γ' := by
        refine Finset.sum_lt_sum (fun c _ ↦ ?_)
          ⟨a, Finset.mem_erase.mpr ⟨ha_ne_r, Finset.mem_univ a⟩, ?_⟩
        · by_cases hca : c = a
          · subst hca; rw [ha_par]; simp only [g', replaceEdge, and_self, ↓reduceIte]
            exact Finset.card_le_card Finset.sdiff_subset
          · have hne1 : ¬(hTr.treeParent r c = s ∧ c = a) := fun h ↦ hca h.2
            have hne2 : ¬(hTr.treeParent r c = a ∧ c = s) := fun h ↦ by
              have hcr : c ≠ r := fun hcr ↦
                ha_ne_r (by rw [hcr, hTr.treeParent_root] at h; exact h.1.symm)
              have hlen1 := hTr.vertexLength_treeParent_add_one hcr
              have hlen2 := hchild_a.vertexLength_eq
              rw [h.1, h.2] at hlen1; omega
            simp [g', replaceEdge, hne1, hne2]
        · rw [ha_par]; simp only [g', replaceEdge, and_self, ↓reduceIte]
          obtain ⟨x, hx⟩ := hinter; rw [Finset.mem_inter] at hx
          exact Finset.card_lt_card
            ⟨Finset.sdiff_subset, fun hsub ↦ (Finset.mem_sdiff.mp (hsub hx.1)).2 hx.2⟩
      omega
    · have hκb : κ (γ' s b \ γ' s a) < κ (γ' s b) := by linarith
      obtain ⟨hg'_mem, _, hg'_lt⟩ := hstep_cand hsb hsa hab.symm hκb.le
      have hlt := hg'_lt hκb; have hmin := hg₁_min _ hg'_mem; linarith

/-- Specialization of `IsSubmodular.exists_decomposition_of_isPreDecomposition` to a
`Connectivity.IsSubmodularConnectivity` function. -/
theorem IsSubmodularConnectivity.exists_decomposition_of_isPreDecomposition [Fintype U]
    [DecidableEq U] {κ : Finset U → ℝ} (hκ : IsSubmodularConnectivity κ)
    {T : SimpleGraph I} {γ : I → I → Finset U} (hP : IsPreDecomposition T γ) :
    ∃ γ' : I → I → Finset U,
      IsDecomposition T γ' ∧ decompWidth κ T γ' ≤ decompWidth κ T γ ∧
        ∀ ℓ : I, (T.neighborSet ℓ).ncard = 1 → leafAtom T γ' ℓ ⊆ leafAtom T γ ℓ :=
  IsSubmodular.exists_decomposition_of_isPreDecomposition hκ.isSymmetric hκ.submodular hP

end Exactness

/-! ### 2. General Symmetric Duality and Tangle--Branch-Width Equality -/

section Duality

variable {U I : Type*}

/-- **Forward duality**: no decomposition `(T, γ)` over `𝒜` of width strictly below `k` can
coexist with a `κ`-tangle `𝒯` of order `k` disjoint from `𝒜`. -/
theorem IsTangle.not_exists_decomposition_over [Fintype U] [DecidableEq U]
    {κ : Finset U → ℝ} {k : ℝ} {𝒯 : Set (Finset U)} (h𝒯 : IsTangle κ k 𝒯)
    {T : SimpleGraph I} {γ : I → I → Finset U} (hD : IsDecomposition T γ)
    {𝒜 : Set (Finset U)} (hover : IsOver T γ 𝒜) (hwd : decompWidth κ T γ < k) :
    ¬ Disjoint 𝒯 𝒜 := by
  classical
  intro hdisj
  have : Finite I := hD.isTernaryTree.finite; let _ : Fintype I := Fintype.ofFinite I
  have hex_sink : ∃ s : I, ∀ t : I, T.Adj s t → γ s t ∉ 𝒯 := by
    by_contra hno; push Not at hno; choose f hf_adj hf_mem using hno
    let toEdge : I → T.edgeFinset := fun s ↦ ⟨s(s, f s), mem_edgeFinset.mpr (hf_adj s)⟩
    have hinj : Function.Injective toEdge := fun s₁ s₂ heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso
        have hm2 : γ s₂ s₁ ∈ 𝒯 := h1 ▸ hf_mem s₂
        rw [hD.compl_adj (h2 ▸ hf_adj s₁)] at hm2
        exact h𝒯.not_compl_mem (h2 ▸ hf_mem s₁) hm2
    have hcard := Fintype.card_le_of_injective toEdge hinj; rw [Fintype.card_coe] at hcard
    have := hD.isTernaryTree.isTree.card_edgeFinset
    have h2 := hD.isTernaryTree.two_le_card; rw [Nat.card_eq_fintype_card] at h2; omega
  obtain ⟨s, hs⟩ := hex_sink
  have hin : ∀ t : I, T.Adj s t → γ t s ∈ 𝒯 := fun t hst ↦
    ((h𝒯.mem_or_compl_mem ((apply_le_decompWidth_of_isTernaryTree hD.isTernaryTree
      hst).trans_lt hwd)).elim (fun hm ↦ (hs t hst hm).elim) fun hmc ↦ by rwa [hD.compl_adj hst])
  rcases hD.isTernaryTree.ncard_neighborSet s with hs1 | hs3
  · obtain ⟨t, hst, hat⟩ := exists_adj_leafAtom_eq (γ := γ) hs1
    exact Set.disjoint_left.mp hdisj (hat ▸ hin t hst) (isOver_iff.mp hover s hs1)
  · obtain ⟨u₁, u₂, u₃, h12, h13, h23, ha1, ha2, ha3, _⟩ := hD.isTernaryTree.exists_three_adj hs3
    have hne := h𝒯.inter_three_nonempty (hin u₁ ha1) (hin u₂ ha2) (hin u₃ ha3)
    have hcov := hD.isPreDecomposition.union_eq_univ hs3 h12 h13 h23 ha1 ha2 ha3
    have hempty : γ u₁ s ∩ γ u₂ s ∩ γ u₃ s = ∅ := by
      rw [hD.compl_adj ha1, hD.compl_adj ha2, hD.compl_adj ha3]
      ext x; have hx := hcov ▸ Finset.mem_univ x
      simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_union, Finset.notMem_empty,
        iff_false] at hx ⊢
      tauto
    rw [hempty] at hne; exact Finset.not_nonempty_empty hne

private lemma pathTwo_decomposition [Fintype U] [DecidableEq U] (X : Finset U) :
    let γ : Fin 2 → Fin 2 → Finset U := fun _ j ↦ if j = 0 then X else Xᶜ
    IsDecomposition (pathGraph 2) γ ∧
      leafAtom (pathGraph 2) γ 0 = X ∧ leafAtom (pathGraph 2) γ 1 = Xᶜ ∧
      ∀ κ : Finset U → ℝ, IsSymmetric κ → decompWidth κ (pathGraph 2) γ = κ X := by
  let γ : Fin 2 → Fin 2 → Finset U := fun _ j ↦ if j = 0 then X else Xᶜ
  have hdeg : ∀ i : Fin 2, ((pathGraph 2).neighborSet i).ncard = 1 := fun i ↦ by
    rw [← Set.fintypeCard_eq_ncard, (pathGraph 2).card_neighborSet_eq_degree]
    fin_cases i <;> decide
  have hne3 : ∀ s : Fin 2, ((pathGraph 2).neighborSet s).ncard ≠ 3 := fun s h ↦ by
    have := hdeg s; omega
  have h01 : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
  have hcompl : ∀ ⦃s t : Fin 2⦄, (pathGraph 2).Adj s t → γ t s = (γ s t)ᶜ := fun s t hst ↦ by
    fin_cases s <;> fin_cases t <;> simp [pathGraph_adj] at hst <;> simp [γ]
  have hD : IsDecomposition (pathGraph 2) γ := isDecomposition_iff.mpr ⟨isPreDecomposition_iff.mpr
    ⟨isTernaryTree_pathGraph_two, hcompl, fun s hs ↦ (hne3 s hs).elim⟩,
    fun s hs ↦ (hne3 s hs).elim⟩
  refine ⟨hD, by rw [leafAtom_eq_of_adj (hdeg 0) h01]; simp,
    by rw [leafAtom_eq_of_adj (hdeg 1) h01.symm]; simp, fun κ hsym ↦ le_antisymm ?_ ?_⟩
  · refine (decompWidth_le_iff_of_isTernaryTree isTernaryTree_pathGraph_two).mpr fun s t hst ↦ ?_
    fin_cases s <;> fin_cases t <;> simp [pathGraph_adj] at hst
    · simpa [γ] using (hsym.map_compl X).le
    · simp
  · simpa [γ] using apply_le_decompWidth_of_isTernaryTree isTernaryTree_pathGraph_two
      (κ := κ) (γ := γ) h01.symm

private lemma base_claw_decomposition [Fintype U] [DecidableEq U] {κ : Finset U → ℝ}
    (hsym : IsSymmetric κ) {k : ℝ} {𝒜 : Set (Finset U)}
    (h𝒜_down : ∀ ⦃X Y : Finset U⦄, X ∈ 𝒜 → Y ⊆ X → Y ∈ 𝒜)
    (hexact : ∀ {m : ℕ} {T : SimpleGraph (Fin m)} {γ : Fin m → Fin m → Finset U},
      IsPreDecomposition T γ →
      ∃ γ' : Fin m → Fin m → Finset U,
        IsDecomposition T γ' ∧ decompWidth κ T γ' ≤ decompWidth κ T γ ∧
          ∀ ℓ : Fin m, (T.neighborSet ℓ).ncard = 1 → leafAtom T γ' ℓ ⊆ leafAtom T γ ℓ)
    {X₁ X₂ X₃ : Finset U} (h1 : X₁ᶜ ∈ 𝒜) (h2 : X₂ᶜ ∈ 𝒜) (h3 : X₃ᶜ ∈ 𝒜)
    (hk1 : κ X₁ < k) (hk2 : κ X₂ < k) (hk3 : κ X₃ < k) (hempty : X₁ ∩ X₂ ∩ X₃ = ∅) :
    ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (γ : Fin m → Fin m → Finset U),
      IsDecomposition T γ ∧ IsOver T γ 𝒜 ∧ decompWidth κ T γ < k := by
  classical
  let f : Fin 3 → Finset U | 0 => X₁ᶜ | 1 => X₂ᶜ | 2 => X₃ᶜ
  let γ₀ : Option (Fin 3) → Option (Fin 3) → Finset U
    | none, some i => f i | some i, none => (f i)ᶜ | _, _ => ∅
  have hcov : f 0 ∪ f 1 ∪ f 2 = Finset.univ := by
    ext x; have hx := hempty ▸ Finset.notMem_empty x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true,
      f] at hx ⊢
    tauto
  have hs_ne : ∀ i : Fin 3, ((clawGraph 3).neighborSet (some i)).ncard ≠ 3 := fun i h ↦ by
    rw [← Set.fintypeCard_eq_ncard, (clawGraph 3).card_neighborSet_eq_degree,
      degree_clawGraph_some] at h; omega
  have hP₀ : IsPreDecomposition (clawGraph 3) γ₀ := isPreDecomposition_iff.mpr
    ⟨isTernaryTree_clawGraph_three,
      fun s t hst ↦ by rcases s with _ | i <;> rcases t with _ | j <;> simp at hst <;> simp [γ₀],
      fun s hs u₁ u₂ u₃ h12 h13 h23 a1 a2 a3 ↦ by
        rcases s with _ | i
        · rcases u₁ with _ | i₁ <;> rcases u₂ with _ | i₂ <;> rcases u₃ with _ | i₃ <;>
            try (simp at a1 a2 a3; done)
          fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> first
            | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23
            | (dsimp only [γ₀]; ext x; have hx := hcov ▸ Finset.mem_univ x
               simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hx ⊢; tauto)
        · exact (hs_ne i hs).elim⟩
  have hwd₀ : decompWidth κ (clawGraph 3) γ₀ < k := by
    obtain ⟨s, t, hst, hwd_eq⟩ := exists_adj_decompWidth_eq_of_isTernaryTree hP₀.isTernaryTree
    rw [← hwd_eq]
    have hfin : ∀ i : Fin 3, κ (f i) < k := fun i ↦ by
      fin_cases i <;> simp [f, hsym.map_compl, hk1, hk2, hk3]
    rcases s with _ | i <;> rcases t with _ | j <;> simp at hst
    · exact hfin j
    · simpa [γ₀, hsym.map_compl] using hfin i
  have ha₀ : ∀ ℓ : Option (Fin 3), ((clawGraph 3).neighborSet ℓ).ncard = 1 →
      leafAtom (clawGraph 3) γ₀ ℓ ∈ 𝒜 := fun ℓ hℓ ↦ by
    rcases ℓ with _ | i
    · exfalso; rw [← Set.fintypeCard_eq_ncard, (clawGraph 3).card_neighborSet_eq_degree,
        degree_clawGraph_none] at hℓ; omega
    · rw [leafAtom_eq_of_adj hℓ (u := none) (by simp)]; fin_cases i <;> simp [γ₀, f, h1, h2, h3]
  let e : clawGraph 3 ≃g (clawGraph 3).map (Fintype.equivFin (Option (Fin 3))).toEmbedding :=
    Iso.map (Fintype.equivFin (Option (Fin 3))) (clawGraph 3)
  let T_fin := (clawGraph 3).map (Fintype.equivFin (Option (Fin 3))).toEmbedding
  obtain ⟨γ', hD', hwd', hleaf'⟩ := hexact ((Iso.isPreDecomposition_iff e γ₀).mpr hP₀)
  refine ⟨_, T_fin, γ', hD', isOver_iff.mpr fun ℓ hℓ ↦ ?_,
    hwd'.trans_lt ((Iso.decompWidth_eq e κ γ₀).symm ▸ hwd₀)⟩
  obtain ⟨v, rfl⟩ := e.surjective ℓ
  have hv : ((clawGraph 3).neighborSet v).ncard = 1 := by rwa [e.ncard_neighborSet] at hℓ
  exact h𝒜_down (ha₀ v hv) ((hleaf' (e v) hℓ).trans_eq (Iso.leafAtom_eq e γ₀ hv))

private lemma unique_nbr_eq {I : Type*} {T : SimpleGraph I} {ℓ u v : I}
    (hℓ : (T.neighborSet ℓ).ncard = 1) (h1 : T.Adj ℓ u) (h2 : T.Adj ℓ v) : u = v := by
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hℓ
  have hu : u ∈ T.neighborSet ℓ := h1; have hv : v ∈ T.neighborSet ℓ := h2
  rw [ha, Set.mem_singleton_iff] at hu hv; exact hu.trans hv.symm

private lemma graft_one_bad_leaf [Fintype U] [DecidableEq U] {κ : Finset U → ℝ}
    (hsym : IsSymmetric κ) {k : ℝ} {𝒜 : Set (Finset U)}
    (h𝒜_down : ∀ ⦃X Y : Finset U⦄, X ∈ 𝒜 → Y ⊆ X → Y ∈ 𝒜)
    (h𝒜_empty : (∅ : Finset U) ∈ 𝒜)
    (hexact : ∀ {m : ℕ} {T : SimpleGraph (Fin m)} {γ : Fin m → Fin m → Finset U},
      IsPreDecomposition T γ →
      ∃ γ' : Fin m → Fin m → Finset U,
        IsDecomposition T γ' ∧ decompWidth κ T γ' ≤ decompWidth κ T γ ∧
          ∀ ℓ : Fin m, (T.neighborSet ℓ).ncard = 1 → leafAtom T γ' ℓ ⊆ leafAtom T γ ℓ)
    {X' : Finset U} (hX'_not : X' ∉ 𝒜)
    {m₁ : ℕ} {T₁ : SimpleGraph (Fin m₁)} {γ₁ : Fin m₁ → Fin m₁ → Finset U}
    (hD₁ : IsDecomposition T₁ γ₁) (hwd₁ : decompWidth κ T₁ γ₁ < k)
    {ℓ₁ s₁ : Fin m₁} (hℓ₁ : (T₁.neighborSet ℓ₁).ncard = 1) (hℓ₁s₁ : T₁.Adj ℓ₁ s₁)
    (hX₁ : leafAtom T₁ γ₁ ℓ₁ = X')
    (hgood₁ : ∀ ℓ : Fin m₁, (T₁.neighborSet ℓ).ncard = 1 → ℓ ≠ ℓ₁ → leafAtom T₁ γ₁ ℓ ∈ 𝒜)
    (hs₁_deg : (T₁.neighborSet s₁).ncard = 3)
    {m₂ : ℕ} {T₂ : SimpleGraph (Fin m₂)} {γ₂ : Fin m₂ → Fin m₂ → Finset U}
    (hD₂ : IsDecomposition T₂ γ₂) (hwd₂ : decompWidth κ T₂ γ₂ < k)
    (h𝒜₂ : IsOver T₂ γ₂ (𝒜 ∪ {Y : Finset U | Y ⊆ X'ᶜ}))
    {ℓ₂ : Fin m₂} (hℓ₂ : (T₂.neighborSet ℓ₂).ncard = 1) (hbad₂ : leafAtom T₂ γ₂ ℓ₂ ∉ 𝒜) :
    ∃ (m' : ℕ) (T' : SimpleGraph (Fin m')) (γ' : Fin m' → Fin m' → Finset U),
      IsDecomposition T' γ' ∧ IsOver T' γ' (𝒜 ∪ {Y : Finset U | Y ⊆ X'ᶜ}) ∧
        decompWidth κ T' γ' < k ∧
        {ℓ : Fin m' | (T'.neighborSet ℓ).ncard = 1 ∧ leafAtom T' γ' ℓ ∉ 𝒜}.ncard <
        {ℓ : Fin m₂ | (T₂.neighborSet ℓ).ncard = 1 ∧ leafAtom T₂ γ₂ ℓ ∉ 𝒜}.ncard := by
  classical
  let hT₁ := hD₁.isTernaryTree; let hT₂ := hD₂.isTernaryTree
  obtain ⟨s₂, hℓ₂s₂, hat₂⟩ := exists_adj_leafAtom_eq (γ := γ₂) hℓ₂
  have hA₂_sub : leafAtom T₂ γ₂ ℓ₂ ⊆ X'ᶜ :=
    (isOver_iff.mp h𝒜₂ ℓ₂ hℓ₂).elim (fun hA ↦ (hbad₂ hA).elim) id
  have hs₂_deg : (T₂.neighborSet s₂).ncard = 3 := by
    rcases hT₂.ncard_neighborSet s₂ with hs1 | hs3
    · exfalso
      have hX'_sub : X' ⊆ leafAtom T₂ γ₂ s₂ := by
        rw [leafAtom_eq_of_adj hs1 hℓ₂s₂.symm, hD₂.compl_adj hℓ₂s₂.symm, ← hat₂]
        exact Finset.compl_subset_compl.mp (by simpa using hA₂_sub)
      rcases isOver_iff.mp h𝒜₂ s₂ hs1 with hsA | hssub
      · exact hX'_not (h𝒜_down hsA hX'_sub)
      · exact hX'_not ((Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          (Finset.mem_compl.mp (hssub (hX'_sub hx))) hx) ▸ h𝒜_empty)
    · exact hs3
  have hl₁ : T₁.IsTerminalVertex ℓ₁ :=
    mem_leaves_iff_isTerminalVertex.mp (mem_leaves_iff_ncard_eq_one.mpr hℓ₁)
  have hl₂ : T₂.IsTerminalVertex ℓ₂ :=
    mem_leaves_iff_isTerminalVertex.mp (mem_leaves_iff_ncard_eq_one.mpr hℓ₂)
  let V := {v : Fin m₁ // v ≠ ℓ₁} ⊕ {v : Fin m₂ // v ≠ ℓ₂}
  let T : SimpleGraph V := glueTrees T₁ T₂ ℓ₁ ℓ₂
  have hT_tern : T.IsTernaryTree := by
    rw [isTernaryTree_iff_degree]
    refine ⟨isTree_glueTrees hT₁.isTree hT₂.isTree hl₁ hl₂, fun
      | .inl x => by rw [glueTrees_degree_inl hl₂ x]; exact hT₁.degree_eq_one_or_three x.1
      | .inr y => by rw [glueTrees_degree_inr hl₁ y]; exact hT₂.degree_eq_one_or_three y.1⟩
  have hdeg_inl : ∀ x : {v : Fin m₁ // v ≠ ℓ₁},
      (T.neighborSet (.inl x)).ncard = (T₁.neighborSet x.1).ncard := fun x ↦ by
    rw [← Set.fintypeCard_eq_ncard, T.card_neighborSet_eq_degree,
      glueTrees_degree_inl hl₂ x, ← T₁.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
  have hdeg_inr : ∀ y : {v : Fin m₂ // v ≠ ℓ₂},
      (T.neighborSet (.inr y)).ncard = (T₂.neighborSet y.1).ncard := fun y ↦ by
    rw [← Set.fintypeCard_eq_ncard, T.card_neighborSet_eq_degree,
      glueTrees_degree_inr hl₁ y, ← T₂.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
  let γ_glue : V → V → Finset U
    | .inl x, .inl y => γ₁ x.1 y.1 | .inr x, .inr y => γ₂ x.1 y.1
    | .inl _, .inr _ => X' | .inr _, .inl _ => X'ᶜ
  have hcompl : ∀ ⦃u v : V⦄, T.Adj u v → γ_glue v u = (γ_glue u v)ᶜ := fun u v huv ↦ by
    rcases u with x | x <;> rcases v with y | y <;>
      [exact hD₁.compl_adj huv; rfl; simp [γ_glue]; exact hD₂.compl_adj huv]
  have hcov : ∀ s : V, T.degree s = 3 →
      (T.neighborFinset s).biUnion (γ_glue s) = Finset.univ := by
    intro s hs; rw [Finset.eq_univ_iff_forall]; intro u
    rcases s with x | y
    · rw [glueTrees_degree_inl hl₂ x] at hs
      have hcov₁ := ((isPreDecomposition_iff_biUnion T₁ γ₁).mp hD₁.isPreDecomposition).2.2 x.1 hs
      obtain ⟨w, hw, huw⟩ := Finset.mem_biUnion.mp (hcov₁ ▸ Finset.mem_univ u)
      rw [mem_neighborFinset] at hw; rw [Finset.mem_biUnion]
      by_cases hw1 : w = ℓ₁
      · have hxs₁ : x.1 = s₁ := unique_nbr_eq hℓ₁ (hw1 ▸ hw.symm) hℓ₁s₁
        refine ⟨.inr ⟨s₂, hℓ₂s₂.ne'⟩, (mem_neighborFinset _ _ _).mpr ⟨hw1 ▸ hw.symm, hℓ₂s₂⟩, ?_⟩
        dsimp only [γ_glue]; rw [← hX₁, leafAtom_eq_of_adj hℓ₁ hℓ₁s₁]; rwa [hw1, hxs₁] at huw
      · exact ⟨.inl ⟨w, hw1⟩, (mem_neighborFinset _ _ _).mpr hw, huw⟩
    · rw [glueTrees_degree_inr hl₁ y] at hs
      have hcov₂ := ((isPreDecomposition_iff_biUnion T₂ γ₂).mp hD₂.isPreDecomposition).2.2 y.1 hs
      obtain ⟨w, hw, huw⟩ := Finset.mem_biUnion.mp (hcov₂ ▸ Finset.mem_univ u)
      rw [mem_neighborFinset] at hw; rw [Finset.mem_biUnion]
      by_cases hw2 : w = ℓ₂
      · have hys₂ : y.1 = s₂ := unique_nbr_eq hℓ₂ (hw2 ▸ hw.symm) hℓ₂s₂
        refine ⟨.inl ⟨s₁, hℓ₁s₁.ne'⟩, (mem_neighborFinset _ _ _).mpr ⟨hw2 ▸ hw.symm, hℓ₁s₁⟩, ?_⟩
        dsimp only [γ_glue]; rw [hw2, hys₂, ← hat₂] at huw; exact hA₂_sub huw
      · exact ⟨.inr ⟨w, hw2⟩, (mem_neighborFinset _ _ _).mpr hw, huw⟩
  have hP_glue : IsPreDecomposition T γ_glue :=
    (isPreDecomposition_iff_biUnion T γ_glue).mpr ⟨hT_tern, hcompl, hcov⟩
  have hwd_glue : decompWidth κ T γ_glue < k := by
    obtain ⟨u, v, huv, hwd_eq⟩ := exists_adj_decompWidth_eq_of_isTernaryTree hT_tern
    rw [← hwd_eq]; rcases u with x | x <;> rcases v with y | y
    · exact (apply_le_decompWidth_of_isTernaryTree hT₁ huv).trans_lt hwd₁
    · simpa [γ_glue, ← hX₁, leafAtom_eq_of_adj hℓ₁ hℓ₁s₁] using
        (apply_le_decompWidth_of_isTernaryTree hT₁ hℓ₁s₁.symm).trans_lt hwd₁
    · simpa [γ_glue, hsym.map_compl, ← hX₁, leafAtom_eq_of_adj hℓ₁ hℓ₁s₁] using
        (apply_le_decompWidth_of_isTernaryTree hT₁ hℓ₁s₁.symm).trans_lt hwd₁
    · exact (apply_le_decompWidth_of_isTernaryTree hT₂ huv).trans_lt hwd₂
  have hleaf_inl : ∀ x : {v : Fin m₁ // v ≠ ℓ₁}, (T.neighborSet (.inl x)).ncard = 1 →
      leafAtom T γ_glue (.inl x) = leafAtom T₁ γ₁ x.1 ∧ leafAtom T γ_glue (.inl x) ∈ 𝒜 := by
    intro x hv; have hx_nc : (T₁.neighborSet x.1).ncard = 1 := (hdeg_inl x).symm.trans hv
    have hxs₁ : x.1 ≠ s₁ := fun h ↦ by subst h; omega
    obtain ⟨w, hxw, hat₁⟩ := exists_adj_leafAtom_eq (γ := γ₁) hx_nc
    have hw1 : w ≠ ℓ₁ := fun h ↦ hxs₁ (unique_nbr_eq hℓ₁ (h ▸ hxw.symm) hℓ₁s₁)
    have hat_eq : leafAtom T γ_glue (.inl x) = leafAtom T₁ γ₁ x.1 := by
      rw [leafAtom_eq_of_adj hv ((glueTrees_adj_inl_inl ℓ₁ ℓ₂ x ⟨w, hw1⟩).mpr hxw), hat₁]
    exact ⟨hat_eq, hat_eq ▸ hgood₁ x.1 hx_nc x.2⟩
  have hleaf_inr : ∀ y : {v : Fin m₂ // v ≠ ℓ₂}, (T.neighborSet (.inr y)).ncard = 1 →
      leafAtom T γ_glue (.inr y) = leafAtom T₂ γ₂ y.1 := by
    intro y hv; have hy_nc : (T₂.neighborSet y.1).ncard = 1 := (hdeg_inr y).symm.trans hv
    have hys₂ : y.1 ≠ s₂ := fun h ↦ by subst h; omega
    obtain ⟨w, hyw, hat₂'⟩ := exists_adj_leafAtom_eq (γ := γ₂) hy_nc
    have hw2 : w ≠ ℓ₂ := fun h ↦ hys₂ (unique_nbr_eq hℓ₂ (h ▸ hyw.symm) hℓ₂s₂)
    rw [leafAtom_eq_of_adj hv ((glueTrees_adj_inr_inr ℓ₁ ℓ₂ y ⟨w, hw2⟩).mpr hyw), hat₂']
  let e : T ≃g T.map (Fintype.equivFin V).toEmbedding := Iso.map (Fintype.equivFin V) T
  let T_fin := T.map (Fintype.equivFin V).toEmbedding
  obtain ⟨γ', hD', hwd', hleaf'⟩ := hexact ((Iso.isPreDecomposition_iff e γ_glue).mpr hP_glue)
  have h𝒜₂_down : ∀ ⦃A B : Finset U⦄, A ∈ 𝒜 ∪ {Y : Finset U | Y ⊆ X'ᶜ} → B ⊆ A →
      B ∈ 𝒜 ∪ {Y : Finset U | Y ⊆ X'ᶜ} := fun A B hA hBA ↦
    hA.elim (fun h ↦ Or.inl (h𝒜_down h hBA)) fun h ↦ Or.inr (hBA.trans h)
  have hover' : IsOver T_fin γ' (𝒜 ∪ {Y : Finset U | Y ⊆ X'ᶜ}) := by
    rw [isOver_iff]; intro ℓ hℓ; obtain ⟨v, rfl⟩ := e.surjective ℓ
    have hv : (T.neighborSet v).ncard = 1 := by rwa [e.ncard_neighborSet] at hℓ
    have hsub := (hleaf' (e v) hℓ).trans_eq (Iso.leafAtom_eq e γ_glue hv)
    rcases v with x | y
    · exact h𝒜₂_down (Or.inl (hleaf_inl x hv).2) hsub
    · exact h𝒜₂_down (isOver_iff.mp h𝒜₂ y.1 ((hdeg_inr y).symm.trans hv))
        (hsub.trans_eq (hleaf_inr y hv))
  refine ⟨_, T_fin, γ', hD', hover',
    hwd'.trans_lt ((Iso.decompWidth_eq e κ γ_glue).symm ▸ hwd_glue), ?_⟩
  let B' := Finset.univ.filter fun ℓ : Fin (Fintype.card V) ↦
    (T_fin.neighborSet ℓ).ncard = 1 ∧ leafAtom T_fin γ' ℓ ∉ 𝒜
  let B₂ := Finset.univ.filter fun ℓ : Fin m₂ ↦
    (T₂.neighborSet ℓ).ncard = 1 ∧ leafAtom T₂ γ₂ ℓ ∉ 𝒜
  let toB₂ : Fin (Fintype.card V) → Fin m₂ := fun ℓ ↦ match e.symm ℓ with
    | .inr y => y.1 | .inl _ => ℓ₂
  have hmap : ∀ ℓ ∈ B', toB₂ ℓ ∈ B₂.erase ℓ₂ := fun ℓ hℓ ↦ by
    obtain ⟨_, hℓnc, hℓnot⟩ := Finset.mem_filter.mp hℓ
    have hv : (T.neighborSet (e.symm ℓ)).ncard = 1 := by
      rw [← e.ncard_neighborSet (e.symm ℓ), e.apply_symm_apply]; exact hℓnc
    have hsub : leafAtom T_fin γ' ℓ ⊆ leafAtom T γ_glue (e.symm ℓ) := by
      have heq := Iso.leafAtom_eq e γ_glue hv; rw [e.apply_symm_apply] at heq
      exact (hleaf' ℓ hℓnc).trans_eq heq
    cases hv_eq : e.symm ℓ with
    | inl x => exfalso; exact hℓnot (h𝒜_down (hleaf_inl x (hv_eq ▸ hv)).2 (hv_eq ▸ hsub))
    | inr y =>
      have hy_nc : (T₂.neighborSet y.1).ncard = 1 := (hdeg_inr y).symm.trans (hv_eq ▸ hv)
      have hy_eq : leafAtom T γ_glue (.inr y) = leafAtom T₂ γ₂ y.1 := hleaf_inr y (hv_eq ▸ hv)
      have hto : toB₂ ℓ = y.1 := by simp [toB₂, hv_eq]
      rw [hto]; exact Finset.mem_erase.mpr ⟨y.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_nc,
        fun hyA ↦ hℓnot (h𝒜_down hyA (hsub.trans_eq (by rw [hv_eq, hy_eq])))⟩⟩
  have hinj : Set.InjOn toB₂ B' := fun a ha b hb heq ↦ by
    have ha' := (Finset.mem_erase.mp (hmap a ha)).1
    have hb' := (Finset.mem_erase.mp (hmap b hb)).1; dsimp only [toB₂] at heq
    cases ha_eq : e.symm a with
    | inl _ => exact (ha' (by simp [toB₂, ha_eq])).elim
    | inr ya =>
      cases hb_eq : e.symm b with
      | inl _ => exact (hb' (by simp [toB₂, hb_eq])).elim
      | inr yb =>
        simp only [ha_eq, hb_eq] at heq
        exact e.symm.injective
          (ha_eq.trans ((congrArg Sum.inr (Subtype.ext heq)).trans hb_eq.symm))
  have hlt_card := (Finset.card_le_card_of_injOn toB₂ hmap hinj).trans_lt
    (Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ₂, hbad₂⟩))
  have hB'_eq : (B' : Set (Fin (Fintype.card V))) =
      {ℓ | (T_fin.neighborSet ℓ).ncard = 1 ∧ leafAtom T_fin γ' ℓ ∉ 𝒜} := by ext ℓ; simp [B']
  have hB₂_eq : (B₂ : Set (Fin m₂)) =
      {ℓ | (T₂.neighborSet ℓ).ncard = 1 ∧ leafAtom T₂ γ₂ ℓ ∉ 𝒜} := by ext ℓ; simp [B₂]
  rwa [← hB'_eq, ← hB₂_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]

private lemma exists_decomposition_over_of_badSets_ncard [Fintype U] [DecidableEq U]
    {κ : Finset U → ℝ} (hsym : IsSymmetric κ) {k : ℝ} (hk : 0 ≤ k)
    (hexact : ∀ {m : ℕ} {T : SimpleGraph (Fin m)} {γ : Fin m → Fin m → Finset U},
      IsPreDecomposition T γ →
      ∃ γ' : Fin m → Fin m → Finset U,
        IsDecomposition T γ' ∧ decompWidth κ T γ' ≤ decompWidth κ T γ ∧
          ∀ ℓ : Fin m, (T.neighborSet ℓ).ncard = 1 → leafAtom T γ' ℓ ⊆ leafAtom T γ ℓ) :
    ∀ (n : ℕ) (𝒜 : Set (Finset U)),
      (∀ ⦃X Y : Finset U⦄, X ∈ 𝒜 → Y ⊆ X → Y ∈ 𝒜) →
      (∀ x : U, {x} ∈ 𝒜) → (∅ : Finset U) ∈ 𝒜 →
      (¬ ∃ 𝒯, IsTangle κ k 𝒯 ∧ Disjoint 𝒯 𝒜) →
      {X : Finset U | κ X < k ∧ X ∉ 𝒜 ∧ Xᶜ ∉ 𝒜}.ncard ≤ n →
      ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (γ : Fin m → Fin m → Finset U),
        IsDecomposition T γ ∧ IsOver T γ 𝒜 ∧ decompWidth κ T γ < k := by
  classical
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro 𝒜 h𝒜_down h𝒜_single h𝒜_empty hnotT hcard
  by_cases hboth : ∃ X : Finset U, X ∈ 𝒜 ∧ Xᶜ ∈ 𝒜 ∧ κ X < k
  · obtain ⟨X, hX, hXc, hkX⟩ := hboth
    obtain ⟨hD, ha0, ha1, hwd⟩ := pathTwo_decomposition X
    refine ⟨2, pathGraph 2, _, hD, isOver_iff.mpr fun ℓ _ ↦ ?_, by rwa [hwd κ hsym]⟩
    fin_cases ℓ <;> simp [ha0, ha1, hX, hXc]
  · let badSets := Finset.univ.filter fun X : Finset U ↦ κ X < k ∧ X ∉ 𝒜 ∧ Xᶜ ∉ 𝒜
    have hbad_ncard : badSets.card ≤ n := by
      rwa [← Set.ncard_coe_finset, show (badSets : Set (Finset U)) =
        {X : Finset U | κ X < k ∧ X ∉ 𝒜 ∧ Xᶜ ∉ 𝒜} from by ext; simp [badSets]]
    rcases badSets.eq_empty_or_nonempty with hbad_empty | hbad_ne
    · let 𝒴 : Set (Finset U) := {Y : Finset U | Yᶜ ∈ 𝒜 ∧ κ Y < k}
      have hnot_tangle : ¬ IsTangle κ k 𝒴 := fun h𝒯 ↦
        hnotT ⟨𝒴, h𝒯, Set.disjoint_left.mpr fun Y hY hYA ↦ hboth ⟨Y, hYA, hY.1, hY.2⟩⟩
      rw [isTangle_iff] at hnot_tangle
      have h2 : ∀ X : Finset U, κ X < k → X ∈ 𝒴 ∨ Xᶜ ∈ 𝒴 := fun X hXk ↦ by
        have hnot_bad : X ∉ badSets := by rw [hbad_empty]; exact Finset.notMem_empty X
        simp only [badSets, Finset.mem_filter, Finset.mem_univ, true_and, hXk, not_and,
          not_not] at hnot_bad
        by_cases hXA : X ∈ 𝒜
        · exact Or.inr ⟨by simpa using hXA, by rwa [hsym.map_compl]⟩
        · exact Or.inl ⟨hnot_bad hXA, hXk⟩
      have hfail : ¬ ∀ X₁ ∈ 𝒴, ∀ X₂ ∈ 𝒴, ∀ X₃ ∈ 𝒴, (X₁ ∩ X₂ ∩ X₃).Nonempty := fun h3 ↦
        hnot_tangle ⟨hk, fun _ hY ↦ hY.2, h2, h3, fun x hx ↦ hboth ⟨{x}, h𝒜_single x, hx.1, hx.2⟩⟩
      push Not at hfail; obtain ⟨X₁, hX₁, X₂, hX₂, X₃, hX₃, hempty⟩ := hfail
      exact base_claw_decomposition hsym h𝒜_down hexact hX₁.1 hX₂.1 hX₃.1 hX₁.2 hX₂.2 hX₃.2 hempty
    · obtain ⟨X', hX'_mem, hX'_min⟩ := Finset.exists_min_image badSets Finset.card hbad_ne
      obtain ⟨_, hX'_k, hX'_not, hX'c_not⟩ := Finset.mem_filter.mp hX'_mem
      let 𝒜₁ : Set (Finset U) := 𝒜 ∪ {Y : Finset U | Y ⊆ X'}
      let 𝒜₂ : Set (Finset U) := 𝒜 ∪ {Y : Finset U | Y ⊆ X'ᶜ}
      have h𝒜_ext : ∀ (S : Finset U) ⦃A B : Finset U⦄,
          A ∈ 𝒜 ∪ {Y : Finset U | Y ⊆ S} → B ⊆ A → B ∈ 𝒜 ∪ {Y : Finset U | Y ⊆ S} :=
        fun _ _ _ hA hBA ↦ hA.elim (fun h ↦ Or.inl (h𝒜_down h hBA)) fun h ↦ Or.inr (hBA.trans h)
      have hnc_lt : ∀ S ∈ badSets,
          {X : Finset U | κ X < k ∧ X ∉ (𝒜 ∪ {Y | Y ⊆ S}) ∧ Xᶜ ∉ (𝒜 ∪ {Y | Y ⊆ S})}.ncard <
            n := fun S hSmem ↦ by
        refine lt_of_lt_of_le ?_ hbad_ncard
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_lt_ncard ⟨fun Z hZ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hZ.1, fun h ↦ hZ.2.1 (Or.inl h), fun h ↦ hZ.2.2 (Or.inl h)⟩),
          fun hsub ↦ (hsub (Finset.mem_coe.mpr hSmem)).2.1 (Or.inr Finset.Subset.rfl)⟩
          (Set.toFinite _)
      have hX'c_mem : X'ᶜ ∈ badSets := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rwa [hsym.map_compl], hX'c_not, by simpa using hX'_not⟩
      obtain ⟨m₁, T₁, γ₁, hD₁, hO₁, hwd₁⟩ := ih _ (hnc_lt X' hX'_mem)
        𝒜₁ (h𝒜_ext X') (fun x ↦ Or.inl (h𝒜_single x)) (Or.inl h𝒜_empty)
        (fun ⟨𝒯, h𝒯, hdisj⟩ ↦ hnotT ⟨𝒯, h𝒯, hdisj.mono_right Set.subset_union_left⟩) le_rfl
      obtain ⟨m₂, T₂, γ₂, hD₂, hO₂, hwd₂⟩ := ih _ (hnc_lt X'ᶜ hX'c_mem)
        𝒜₂ (h𝒜_ext X'ᶜ) (fun x ↦ Or.inl (h𝒜_single x)) (Or.inl h𝒜_empty)
        (fun ⟨𝒯, h𝒯, hdisj⟩ ↦ hnotT ⟨𝒯, h𝒯, hdisj.mono_right Set.subset_union_left⟩) le_rfl
      by_cases hno_bad₁ : ∀ ℓ : Fin m₁, (T₁.neighborSet ℓ).ncard = 1 → leafAtom T₁ γ₁ ℓ ∈ 𝒜
      · exact ⟨m₁, T₁, γ₁, hD₁, isOver_iff.mpr hno_bad₁, hwd₁⟩
      · push Not at hno_bad₁; obtain ⟨ℓ₁, hℓ₁, hbad₁⟩ := hno_bad₁
        have hbad₁_eq : ∀ ℓ : Fin m₁, (T₁.neighborSet ℓ).ncard = 1 → leafAtom T₁ γ₁ ℓ ∉ 𝒜 →
            leafAtom T₁ γ₁ ℓ = X' := fun ℓ hℓ hnotA ↦ by
          obtain ⟨u, hu, hat⟩ := exists_adj_leafAtom_eq (γ := γ₁) hℓ
          have hsub : leafAtom T₁ γ₁ ℓ ⊆ X' :=
            (isOver_iff.mp hO₁ ℓ hℓ).elim (fun hA ↦ (hnotA hA).elim) id
          have hkc : κ (leafAtom T₁ γ₁ ℓ) < k := hat ▸
            (apply_le_decompWidth_of_isTernaryTree hD₁.isTernaryTree hu.symm).trans_lt hwd₁
          exact Finset.eq_of_subset_of_card_le hsub (hX'_min _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hkc, hnotA,
              fun hcA ↦ hX'c_not (h𝒜_down hcA (Finset.compl_subset_compl.mpr hsub))⟩))
        have hX₁ : leafAtom T₁ γ₁ ℓ₁ = X' := hbad₁_eq ℓ₁ hℓ₁ hbad₁
        have hgood₁ : ∀ ℓ : Fin m₁, (T₁.neighborSet ℓ).ncard = 1 → ℓ ≠ ℓ₁ →
            leafAtom T₁ γ₁ ℓ ∈ 𝒜 := fun ℓ hℓ hne ↦ by
          by_contra hnotA
          have hdisj := hD₁.disjoint_leafAtom_of_ne hℓ hℓ₁ hne
          rw [hbad₁_eq ℓ hℓ hnotA, hX₁, Finset.disjoint_self_iff_empty] at hdisj
          exact hX'_not (hdisj ▸ h𝒜_empty)
        obtain ⟨s₁, hℓ₁s₁, _⟩ := exists_adj_leafAtom_eq (γ := γ₁) hℓ₁
        have hs₁_deg : (T₁.neighborSet s₁).ncard = 3 := by
          rcases hD₁.isTernaryTree.ncard_neighborSet s₁ with hs1 | hs3
          · exfalso
            have hs₁_eq : leafAtom T₁ γ₁ s₁ = X'ᶜ := by
              rw [leafAtom_eq_of_adj hs1 hℓ₁s₁.symm, hD₁.compl_adj hℓ₁s₁.symm,
                ← leafAtom_eq_of_adj (γ := γ₁) hℓ₁ hℓ₁s₁, hX₁]
            exact hX'c_not (hs₁_eq ▸ hgood₁ s₁ hs1 hℓ₁s₁.ne')
          · exact hs3
        suffices hgraft : ∀ (c m : ℕ) (T : SimpleGraph (Fin m)) (γ : Fin m → Fin m → Finset U),
            IsDecomposition T γ → IsOver T γ 𝒜₂ → decompWidth κ T γ < k →
            {ℓ : Fin m | (T.neighborSet ℓ).ncard = 1 ∧ leafAtom T γ ℓ ∉ 𝒜}.ncard ≤ c →
            ∃ (m' : ℕ) (T' : SimpleGraph (Fin m')) (γ' : Fin m' → Fin m' → Finset U),
              IsDecomposition T' γ' ∧ IsOver T' γ' 𝒜 ∧ decompWidth κ T' γ' < k from
          hgraft _ m₂ T₂ γ₂ hD₂ hO₂ hwd₂ le_rfl
        intro c; induction c with
        | zero =>
          intro m T γ hD hO hwd hc
          refine ⟨m, T, γ, hD, isOver_iff.mpr fun ℓ hℓ ↦ ?_, hwd⟩
          by_contra hnotA
          have hpos : 0 < {ℓ : Fin m | (T.neighborSet ℓ).ncard = 1 ∧ leafAtom T γ ℓ ∉ 𝒜}.ncard :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨ℓ, hℓ, hnotA⟩
          omega
        | succ c ihc =>
          intro m T γ hD hO hwd hc
          by_cases hdone : ∀ ℓ : Fin m, (T.neighborSet ℓ).ncard = 1 → leafAtom T γ ℓ ∈ 𝒜
          · exact ⟨m, T, γ, hD, isOver_iff.mpr hdone, hwd⟩
          · push Not at hdone; obtain ⟨ℓ₂, hℓ₂, hbad₂⟩ := hdone
            obtain ⟨m', T', γ', hD', hO', hwd', hlt⟩ := graft_one_bad_leaf hsym h𝒜_down
              h𝒜_empty hexact hX'_not hD₁ hwd₁ hℓ₁ hℓ₁s₁ hX₁ hgood₁ hs₁_deg hD hwd hO hℓ₂ hbad₂
            exact ihc m' T' γ' hD' hO' hwd' (by omega)

/-- **General symmetric tangle--decomposition duality**: if symmetric `κ` admits exactness on
`Fin m` pre-decompositions and `𝒜` is downwards closed containing `∅` and singletons, a
width-`< k` decomposition over `𝒜` (`k ≥ 0`) exists iff no `κ`-tangle of order `k` avoids `𝒜`. -/
theorem duality_over_of_exactness [Fintype U] [DecidableEq U] {κ : Finset U → ℝ}
    (hsym : IsSymmetric κ) {k : ℝ} (hk : 0 ≤ k) {𝒜 : Set (Finset U)}
    (h𝒜_down : ∀ ⦃X Y : Finset U⦄, X ∈ 𝒜 → Y ⊆ X → Y ∈ 𝒜)
    (h𝒜_single : ∀ x : U, {x} ∈ 𝒜) (h𝒜_empty : (∅ : Finset U) ∈ 𝒜)
    (hexact : ∀ {m : ℕ} {T : SimpleGraph (Fin m)} {γ : Fin m → Fin m → Finset U},
      IsPreDecomposition T γ →
      ∃ γ' : Fin m → Fin m → Finset U,
        IsDecomposition T γ' ∧ decompWidth κ T γ' ≤ decompWidth κ T γ ∧
          ∀ ℓ : Fin m, (T.neighborSet ℓ).ncard = 1 → leafAtom T γ' ℓ ⊆ leafAtom T γ ℓ) :
    (∃ (m : ℕ) (T : SimpleGraph (Fin m)) (γ : Fin m → Fin m → Finset U),
      IsDecomposition T γ ∧ IsOver T γ 𝒜 ∧ decompWidth κ T γ < k) ↔
      ¬ ∃ 𝒯, IsTangle κ k 𝒯 ∧ Disjoint 𝒯 𝒜 :=
  ⟨fun ⟨_, _, _, hD, hover, hwd⟩ ⟨_, h𝒯, hdisj⟩ ↦
      h𝒯.not_exists_decomposition_over hD hover hwd hdisj,
    fun hnotT ↦ exists_decomposition_over_of_badSets_ncard hsym hk hexact _ 𝒜 h𝒜_down h𝒜_single
      h𝒜_empty hnotT le_rfl⟩

/-- **Tangle number equals branch-width** when `2 ≤ |U|`, `κ ≥ 0` is symmetric, and every
`Fin m` pre-decomposition refines to a decomposition without increasing width or leaf atoms. -/
theorem tangleNumber_eq_branchWidth_of_exactness [Fintype U] [DecidableEq U]
    (hU : 2 ≤ Fintype.card U) {κ : Finset U → ℝ}
    (hnonneg : ∀ X, 0 ≤ κ X) (hsym : IsSymmetric κ)
    (hexact : ∀ {m : ℕ} {T : SimpleGraph (Fin m)} {γ : Fin m → Fin m → Finset U},
      IsPreDecomposition T γ →
      ∃ γ' : Fin m → Fin m → Finset U,
        IsDecomposition T γ' ∧ decompWidth κ T γ' ≤ decompWidth κ T γ ∧
          ∀ ℓ : Fin m, (T.neighborSet ℓ).ncard = 1 → leafAtom T γ' ℓ ⊆ leafAtom T γ ℓ) :
    (tangleNumber κ : WithTop ℝ) = branchWidth κ := by
  classical
  obtain ⟨m₀, T₀, γ₀, hB₀, hbw₀⟩ := (isLeast_branchWidth_of_two_le κ hU).1
  rw [← hbw₀, WithTop.coe_inj]
  let W₀ := decompWidth κ T₀ γ₀; let 𝒜 : Set (Finset U) := {X : Finset U | X.card ≤ 1}
  have h𝒜_down : ∀ ⦃X Y : Finset U⦄, X ∈ 𝒜 → Y ⊆ X → Y ∈ 𝒜 := fun _ _ hX hYX ↦
    (Finset.card_le_card hYX).trans hX
  have h𝒜_single : ∀ x : U, {x} ∈ 𝒜 := fun x ↦ by simp [𝒜]
  have h𝒜_empty : (∅ : Finset U) ∈ 𝒜 := by simp [𝒜]
  have hdisj_tangle : ∀ {k : ℝ} {𝒯 : Set (Finset U)}, IsTangle κ k 𝒯 → Disjoint 𝒯 𝒜 := by
    intro k 𝒯 h𝒯; rw [Set.disjoint_left]; intro X hXT hXA
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hXA : X.card ≤ 1) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0] at hXT; exact h𝒯.notMem_empty hXT
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1; exact h𝒯.singleton_notMem x hXT
  refine le_antisymm ?_ ?_
  · by_contra hlt; push Not at hlt; obtain ⟨⟨_, 𝒯, h𝒯⟩, _⟩ := isGreatest_tangleNumber hnonneg
    exact h𝒯.not_exists_decomposition_over hB₀.isDecomposition
      (hB₀.isOver_singletons.mono fun X hX ↦ by rcases hX with ⟨x, rfl⟩; exact h𝒜_single x)
      hlt (hdisj_tangle h𝒯)
  · by_contra hlt; push Not at hlt
    have hk0 : 0 ≤ W₀ := (tangleNumber_nonneg hnonneg).trans hlt.le
    have hnotT : ¬ ∃ 𝒯, IsTangle κ W₀ 𝒯 ∧ Disjoint 𝒯 𝒜 := fun ⟨_, h𝒯, _⟩ ↦
      hlt.not_ge (h𝒯.order_le_tangleNumber hnonneg)
    obtain ⟨m, T, γ, hD, hO, hwd⟩ := (duality_over_of_exactness hsym hk0 h𝒜_down h𝒜_single
      h𝒜_empty hexact).mpr hnotT
    obtain ⟨m', T', γ', hB', _, hwd'⟩ :=
      hD.exists_branchDecomposition_of_card_le_one hU fun ℓ hℓ ↦ isOver_iff.mp hO ℓ hℓ
    have hle := branchWidth_le (κ := κ) hB'; rw [← hbw₀, WithTop.coe_le_coe] at hle
    exact (hle.trans (hwd' κ)).not_gt hwd

end Duality

/-! ### 3. Maximum-Submodular and Submodular Duality Theorems -/

section SpecificDualities

variable {U : Type*}

/-- **Maximum-submodular duality**: for symmetric maximum-submodular `κ`, downwards closed `𝒜`
with `∅ ∈ 𝒜` and `{x} ∈ 𝒜`, a width-`< k` decomposition over `𝒜` (`k ≥ 0`) exists iff no
`κ`-tangle of order `k` avoids `𝒜`. -/
theorem duality_maxSubmodular [Fintype U] [DecidableEq U] {κ : Finset U → ℝ}
    (hsym : IsSymmetric κ) (hmax : IsMaxSubmodular κ) {k : ℝ} (hk : 0 ≤ k)
    {𝒜 : Set (Finset U)} (h𝒜_down : ∀ ⦃X Y : Finset U⦄, X ∈ 𝒜 → Y ⊆ X → Y ∈ 𝒜)
    (h𝒜_single : ∀ x : U, {x} ∈ 𝒜) (h𝒜_empty : (∅ : Finset U) ∈ 𝒜) :
    (∃ (m : ℕ) (T : SimpleGraph (Fin m)) (γ : Fin m → Fin m → Finset U),
      IsDecomposition T γ ∧ IsOver T γ 𝒜 ∧ decompWidth κ T γ < k) ↔
      ¬ ∃ 𝒯, IsTangle κ k 𝒯 ∧ Disjoint 𝒯 𝒜 :=
  duality_over_of_exactness hsym hk h𝒜_down h𝒜_single h𝒜_empty
    (fun {_ _ _} hP ↦ hmax.exists_decomposition_of_isPreDecomposition hsym hP)

/-- **Maximum-submodular duality on nonempty universes** (`∅ ∈ 𝒜` from singletons). -/
theorem duality_maxSubmodular_of_nonempty [Fintype U] [DecidableEq U] [Nonempty U]
    {κ : Finset U → ℝ} (hsym : IsSymmetric κ) (hmax : IsMaxSubmodular κ) {k : ℝ} (hk : 0 ≤ k)
    {𝒜 : Set (Finset U)} (h𝒜_down : ∀ ⦃X Y : Finset U⦄, X ∈ 𝒜 → Y ⊆ X → Y ∈ 𝒜)
    (h𝒜_single : ∀ x : U, {x} ∈ 𝒜) :
    (∃ (m : ℕ) (T : SimpleGraph (Fin m)) (γ : Fin m → Fin m → Finset U),
      IsDecomposition T γ ∧ IsOver T γ 𝒜 ∧ decompWidth κ T γ < k) ↔
      ¬ ∃ 𝒯, IsTangle κ k 𝒯 ∧ Disjoint 𝒯 𝒜 :=
  duality_maxSubmodular hsym hmax hk h𝒜_down h𝒜_single
    (h𝒜_down (h𝒜_single (‹Nonempty U›.some)) (Finset.empty_subset _))

/-- Equality `tangleNumber κ = branchWidth κ` for symmetric max-submodular `κ ≥ 0`. -/
theorem tangleNumber_eq_branchWidth_of_isMaxSubmodular [Fintype U] [DecidableEq U]
    (hU : 2 ≤ Fintype.card U) {κ : Finset U → ℝ} (hnonneg : ∀ X, 0 ≤ κ X)
    (hsym : IsSymmetric κ) (hmax : IsMaxSubmodular κ) :
    (tangleNumber κ : WithTop ℝ) = branchWidth κ :=
  tangleNumber_eq_branchWidth_of_exactness hU hnonneg hsym
    (fun {_ _ _} hP ↦ hmax.exists_decomposition_of_isPreDecomposition hsym hP)

/-- **Submodular duality**: for symmetric submodular `κ` and downwards closed `𝒜` with `∅ ∈ 𝒜`
and singletons in `𝒜`, a width-`< k` decomposition over `𝒜` (`k ≥ 0`) exists iff no `κ`-tangle
of order `k` avoids `𝒜`. -/
theorem duality_submodular [Fintype U] [DecidableEq U] {κ : Finset U → ℝ}
    (hsym : IsSymmetric κ) (hsub : TauCeti.IsSubmodular κ) {k : ℝ} (hk : 0 ≤ k)
    {𝒜 : Set (Finset U)} (h𝒜_down : ∀ ⦃X Y : Finset U⦄, X ∈ 𝒜 → Y ⊆ X → Y ∈ 𝒜)
    (h𝒜_single : ∀ x : U, {x} ∈ 𝒜) (h𝒜_empty : (∅ : Finset U) ∈ 𝒜) :
    (∃ (m : ℕ) (T : SimpleGraph (Fin m)) (γ : Fin m → Fin m → Finset U),
      IsDecomposition T γ ∧ IsOver T γ 𝒜 ∧ decompWidth κ T γ < k) ↔
      ¬ ∃ 𝒯, IsTangle κ k 𝒯 ∧ Disjoint 𝒯 𝒜 :=
  duality_over_of_exactness hsym hk h𝒜_down h𝒜_single h𝒜_empty
    (fun {_ _ _} hP ↦ IsSubmodular.exists_decomposition_of_isPreDecomposition hsym hsub hP)

/-- **Submodular duality on nonempty universes** (`∅ ∈ 𝒜` from singletons). -/
theorem duality_submodular_of_nonempty [Fintype U] [DecidableEq U] [Nonempty U]
    {κ : Finset U → ℝ} (hsym : IsSymmetric κ) (hsub : TauCeti.IsSubmodular κ)
    {k : ℝ} (hk : 0 ≤ k) {𝒜 : Set (Finset U)}
    (h𝒜_down : ∀ ⦃X Y : Finset U⦄, X ∈ 𝒜 → Y ⊆ X → Y ∈ 𝒜)
    (h𝒜_single : ∀ x : U, {x} ∈ 𝒜) :
    (∃ (m : ℕ) (T : SimpleGraph (Fin m)) (γ : Fin m → Fin m → Finset U),
      IsDecomposition T γ ∧ IsOver T γ 𝒜 ∧ decompWidth κ T γ < k) ↔
      ¬ ∃ 𝒯, IsTangle κ k 𝒯 ∧ Disjoint 𝒯 𝒜 :=
  duality_submodular hsym hsub hk h𝒜_down h𝒜_single
    (h𝒜_down (h𝒜_single (‹Nonempty U›.some)) (Finset.empty_subset _))

/-- Equality `tangleNumber κ = branchWidth κ` for symmetric submodular `κ ≥ 0`. -/
theorem tangleNumber_eq_branchWidth_of_isSubmodular [Fintype U] [DecidableEq U]
    (hU : 2 ≤ Fintype.card U) {κ : Finset U → ℝ} (hnonneg : ∀ X, 0 ≤ κ X)
    (hsym : IsSymmetric κ) (hsub : TauCeti.IsSubmodular κ) :
    (tangleNumber κ : WithTop ℝ) = branchWidth κ :=
  tangleNumber_eq_branchWidth_of_exactness hU hnonneg hsym
    (fun {_ _ _} hP ↦ IsSubmodular.exists_decomposition_of_isPreDecomposition hsym hsub hP)

end SpecificDualities

/-! ### 4. Sharpness and Concrete Witnesses -/

section Witnesses

/-- When `|U| ≤ 1`, `branchWidth κ = ⊤` while `tangleNumber κ` is finite, so they differ. -/
theorem tangleNumber_ne_branchWidth_of_card_le_one {U : Type*} [Fintype U] [DecidableEq U]
    (κ : Finset U → ℝ) (hU : Fintype.card U ≤ 1) :
    (tangleNumber κ : WithTop ℝ) ≠ branchWidth κ := by
  rw [branchWidth_eq_top_of_card_le_one κ hU]; exact WithTop.coe_ne_top

/-- Sharpness witnesses for `0 ≤ k` (`Fin 2`, `κ ≡ 0`, `k = -1`) and `∅ ∈ 𝒜` (`Empty`). -/
theorem duality_sharpness_witnesses :
    (let κ : Finset (Fin 2) → ℝ := fun _ ↦ 0
     IsSymmetric κ ∧ IsMaxSubmodular κ ∧ TauCeti.IsSubmodular κ ∧
       (¬ ∃ 𝒯, IsTangle κ (-1) 𝒯 ∧ Disjoint 𝒯 Set.univ) ∧
       ¬ ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (γ : Fin m → Fin m → Finset (Fin 2)),
         IsDecomposition T γ ∧ IsOver T γ Set.univ ∧ decompWidth κ T γ < -1) ∧
    (let κ : Finset Empty → ℝ := fun _ ↦ 0
     IsSymmetric κ ∧ IsMaxSubmodular κ ∧ TauCeti.IsSubmodular κ ∧
       (∀ ⦃X Y : Finset Empty⦄, X ∈ (∅ : Set (Finset Empty)) → Y ⊆ X →
         Y ∈ (∅ : Set (Finset Empty))) ∧
       (∀ x : Empty, {x} ∈ (∅ : Set (Finset Empty))) ∧
       (¬ ∃ 𝒯, IsTangle κ 1 𝒯 ∧ Disjoint 𝒯 ∅) ∧
       ¬ ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (γ : Fin m → Fin m → Finset Empty),
         IsDecomposition T γ ∧ IsOver T γ ∅ ∧ decompWidth κ T γ < 1) := by
  refine ⟨⟨isSymmetric_iff.mpr fun _ ↦ rfl, fun _ _ ↦ le_rfl,
      (TauCeti.isSubmodular_def _).mpr fun _ _ ↦ le_rfl,
      fun ⟨_, h𝒯, _⟩ ↦ by linarith [h𝒯.order_nonneg], fun ⟨_, _, _, hD, _, hwd⟩ ↦ ?_⟩,
    ⟨isSymmetric_iff.mpr fun _ ↦ rfl, fun _ _ ↦ le_rfl,
      (TauCeti.isSubmodular_def _).mpr fun _ _ ↦ le_rfl, fun _ _ h ↦ h.elim, fun x ↦ x.elim,
      fun ⟨_, h𝒯, _⟩ ↦ h𝒯.notMem_empty
        ((Finset.univ_eq_empty : (Finset.univ : Finset Empty) = ∅) ▸
          h𝒯.univ_mem_of_lt (by norm_num)),
      fun ⟨_, _, _, hD, hover, _⟩ ↦
        let ⟨ℓ, hℓ⟩ := hD.isTernaryTree.exists_leaf; isOver_iff.mp hover ℓ hℓ⟩⟩
  obtain ⟨s, t, hst⟩ := hD.isTernaryTree.exists_adj
  have := (apply_le_decompWidth_of_isTernaryTree hD.isTernaryTree hst).trans_lt hwd
  norm_num at this

private noncomputable def twoLevelMaxSubmod (X : Finset (Fin 4)) : ℝ :=
  if X = ∅ ∨ X = Finset.univ then 0
  else if (0 ∈ X ↔ 1 ∈ X) ∧ (2 ∈ X ↔ 3 ∈ X) then 1 else 2

private lemma twoLevelMaxSubmod_le_two (Z : Finset (Fin 4)) : twoLevelMaxSubmod Z ≤ 2 := by
  dsimp only [twoLevelMaxSubmod]; split_ifs <;> norm_num

private lemma twoLevelMaxSubmod_eq_one {Z : Finset (Fin 4)}
    (h0 : ¬ (Z = ∅ ∨ Z = Finset.univ)) (h1 : (0 ∈ Z ↔ 1 ∈ Z) ∧ (2 ∈ Z ↔ 3 ∈ Z)) :
    twoLevelMaxSubmod Z = 1 := by dsimp only [twoLevelMaxSubmod]; split_ifs; rfl

private lemma twoLevelMaxSubmod_eq_two {Z : Finset (Fin 4)}
    (h0 : ¬ (Z = ∅ ∨ Z = Finset.univ)) (h1 : ¬ ((0 ∈ Z ↔ 1 ∈ Z) ∧ (2 ∈ Z ↔ 3 ∈ Z))) :
    twoLevelMaxSubmod Z = 2 := by dsimp only [twoLevelMaxSubmod]; split_ifs; rfl

/-- Concrete two-level maximum-submodular (non-submodular) symmetric nonnegative function on
`Fin 4` with `tangleNumber κ = 2` and `branchWidth κ = 2`. -/
theorem exists_maxSubmodular_tangleNumber_eq_branchWidth_fin_four :
    ∃ κ : Finset (Fin 4) → ℝ,
      IsSymmetric κ ∧ IsMaxSubmodular κ ∧ ¬ TauCeti.IsSubmodular κ ∧
        (tangleNumber κ : WithTop ℝ) = branchWidth κ ∧
        tangleNumber κ = 2 ∧ branchWidth κ = (2 : ℝ) := by
  have hsym : IsSymmetric twoLevelMaxSubmod := isSymmetric_iff.mpr fun X ↦ by
    dsimp only [twoLevelMaxSubmod]
    simp only [Finset.compl_eq_empty_iff, Finset.compl_eq_univ_iff, Finset.mem_compl, not_iff_not,
      or_comm]
  have hmax : IsMaxSubmodular twoLevelMaxSubmod := fun X Y ↦ by
    by_cases hX0 : X = ∅ ∨ X = Finset.univ
    · rcases hX0 with rfl | rfl
      · rw [Finset.empty_inter, Finset.empty_union, max_comm]
      · rw [Finset.univ_inter, show Finset.univ ∪ Y = Finset.univ from top_sup_eq Y, max_comm]
    by_cases hY0 : Y = ∅ ∨ Y = Finset.univ
    · rcases hY0 with rfl | rfl
      · rw [Finset.inter_empty, Finset.union_empty, max_comm]
      · rw [Finset.inter_univ, show X ∪ Finset.univ = Finset.univ from sup_top_eq X, max_comm]
    by_cases hXp : (0 ∈ X ↔ 1 ∈ X) ∧ (2 ∈ X ↔ 3 ∈ X)
    · by_cases hYp : (0 ∈ Y ↔ 1 ∈ Y) ∧ (2 ∈ Y ↔ 3 ∈ Y)
      · have hle1 : ∀ Z : Finset (Fin 4), ((0 ∈ Z ↔ 1 ∈ Z) ∧ (2 ∈ Z ↔ 3 ∈ Z)) →
            twoLevelMaxSubmod Z ≤ 1 := fun Z hZ ↦ by
          dsimp only [twoLevelMaxSubmod]; split_ifs <;> norm_num
        have hi : (0 ∈ X ∩ Y ↔ 1 ∈ X ∩ Y) ∧ (2 ∈ X ∩ Y ↔ 3 ∈ X ∩ Y) := by
          simp only [Finset.mem_inter]; exact ⟨and_congr hXp.1 hYp.1, and_congr hXp.2 hYp.2⟩
        have hu : (0 ∈ X ∪ Y ↔ 1 ∈ X ∪ Y) ∧ (2 ∈ X ∪ Y ↔ 3 ∈ X ∪ Y) := by
          simp only [Finset.mem_union]; exact ⟨or_congr hXp.1 hYp.1, or_congr hXp.2 hYp.2⟩
        rw [twoLevelMaxSubmod_eq_one hX0 hXp, twoLevelMaxSubmod_eq_one hY0 hYp, max_self]
        exact max_le (hle1 _ hi) (hle1 _ hu)
      · exact (max_le (twoLevelMaxSubmod_le_two _) (twoLevelMaxSubmod_le_two _)).trans
          ((twoLevelMaxSubmod_eq_two hY0 hYp) ▸ le_max_right _ _)
    · exact (max_le (twoLevelMaxSubmod_le_two _) (twoLevelMaxSubmod_le_two _)).trans
        ((twoLevelMaxSubmod_eq_two hX0 hXp) ▸ le_max_left _ _)
  have hnonneg : ∀ X : Finset (Fin 4), 0 ≤ twoLevelMaxSubmod X := fun X ↦ by
    dsimp only [twoLevelMaxSubmod]; split_ifs <;> norm_num
  have hnot_sub : ¬ TauCeti.IsSubmodular twoLevelMaxSubmod := fun hsub ↦ by
    have hineq := hsub.apply ({0, 1} : Finset (Fin 4)) {0, 2}
    change twoLevelMaxSubmod ({0, 1} ∪ {0, 2}) + twoLevelMaxSubmod ({0, 1} ∩ {0, 2}) ≤
      twoLevelMaxSubmod {0, 1} + twoLevelMaxSubmod {0, 2} at hineq
    rw [show ({0, 1} : Finset (Fin 4)) ∪ {0, 2} = {0, 1, 2} from by decide,
      show ({0, 1} : Finset (Fin 4)) ∩ {0, 2} = {0} from by decide,
      twoLevelMaxSubmod_eq_two (Z := ({0, 1, 2} : Finset (Fin 4))) (by decide) (by decide),
      twoLevelMaxSubmod_eq_two (Z := ({0} : Finset (Fin 4))) (by decide) (by decide),
      twoLevelMaxSubmod_eq_one (Z := ({0, 1} : Finset (Fin 4))) (by decide) (by decide),
      twoLevelMaxSubmod_eq_two (Z := ({0, 2} : Finset (Fin 4))) (by decide) (by decide)] at hineq
    norm_num at hineq
  have ht2 : IsTangle twoLevelMaxSubmod 2 {({0, 1} : Finset (Fin 4)), Finset.univ} := by
    rw [isTangle_iff]; refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
    · rintro X (rfl | rfl)
      · rw [twoLevelMaxSubmod_eq_one (by decide) (by decide)]; norm_num
      · simp [twoLevelMaxSubmod]
    · intro X hX; dsimp only [twoLevelMaxSubmod] at hX
      split_ifs at hX with h0 h1
      · rcases h0 with rfl | rfl <;> [exact Or.inr (by simp); exact Or.inl (by simp)]
      · by_cases ha : (0 : Fin 4) ∈ X <;> by_cases hb : (2 : Fin 4) ∈ X
        · exact Or.inl (by rw [show X = Finset.univ by ext c; fin_cases c <;> simp_all]; simp)
        · exact Or.inl (by rw [show X = {0, 1} by ext c; fin_cases c <;> simp_all]; simp)
        · exact Or.inr (by rw [show X = {2, 3} by ext c; fin_cases c <;> simp_all,
            show ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} from by decide]; simp)
        · exact Or.inr (by rw [show X = ∅ by ext c; fin_cases c <;> simp_all]; simp)
      · norm_num at hX
    · rintro X₁ (rfl | rfl) X₂ (rfl | rfl) X₃ (rfl | rfl) <;> exact ⟨0, by simp⟩
    · rintro x (h | h)
      · exact (by fin_cases x <;> decide : ({x} : Finset (Fin 4)) ≠ {0, 1}) h
      · exact (by fin_cases x <;> decide : ({x} : Finset (Fin 4)) ≠ Finset.univ) h
  have htn : tangleNumber twoLevelMaxSubmod = 2 := le_antisymm
    ((tangleNumber_le_max hnonneg).trans
      (Finset.sup'_le _ _ fun X _ ↦ twoLevelMaxSubmod_le_two X))
    (ht2.order_le_tangleNumber hnonneg)
  have hbw := tangleNumber_eq_branchWidth_of_isMaxSubmodular (by decide) hnonneg hsym hmax
  exact ⟨twoLevelMaxSubmod, hsym, hmax, hnot_sub, hbw, htn, by rw [← hbw, htn]⟩

/-- Concrete submodular connectivity witness on `Fin 4` realizing `tangleNumber κ = 2` and
`branchWidth κ = 2`. -/
theorem exists_submodular_tangleNumber_eq_branchWidth :
    ∃ κ : Finset (Fin 4) → ℝ,
      IsSubmodularConnectivity κ ∧ (tangleNumber κ : WithTop ℝ) = branchWidth κ ∧
        tangleNumber κ = 2 ∧ branchWidth κ = (2 : ℝ) := by
  obtain ⟨κ, _, hκ, _, ht⟩ := exists_isTangle_and_tangleNumber_eq_two
  have hbw :=
    tangleNumber_eq_branchWidth_of_isSubmodular (by decide) hκ.nonneg hκ.isSymmetric hκ.submodular
  exact ⟨κ, hκ, hbw, ht, by rw [← hbw, ht]⟩

end Witnesses

end Connectivity
