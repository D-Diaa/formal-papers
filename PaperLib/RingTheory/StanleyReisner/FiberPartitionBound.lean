module

public import PaperLib.RingTheory.StanleyReisner.MaximalStanleyDepth

/-!
# Popescu's Fiber-Partition Lower Bound on Stanley Depth

Coordinate-splitting assembly of exponent cone partitions and Popescu's fiber-partition lower
bound (`coordDecomposition_le_stanleyDepth`) for the Stanley depth of an intersection of coordinate
prime ideals along a distinguished minimal prime component, together with its specialization under
triple-union coverage (`coordDecomposition_le_stanleyDepth_of_triple_cover`), proved under standard
Lean axioms.

## Main declarations

- `MvPolynomial.coordDecomposition_le_stanleyDepth`: partitioning the exponent set of
  `I = ⨅ i : Fin s, coordVarIdeal K (A i)` by the vanishing locus `τ(γ)` inside a distinguished
  component `A p₀` bounds `stanleyDepth I` below by the minimum of the `A p₀`-projection term and
  the `τ`-fiber products `sdepth(J_τ) + sdepth(L_τ)`.
- `MvPolynomial.coordDecomposition_le_stanleyDepth_of_triple_cover`: whenever every three distinct
  prime supports cover all variables, every nontrivial fiber satisfies `τ.card = 1 ∨ τ.card = 2`.
-/

public section

namespace MvPolynomial

section FiberPartitionBound

private lemma memExponentCone_domCongr_symm_iff {τ₁ τ₂ : Type*} (e : τ₁ ≃ τ₂)
    {α : τ₂ →₀ ℕ} {Z : Finset τ₂} {δ : τ₁ →₀ ℕ} :
    MemExponentCone ((Finsupp.domCongr e).symm α) (Z.map e.symm.toEmbedding) δ ↔
      MemExponentCone α Z (Finsupp.domCongr e δ) := by
  rw [memExponentCone_iff, memExponentCone_iff, Finsupp.le_def, Finsupp.le_def]
  have h1 : ∀ t : τ₁, ((Finsupp.domCongr e).symm α) t = α (e t) := fun t ↦ by
    change (Finsupp.equivMapDomain e.symm α) t = α (e t)
    rw [Finsupp.equivMapDomain_apply, e.symm_symm]
  have h2 : ∀ t : τ₁, (Finsupp.domCongr e δ) (e t) = δ t := fun t ↦ by
    change (Finsupp.equivMapDomain e δ) (e t) = δ t
    rw [Finsupp.equivMapDomain_apply, e.symm_apply_apply]
  refine and_congr (e.forall_congr fun t ↦ by rw [h1 t, h2 t]) (e.forall_congr fun t ↦ ?_)
  refine imp_congr (by rw [h1 t, h2 t])
    ⟨fun hm ↦ ?_, fun h ↦ Finset.mem_map.mpr ⟨e t, h, e.symm_apply_apply t⟩⟩
  obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp hm
  have heq := congrArg e hae
  rw [Equiv.toEmbedding_apply, e.apply_symm_apply] at heq
  exact heq ▸ ha

private lemma isExponentConePartition_domCongr {τ₁ τ₂ : Type*} (e : τ₁ ≃ τ₂)
    {E : Set (τ₂ →₀ ℕ)} {r : ℕ} {α : Fin r → (τ₂ →₀ ℕ)} {Z : Fin r → Finset τ₂}
    (hP : IsExponentConePartition E α Z) :
    IsExponentConePartition {δ : τ₁ →₀ ℕ | Finsupp.domCongr e δ ∈ E}
      (fun i ↦ (Finsupp.domCongr e).symm (α i)) (fun i ↦ (Z i).map e.symm.toEmbedding) := by
  refine ⟨fun i δ hcone ↦ hP.1 i _ ((memExponentCone_domCongr_symm_iff e).mp hcone),
    fun δ hδ ↦ ?_⟩
  obtain ⟨i, hi, huniq⟩ := hP.2 (Finsupp.domCongr e δ) hδ
  exact ⟨i, (memExponentCone_domCongr_symm_iff e).mpr hi, fun j hj ↦
    huniq j ((memExponentCone_domCongr_symm_iff e).mp hj)⟩

private lemma isExponentConePartition_coord_split {σ : Type*}
    (V B : Set σ) (hdisj_VB : Disjoint V B)
    {E₁ : Set (↥V →₀ ℕ)} {E₂ : Set (↥(V ∪ B)ᶜ →₀ ℕ)}
    {r₁ r₂ : ℕ} {α₁ : Fin r₁ → (↥V →₀ ℕ)} {Z₁ : Fin r₁ → Finset ↥V}
    {α₂ : Fin r₂ → (↥(V ∪ B)ᶜ →₀ ℕ)} {Z₂ : Fin r₂ → Finset ↥(V ∪ B)ᶜ}
    (hP₁ : IsExponentConePartition E₁ α₁ Z₁) (hP₂ : IsExponentConePartition E₂ α₂ Z₂) :
    ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
      IsExponentConePartition
        {γ : σ →₀ ℕ | (∀ u ∈ B, γ u = 0) ∧
          γ.subtypeDomain (· ∈ V) ∈ E₁ ∧ γ.subtypeDomain (· ∈ (V ∪ B)ᶜ) ∈ E₂} α Z ∧
        decompStanleyDepth Z = decompStanleyDepth Z₁ + decompStanleyDepth Z₂ := by
  classical
  let _ : DecidablePred (· ∈ (V ∪ B : Set σ)) := Classical.decPred _
  let p₁ : ↥(V ∪ B : Set σ) → Prop := fun x ↦ x.1 ∈ V
  let _ : DecidablePred p₁ := Classical.decPred _
  let eV : {x : ↥(V ∪ B : Set σ) // p₁ x} ≃ ↥V :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, Or.inl x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let domV := (Finsupp.domCongr eV : ({x : ↥(V ∪ B : Set σ) // p₁ x} →₀ ℕ) ≃+ (↥V →₀ ℕ))
  have hPV : IsExponentConePartition {δ : {x : ↥(V ∪ B : Set σ) // p₁ x} →₀ ℕ | domV δ ∈ E₁}
      (fun i ↦ domV.symm (α₁ i)) (fun i ↦ (Z₁ i).map eV.symm.toEmbedding) :=
    isExponentConePartition_domCongr eV hP₁
  have hPB : IsExponentConePartition
      ({0} : Set ({x : ↥(V ∪ B : Set σ) // ¬ p₁ x} →₀ ℕ))
      ![(0 : {x : ↥(V ∪ B : Set σ) // ¬ p₁ x} →₀ ℕ)] ![∅] := by
    refine ⟨fun i δ hcone ↦ ?_, fun δ hδ ↦ ?_⟩
    · rw [Fin.eq_zero i] at hcone
      have h0 : δ = 0 := by
        ext x; by_contra hne
        have hmem := (memExponentCone_iff.mp hcone).2 x (by simpa using Nat.pos_of_ne_zero hne)
        simp at hmem
      simp [h0]
    · simp only [Set.mem_singleton_iff] at hδ
      subst hδ
      exact ⟨0, memExponentCone_iff.mpr ⟨le_rfl, fun _ h ↦ absurd h (lt_irrefl _)⟩,
        fun j _ ↦ Fin.eq_zero j⟩
  obtain ⟨hPVB, hdepVB⟩ := hPV.piecewise p₁ hPB
  have hdepB0 : decompStanleyDepth (σ := {x : ↥(V ∪ B : Set σ) // ¬ p₁ x}) ![∅] = 0 := by
    simp
  have hZ₁_map : decompStanleyDepth (fun i ↦ (Z₁ i).map eV.symm.toEmbedding) =
      decompStanleyDepth Z₁ := by simp [decompStanleyDepth_def]
  rw [hdepB0, hZ₁_map, add_zero] at hdepVB
  obtain ⟨hP_all, hdep_all⟩ := hPVB.piecewise (· ∈ V ∪ B) hP₂
  have hE_eq : {γ : σ →₀ ℕ |
      γ.subtypeDomain (· ∈ V ∪ B) ∈ {γ : ↥(V ∪ B : Set σ) →₀ ℕ |
        γ.subtypeDomain p₁ ∈ {δ : {x : ↥(V ∪ B : Set σ) // p₁ x} →₀ ℕ | domV δ ∈ E₁} ∧
        γ.subtypeDomain (¬ p₁ ·) ∈ ({0} : Set _)} ∧
      γ.subtypeDomain (· ∉ V ∪ B) ∈ E₂} =
      {γ : σ →₀ ℕ | (∀ u ∈ B, γ u = 0) ∧
        γ.subtypeDomain (· ∈ V) ∈ E₁ ∧ γ.subtypeDomain (· ∈ (V ∪ B)ᶜ) ∈ E₂} := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have hdom_eq : domV ((γ.subtypeDomain (· ∈ V ∪ B)).subtypeDomain p₁) =
        γ.subtypeDomain (· ∈ V) := by
      ext ⟨v, hv⟩; rfl
    have hB_iff : (γ.subtypeDomain (· ∈ V ∪ B)).subtypeDomain (¬ p₁ ·) = 0 ↔
        ∀ u ∈ B, γ u = 0 := by
      refine ⟨fun h u hu ↦ ?_, fun h ↦ ?_⟩
      · have huV : u ∉ V := fun hV ↦ Set.disjoint_left.mp hdisj_VB hV hu
        exact congrArg (fun f : {x : ↥(V ∪ B : Set σ) // ¬ p₁ x} →₀ ℕ ↦
          f ⟨⟨u, Or.inr hu⟩, huV⟩) h
      · ext ⟨⟨u, hu⟩, huV⟩
        exact h u (hu.resolve_left huV)
    have hC_eq : γ.subtypeDomain (· ∉ V ∪ B) = γ.subtypeDomain (· ∈ (V ∪ B)ᶜ) := rfl
    rw [hdom_eq, hB_iff, hC_eq]
    tauto
  rw [hE_eq] at hP_all
  rw [hdepVB] at hdep_all
  exact ⟨_, _, _, hP_all, hdep_all⟩

private lemma monomial_one_mem_biInf_coordVarIdeal_iff {K σ α : Type*} [Field K]
    {P : Set α} {A : α → Set σ} {γ : σ →₀ ℕ} :
    monomial γ (1 : K) ∈ (⨅ (i : α) (_ : i ∈ P), coordVarIdeal K (A i)) ↔
      ∀ i ∈ P, ∃ u ∈ A i, 0 < γ u := by
  classical
  rw [Ideal.mem_iInf]
  refine forall_congr' fun i ↦ ?_
  rw [Ideal.mem_iInf]
  refine forall_congr' fun _ ↦ ?_
  rw [mem_coordVarIdeal_iff, support_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ Nat.pos_iff_ne_zero.symm

/-- **Popescu's fiber-partition lower bound**: for an intersection
`I = ⨅ i : Fin s, coordVarIdeal K (A i)` and a chosen index `p₀ : Fin s`, partitioning `E(I)`
by the set `τ(γ)` of indices `j ≠ p₀` where `γ` vanishes on `A p₀ ∩ A j` bounds `stanleyDepth I`
from below by `min (A₀, inf_{τ} A_τ)`. -/
theorem coordDecomposition_le_stanleyDepth {K σ : Type*} [Field K] [Finite σ]
    {s : ℕ} (p₀ : Fin s) {A : Fin s → Set σ}
    (I : Ideal (MvPolynomial σ K)) (hI : I = ⨅ i : Fin s, coordVarIdeal K (A i))
    (I₀ : Ideal (MvPolynomial ↥(A p₀) K))
    (hI₀ : I₀ = Ideal.comap (rename (Subtype.val : ↥(A p₀) → σ)).toRingHom I)
    (d : ℕ∞)
    (hd₀ : I₀ ≠ ⊥ → d ≤ stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥(A p₀))
      (I₀ : Submodule (MvPolynomial ↥(A p₀) K) (MvPolynomial ↥(A p₀) K))) +
      (Nat.card ↥(A p₀)ᶜ : ℕ∞))
    (hd_tau : ∀ τ : Finset (Fin s), p₀ ∉ τ → τ.Nonempty →
      let Vτ : Set σ := {u ∈ A p₀ | ∀ j ∈ τ, u ∉ A j}
      let Jτ : Ideal (MvPolynomial ↥Vτ K) :=
        ⨅ (e : Fin s) (_ : e ∉ τ), coordVarIdeal K {v : ↥Vτ | v.1 ∈ A e}
      let Lτ : Ideal (MvPolynomial ↥(A p₀)ᶜ K) :=
        ⨅ j ∈ τ, coordVarIdeal K {u : ↥(A p₀)ᶜ | u.1 ∈ A j}
      Jτ ≠ ⊥ → Lτ ≠ ⊥ →
      d ≤ stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥Vτ)
          (Jτ : Submodule (MvPolynomial ↥Vτ K) (MvPolynomial ↥Vτ K))) +
        stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥(A p₀)ᶜ)
          (Lτ : Submodule (MvPolynomial ↥(A p₀)ᶜ K) (MvPolynomial ↥(A p₀)ᶜ K)))) :
    d ≤ stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
      (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  classical
  have _ := Fintype.ofFinite σ
  have hI_mon : IsMonomialIdeal I :=
    hI ▸ isMonomialIdeal_iInf fun i ↦ isMonomialIdeal_coordVarIdeal K (A i)
  have hI₀_mon : IsMonomialIdeal I₀ :=
    hI₀ ▸ isMonomialIdeal_comap_rename Subtype.val_injective hI_mon
  let τOf : (σ →₀ ℕ) → Finset (Fin s) := fun γ ↦
    Finset.univ.filter fun j : Fin s ↦ j ≠ p₀ ∧ ∀ u ∈ A p₀ ∩ A j, γ u = 0
  let E : Option (Finset (Fin s)) → Set (σ →₀ ℕ)
    | none => {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ I ∧ τOf γ = ∅}
    | some τ => if p₀ ∉ τ ∧ τ.Nonempty then
        {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ I ∧ τOf γ = τ} else ∅
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro γ ha hb
    rcases a with _ | τ₁ <;> rcases b with _ | τ₂
    · exact hab rfl
    · dsimp only [E, Set.mem_ofPred_eq] at ha hb
      split_ifs at hb with hτ₂
      · exact hτ₂.2.ne_empty (ha.2 ▸ hb.2.symm)
      · exact hb
    · dsimp only [E, Set.mem_ofPred_eq] at ha hb
      split_ifs at ha with hτ₁
      · exact hτ₁.2.ne_empty (hb.2 ▸ ha.2.symm)
      · exact ha
    · dsimp only [E, Set.mem_ofPred_eq] at ha hb
      split_ifs at ha hb with hτ₁ hτ₂
      · exact hab (congrArg some (ha.2.symm.trans hb.2))
      · exact hb
      · exact ha
      · exact ha
  have hcover : (⋃ k : Option (Finset (Fin s)), E k) =
      {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ I} := by
    ext γ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hγ ↦ ?_⟩
    · rcases k with _ | τ
      · exact hk.1
      · dsimp only [E] at hk; split_ifs at hk
        · exact hk.1
        · exact False.elim hk
    · by_cases h0 : τOf γ = ∅
      · exact ⟨none, hγ, h0⟩
      · have hne : (τOf γ).Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
        have hp₀_not : p₀ ∉ τOf γ := by simp [τOf]
        exact ⟨some (τOf γ), by simp [E, hp₀_not, hne, hγ]⟩
  have hI_mem_iff : ∀ γ : σ →₀ ℕ,
      monomial γ (1 : K) ∈ I ↔ ∀ i : Fin s, ∃ u ∈ A i, 0 < γ u := by
    intro γ
    have hset : I = ⨅ (i : Fin s) (_ : i ∈ (Set.univ : Set (Fin s))), coordVarIdeal K (A i) := by
      simpa using hI
    rw [hset, monomial_one_mem_biInf_coordVarIdeal_iff]
    simp
  have hpart : ∀ k : Option (Finset (Fin s)),
      ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
        IsExponentConePartition (E k) α Z ∧ d ≤ decompStanleyDepth Z := by
    intro k
    rcases k with _ | τ
    · have hE0 : E none = {γ : σ →₀ ℕ | monomial (γ.subtypeDomain (· ∈ A p₀)) (1 : K) ∈ I₀} := by
        ext γ
        simp only [E, Set.mem_ofPred_eq, hI₀, monomial_one_mem_comap_rename_iff, hI_mem_iff]
        have hmap : ∀ {x : σ}, x ∈ A p₀ →
            ((γ.subtypeDomain (· ∈ A p₀)).mapDomain (Subtype.val : ↥(A p₀) → σ)) x = γ x := by
          intro x hx
          have hx' : x = (⟨x, hx⟩ : ↥(A p₀)).1 := rfl
          conv_lhs => rw [hx', Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
          rfl
        have hnotmap : ∀ {x : σ}, x ∉ A p₀ →
            ((γ.subtypeDomain (· ∈ A p₀)).mapDomain (Subtype.val : ↥(A p₀) → σ)) x = 0 := by
          intro x hx
          have hnot : x ∉ Set.range (Subtype.val : ↥(A p₀) → σ) := by simpa
          exact Finsupp.mapDomain_of_notMem_range _ x hnot
        refine ⟨fun ⟨hγ, hτ⟩ ↦ fun i ↦ ?_, fun hγ ↦ ⟨fun i ↦ ?_, ?_⟩⟩
        · by_cases hip : i = p₀
          · subst hip
            obtain ⟨u, hu, hgu⟩ := hγ i
            exact ⟨u, hu, by rwa [hmap hu]⟩
          · have hnot : i ∉ τOf γ := by rw [hτ]; simp
            simp only [τOf, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
              not_forall] at hnot
            obtain ⟨u, ⟨hu₀, hui⟩, hgu⟩ := hnot hip
            exact ⟨u, hui, by rw [hmap hu₀]; exact Nat.pos_of_ne_zero hgu⟩
        · obtain ⟨u, hui, hgu⟩ := hγ i
          by_cases hu₀ : u ∈ A p₀
          · rw [hmap hu₀] at hgu; exact ⟨u, hui, hgu⟩
          · rw [hnotmap hu₀] at hgu; exact absurd hgu (lt_irrefl 0)
        · rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          simp only [τOf, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          obtain ⟨u, huj, hgu⟩ := hγ j
          by_cases hu₀ : u ∈ A p₀
          · rw [hmap hu₀] at hgu
            have h0 := hj.2 u ⟨hu₀, huj⟩
            omega
          · rw [hnotmap hu₀] at hgu; exact absurd hgu (lt_irrefl 0)
      rw [hE0]
      by_cases hbot : I₀ = ⊥
      · subst hbot
        refine ⟨0, Fin.elim0, Fin.elim0, ⟨fun i ↦ i.elim0, fun γ hγ ↦ ?_⟩, ?_⟩
        · simp at hγ
        · simp
      · obtain ⟨r₀, α₀, Z₀, hP₀, hd₀_eq⟩ := exists_optimal_conePartition_of_ideal hI₀_mon hbot
        have hP_univ : IsExponentConePartition (Set.univ : Set (↥(A p₀)ᶜ →₀ ℕ))
            ![(0 : ↥(A p₀)ᶜ →₀ ℕ)] ![Finset.univ] :=
          ⟨fun _ _ _ ↦ Set.mem_univ _, fun δ _ ↦
            ⟨0, memExponentCone_iff.mpr ⟨fun _ ↦ Nat.zero_le _, fun b _ ↦ Finset.mem_univ b⟩,
              fun j _ ↦ Fin.eq_zero j⟩⟩
        let _ : DecidablePred (· ∈ A p₀) := Classical.decPred _
        obtain ⟨hP_ext, hdep_ext⟩ := hP₀.piecewise (· ∈ A p₀) hP_univ
        have hE_eq : {γ : σ →₀ ℕ |
            γ.subtypeDomain (· ∈ A p₀) ∈ {γ₁ : ↥(A p₀) →₀ ℕ | monomial γ₁ (1 : K) ∈ I₀} ∧
            γ.subtypeDomain (· ∉ A p₀) ∈ (Set.univ : Set (↥(A p₀)ᶜ →₀ ℕ))} =
            {γ : σ →₀ ℕ | monomial (γ.subtypeDomain (· ∈ A p₀)) (1 : K) ∈ I₀} := by
          ext γ; simp
        have hcard_univ : decompStanleyDepth (σ := ↥(A p₀)ᶜ) ![Finset.univ] =
            (Nat.card ↥(A p₀)ᶜ : ℕ∞) := by simp [Nat.card_eq_fintype_card]
        rw [hE_eq] at hP_ext
        rw [hd₀_eq, hcard_univ] at hdep_ext
        exact ⟨_, _, _, hP_ext, hdep_ext ▸ hd₀ hbot⟩
    · by_cases hτ : p₀ ∉ τ ∧ τ.Nonempty
      · let Vτ : Set σ := {u ∈ A p₀ | ∀ j ∈ τ, u ∉ A j}
        let Bτ : Set σ := {u ∈ A p₀ | ∃ j ∈ τ, u ∈ A j}
        let Jτ : Ideal (MvPolynomial ↥Vτ K) :=
          ⨅ (e : Fin s) (_ : e ∉ τ), coordVarIdeal K {v : ↥Vτ | v.1 ∈ A e}
        let Lτ : Ideal (MvPolynomial ↥(A p₀)ᶜ K) :=
          ⨅ j ∈ τ, coordVarIdeal K {u : ↥(A p₀)ᶜ | u.1 ∈ A j}
        have hdisj_VB : Disjoint Vτ Bτ :=
          Set.disjoint_left.mpr fun _ hV ⟨_, j, hj, hjA⟩ ↦ hV.2 j hj hjA
        have hunion_VB : Vτ ∪ Bτ = A p₀ := by
          ext u
          refine ⟨fun h ↦ h.elim And.left And.left, fun hu ↦ ?_⟩
          by_cases h : ∃ j ∈ τ, u ∈ A j
          · exact Or.inr ⟨hu, h⟩
          · push Not at h; exact Or.inl ⟨hu, h⟩
        have hE_tau : E (some τ) = {γ : σ →₀ ℕ | (∀ u ∈ Bτ, γ u = 0) ∧
            γ.subtypeDomain (· ∈ Vτ) ∈ {δ : ↥Vτ →₀ ℕ | monomial δ (1 : K) ∈ Jτ} ∧
            γ.subtypeDomain (· ∈ (A p₀)ᶜ) ∈
              {δ : ↥(A p₀)ᶜ →₀ ℕ | monomial δ (1 : K) ∈ Lτ}} := by
          ext γ
          simp only [E, hτ, Set.mem_ofPred_eq, hI_mem_iff]
          have hJ_iff : ∀ δ : ↥Vτ →₀ ℕ, monomial δ (1 : K) ∈ Jτ ↔
              ∀ e : Fin s, e ∉ τ → ∃ v : ↥Vτ, v.1 ∈ A e ∧ 0 < δ v := by
            intro δ
            have hJset : Jτ = ⨅ (e : Fin s) (_ : e ∈ {x : Fin s | x ∉ τ}),
                coordVarIdeal K {v : ↥Vτ | v.1 ∈ A e} := rfl
            rw [hJset, monomial_one_mem_biInf_coordVarIdeal_iff]
            simp only [Set.mem_ofPred_eq]
          have hL_iff : ∀ δ : ↥(A p₀)ᶜ →₀ ℕ, monomial δ (1 : K) ∈ Lτ ↔
              ∀ j ∈ τ, ∃ u : ↥(A p₀)ᶜ, u.1 ∈ A j ∧ 0 < δ u := by
            intro δ
            have hLset : Lτ = ⨅ (j : Fin s) (_ : j ∈ (τ : Set (Fin s))),
                coordVarIdeal K {u : ↥(A p₀)ᶜ | u.1 ∈ A j} := rfl
            rw [hLset, monomial_one_mem_biInf_coordVarIdeal_iff]
            simp only [Finset.mem_coe, Set.mem_ofPred_eq]
          rw [hJ_iff, hL_iff]
          refine ⟨fun ⟨hγ, hτ_eq⟩ ↦ ⟨fun u hu ↦ ?_, fun e he ↦ ?_, fun j hj ↦ ?_⟩,
            fun ⟨hB0, hJ, hL⟩ ↦ ⟨fun i ↦ ?_, ?_⟩⟩
          · obtain ⟨hu₀, j, hj, huj⟩ := hu
            have hj_mem : j ∈ τOf γ := hτ_eq.symm ▸ hj
            exact (Finset.mem_filter.mp hj_mem).2.2 u ⟨hu₀, huj⟩
          · have he_not : e ∉ τOf γ := fun hmem ↦ he (hτ_eq ▸ hmem)
            by_cases hep : e = p₀
            · subst hep
              obtain ⟨u, hu₀, hgu⟩ := hγ e
              have huV : u ∈ Vτ := ⟨hu₀, fun j hj huj ↦ by
                have hj_mem : j ∈ τOf γ := hτ_eq.symm ▸ hj
                have := (Finset.mem_filter.mp hj_mem).2.2 u ⟨hu₀, huj⟩
                omega⟩
              exact ⟨⟨u, huV⟩, hu₀, by simpa using hgu⟩
            · simp only [τOf, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
                not_forall] at he_not
              obtain ⟨u, ⟨hu₀, hue⟩, hgu⟩ := he_not hep
              have huV : u ∈ Vτ := ⟨hu₀, fun j hj huj ↦ by
                have hj_mem : j ∈ τOf γ := hτ_eq.symm ▸ hj
                exact hgu ((Finset.mem_filter.mp hj_mem).2.2 u ⟨hu₀, huj⟩)⟩
              exact ⟨⟨u, huV⟩, hue, by simpa using Nat.pos_of_ne_zero hgu⟩
          · obtain ⟨u, huj, hgu⟩ := hγ j
            have hj_mem : j ∈ τOf γ := hτ_eq.symm ▸ hj
            have hu_not₀ : u ∉ A p₀ := fun hu₀ ↦ by
              have := (Finset.mem_filter.mp hj_mem).2.2 u ⟨hu₀, huj⟩
              omega
            exact ⟨⟨u, hu_not₀⟩, huj, by simpa using hgu⟩
          · by_cases hiτ : i ∈ τ
            · obtain ⟨⟨u, _⟩, hui, hgu⟩ := hL i hiτ
              exact ⟨u, hui, by simpa using hgu⟩
            · obtain ⟨⟨u, _⟩, hui, hgu⟩ := hJ i hiτ
              exact ⟨u, hui, by simpa using hgu⟩
          · ext j
            simp only [τOf, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun ⟨_, hzero⟩ ↦ ?_, fun hj ↦ ⟨fun heq ↦ hτ.1 (heq ▸ hj), fun u hu ↦ ?_⟩⟩
            · by_contra hjτ
              obtain ⟨⟨u, huV⟩, huj, hgu⟩ := hJ j hjτ
              have h0 := hzero u ⟨huV.1, huj⟩
              simp at hgu
              omega
            · exact hB0 u ⟨hu.1, j, hj, hu.2⟩
        rw [hE_tau]
        by_cases hJ_bot : Jτ = ⊥
        · refine ⟨0, Fin.elim0, Fin.elim0, ⟨fun i ↦ i.elim0, fun γ ⟨_, hγJ, _⟩ ↦ ?_⟩, by simp⟩
          simp [hJ_bot] at hγJ
        by_cases hL_bot : Lτ = ⊥
        · refine ⟨0, Fin.elim0, Fin.elim0, ⟨fun i ↦ i.elim0, fun γ ⟨_, _, hγL⟩ ↦ ?_⟩, by simp⟩
          rw [Set.mem_ofPred_eq, hL_bot, Ideal.mem_bot] at hγL
          exact absurd (monomial_eq_zero.mp hγL) one_ne_zero
        have hJ_mon : IsMonomialIdeal Jτ :=
          isMonomialIdeal_iInf fun _ ↦ isMonomialIdeal_iInf fun _ ↦
            isMonomialIdeal_coordVarIdeal K _
        have hL_mon : IsMonomialIdeal Lτ :=
          isMonomialIdeal_iInf fun _ ↦ isMonomialIdeal_iInf fun _ ↦
            isMonomialIdeal_coordVarIdeal K _
        obtain ⟨r₁, α₁, Z₁, hP₁, hd₁⟩ := exists_optimal_conePartition_of_ideal hJ_mon hJ_bot
        obtain ⟨r₂, α₂, Z₂, hP₂, hd₂⟩ := exists_optimal_conePartition_of_ideal hL_mon hL_bot
        let eC : ↥(Vτ ∪ Bτ)ᶜ ≃ ↥(A p₀)ᶜ :=
          { toFun := fun x ↦ ⟨x.1, hunion_VB ▸ x.2⟩
            invFun := fun x ↦ ⟨x.1, hunion_VB.symm ▸ x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let edC := (Finsupp.domCongr eC : (↥(Vτ ∪ Bτ)ᶜ →₀ ℕ) ≃+ (↥(A p₀)ᶜ →₀ ℕ))
        have hP₂' : IsExponentConePartition
            {δ : ↥(Vτ ∪ Bτ)ᶜ →₀ ℕ | monomial (edC δ) (1 : K) ∈ Lτ}
            (fun i ↦ edC.symm (α₂ i)) (fun i ↦ (Z₂ i).map eC.symm.toEmbedding) :=
          isExponentConePartition_domCongr eC hP₂
        obtain ⟨r, α, Z, hP, hdep⟩ :=
          isExponentConePartition_coord_split Vτ Bτ hdisj_VB hP₁ hP₂'
        have hP_eq : {γ : σ →₀ ℕ | (∀ u ∈ Bτ, γ u = 0) ∧
            γ.subtypeDomain (· ∈ Vτ) ∈ {δ : ↥Vτ →₀ ℕ | monomial δ (1 : K) ∈ Jτ} ∧
            γ.subtypeDomain (· ∈ (Vτ ∪ Bτ)ᶜ) ∈
              {δ : ↥(Vτ ∪ Bτ)ᶜ →₀ ℕ | monomial (edC δ) (1 : K) ∈ Lτ}} =
            {γ : σ →₀ ℕ | (∀ u ∈ Bτ, γ u = 0) ∧
            γ.subtypeDomain (· ∈ Vτ) ∈ {δ : ↥Vτ →₀ ℕ | monomial δ (1 : K) ∈ Jτ} ∧
            γ.subtypeDomain (· ∈ (A p₀)ᶜ) ∈
              {δ : ↥(A p₀)ᶜ →₀ ℕ | monomial δ (1 : K) ∈ Lτ}} := by
          ext γ
          have hsub_eq : edC (γ.subtypeDomain (· ∈ (Vτ ∪ Bτ)ᶜ)) =
              γ.subtypeDomain (· ∈ (A p₀)ᶜ) := by
            ext ⟨u, hu⟩
            change (Finsupp.equivMapDomain eC (γ.subtypeDomain (· ∈ (Vτ ∪ Bτ)ᶜ))) ⟨u, hu⟩ = _
            rw [Finsupp.equivMapDomain_apply]
            rfl
          simp only [Set.mem_ofPred_eq, hsub_eq]
        have hZ₂_eq : decompStanleyDepth (fun i ↦ (Z₂ i).map eC.symm.toEmbedding) =
            decompStanleyDepth Z₂ := by simp [decompStanleyDepth_def]
        rw [hP_eq] at hP
        rw [hZ₂_eq, hd₁, hd₂] at hdep
        exact ⟨r, α, Z, hP, hdep ▸ hd_tau τ hτ.1 hτ.2 hJ_bot hL_bot⟩
      · simp only [E, hτ, ↓reduceIte]
        exact ⟨0, Fin.elim0, Fin.elim0, ⟨fun i ↦ i.elim0, fun _ h ↦ False.elim h⟩, by simp⟩
  obtain ⟨r, α, Z, hP, hd⟩ :=
    exists_isExponentConePartition_biUnion_of_pairwiseDisjoint hdisj hpart
  rw [hcover] at hP
  exact hd.trans (hP.le_stanleyDepth_ideal hI_mon)

/-- Under triple-union coverage (`A i ∪ A j ∪ A k = Set.univ` for all pairwise distinct
`i, j, k`), every nonempty `τ`-piece in `coordDecomposition_le_stanleyDepth` satisfies
`τ.card = 1 ∨ τ.card = 2`. -/
theorem coordDecomposition_le_stanleyDepth_of_triple_cover {K σ : Type*} [Field K] [Finite σ]
    {s : ℕ} (p₀ : Fin s) {A : Fin s → Set σ}
    (htriple : ∀ i j k : Fin s, List.Pairwise (· ≠ ·) [i, j, k] → A i ∪ A j ∪ A k = Set.univ)
    (I : Ideal (MvPolynomial σ K)) (hI : I = ⨅ i : Fin s, coordVarIdeal K (A i))
    (I₀ : Ideal (MvPolynomial ↥(A p₀) K))
    (hI₀ : I₀ = Ideal.comap (rename (Subtype.val : ↥(A p₀) → σ)).toRingHom I)
    (d : ℕ∞)
    (hd₀ : I₀ ≠ ⊥ → d ≤ stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥(A p₀))
      (I₀ : Submodule (MvPolynomial ↥(A p₀) K) (MvPolynomial ↥(A p₀) K))) +
      (Nat.card ↥(A p₀)ᶜ : ℕ∞))
    (hd_tau : ∀ τ : Finset (Fin s), p₀ ∉ τ → (τ.card = 1 ∨ τ.card = 2) →
      let Vτ : Set σ := {u ∈ A p₀ | ∀ j ∈ τ, u ∉ A j}
      let Jτ : Ideal (MvPolynomial ↥Vτ K) :=
        ⨅ (e : Fin s) (_ : e ∉ τ), coordVarIdeal K {v : ↥Vτ | v.1 ∈ A e}
      let Lτ : Ideal (MvPolynomial ↥(A p₀)ᶜ K) :=
        ⨅ j ∈ τ, coordVarIdeal K {u : ↥(A p₀)ᶜ | u.1 ∈ A j}
      Jτ ≠ ⊥ → Lτ ≠ ⊥ →
      d ≤ stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥Vτ)
          (Jτ : Submodule (MvPolynomial ↥Vτ K) (MvPolynomial ↥Vτ K))) +
        stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥(A p₀)ᶜ)
          (Lτ : Submodule (MvPolynomial ↥(A p₀)ᶜ K) (MvPolynomial ↥(A p₀)ᶜ K)))) :
    d ≤ stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
      (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  refine coordDecomposition_le_stanleyDepth p₀ I hI I₀ hI₀ d hd₀ fun τ hp₀ hτ_ne hJ hL ↦ ?_
  by_cases hle2 : τ.card ≤ 2
  · have hpos := Finset.one_le_card.mpr hτ_ne
    exact hd_tau τ hp₀ (by omega) hJ hL
  · exfalso
    have hV_nonempty : {u ∈ A p₀ | ∀ j ∈ τ, u ∉ A j}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hJ
      refine eq_bot_iff.mpr (le_trans (iInf₂_le p₀ hp₀) ?_)
      have hemp' : {v : ↥{u ∈ A p₀ | ∀ j ∈ τ, u ∉ A j} | v.1 ∈ A p₀} = ∅ := by
        ext ⟨u, hu⟩; simp [hemp] at hu
      rw [hemp', coordVarIdeal_empty]
    obtain ⟨u, _, hu_not⟩ := hV_nonempty
    have h3 : 3 ≤ τ.card := by omega
    obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by omega : 0 < τ.card)
    obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hj₁]; omega : 0 < (τ.erase j₁).card)
    obtain ⟨j₃, hj₃⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hj₂, Finset.card_erase_of_mem hj₁]; omega :
        0 < ((τ.erase j₁).erase j₂).card)
    have h12 : j₁ ≠ j₂ := (Finset.ne_of_mem_erase hj₂).symm
    have h13 : j₁ ≠ j₃ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj₃)).symm
    have h23 : j₂ ≠ j₃ := (Finset.ne_of_mem_erase hj₃).symm
    have huniv3 := htriple j₁ j₂ j₃ (by simp [h12, h13, h23])
    rcases (huniv3 ▸ Set.mem_univ u : u ∈ A j₁ ∪ A j₂ ∪ A j₃) with (h | h) | h
    · exact hu_not j₁ hj₁ h
    · exact hu_not j₂ (Finset.mem_of_mem_erase hj₂) h
    · exact hu_not j₃ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj₃)) h

end FiberPartitionBound

end MvPolynomial
