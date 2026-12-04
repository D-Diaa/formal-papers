module

public import PaperLib.RingTheory.StanleyReisner.ConePartition

/-!
# Stanley Depth of Homogeneous Maximal Coordinate Ideals

Upper and three-block cyclic lower bounds for `stanleyDepth` of the homogeneous maximal ideal
`coordVarIdeal K Set.univ` over a field `K` on a finite variable type `σ`, together with
attainment of optimal exponent cone partitions for proper nonzero monomial ideals, proved under
standard Lean axioms.

## Main declarations

- `MvPolynomial.exists_optimal_conePartition_of_ideal`: attainment of `stanleyDepth` by a finite
  exponent cone partition for any nonzero monomial ideal.
- `MvPolynomial.stanleyDepth_coordVarIdeal_univ_le`: upper bound
  `stanleyDepth (coordVarIdeal K Set.univ) ≤ (Nat.card σ + 1) / 2` for nonempty `σ`.
- `MvPolynomial.le_stanleyDepth_coordVarIdeal_univ_three_split`: cyclic three-block lower bound
  for `stanleyDepth (coordVarIdeal K Set.univ)`.
- `MvPolynomial.two_le_stanleyDepth_coordVarIdeal_univ_of_three_le`: lower bound `2 ≤ sdepth(m)`
  whenever `3 ≤ Nat.card σ`.
- `MvPolynomial.stanleyDepth_coordVarIdeal_univ_fin_nine`: exact evaluation `sdepth(m_9) = 5`.
-/

public section

namespace MvPolynomial

section MaximalIdealStanleyDepth

private lemma monomial_one_mem_coordVarIdeal_univ_iff {K σ : Type*} [Field K] {γ : σ →₀ ℕ} :
    monomial γ (1 : K) ∈ coordVarIdeal K (Set.univ : Set σ) ↔ γ ≠ 0 := by
  classical
  rw [mem_coordVarIdeal_iff]
  simp only [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton, forall_eq,
    Set.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ h0 ↦ hi (h0 ▸ rfl), fun h0 ↦ by
    by_contra! h
    apply h0; ext i; exact h i⟩

/-- Every nonzero monomial ideal over a field on finitely many variables admits a finite exponent
cone partition attaining `stanleyDepth`. -/
theorem exists_optimal_conePartition_of_ideal {K σ : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) (hI_bot : I ≠ ⊥) :
    ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
      IsExponentConePartition {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ I} α Z ∧
        decompStanleyDepth Z =
          stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
            (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  classical
  have _ := Fintype.ofFinite σ
  let s := stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
    (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
  have hnt : Nontrivial ↥(I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) := by
    obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_bot
    exact ⟨⟨⟨f, hfI⟩, 0, fun h ↦ hf0 (congrArg Subtype.val h)⟩⟩
  have hle_card : s ≤ (Fintype.card σ : ℕ∞) := stanleyDepth_le_card _
  cases hs : s with
  | top =>
    exfalso; rw [hs] at hle_card; exact absurd hle_card (by simp)
  | coe k =>
    by_cases hk0 : k = 0
    · obtain ⟨r, α, Z, hP⟩ := exists_isExponentConePartition_ideal hI
      have hle0 : decompStanleyDepth Z ≤ s := hP.le_stanleyDepth_ideal hI
      rw [hs, hk0] at hle0
      refine ⟨r, α, Z, hP, le_antisymm ?_ (by change s ≤ _; rw [hs, hk0]; exact zero_le)⟩
      change decompStanleyDepth Z ≤ s
      rw [hs, hk0]
      exact hle0
    · have hlt : ((k - 1 : ℕ) : ℕ∞) < s := by rw [hs, Nat.cast_lt]; omega
      rw [show s = stanleyDepth _ from rfl, stanleyDepth_ideal_eq_sSup_conePartition hI,
        lt_sSup_iff] at hlt
      obtain ⟨d, ⟨r, α, Z, hP, rfl⟩, hlt_d⟩ := hlt
      refine ⟨r, α, Z, hP, le_antisymm (hP.le_stanleyDepth_ideal hI) ?_⟩
      change s ≤ decompStanleyDepth Z
      rw [hs]
      cases hd : decompStanleyDepth Z with
      | top => exact le_top
      | coe m => rw [hd, Nat.cast_lt] at hlt_d; exact Nat.cast_le.mpr (by omega)

/-- Upper bound `sdepth(m) ≤ ⌈|σ| / 2⌉ = (Nat.card σ + 1) / 2` for the homogeneous maximal ideal
`m = coordVarIdeal K Set.univ` on any nonempty finite variable type `σ`. -/
theorem stanleyDepth_coordVarIdeal_univ_le {K σ : Type*} [Field K] [Finite σ] [Nonempty σ] :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (coordVarIdeal K (Set.univ : Set σ) : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) ≤
      ((Nat.card σ + 1) / 2 : ℕ) := by
  classical
  have _ := Fintype.ofFinite σ
  refine stanleyDepth_ideal_le_of_conePartition (isMonomialIdeal_coordVarIdeal K Set.univ) ?_
  intro r α Z hP
  have hset : {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ coordVarIdeal K (Set.univ : Set σ)} =
      {γ : σ →₀ ℕ | γ ≠ 0} := by
    ext γ; simp only [Set.mem_ofPred_eq, monomial_one_mem_coordVarIdeal_univ_iff]
  rw [hset] at hP
  have hex : ∀ v : σ, ∃! i : Fin r, MemExponentCone (α i) (Z i) (Finsupp.single v 1) :=
    fun v ↦ hP.2 (Finsupp.single v 1) (Finsupp.single_ne_zero.mpr one_ne_zero)
  choose idx hidx hidx_uniq using hex
  have hα_eq : ∀ v : σ, α (idx v) = Finsupp.single v 1 := by
    intro v
    have hα_ne : α (idx v) ≠ 0 := hP.alpha_mem (idx v)
    have hle : α (idx v) ≤ Finsupp.single v 1 := (hidx v).1
    ext k
    by_cases hkv : k = v
    · subst hkv
      have hpos : 0 < α (idx k) k := by
        by_contra h0
        have hk0 : α (idx k) k = 0 := by omega
        apply hα_ne; ext w
        by_cases hwk : w = k
        · subst hwk; exact hk0
        · have hw := hle w; rw [Finsupp.single_eq_of_ne hwk] at hw; exact Nat.eq_zero_of_le_zero hw
      have hk1 := hle k; rw [Finsupp.single_eq_same] at hk1 ⊢; omega
    · have hk := hle k; rw [Finsupp.single_eq_of_ne hkv] at hk ⊢; exact Nat.eq_zero_of_le_zero hk
  have hidx_inj : Function.Injective idx := fun u v huv ↦ by
    have h1 := (hα_eq u).symm.trans (congrArg α huv |>.trans (hα_eq v))
    have h2 := congrArg (fun f : σ →₀ ℕ ↦ f u) h1
    by_contra hne
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h2
    exact one_ne_zero h2
  let N : σ → Finset σ := fun v ↦ (Z (idx v)).erase v
  let f : (Σ v : σ, ↥(N v)) → ↥((Finset.univ : Finset σ).powersetCard 2) := fun ⟨v, u⟩ ↦
    ⟨{v, u.1}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_pair (Finset.ne_of_mem_erase u.2).symm⟩⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨v₁, ⟨u₁, hu₁⟩⟩ ⟨v₂, ⟨u₂, hu₂⟩⟩ hfeq
    have hpair : ({v₁, u₁} : Finset σ) = {v₂, u₂} := congrArg Subtype.val hfeq
    have hcone : ∀ (v u : σ), u ∈ N v →
        MemExponentCone (α (idx v)) (Z (idx v)) (Finsupp.single v 1 + Finsupp.single u 1) := by
      intro v u hu
      refine memExponentCone_iff.mpr ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
      · rw [hα_eq v, Finsupp.add_apply]; exact Nat.le_add_right _ _
      · rw [hα_eq v, Finsupp.add_apply] at hk
        have hpos : 0 < (Finsupp.single u 1) k := by omega
        by_contra hkn
        have hku : k = u := by
          by_contra hne; rw [Finsupp.single_eq_of_ne hne] at hpos; omega
        subst hku; exact hkn (Finset.mem_of_mem_erase hu)
    by_cases hv : v₁ = v₂
    · subst hv
      have hu₁_mem : u₁ ∈ ({v₁, u₂} : Finset σ) := by rw [← hpair]; simp
      rcases Finset.mem_insert.mp hu₁_mem with rfl | hu₁'
      · exact absurd rfl (Finset.mem_erase.mp hu₁).1
      · rcases Finset.mem_singleton.mp hu₁' with rfl; rfl
    · have hv₁_mem : v₁ ∈ ({v₂, u₂} : Finset σ) := by rw [← hpair]; simp
      have hv₂_mem : v₂ ∈ ({v₁, u₁} : Finset σ) := by rw [hpair]; simp
      have hu₂_eq : u₂ = v₁ :=
        (Finset.mem_singleton.mp ((Finset.mem_insert.mp hv₁_mem).resolve_left hv)).symm
      have hu₁_eq : u₁ = v₂ :=
        (Finset.mem_singleton.mp ((Finset.mem_insert.mp hv₂_mem).resolve_left (Ne.symm hv))).symm
      have hc₁ := hcone v₁ u₁ hu₁
      have hc₂ := hcone v₂ u₂ hu₂
      have hsum : Finsupp.single v₁ 1 + Finsupp.single u₁ 1 =
          Finsupp.single v₂ 1 + Finsupp.single u₂ 1 := by
        rw [hu₁_eq, hu₂_eq, add_comm]
      have hne0 : Finsupp.single v₁ 1 + Finsupp.single u₁ 1 ≠ 0 := by
        intro h0
        have hv1 := congrArg (fun g : σ →₀ ℕ ↦ g v₁) h0
        rw [Finsupp.add_apply, Finsupp.single_eq_same] at hv1
        simp at hv1
      obtain ⟨_, _, huniq⟩ := hP.2 _ hne0
      exact absurd (hidx_inj ((huniq _ hc₁).trans (huniq _ (hsum ▸ hc₂)).symm)) hv
  have hcard_le := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_sigma, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Nat.choose_two_right] at hcard_le
  have hN_card : ∀ v : σ, (Z (idx v)).card - 1 ≤ (N v).card := fun v ↦ by
    dsimp only [N]
    by_cases hv : v ∈ Z (idx v)
    · have h := Finset.card_erase_add_one hv; omega
    · rw [Finset.erase_eq_of_notMem hv]; omega
  have hN_card' : ∀ v : σ, (Z (idx v)).card - 1 ≤ Fintype.card ↥(N v) := fun v ↦ by
    simpa [Fintype.card_coe] using hN_card v
  by_contra! hlt
  have hv_ge : ∀ v : σ, (Nat.card σ + 1) / 2 ≤ (Z (idx v)).card - 1 := fun v ↦ by
    have hlt_v : (((Nat.card σ + 1) / 2 : ℕ) : ℕ∞) < ((Z (idx v)).card : ℕ∞) :=
      hlt.trans_le (iInf_le (fun i : Fin r ↦ ((Z i).card : ℕ∞)) (idx v))
    rw [Nat.cast_lt] at hlt_v
    omega
  have hsum_le : Fintype.card σ * ((Nat.card σ + 1) / 2) ≤
      Fintype.card σ * (Fintype.card σ - 1) / 2 :=
    calc Fintype.card σ * ((Nat.card σ + 1) / 2)
        = ∑ _v : σ, (Nat.card σ + 1) / 2 := by simp
      _ ≤ ∑ v : σ, ((Z (idx v)).card - 1) := Finset.sum_le_sum fun v _ ↦ hv_ge v
      _ ≤ ∑ v : σ, Fintype.card ↥(N v) := Finset.sum_le_sum fun v _ ↦ hN_card' v
      _ ≤ Fintype.card σ * (Fintype.card σ - 1) / 2 := hcard_le
  rw [Nat.card_eq_fintype_card] at hsum_le
  have hmul2 : 2 * (Fintype.card σ * ((Fintype.card σ + 1) / 2)) ≤
      Fintype.card σ * (Fintype.card σ - 1) := by omega
  have hn_pos : 0 < Fintype.card σ := Fintype.card_pos
  have hcancel : 2 * ((Fintype.card σ + 1) / 2) ≤ Fintype.card σ - 1 := by
    have hmul' : Fintype.card σ * (2 * ((Fintype.card σ + 1) / 2)) ≤
        Fintype.card σ * (Fintype.card σ - 1) := by
      calc Fintype.card σ * (2 * ((Fintype.card σ + 1) / 2))
          = 2 * (Fintype.card σ * ((Fintype.card σ + 1) / 2)) := by ring
        _ ≤ Fintype.card σ * (Fintype.card σ - 1) := hmul2
    exact Nat.le_of_mul_le_mul_left hmul' hn_pos
  omega

private lemma memExponentCone_mapDomain_iff {σ : Type*} [DecidableEq σ] {T : Set σ}
    {δ : ↥T →₀ ℕ} {Z : Finset ↥T} {B : Finset σ} (hBT : ∀ x ∈ B, x ∉ T) {γ : σ →₀ ℕ} :
    MemExponentCone (δ.mapDomain (Subtype.val : ↥T → σ))
        (Z.map (.subtype (· ∈ T)) ∪ B) γ ↔
      MemExponentCone δ Z (γ.subtypeDomain (· ∈ T)) ∧
        ∀ x : σ, x ∉ T → 0 < γ x → x ∈ B := by
  classical
  rw [memExponentCone_iff, memExponentCone_iff, Finsupp.le_def, Finsupp.le_def]
  refine ⟨fun ⟨hle, hsupp⟩ ↦ ⟨⟨fun t ↦ ?_, fun t ht ↦ ?_⟩, fun x hxT hx ↦ ?_⟩,
    fun ⟨⟨hle₁, hsupp₁⟩, hxB⟩ ↦ ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩⟩
  · have htx := hle t.1
    rwa [Finsupp.mapDomain_apply_of_injective Subtype.val_injective] at htx
  · have htx : (δ.mapDomain (Subtype.val : ↥T → σ)) t.1 < γ t.1 := by
      rwa [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
    rcases Finset.mem_union.mp (hsupp t.1 htx) with hm | hb
    · obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp hm
      exact (Subtype.ext hae) ▸ ha
    · exact False.elim (hBT t.1 hb t.2)
  · have hnot : x ∉ Set.range (Subtype.val : ↥T → σ) := by simpa
    have hlt : (δ.mapDomain (Subtype.val : ↥T → σ)) x < γ x := by
      rwa [Finsupp.mapDomain_of_notMem_range _ x hnot]
    rcases Finset.mem_union.mp (hsupp x hlt) with hm | hb
    · obtain ⟨a, _, hae⟩ := Finset.mem_map.mp hm
      exact False.elim (hxT (hae ▸ a.2))
    · exact hb
  · by_cases hxT : x ∈ T
    · have hx' : x = (⟨x, hxT⟩ : ↥T).1 := rfl
      conv_lhs => rw [hx', Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
      exact hle₁ ⟨x, hxT⟩
    · have hnot : x ∉ Set.range (Subtype.val : ↥T → σ) := by simpa
      rw [Finsupp.mapDomain_of_notMem_range _ x hnot]; exact Nat.zero_le _
  · by_cases hxT : x ∈ T
    · have hx' : x = (⟨x, hxT⟩ : ↥T).1 := rfl
      rw [hx', Finsupp.mapDomain_apply_of_injective Subtype.val_injective] at hx
      exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_map.mpr ⟨⟨x, hxT⟩, hsupp₁ ⟨x, hxT⟩ hx, rfl⟩))
    · have hnot : x ∉ Set.range (Subtype.val : ↥T → σ) := by simpa
      rw [Finsupp.mapDomain_of_notMem_range _ x hnot] at hx
      exact Finset.mem_union.mpr (Or.inr (hxB x hxT hx))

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

/-- Three-block cyclic lower bound on `stanleyDepth` of `coordVarIdeal K Set.univ`: partitioning `σ`
into three nonempty blocks `S₀, S₁, S₂` yields
`min (sdepth m_{S₀} + |S₂|) (sdepth m_{S₁} + |S₀|) (sdepth m_{S₂} + |S₁|)
  (sdepth m_{S₀} + sdepth m_{S₁} + sdepth m_{S₂}) ≤ sdepth m_σ`. -/
theorem le_stanleyDepth_coordVarIdeal_univ_three_split {K σ : Type*} [Field K] [Finite σ]
    (S₀ S₁ S₂ : Set σ) (h₀₁ : Disjoint S₀ S₁) (h₀₂ : Disjoint S₀ S₂) (h₁₂ : Disjoint S₁ S₂)
    (huniv : S₀ ∪ S₁ ∪ S₂ = Set.univ) (h₀ : S₀.Nonempty) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    let m := fun τ : Set σ ↦ stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥τ)
      (coordVarIdeal K (Set.univ : Set ↥τ) : Submodule (MvPolynomial ↥τ K) (MvPolynomial ↥τ K)))
    (m S₀ + (Nat.card ↥S₂ : ℕ∞)) ⊓ (m S₁ + (Nat.card ↥S₀ : ℕ∞)) ⊓
      (m S₂ + (Nat.card ↥S₁ : ℕ∞)) ⊓ (m S₀ + m S₁ + m S₂) ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (coordVarIdeal K (Set.univ : Set σ) :
          Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  classical
  have _ := Fintype.ofFinite σ
  intro m
  let d := (m S₀ + (Nat.card ↥S₂ : ℕ∞)) ⊓ (m S₁ + (Nat.card ↥S₀ : ℕ∞)) ⊓
    (m S₂ + (Nat.card ↥S₁ : ℕ∞)) ⊓ (m S₀ + m S₁ + m S₂)
  have hne_bot : ∀ (T : Set σ), T.Nonempty →
      coordVarIdeal K (Set.univ : Set ↥T) ≠ ⊥ := fun T ⟨t, ht⟩ h0 ↦ by
    have hX : (X (⟨t, ht⟩ : ↥T) : MvPolynomial ↥T K) ∈ coordVarIdeal K (Set.univ : Set ↥T) := by
      rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨⟨t, ht⟩, Set.mem_univ _, rfl⟩
    rw [h0, Ideal.mem_bot] at hX
    exact X_ne_zero _ hX
  obtain ⟨r₀, α₀, Z₀, hP₀, hd₀⟩ := exists_optimal_conePartition_of_ideal
    (isMonomialIdeal_coordVarIdeal K (Set.univ : Set ↥S₀)) (hne_bot S₀ h₀)
  obtain ⟨r₁, α₁, Z₁, hP₁, hd₁⟩ := exists_optimal_conePartition_of_ideal
    (isMonomialIdeal_coordVarIdeal K (Set.univ : Set ↥S₁)) (hne_bot S₁ h₁)
  obtain ⟨r₂, α₂, Z₂, hP₂, hd₂⟩ := exists_optimal_conePartition_of_ideal
    (isMonomialIdeal_coordVarIdeal K (Set.univ : Set ↥S₂)) (hne_bot S₂ h₂)
  have hE_simp : ∀ (T : Set σ),
      {δ : ↥T →₀ ℕ | monomial δ (1 : K) ∈ coordVarIdeal K (Set.univ : Set ↥T)} =
        {δ : ↥T →₀ ℕ | δ ≠ 0} := fun T ↦ by
    ext δ; simp only [Set.mem_ofPred_eq, monomial_one_mem_coordVarIdeal_univ_iff]
  rw [hE_simp S₀] at hP₀
  rw [hE_simp S₁] at hP₁
  rw [hE_simp S₂] at hP₂
  let E : Fin 4 → Set (σ →₀ ℕ)
    | 0 => {γ : σ →₀ ℕ | γ.subtypeDomain (· ∈ S₀) ≠ 0 ∧ γ.subtypeDomain (· ∈ S₁) = 0}
    | 1 => {γ : σ →₀ ℕ | γ.subtypeDomain (· ∈ S₁) ≠ 0 ∧ γ.subtypeDomain (· ∈ S₂) = 0}
    | 2 => {γ : σ →₀ ℕ | γ.subtypeDomain (· ∈ S₂) ≠ 0 ∧ γ.subtypeDomain (· ∈ S₀) = 0}
    | 3 => {γ : σ →₀ ℕ | γ.subtypeDomain (· ∈ S₀) ≠ 0 ∧ γ.subtypeDomain (· ∈ S₁) ≠ 0 ∧
        γ.subtypeDomain (· ∈ S₂) ≠ 0}
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro γ hi hj
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact absurd rfl hij
      | (dsimp only [E] at hi hj; rw [Set.mem_ofPred_eq] at hi hj; tauto)
  have hcover : (⋃ k : Fin 4, E k) = {γ : σ →₀ ℕ | monomial γ (1 : K) ∈
      coordVarIdeal K (Set.univ : Set σ)} := by
    ext γ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, monomial_one_mem_coordVarIdeal_univ_iff]
    refine ⟨?_, fun hne ↦ ?_⟩
    · rintro ⟨k, hk⟩ h0
      subst h0
      fin_cases k <;> simp [E] at hk
    · by_cases hs₀ : γ.subtypeDomain (· ∈ S₀) = 0 <;>
        by_cases hs₁ : γ.subtypeDomain (· ∈ S₁) = 0 <;>
        by_cases hs₂ : γ.subtypeDomain (· ∈ S₂) = 0
      · exfalso; apply hne; ext x
        rcases (huniv ▸ Set.mem_univ x : x ∈ S₀ ∪ S₁ ∪ S₂) with (hx | hx) | hx
        · exact congrArg (fun f : ↥S₀ →₀ ℕ ↦ f ⟨x, hx⟩) hs₀
        · exact congrArg (fun f : ↥S₁ →₀ ℕ ↦ f ⟨x, hx⟩) hs₁
        · exact congrArg (fun f : ↥S₂ →₀ ℕ ↦ f ⟨x, hx⟩) hs₂
      · exact ⟨2, by dsimp only [E]; exact ⟨hs₂, hs₀⟩⟩
      · exact ⟨1, by dsimp only [E]; exact ⟨hs₁, hs₂⟩⟩
      · exact ⟨2, by dsimp only [E]; exact ⟨hs₂, hs₀⟩⟩
      · exact ⟨0, by dsimp only [E]; exact ⟨hs₀, hs₁⟩⟩
      · exact ⟨0, by dsimp only [E]; exact ⟨hs₀, hs₁⟩⟩
      · exact ⟨1, by dsimp only [E]; exact ⟨hs₁, hs₂⟩⟩
      · exact ⟨3, by dsimp only [E]; exact ⟨hs₀, hs₁, hs₂⟩⟩
  have hcyc : ∀ (A B C : Set σ) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
      (hU : A ∪ B ∪ C = Set.univ) {rk : ℕ} {αk : Fin rk → (↥A →₀ ℕ)} {Zk : Fin rk → Finset ↥A}
      (hPk : IsExponentConePartition {δ : ↥A →₀ ℕ | δ ≠ 0} αk Zk),
      IsExponentConePartition
        {γ : σ →₀ ℕ | γ.subtypeDomain (· ∈ A) ≠ 0 ∧ γ.subtypeDomain (· ∈ B) = 0}
        (fun i ↦ (αk i).mapDomain Subtype.val)
        (fun i ↦ (Zk i).map (.subtype (· ∈ A)) ∪ C.toFinset) ∧
      decompStanleyDepth (fun i ↦ (Zk i).map (.subtype (· ∈ A)) ∪ C.toFinset) =
        decompStanleyDepth Zk + (Nat.card ↥C : ℕ∞) := by
    intro A B C hAB hAC hBC hU rk αk Zk hPk
    have hBT : ∀ x ∈ C.toFinset, x ∉ A := fun x hx hxA ↦
      Set.disjoint_left.mp hAC hxA (Set.mem_toFinset.mp hx)
    refine ⟨⟨fun i γ hcone ↦ ?_, fun γ ⟨hA, hB⟩ ↦ ?_⟩, ?_⟩
    · obtain ⟨hconeA, hxC⟩ := (memExponentCone_mapDomain_iff hBT).mp hcone
      refine ⟨hPk.1 i _ hconeA, ?_⟩
      ext ⟨b, hb⟩
      have hbA : b ∉ A := fun h ↦ Set.disjoint_left.mp hAB h hb
      have hbC : b ∉ C.toFinset := fun h ↦
        Set.disjoint_left.mp hBC hb (Set.mem_toFinset.mp h)
      by_contra hne0
      exact hbC (hxC b hbA (Nat.pos_of_ne_zero hne0))
    · obtain ⟨i, hi, huniq⟩ := hPk.2 (γ.subtypeDomain (· ∈ A)) hA
      refine ⟨i, (memExponentCone_mapDomain_iff hBT).mpr ⟨hi, fun x hxA _ ↦ ?_⟩, fun j hj ↦ ?_⟩
      · rcases (hU ▸ Set.mem_univ x : x ∈ A ∪ B ∪ C) with (hx | hx) | hx
        · exact False.elim (hxA hx)
        · have hxB := congrArg (fun f : ↥B →₀ ℕ ↦ f ⟨x, hx⟩) hB
          simp at hxB
          omega
        · exact Set.mem_toFinset.mpr hx
      · exact huniq j ((memExponentCone_mapDomain_iff hBT).mp hj).1
    · have hcard : ∀ i : Fin rk,
          ((Zk i).map (.subtype (· ∈ A)) ∪ C.toFinset).card =
            (Zk i).card + Nat.card ↥C := fun i ↦ by
        rw [Finset.card_union_of_disjoint, Finset.card_map, Nat.card_eq_fintype_card,
          Set.toFinset_card]
        rw [Finset.disjoint_left]
        rintro x hx1 hx2
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx1
        exact Set.disjoint_left.mp hAC a.2 (Set.mem_toFinset.mp hx2)
      simp_rw [decompStanleyDepth_def, hcard, Nat.cast_add]
      rw [ENat.iInf_add]
  have hpart : ∀ k : Fin 4, ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
      IsExponentConePartition (E k) α Z ∧ d ≤ decompStanleyDepth Z := by
    intro k
    fin_cases k
    · obtain ⟨hP, hdep⟩ := hcyc S₀ S₁ S₂ h₀₁ h₀₂ h₁₂ huniv hP₀
      refine ⟨r₀, _, _, hP, le_trans (inf_le_left.trans (inf_le_left.trans inf_le_left)) ?_⟩
      dsimp only [m]; rw [hdep, hd₀]
    · have huniv1 : S₁ ∪ S₂ ∪ S₀ = Set.univ := by
        rw [← huniv]; ext x; simp only [Set.mem_union]; tauto
      obtain ⟨hP, hdep⟩ := hcyc S₁ S₂ S₀ h₁₂ h₀₁.symm h₀₂.symm huniv1 hP₁
      refine ⟨r₁, _, _, hP, le_trans (inf_le_left.trans (inf_le_left.trans inf_le_right)) ?_⟩
      dsimp only [m]; rw [hdep, hd₁]
    · have huniv2 : S₂ ∪ S₀ ∪ S₁ = Set.univ := by
        rw [← huniv]; ext x; simp only [Set.mem_union]; tauto
      obtain ⟨hP, hdep⟩ := hcyc S₂ S₀ S₁ h₀₂.symm h₁₂.symm h₀₁ huniv2 hP₂
      refine ⟨r₂, _, _, hP, le_trans (inf_le_left.trans inf_le_right) ?_⟩
      dsimp only [m]; rw [hdep, hd₂]
    · have hpart3 : ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
          IsExponentConePartition (E 3) α Z ∧
          decompStanleyDepth Z = decompStanleyDepth Z₀ + decompStanleyDepth Z₁ +
            decompStanleyDepth Z₂ := by
        let _ : DecidablePred (· ∈ S₀) := Classical.decPred _
        let _ : DecidablePred (· ∈ S₁) := Classical.decPred _
        let p₁₂ : ↥{x : σ | x ∉ S₀} → Prop := fun x ↦ x.1 ∈ S₁
        have hp₁₂_eq : {x : ↥{x : σ | x ∉ S₀} // p₁₂ x} ≃ ↥S₁ :=
          { toFun := fun x ↦ ⟨x.1.1, x.2⟩
            invFun := fun x ↦ ⟨⟨x.1, fun h ↦ Set.disjoint_left.mp h₀₁ h x.2⟩, x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hp₂_eq : {x : ↥{x : σ | x ∉ S₀} // ¬ p₁₂ x} ≃ ↥S₂ :=
          { toFun := fun x ↦ ⟨x.1.1, by
              rcases (huniv ▸ Set.mem_univ x.1.1 : x.1.1 ∈ S₀ ∪ S₁ ∪ S₂) with (h | h) | h
              · exact False.elim (x.1.2 h)
              · exact False.elim (x.2 h)
              · exact h⟩
            invFun := fun x ↦ ⟨⟨x.1, fun h ↦ Set.disjoint_left.mp h₀₂ h x.2⟩,
              fun h ↦ Set.disjoint_left.mp h₁₂ h x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hP₁' : IsExponentConePartition
            {δ : {x : ↥{x : σ | x ∉ S₀} // p₁₂ x} →₀ ℕ | δ ≠ 0}
            (fun j ↦ (Finsupp.domCongr hp₁₂_eq).symm (α₁ j))
            (fun j ↦ (Z₁ j).map hp₁₂_eq.symm.toEmbedding) := by
          have hset₁ : {δ : {x : ↥{x : σ | x ∉ S₀} // p₁₂ x} →₀ ℕ |
              (Finsupp.domCongr hp₁₂_eq : _ ≃+ _) δ ∈ {γ : ↥S₁ →₀ ℕ | γ ≠ 0}} =
              {δ : {x : ↥{x : σ | x ∉ S₀} // p₁₂ x} →₀ ℕ | δ ≠ 0} := by
            ext δ; exact (Finsupp.domCongr hp₁₂_eq).map_ne_zero_iff
          exact hset₁ ▸ isExponentConePartition_domCongr hp₁₂_eq hP₁
        have hP₂' : IsExponentConePartition
            {δ : {x : ↥{x : σ | x ∉ S₀} // ¬ p₁₂ x} →₀ ℕ | δ ≠ 0}
            (fun k ↦ (Finsupp.domCongr hp₂_eq).symm (α₂ k))
            (fun k ↦ (Z₂ k).map hp₂_eq.symm.toEmbedding) := by
          have hset₂ : {δ : {x : ↥{x : σ | x ∉ S₀} // ¬ p₁₂ x} →₀ ℕ |
              (Finsupp.domCongr hp₂_eq : _ ≃+ _) δ ∈ {γ : ↥S₂ →₀ ℕ | γ ≠ 0}} =
              {δ : {x : ↥{x : σ | x ∉ S₀} // ¬ p₁₂ x} →₀ ℕ | δ ≠ 0} := by
            ext δ; exact (Finsupp.domCongr hp₂_eq).map_ne_zero_iff
          exact hset₂ ▸ isExponentConePartition_domCongr hp₂_eq hP₂
        obtain ⟨hP12, hdep12⟩ := hP₁'.piecewise p₁₂ hP₂'
        obtain ⟨hP012, hdep012⟩ := hP₀.piecewise (· ∈ S₀) hP12
        have hE3_eq : {γ : σ →₀ ℕ | γ.subtypeDomain (· ∈ S₀) ∈ {δ : ↥S₀ →₀ ℕ | δ ≠ 0} ∧
            γ.subtypeDomain (· ∉ S₀) ∈ {δ : ↥{x : σ | x ∉ S₀} →₀ ℕ |
              δ.subtypeDomain p₁₂ ∈ {δ : {x // p₁₂ x} →₀ ℕ | δ ≠ 0} ∧
              δ.subtypeDomain (¬ p₁₂ ·) ∈ {δ : {x // ¬ p₁₂ x} →₀ ℕ | δ ≠ 0}}} = E 3 := by
          ext γ
          simp only [E, Set.mem_ofPred_eq]
          refine and_congr_right fun _ ↦ ?_
          have hne₁ : (γ.subtypeDomain (· ∉ S₀)).subtypeDomain p₁₂ ≠ 0 ↔
              γ.subtypeDomain (· ∈ S₁) ≠ 0 := by
            refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · ext ⟨x, hx⟩
              have hx0 : x ∉ S₀ := fun h0 ↦ Set.disjoint_left.mp h₀₁ h0 hx
              exact congrArg
                (fun f : {y : ↥{z : σ | z ∉ S₀} // p₁₂ y} →₀ ℕ ↦ f ⟨⟨x, hx0⟩, hx⟩) h
            · ext ⟨⟨x, hx0⟩, hx⟩
              exact congrArg (fun f : ↥S₁ →₀ ℕ ↦ f ⟨x, hx⟩) h
          have hne₂ : (γ.subtypeDomain (· ∉ S₀)).subtypeDomain (¬ p₁₂ ·) ≠ 0 ↔
              γ.subtypeDomain (· ∈ S₂) ≠ 0 := by
            refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · ext ⟨x, hx⟩
              have hx0 : x ∉ S₀ := fun h0 ↦ Set.disjoint_left.mp h₀₂ h0 hx
              have hx1 : ¬ x ∈ S₁ := fun h1 ↦ Set.disjoint_left.mp h₁₂ h1 hx
              exact congrArg
                (fun f : {y : ↥{z : σ | z ∉ S₀} // ¬ p₁₂ y} →₀ ℕ ↦ f ⟨⟨x, hx0⟩, hx1⟩) h
            · ext ⟨⟨x, hx0⟩, hx1⟩
              have hx2 : x ∈ S₂ := by
                rcases (huniv ▸ Set.mem_univ x : x ∈ S₀ ∪ S₁ ∪ S₂) with (h0 | h1) | h2
                · exact False.elim (hx0 h0)
                · exact False.elim (hx1 h1)
                · exact h2
              exact congrArg (fun f : ↥S₂ →₀ ℕ ↦ f ⟨x, hx2⟩) h
          change ((γ.subtypeDomain (· ∉ S₀)).subtypeDomain p₁₂ ≠ 0 ∧
            (γ.subtypeDomain (· ∉ S₀)).subtypeDomain (¬ p₁₂ ·) ≠ 0) ↔ _
          rw [hne₁, hne₂]
        have hZ1' : decompStanleyDepth (fun j ↦ (Z₁ j).map hp₁₂_eq.symm.toEmbedding) =
            decompStanleyDepth Z₁ := by
          simp [decompStanleyDepth_def]
        have hZ2' : decompStanleyDepth (fun k ↦ (Z₂ k).map hp₂_eq.symm.toEmbedding) =
            decompStanleyDepth Z₂ := by
          simp [decompStanleyDepth_def]
        rw [hE3_eq] at hP012
        rw [hdep12, hZ1', hZ2', ← add_assoc] at hdep012
        exact ⟨_, _, _, hP012, hdep012⟩
      obtain ⟨r, α, Z, hP, hdep⟩ := hpart3
      refine ⟨r, α, Z, hP, le_trans inf_le_right ?_⟩
      dsimp only [m]; rw [hdep, hd₀, hd₁, hd₂]
  obtain ⟨r, α, Z, hP, hd⟩ :=
    exists_isExponentConePartition_biUnion_of_pairwiseDisjoint hdisj hpart
  rw [hcover] at hP
  exact hd.trans (hP.le_stanleyDepth_ideal (isMonomialIdeal_coordVarIdeal K Set.univ))

/-- On any finite variable type `σ` with `3 ≤ Nat.card σ`, the homogeneous maximal ideal
`coordVarIdeal K Set.univ` has Stanley depth at least `2`. -/
theorem two_le_stanleyDepth_coordVarIdeal_univ_of_three_le {K σ : Type*} [Field K] [Finite σ]
    (hcard : 3 ≤ Nat.card σ) :
    2 ≤ stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
      (coordVarIdeal K (Set.univ : Set σ) : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  classical
  have _ := Fintype.ofFinite σ
  rw [Nat.card_eq_fintype_card] at hcard
  have h1 : 0 < Fintype.card σ := by omega
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp h1
  have hne0 : (Finset.univ.erase x₀ : Finset σ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]; omega
  obtain ⟨x₁, hx₁⟩ := hne0
  have hx₁₀ : x₁ ≠ x₀ := Finset.ne_of_mem_erase hx₁
  have hne1 : ((Finset.univ.erase x₀).erase x₁ : Finset σ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx₁,
      Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]; omega
  obtain ⟨x₂, hx₂⟩ := hne1
  let S₀ : Set σ := {x₀}
  let S₁ : Set σ := {x₁}
  let S₂ : Set σ := {x₀, x₁}ᶜ
  have hsplit := le_stanleyDepth_coordVarIdeal_univ_three_split (K := K) S₀ S₁ S₂
    (Set.disjoint_singleton.mpr hx₁₀.symm)
    (Set.disjoint_singleton_left.mpr (by simp [S₂]))
    (Set.disjoint_singleton_left.mpr (by simp [S₂]))
    (by ext x; by_cases hx0 : x = x₀ <;> by_cases hx1 : x = x₁ <;> simp [S₀, S₁, S₂, hx0, hx1])
    ⟨x₀, rfl⟩ ⟨x₁, rfl⟩ ⟨x₂, by
      have h := Finset.ne_of_mem_erase hx₂
      have h' := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx₂)
      simp [S₂, h, h']⟩
  have hne_top : ∀ (T : Set σ), T.Nonempty →
      coordVarIdeal K (Set.univ : Set ↥T) ≠ ⊤ := fun T _ htop ↦ by
    have h1 := (IsMonomialIdeal.le_coordVarIdeal_univ_iff_ne_top
      (isMonomialIdeal_coordVarIdeal K (Set.univ : Set ↥T))).mp le_rfl
    exact h1 htop
  have hm0 : 1 ≤ stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥S₀)
      (coordVarIdeal K (Set.univ : Set ↥S₀) : Submodule _ _)) :=
    one_le_stanleyDepth_ideal_of_isSquarefree
      (isSquarefreeMonomialIdeal_coordVarIdeal K (Set.univ : Set ↥S₀))
      (hne_top S₀ ⟨x₀, rfl⟩)
  have hm1 : 1 ≤ stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥S₁)
      (coordVarIdeal K (Set.univ : Set ↥S₁) : Submodule _ _)) :=
    one_le_stanleyDepth_ideal_of_isSquarefree
      (isSquarefreeMonomialIdeal_coordVarIdeal K (Set.univ : Set ↥S₁))
      (hne_top S₁ ⟨x₁, rfl⟩)
  have hm2 : 1 ≤ stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥S₂)
      (coordVarIdeal K (Set.univ : Set ↥S₂) : Submodule _ _)) :=
    one_le_stanleyDepth_ideal_of_isSquarefree
      (isSquarefreeMonomialIdeal_coordVarIdeal K (Set.univ : Set ↥S₂))
      (hne_top S₂ ⟨x₂, by
        have h := Finset.ne_of_mem_erase hx₂
        have h' := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx₂)
        simp [S₂, h, h']⟩)
  have hc0 : (1 : ℕ∞) ≤ (Nat.card ↥S₀ : ℕ∞) := by
    rw [Nat.card_coe_set_eq, Set.ncard_singleton]; rfl
  have hc1 : (1 : ℕ∞) ≤ (Nat.card ↥S₁ : ℕ∞) := by
    rw [Nat.card_coe_set_eq, Set.ncard_singleton]; rfl
  have hc2 : (1 : ℕ∞) ≤ (Nat.card ↥S₂ : ℕ∞) := by
    have hx₂S₂ : x₂ ∈ S₂ := by
      have h := Finset.ne_of_mem_erase hx₂
      have h' := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx₂)
      simp [S₂, h, h']
    have _ : Nonempty ↥S₂ := ⟨⟨x₂, hx₂S₂⟩⟩
    exact Nat.one_le_cast.mpr Nat.card_pos
  dsimp only at hsplit
  have h2_le : (2 : ℕ∞) ≤
      (stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥S₀)
          (coordVarIdeal K (Set.univ : Set ↥S₀) : Submodule _ _)) + (Nat.card ↥S₂ : ℕ∞)) ⊓
        (stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥S₁)
          (coordVarIdeal K (Set.univ : Set ↥S₁) : Submodule _ _)) + (Nat.card ↥S₀ : ℕ∞)) ⊓
        (stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥S₂)
          (coordVarIdeal K (Set.univ : Set ↥S₂) : Submodule _ _)) + (Nat.card ↥S₁ : ℕ∞)) ⊓
        (stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥S₀)
          (coordVarIdeal K (Set.univ : Set ↥S₀) : Submodule _ _)) +
          stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥S₁)
            (coordVarIdeal K (Set.univ : Set ↥S₁) : Submodule _ _)) +
          stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥S₂)
            (coordVarIdeal K (Set.univ : Set ↥S₂) : Submodule _ _))) :=
    le_inf (le_inf (le_inf
      ((by norm_num : (2 : ℕ∞) ≤ 1 + 1).trans (add_le_add hm0 hc2))
      ((by norm_num : (2 : ℕ∞) ≤ 1 + 1).trans (add_le_add hm1 hc0)))
      ((by norm_num : (2 : ℕ∞) ≤ 1 + 1).trans (add_le_add hm2 hc1)))
      ((by norm_num : (2 : ℕ∞) ≤ 1 + 1 + 1).trans (add_le_add (add_le_add hm0 hm1) hm2))
  exact h2_le.trans hsplit

/-- Over any field, the homogeneous maximal ideal in `9` variables has Stanley depth `5`. -/
theorem stanleyDepth_coordVarIdeal_univ_fin_nine {K : Type*} [Field K] :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K (Fin 9))
        (coordVarIdeal K (Set.univ : Set (Fin 9)) :
          Submodule (MvPolynomial (Fin 9) K) (MvPolynomial (Fin 9) K))) = 5 := by
  have hle : stanleyDepth (submoduleMultigradedPiece (multigradedPiece K (Fin 9))
      (coordVarIdeal K (Set.univ : Set (Fin 9)) :
        Submodule (MvPolynomial (Fin 9) K) (MvPolynomial (Fin 9) K))) ≤ 5 := by
    simpa using stanleyDepth_coordVarIdeal_univ_le (K := K) (σ := Fin 9)
  refine le_antisymm hle ?_
  let S₀ : Set (Fin 9) := {i : Fin 9 | (i : ℕ) < 3}
  let S₁ : Set (Fin 9) := {i : Fin 9 | 3 ≤ (i : ℕ) ∧ (i : ℕ) < 6}
  let S₂ : Set (Fin 9) := {i : Fin 9 | 6 ≤ (i : ℕ)}
  have hc0 : Nat.card ↥S₀ = 3 := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    decide
  have hc1 : Nat.card ↥S₁ = 3 := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    decide
  have hc2 : Nat.card ↥S₂ = 3 := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    decide
  have hm0 := two_le_stanleyDepth_coordVarIdeal_univ_of_three_le (K := K) hc0.ge
  have hm1 := two_le_stanleyDepth_coordVarIdeal_univ_of_three_le (K := K) hc1.ge
  have hm2 := two_le_stanleyDepth_coordVarIdeal_univ_of_three_le (K := K) hc2.ge
  have hsplit := le_stanleyDepth_coordVarIdeal_univ_three_split (K := K) S₀ S₁ S₂
    (Set.disjoint_left.mpr fun _ h0 h1 ↦ by simp only [S₀, S₁, Set.mem_ofPred_eq] at h0 h1; omega)
    (Set.disjoint_left.mpr fun _ h0 h2 ↦ by simp only [S₀, S₂, Set.mem_ofPred_eq] at h0 h2; omega)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [S₁, S₂, Set.mem_ofPred_eq] at h1 h2; omega)
    (by ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, S₀, S₁, S₂, Set.mem_univ, iff_true]
        omega)
    ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩
  dsimp only at hsplit
  have h5 : (5 : ℕ∞) ≤
      (stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥S₀)
          (coordVarIdeal K (Set.univ : Set ↥S₀) : Submodule _ _)) + (Nat.card ↥S₂ : ℕ∞)) ⊓
        (stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥S₁)
          (coordVarIdeal K (Set.univ : Set ↥S₁) : Submodule _ _)) + (Nat.card ↥S₀ : ℕ∞)) ⊓
        (stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥S₂)
          (coordVarIdeal K (Set.univ : Set ↥S₂) : Submodule _ _)) + (Nat.card ↥S₁ : ℕ∞)) ⊓
        (stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥S₀)
          (coordVarIdeal K (Set.univ : Set ↥S₀) : Submodule _ _)) +
          stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥S₁)
            (coordVarIdeal K (Set.univ : Set ↥S₁) : Submodule _ _)) +
          stanleyDepth (submoduleMultigradedPiece (multigradedPiece K ↥S₂)
            (coordVarIdeal K (Set.univ : Set ↥S₂) : Submodule _ _))) :=
    le_inf (le_inf (le_inf
      ((by norm_num : (5 : ℕ∞) ≤ 2 + 3).trans (add_le_add hm0 (Nat.cast_le.mpr hc2.ge)))
      ((by norm_num : (5 : ℕ∞) ≤ 2 + 3).trans (add_le_add hm1 (Nat.cast_le.mpr hc0.ge))))
      ((by norm_num : (5 : ℕ∞) ≤ 2 + 3).trans (add_le_add hm2 (Nat.cast_le.mpr hc1.ge))))
      ((by norm_num : (5 : ℕ∞) ≤ 2 + 2 + 2).trans (add_le_add (add_le_add hm0 hm1) hm2))
  exact h5.trans hsplit

end MaximalIdealStanleyDepth

end MvPolynomial
