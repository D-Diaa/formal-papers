module

public import PaperLib.Combinatorics.Matroid.Catalan
public import PaperLib.Combinatorics.MatroidHodge.WhitneyPolynomial
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

import PaperLib.Order.Interval.ShellablePoset

/-!
# Matroid Simplicial Complexes, Flat Intervals, and Activity Evaluations

Foundational combinatorial and order-theoretic infrastructure for matroid complexes and flat-lattice
intervals on arbitrary matroids `M : Matroid α`:

- Independence complex `Matroid.independenceComplex` as a `PreAbstractSimplicialComplex α`, with
  purity (`Matroid.isPure_indepComplex`), facet characterization
  (`Matroid.isFacet_indepComplex_iff`), and restriction compatibility
  (`Matroid.mem_indepComplex_restrict`).
- Bergman complex `Matroid.bergmanComplex` on `Set.Ioo (⊥ : M.Flat) ⊤` and coned Bergman complex
  `Matroid.coneBergmanComplex` on `{F : M.Flat // F < ⊤}`, with purity
  (`Matroid.isPure_bergmanComplex`, `Matroid.isPure_coneBergmanComplex`) and cone structure
  (`Matroid.isCone_coneBergmanComplex`).
- Flat-lattice interval order isomorphisms `Matroid.Flat.contractOrderIsoIci`,
  `Matroid.Flat.contractProperOrderIsoIoo`, `Matroid.Flat.contractLtTopOrderIsoIco`, and
  `Matroid.Flat.restrictOrderIsoIic`, together with `Matroid.Flat.contract_rank`,
  `Matroid.Flat.restrict_rank`, and `Matroid.Flat.contract_loopless`.
- Tutte polynomial activity-count evaluations at `(0, 1)` and `(1, 0)`
  (`Matroid.eval_zero_one_tuttePoly_eq_ncard_internalActivity`,
  `Matroid.eval_one_zero_tuttePoly_eq_ncard_externalActivity`,
  `Matroid.eval_zero_one_tuttePoly_nonneg`, `Matroid.eval_one_zero_tuttePoly_nonneg`).
- Concrete witnesses on `Matroid.unif 2 3`, `Matroid.unif 1 1`, and `loopyOn {(0 : ℕ)}`.

## Main declarations

- `Matroid.independenceComplex`, `Matroid.independenceComplex_def`,
  `Matroid.mem_independenceComplex_iff`, `Matroid.mem_indepComplex_restrict`,
  `Matroid.isPure_indepComplex`, `Matroid.isFacet_indepComplex_iff`.
- `Matroid.bergmanComplex`, `Matroid.bergmanComplex_def`, `Matroid.mem_bergmanComplex_iff`,
  `Matroid.isPure_bergmanComplex`, `Matroid.dimension_bergmanComplex`.
- `Matroid.coneBergmanComplex`, `Matroid.coneBergmanComplex_def`,
  `Matroid.mem_coneBergmanComplex_iff`, `Matroid.isPure_coneBergmanComplex`,
  `Matroid.isCone_coneBergmanComplex`.
- `Matroid.Flat.rk_bot`, `Matroid.Flat.rk_top`, `Matroid.Flat.bot_lt_top_of_one_le_rank`,
  `Matroid.Flat.isEmpty_Ioo_bot_top_of_rank_le_one`, `Matroid.Flat.contract_loopless`,
  `Matroid.Flat.contract_rank`, `Matroid.Flat.restrict_rank`,
  `Matroid.Flat.contractOrderIsoIci`, `Matroid.Flat.coe_contractOrderIsoIci_apply`,
  `Matroid.Flat.coe_contractOrderIsoIci_symm_apply`, `Matroid.Flat.contractProperOrderIsoIoo`,
  `Matroid.Flat.coe_contractProperOrderIsoIoo_apply`,
  `Matroid.Flat.coe_contractProperOrderIsoIoo_symm_apply`,
  `Matroid.Flat.contractLtTopOrderIsoIco`,
  `Matroid.Flat.coe_contractLtTopOrderIsoIco_apply`,
  `Matroid.Flat.coe_contractLtTopOrderIsoIco_symm_apply`,
  `Matroid.Flat.restrictOrderIsoIic`, `Matroid.Flat.coe_restrictOrderIsoIic_apply`,
  `Matroid.Flat.coe_restrictOrderIsoIic_symm_apply`.
- `Matroid.eval_zero_one_tuttePoly_eq_ncard_internalActivity`,
  `Matroid.eval_one_zero_tuttePoly_eq_ncard_externalActivity`,
  `Matroid.eval_zero_one_tuttePoly_nonneg`, `Matroid.eval_one_zero_tuttePoly_nonneg`.
- `Matroid.unif_two_three_complex_witness`, `Matroid.unif_two_three_coneBergmanComplex_isCone`,
  `Matroid.loopyOn_and_unif_one_one_flat_witness`,
  `Matroid.unif_two_three_tutte_activity_witness`.
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. Flat Rank Extremals and Rank-One Degeneracy -/

namespace Flat
section RankBounds
variable {α : Type*} {M : Matroid α}

/-- The bottom flat `⊥ : M.Flat` (the loop set) has rank `0`. -/
theorem rk_bot (M : Matroid α) : M.rk ((⊥ : M.Flat) : Set α) = 0 := by
  rw [coe_bot, loops, rk_closure_eq, rk_empty]

/-- The top flat `⊤ : M.Flat` (the ground set) has rank `M.rank`. -/
theorem rk_top (M : Matroid α) : M.rk ((⊤ : M.Flat) : Set α) = M.rank := by
  rw [coe_top, rk_ground]

/-- Whenever `1 ≤ M.rank`, the bottom flat `⊥` is strictly below the top flat `⊤`. -/
theorem bot_lt_top_of_one_le_rank {M : Matroid α} (hr : 1 ≤ M.rank) : (⊥ : M.Flat) < ⊤ :=
  bot_lt_iff_ne_bot.mpr fun htop ↦ by
    have h0 := congrArg (fun F : M.Flat ↦ M.rk (F : Set α)) htop
    rw [rk_top, rk_bot] at h0
    omega

/-- In a finite-rank matroid of rank at most `1`, there are no proper flats strictly between
`⊥` and `⊤`. -/
theorem isEmpty_Ioo_bot_top_of_rank_le_one [RankFinite M] (hr : M.rank ≤ 1) :
    IsEmpty (Set.Ioo (⊥ : M.Flat) ⊤) :=
  ⟨fun ⟨F, hbot, htop⟩ ↦ by
    have h1 := grade_strictMono (𝕆 := ℕ) hbot
    have h2 := grade_strictMono (𝕆 := ℕ) htop
    simp only [grade_nat_eq_rk, rk_bot, rk_top] at h1 h2
    omega⟩

end RankBounds
end Flat

/-! ### 2. Matroid Independence, Bergman, and Coned Bergman Complexes -/

section IndepComplex
variable {α : Type*} {M : Matroid α}

/-- The independence complex of a matroid `M`, whose faces are the nonempty finite independent
subsets of `M`. -/
def independenceComplex (M : Matroid α) : PreAbstractSimplicialComplex α where
  faces := {I : Finset α | I.Nonempty ∧ M.Indep (I : Set α)}
  isRelLowerSet_faces := fun {_} ⟨hIne, hI⟩ ↦
    ⟨hIne, fun _ hJI hJne ↦ ⟨hJne, hI.subset (Finset.coe_subset.mpr hJI)⟩⟩

/-- Definitional face-set formula for `Matroid.independenceComplex`. -/
theorem independenceComplex_def (M : Matroid α) :
    M.independenceComplex.faces = {I : Finset α | I.Nonempty ∧ M.Indep (I : Set α)} := rfl

/-- A finite set `I : Finset α` is a face of `M.independenceComplex` iff it is nonempty and
independent in `M`. -/
@[simp, grind =] theorem mem_independenceComplex_iff {I : Finset α} :
    I ∈ M.independenceComplex ↔ I.Nonempty ∧ M.Indep (I : Set α) := Iff.rfl

/-- Membership in the independence complex of a restriction `M ↾ R` reduces to membership in
`M.independenceComplex` together with containment `(I : Set α) ⊆ R`. -/
theorem mem_indepComplex_restrict {R : Set α} {I : Finset α} :
    I ∈ (M ↾ R).independenceComplex ↔ I ∈ M.independenceComplex ∧ (I : Set α) ⊆ R := by
  simp [mem_independenceComplex_iff, and_assoc]

/-- For a finite-rank matroid `M` with `1 ≤ M.rank`, the independence complex
`M.independenceComplex` is pure of dimension `M.rank - 1`. -/
theorem isPure_indepComplex (M : Matroid α) [RankFinite M] (hr : 1 ≤ M.rank) :
    M.independenceComplex.IsPure (M.rank - 1) := by
  classical
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun I hI ↦ ?_
  obtain ⟨hIne, hIind⟩ := mem_independenceComplex_iff.mp hI
  obtain ⟨B, hB, hIB⟩ := hIind.exists_isBase_superset
  let J : Finset α := hB.finite.toFinset
  have hJcoe : (J : Set α) = B := hB.finite.coe_toFinset
  have hIJ : I ⊆ J := by
    rw [← Finset.coe_subset, hJcoe]
    exact hIB
  have hJcard : J.card = M.rank := by
    rw [← Set.ncard_coe_finset, hJcoe, hB.ncard_eq_rank]
  refine ⟨J, mem_independenceComplex_iff.mpr ⟨hIne.mono hIJ, hJcoe ▸ hB.indep⟩, hIJ, ?_⟩
  omega

/-- For a finite-rank matroid `M` with `1 ≤ M.rank`, the maximal faces (facets) of
`M.independenceComplex` are precisely the finite sets whose coercions are bases of `M`. -/
theorem isFacet_indepComplex_iff [RankFinite M] (hr : 1 ≤ M.rank) {I : Finset α} :
    Maximal (· ∈ M.independenceComplex) I ↔ M.IsBase (I : Set α) := by
  classical
  constructor
  · rintro ⟨hI, hmax⟩
    obtain ⟨hIne, hIind⟩ := mem_independenceComplex_iff.mp hI
    obtain ⟨B, hB, hIB⟩ := hIind.exists_isBase_superset
    let J : Finset α := hB.finite.toFinset
    have hJcoe : (J : Set α) = B := hB.finite.coe_toFinset
    have hIJ : I ⊆ J := by
      rw [← Finset.coe_subset, hJcoe]
      exact hIB
    have hJmem : J ∈ M.independenceComplex :=
      mem_independenceComplex_iff.mpr ⟨hIne.mono hIJ, hJcoe ▸ hB.indep⟩
    have hJI : J ⊆ I := hmax hJmem hIJ
    have hEq : (I : Set α) = B := Subset.antisymm hIB (hJcoe ▸ Finset.coe_subset.mpr hJI)
    exact hEq ▸ hB
  · intro hB
    have hIne : I.Nonempty := Finset.card_pos.mp <| by
      have hcard : I.card = M.rank := by rw [← Set.ncard_coe_finset, hB.ncard_eq_rank]
      omega
    refine ⟨mem_independenceComplex_iff.mpr ⟨hIne, hB.indep⟩, fun J hJ hIJ ↦ ?_⟩
    have hJind : M.Indep (J : Set α) := (mem_independenceComplex_iff.mp hJ).2
    have hEq : (I : Set α) = (J : Set α) := hB.eq_of_subset_indep hJind (Finset.coe_subset.mpr hIJ)
    exact Finset.coe_subset.mp hEq.symm.subset

end IndepComplex

section BergmanComplex
variable {α : Type*} {M : Matroid α}

/-- The Bergman complex (order complex of proper flats `Set.Ioo (⊥ : M.Flat) ⊤`) of a matroid
`M`. -/
noncomputable def bergmanComplex (M : Matroid α) :
    AbstractSimplicialComplex (Set.Ioo (⊥ : M.Flat) ⊤) :=
  TauCeti.AbstractSimplicialComplex.orderComplex (Set.Ioo (⊥ : M.Flat) ⊤)

/-- Definitional unfolding of `Matroid.bergmanComplex`. -/
theorem bergmanComplex_def (M : Matroid α) :
    M.bergmanComplex =
      TauCeti.AbstractSimplicialComplex.orderComplex (Set.Ioo (⊥ : M.Flat) ⊤) := rfl

/-- Faces of `M.bergmanComplex` are precisely the nonempty finite chains in
`Set.Ioo (⊥ : M.Flat) ⊤`. -/
@[simp, grind =] theorem mem_bergmanComplex_iff {σ : Finset (Set.Ioo (⊥ : M.Flat) ⊤)} :
    σ ∈ M.bergmanComplex ↔ σ.Nonempty ∧ IsChain (· ≤ ·) (σ : Set (Set.Ioo (⊥ : M.Flat) ⊤)) := by
  rw [bergmanComplex_def, TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff]

/-- For a finite-rank matroid `M`, the Bergman complex `M.bergmanComplex` is pure of dimension
`M.rank - 2` (vacuously when `M.rank ≤ 1`). -/
theorem isPure_bergmanComplex (M : Matroid α) [RankFinite M] :
    M.bergmanComplex.toPreAbstractSimplicialComplex.IsPure (M.rank - 2) := by
  have hpure := Order.isPure_orderComplex_Ioo (⊥ : M.Flat) ⊤
  rw [Flat.grade_nat_eq_rk, Flat.grade_nat_eq_rk, Flat.rk_top, Flat.rk_bot, Nat.sub_zero] at hpure
  exact hpure

/-- For a finite-rank matroid `M` with `2 ≤ M.rank`, the Bergman complex `M.bergmanComplex` is
nonvoid of exact dimension `M.rank - 2`. -/
theorem dimension_bergmanComplex (M : Matroid α) [RankFinite M] (hr : 2 ≤ M.rank) :
    M.bergmanComplex.dimension = ((M.rank - 2 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBne : B.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hB.ncard_eq_rank]; omega)
  obtain ⟨e, heB⟩ := hBne
  have he_nl : M.IsNonloop e := hB.indep.isNonloop_of_mem heB
  let F : M.Flat := Flat.ofClosure M {e}
  have hFrk : M.rk (F : Set α) = 1 := by
    change M.rk (M.closure {e}) = 1
    rw [rk_closure_eq, he_nl.indep.rk_eq_ncard, ncard_singleton]
  have hbot : (⊥ : M.Flat) < F := bot_lt_iff_ne_bot.mpr fun hEq ↦ by
    have h0 := congrArg (fun G : M.Flat ↦ M.rk (G : Set α)) hEq
    rw [Flat.rk_bot, hFrk] at h0
    omega
  have htop : F < (⊤ : M.Flat) := lt_top_iff_ne_top.mpr fun hEq ↦ by
    have h1 := congrArg (fun G : M.Flat ↦ M.rk (G : Set α)) hEq
    rw [Flat.rk_top, hFrk] at h1
    omega
  have hne : M.bergmanComplex.toPreAbstractSimplicialComplex ≠ ⊥ := fun hbot_eq ↦ by
    have hmem : ({⟨F, hbot, htop⟩} : Finset (Set.Ioo (⊥ : M.Flat) ⊤)) ∈
        M.bergmanComplex.toPreAbstractSimplicialComplex :=
      M.bergmanComplex.singleton_mem ⟨F, hbot, htop⟩
    rw [hbot_eq] at hmem
    exact hmem.elim
  rw [← AbstractSimplicialComplex.dimension_toPreAbstractSimplicialComplex]
  exact (isPure_bergmanComplex M).dimension_eq hne

/-- The coned Bergman complex (order complex of `{F : M.Flat // F < ⊤}`) of a matroid `M`. -/
noncomputable def coneBergmanComplex (M : Matroid α) :
    AbstractSimplicialComplex {F : M.Flat // F < ⊤} :=
  TauCeti.AbstractSimplicialComplex.orderComplex {F : M.Flat // F < ⊤}

/-- Definitional unfolding of `Matroid.coneBergmanComplex`. -/
theorem coneBergmanComplex_def (M : Matroid α) :
    M.coneBergmanComplex =
      TauCeti.AbstractSimplicialComplex.orderComplex {F : M.Flat // F < ⊤} := rfl

/-- Faces of `M.coneBergmanComplex` are precisely the nonempty finite chains in
`{F : M.Flat // F < ⊤}`. -/
@[simp, grind =] theorem mem_coneBergmanComplex_iff {σ : Finset {F : M.Flat // F < ⊤}} :
    σ ∈ M.coneBergmanComplex ↔
      σ.Nonempty ∧ IsChain (· ≤ ·) (σ : Set {F : M.Flat // F < ⊤}) := by
  rw [coneBergmanComplex_def, TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff]

private lemma lift_ltTop_chain [DecidableEq M.Flat] {σ : Finset {F : M.Flat // F < ⊤}}
    {τ₀ : Finset M.Flat} (hτ₀_sub : ∀ F ∈ τ₀, F < ⊤)
    (hσ_sub : σ.image Subtype.val ⊆ τ₀) (hτ₀_ch : IsChain (· ≤ ·) (τ₀ : Set M.Flat)) :
    ∃ τ : Finset {F : M.Flat // F < ⊤},
      σ ⊆ τ ∧ IsChain (· ≤ ·) (τ : Set {F : M.Flat // F < ⊤}) ∧ τ.card = τ₀.card := by
  let τ : Finset {F : M.Flat // F < ⊤} := τ₀.attach.image fun F ↦ ⟨F.1, hτ₀_sub F.1 F.2⟩
  have hτ_img : τ.image Subtype.val = τ₀ := by
    ext F
    simp only [τ, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨_, _, ⟨_, hG, hEq⟩, hF⟩ ↦ by subst hF; cases hEq; exact hG,
      fun hF ↦ ⟨F, hτ₀_sub F hF, ⟨F, hF, rfl⟩, rfl⟩⟩
  refine ⟨τ, fun u hu ↦ Finset.mem_image.mpr
      ⟨⟨u.1, hσ_sub (Finset.mem_image_of_mem Subtype.val hu)⟩, Finset.mem_attach _ _,
        Subtype.ext rfl⟩,
    fun a ha b hb hab ↦ hτ₀_ch (hτ_img ▸ Finset.mem_image_of_mem Subtype.val ha)
      (hτ_img ▸ Finset.mem_image_of_mem Subtype.val hb) (Subtype.coe_ne_coe.mpr hab),
    by rw [← Finset.card_image_of_injective τ Subtype.val_injective, hτ_img]⟩

/-- For a finite-rank matroid `M` with `1 ≤ M.rank`, the coned Bergman complex
`M.coneBergmanComplex` is pure of dimension `M.rank - 1`. -/
theorem isPure_coneBergmanComplex (M : Matroid α) [RankFinite M] (hr : 1 ≤ M.rank) :
    M.coneBergmanComplex.toPreAbstractSimplicialComplex.IsPure (M.rank - 1) := by
  classical
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_coneBergmanComplex_iff] at hσ
  obtain ⟨τP, hsubP, hτPch, hτPIcc, _, hyτ, hτPcard⟩ :=
    Order.exists_extension_chain_Icc (bot_le : (⊥ : M.Flat) ≤ ⊤) (σ := σ.image Subtype.val)
      (by simpa only [Finset.coe_image] using (Subtype.mono_coe _).isChain_image hσ.2)
      (fun _ _ ↦ ⟨bot_le, le_top⟩)
  obtain ⟨τ, hστ, hτch, hτcard⟩ := lift_ltTop_chain
    (τ₀ := τP.erase ⊤)
    (fun F hF ↦ let ⟨hne, hFτ⟩ := Finset.mem_erase.mp hF
      lt_of_le_of_ne (hτPIcc F hFτ).2 hne)
    (fun F hF ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hF
      exact Finset.mem_erase.mpr ⟨u.2.ne, hsubP (Finset.mem_image_of_mem Subtype.val hu)⟩)
    (hτPch.mono fun _ hF ↦ Finset.erase_subset ⊤ τP hF)
  rw [Flat.grade_nat_eq_rk, Flat.grade_nat_eq_rk, Flat.rk_top, Flat.rk_bot, Nat.sub_zero] at hτPcard
  refine ⟨τ, ?_, hστ, ?_⟩
  · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_coneBergmanComplex_iff]
    exact ⟨hσ.1.mono hστ, hτch⟩
  · rw [hτcard, Finset.card_erase_of_mem hyτ, hτPcard]
    omega

/-- Whenever `1 ≤ M.rank`, `M.coneBergmanComplex` is a simplicial cone with apex `⊥`. -/
theorem isCone_coneBergmanComplex (M : Matroid α) [DecidableEq {F : M.Flat // F < ⊤}]
    (hr : 1 ≤ M.rank) :
    M.coneBergmanComplex.toPreAbstractSimplicialComplex.IsCone
      ⟨⊥, Flat.bot_lt_top_of_one_le_rank hr⟩ where
  apex_mem := M.coneBergmanComplex.singleton_mem ⟨⊥, Flat.bot_lt_top_of_one_le_rank hr⟩
  insert_mem σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_coneBergmanComplex_iff] at hσ ⊢
    refine ⟨Finset.insert_nonempty _ _, fun x hx y hy hxy ↦ ?_⟩
    simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · exact Or.inl (Subtype.mk_le_mk.mpr bot_le)
    · exact Or.inr (Subtype.mk_le_mk.mpr bot_le)
    · exact hσ.2 hx hy hxy

end BergmanComplex

/-! ### 3. Flat-Lattice Interval Order Isomorphisms and Minor Properties -/

namespace Flat
section IntervalsAndMinors
variable {α : Type*} {M : Matroid α}

/-- Contracting any bundled flat `F : M.Flat` produces a loopless matroid `M ／ F`. -/
theorem contract_loopless (F : M.Flat) : (M ／ (F : Set α)).Loopless := by
  have h := minor_interval_loopless M (le_top : F ≤ ⊤)
  rwa [coe_top, restrict_ground_eq_self] at h

/-- In a finite-rank matroid `M`, contracting a bundled flat `F` drops rank by `M.rk F`. -/
theorem contract_rank [RankFinite M] (F : M.Flat) :
    (M ／ (F : Set α)).rank = M.rank - M.rk (F : Set α) := by
  have h := minor_interval_rank M (le_top : F ≤ ⊤)
  rwa [coe_top, restrict_ground_eq_self, rk_ground] at h

/-- Restricting a matroid `M` to a bundled flat `F` yields a matroid of rank `M.rk F`. -/
theorem restrict_rank (F : M.Flat) : (M ↾ (F : Set α)).rank = M.rk (F : Set α) := by
  rw [← rk_ground, restrict_ground_eq, restrict_rk_eq M Subset.rfl]

/-- Order isomorphism `(M ／ F).Flat ≃o Set.Ici F` induced by `Flat.intervalOrderIsoMinorFlat`
at the upper interval `[F, ⊤]`. -/
def contractOrderIsoIci (F : M.Flat) : (M ／ (F : Set α)).Flat ≃o Set.Ici F :=
  let e₁ : (M ／ (F : Set α)).Flat ≃o ((M ↾ ((⊤ : M.Flat) : Set α)) ／ (F : Set α)).Flat :=
    { toFun := fun G ↦ ⟨(G : Set α), by
        let S : Set α := G
        let SF : Set α := F
        have hEq : M ↾ ((⊤ : M.Flat) : Set α) = M := by rw [coe_top, restrict_ground_eq_self]
        change ((M ↾ ((⊤ : M.Flat) : Set α)) ／ SF).IsFlat S
        rw [hEq]
        exact G.isFlat⟩
      invFun := fun K ↦ ⟨(K : Set α), by
        let S : Set α := K
        let SF : Set α := F
        have hEq : M ↾ ((⊤ : M.Flat) : Set α) = M := by rw [coe_top, restrict_ground_eq_self]
        have hK : ((M ↾ ((⊤ : M.Flat) : Set α)) ／ SF).IsFlat S := K.isFlat
        rwa [hEq] at hK⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let e₂ : Set.Icc F ⊤ ≃o Set.Ici F :=
    { toFun := fun H ↦ ⟨H.1, H.2.1⟩
      invFun := fun H ↦ ⟨H.1, H.2, le_top⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  (e₁.trans (intervalOrderIsoMinorFlat M (le_top : F ≤ ⊤)).symm).trans e₂

/-- Underlying set of the image of a contraction flat under `Flat.contractOrderIsoIci`. -/
@[simp, norm_cast, grind =] theorem coe_contractOrderIsoIci_apply (F : M.Flat)
    (G : (M ／ (F : Set α)).Flat) :
    ((contractOrderIsoIci F G : M.Flat) : Set α) = (G : Set α) ∪ F := by
  let S : Set α := G
  let SF : Set α := F
  have hEq : M ↾ ((⊤ : M.Flat) : Set α) = M := by rw [coe_top, restrict_ground_eq_self]
  have hS : ((M ↾ ((⊤ : M.Flat) : Set α)) ／ SF).IsFlat S := by
    rw [hEq]
    exact G.isFlat
  simpa [contractOrderIsoIci] using
    coe_intervalOrderIsoMinorFlat_symm_apply M (le_top : F ≤ ⊤) ⟨S, hS⟩

/-- Underlying set of the inverse image of an upper flat under `Flat.contractOrderIsoIci`. -/
@[simp, norm_cast, grind =] theorem coe_contractOrderIsoIci_symm_apply (F : M.Flat)
    (H : Set.Ici F) :
    (((contractOrderIsoIci F).symm H : (M ／ (F : Set α)).Flat) : Set α) = (H.1 : Set α) \ F := by
  simpa [contractOrderIsoIci] using
    coe_intervalOrderIsoMinorFlat_apply M (le_top : F ≤ ⊤) ⟨H.1, H.2, le_top⟩

/-- Order isomorphism between the proper flats of `M ／ F` and the open interval `Set.Ioo F ⊤`
in `M.Flat`. -/
def contractProperOrderIsoIoo (F : M.Flat) :
    Set.Ioo (⊥ : (M ／ (F : Set α)).Flat) ⊤ ≃o Set.Ioo F ⊤ where
  toFun G := ⟨(contractOrderIsoIci F G.1 : M.Flat),
    ⟨by
      change (⊥ : Set.Ici F) < contractOrderIsoIci F G.1
      rw [← OrderIso.map_bot (contractOrderIsoIci F), OrderIso.lt_iff_lt]
      exact G.2.1,
     by
      change contractOrderIsoIci F G.1 < (⊤ : Set.Ici F)
      rw [← OrderIso.map_top (contractOrderIsoIci F), OrderIso.lt_iff_lt]
      exact G.2.2⟩⟩
  invFun H := ⟨(contractOrderIsoIci F).symm ⟨H.1, H.2.1.le⟩,
    ⟨by
      rw [← OrderIso.map_bot (contractOrderIsoIci F).symm, OrderIso.lt_iff_lt]
      exact H.2.1,
     by
      rw [← OrderIso.map_top (contractOrderIsoIci F).symm, OrderIso.lt_iff_lt]
      exact H.2.2⟩⟩
  left_inv G := Subtype.ext ((contractOrderIsoIci F).symm_apply_apply G.1)
  right_inv H := Subtype.ext <|
    congrArg (Subtype.val : Set.Ici F → M.Flat)
      ((contractOrderIsoIci F).apply_symm_apply ⟨H.1, H.2.1.le⟩)
  map_rel_iff' := (contractOrderIsoIci F).le_iff_le

/-- Underlying ambient flat of the image under `Flat.contractProperOrderIsoIoo`. -/
@[simp, grind =] theorem coe_contractProperOrderIsoIoo_apply (F : M.Flat)
    (G : Set.Ioo (⊥ : (M ／ (F : Set α)).Flat) ⊤) :
    ((contractProperOrderIsoIoo F G : Set.Ioo F ⊤) : M.Flat) =
      (contractOrderIsoIci F G.1 : M.Flat) := rfl

/-- Underlying contraction flat of the inverse image under `Flat.contractProperOrderIsoIoo`. -/
@[simp, grind =] theorem coe_contractProperOrderIsoIoo_symm_apply (F : M.Flat)
    (H : Set.Ioo F ⊤) :
    (((contractProperOrderIsoIoo F).symm H : Set.Ioo (⊥ : (M ／ (F : Set α)).Flat) ⊤) :
      (M ／ (F : Set α)).Flat) = (contractOrderIsoIci F).symm ⟨H.1, H.2.1.le⟩ := rfl

/-- Order isomorphism between the non-top flats `{G : (M ／ F).Flat // G < ⊤}` and the
half-open interval `Set.Ico F ⊤` in `M.Flat`. -/
def contractLtTopOrderIsoIco (F : M.Flat) :
    {G : (M ／ (F : Set α)).Flat // G < ⊤} ≃o Set.Ico F ⊤ where
  toFun G := ⟨(contractOrderIsoIci F G.1 : M.Flat),
    ⟨(contractOrderIsoIci F G.1).2,
      by
        change contractOrderIsoIci F G.1 < (⊤ : Set.Ici F)
        rw [← OrderIso.map_top (contractOrderIsoIci F), OrderIso.lt_iff_lt]
        exact G.2⟩⟩
  invFun H := ⟨(contractOrderIsoIci F).symm ⟨H.1, H.2.1⟩,
    by
      rw [← OrderIso.map_top (contractOrderIsoIci F).symm, OrderIso.lt_iff_lt]
      exact H.2.2⟩
  left_inv G := Subtype.ext ((contractOrderIsoIci F).symm_apply_apply G.1)
  right_inv H := Subtype.ext <|
    congrArg (Subtype.val : Set.Ici F → M.Flat)
      ((contractOrderIsoIci F).apply_symm_apply ⟨H.1, H.2.1⟩)
  map_rel_iff' := (contractOrderIsoIci F).le_iff_le

/-- Underlying ambient flat of the image under `Flat.contractLtTopOrderIsoIco`. -/
@[simp, grind =] theorem coe_contractLtTopOrderIsoIco_apply (F : M.Flat)
    (G : {G : (M ／ (F : Set α)).Flat // G < ⊤}) :
    ((contractLtTopOrderIsoIco F G : Set.Ico F ⊤) : M.Flat) =
      (contractOrderIsoIci F G.1 : M.Flat) := rfl

/-- Underlying contraction flat of the inverse image under `Flat.contractLtTopOrderIsoIco`. -/
@[simp, grind =] theorem coe_contractLtTopOrderIsoIco_symm_apply (F : M.Flat)
    (H : Set.Ico F ⊤) :
    (((contractLtTopOrderIsoIco F).symm H : {G : (M ／ (F : Set α)).Flat // G < ⊤}) :
      (M ／ (F : Set α)).Flat) = (contractOrderIsoIci F).symm ⟨H.1, H.2.1⟩ := rfl

/-- Characterization of flats in the restriction `M ↾ (F : Set α)` of `M` to a flat `F`. -/
theorem restrict_isFlat_iff (M : Matroid α) (F : M.Flat) {X : Set α} :
    (M ↾ (F : Set α)).IsFlat X ↔ X ⊆ (F : Set α) ∧ M.IsFlat X := by
  refine ⟨fun hX ↦ ⟨by simpa using hX.subset_ground, ?_⟩, fun ⟨hXF, hFlat⟩ ↦ ?_⟩
  · have hXF : X ⊆ (F : Set α) := by simpa using hX.subset_ground
    rw [isFlat_iff_closure_eq]
    have hcl := hX.closure
    rwa [restrict_closure_eq M hXF F.subset_ground,
      inter_eq_self_of_subset_left (F.closure_coe ▸ M.closure_subset_closure hXF)] at hcl
  · rw [isFlat_iff_closure_eq, restrict_closure_eq M hXF F.subset_ground, hFlat.closure,
      inter_eq_self_of_subset_left hXF]

/-- Order isomorphism `(M ↾ F).Flat ≃o Set.Iic F` identifying flats of `M ↾ F` with the
principal ideal `Set.Iic F` in `M.Flat`. -/
def restrictOrderIsoIic (F : M.Flat) : (M ↾ (F : Set α)).Flat ≃o Set.Iic F where
  toFun G := ⟨⟨(G : Set α), ((restrict_isFlat_iff M F).mp G.isFlat).2⟩,
    ((restrict_isFlat_iff M F).mp G.isFlat).1⟩
  invFun H := ⟨(H.1 : Set α), (restrict_isFlat_iff M F).mpr ⟨H.2, H.1.isFlat⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Underlying set of the image of a restriction flat under `Flat.restrictOrderIsoIic`. -/
@[simp, norm_cast, grind =] theorem coe_restrictOrderIsoIic_apply (F : M.Flat)
    (G : (M ↾ (F : Set α)).Flat) :
    ((restrictOrderIsoIic F G : M.Flat) : Set α) = (G : Set α) := rfl

/-- Underlying set of the inverse image of a sub-flat under `Flat.restrictOrderIsoIic`. -/
@[simp, grind =] theorem coe_restrictOrderIsoIic_symm_apply (F : M.Flat)
    (H : Set.Iic F) :
    (((restrictOrderIsoIic F).symm H : (M ↾ (F : Set α)).Flat) : Set α) = (H.1 : Set α) := rfl

end IntervalsAndMinors
end Flat

/-! ### 4. Tutte Polynomial Evaluations at `(0, 1)` and `(1, 0)` -/

section TutteActivities

private lemma sum_ite_one_eq_ncard_bases {α : Type*} (M : Matroid α)
    (P : Set α → Prop) [DecidablePred P]
    [Fintype {B : Set α // M.IsBase B}] :
    (∑ B : {B : Set α // M.IsBase B}, if P B.1 then (1 : ℤ) else 0) =
      ({B : Set α | M.IsBase B ∧ P B}.ncard : ℤ) := by
  classical
  let s : Finset {B : Set α // M.IsBase B} := Finset.univ.filter fun B ↦ P B.1
  have hs : (∑ B : {B : Set α // M.IsBase B}, if P B.1 then (1 : ℤ) else 0) = (s.card : ℤ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one]
  have himg : Subtype.val '' (s : Set {B : Set α // M.IsBase B}) =
      {B : Set α | M.IsBase B ∧ P B} := by
    ext B
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.exists, Set.mem_ofPred_eq, s]
    exact ⟨fun ⟨B', hB', hP, hEq⟩ ↦ hEq ▸ ⟨hB', hP⟩, fun ⟨hB, hP⟩ ↦ ⟨B, hB, hP, rfl⟩⟩
  rw [hs, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

/-- Evaluating the Tutte polynomial of a finite linearly ordered matroid `M` at `(0, 1)` counts
bases of internal activity `0`. -/
theorem eval_zero_one_tuttePoly_eq_ncard_internalActivity {α : Type*} [LinearOrder α]
    (M : Matroid α) [M.Finite] :
    MvPolynomial.eval ![0, 1] M.tuttePoly =
      ({B : Set α | M.IsBase B ∧ M.internalActivity B = 0}.ncard : ℤ) := by
  classical
  have hfinSet : ({B : Set α | M.IsBase B}).Finite :=
    M.ground_finite.powerset.subset fun _ hB ↦ hB.subset_ground
  have : _root_.Finite {B : Set α // M.IsBase B} := hfinSet.to_subtype
  let _ : Fintype {B : Set α // M.IsBase B} := Fintype.ofFinite _
  rw [M.tuttePoly_eq_finsum_activities, finsum_eq_sum_of_fintype, map_sum]
  simp_rw [map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_pow, mul_one, zero_pow_eq]
  exact sum_ite_one_eq_ncard_bases M (fun B ↦ M.internalActivity B = 0)

/-- Evaluating the Tutte polynomial of a finite linearly ordered matroid `M` at `(1, 0)` counts
bases of external activity `0`. -/
theorem eval_one_zero_tuttePoly_eq_ncard_externalActivity {α : Type*} [LinearOrder α]
    (M : Matroid α) [M.Finite] :
    MvPolynomial.eval ![1, 0] M.tuttePoly =
      ({B : Set α | M.IsBase B ∧ M.externalActivity B = 0}.ncard : ℤ) := by
  classical
  have hfinSet : ({B : Set α | M.IsBase B}).Finite :=
    M.ground_finite.powerset.subset fun _ hB ↦ hB.subset_ground
  have : _root_.Finite {B : Set α // M.IsBase B} := hfinSet.to_subtype
  let _ : Fintype {B : Set α // M.IsBase B} := Fintype.ofFinite _
  rw [M.tuttePoly_eq_finsum_activities, finsum_eq_sum_of_fintype, map_sum]
  simp_rw [map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_pow, one_mul, zero_pow_eq]
  exact sum_ite_one_eq_ncard_bases M (fun B ↦ M.externalActivity B = 0)

/-- Evaluating the Tutte polynomial of any finite matroid `M` at `(0, 1)` is nonnegative. -/
theorem eval_zero_one_tuttePoly_nonneg {α : Type*} (M : Matroid α) [M.Finite] :
    0 ≤ MvPolynomial.eval ![0, 1] M.tuttePoly := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  rw [eval_zero_one_tuttePoly_eq_ncard_internalActivity]
  exact Nat.cast_nonneg _

/-- Evaluating the Tutte polynomial of any finite matroid `M` at `(1, 0)` is nonnegative. -/
theorem eval_one_zero_tuttePoly_nonneg {α : Type*} (M : Matroid α) [M.Finite] :
    0 ≤ MvPolynomial.eval ![1, 0] M.tuttePoly := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  rw [eval_one_zero_tuttePoly_eq_ncard_externalActivity]
  exact Nat.cast_nonneg _

end TutteActivities

/-! ### 5. Concrete Witnesses (`unif 2 3`, `unif 1 1`, and `loopyOn {0}`) -/

section Witnesses

/-- Concrete simplicial-complex purity and non-vacuity witness on `Matroid.unif 2 3`:
`rank = 2`, `independenceComplex` is pure of dimension `1`, `bergmanComplex` is nonempty and pure of
dimension `0`, and `coneBergmanComplex` is pure of dimension `1`. -/
theorem unif_two_three_complex_witness :
    (unif 2 3).rank = 2 ∧
      (unif 2 3).independenceComplex.IsPure 1 ∧
      (unif 2 3).bergmanComplex.toPreAbstractSimplicialComplex.IsPure 0 ∧
      Nonempty (Set.Ioo (⊥ : (unif 2 3).Flat) ⊤) ∧
      (unif 2 3).coneBergmanComplex.toPreAbstractSimplicialComplex.IsPure 1 := by
  have hr : (unif 2 3).rank = 2 := by simp [unif_rank_eq]
  have hF0 : (unif 2 3).IsFlat ({(0 : Fin 3)} : Set (Fin 3)) := by
    rw [isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ ?_)
      ((unif 2 3).subset_closure _ (subset_univ _))
    by_contra hx0
    have hind : (unif 2 3).Indep ({0} : Set (Fin 3)) := by simp
    have hnot := (hind.notMem_closure_iff_of_notMem hx0 (mem_univ x)).mpr ?_
    · exact hnot hx
    · rw [unif_indep_iff]
      exact (encard_insert_le _ _).trans (by norm_num)
  let F0 : (unif 2 3).Flat := ⟨{0}, hF0⟩
  have hbot_lt : (⊥ : (unif 2 3).Flat) < F0 := by
    refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
    have h0 : (0 : Fin 3) ∈ ((⊥ : (unif 2 3).Flat) : Set (Fin 3)) := by
      rw [hEq]; exact mem_singleton 0
    have hnl : ¬ (unif 2 3).IsLoop (0 : Fin 3) := by
      rw [not_isLoop_iff (mem_univ _), ← indep_singleton]
      simp
    exact hnl (Flat.mem_bot_iff.mp h0)
  have htop_gt : F0 < (⊤ : (unif 2 3).Flat) := by
    refine lt_of_le_of_ne le_top fun hEq ↦ ?_
    have h1 : (1 : Fin 3) ∈ (F0 : Set (Fin 3)) := by
      rw [hEq]; exact mem_univ 1
    exact (by decide : (1 : Fin 3) ≠ 0) (mem_singleton_iff.mp h1)
  refine ⟨hr, ?_, ?_, ⟨⟨F0, hbot_lt, htop_gt⟩⟩, ?_⟩
  · simpa [hr] using isPure_indepComplex (unif 2 3) (by omega)
  · simpa [hr] using isPure_bergmanComplex (unif 2 3)
  · simpa [hr] using isPure_coneBergmanComplex (unif 2 3) (by omega)

/-- Concrete cone witness on `Matroid.unif 2 3`: its coned Bergman complex is a cone with
apex `⊥`. -/
theorem unif_two_three_coneBergmanComplex_isCone :
    let _ := Classical.decEq {F : (unif 2 3).Flat // F < ⊤}
    (unif 2 3).coneBergmanComplex.toPreAbstractSimplicialComplex.IsCone
      ⟨⊥, Flat.bot_lt_top_of_one_le_rank (by simp [unif_rank_eq])⟩ := by
  let _ := Classical.decEq {F : (unif 2 3).Flat // F < ⊤}
  exact isCone_coneBergmanComplex (unif 2 3) (by simp [unif_rank_eq])

/-- Degeneracy witness for rank `≤ 1`: both `loopyOn {(0 : ℕ)}` (rank `0`) and `unif 1 1`
(rank `1`) have empty proper-flat intervals `Set.Ioo (⊥ : M.Flat) ⊤`, while
`(loopyOn {(0 : ℕ)}).independenceComplex` is void and `(unif 1 1).coneBergmanComplex` is pure of
dimension `0` and nonempty. -/
theorem loopyOn_and_unif_one_one_flat_witness :
    (loopyOn ({(0 : ℕ)} : Set ℕ)).rank = 0 ∧
      IsEmpty (Set.Ioo (⊥ : (loopyOn ({(0 : ℕ)} : Set ℕ)).Flat) ⊤) ∧
      (loopyOn ({(0 : ℕ)} : Set ℕ)).independenceComplex = ⊥ ∧
      (unif 1 1).rank = 1 ∧
      IsEmpty (Set.Ioo (⊥ : (unif 1 1).Flat) ⊤) ∧
      Nonempty {F : (unif 1 1).Flat // F < ⊤} ∧
      (unif 1 1).coneBergmanComplex.toPreAbstractSimplicialComplex.IsPure 0 := by
  have hloopy_rk : (loopyOn ({(0 : ℕ)} : Set ℕ)).rank = 0 := by
    have hB : (loopyOn ({(0 : ℕ)} : Set ℕ)).IsBase ∅ := loopyOn_isBase_iff.mpr rfl
    rw [← hB.ncard_eq_rank, ncard_empty]
  have hunif_rk : (unif 1 1).rank = 1 := by simp [unif_rank_eq]
  refine ⟨hloopy_rk, Flat.isEmpty_Ioo_bot_top_of_rank_le_one (by omega), ?_, hunif_rk,
    Flat.isEmpty_Ioo_bot_top_of_rank_le_one (by omega),
    ⟨⟨⊥, Flat.bot_lt_top_of_one_le_rank (by omega)⟩⟩, ?_⟩
  · refine SetLike.ext fun I ↦ ⟨fun hI ↦ ?_, False.elim⟩
    obtain ⟨hIne, hIind⟩ := mem_independenceComplex_iff.mp hI
    exact hIne.ne_empty (Finset.coe_eq_empty.mp (loopyOn_indep_iff.mp hIind))
  · simpa [hunif_rk] using isPure_coneBergmanComplex (unif 1 1) (by omega)

/-- Concrete Tutte activity witness on `Matroid.unif 2 3`: `T_{U_{2,3}}(0, 1) = 1` (unique
zero-internal-activity base `{1, 2}`) and `T_{U_{2,3}}(1, 0) = 2` (two zero-external-activity
bases `{0, 1}` and `{0, 2}`). -/
theorem unif_two_three_tutte_activity_witness :
    MvPolynomial.eval ![0, 1] (unif 2 3).tuttePoly = 1 ∧
      MvPolynomial.eval ![1, 0] (unif 2 3).tuttePoly = 2 := by
  have hB01 : (unif 2 3).IsBase ({0, 1} : Set (Fin 3)) :=
    (unif_isBase_iff (by omega)).mpr (by rw [encard_pair (by decide)]; norm_num)
  have hB02 : (unif 2 3).IsBase ({0, 2} : Set (Fin 3)) :=
    (unif_isBase_iff (by omega)).mpr (by rw [encard_pair (by decide)]; norm_num)
  have hB12 : (unif 2 3).IsBase ({1, 2} : Set (Fin 3)) :=
    (unif_isBase_iff (by omega)).mpr (by rw [encard_pair (by decide)]; norm_num)
  have hBase_cases : ∀ B : Set (Fin 3),
      (unif 2 3).IsBase B → B = {0, 1} ∨ B = {0, 2} ∨ B = {1, 2} := by
    intro B hB
    rw [unif_isBase_iff (by omega), ← (Set.toFinite B).cast_ncard_eq] at hB
    have hcard : B.ncard = 2 := by exact_mod_cast hB
    obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp hcard
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Set.pair_comm 1 0)
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (Set.pair_comm 2 0))
    · exact Or.inr (Or.inr (Set.pair_comm 2 1))
    · exact absurd rfl hxy
  have hIA01 : (unif 2 3).internalActivity ({0, 1} : Set (Fin 3)) ≠ 0 := by
    have hact : (unif 2 3).IsInternallyActive {0, 1} 0 :=
      ⟨mem_insert 0 _, fun f _ hf _ ↦ Fin.not_lt_zero f hf⟩
    rw [internalActivity_def]
    exact ((Set.ncard_pos (Set.toFinite _)).mpr ⟨0, hact⟩).ne'
  have hIA02 : (unif 2 3).internalActivity ({0, 2} : Set (Fin 3)) ≠ 0 := by
    have hact : (unif 2 3).IsInternallyActive {0, 2} 0 :=
      ⟨mem_insert 0 _, fun f _ hf _ ↦ Fin.not_lt_zero f hf⟩
    rw [internalActivity_def]
    exact ((Set.ncard_pos (Set.toFinite _)).mpr ⟨0, hact⟩).ne'
  have hIA12 : (unif 2 3).internalActivity ({1, 2} : Set (Fin 3)) = 0 := by
    rw [internalActivity_def, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    rintro e he
    rcases he.1 with rfl | he2
    · exact he.2 0 (mem_univ 0) (by decide) (by simpa [Set.sdiff_self] using hB02)
    · rw [mem_singleton_iff.mp he2] at he
      exact he.2 0 (mem_univ 0) (by decide)
        (by convert hB01 using 1; ext x; fin_cases x <;> decide)
  have hEA01 : (unif 2 3).externalActivity ({0, 1} : Set (Fin 3)) = 0 := by
    rw [externalActivity_def, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    rintro f hf
    have hf2 : f = 2 := by
      have h1 := hf.1.2
      revert h1; fin_cases f <;> decide
    subst hf2
    exact hf.2 0 (mem_insert 0 _) (by decide)
      (by convert hB12 using 1; ext x; fin_cases x <;> decide)
  have hEA02 : (unif 2 3).externalActivity ({0, 2} : Set (Fin 3)) = 0 := by
    rw [externalActivity_def, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    rintro f hf
    have hf1 : f = 1 := by
      have h1 := hf.1.2
      revert h1; fin_cases f <;> decide
    subst hf1
    exact hf.2 0 (mem_insert 0 _) (by decide)
      (by convert hB12 using 1; ext x; fin_cases x <;> decide)
  have hEA12 : (unif 2 3).externalActivity ({1, 2} : Set (Fin 3)) ≠ 0 := by
    have hact : (unif 2 3).IsExternallyActive {1, 2} 0 :=
      ⟨⟨mem_univ 0, by decide⟩, fun e _ he0 _ ↦ Fin.not_lt_zero e he0⟩
    rw [externalActivity_def]
    exact ((Set.ncard_pos (Set.toFinite _)).mpr ⟨0, hact⟩).ne'
  constructor
  · rw [eval_zero_one_tuttePoly_eq_ncard_internalActivity]
    have hset : {B : Set (Fin 3) | (unif 2 3).IsBase B ∧ (unif 2 3).internalActivity B = 0} =
        {{1, 2}} := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨hB, h0⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨hB12, hIA12⟩⟩
      rcases hBase_cases B hB with rfl | rfl | rfl
      · exact (hIA01 h0).elim
      · exact (hIA02 h0).elim
      · rfl
    rw [hset, Set.ncard_singleton, Nat.cast_one]
  · rw [eval_one_zero_tuttePoly_eq_ncard_externalActivity]
    have hset : {B : Set (Fin 3) | (unif 2 3).IsBase B ∧ (unif 2 3).externalActivity B = 0} =
        {{0, 1}, {0, 2}} := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hB, h0⟩ ↦ ?_, ?_⟩
      · rcases hBase_cases B hB with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hEA12 h0).elim
      · rintro (rfl | rfl)
        · exact ⟨hB01, hEA01⟩
        · exact ⟨hB02, hEA02⟩
    rw [hset, Set.ncard_pair (by
      intro hEq
      have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := by rw [← hEq]; simp
      revert h1; decide)]
    norm_num

end Witnesses

end Matroid
