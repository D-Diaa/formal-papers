module

public import PaperLib.Optimization.GameTheory.ResourceCongestionGame

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Matroid Congestion Games and Ackermann–Röglin–Vöcking Equilibrium Theorems

This module establishes pure Nash equilibrium existence for finite player-specific and weighted
matroid congestion games (together with Milchtaich's singleton corollaries) following Ackermann,
Röglin, and Vöcking, grounded on linear-weight matroid optimization sensitivity lemmas, symmetric
basis exchange, and Brualdi's bijective basis exchange theorem:

- **Matroid linear-weight sensitivity and greedy augmentation**: preservation of base optimality
  under increasing an excluded element's weight (`isBase_min_finsum_of_weight_increase_notMem`) or
  decreasing an included element's weight (`isBase_min_finsum_of_weight_decrease_mem`),
  single-element exchange sensitivity under weight increase
  (`exists_isBase_min_finsum_sdiff_subset_of_weight_increase`), and greedy minimum-weight
  independent-set augmentation (`exists_indep_insert_min_finsum_of_lt_rank`).
- **Player-specific matroid congestion games**: unconditional pure Nash equilibrium existence for
  matroid strategy families
  (`PlayerSpecificCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`) proved
  by rank-sum induction and single-excess potential minimization, plus Milchtaich's singleton
  equilibrium theorem
  (`PlayerSpecificCongestionGame.exists_isPureNashEquilibrium_of_isSingletonStrategyFamily`).
- **Weighted matroid congestion games**: unconditional pure Nash equilibrium existence for matroid
  strategy families
  (`WeightedResourceCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`) proved
  via a lexicographic rank-exponential potential and Brualdi's exchange bijection, plus the
  singleton corollary
  (`WeightedResourceCongestionGame.exists_isPureNashEquilibrium_of_isSingletonStrategyFamily`).
- **Examples and counterexample**: concrete rank-two uniform matroid equilibrium examples for
  weighted and player-specific models, and a finite two-player four-resource player-specific
  congestion game outside matroid strategy spaces admitting no pure Nash equilibrium
  (`exists_playerSpecificCongestionGame_not_exists_isPureNashEquilibrium`).

## Main declarations

- `GameTheory.isBase_min_finsum_of_weight_increase_notMem`,
  `GameTheory.isBase_min_finsum_of_weight_decrease_mem`,
  `GameTheory.exists_isBase_min_finsum_sdiff_subset_of_weight_increase`,
  `GameTheory.exists_indep_insert_min_finsum_of_lt_rank`: matroid linear-weight sensitivity and
  greedy augmentation lemmas.
- Player-specific matroid and singleton congestion equilibrium (in `GameTheory`):
  `PlayerSpecificCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`
  and
  `PlayerSpecificCongestionGame.exists_isPureNashEquilibrium_of_isSingletonStrategyFamily`
  (pure Nash equilibrium existence for player-specific matroid and singleton congestion games).
- Weighted resource matroid and singleton congestion equilibrium (in `GameTheory`):
  `WeightedResourceCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`
  and
  `WeightedResourceCongestionGame.exists_isPureNashEquilibrium_of_isSingletonStrategyFamily`
  (pure Nash equilibrium existence for weighted resource matroid and singleton congestion games).
- `GameTheory.exists_nontrivial_weightedResourceMatroidCongestionGame_isPureNashEquilibrium`,
  `GameTheory.exists_nontrivial_playerSpecificMatroidCongestionGame_isPureNashEquilibrium`,
  `GameTheory.exists_playerSpecificCongestionGame_not_exists_isPureNashEquilibrium`: concrete
  equilibrium examples and a non-matroid counterexample.
-/

public section

namespace GameTheory

open scoped NNReal

/-! ### Finite Set-Sum, Truncation Matroid, and Linear-Weight Sensitivity -/

section Sensitivity

variable {E : Type*}

private lemma finsum_mem_congr {s : Set E} {f g : E → ℝ} (h : ∀ e ∈ s, f e = g e) :
    (∑ᶠ e ∈ s, f e) = ∑ᶠ e ∈ s, g e := by
  refine finsum_congr fun e ↦ ?_
  by_cases he : e ∈ s <;> simp [he, h e]

private lemma finsum_mem_le_finsum_mem [Finite E] (s : Set E) {f g : E → ℝ}
    (h : ∀ e ∈ s, f e ≤ g e) : (∑ᶠ e ∈ s, f e) ≤ ∑ᶠ e ∈ s, g e := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite s),
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite s)]
  exact Finset.sum_le_sum fun e he ↦ h e ((Set.Finite.mem_toFinset _).mp he)

private lemma finsum_mem_insert_of_notMem [Finite E] {a : E} {s : Set E} (ha : a ∉ s)
    (w : E → ℝ) : (∑ᶠ e ∈ insert a s, w e) = w a + ∑ᶠ e ∈ s, w e := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite (insert a s)),
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite s)]
  have hfin : (Set.toFinite (insert a s)).toFinset = insert a (Set.toFinite s).toFinset := by
    ext x; simp
  rw [hfin, Finset.sum_insert]
  simpa using ha

private lemma finsum_mem_insert_sdiff_singleton [Finite E] {B : Set E} {x y : E}
    (hx : x ∈ B) (hy : y ∉ B \ {x}) (w : E → ℝ) :
    (∑ᶠ e ∈ insert y (B \ {x}), w e) = (∑ᶠ e ∈ B, w e) - w x + w y := by
  have h1 := finsum_mem_insert_of_notMem hy w
  have h2 := finsum_mem_insert_of_notMem (fun h : x ∈ B \ {x} ↦ h.2 rfl) w
  rw [Set.insert_sdiff_self_of_mem hx] at h2
  linarith

private lemma finsum_mem_sub_of_mem_eq [Finite E] {w w' : E → ℝ} {f : E}
    (hw_ne : ∀ e ≠ f, w' e = w e) {X : Set E} (hfX : f ∈ X) :
    (∑ᶠ e ∈ X, w' e) - (∑ᶠ e ∈ X, w e) = w' f - w f := by
  have h1 := finsum_mem_insert_of_notMem (fun h : f ∈ X \ {f} ↦ h.2 rfl) w'
  have h2 := finsum_mem_insert_of_notMem (fun h : f ∈ X \ {f} ↦ h.2 rfl) w
  have h3 : (∑ᶠ e ∈ X \ {f}, w' e) = ∑ᶠ e ∈ X \ {f}, w e :=
    finsum_mem_congr fun e he ↦ hw_ne e he.2
  rw [Set.insert_sdiff_self_of_mem hfX] at h1 h2
  linarith

private lemma ncard_inter_insert_sdiff_singleton [Finite E] {J A : Set E} {x y : E}
    (hxA : x ∈ A) (hxJ : x ∉ J) (hyA : y ∉ A) :
    ((insert x (J \ {y})) ∩ A).ncard = (J ∩ A).ncard + 1 := by
  have hEq : (insert x (J \ {y})) ∩ A = insert x (J ∩ A) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases hzx : z = x
    · subst hzx; simp [hxA]
    · refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨(h1.resolve_left hzx).1, h2⟩, fun h ↦ ?_⟩
      rcases h with rfl | ⟨hzJ, hzA⟩
      · exact (hzx rfl).elim
      · exact ⟨Or.inr ⟨hzJ, fun hzy ↦ hyA (hzy ▸ hzA)⟩, hzA⟩
  rw [hEq]
  exact Set.ncard_insert_of_notMem (fun h ↦ hxJ h.1) (Set.toFinite _)

private lemma exists_isBase_min_finsum_max_inter [Finite E] (M : Matroid E) (w : E → ℝ)
    (A : Set E) :
    ∃ J, M.IsBase J ∧ (∀ X, M.IsBase X → (∑ᶠ e ∈ J, w e) ≤ ∑ᶠ e ∈ X, w e) ∧
      ∀ J', M.IsBase J' → (∑ᶠ e ∈ J', w e) ≤ (∑ᶠ e ∈ J, w e) →
        (J' ∩ A).ncard ≤ (J ∩ A).ncard := by
  classical
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  let ℬ : Finset (Set E) := (Set.toFinite {X : Set E | M.IsBase X}).toFinset
  obtain ⟨J₀, hJ₀ℬ, hJ₀min⟩ :=
    ℬ.exists_min_image (fun X ↦ ∑ᶠ e ∈ X, w e) ⟨B₀, (Set.Finite.mem_toFinset _).mpr hB₀⟩
  let 𝒪 : Finset (Set E) :=
    ℬ.filter fun J ↦ ∀ X, M.IsBase X → (∑ᶠ e ∈ J, w e) ≤ ∑ᶠ e ∈ X, w e
  have h𝒪ne : 𝒪.Nonempty := ⟨J₀, Finset.mem_filter.mpr ⟨hJ₀ℬ, fun X hX ↦
    hJ₀min X ((Set.Finite.mem_toFinset _).mpr hX)⟩⟩
  obtain ⟨J, hJ𝒪, hJmax⟩ := 𝒪.exists_max_image (fun J ↦ (J ∩ A).ncard) h𝒪ne
  obtain ⟨hJℬ, hJmin⟩ := Finset.mem_filter.mp hJ𝒪
  refine ⟨J, (Set.Finite.mem_toFinset _).mp hJℬ, hJmin, fun J' hJ' hle ↦ ?_⟩
  exact hJmax J' (Finset.mem_filter.mpr
    ⟨(Set.Finite.mem_toFinset _).mpr hJ', fun X hX ↦ hle.trans (hJmin X hX)⟩)

private lemma truncBase_exists [Finite E] (M : Matroid E) {m : ℕ} (hm : m ≤ M.rank) :
    ∃ J : Set E, M.Indep J ∧ J.ncard = m := by
  classical
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hcard : m ≤ (Set.toFinite B).toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card B (Set.toFinite B), hB.ncard_eq_rank]; exact hm
  obtain ⟨T, hTB, hTcard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨(T : Set E), hB.indep.subset fun x hx ↦ ?_, by rw [Set.ncard_coe_finset, hTcard]⟩
  exact (Set.Finite.mem_toFinset (Set.toFinite B)).mp (hTB (Finset.mem_coe.mp hx))

private lemma truncBase_exchange [Finite E] (M : Matroid E) (m : ℕ) :
    Matroid.ExchangeProperty (fun J : Set E ↦ M.Indep J ∧ J.ncard = m) := by
  intro J₁ J₂ hJ₁ hJ₂ x hx
  have hx₁ : (J₁ \ {x}).ncard + 1 = m := by
    rw [Set.ncard_sdiff_singleton_add_one hx.1 (Set.toFinite J₁), hJ₁.2]
  have hlt : (J₁ \ {x}).encard < J₂.encard := by
    rw [← (Set.toFinite (J₁ \ {x})).cast_ncard_eq, ← (Set.toFinite J₂).cast_ncard_eq]
    exact Nat.cast_lt.mpr (by omega)
  obtain ⟨y, hy, hyind⟩ := (hJ₁.1.subset Set.sdiff_subset).augment hJ₂.1 hlt
  refine ⟨y, ⟨hy.1, fun h ↦ hy.2 ⟨h, fun hyx ↦ hx.2 (hyx ▸ hy.1)⟩⟩, hyind, ?_⟩
  rw [Set.ncard_insert_of_notMem hy.2 (Set.toFinite _), hx₁]

private noncomputable def truncBaseMatroid [Finite E] (M : Matroid E) (m : ℕ)
    (hm : m ≤ M.rank) : Matroid E :=
  Matroid.ofIsBaseOfFinite (Set.toFinite Set.univ) (fun J ↦ M.Indep J ∧ J.ncard = m)
    (truncBase_exists M hm) (truncBase_exchange M m) (fun J _ ↦ Set.subset_univ J)

private lemma truncBaseMatroid_isBase_iff [Finite E] (M : Matroid E) {m : ℕ}
    (hm : m ≤ M.rank) {J : Set E} :
    (truncBaseMatroid M m hm).IsBase J ↔ M.Indep J ∧ J.ncard = m := by
  simp [truncBaseMatroid]

private lemma isBase_iff_indep_and_ncard_eq_rank [Finite E] (M : Matroid E) {B : Set E} :
    M.IsBase B ↔ M.Indep B ∧ B.ncard = M.rank := by
  refine ⟨fun hB ↦ ⟨hB.indep, hB.ncard_eq_rank⟩, fun ⟨hB, hcard⟩ ↦ ?_⟩
  have hMfin : M.Finite := ⟨Set.toFinite M.E⟩
  rw [Matroid.isBase_iff_maximal_indep, maximal_subset_iff]
  refine ⟨hB, fun J hJ hBJ ↦ Set.eq_of_subset_of_ncard_le hBJ ?_ (Set.toFinite J)⟩
  rw [hcard, ← hJ.rk_eq_ncard]; exact M.rk_le_rank J

/-- Increasing the weight of a single element `f ∉ B` preserves `B` as a minimum-weight base of a
matroid on a finite ground type. -/
theorem isBase_min_finsum_of_weight_increase_notMem [Finite E] {M : Matroid E} {w w' : E → ℝ}
    {f : E} (hwf : w f ≤ w' f) (hw_ne : ∀ e ≠ f, w' e = w e) {B : Set E}
    (hfB : f ∉ B) (hBmin : ∀ X, M.IsBase X → (∑ᶠ e ∈ B, w e) ≤ ∑ᶠ e ∈ X, w e) :
    ∀ X, M.IsBase X → (∑ᶠ e ∈ B, w' e) ≤ ∑ᶠ e ∈ X, w' e := by
  intro X hX
  have hBw : (∑ᶠ e ∈ B, w' e) = ∑ᶠ e ∈ B, w e :=
    finsum_mem_congr fun e he ↦ hw_ne e fun h ↦ hfB (h ▸ he)
  have hXw : (∑ᶠ e ∈ X, w e) ≤ ∑ᶠ e ∈ X, w' e := finsum_mem_le_finsum_mem X fun e _ ↦ by
    by_cases hef : e = f
    · exact hef ▸ hwf
    · exact (hw_ne e hef).ge
  linarith [hBmin X hX]

/-- Decreasing the weight of a single element `f ∈ B` preserves `B` as a minimum-weight base of a
matroid on a finite ground type. -/
theorem isBase_min_finsum_of_weight_decrease_mem [Finite E] {M : Matroid E} {w w' : E → ℝ}
    {f : E} (hwf : w' f ≤ w f) (hw_ne : ∀ e ≠ f, w' e = w e) {B : Set E}
    (hfB : f ∈ B) (hBmin : ∀ X, M.IsBase X → (∑ᶠ e ∈ B, w e) ≤ ∑ᶠ e ∈ X, w e) :
    ∀ X, M.IsBase X → (∑ᶠ e ∈ B, w' e) ≤ ∑ᶠ e ∈ X, w' e := by
  intro X hX
  have hB_split := finsum_mem_sub_of_mem_eq hw_ne hfB
  by_cases hfX : f ∈ X
  · linarith [finsum_mem_sub_of_mem_eq hw_ne hfX, hBmin X hX]
  · linarith [finsum_mem_congr fun e (he : e ∈ X) ↦ hw_ne e fun h ↦ hfX (h ▸ he), hBmin X hX]

/-- Single-element weight-increase sensitivity for matroid bases: if `B` minimizes `∑ᶠ e ∈ X, w e`
over bases of `M` on a finite ground type, and `w'` agrees with `w` away from `f` while
`w f ≤ w' f`, then there exists a `w'`-optimal base `B'` of `M` satisfying `B \ {f} ⊆ B'`. -/
theorem exists_isBase_min_finsum_sdiff_subset_of_weight_increase [Finite E] {M : Matroid E}
    {w w' : E → ℝ} {f : E} (hwf : w f ≤ w' f) (hw_ne : ∀ e ≠ f, w' e = w e)
    {B : Set E} (hB : M.IsBase B)
    (hBmin : ∀ X, M.IsBase X → (∑ᶠ e ∈ B, w e) ≤ ∑ᶠ e ∈ X, w e) :
    ∃ B', M.IsBase B' ∧ B \ {f} ⊆ B' ∧
      ∀ X, M.IsBase X → (∑ᶠ e ∈ B', w' e) ≤ ∑ᶠ e ∈ X, w' e := by
  obtain ⟨B', hB', hB'min, hB'max⟩ := exists_isBase_min_finsum_max_inter M w' (B \ {f})
  refine ⟨B', hB', ?_, hB'min⟩
  by_contra hnot_sub
  obtain ⟨x, hxBf, hxB'⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨y, hy, hBase₁, hBase₂⟩ := hB.symmetric_exchange hB' ⟨hxBf.1, hxB'⟩
  have hwx_le_wy : w x ≤ w y := by
    linarith [hBmin _ hBase₁, finsum_mem_insert_sdiff_singleton hxBf.1 (fun h ↦ hy.2 h.1) w]
  have hw'x_le_w'y : w' x ≤ w' y := by
    rw [hw_ne x hxBf.2]
    refine hwx_le_wy.trans ?_
    by_cases hyf : y = f
    · exact hyf ▸ hwf
    · exact (hw_ne y hyf).ge
  have hJ₁_sum : (∑ᶠ e ∈ insert x (B' \ {y}), w' e) ≤ ∑ᶠ e ∈ B', w' e := by
    linarith [finsum_mem_insert_sdiff_singleton hy.1 (fun h ↦ hxB' h.1) w']
  have hcard := ncard_inter_insert_sdiff_singleton hxBf hxB' (fun h ↦ hy.2 h.1)
  have hmax := hB'max _ hBase₂ hJ₁_sum
  omega

/-- Greedy augmentation of minimum-weight independent sets: if `I` minimizes `∑ᶠ e ∈ J, w e` among
independent sets of cardinality `k < M.rank` on a finite ground type, then there exists
`f ∈ M.E \ I` such that `insert f I` is independent of cardinality `k + 1` and minimizes
`∑ᶠ e ∈ J, w e` among all independent sets of cardinality `k + 1`. -/
theorem exists_indep_insert_min_finsum_of_lt_rank [Finite E] (M : Matroid E) (w : E → ℝ)
    {k : ℕ} (hk : k < M.rank) {I : Set E} (hI : M.Indep I) (hIcard : I.ncard = k)
    (hImin : ∀ J, M.Indep J → J.ncard = k → (∑ᶠ e ∈ I, w e) ≤ ∑ᶠ e ∈ J, w e) :
    ∃ f ∈ M.E \ I, M.Indep (insert f I) ∧ (insert f I).ncard = k + 1 ∧
      ∀ J, M.Indep J → J.ncard = k + 1 →
        (∑ᶠ e ∈ insert f I, w e) ≤ ∑ᶠ e ∈ J, w e := by
  classical
  let M' : Matroid E := truncBaseMatroid M (k + 1) hk
  obtain ⟨J₀, hJ₀_base⟩ := M'.exists_isBase
  obtain ⟨hJ₀_ind, hJ₀_card⟩ := (truncBaseMatroid_isBase_iff M hk).mp hJ₀_base
  have hlt_enc : I.encard < J₀.encard := by
    rw [← (Set.toFinite I).cast_ncard_eq, ← (Set.toFinite J₀).cast_ncard_eq, hIcard, hJ₀_card]
    exact Nat.cast_lt.mpr (Nat.lt_succ_self k)
  obtain ⟨f₀, hf₀, hf₀_ind⟩ := hI.augment hJ₀_ind hlt_enc
  let Cand : Finset E := (Set.toFinite {e : E | e ∉ I ∧ M.Indep (insert e I)}).toFinset
  obtain ⟨f, hfCand, hfmin⟩ :=
    Cand.exists_min_image w ⟨f₀, (Set.Finite.mem_toFinset _).mpr ⟨hf₀.2, hf₀_ind⟩⟩
  obtain ⟨hfI, hf_ind⟩ := (Set.Finite.mem_toFinset _).mp hfCand
  let I' : Set E := insert f I
  have hI'card : I'.ncard = k + 1 := by
    rw [Set.ncard_insert_of_notMem hfI (Set.toFinite I), hIcard]
  have hI'base : M'.IsBase I' := (truncBaseMatroid_isBase_iff M hk).mpr ⟨hf_ind, hI'card⟩
  refine ⟨f, ⟨hf_ind.subset_ground (Set.mem_insert f I), hfI⟩, hf_ind, hI'card, ?_⟩
  obtain ⟨J, hJbase, hJmin, hJmax⟩ := exists_isBase_min_finsum_max_inter M' w I
  obtain ⟨hJ_ind, hJ_card⟩ := (truncBaseMatroid_isBase_iff M hk).mp hJbase
  by_cases hIJ : I ⊆ J
  · have hdiff_card : (J \ I).ncard = 1 := by
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hIJ (Set.toFinite J); omega
    obtain ⟨g, hg_eq⟩ := Set.ncard_eq_one.mp hdiff_card
    have hgJI : g ∈ J \ I := hg_eq ▸ Set.mem_singleton g
    have hJ_eq : J = insert g I := by
      simpa [hg_eq] using (Set.sdiff_union_of_subset hIJ).symm
    have hwf_le_wg : w f ≤ w g :=
      hfmin g ((Set.Finite.mem_toFinset _).mpr ⟨hgJI.2, hJ_eq ▸ hJ_ind⟩)
    have hI'_le_J : (∑ᶠ e ∈ I', w e) ≤ ∑ᶠ e ∈ J, w e := by
      rw [show I' = insert f I from rfl, hJ_eq,
        finsum_mem_insert_of_notMem hfI w, finsum_mem_insert_of_notMem hgJI.2 w]
      linarith
    exact fun X hXi hXc ↦ hI'_le_J.trans (hJmin X ((truncBaseMatroid_isBase_iff M hk).mpr
      ⟨hXi, hXc⟩))
  · exfalso
    obtain ⟨x, hxI, hxJ⟩ := Set.not_subset.mp hIJ
    obtain ⟨y, hy, hBase₁, hBase₂⟩ :=
      hI'base.symmetric_exchange hJbase ⟨Set.mem_insert_of_mem f hxI, hxJ⟩
    obtain ⟨h1_ind, -⟩ := (truncBaseMatroid_isBase_iff M hk).mp hBase₁
    have hyI : y ∉ I := fun h ↦ hy.2 (Set.mem_insert_of_mem f h)
    have hyIx : y ∉ I \ {x} := fun h ↦ hyI h.1
    have hIy_ind : M.Indep (insert y (I \ {x})) := h1_ind.subset
      (Set.insert_subset_insert (Set.sdiff_subset_sdiff_left (Set.subset_insert f I)))
    have hIy_card : (insert y (I \ {x})).ncard = k := by
      have h1 := Set.ncard_sdiff_singleton_add_one hxI (Set.toFinite I)
      rw [Set.ncard_insert_of_notMem hyIx (Set.toFinite _)]; omega
    have hwx_le_wy : w x ≤ w y := by
      linarith [hImin _ hIy_ind hIy_card, finsum_mem_insert_sdiff_singleton hxI hyIx w]
    have hJ₁_sum : (∑ᶠ e ∈ insert x (J \ {y}), w e) ≤ ∑ᶠ e ∈ J, w e := by
      linarith [finsum_mem_insert_sdiff_singleton hy.1 (fun h ↦ hxJ h.1) w]
    have hcard := ncard_inter_insert_sdiff_singleton hxI hxJ hyI
    have hmax := hJmax _ hBase₂ hJ₁_sum
    omega

end Sensitivity

/-! ### Ackermann–Röglin–Vöcking Theorem for Player-Specific Matroid Congestion Games -/

section PlayerSpecific

variable {N E : Type*}

private noncomputable def psMarginalWeight (G : PlayerSpecificCongestionGame N E) (j : N)
    (ν : E → ℕ) (A : Set E) (e : E) : ℝ := by
  classical
  exact if e ∈ A then (G.resourceCost j e (ν e) : ℝ) else (G.resourceCost j e (ν e + 1) : ℝ)

private lemma psMarginalWeight_of_mem {G : PlayerSpecificCongestionGame N E} {j : N} {ν : E → ℕ}
    {A : Set E} {e : E} (he : e ∈ A) :
    psMarginalWeight G j ν A e = (G.resourceCost j e (ν e) : ℝ) := by
  classical simp [psMarginalWeight, he]

private lemma psMarginalWeight_of_notMem {G : PlayerSpecificCongestionGame N E} {j : N}
    {ν : E → ℕ} {A : Set E} {e : E} (he : e ∉ A) :
    psMarginalWeight G j ν A e = (G.resourceCost j e (ν e + 1) : ℝ) := by
  classical simp [psMarginalWeight, he]

private lemma playerSpecific_cost_update_eq_finsum [Finite N] [DecidableEq N]
    (G : PlayerSpecificCongestionGame N E) (T : N → Set E) (j : N) (B : Set E) :
    G.cost j (Function.update T j B) =
      ∑ᶠ e ∈ B, psMarginalWeight G j (congestionLoad T) (T j) e := by
  rw [PlayerSpecificCongestionGame.cost_def, Function.update_self]
  refine finsum_mem_congr fun e heB ↦ ?_
  by_cases heT : e ∈ T j
  · rw [psMarginalWeight_of_mem heT, congestionLoad_update_of_mem_of_mem heT heB]
  · rw [psMarginalWeight_of_notMem heT, congestionLoad_update_of_notMem_of_mem heT heB]

private def IsSingleExcessPair [DecidableEq E] (G : PlayerSpecificCongestionGame N E)
    (Mk : N → Matroid E) (ν₀ : E → ℕ) (q : (N → Set E) × E) : Prop :=
  (∀ j, (Mk j).IsBase (q.1 j)) ∧
    (∀ e, congestionLoad q.1 e = ν₀ e + (if e = q.2 then 1 else 0)) ∧
    ∀ j B, (Mk j).IsBase B →
      (∑ᶠ e ∈ q.1 j, psMarginalWeight G j ν₀ (q.1 j) e) ≤
        ∑ᶠ e ∈ B, psMarginalWeight G j ν₀ (q.1 j) e

private lemma exists_pne_of_exists_singleExcess [Finite N] [Finite E] [DecidableEq N]
    [DecidableEq E] (G : PlayerSpecificCongestionGame N E) (Mk : N → Matroid E)
    (ν₀ : E → ℕ) (hne : ∃ q, IsSingleExcessPair G Mk ν₀ q) :
    ∃ S : N → Set E, (∀ i, (Mk i).IsBase (S i)) ∧
      ∀ i B, (Mk i).IsBase B → G.cost i S ≤ G.cost i (Function.update S i B) := by
  classical
  cases nonempty_fintype N
  obtain ⟨q₀, hq₀⟩ := hne
  let 𝒜 : Finset ((N → Set E) × E) :=
    (Set.toFinite {q | IsSingleExcessPair G Mk ν₀ q}).toFinset
  let Φ : (N → Set E) → ℝ :=
    fun S ↦ ∑ j : N, ∑ᶠ e ∈ S j, (G.resourceCost j e (ν₀ e + 1) : ℝ)
  obtain ⟨⟨SStar, fStar⟩, hStar𝒜, hStarMin⟩ :=
    𝒜.exists_min_image (fun q ↦ Φ q.1) ⟨q₀, (Set.Finite.mem_toFinset _).mpr hq₀⟩
  obtain ⟨hStarBase, hStarLoad, hStarOpt⟩ := (Set.Finite.mem_toFinset _).mp hStar𝒜
  dsimp only [IsSingleExcessPair] at hStarBase hStarLoad hStarOpt
  refine ⟨SStar, hStarBase, ?_⟩
  by_contra hnot_pne
  push Not at hnot_pne
  obtain ⟨i, B₀, hB₀base, hB₀lt⟩ := hnot_pne
  let w : E → ℝ := psMarginalWeight G i ν₀ (SStar i)
  let w' : E → ℝ := psMarginalWeight G i (congestionLoad SStar) (SStar i)
  have hB₀_w' : (∑ᶠ e ∈ B₀, w' e) < ∑ᶠ e ∈ SStar i, w' e := by
    have hself := playerSpecific_cost_update_eq_finsum G SStar i (SStar i)
    rw [Function.update_eq_self] at hself
    simpa only [w', playerSpecific_cost_update_eq_finsum G SStar i B₀, hself] using hB₀lt
  have hw_ne : ∀ e ≠ fStar, w' e = w e := fun e hef ↦ by
    have hle_eq : congestionLoad SStar e = ν₀ e := by simp [hStarLoad e, hef]
    by_cases heS : e ∈ SStar i
    · simp [w', w, psMarginalWeight_of_mem heS, hle_eq]
    · simp [w', w, psMarginalWeight_of_notMem heS, hle_eq]
  have hwf : w fStar ≤ w' fStar := by
    have hlf : congestionLoad SStar fStar = ν₀ fStar + 1 := by simp [hStarLoad fStar]
    by_cases hfS : fStar ∈ SStar i
    · simp only [w, w', psMarginalWeight_of_mem hfS, hlf]
      exact NNReal.coe_le_coe.mpr (G.resourceCost_mono i fStar (Nat.le_succ _))
    · simp only [w, w', psMarginalWeight_of_notMem hfS, hlf]
      exact NNReal.coe_le_coe.mpr (G.resourceCost_mono i fStar (Nat.le_succ _))
  have hfStar_mem : fStar ∈ SStar i := by
    by_contra hf_not
    linarith [isBase_min_finsum_of_weight_increase_notMem hwf hw_ne hf_not
      (hStarOpt i) B₀ hB₀base]
  obtain ⟨B', hB'base, hB'sub, hB'min⟩ :=
    exists_isBase_min_finsum_sdiff_subset_of_weight_increase hwf hw_ne
      (hStarBase i) (hStarOpt i)
  have hB'_strict : (∑ᶠ e ∈ B', w' e) < ∑ᶠ e ∈ SStar i, w' e :=
    (hB'min B₀ hB₀base).trans_lt hB₀_w'
  have hcard_eq_i : B'.ncard = (SStar i).ncard :=
    hB'base.ncard_eq_rank.trans (hStarBase i).ncard_eq_rank.symm
  have hfStar_notB' : fStar ∉ B' := fun hfB' ↦ by
    have hsub_all : SStar i ⊆ B' := fun z hz ↦ by
      by_cases hzf : z = fStar
      · exact hzf ▸ hfB'
      · exact hB'sub ⟨hz, hzf⟩
    rw [Set.eq_of_subset_of_ncard_le hsub_all hcard_eq_i.le (Set.toFinite B')] at hB'_strict
    exact lt_irrefl _ hB'_strict
  have hdiff_one : (B' \ (SStar i \ {fStar})).ncard = 1 := by
    have h1 := Set.ncard_sdiff_add_ncard_of_subset hB'sub (Set.toFinite B')
    have h2 := Set.ncard_sdiff_singleton_add_one hfStar_mem (Set.toFinite (SStar i))
    omega
  obtain ⟨g, hg_eq⟩ := Set.ncard_eq_one.mp hdiff_one
  have hg_mem_diff : g ∈ B' \ (SStar i \ {fStar}) := hg_eq ▸ Set.mem_singleton g
  have hB'_eq : B' = insert g (SStar i \ {fStar}) := by
    simpa [hg_eq] using (Set.sdiff_union_of_subset hB'sub).symm
  have hgf : g ≠ fStar := fun h ↦ hfStar_notB' (h ▸ hg_mem_diff.1)
  have hg_notS : g ∉ SStar i := fun hgS ↦ hg_mem_diff.2 ⟨hgS, hgf⟩
  have hw'_diff : w' g < w' fStar := by
    have hswap := finsum_mem_insert_sdiff_singleton hfStar_mem (fun h ↦ hg_notS h.1) w'
    rw [← hB'_eq] at hswap; linarith
  have hw'g_val : w' g = (G.resourceCost i g (ν₀ g + 1) : ℝ) := by
    have hlg : congestionLoad SStar g = ν₀ g := by simp [hStarLoad g, hgf]
    simp [w', psMarginalWeight_of_notMem hg_notS, hlg]
  have hw'f_val : w' fStar = (G.resourceCost i fStar (ν₀ fStar + 1) : ℝ) := by
    have hlf : congestionLoad SStar fStar = ν₀ fStar + 1 := by simp [hStarLoad fStar]
    simp [w', psMarginalWeight_of_mem hfStar_mem, hlf]
  let S' : N → Set E := Function.update SStar i B'
  have hS'_adm : IsSingleExcessPair G Mk ν₀ (S', g) := by
    refine ⟨fun j ↦ ?_, fun e ↦ ?_, fun j B hB ↦ ?_⟩
    · by_cases hji : j = i
      · subst hji; simpa [S'] using hB'base
      · simpa [S', hji] using hStarBase j
    · by_cases heg : e = g
      · subst heg
        simp [S', congestionLoad_update_of_notMem_of_mem hg_notS hg_mem_diff.1,
          hStarLoad e, hgf]
      · by_cases hef : e = fStar
        · subst hef
          have hload := congestionLoad_update_of_mem_of_notMem (S := SStar) (i := i)
            hfStar_mem hfStar_notB'
          have hStarf := hStarLoad e
          simp only [↓reduceIte] at hStarf
          simp only [S', heg, ↓reduceIte]; omega
        · have hiff : e ∈ B' ↔ e ∈ SStar i := by rw [hB'_eq]; simp [heg, hef]
          have hload : congestionLoad S' e = congestionLoad SStar e := by
            by_cases heB' : e ∈ B'
            · exact congestionLoad_update_of_mem_of_mem (hiff.mp heB') heB'
            · exact congestionLoad_update_of_notMem_of_notMem (fun h ↦ heB' (hiff.mpr h)) heB'
          simp [hload, hStarLoad e, heg, hef]
    · by_cases hji : j = i
      · subst hji
        simp only [S', Function.update_self]
        refine isBase_min_finsum_of_weight_decrease_mem (M := Mk j) (w := w')
          (w' := psMarginalWeight G j ν₀ B') (f := g) ?_ ?_ hg_mem_diff.1 hB'min B hB
        · rw [hw'g_val, psMarginalWeight_of_mem hg_mem_diff.1]
          exact NNReal.coe_le_coe.mpr (G.resourceCost_mono j g (Nat.le_succ _))
        · intro e heg
          by_cases hef : e = fStar
          · subst hef; rw [hw'f_val, psMarginalWeight_of_notMem hfStar_notB']
          · have hiff : e ∈ B' ↔ e ∈ SStar j := by rw [hB'_eq]; simp [heg, hef]
            rw [hw_ne e hef]
            by_cases heB' : e ∈ B'
            · simp [w, psMarginalWeight_of_mem heB', psMarginalWeight_of_mem (hiff.mp heB')]
            · simp [w, psMarginalWeight_of_notMem heB',
                psMarginalWeight_of_notMem (fun h ↦ heB' (hiff.mpr h))]
      · simpa [S', hji] using hStarOpt j B hB
  have hΦ_lt : Φ S' < Φ SStar := by
    have hdiff : Φ S' - Φ SStar =
        (∑ᶠ e ∈ B', (G.resourceCost i e (ν₀ e + 1) : ℝ)) -
          ∑ᶠ e ∈ SStar i, (G.resourceCost i e (ν₀ e + 1) : ℝ) := by
      simp only [Φ, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · simp [S']
      · intro j _ hji; simp [S', hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hswap := finsum_mem_insert_sdiff_singleton hfStar_mem (fun h ↦ hg_notS h.1)
      (fun e ↦ (G.resourceCost i e (ν₀ e + 1) : ℝ))
    rw [← hB'_eq] at hswap
    linarith [hw'_diff, hw'g_val, hw'f_val]
  have hmin : Φ SStar ≤ Φ S' := hStarMin (S', g) ((Set.Finite.mem_toFinset _).mpr hS'_adm)
  linarith

private lemma exists_pne_playerSpecific_trunc [Fintype N] [Finite E] [DecidableEq N]
    (G : PlayerSpecificCongestionGame N E) (M : N → Matroid E) :
    ∀ n : ℕ, ∀ k : N → ℕ, (∀ i, k i ≤ (M i).rank) → (∑ i : N, k i) = n →
      ∃ S : N → Set E, (∀ i, (M i).Indep (S i) ∧ (S i).ncard = k i) ∧
        ∀ i B, (M i).Indep B → B.ncard = k i →
          G.cost i S ≤ G.cost i (Function.update S i B) := by
  classical
  intro n
  induction n with
  | zero =>
    intro k _ hsum
    have hk0 : ∀ i, k i = 0 := fun i ↦ (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
    refine ⟨fun _ ↦ ∅, fun i ↦ ⟨(M i).empty_indep, by simp [hk0 i]⟩, fun i B _ hBcard ↦ ?_⟩
    rw [hk0 i, Set.ncard_eq_zero (Set.toFinite B)] at hBcard
    subst hBcard
    rw [Function.update_eq_self i (fun _ : N ↦ (∅ : Set E))]
  | succ n ih =>
    intro k hk hsum
    have hne : ∃ p : N, k p ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : (∑ i : N, k i) = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      omega
    obtain ⟨p, hp0⟩ := hne
    let k' : N → ℕ := Function.update k p (k p - 1)
    have hk' : ∀ i, k' i ≤ (M i).rank := fun i ↦ by
      by_cases hip : i = p
      · subst hip; simp only [k', Function.update_self]; exact (Nat.sub_le _ _).trans (hk i)
      · simp [k', hip, hk i]
    have hsum' : (∑ i : N, k' i) = n := by
      have hpos : 1 ≤ k p := Nat.pos_of_ne_zero hp0
      have hsplit : (∑ i : N, k' i) + 1 = ∑ i : N, k i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ k (Finset.mem_univ p)]
        have herase : ∑ x ∈ Finset.univ.erase p, k' x = ∑ x ∈ Finset.univ.erase p, k x :=
          Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
        simp only [k', Function.update_self, herase]; omega
      omega
    obtain ⟨S₀, hS₀_mem, hS₀_opt⟩ := ih k' hk' hsum'
    let ν₀ : E → ℕ := congestionLoad S₀
    have hcost_self : ∀ (T : N → Set E) (j : N),
        G.cost j T = ∑ᶠ e ∈ T j, psMarginalWeight G j (congestionLoad T) (T j) e := fun T j ↦ by
      simpa using playerSpecific_cost_update_eq_finsum G T j (T j)
    have hkp'_lt : k' p < (M p).rank := by
      simp only [k', Function.update_self]
      have := hk p; have := Nat.pos_of_ne_zero hp0; omega
    have hS₀p_min : ∀ J, (M p).Indep J → J.ncard = k' p →
        (∑ᶠ e ∈ S₀ p, psMarginalWeight G p ν₀ (S₀ p) e) ≤
          ∑ᶠ e ∈ J, psMarginalWeight G p ν₀ (S₀ p) e := fun J hJi hJc ↦ by
      rw [← hcost_self S₀ p, ← playerSpecific_cost_update_eq_finsum G S₀ p J]
      exact hS₀_opt p J hJi hJc
    obtain ⟨f₀, hf₀, hf₀_ind, hf₀_card, hf₀_min⟩ :=
      exists_indep_insert_min_finsum_of_lt_rank (M p) (psMarginalWeight G p ν₀ (S₀ p)) hkp'_lt
        (hS₀_mem p).1 (hS₀_mem p).2 hS₀p_min
    have hkp'_succ : k' p + 1 = k p := by
      simp only [k', Function.update_self]; have := Nat.pos_of_ne_zero hp0; omega
    rw [hkp'_succ] at hf₀_card hf₀_min
    let Mk : ∀ i, Matroid E := fun i ↦ truncBaseMatroid (M i) (k i) (hk i)
    have hMk_iff : ∀ i B, (Mk i).IsBase B ↔ (M i).Indep B ∧ B.ncard = k i :=
      fun i B ↦ truncBaseMatroid_isBase_iff (M i) (hk i)
    let S₁ : N → Set E := Function.update S₀ p (insert f₀ (S₀ p))
    have hS₁_adm : IsSingleExcessPair G Mk ν₀ (S₁, f₀) := by
      refine ⟨fun j ↦ ?_, fun e ↦ ?_, fun j B hB ↦ ?_⟩
      · by_cases hjp : j = p
        · subst hjp; simp only [S₁, Function.update_self, hMk_iff]; exact ⟨hf₀_ind, hf₀_card⟩
        · have hk'j : k' j = k j := Function.update_of_ne hjp _ _
          simp only [S₁, Function.update_of_ne hjp, hMk_iff, ← hk'j]
          exact hS₀_mem j
      · by_cases hef : e = f₀
        · subst hef
          simp [S₁, ν₀, congestionLoad_update_of_notMem_of_mem hf₀.2 (Set.mem_insert e (S₀ p))]
        · by_cases heS : e ∈ S₀ p
          · simp [S₁, ν₀, hef,
              congestionLoad_update_of_mem_of_mem heS (Set.mem_insert_of_mem f₀ heS)]
          · simp [S₁, ν₀, hef, congestionLoad_update_of_notMem_of_notMem heS
              (by simp [hef, heS] : e ∉ insert f₀ (S₀ p))]
      · by_cases hjp : j = p
        · subst hjp; simp only [S₁, Function.update_self]
          refine isBase_min_finsum_of_weight_decrease_mem (M := Mk j) (f := f₀) ?_ ?_
            (Set.mem_insert f₀ (S₀ j)) (fun X hX ↦ hf₀_min X ((hMk_iff j X).mp hX).1
              ((hMk_iff j X).mp hX).2) B hB
          · rw [psMarginalWeight_of_mem (Set.mem_insert f₀ (S₀ j)),
              psMarginalWeight_of_notMem hf₀.2]
            exact NNReal.coe_le_coe.mpr (G.resourceCost_mono j f₀ (Nat.le_succ _))
          · intro e hef
            by_cases heS : e ∈ S₀ j
            · rw [psMarginalWeight_of_mem (Set.mem_insert_of_mem f₀ heS),
                psMarginalWeight_of_mem heS]
            · rw [psMarginalWeight_of_notMem (by simp [hef, heS]), psMarginalWeight_of_notMem heS]
        · have hk'j : k' j = k j := Function.update_of_ne hjp _ _
          simp only [S₁, Function.update_of_ne hjp]
          obtain ⟨hBind, hBcard⟩ := (hMk_iff j B).mp hB
          rw [← hcost_self S₀ j, ← playerSpecific_cost_update_eq_finsum G S₀ j B]
          exact hS₀_opt j B hBind (hk'j.symm ▸ hBcard)
    obtain ⟨S, hSbase, hSopt⟩ := exists_pne_of_exists_singleExcess G Mk ν₀ ⟨(S₁, f₀), hS₁_adm⟩
    exact ⟨S, fun i ↦ (hMk_iff i (S i)).mp (hSbase i),
      fun i B hBi hBc ↦ hSopt i B ((hMk_iff i B).mpr ⟨hBi, hBc⟩)⟩

/-- Ackermann–Röglin–Vöcking theorem for player-specific matroid congestion games: every
player-specific congestion game on finite player and resource sets whose strategy spaces form a
matroid strategy family possesses a pure Nash equilibrium. -/
theorem PlayerSpecificCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily
    [Finite N] [Finite E] [DecidableEq N] (G : PlayerSpecificCongestionGame N E)
    (hmat : IsMatroidStrategyFamily G.strategies) :
    ∃ S, G.IsPureNashEquilibrium S := by
  classical
  cases nonempty_fintype N
  obtain ⟨M, hM⟩ := isMatroidStrategyFamily_iff.mp hmat
  obtain ⟨S, hSmem, hSopt⟩ :=
    exists_pne_playerSpecific_trunc G M (∑ i : N, (M i).rank) (fun i ↦ (M i).rank)
      (fun _ ↦ le_rfl) rfl
  refine ⟨S, G.isPureNashEquilibrium_iff.mpr ⟨fun i ↦ ?_, fun i B hB ↦ ?_⟩⟩
  · rw [hM i]; exact (isBase_iff_indep_and_ncard_eq_rank (M i)).mpr (hSmem i)
  · rw [hM i] at hB
    obtain ⟨hBind, hBcard⟩ := (isBase_iff_indep_and_ncard_eq_rank (M i)).mp hB
    exact hSopt i B hBind hBcard

/-- Milchtaich's theorem: every player-specific congestion game on finite player and resource sets
with singleton strategy spaces possesses a pure Nash equilibrium. -/
theorem PlayerSpecificCongestionGame.exists_isPureNashEquilibrium_of_isSingletonStrategyFamily
    [Finite N] [Finite E] [DecidableEq N] (G : PlayerSpecificCongestionGame N E)
    (hsing : IsSingletonStrategyFamily G.strategies) :
    ∃ S, G.IsPureNashEquilibrium S :=
  G.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily hsing.isMatroidStrategyFamily

end PlayerSpecific

/-! ### Ackermann–Röglin–Vöcking Theorem for Weighted Matroid Congestion Games -/

section Weighted

variable {N E : Type*}

private lemma finsum_mem_eq_subtype_sum [Finite E] (s : Set E) (f : E → ℝ) :
    (∑ᶠ e ∈ s, f e) = ∑ x : (Set.toFinite s).toFinset, f x.1 := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite s), ← Finset.sum_coe_sort]

private lemma three_pow_add_lt_of_lt {a b c d : ℕ} (hac : a < c) (hbc : b < c) :
    3 ^ a + 3 ^ b < 3 ^ c + 3 ^ d := by
  have ha : 3 ^ a ≤ 3 ^ (c - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hb : 3 ^ b ≤ 3 ^ (c - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : 3 ^ c = 3 * 3 ^ (c - 1) := by
    conv_lhs => rw [show c = (c - 1) + 1 by omega, Nat.pow_succ]
    ring
  have hpos : 0 < 3 ^ (c - 1) := Nat.pos_of_ne_zero (by positivity)
  calc 3 ^ a + 3 ^ b ≤ 3 ^ (c - 1) + 3 ^ (c - 1) := Nat.add_le_add ha hb
    _ < 3 * 3 ^ (c - 1) := by omega
    _ = 3 ^ c := hc.symm
    _ ≤ 3 ^ c + 3 ^ d := Nat.le_add_right _ _

private lemma exists_brualdi_improving_exchange [Finite E] [DecidableEq N]
    (G : WeightedResourceCongestionGame N E) {M : Matroid E} {S : N → Set E} {i : N}
    {B : Set E} (hSi : M.IsBase (S i)) (hB : M.IsBase B)
    (hBlt : G.cost i (Function.update S i B) < G.cost i S) :
    ∃ x₀ ∈ S i \ B, ∃ f₀ ∈ B \ S i, M.IsBase (insert f₀ (S i \ {x₀})) ∧
      G.resourceCost f₀ (totalPlayerWeight G.weight (playersUsing (Function.update S i B) f₀)) <
        G.resourceCost x₀ (totalPlayerWeight G.weight (playersUsing S x₀)) := by
  classical
  cases nonempty_fintype E
  let SB : N → Set E := Function.update S i B
  let d : (N → Set E) → E → ℝ :=
    fun T e ↦ (G.resourceCost e (totalPlayerWeight G.weight (playersUsing T e)) : ℝ)
  have hsplit : ∀ (X Y : Set E) (g : E → ℝ),
      (∑ᶠ e ∈ X, g e) = (∑ᶠ e ∈ X ∩ Y, g e) + ∑ᶠ e ∈ X \ Y, g e := fun X Y g ↦ by
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite X),
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite (X ∩ Y)),
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite (X \ Y)), ← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e
      simp only [Set.Finite.mem_toFinset, Finset.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
      tauto
    · rw [Finset.disjoint_left]
      exact fun e h1 h2 ↦ ((Set.Finite.mem_toFinset _).mp h2).2
        ((Set.Finite.mem_toFinset _).mp h1).2
  have hdiff_sum : (∑ᶠ e ∈ B \ S i, d SB e) < ∑ᶠ e ∈ S i \ B, d S e := by
    have h1 : G.cost i S = (∑ᶠ e ∈ S i ∩ B, d S e) + ∑ᶠ e ∈ S i \ B, d S e := by
      rw [WeightedResourceCongestionGame.cost_def]; exact hsplit (S i) B (d S)
    have h2 : G.cost i SB = (∑ᶠ e ∈ B ∩ S i, d SB e) + ∑ᶠ e ∈ B \ S i, d SB e := by
      rw [WeightedResourceCongestionGame.cost_def, show SB i = B from Function.update_self i B S]
      exact hsplit B (S i) (d SB)
    have hinter : (∑ᶠ e ∈ B ∩ S i, d SB e) = ∑ᶠ e ∈ S i ∩ B, d S e := by
      rw [Set.inter_comm]
      exact finsum_mem_congr fun e he ↦ by
        simp [d, SB, playersUsing_update_ne ⟨fun _ ↦ he.1, fun _ ↦ he.2⟩]
    linarith
  obtain ⟨π, hπ⟩ := hSi.exists_exchange_equiv hB (Set.toFinite _)
  have hex : ∃ x : ↑(S i \ B), d SB (π x : E) < d S (x : E) := by
    by_contra hall; push Not at hall
    let e₁ : ↑(Set.toFinite (S i \ B)).toFinset ≃ ↑(S i \ B) :=
      Equiv.subtypeEquivRight fun _ ↦ Set.Finite.mem_toFinset _
    let e₂ : ↑(Set.toFinite (B \ S i)).toFinset ≃ ↑(B \ S i) :=
      Equiv.subtypeEquivRight fun _ ↦ Set.Finite.mem_toFinset _
    have hs1 : (∑ᶠ e ∈ S i \ B, d S e) = ∑ x : ↑(S i \ B), d S x.1 :=
      (finsum_mem_eq_subtype_sum _ _).trans (Equiv.sum_comp e₁ fun x ↦ d S x.1)
    have hs2 : (∑ᶠ e ∈ B \ S i, d SB e) = ∑ x : ↑(S i \ B), d SB (π x).1 :=
      (finsum_mem_eq_subtype_sum _ _).trans ((Equiv.sum_comp e₂ fun y ↦ d SB y.1).trans
        (Equiv.sum_comp π fun y ↦ d SB y.1).symm)
    linarith [Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hall x]
  obtain ⟨x, hx_lt⟩ := hex
  exact ⟨x.1, x.2, (π x).1, (π x).2, hπ x, NNReal.coe_lt_coe.mp hx_lt⟩

/-- Ackermann–Röglin–Vöcking theorem for weighted resource matroid congestion games: every weighted
resource congestion game on finite player and resource sets whose strategy spaces form a matroid
strategy family possesses a pure Nash equilibrium. -/
theorem WeightedResourceCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily
    [Finite N] [Finite E] [DecidableEq N] (G : WeightedResourceCongestionGame N E)
    (hmat : IsMatroidStrategyFamily G.strategies) :
    ∃ S, G.IsPureNashEquilibrium S := by
  classical
  cases nonempty_fintype N; cases nonempty_fintype E
  obtain ⟨M, hM⟩ := isMatroidStrategyFamily_iff.mp hmat
  let Ω : Finset (N → Set E) := (Set.toFinite (Set.pi Set.univ G.strategies)).toFinset
  have hΩne : Ω.Nonempty := ⟨fun i ↦ (G.strategies_nonempty i).some,
    (Set.Finite.mem_toFinset _).mpr fun i _ ↦ (G.strategies_nonempty i).some_mem⟩
  let φ : (N → Set E) → E → ℝ≥0 ×ₗ ℕ := fun S e ↦
    toLex (G.resourceCost e (totalPlayerWeight G.weight (playersUsing S e)), congestionLoad S e)
  let V : Finset (ℝ≥0 ×ₗ ℕ) := (Ω ×ˢ Finset.univ).image fun q ↦ φ q.1 q.2
  let rk : (ℝ≥0 ×ₗ ℕ) → ℕ := fun v ↦ (V.filter (· < v)).card
  have hrk_lt : ∀ {u v : ℝ≥0 ×ₗ ℕ}, u ∈ V → u < v → rk u < rk v := fun {u v} hu huv ↦ by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun hEq ↦ ?_⟩)
    · rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans huv⟩
    · have hu_in : u ∈ V.filter (· < v) := Finset.mem_filter.mpr ⟨hu, huv⟩
      rw [← hEq, Finset.mem_filter] at hu_in; exact lt_irrefl u hu_in.2
  let Ψ : (N → Set E) → ℕ := fun S ↦ ∑ e : E, 3 ^ rk (φ S e)
  obtain ⟨SStar, hStarΩ, hStarMin⟩ := Ω.exists_min_image Ψ hΩne
  have hStarMem : ∀ j, SStar j ∈ G.strategies j :=
    fun j ↦ (Set.Finite.mem_toFinset _).mp hStarΩ j (Set.mem_univ j)
  refine ⟨SStar, G.isPureNashEquilibrium_iff.mpr ⟨hStarMem, ?_⟩⟩
  by_contra hnot; push Not at hnot
  obtain ⟨i, B, hBmem, hBlt⟩ := hnot
  have hSi_base : (M i).IsBase (SStar i) := by have h := hStarMem i; rwa [hM i] at h
  have hB_base : (M i).IsBase B := by rwa [hM i] at hBmem
  obtain ⟨x₀, hx₀, f₀, hf₀, hB'base, hcost_f⟩ :=
    exists_brualdi_improving_exchange G hSi_base hB_base hBlt
  have hxf_ne : x₀ ≠ f₀ := fun h ↦ hx₀.2 (h ▸ hf₀.1)
  let B' : Set E := insert f₀ (SStar i \ {x₀})
  let S' : N → Set E := Function.update SStar i B'
  have hS'Ω : S' ∈ Ω := (Set.Finite.mem_toFinset _).mpr fun j _ ↦ by
    by_cases hji : j = i
    · subst hji; simpa [S', hM j] using hB'base
    · simpa [S', hji] using hStarMem j
  have hS'_in_V : ∀ e : E, φ S' e ∈ V := fun e ↦
    Finset.mem_image.mpr ⟨(S', e), Finset.mem_product.mpr ⟨hS'Ω, Finset.mem_univ e⟩, rfl⟩
  have hφ_f : φ S' f₀ < φ SStar x₀ := by
    have hpu : playersUsing S' f₀ = playersUsing (Function.update SStar i B) f₀ := by
      rw [playersUsing_update_of_mem (Set.mem_insert f₀ _), playersUsing_update_of_mem hf₀.1]
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hpu ▸ hcost_f))
  have hφ_x : φ S' x₀ < φ SStar x₀ := by
    have hx₀_notB' : x₀ ∉ B' := by simp [B', hxf_ne]
    have hpu_sub : playersUsing S' x₀ ⊆ playersUsing SStar x₀ := by
      rw [playersUsing_update_of_notMem hx₀_notB']; exact Set.sdiff_subset
    have hcost_le := G.resourceCost_mono x₀ (totalPlayerWeight_mono G.weight hpu_sub)
    have hload_lt : congestionLoad S' x₀ < congestionLoad SStar x₀ := by
      have h1 : congestionLoad S' x₀ + 1 = congestionLoad SStar x₀ :=
        congestionLoad_update_of_mem_of_notMem (S := SStar) (i := i) hx₀.1 hx₀_notB'
      omega
    rcases lt_or_eq_of_le hcost_le with hlt | heq
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨heq, hload_lt⟩)
  let P : Finset E := {x₀, f₀}
  have hsplit : ∀ T : N → Set E,
      Ψ T = (∑ e ∈ Finset.univ \ P, 3 ^ rk (φ T e)) + ∑ e ∈ P, 3 ^ rk (φ T e) := fun T ↦ by
    simpa [Ψ] using (Finset.sum_sdiff (Finset.subset_univ P)).symm
  have hrest : ∑ e ∈ Finset.univ \ P, 3 ^ rk (φ S' e) =
      ∑ e ∈ Finset.univ \ P, 3 ^ rk (φ SStar e) := Finset.sum_congr rfl fun e he ↦ by
    have heP : e ∉ P := (Finset.mem_sdiff.mp he).2
    have hex : e ≠ x₀ := fun h ↦ heP (by simp [P, h])
    have hef : e ≠ f₀ := fun h ↦ heP (by simp [P, h])
    have hpu : playersUsing S' e = playersUsing SStar e :=
      playersUsing_update_ne (by simp [B', hex, hef])
    simp [φ, hpu, congestionLoad_def]
  have hΨ_lt : Ψ S' < Ψ SStar := by
    rw [hsplit S', hsplit SStar, hrest, Finset.sum_pair hxf_ne, Finset.sum_pair hxf_ne]
    exact Nat.add_lt_add_left
      (three_pow_add_lt_of_lt (hrk_lt (hS'_in_V x₀) hφ_x) (hrk_lt (hS'_in_V f₀) hφ_f)) _
  exact (hStarMin S' hS'Ω).not_gt hΨ_lt

/-- Every weighted resource congestion game on finite player and resource sets with singleton
strategy spaces possesses a pure Nash equilibrium. -/
theorem WeightedResourceCongestionGame.exists_isPureNashEquilibrium_of_isSingletonStrategyFamily
    [Finite N] [Finite E] [DecidableEq N] (G : WeightedResourceCongestionGame N E)
    (hsing : IsSingletonStrategyFamily G.strategies) :
    ∃ S, G.IsPureNashEquilibrium S :=
  G.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily hsing.isMatroidStrategyFamily

end Weighted

/-! ### Concrete Examples and a Non-Matroid Counterexample -/

section Witnesses

private lemma finsum_mem_eq_sum_indicator_fin4 (B : Set (Fin 4)) (f : Fin 4 → ℝ) :
    (∑ᶠ e ∈ B, f e) = ∑ e : Fin 4, Set.indicator B f e := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite B),
    ← Finset.sum_subset (Finset.subset_univ _)]
  · exact Finset.sum_congr rfl fun e he ↦
      (Set.indicator_of_mem ((Set.Finite.mem_toFinset _).mp he) f).symm
  · exact fun e _ he ↦ Set.indicator_of_notMem (fun h ↦ he ((Set.Finite.mem_toFinset _).mpr h)) f

/-- Concrete weighted resource matroid congestion game example: a two-player four-resource
weighted resource congestion game with distinct positive weights `![1, 2]` and rank-two uniform
matroid strategy spaces admitting a pure Nash equilibrium. -/
theorem exists_nontrivial_weightedResourceMatroidCongestionGame_isPureNashEquilibrium :
    ∃ (G : WeightedResourceCongestionGame (Fin 2) (Fin 4)) (S : Fin 2 → Set (Fin 4)),
      IsMatroidStrategyFamily G.strategies ∧ G.weight 0 ≠ G.weight 1 ∧
        (∀ i, ∀ B ∈ G.strategies i, B.ncard = 2) ∧ G.IsPureNashEquilibrium S := by
  have hmat : IsMatroidStrategyFamily (fun _ : Fin 2 ↦ {B | (Matroid.unif 2 4).IsBase B}) :=
    isMatroidStrategyFamily_iff.mpr ⟨fun _ ↦ Matroid.unif 2 4, fun _ ↦ rfl⟩
  let G : WeightedResourceCongestionGame (Fin 2) (Fin 4) :=
    { strategies := fun _ ↦ {B | (Matroid.unif 2 4).IsBase B}
      strategies_nonempty := hmat.strategies_nonempty
      weight := ![1, 2]
      resourceCost := fun e x ↦ (e.1 + 1 : ℝ≥0) * x
      resourceCost_mono := fun _ _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy zero_le }
  obtain ⟨S, hS⟩ := G.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily hmat
  refine ⟨G, S, hmat, by simp [G], fun _ B hB ↦ ?_, hS⟩
  have hB' : (Matroid.unif 2 4).IsBase B := hB
  rw [hB'.ncard_eq_rank, Matroid.unif_rank_eq]; decide

/-- Concrete player-specific matroid congestion game example: a two-player four-resource
player-specific congestion game with distinct player cost functions and rank-two uniform matroid
strategy spaces admitting a pure Nash equilibrium. -/
theorem exists_nontrivial_playerSpecificMatroidCongestionGame_isPureNashEquilibrium :
    ∃ (G : PlayerSpecificCongestionGame (Fin 2) (Fin 4)) (S : Fin 2 → Set (Fin 4)),
      IsMatroidStrategyFamily G.strategies ∧ G.resourceCost 0 ≠ G.resourceCost 1 ∧
        (∀ i, ∀ B ∈ G.strategies i, B.ncard = 2) ∧ G.IsPureNashEquilibrium S := by
  have hmat : IsMatroidStrategyFamily (fun _ : Fin 2 ↦ {B | (Matroid.unif 2 4).IsBase B}) :=
    isMatroidStrategyFamily_iff.mpr ⟨fun _ ↦ Matroid.unif 2 4, fun _ ↦ rfl⟩
  let G : PlayerSpecificCongestionGame (Fin 2) (Fin 4) :=
    { strategies := fun _ ↦ {B | (Matroid.unif 2 4).IsBase B}
      strategies_nonempty := hmat.strategies_nonempty
      resourceCost := fun i _ k ↦ if i = 0 then (k : ℝ≥0) else (2 * k + 1 : ℝ≥0)
      resourceCost_mono := fun i _ _ _ hxy ↦ by by_cases hi : i = 0 <;> simp [hi, hxy] }
  obtain ⟨S, hS⟩ := G.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily hmat
  refine ⟨G, S, hmat, fun hEq ↦ ?_, fun _ B hB ↦ ?_, hS⟩
  · have h0 := congr_fun (congr_fun hEq 0) 0; simp [G] at h0
  · have hB' : (Matroid.unif 2 4).IsBase B := hB
    rw [hB'.ncard_eq_rank, Matroid.unif_rank_eq]; decide

/-- Non-matroid counterexample for player-specific congestion games: there exists a finite
two-player four-resource player-specific congestion game with monotonically nondecreasing resource
costs (whose strategy spaces `{{0, 1}, {2, 3}}` and `{{0, 2}, {1, 3}}` violate the matroid
exchange axiom) admitting no pure Nash equilibrium. -/
theorem exists_playerSpecificCongestionGame_not_exists_isPureNashEquilibrium :
    ∃ G : PlayerSpecificCongestionGame (Fin 2) (Fin 4),
      ¬ ∃ S, G.IsPureNashEquilibrium S := by
  let S₀ : Set (Set (Fin 4)) := {{0, 1}, {2, 3}}
  let S₁ : Set (Set (Fin 4)) := {{0, 2}, {1, 3}}
  let val : Fin 2 → Fin 4 → ℝ≥0 | 0 => ![2, 10, 10, 2] | 1 => ![10, 2, 2, 10]
  let c : Fin 2 → Fin 4 → ℕ → ℝ≥0 := fun i e k ↦ if k ≤ 1 then 0 else val i e
  have hc : ∀ i e, Monotone (c i e) := fun i e x y hxy ↦ by
    simp only [c]
    by_cases hx : x ≤ 1 <;> by_cases hy : y ≤ 1 <;> simp only [hx, hy, ↓reduceIte]
    · exact le_rfl
    · exact zero_le
    · exact absurd (le_trans hxy hy) hx
    · exact le_rfl
  let G : PlayerSpecificCongestionGame (Fin 2) (Fin 4) :=
    { strategies := ![S₀, S₁]
      strategies_nonempty := fun i ↦ by fin_cases i <;> exact ⟨_, Or.inl rfl⟩
      resourceCost := c
      resourceCost_mono := hc }
  refine ⟨G, fun ⟨S, hS⟩ ↦ ?_⟩
  classical
  obtain ⟨hmem, hopt⟩ := PlayerSpecificCongestionGame.isPureNashEquilibrium_iff.mp hS
  have h0 : S 0 = {0, 1} ∨ S 0 = {2, 3} := by simpa [G, S₀] using hmem 0
  have h1 : S 1 = {0, 2} ∨ S 1 = {1, 3} := by simpa [G, S₁] using hmem 1
  have hcost_eval : ∀ (A B : Set (Fin 4)) (i : Fin 2),
      G.cost i ![A, B] = ∑ e : Fin 4,
        Set.indicator (![A, B] i)
          (fun e ↦ (c i e ((if e ∈ A then 1 else 0) + (if e ∈ B then 1 else 0)) : ℝ)) e := by
    intro A B i
    rw [PlayerSpecificCongestionGame.cost_def, finsum_mem_eq_sum_indicator_fin4]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ (![A, B] i)
    · rw [Set.indicator_of_mem he, Set.indicator_of_mem he]; dsimp only [G]
      congr 2
      rw [congestionLoad_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      have hfin_eq : (Set.toFinite (playersUsing ![A, B] e)).toFinset =
          Finset.univ.filter (· ∈ playersUsing ![A, B] e) := by ext j; simp
      rw [hfin_eq, Finset.card_filter, Fin.sum_univ_two]
      by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;> simp [hA, hB]
    · rw [Set.indicator_of_notMem he, Set.indicator_of_notMem he]
  have hS_eq : S = ![S 0, S 1] := by ext i; fin_cases i <;> rfl
  rcases h0 with hS0 | hS0 <;> rcases h1 with hS1 | hS1
  · have hdev := hopt 1 {1, 3} (by simp [G, S₁])
    rw [show Function.update S 1 ({1, 3} : Set (Fin 4)) = ![{0, 1}, {1, 3}] by
      ext j; fin_cases j <;> simp [hS0], hS_eq, hS0, hS1, hcost_eval, hcost_eval,
      Fin.sum_univ_four, Fin.sum_univ_four] at hdev
    norm_num [c, val] at hdev
  · have hdev := hopt 0 {2, 3} (by simp [G, S₀])
    rw [show Function.update S 0 ({2, 3} : Set (Fin 4)) = ![{2, 3}, {1, 3}] by
      ext j; fin_cases j <;> simp [hS1], hS_eq, hS0, hS1, hcost_eval, hcost_eval,
      Fin.sum_univ_four, Fin.sum_univ_four] at hdev
    norm_num [c, val] at hdev
  · have hdev := hopt 0 {0, 1} (by simp [G, S₀])
    rw [show Function.update S 0 ({0, 1} : Set (Fin 4)) = ![{0, 1}, {0, 2}] by
      ext j; fin_cases j <;> simp [hS1], hS_eq, hS0, hS1, hcost_eval, hcost_eval,
      Fin.sum_univ_four, Fin.sum_univ_four] at hdev
    norm_num [c, val] at hdev
  · have hdev := hopt 1 {0, 2} (by simp [G, S₁])
    rw [show Function.update S 1 ({0, 2} : Set (Fin 4)) = ![{2, 3}, {0, 2}] by
      ext j; fin_cases j <;> simp [hS0], hS_eq, hS0, hS1, hcost_eval, hcost_eval,
      Fin.sum_univ_four, Fin.sum_univ_four] at hdev
    norm_num [c, val] at hdev

end Witnesses

end GameTheory
