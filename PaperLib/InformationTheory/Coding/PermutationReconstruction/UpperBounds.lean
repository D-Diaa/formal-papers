module

public import PaperLib.InformationTheory.Coding.PermutationReconstruction.Basic
public import PaperLib.InformationTheory.Coding.PermutationReconstruction.PartialDerangements
public import PaperLib.InformationTheory.Coding.PermutationReconstruction.ShiftAvoiding

import CslibFrontier.Tactic.FinsetCard

/-!
# Transposition Closed Forms and Combinatorial Ball-Intersection Upper Bounds

This module establishes exact enumerative formulas and computable combinatorial upper bounds for
radius-`r` Hamming ball intersections in `Equiv.Perm (Fin n)`:

1. **Closed-form formula for the transposition ball intersection**: For `2 ≤ n`, the distance-`2`
   maximum ball intersection `ballInterMaxAtDist n 2 r` vanishes when `r ≤ 1` and, when `2 ≤ r`,
   equals
   $$\sum_{a = 0}^{r - 2} \binom{n - 2}{a} D(a + 2, a)
     = \sum_{a = 0}^{r - 2} \binom{n - 2}{a} (d_{a + 2} + 2 d_{a + 1} + d_a).$$
2. **Complementary ball identity**: Every radius-`r` Hamming ball complement in `Perm (Fin n)` has
   cardinality
   `ballComplCard n r = ∑ f ∈ Finset.range (n - r), n.choose f * numDerangements (n - f)`,
   giving the inclusion–exclusion identity
   `|(B_r(π) ∩ B_r(1))| + 2 * ballComplCard n r = n! + |(B_r(π)ᶜ ∩ B_r(1)ᶜ)|` and equivalence of
   direct and complementary ball-intersection comparisons across centers.
3. **Combinatorial $(A, U, V)$ partition upper bounds**: Classifying permutations `σ : Perm (Fin n)`
   by their moved-point set `A(σ) = {i ∉ π.support | σ i ≠ i}` outside `π.support` and their
   shift-avoiding agreement sets `U(σ) = {i ∈ π.support | σ i = i}` and
   `V(σ) = {i ∈ π.support | σ i = π i}` inside `π.support`, and combining `uvBound` with the
   symmetrized depth-`2` Bonferroni bound `bonferroniPartialDerangements`, yields the direct upper
   bound `directInterBound` on `(permHammingBall r π ∩ permHammingBall r 1).card` and the
   complementary upper bound `complExcessBound` on
   `((Finset.univ \ permHammingBall r π) ∩ (Finset.univ \ permHammingBall r 1)).card`, together with
   their consequences for `ballInterMaxAtDist`.

## Main declarations

* `PaperLib.InformationTheory.Coding.ballInterMaxAtDist_two_of_le_one`,
  `PaperLib.InformationTheory.Coding.ballInterMaxAtDist_two_eq_sum_numPartialDerangements`,
  `PaperLib.InformationTheory.Coding.ballInterMaxAtDist_two_eq_sum`: vanishing for `r ≤ 1` and
  closed-form partial derangement and classical derangement sums for `ballInterMaxAtDist n 2 r`
  when `2 ≤ n` and `2 ≤ r`.
* `PaperLib.InformationTheory.Coding.ballComplCard`,
  `PaperLib.InformationTheory.Coding.ballComplCard_def`,
  `PaperLib.InformationTheory.Coding.ballComplCard_eq_zero_of_le`,
  `PaperLib.InformationTheory.Coding.ballComplCard_self`,
  `PaperLib.InformationTheory.Coding.ballComplCard_zero_left`,
  `PaperLib.InformationTheory.Coding.card_sdiff_permHammingBall`,
  `PaperLib.InformationTheory.Coding.card_inter_permHammingBall_add_two_mul_ballComplCard`,
  `PaperLib.InformationTheory.Coding.card_inter_permHammingBall_le_iff_card_inter_sdiff_le`:
  cardinality of Hamming ball complements and the complementary ball-intersection identity.
* `PaperLib.InformationTheory.Coding.auvTermBound`,
  `PaperLib.InformationTheory.Coding.auvTermBound_def`,
  `PaperLib.InformationTheory.Coding.auvTermBound_comm`,
  `PaperLib.InformationTheory.Coding.auvTermBound_eq_zero_of_lt`,
  `PaperLib.InformationTheory.Coding.auvTermBound_zero_support`,
  `PaperLib.InformationTheory.Coding.directInterBound`,
  `PaperLib.InformationTheory.Coding.directInterBound_def`,
  `PaperLib.InformationTheory.Coding.directInterBound_zero_left`,
  `PaperLib.InformationTheory.Coding.complExcessBound`,
  `PaperLib.InformationTheory.Coding.complExcessBound_def`,
  `PaperLib.InformationTheory.Coding.complExcessBound_self`,
  `PaperLib.InformationTheory.Coding.complExcessBound_zero_left`: computable $(A, U, V)$ partition
  upper-bound enumerators and their symmetry and boundary reductions.
* `PaperLib.InformationTheory.Coding.card_inter_permHammingBall_le_directInterBound`,
  `PaperLib.InformationTheory.Coding.card_inter_compl_permHammingBall_le_complExcessBound`,
  `PaperLib.InformationTheory.Coding.card_inter_permHammingBall_add_two_mul_ballComplCard_le`,
  `PaperLib.InformationTheory.Coding.ballInterMaxAtDist_le_directInterBound`,
  `PaperLib.InformationTheory.Coding.ballInterMaxAtDist_add_two_mul_ballComplCard_le`: direct and
  complementary upper bounds on Hamming ball intersections and `ballInterMaxAtDist`.
-/

public section

namespace PaperLib.InformationTheory.Coding

open Equiv Equiv.Perm

/-! ### Shared fiber count for moved points outside a prescribed subset -/

section MovedComplFiber

private lemma subtype_map_eq {α : Type*} [DecidableEq α] {X Y : Finset α} (hXY : X ⊆ Y) :
    (X.subtype (· ∈ Y)).map (Function.Embedding.subtype _) = X := by
  ext x
  simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, hx, rfl⟩ ↦ hx, fun hx ↦ ⟨x, hXY hx, hx, rfl⟩⟩

private lemma card_subtype_eq_of_subset {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hXY : X ⊆ Y) : (X.subtype (· ∈ Y)).card = X.card := by
  rw [← Finset.card_map (Function.Embedding.subtype _), subtype_map_eq hXY]

private lemma pairwiseDisjoint_powersetCard {α : Type*} (X : Finset α)
    (I : Set ℕ) : I.PairwiseDisjoint fun a ↦ X.powersetCard a :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((Finset.mem_powersetCard.mp h₁).right.symm.trans (Finset.mem_powersetCard.mp h₂).right)

private lemma card_sdiff_union_of_subset_disjoint {α : Type*} [DecidableEq α] {S U V : Finset α}
    (hUS : U ⊆ S) (hVS : V ⊆ S) (hUV : _root_.Disjoint U V) :
    (S \ (U ∪ V)).card = S.card - U.card - V.card := by
  finset_card

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma card_filter_moved_compl_eq {S A : Finset α} (hAS : A ⊆ Sᶜ) :
    (({σ : Perm α | ({i ∈ Sᶜ | σ i ≠ i} : Finset α) = A} : Finset (Perm α))).card =
      numPartialDerangements (S.card + A.card) A.card := by
  let P : α → Prop := (· ∈ S ∪ A)
  let K : Finset (Subtype P) := A.subtype P
  let φ : Perm (Subtype P) ↪ Perm α := ⟨ofSubtype, ofSubtype_injective⟩
  have himg :
      ({σ : Perm α | ({i ∈ Sᶜ | σ i ≠ i} : Finset α) = A} : Finset (Perm α)) =
        (partialDerangements K).map φ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      mem_partialDerangements, φ]
    refine ⟨fun hA ↦ ?_, ?_⟩
    · have hfix : ∀ x : α, ¬P x → x ∈ Function.fixedPoints σ := by
        intro x hxU
        dsimp only [P] at hxU
        rw [Finset.mem_union, not_or] at hxU
        rw [Function.mem_fixedPoints_iff]
        by_contra hne
        exact hxU.2 (hA ▸ Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hxU.1, hne⟩)
      let τ' : Perm (Subtype P) := (Perm.subtypeEquivSubtypePerm P).symm ⟨σ, hfix⟩
      have hof : ofSubtype τ' = σ :=
        congrArg Subtype.val ((Perm.subtypeEquivSubtypePerm P).apply_symm_apply ⟨σ, hfix⟩)
      refine ⟨τ', fun z hz hτz ↦ ?_, hof⟩
      have hzA_mem : z.1 ∈ ({i ∈ Sᶜ | σ i ≠ i} : Finset α) :=
        hA.symm ▸ Finset.mem_subtype.mp hz
      have hzmov : σ z.1 ≠ z.1 := (Finset.mem_filter.mp hzA_mem).2
      have hval : (ofSubtype τ') z.1 = z.1 := by
        rw [ofSubtype_apply_of_mem (p := P) τ' z.2, hτz]
      exact hzmov (hof ▸ hval)
    · rintro ⟨τ', hτ', rfl⟩
      change ({i ∈ Sᶜ | (ofSubtype τ') i ≠ i} : Finset α) = A
      ext i
      simp only [Finset.mem_filter, Finset.mem_compl]
      refine ⟨fun ⟨hiS, hne⟩ ↦ ?_, fun hiA ↦ ⟨Finset.mem_compl.mp (hAS hiA), ?_⟩⟩
      · by_contra hiA
        have hiP : ¬P i := by simp [P, hiS, hiA]
        exact hne (ofSubtype_apply_of_not_mem (p := P) τ' hiP)
      · have hiP : P i := Finset.mem_union_right S hiA
        intro heq
        rw [ofSubtype_apply_of_mem (p := P) τ' hiP] at heq
        exact hτ' ⟨i, hiP⟩ (Finset.mem_subtype.mpr hiA) (Subtype.ext heq)
  have hcard_P : Fintype.card (Subtype P) = S.card + A.card := by
    rw [Fintype.card_of_subtype (S ∪ A) (fun _ ↦ Iff.rfl)]
    clear himg φ K P; finset_card
  rw [himg, Finset.card_map, card_partialDerangements, hcard_P,
    card_subtype_eq_of_subset Finset.subset_union_right]

end MovedComplFiber

/-! ### Closed-form formula for the transposition ball intersection -/

section TranspositionClosedForm

private lemma hammingDist_split_compl {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f g : α → α) :
    hammingDist f g = ({i ∈ S | f i ≠ g i}).card + ({i ∈ Sᶜ | f i ≠ g i}).card := by
  rw [hammingDist,
    show {i ∈ S | f i ≠ g i} = S ∩ Finset.univ.filter (fun i ↦ f i ≠ g i) by ext i; simp,
    show {i ∈ Sᶜ | f i ≠ g i} = Sᶜ ∩ Finset.univ.filter (fun i ↦ f i ≠ g i) by ext i; simp]
  finset_card

private lemma mem_inter_permHammingBall_swap_iff {n r : ℕ} {x₀ x₁ : Fin n} (hne : x₀ ≠ x₁)
    (σ : Perm (Fin n)) :
    σ ∈ permHammingBall r (Equiv.swap x₀ x₁) ∩ permHammingBall r 1 ↔
      ({i ∈ ({x₀, x₁} : Finset (Fin n))ᶜ | σ i ≠ i}).card + 2 ≤ r := by
  let S : Finset (Fin n) := {x₀, x₁}
  let τ : Perm (Fin n) := Equiv.swap x₀ x₁
  have hScard : S.card = 2 := Finset.card_pair hne
  have hd1 : hammingDist ⇑(1 : Perm (Fin n)) ⇑σ =
      ({i ∈ S | σ i ≠ i}).card + ({i ∈ Sᶜ | σ i ≠ i}).card := by
    rw [hammingDist_comm, hammingDist_split_compl S]; rfl
  have hdτ : hammingDist ⇑τ ⇑σ =
      ({i ∈ S | σ i ≠ τ i}).card + ({i ∈ Sᶜ | σ i ≠ i}).card := by
    rw [hammingDist_comm, hammingDist_split_compl S]
    congr 2; ext i
    simp only [S, Finset.mem_filter, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
      not_or]
    exact and_congr_right fun ⟨h0, h1⟩ ↦ by rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  have hle1 : ({i ∈ S | σ i ≠ i}).card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset _ S)).trans_eq hScard
  have hleτ : ({i ∈ S | σ i ≠ τ i}).card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset _ S)).trans_eq hScard
  have hfull : ∀ {g : Fin n → Fin n}, σ x₀ ≠ g x₀ → σ x₁ ≠ g x₁ →
      ({i ∈ S | σ i ≠ g i}).card = 2 := fun {g} h0 h1 ↦ by
    rw [show ({i ∈ S | σ i ≠ g i} : Finset (Fin n)) = S by
      ext i; simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; grind,
      hScard]
  have hmax2 : ({i ∈ S | σ i ≠ i}).card = 2 ∨ ({i ∈ S | σ i ≠ τ i}).card = 2 := by
    by_cases h1 : σ x₀ ≠ x₀ ∧ σ x₁ ≠ x₁
    · exact Or.inl (hfull h1.left h1.right)
    · by_cases h2 : σ x₀ ≠ τ x₀ ∧ σ x₁ ≠ τ x₁
      · exact Or.inr (hfull h2.left h2.right)
      · exfalso
        have hτ0 : τ x₀ = x₁ := Equiv.swap_apply_left x₀ x₁
        have hτ1 : τ x₁ = x₀ := Equiv.swap_apply_right x₀ x₁
        have hinj : σ x₀ = σ x₁ → x₀ = x₁ := fun h ↦ σ.injective h
        grind
  rw [Finset.mem_inter, mem_permHammingBall, mem_permHammingBall]
  change hammingDist ⇑τ ⇑σ ≤ r ∧ hammingDist ⇑(1 : Perm (Fin n)) ⇑σ ≤ r ↔
    ({i ∈ Sᶜ | σ i ≠ i}).card + 2 ≤ r
  rw [hdτ, hd1]
  rcases hmax2 with hc1 | hcτ <;> omega

/-- When `2 ≤ n` and `r ≤ 1`, any two radius-`r` Hamming balls centered at distance `2` in
`Perm (Fin n)` are disjoint, so `ballInterMaxAtDist n 2 r = 0`. -/
theorem ballInterMaxAtDist_two_of_le_one {n r : ℕ} (hn : 2 ≤ n) (hr : r ≤ 1) :
    ballInterMaxAtDist n 2 r = 0 := by
  let x₀ : Fin n := ⟨0, by omega⟩
  let x₁ : Fin n := ⟨1, by omega⟩
  have hne : x₀ ≠ x₁ := by simp [x₀, x₁, Fin.ext_iff]
  have hswap : (Equiv.swap x₀ x₁).IsSwap := ⟨x₀, x₁, hne, rfl⟩
  rw [ballInterMaxAtDist_two_eq_card_factorizationPairs_of_isSwap hswap,
    card_factorizationPairs_eq_card_inter_permHammingBall]
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ ?_)
  have hle := (mem_inter_permHammingBall_swap_iff hne σ).mp hσ
  omega

/-- Closed-form partial-derangement formula for the transposition ball intersection: for `2 ≤ n`
and `2 ≤ r`, `ballInterMaxAtDist n 2 r` equals
`∑ a ∈ Finset.range (r - 1), (n - 2).choose a * numPartialDerangements (a + 2) a`. -/
theorem ballInterMaxAtDist_two_eq_sum_numPartialDerangements {n r : ℕ}
    (hn : 2 ≤ n) (hr : 2 ≤ r) :
    ballInterMaxAtDist n 2 r =
      ∑ a ∈ Finset.range (r - 1), (n - 2).choose a * numPartialDerangements (a + 2) a := by
  let x₀ : Fin n := ⟨0, by omega⟩
  let x₁ : Fin n := ⟨1, by omega⟩
  have hne : x₀ ≠ x₁ := by simp [x₀, x₁, Fin.ext_iff]
  set S : Finset (Fin n) := {x₀, x₁}
  have hScard : S.card = 2 := Finset.card_pair hne
  have hFcard : Sᶜ.card = n - 2 := by finset_card
  have hswap : (Equiv.swap x₀ x₁).IsSwap := ⟨x₀, x₁, hne, rfl⟩
  rw [ballInterMaxAtDist_two_eq_card_factorizationPairs_of_isSwap hswap,
    card_factorizationPairs_eq_card_inter_permHammingBall]
  let interBall : Finset (Perm (Fin n)) :=
    permHammingBall r (Equiv.swap x₀ x₁) ∩ permHammingBall r 1
  let target : Finset (Finset (Fin n)) :=
    (Finset.range (r - 1)).biUnion fun a ↦ Sᶜ.powersetCard a
  have hmaps :
      Set.MapsTo (fun σ : Perm (Fin n) ↦ ({i ∈ Sᶜ | σ i ≠ i} : Finset (Fin n)))
        interBall target := by
    intro σ hσ
    rw [Finset.mem_coe] at hσ ⊢
    have hle := (mem_inter_permHammingBall_swap_iff hne σ).mp hσ
    change ({i ∈ Sᶜ | σ i ≠ i}).card + 2 ≤ r at hle
    refine Finset.mem_biUnion.mpr ⟨({i ∈ Sᶜ | σ i ≠ i}).card, ?_, ?_⟩
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩
  change interBall.card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_biUnion (pairwiseDisjoint_powersetCard Sᶜ _)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_lt : a < r - 1 := Finset.mem_range.mp ha
  have hinner :
      (∑ A ∈ Sᶜ.powersetCard a,
        ({σ ∈ interBall | ({i ∈ Sᶜ | σ i ≠ i} : Finset (Fin n)) = A}).card) =
        ∑ _A ∈ Sᶜ.powersetCard a, numPartialDerangements (a + 2) a := by
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rcases Finset.mem_powersetCard.mp hA with ⟨hAS, hAcard⟩
    have hfib_eq :
        ({σ ∈ interBall | ({i ∈ Sᶜ | σ i ≠ i} : Finset (Fin n)) = A} :
          Finset (Perm (Fin n))) =
          Finset.univ.filter fun σ : Perm (Fin n) ↦
            ({i ∈ Sᶜ | σ i ≠ i} : Finset (Fin n)) = A := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, interBall,
        mem_inter_permHammingBall_swap_iff hne]
      exact ⟨And.right, fun h ↦ ⟨by change ({i ∈ Sᶜ | σ i ≠ i}).card + 2 ≤ r; rw [h, hAcard]; omega,
        h⟩⟩
    rw [hfib_eq, card_filter_moved_compl_eq hAS, hScard, hAcard, add_comm 2 a]
  rw [hinner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hFcard]

/-- Closed-form derangement formula for the transposition ball intersection: for `2 ≤ n` and
`2 ≤ r`, `ballInterMaxAtDist n 2 r` equals
`∑ a ∈ Finset.range (r - 1), (n - 2).choose a *
  (numDerangements (a + 2) + 2 * numDerangements (a + 1) + numDerangements a)`. -/
theorem ballInterMaxAtDist_two_eq_sum {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) :
    ballInterMaxAtDist n 2 r =
      ∑ a ∈ Finset.range (r - 1),
        (n - 2).choose a *
          (numDerangements (a + 2) + 2 * numDerangements (a + 1) + numDerangements a) := by
  rw [ballInterMaxAtDist_two_eq_sum_numPartialDerangements hn hr]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [numPartialDerangements_add_two]

end TranspositionClosedForm

/-! ### Complementary ball identity -/

section ComplementaryBallIdentity

/-- Cardinality of the complement `Finset.univ \ permHammingBall r π` of any radius-`r` Hamming
ball in `Perm (Fin n)`, expressed by summing over the number `f < n - r` of fixed points. -/
@[expose]
def ballComplCard (n r : ℕ) : ℕ :=
  ∑ f ∈ Finset.range (n - r), n.choose f * numDerangements (n - f)

/-- Unfolding equation for `ballComplCard`. -/
theorem ballComplCard_def (n r : ℕ) :
    ballComplCard n r = ∑ f ∈ Finset.range (n - r), n.choose f * numDerangements (n - f) :=
  rfl

/-- When `n ≤ r`, the radius-`r` Hamming ball covers `Perm (Fin n)` and `ballComplCard n r = 0`. -/
theorem ballComplCard_eq_zero_of_le {n r : ℕ} (h : n ≤ r) : ballComplCard n r = 0 := by
  rw [ballComplCard_def, Nat.sub_eq_zero_of_le h, Finset.range_zero, Finset.sum_empty]

/-- At full radius `r = n`, the complementary ball cardinality vanishes. -/
@[simp, grind =]
theorem ballComplCard_self (n : ℕ) : ballComplCard n n = 0 :=
  ballComplCard_eq_zero_of_le le_rfl

/-- On `Fin 0`, every radius-`r` Hamming ball complement is empty. -/
@[simp, grind =]
theorem ballComplCard_zero_left (r : ℕ) : ballComplCard 0 r = 0 :=
  ballComplCard_eq_zero_of_le (Nat.zero_le r)

/-- Every radius-`r` Hamming ball complement in `Perm (Fin n)` has cardinality
`ballComplCard n r`. -/
theorem card_sdiff_permHammingBall (n r : ℕ) (π : Perm (Fin n)) :
    (Finset.univ \ permHammingBall r π).card = ballComplCard n r := by
  let complOne : Finset (Perm (Fin n)) := Finset.univ \ permHammingBall r (1 : Perm (Fin n))
  have hred : (Finset.univ \ permHammingBall r π).card = complOne.card := by
    have h := card_permHammingBall_eq_card_one r π
    dsimp only [complOne]; finset_card
  rw [hred, ballComplCard_def]
  let target : Finset (Finset (Fin n)) :=
    (Finset.range (n - r)).biUnion fun f ↦ (Finset.univ : Finset (Fin n)).powersetCard f
  have hmaps : Set.MapsTo (fun σ : Perm (Fin n) ↦ σ.supportᶜ) complOne target := by
    intro σ hσ
    rw [Finset.mem_coe] at hσ ⊢
    simp only [complOne, Finset.mem_sdiff, Finset.mem_univ, true_and,
      permHammingBall_one_eq_movedLeSet, mem_movedLeSet] at hσ
    rw [Finset.mem_biUnion]
    have hcard_supp : σ.support.card + σ.supportᶜ.card = n := by simp
    refine ⟨σ.supportᶜ.card, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_biUnion (pairwiseDisjoint_powersetCard Finset.univ _)]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hf_lt : f < n - r := Finset.mem_range.mp hf
  have hinner :
      (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard f,
        ({σ ∈ complOne | σ.supportᶜ = J}).card) =
        ∑ _J ∈ (Finset.univ : Finset (Fin n)).powersetCard f, numDerangements (n - f) := by
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hJcompl_card : Jᶜ.card = n - f := by
      rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hJ).right]
    have hfib_eq :
        ({σ ∈ complOne | σ.supportᶜ = J} : Finset (Perm (Fin n))) =
          Finset.univ.filter fun σ : Perm (Fin n) ↦
            ({i ∈ (∅ : Finset (Fin n))ᶜ | σ i ≠ i} : Finset (Fin n)) = Jᶜ := by
      ext σ
      have hsupp_eq : ({i ∈ (∅ : Finset (Fin n))ᶜ | σ i ≠ i} : Finset (Fin n)) = σ.support := by
        ext i; simp
      simp only [complOne, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        permHammingBall_one_eq_movedLeSet, mem_movedLeSet, hsupp_eq]
      exact ⟨fun ⟨_, hJeq⟩ ↦ by rw [← hJeq, compl_compl], fun hsupp ↦
        ⟨by rw [hsupp, hJcompl_card]; omega, by rw [hsupp, compl_compl]⟩⟩
    rw [hfib_eq, card_filter_moved_compl_eq (Finset.subset_univ Jᶜ)]
    simp [hJcompl_card]
  rw [hinner, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Inclusion–exclusion identity relating the direct radius-`r` ball intersection
`permHammingBall r π ∩ permHammingBall r 1` to the complementary ball intersection
`(Finset.univ \ permHammingBall r π) ∩ (Finset.univ \ permHammingBall r 1)` via `ballComplCard`. -/
theorem card_inter_permHammingBall_add_two_mul_ballComplCard (n r : ℕ) (π : Perm (Fin n)) :
    (permHammingBall r π ∩ permHammingBall r 1).card + 2 * ballComplCard n r =
      n.factorial +
        ((Finset.univ \ permHammingBall r π) ∩ (Finset.univ \ permHammingBall r 1)).card := by
  have h₁ := card_sdiff_permHammingBall n r π
  have h₂ := card_sdiff_permHammingBall n r 1
  have hn : Fintype.card (Perm (Fin n)) = n.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  finset_card

/-- Comparing radius-`r` Hamming ball intersections with `permHammingBall r 1` across centers
`π₁, π₂ : Perm (Fin n)` is equivalent to comparing their complementary ball intersections. -/
theorem card_inter_permHammingBall_le_iff_card_inter_sdiff_le {n : ℕ} (r : ℕ)
    (π₁ π₂ : Perm (Fin n)) :
    (permHammingBall r π₁ ∩ permHammingBall r 1).card ≤
      (permHammingBall r π₂ ∩ permHammingBall r 1).card ↔
    ((Finset.univ \ permHammingBall r π₁) ∩ (Finset.univ \ permHammingBall r 1)).card ≤
      ((Finset.univ \ permHammingBall r π₂) ∩ (Finset.univ \ permHammingBall r 1)).card := by
  have h₁ := card_inter_permHammingBall_add_two_mul_ballComplCard n r π₁
  have h₂ := card_inter_permHammingBall_add_two_mul_ballComplCard n r π₂
  omega

end ComplementaryBallIdentity

/-! ### Combinatorial $(A, U, V)$ partition upper bounds -/

section AuvBounds

/-- Single-slice upper bound for permutations having `a` moved points outside a `d`-element support
`S`, `u` fixed points inside `S`, and `v` agreements with `π` inside `S`, combining `uvBound` with
the symmetrized depth-`2` Bonferroni bound `bonferroniPartialDerangements`. -/
@[expose]
def auvTermBound (d a u v : ℕ) : ℕ :=
  let w := d - u - v
  let u₀ := max u v
  let v₀ := min u v
  uvBound d u v * bonferroniPartialDerangements (w + a) (a + (w - v₀)) (w - u₀ - 2 * v₀)

/-- Unfolding equation for `auvTermBound`. -/
theorem auvTermBound_def (d a u v : ℕ) :
    auvTermBound d a u v =
      let w := d - u - v
      let u₀ := max u v
      let v₀ := min u v
      uvBound d u v * bonferroniPartialDerangements (w + a) (a + (w - v₀)) (w - u₀ - 2 * v₀) :=
  rfl

/-- Symmetry of `auvTermBound` in the agreement counts `u` and `v`. -/
theorem auvTermBound_comm (d a u v : ℕ) : auvTermBound d a u v = auvTermBound d a v u := by
  have hw : d - u - v = d - v - u := by omega
  simp only [auvTermBound_def, uvBound_comm d u v, max_comm u v, min_comm u v, hw]

/-- `auvTermBound d a u v` vanishes whenever `d < u + v`. -/
theorem auvTermBound_eq_zero_of_lt {d a u v : ℕ} (h : d < u + v) :
    auvTermBound d a u v = 0 := by
  simp only [auvTermBound_def, uvBound_def, h, ↓reduceIte, zero_mul]

/-- At `d = u = v = 0`, `auvTermBound 0 a 0 0` reduces to `numDerangements a`. -/
@[simp, grind =]
theorem auvTermBound_zero_support (a : ℕ) : auvTermBound 0 a 0 0 = numDerangements a := by
  have huv : uvBound 0 0 0 = 1 := by simp [uvBound_def]
  have hbon : bonferroniPartialDerangements a a 0 = numDerangements a := by
    rw [bonferroniPartialDerangements_def]
    split_ifs <;> simp [numPartialDerangements_self]
  simp [auvTermBound_def, huv, hbon]

/-- Computable $(A, U, V)$ partition upper bound on
`(permHammingBall r π ∩ permHammingBall r 1).card` for any permutation `π : Perm (Fin n)` with
`π.support.card = d`. -/
@[expose]
def directInterBound (n d r : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (n - d + 1), (n - d).choose a *
    ∑ u ∈ Finset.Icc (d + a - r) d,
      ∑ v ∈ Finset.Icc (d + a - r) (d - u), auvTermBound d a u v

/-- Unfolding equation for `directInterBound`. -/
theorem directInterBound_def (n d r : ℕ) :
    directInterBound n d r =
      ∑ a ∈ Finset.range (n - d + 1), (n - d).choose a *
        ∑ u ∈ Finset.Icc (d + a - r) d,
          ∑ v ∈ Finset.Icc (d + a - r) (d - u), auvTermBound d a u v :=
  rfl

/-- At `n = d = 0`, `directInterBound 0 0 r` equals `1` for every radius `r`. -/
@[simp, grind =]
theorem directInterBound_zero_left (r : ℕ) : directInterBound 0 0 r = 1 := by
  simp [directInterBound_def]

/-- Computable $(A, U, V)$ partition upper bound on the complementary ball intersection
`((Finset.univ \ permHammingBall r π) ∩ (Finset.univ \ permHammingBall r 1)).card` for any
permutation `π : Perm (Fin n)` with `π.support.card = d`. -/
@[expose]
def complExcessBound (n d r : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (n - d + 1), (n - d).choose a *
    ∑ u ∈ Finset.range (min (d + 1) (d + a - r)),
      ∑ v ∈ Finset.range (min (d - u + 1) (d + a - r)), auvTermBound d a u v

/-- Unfolding equation for `complExcessBound`. -/
theorem complExcessBound_def (n d r : ℕ) :
    complExcessBound n d r =
      ∑ a ∈ Finset.range (n - d + 1), (n - d).choose a *
        ∑ u ∈ Finset.range (min (d + 1) (d + a - r)),
          ∑ v ∈ Finset.range (min (d - u + 1) (d + a - r)), auvTermBound d a u v :=
  rfl

/-- When `n = d = r`, the complementary excess bound vanishes. -/
@[simp, grind =]
theorem complExcessBound_self (n : ℕ) : complExcessBound n n n = 0 := by
  simp [complExcessBound_def]

/-- At `n = d = 0`, the complementary excess bound vanishes for every radius `r`. -/
@[simp, grind =]
theorem complExcessBound_zero_left (r : ℕ) : complExcessBound 0 0 r = 0 := by
  simp [complExcessBound_def]

section SwapSubsets

variable {α : Type*} [DecidableEq α]

private def swapSubsetsFun {B₁ B₂ : Finset α} (e₀ : ↥B₁ ≃ ↥B₂) (x : α) : α :=
  if hx₁ : x ∈ B₁ then (e₀ ⟨x, hx₁⟩).1
  else if hx₂ : x ∈ B₂ then (e₀.symm ⟨x, hx₂⟩).1
  else x

private lemma swapSubsetsFun_involutive {B₁ B₂ : Finset α} (hdisj : _root_.Disjoint B₁ B₂)
    (e₀ : ↥B₁ ≃ ↥B₂) : Function.Involutive (swapSubsetsFun e₀) := by
  intro x
  by_cases hx₁ : x ∈ B₁
  · have h₁ : swapSubsetsFun e₀ x = (e₀ ⟨x, hx₁⟩).1 := by
      simp only [swapSubsetsFun, hx₁, ↓reduceDIte]
    have hy₂ : (e₀ ⟨x, hx₁⟩).1 ∈ B₂ := (e₀ ⟨x, hx₁⟩).2
    have hy₁ : (e₀ ⟨x, hx₁⟩).1 ∉ B₁ := Finset.disjoint_right.mp hdisj hy₂
    rw [h₁]
    simp only [swapSubsetsFun, hy₁, hy₂, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  · by_cases hx₂ : x ∈ B₂
    · have h₁ : swapSubsetsFun e₀ x = (e₀.symm ⟨x, hx₂⟩).1 := by
        simp only [swapSubsetsFun, hx₁, hx₂, ↓reduceDIte]
      have hy₁ : (e₀.symm ⟨x, hx₂⟩).1 ∈ B₁ := (e₀.symm ⟨x, hx₂⟩).2
      rw [h₁]
      simp only [swapSubsetsFun, hy₁, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [swapSubsetsFun, hx₁, hx₂, ↓reduceDIte]

private def swapSubsetsPerm {B₁ B₂ : Finset α} (hdisj : _root_.Disjoint B₁ B₂)
    (e₀ : ↥B₁ ≃ ↥B₂) : Perm α :=
  ⟨swapSubsetsFun e₀, swapSubsetsFun e₀,
    swapSubsetsFun_involutive hdisj e₀, swapSubsetsFun_involutive hdisj e₀⟩

private lemma swapSubsetsPerm_apply_of_notMem {B₁ B₂ : Finset α}
    (hdisj : _root_.Disjoint B₁ B₂) (e₀ : ↥B₁ ≃ ↥B₂) {x : α}
    (hx₁ : x ∉ B₁) (hx₂ : x ∉ B₂) :
    swapSubsetsPerm hdisj e₀ x = x := by
  change swapSubsetsFun e₀ x = x
  simp only [swapSubsetsFun, hx₁, hx₂, ↓reduceDIte]

private lemma swapSubsetsPerm_mem_of_mem {W R A : Finset α} (hWA : _root_.Disjoint W A)
    (hdisj : _root_.Disjoint (R \ W) (W \ R)) (e₀ : ↥(R \ W) ≃ ↥(W \ R))
    {y : α} (hy : y ∈ R ∪ A) :
    swapSubsetsPerm hdisj e₀ y ∈ W ∪ A := by
  change swapSubsetsFun e₀ y ∈ W ∪ A
  by_cases hy₁ : y ∈ R \ W
  · simp only [swapSubsetsFun, hy₁, ↓reduceDIte]
    exact Finset.mem_union_left A (Finset.sdiff_subset (e₀ ⟨y, hy₁⟩).2)
  · have hyWA : y ∈ W → y ∉ A := fun h ↦ Finset.disjoint_left.mp hWA h
    have hy₂ : y ∉ W \ R := by simp only [Finset.mem_union, Finset.mem_sdiff] at hy hy₁ ⊢; grind
    simp only [swapSubsetsFun, hy₁, hy₂, ↓reduceDIte]
    simp only [Finset.mem_union, Finset.mem_sdiff] at hy hy₁ ⊢; grind

end SwapSubsets

section FiberHelpers

variable {α : Type*} [Fintype α] [DecidableEq α]

private def movedOffSupport (π σ : Perm α) : Finset α :=
  {i ∈ π.supportᶜ | σ i ≠ i}

private def fixedOnSupport (π σ : Perm α) : Finset α :=
  {i ∈ π.support | σ i = i}

private def agreeOnSupport (π σ : Perm α) : Finset α :=
  {i ∈ π.support | σ i = π i}

private lemma mem_movedOffSupport {π σ : Perm α} {x : α} :
    x ∈ movedOffSupport π σ ↔ x ∉ π.support ∧ σ x ≠ x := by
  simp [movedOffSupport]

private lemma mem_fixedOnSupport {π σ : Perm α} {x : α} :
    x ∈ fixedOnSupport π σ ↔ x ∈ π.support ∧ σ x = x := by
  simp [fixedOnSupport]

private lemma mem_agreeOnSupport {π σ : Perm α} {x : α} :
    x ∈ agreeOnSupport π σ ↔ x ∈ π.support ∧ σ x = π x := by
  simp [agreeOnSupport]

private def auvFiber (π : Perm α) (A U V : Finset α) : Finset (Perm α) :=
  {σ : Perm α |
    movedOffSupport π σ = A ∧ fixedOnSupport π σ = U ∧ agreeOnSupport π σ = V}

private lemma disjoint_fixedOnSupport_agreeOnSupport (π σ : Perm α) :
    _root_.Disjoint (fixedOnSupport π σ) (agreeOnSupport π σ) := by
  refine Finset.disjoint_left.mpr fun x hxU hxV ↦ ?_
  rcases mem_fixedOnSupport.mp hxU with ⟨hxS, hσx⟩
  rcases mem_agreeOnSupport.mp hxV with ⟨_, hσπx⟩
  exact mem_support.mp hxS (hσπx.symm.trans hσx)

private lemma disjoint_fixedOnSupport_map_agreeOnSupport (π σ : Perm α) :
    _root_.Disjoint (fixedOnSupport π σ) ((agreeOnSupport π σ).map π.toEmbedding) := by
  refine Finset.disjoint_left.mpr fun x hxU hxmap ↦ ?_
  rcases mem_fixedOnSupport.mp hxU with ⟨hxS, hσx⟩
  rcases Finset.mem_map.mp hxmap with ⟨y, hyV, rfl⟩
  rcases mem_agreeOnSupport.mp hyV with ⟨_, hσy⟩
  have hxy : y = π y := σ.injective (hσy.trans hσx.symm)
  exact mem_support.mp (apply_mem_support.mp hxS) hxy.symm

private lemma hammingDist_eq_movedOffSupport_add (π σ τ : Perm α)
    (hτ : ∀ i ∉ π.support, τ i = i) :
    hammingDist ⇑τ ⇑σ =
      (movedOffSupport π σ).card + (π.support.card - ({i ∈ π.support | σ i = τ i}).card) := by
  rw [hammingDist_comm, hammingDist_split_compl π.support]
  have hcompl : ({i ∈ π.supportᶜ | σ i ≠ τ i} : Finset α) = movedOffSupport π σ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_compl, mem_movedOffSupport]
    exact and_congr_right fun hi ↦ by rw [hτ i hi]
  have hsdiff : ({i ∈ π.support | σ i ≠ τ i} : Finset α) =
      π.support \ {i ∈ π.support | σ i = τ i} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_sdiff]; grind
  rw [hcompl, hsdiff]; clear hτ hcompl hsdiff; finset_card

private lemma hammingDist_one_eq_movedOffSupport_add (π σ : Perm α) :
    hammingDist ⇑(1 : Perm α) ⇑σ =
      (movedOffSupport π σ).card + (π.support.card - (fixedOnSupport π σ).card) :=
  hammingDist_eq_movedOffSupport_add π σ 1 fun _ _ ↦ rfl

private lemma hammingDist_perm_eq_movedOffSupport_add (π σ : Perm α) :
    hammingDist ⇑π ⇑σ =
      (movedOffSupport π σ).card + (π.support.card - (agreeOnSupport π σ).card) :=
  hammingDist_eq_movedOffSupport_add π σ π fun _ hi ↦ not_not.mp (mt mem_support.mpr hi)

private lemma inv_mul_mem_auvFiber {π σ : Perm α} {A U V : Finset α}
    (hσ : σ ∈ auvFiber π A U V) :
    π⁻¹ * σ ∈ auvFiber π⁻¹ A V U := by
  simp only [auvFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
  rcases hσ with ⟨hA, hU, hV⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hA]; ext i
    simp only [mem_movedOffSupport, support_inv, mem_support, not_not, mul_apply]
    exact and_congr_right fun hi ↦ by rw [ne_eq, ne_eq, ← Equiv.apply_eq_iff_eq π]; simp [hi]
  · rw [← hV]; ext i
    simp only [mem_fixedOnSupport, mem_agreeOnSupport, support_inv, mul_apply]
    exact and_congr_right fun _ ↦ by rw [← Equiv.apply_eq_iff_eq π]; simp
  · rw [← hU]; ext i
    simp only [mem_agreeOnSupport, mem_fixedOnSupport, support_inv, mul_apply,
      EmbeddingLike.apply_eq_iff_eq]

private lemma card_auvFiber_symm (π : Perm α) (A U V : Finset α) :
    (auvFiber π A U V).card = (auvFiber π⁻¹ A V U).card := by
  refine Finset.card_bij (fun σ _ ↦ π⁻¹ * σ) (fun _ hσ ↦ inv_mul_mem_auvFiber hσ)
    (fun _ _ _ _ h ↦ mul_left_cancel h) fun τ hτ ↦ ?_
  refine ⟨π * τ, ?_, inv_mul_cancel_left π τ⟩
  simpa using inv_mul_mem_auvFiber hτ

private lemma exists_subset_residual_and_filter_card_ge {U V : Finset α} {π : Perm α}
    (hUS : U ⊆ π.support) (hVS : V ⊆ π.support) (hUV : _root_.Disjoint U V)
    (hUπV : _root_.Disjoint U (V.map π.toEmbedding)) :
    let W := π.support \ (U ∪ V)
    let R := π.support \ (U ∪ V.map π.toEmbedding)
    let w := π.support.card - U.card - V.card
    ∃ K_W ⊆ W ∩ R,
      K_W.card = w - V.card ∧
        w - U.card - 2 * V.card ≤ ({x ∈ K_W | π x ∈ K_W}).card := by
  intro W R w
  dsimp only [W, R, w]
  set W₀ := π.support \ (U ∪ V)
  set R₀ := π.support \ (U ∪ V.map π.toEmbedding)
  set w₀ := π.support.card - U.card - V.card
  by_cases hwv : w₀ ≤ V.card
  · refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · simp only [Finset.card_empty]
      omega
    · simp only [Finset.filter_empty, Finset.card_empty]
      omega
  · set c := (V ∩ V.map π.toEmbedding).card
    have hπV_sub : V.map π.toEmbedding ⊆ π.support := fun _ hy ↦ by
      rcases Finset.mem_map.mp hy with ⟨_, hx, rfl⟩; exact apply_mem_support.mpr (hVS hx)
    have hW_card : W₀.card = w₀ := card_sdiff_union_of_subset_disjoint hUS hVS hUV
    have hWR_eq : W₀ \ R₀ = (V.map π.toEmbedding) \ V := by
      ext x; simp only [W₀, R₀, Finset.mem_sdiff, Finset.mem_union]
      have h1 : x ∈ V.map π.toEmbedding → x ∈ π.support := fun h ↦ hπV_sub h
      have h2 : x ∈ V.map π.toEmbedding → x ∉ U := fun h ↦ Finset.disjoint_right.mp hUπV h
      grind
    have hWR_card : (W₀ \ R₀).card = V.card - c := by
      rw [hWR_eq, Finset.card_sdiff, Finset.card_map]
    have hc_le_v : c ≤ V.card := Finset.card_le_card Finset.inter_subset_left
    have hW_inter_R_card : (W₀ ∩ R₀).card = (w₀ - V.card) + c := by
      clear_value W₀ R₀ c
      clear hUS hVS hUV hUπV hπV_sub hWR_eq; finset_card
    obtain ⟨D, hD_sub, hD_card⟩ :=
      Finset.exists_subset_card_eq (n := c) (by rw [hW_inter_R_card]; omega)
    set K_W : Finset α := (W₀ ∩ R₀) \ D
    have hKW_card : K_W.card = w₀ - V.card := by
      rw [Finset.card_sdiff_of_subset hD_sub, hW_inter_R_card, hD_card]; omega
    set T₀ : Finset α := {x ∈ W₀ ∩ R₀ | π x ∈ W₀ ∩ R₀}
    set T_W : Finset α := {x ∈ K_W | π x ∈ K_W}
    have hW_sdiff_sub :
        W₀ \ T₀ ⊆
          (W₀ \ R₀) ∪ U.map π⁻¹.toEmbedding ∪ (V \ V.map π.toEmbedding).map π⁻¹.toEmbedding := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxW, hxnotT⟩
      by_cases hxR : x ∈ R₀
      · have hπnotWR : π x ∉ W₀ ∩ R₀ := fun hπWR ↦
          hxnotT (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxW, hxR⟩, hπWR⟩)
        have hxS : x ∈ π.support := Finset.sdiff_subset hxW
        have hπS : π x ∈ π.support := apply_mem_support.mpr hxS
        have hπnotmap : π x ∉ V.map π.toEmbedding := fun hmem ↦ by
          rcases Finset.mem_map.mp hmem with ⟨y, hyV, heq⟩
          exact (Finset.mem_sdiff.mp hxW).right (Finset.mem_union_right U (π.injective heq ▸ hyV))
        have hπUV : π x ∈ U ∪ V := by
          simp only [W₀, R₀, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hπnotWR ⊢
          grind
        rcases Finset.mem_union.mp hπUV with hπU | hπV
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_map.mpr ⟨π x, hπU, by simp⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_map.mpr ⟨π x, Finset.mem_sdiff.mpr ⟨hπV, hπnotmap⟩, by simp⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxW, hxR⟩))
    have hW_sdiff_le : (W₀ \ T₀).card ≤ (V.card - c) + U.card + (V.card - c) := by
      have hV_map : ((V \ V.map π.toEmbedding).map π⁻¹.toEmbedding).card = V.card - c := by
        rw [Finset.card_map, Finset.card_sdiff]
        rw [Finset.inter_comm]
      have hle := (Finset.card_le_card hW_sdiff_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      rw [hWR_card, Finset.card_map, hV_map] at hle; exact hle
    have hT0_sdiff_sub : T₀ \ T_W ⊆ D ∪ D.map π⁻¹.toEmbedding := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxT0, hxnotTW⟩
      rcases Finset.mem_filter.mp hxT0 with ⟨hxWR, hπWR⟩
      by_cases hxD : x ∈ D
      · exact Finset.mem_union_left _ hxD
      · have hπD : π x ∈ D := by
          by_contra hnotD
          exact hxnotTW (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hxWR, hxD⟩, Finset.mem_sdiff.mpr ⟨hπWR, hnotD⟩⟩)
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨π x, hπD, by simp⟩)
    have hT0_sdiff_le : (T₀ \ T_W).card ≤ c + c :=
      ((Finset.card_le_card hT0_sdiff_sub).trans (Finset.card_union_le _ _)).trans_eq
        (by rw [Finset.card_map, hD_card])
    have hTW_sub_T0 : T_W ⊆ T₀ := fun _ hx ↦
      Finset.mem_filter.mpr ⟨Finset.sdiff_subset (Finset.mem_filter.mp hx).left,
        Finset.sdiff_subset (Finset.mem_filter.mp hx).right⟩
    have hT0_sub_W : T₀ ⊆ W₀ := (Finset.filter_subset _ _).trans Finset.inter_subset_left
    refine ⟨K_W, Finset.sdiff_subset, hKW_card, ?_⟩
    change w₀ - U.card - 2 * V.card ≤ T_W.card
    have h1 := Finset.card_sdiff_add_card_eq_card hT0_sub_W
    have h2 := Finset.card_sdiff_add_card_eq_card hTW_sub_T0
    have h3 : V.card - c + c = V.card := Nat.sub_add_cancel hc_le_v
    exact Nat.sub_le_of_le_add (Nat.sub_le_of_le_add
      (by linarith only [hW_card, hW_sdiff_le, hT0_sdiff_le, h1, h2, h3]))

private lemma auvFiber_apply_mem_residual {π σ : Perm α} {A U V : Finset α}
    (hAF : A ⊆ π.supportᶜ) (hUS : U ⊆ π.support) (hVS : V ⊆ π.support)
    (hσ : σ ∈ auvFiber π A U V) {x : α} (hx : x ∈ (π.support \ (U ∪ V)) ∪ A) :
    σ x ∈ (π.support \ (U ∪ V.map π.toEmbedding)) ∪ A := by
  simp only [auvFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  rcases hσ with ⟨hA, hU, hV⟩
  by_contra hnotRA
  rw [Finset.mem_union, not_or] at hnotRA
  rcases hnotRA with ⟨hnotR, hnotA⟩
  by_cases hyS : σ x ∈ π.support
  · have hyUπV : σ x ∈ U ∪ V.map π.toEmbedding := by
      by_contra hnot
      exact hnotR (Finset.mem_sdiff.mpr ⟨hyS, hnot⟩)
    rcases Finset.mem_union.mp hyUπV with hyU | hymap
    · have hfix_y : σ (σ x) = σ x := (mem_fixedOnSupport.mp (hU.symm ▸ hyU)).2
      have hxU : x ∈ U := σ.injective hfix_y ▸ hyU
      rcases Finset.mem_union.mp hx with hxW | hxA
      · exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_left V hxU)
      · exact Finset.mem_compl.mp (hAF hxA) (hUS hxU)
    · rcases Finset.mem_map.mp hymap with ⟨z, hzV, hπz⟩
      have hσz : σ z = π z := (mem_agreeOnSupport.mp (hV.symm ▸ hzV)).2
      have hxV : x ∈ V := σ.injective (hσz.trans hπz).symm ▸ hzV
      rcases Finset.mem_union.mp hx with hxW | hxA
      · exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_right U hxV)
      · exact Finset.mem_compl.mp (hAF hxA) (hVS hxV)
  · have hy_fix : σ (σ x) = σ x := by
      by_contra hmov
      exact hnotA (hA ▸ mem_movedOffSupport.mpr ⟨hyS, hmov⟩)
    have hxy : x = σ x := (σ.injective hy_fix).symm
    rcases Finset.mem_union.mp hx with hxW | hxA
    · exact hyS (hxy ▸ Finset.sdiff_subset hxW)
    · exact hnotA (hxy ▸ hxA)

private lemma exists_injOn_auvFiber_residual (π : Perm α) {A U V : Finset α}
    (hAF : A ⊆ π.supportᶜ) (hUS : U ⊆ π.support) (hVS : V ⊆ π.support)
    (hUV : _root_.Disjoint U V) (hUπV : _root_.Disjoint U (V.map π.toEmbedding)) :
    let W := π.support \ (U ∪ V)
    let R := π.support \ (U ∪ V.map π.toEmbedding)
    ∃ φ : Perm α → Perm ↥(W ∪ A),
      Set.InjOn φ (auvFiber π A U V) ∧
        ∀ {σ : Perm α}, σ ∈ auvFiber π A U V →
          ∀ {z : ↥(W ∪ A)} {y : α}, y ∈ (W ∩ R) ∪ A → (φ σ z : α) = y → σ z.1 = y := by
  classical
  intro W R
  dsimp only [W, R]
  set S : Finset α := π.support
  set W₀ : Finset α := S \ (U ∪ V)
  set R₀ : Finset α := S \ (U ∪ V.map π.toEmbedding)
  have hW_card : W₀.card = S.card - U.card - V.card :=
    card_sdiff_union_of_subset_disjoint hUS hVS hUV
  have hπV_sub : V.map π.toEmbedding ⊆ S := fun _ hy ↦ by
    rcases Finset.mem_map.mp hy with ⟨_, hx, rfl⟩; exact apply_mem_support.mpr (hVS hx)
  have hR_card : R₀.card = S.card - U.card - V.card :=
    (card_sdiff_union_of_subset_disjoint hUS hπV_sub hUπV).trans (by rw [Finset.card_map])
  have hWA_disj : _root_.Disjoint W₀ A :=
    (_root_.disjoint_compl_right.mono_left Finset.sdiff_subset).mono_right hAF
  have hRW_card : (R₀ \ W₀).card = (W₀ \ R₀).card := by
    have h1 := Finset.card_sdiff_add_card_inter R₀ W₀
    have h2 := Finset.card_sdiff_add_card_inter W₀ R₀
    rw [Finset.inter_comm] at h1; linarith only [h1, h2, hW_card, hR_card]
  have hB_disj : _root_.Disjoint (R₀ \ W₀) (W₀ \ R₀) := _root_.disjoint_sdiff_sdiff
  let e₀ : ↥(R₀ \ W₀) ≃ ↥(W₀ \ R₀) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, hRW_card])
  let β : Perm α := swapSubsetsPerm hB_disj e₀
  have hβ_fix : ∀ y ∈ (W₀ ∩ R₀) ∪ A, β y = y := fun y hy ↦ by
    have hAS : y ∈ A → y ∉ S := fun hyA ↦ Finset.mem_compl.mp (hAF hyA)
    have hWS : y ∈ W₀ → y ∈ S := fun h ↦ Finset.sdiff_subset h
    have hRS : y ∈ R₀ → y ∈ S := fun h ↦ Finset.sdiff_subset h
    exact swapSubsetsPerm_apply_of_notMem hB_disj e₀
      (by simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hy ⊢; grind)
      (by simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hy ⊢; grind)
  let M := ↥(W₀ ∪ A)
  let φ : Perm α → Perm M := fun σ ↦
    if hσ : σ ∈ auvFiber π A U V then
      Equiv.ofBijective
        (fun z : M ↦ ⟨β (σ z.1), swapSubsetsPerm_mem_of_mem hWA_disj hB_disj e₀
          (auvFiber_apply_mem_residual hAF hUS hVS hσ z.2)⟩)
        (Finite.injective_iff_bijective.mp fun _ _ h ↦
          Subtype.ext (σ.injective (β.injective (congrArg Subtype.val h))))
    else 1
  have hφ_val : ∀ {σ : Perm α} (hσ : σ ∈ auvFiber π A U V) (z : M),
      (φ σ z : α) = β (σ z.1) := by
    intro σ hσ z
    simp only [φ, hσ, ↓reduceDIte, Equiv.ofBijective_apply]
  refine ⟨φ, ?_, fun {_} hσ {z y} hy heq ↦
    β.injective (((hφ_val hσ z).symm.trans heq).trans (hβ_fix y hy).symm)⟩
  intro σ₁ hσ₁ σ₂ hσ₂ hφeq
  rw [Finset.mem_coe] at hσ₁ hσ₂
  ext x
  by_cases hx : x ∈ W₀ ∪ A
  · have h := congrArg (fun τ : Perm M ↦ (τ ⟨x, hx⟩ : α)) hφeq
    rw [hφ_val hσ₁, hφ_val hσ₂] at h
    exact β.injective h
  · simp only [auvFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁ hσ₂
    rw [Finset.mem_union, not_or] at hx
    by_cases hxS : x ∈ S
    · have hxUV : x ∈ U ∪ V := by
        by_contra hnotUV
        exact hx.1 (Finset.mem_sdiff.mpr ⟨hxS, hnotUV⟩)
      rcases Finset.mem_union.mp hxUV with hxU | hxV
      · exact (mem_fixedOnSupport.mp (hσ₁.2.1.symm ▸ hxU)).2.trans
          (mem_fixedOnSupport.mp (hσ₂.2.1.symm ▸ hxU)).2.symm
      · exact (mem_agreeOnSupport.mp (hσ₁.2.2.symm ▸ hxV)).2.trans
          (mem_agreeOnSupport.mp (hσ₂.2.2.symm ▸ hxV)).2.symm
    · have h₁ : σ₁ x = x := by
        by_contra hne
        exact hx.2 (hσ₁.1 ▸ mem_movedOffSupport.mpr ⟨hxS, hne⟩)
      have h₂ : σ₂ x = x := by
        by_contra hne
        exact hx.2 (hσ₂.1 ▸ mem_movedOffSupport.mpr ⟨hxS, hne⟩)
      exact h₁.trans h₂.symm

private lemma card_auvFiber_le_oneSided (π : Perm α) {A U V : Finset α}
    (hAF : A ⊆ π.supportᶜ) (hUS : U ⊆ π.support) (hVS : V ⊆ π.support)
    (hUV : _root_.Disjoint U V) (hUπV : _root_.Disjoint U (V.map π.toEmbedding)) :
    let d := π.support.card
    let a := A.card
    let u := U.card
    let v := V.card
    let w := d - u - v
    (auvFiber π A U V).card ≤
      bonferroniPartialDerangements (w + a) (a + (w - v)) (w - u - 2 * v) := by
  classical
  intro d a u v w
  dsimp only [d, a, u, v, w]
  set S : Finset α := π.support
  set W : Finset α := S \ (U ∪ V)
  set R : Finset α := S \ (U ∪ V.map π.toEmbedding)
  set w₀ : ℕ := S.card - U.card - V.card
  have hW_card : W.card = w₀ := card_sdiff_union_of_subset_disjoint hUS hVS hUV
  have hWA_disj : _root_.Disjoint W A :=
    (_root_.disjoint_compl_right.mono_left Finset.sdiff_subset).mono_right hAF
  let M := ↥(W ∪ A)
  have hM_card : Fintype.card M = w₀ + A.card := by
    rw [Fintype.card_coe, Finset.card_union_of_disjoint hWA_disj, hW_card]
  obtain ⟨φ, hφ_inj, hφ_eq⟩ := exists_injOn_auvFiber_residual π hAF hUS hVS hUV hUπV
  obtain ⟨K_W, hKW_sub_WR, hKW_card, hTW_card_ge⟩ :=
    exists_subset_residual_and_filter_card_ge hUS hVS hUV hUπV
  have hKW_sub_W : K_W ⊆ W := hKW_sub_WR.trans Finset.inter_subset_left
  have hKWA_sub : K_W ∪ A ⊆ W ∪ A := Finset.union_subset_union_left hKW_sub_W
  let K : Finset M := (K_W ∪ A).subtype (· ∈ W ∪ A)
  have hK_card : K.card = A.card + (w₀ - V.card) := by
    rw [card_subtype_eq_of_subset hKWA_sub,
      Finset.card_union_of_disjoint (hWA_disj.mono_left hKW_sub_W), hKW_card, add_comm]
  let T_W : Finset α := {x ∈ K_W | π x ∈ K_W}
  have hTW_sub_KW : T_W ⊆ K_W := Finset.filter_subset _ _
  let T : Finset M := T_W.subtype (· ∈ W ∪ A)
  have hT_card : T.card = T_W.card :=
    card_subtype_eq_of_subset (hTW_sub_KW.trans (Finset.subset_union_left.trans hKWA_sub))
  have hTK : T ⊆ K := fun _ hz ↦
    Finset.mem_subtype.mpr (Finset.mem_union_left A (hTW_sub_KW (Finset.mem_subtype.mp hz)))
  let g : M → M := fun z ↦ if hz : π z.1 ∈ W ∪ A then ⟨π z.1, hz⟩ else z
  have hg_val : ∀ {z : M}, z ∈ T → (g z : α) = π z.1 := by
    intro z hz
    have hπWA : π z.1 ∈ W ∪ A :=
      hKWA_sub (Finset.mem_union_left A (Finset.mem_filter.mp (Finset.mem_subtype.mp hz)).2)
    simp only [g, hπWA, ↓reduceDIte]
  have hgK : ∀ z ∈ T, g z ∈ K := by
    intro z hz
    rw [Finset.mem_subtype, hg_val hz]
    exact Finset.mem_union_left A (Finset.mem_filter.mp (Finset.mem_subtype.mp hz)).2
  have hgne : ∀ z ∈ T, g z ≠ z := by
    intro z hz heq
    have hval := (hg_val hz).symm.trans (congrArg Subtype.val heq)
    exact mem_support.mp
      (Finset.sdiff_subset (hKW_sub_W (hTW_sub_KW (Finset.mem_subtype.mp hz)))) hval
  have hginj : Set.InjOn g T := by
    intro z₁ hz₁ z₂ hz₂ heq
    rw [Finset.mem_coe] at hz₁ hz₂
    exact Subtype.ext (π.injective
      ((hg_val hz₁).symm.trans ((congrArg Subtype.val heq).trans (hg_val hz₂))))
  have hmaps : Set.MapsTo φ (auvFiber π A U V)
      ({τ ∈ partialDerangements K | ∀ z ∈ T, τ z ≠ g z} : Finset (Perm M)) := by
    intro σ hσ
    rw [Finset.mem_coe] at hσ ⊢
    have hσ' := hσ
    simp only [auvFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
    rcases hσ' with ⟨hA, hU, hV⟩
    refine Finset.mem_filter.mpr ⟨mem_partialDerangements.mpr fun z hz heq ↦ ?_,
      fun z hz heq ↦ ?_⟩
    · have hzKWA : z.1 ∈ K_W ∪ A := Finset.mem_subtype.mp hz
      have hσz : σ z.1 = z.1 :=
        hφ_eq hσ ((Finset.union_subset_union_left hKW_sub_WR) hzKWA) (congrArg Subtype.val heq)
      rcases Finset.mem_union.mp hzKWA with hzKW | hzA
      · have hzW : z.1 ∈ W := hKW_sub_W hzKW
        have hzU : z.1 ∈ U := hU ▸ mem_fixedOnSupport.mpr ⟨Finset.sdiff_subset hzW, hσz⟩
        exact (Finset.mem_sdiff.mp hzW).2 (Finset.mem_union_left V hzU)
      · exact (mem_movedOffSupport.mp ((Finset.ext_iff.mp hA.symm z.1).mp hzA)).2 hσz
    · rcases Finset.mem_filter.mp (Finset.mem_subtype.mp hz) with ⟨hzKW, hπKW⟩
      have hσz : σ z.1 = π z.1 :=
        hφ_eq hσ (Finset.mem_union_left A (hKW_sub_WR hπKW))
          ((congrArg Subtype.val heq).trans (hg_val hz))
      have hzW : z.1 ∈ W := hKW_sub_W hzKW
      have hzV : z.1 ∈ V := hV ▸ mem_agreeOnSupport.mpr ⟨Finset.sdiff_subset hzW, hσz⟩
      exact (Finset.mem_sdiff.mp hzW).2 (Finset.mem_union_right U hzV)
  calc
    (auvFiber π A U V).card
        = ((auvFiber π A U V).image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
    _ ≤ ({τ ∈ partialDerangements K | ∀ z ∈ T, τ z ≠ g z}).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ ≤ bonferroniPartialDerangements (Fintype.card M) K.card (w₀ - U.card - 2 * V.card) :=
        card_filter_forall_apply_ne_le_bonferroniPartialDerangements
          hTK hgK hgne hginj (hTW_card_ge.trans_eq hT_card.symm)
    _ = bonferroniPartialDerangements (w₀ + A.card) (A.card + (w₀ - V.card))
          (w₀ - U.card - 2 * V.card) := by
        rw [hM_card, hK_card]

private lemma card_auvFiber_le (π : Perm α) {A U V : Finset α}
    (hAF : A ⊆ π.supportᶜ) (hUS : U ⊆ π.support) (hVS : V ⊆ π.support)
    (hUV : _root_.Disjoint U V) (hUπV : _root_.Disjoint U (V.map π.toEmbedding)) :
    let d := π.support.card
    let a := A.card
    let u := U.card
    let v := V.card
    let w := d - u - v
    let u₀ := max u v
    let v₀ := min u v
    (auvFiber π A U V).card ≤
      bonferroniPartialDerangements (w + a) (a + (w - v₀)) (w - u₀ - 2 * v₀) := by
  intro d a u v w u₀ v₀
  dsimp only [d, a, u, v, w, u₀, v₀]
  by_cases hvu : V.card ≤ U.card
  · rw [max_eq_left hvu, min_eq_right hvu]
    exact card_auvFiber_le_oneSided π hAF hUS hVS hUV hUπV
  · have huv : U.card ≤ V.card := le_of_not_ge hvu
    have hVπinvU : _root_.Disjoint V (U.map π⁻¹.toEmbedding) := by
      refine Finset.disjoint_left.mpr fun y hyV hymap ↦ ?_
      rcases Finset.mem_map.mp hymap with ⟨x, hxU, heq⟩
      exact Finset.disjoint_left.mp hUπV hxU
        (Finset.mem_map.mpr ⟨y, hyV, by simpa using (congrArg (⇑π) heq).symm⟩)
    have hAF' : A ⊆ π⁻¹.supportᶜ := by rwa [support_inv]
    have hVS' : V ⊆ π⁻¹.support := by rwa [support_inv]
    have hUS' : U ⊆ π⁻¹.support := by rwa [support_inv]
    have hle := card_auvFiber_le_oneSided π⁻¹ hAF' hVS' hUS' hUV.symm hVπinvU
    dsimp only at hle
    have hw_eq : π⁻¹.support.card - V.card - U.card = π.support.card - U.card - V.card := by
      rw [support_inv]
      omega
    rw [card_auvFiber_symm, max_eq_right huv, min_eq_left huv, ← hw_eq]
    exact hle

private def validUV (π : Perm α) (u v : ℕ) : Finset (Finset α × Finset α) :=
  (π.support.powersetCard u ×ˢ π.support.powersetCard v).filter fun p ↦
    _root_.Disjoint p.1 p.2 ∧ _root_.Disjoint p.1 (p.2.map π.toEmbedding)

private lemma card_validUV_le_uvBound (π : Perm α) (u v : ℕ) :
    (validUV π u v).card ≤ uvBound π.support.card u v := by
  let S := π.support
  let πS : Perm ↥S := π.subtypePerm fun _ ↦ apply_mem_support
  have hπS_ne : ∀ z : ↥S, πS z ≠ z := fun z hz ↦
    mem_support.mp z.2 (congrArg Subtype.val hz)
  let lift : Finset α × Finset α → Finset ↥S × Finset ↥S :=
    fun p ↦ (p.1.subtype (· ∈ S), p.2.subtype (· ∈ S))
  have hsub_inj : ∀ {X₁ X₂ : Finset α}, X₁ ⊆ S → X₂ ⊆ S →
      X₁.subtype (· ∈ S) = X₂.subtype (· ∈ S) → X₁ = X₂ := fun h₁ h₂ heq ↦ by
    rw [← subtype_map_eq h₁, heq, subtype_map_eq h₂]
  have hinj : Set.InjOn lift (validUV π u v) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, validUV, Finset.mem_filter, Finset.mem_product,
      Finset.mem_powersetCard, Finset.mem_powersetCard] at hp₁ hp₂
    rcases Prod.mk.inj heq with ⟨h₁, h₂⟩
    exact Prod.ext (hsub_inj hp₁.1.1.1 hp₂.1.1.1 h₁) (hsub_inj hp₁.1.2.1 hp₂.1.2.1 h₂)
  have hmaps : Set.MapsTo lift (validUV π u v) (shiftAvoidingPairs πS u v) := by
    intro p hp
    rw [Finset.mem_coe] at hp ⊢
    rw [validUV, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨⟨hUS, hu⟩, ⟨hVS, hv⟩⟩, hUV, hUπV⟩
    refine mem_shiftAvoidingPairs.mpr
      ⟨(card_subtype_eq_of_subset hUS).trans hu, (card_subtype_eq_of_subset hVS).trans hv,
        Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
          Finset.disjoint_left.mp hUV (Finset.mem_subtype.mp hz₁) (Finset.mem_subtype.mp hz₂),
        Finset.disjoint_left.mpr fun z hz₁ hzmap ↦ ?_⟩
    rcases Finset.mem_map.mp hzmap with ⟨w, hw, heq⟩
    exact Finset.disjoint_left.mp hUπV (Finset.mem_subtype.mp hz₁)
      (Finset.mem_map.mpr ⟨w.1, Finset.mem_subtype.mp hw, congrArg Subtype.val heq⟩)
  calc
    (validUV π u v).card = ((validUV π u v).image lift).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (shiftAvoidingPairs πS u v).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ ≤ uvBound (Fintype.card ↥S) u v := card_shiftAvoidingPairs_le_uvBound hπS_ne u v
    _ = uvBound π.support.card u v := by rw [Fintype.card_coe]

private def auvSlice (π : Perm α) (a u v : ℕ) : Finset (Perm α) :=
  {σ : Perm α |
    (movedOffSupport π σ).card = a ∧ (fixedOnSupport π σ).card = u ∧
      (agreeOnSupport π σ).card = v}

private lemma card_auvSlice_le (π : Perm α) (a u v : ℕ) :
    (auvSlice π a u v).card ≤
      (Fintype.card α - π.support.card).choose a * auvTermBound π.support.card a u v := by
  let S := π.support
  let F := Sᶜ
  let idxSet : Finset (Finset α × (Finset α × Finset α)) := F.powersetCard a ×ˢ validUV π u v
  let proj : Perm α → Finset α × (Finset α × Finset α) :=
    fun σ ↦ (movedOffSupport π σ, (fixedOnSupport π σ, agreeOnSupport π σ))
  have hmaps : Set.MapsTo proj (auvSlice π a u v) idxSet := by
    intro σ hσ
    rw [Finset.mem_coe] at hσ ⊢
    simp only [auvSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rcases hσ with ⟨ha, hu, hv⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ha⟩, ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hu⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hv⟩⟩,
      disjoint_fixedOnSupport_agreeOnSupport π σ,
      disjoint_fixedOnSupport_map_agreeOnSupport π σ⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  let d := S.card
  let w := d - u - v
  let B := bonferroniPartialDerangements (w + a) (a + (w - min u v)) (w - max u v - 2 * min u v)
  have hfib_le : ∀ q ∈ idxSet, ({σ ∈ auvSlice π a u v | proj σ = q}).card ≤ B := by
    intro ⟨A, U, V⟩ hq
    rw [Finset.mem_product, Finset.mem_powersetCard, validUV, Finset.mem_filter,
      Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hq
    rcases hq with ⟨⟨hAF, hAcard⟩, ⟨⟨hUS, hUcard⟩, ⟨hVS, hVcard⟩⟩, hUV, hUπV⟩
    have hsub_fib : ({σ ∈ auvSlice π a u v | proj σ = (A, U, V)} : Finset (Perm α)) ⊆
        auvFiber π A U V := fun σ hσ ↦ by
      simp only [proj, auvFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.mk.injEq] at hσ ⊢
      exact hσ.right
    refine (Finset.card_le_card hsub_fib).trans ?_
    have hle := card_auvFiber_le π hAF hUS hVS hUV hUπV
    simpa only [hAcard, hUcard, hVcard] using hle
  have hF_card : F.card = Fintype.card α - d := Finset.card_compl S
  calc
    (∑ q ∈ idxSet, ({σ ∈ auvSlice π a u v | proj σ = q}).card)
        ≤ idxSet.card * B := by
          simpa using Finset.sum_le_card_nsmul idxSet _ B hfib_le
    _ = (F.powersetCard a).card * (validUV π u v).card * B := by
          rw [Finset.card_product]
    _ ≤ (Fintype.card α - d).choose a * uvBound d u v * B := by
          rw [Finset.card_powersetCard, hF_card]
          exact Nat.mul_le_mul_right B
            (Nat.mul_le_mul_left _ (card_validUV_le_uvBound π u v))
    _ = (Fintype.card α - d).choose a * auvTermBound d a u v := by
          rw [mul_assoc, auvTermBound_def]

end FiberHelpers

private lemma card_le_sum_auvTermBound {n : ℕ} (π : Perm (Fin n)) (X : Finset (Perm (Fin n)))
    (uRange : ℕ → Finset ℕ) (vRange : ℕ → ℕ → Finset ℕ)
    (hmem : ∀ σ ∈ X,
      let a := (movedOffSupport π σ).card
      let u := (fixedOnSupport π σ).card
      let v := (agreeOnSupport π σ).card
      a ∈ Finset.range (n - π.support.card + 1) ∧ u ∈ uRange a ∧ v ∈ vRange a u) :
    X.card ≤
      ∑ a ∈ Finset.range (n - π.support.card + 1), (n - π.support.card).choose a *
        ∑ u ∈ uRange a, ∑ v ∈ vRange a u, auvTermBound π.support.card a u v := by
  set d := π.support.card
  have hsub :
      X ⊆ (Finset.range (n - d + 1)).biUnion fun a ↦
        (uRange a).biUnion fun u ↦ (vRange a u).biUnion fun v ↦ auvSlice π a u v := by
    intro σ hσ
    rcases hmem σ hσ with ⟨ha, hu, hv⟩
    exact Finset.mem_biUnion.mpr ⟨_, ha, Finset.mem_biUnion.mpr
      ⟨_, hu, Finset.mem_biUnion.mpr ⟨_, hv,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, rfl⟩⟩⟩⟩
  calc
    X.card ≤ ((Finset.range (n - d + 1)).biUnion fun a ↦
        (uRange a).biUnion fun u ↦ (vRange a u).biUnion fun v ↦ auvSlice π a u v).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ a ∈ Finset.range (n - d + 1),
          ((uRange a).biUnion fun u ↦ (vRange a u).biUnion fun v ↦ auvSlice π a u v).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ a ∈ Finset.range (n - d + 1), ∑ u ∈ uRange a,
          ((vRange a u).biUnion fun v ↦ auvSlice π a u v).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
    _ ≤ ∑ a ∈ Finset.range (n - d + 1), ∑ u ∈ uRange a, ∑ v ∈ vRange a u,
          (auvSlice π a u v).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
    _ ≤ ∑ a ∈ Finset.range (n - d + 1), ∑ u ∈ uRange a, ∑ v ∈ vRange a u,
          (n - d).choose a * auvTermBound d a u v := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun u _ ↦
          Finset.sum_le_sum fun v _ ↦ ?_
        simpa [Fintype.card_fin] using card_auvSlice_le π a u v
    _ = ∑ a ∈ Finset.range (n - d + 1), (n - d).choose a *
          ∑ u ∈ uRange a, ∑ v ∈ vRange a u, auvTermBound d a u v := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]

private lemma card_movedOffSupport_le_and_sum_le {n : ℕ} (π σ : Perm (Fin n)) :
    (movedOffSupport π σ).card ≤ n - π.support.card ∧
      (fixedOnSupport π σ).card + (agreeOnSupport π σ).card ≤ π.support.card := by
  have hdisj := disjoint_fixedOnSupport_agreeOnSupport π σ
  refine ⟨by finset_card [movedOffSupport], by finset_card [fixedOnSupport, agreeOnSupport]⟩

/-- Direct $(A, U, V)$ partition upper bound: for every radius `r` and every permutation
`π : Perm (Fin n)`, `(permHammingBall r π ∩ permHammingBall r 1).card` is at most
`directInterBound n π.support.card r`. -/
theorem card_inter_permHammingBall_le_directInterBound {n : ℕ} (r : ℕ) (π : Perm (Fin n)) :
    (permHammingBall r π ∩ permHammingBall r 1).card ≤
      directInterBound n π.support.card r := by
  rw [directInterBound_def]
  refine card_le_sum_auvTermBound π _ _ _ fun σ hσ ↦ ?_
  rcases Finset.mem_inter.mp hσ with ⟨hπ, h1⟩
  rw [mem_permHammingBall, hammingDist_perm_eq_movedOffSupport_add π σ] at hπ
  rw [mem_permHammingBall, hammingDist_one_eq_movedOffSupport_add π σ] at h1
  rcases card_movedOffSupport_le_and_sum_le π σ with ⟨ha_le, huv_le⟩
  refine ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- Complementary $(A, U, V)$ partition upper bound: for every radius `r` and every permutation
`π : Perm (Fin n)`,
`((Finset.univ \ permHammingBall r π) ∩ (Finset.univ \ permHammingBall r 1)).card` is at most
`complExcessBound n π.support.card r`. -/
theorem card_inter_compl_permHammingBall_le_complExcessBound {n : ℕ} (r : ℕ)
    (π : Perm (Fin n)) :
    ((Finset.univ \ permHammingBall r π) ∩ (Finset.univ \ permHammingBall r 1)).card ≤
      complExcessBound n π.support.card r := by
  rw [complExcessBound_def]
  refine card_le_sum_auvTermBound π _ _ _ fun σ hσ ↦ ?_
  rcases Finset.mem_inter.mp hσ with ⟨hπ, h1⟩
  rw [Finset.mem_sdiff, mem_permHammingBall, hammingDist_perm_eq_movedOffSupport_add π σ] at hπ
  rw [Finset.mem_sdiff, mem_permHammingBall, hammingDist_one_eq_movedOffSupport_add π σ] at h1
  rcases card_movedOffSupport_le_and_sum_le π σ with ⟨ha_le, huv_le⟩
  refine ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega),
    Finset.mem_range.mpr (by omega)⟩

/-- Combining the complementary ball identity with `complExcessBound` bounds
`(permHammingBall r π ∩ permHammingBall r 1).card + 2 * ballComplCard n r` above by
`n! + complExcessBound n π.support.card r`. -/
theorem card_inter_permHammingBall_add_two_mul_ballComplCard_le {n : ℕ} (r : ℕ)
    (π : Perm (Fin n)) :
    (permHammingBall r π ∩ permHammingBall r 1).card + 2 * ballComplCard n r ≤
      n.factorial + complExcessBound n π.support.card r := by
  rw [card_inter_permHammingBall_add_two_mul_ballComplCard]
  exact Nat.add_le_add_left (card_inter_compl_permHammingBall_le_complExcessBound r π) _

/-- For all `n, d, r : ℕ`, the distance-`d` maximum ball intersection `ballInterMaxAtDist n d r`
is bounded above by `directInterBound n d r`. -/
theorem ballInterMaxAtDist_le_directInterBound (n d r : ℕ) :
    ballInterMaxAtDist n d r ≤ directInterBound n d r := by
  rw [ballInterMaxAtDist_eq_sup_support_card]
  refine Finset.sup_le fun π hπ ↦ ?_
  rw [Finset.mem_filter] at hπ
  rw [card_factorizationPairs_eq_card_inter_permHammingBall, ← hπ.2]
  exact card_inter_permHammingBall_le_directInterBound r π

/-- Whenever `Perm (Fin n)` contains a permutation moving `d` points,
`ballInterMaxAtDist n d r + 2 * ballComplCard n r` is bounded above by
`n! + complExcessBound n d r`. -/
theorem ballInterMaxAtDist_add_two_mul_ballComplCard_le {n d : ℕ} (r : ℕ)
    (h : ∃ π : Perm (Fin n), π.support.card = d) :
    ballInterMaxAtDist n d r + 2 * ballComplCard n r ≤
      n.factorial + complExcessBound n d r := by
  rcases h with ⟨π₀, hπ₀⟩
  let S : Finset (Perm (Fin n)) := {σ : Perm (Fin n) | σ.support.card = d}
  have hS_ne : S.Nonempty := ⟨π₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ₀⟩⟩
  obtain ⟨π, hπ_mem, hmax⟩ := Finset.exists_max_image S
    (fun σ ↦ (factorizationPairs r σ).card) hS_ne
  have hπ_supp : π.support.card = d := (Finset.mem_filter.mp hπ_mem).2
  have hmax_eq : ballInterMaxAtDist n d r = (permHammingBall r π ∩ permHammingBall r 1).card := by
    rw [ballInterMaxAtDist_eq_sup_support_card,
      ← card_factorizationPairs_eq_card_inter_permHammingBall]
    exact le_antisymm (Finset.sup_le fun σ hσ ↦ hmax σ hσ)
      (Finset.le_sup (f := fun σ ↦ (factorizationPairs r σ).card) hπ_mem)
  rw [hmax_eq, ← hπ_supp]
  exact card_inter_permHammingBall_add_two_mul_ballComplCard_le r π

end AuvBounds

end PaperLib.InformationTheory.Coding
