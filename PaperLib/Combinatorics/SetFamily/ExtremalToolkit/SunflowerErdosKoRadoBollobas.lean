module

public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Set Theory Toolkit: Sunflowers, Erdős–Ko–Rado, and Bollobás Set-Pairs

This module develops three foundational theorems in extremal set theory on canonical `Mathlib`
`Finset` carriers under standard Lean axioms:

1. **Erdős–Rado Sunflower Lemma**: every family `ℱ` of finite sets of cardinality at most `k` with
   `k! * (r - 1)^k < #ℱ` contains an `r`-petal sunflower `IsSunflowerWithCore 𝒮 K`, together with
   the explicit `(r - 1)^k` disjoint-blocks transversal lower-bound witness.
2. **Erdős–Ko–Rado Theorem via Katona's Circle Method**: for `1 ≤ t ≤ k` and `2 * k < n + t`,
   any `t`-intersecting `k`-uniform family on an `n`-element ground set satisfies
   `#ℱ * k ≤ (k - t + 1) * (n - 1).choose (k - 1)`; specializing to `t = 1` yields the sharp
   Erdős–Ko–Rado bound `#ℱ ≤ (n - 1).choose (k - 1)`, together with star attainment and the
   non-uniform `≤ k` intersecting bound.
3. **Bollobás Set-Pairs Inequality and Tuza's Skew Set-Pairs Inequality**: every cross-separated
   system `(A, B)` satisfies `∑ i, ((#(A i) + #(B i)).choose #(A i))⁻¹ ≤ 1` (proved by random
   permutation ordering), yielding the uniform bound `Fintype.card ι ≤ (a + b).choose a` with
   complementary-subset attainment; every ordered skew-separated system satisfies Tuza's weighted
   inequality `∑ i, p ^ #(A i) * (1 - p) ^ #(B i) ≤ 1` for all `p ∈ [0, 1]`.

## Main declarations

- `Finset.ExtremalSetToolkit.IsSunflowerWithCore`: predicate for a sunflower with prescribed core.
- `Finset.ExtremalSetToolkit.erdos_rado_sunflower_exists`: the Erdős–Rado Sunflower Lemma.
- `Finset.ExtremalSetToolkit.sunflower_kernel_lowerBound_witness`: the `(r - 1)^k` lower-bound
  transversal family avoiding `r`-petal sunflowers.
- `Finset.ExtremalSetToolkit.erdos_ko_rado_card_le`: the Erdős–Ko–Rado Theorem via Katona's
  circle method.
- `Finset.ExtremalSetToolkit.erdos_ko_rado_star_attains`: star family attainment for Erdős–Ko–Rado.
- `Finset.ExtremalSetToolkit.IsCrossSeparatedPairs`: symmetric Bollobás cross-separated pairs.
- `Finset.ExtremalSetToolkit.IsSkewSeparatedPairs`: ordered skew-separated pairs.
- `Finset.ExtremalSetToolkit.bollobas_setPairs_sum_inv_choose_le_one`: Bollobás's Set-Pairs
  Inequality.
- `Finset.ExtremalSetToolkit.bollobas_uniform_card_le_choose`: uniform Bollobás bound.
- `Finset.ExtremalSetToolkit.tuza_skew_setPairs_sum_pow_le_one`: Tuza's weighted skew inequality.
-/

public section

namespace Finset.ExtremalSetToolkit

/-! ### Section 1: Sunflowers and the Erdős–Rado Sunflower Lemma -/

/-- A finite family `𝒮` of finite sets is a *sunflower* (or `Δ`-system) with core `K` if every
pair of distinct members `A, B ∈ 𝒮` satisfies `A ∩ B = K`. -/
def IsSunflowerWithCore {α : Type*} [DecidableEq α]
    (𝒮 : Finset (Finset α)) (K : Finset α) : Prop :=
  ∀ ⦃A⦄, A ∈ 𝒮 → ∀ ⦃B⦄, B ∈ 𝒮 → A ≠ B → A ∩ B = K

/-- Definitional unfolding of `IsSunflowerWithCore`. -/
theorem isSunflowerWithCore_def {α : Type*} [DecidableEq α]
    (𝒮 : Finset (Finset α)) (K : Finset α) :
    IsSunflowerWithCore 𝒮 K = ∀ ⦃A⦄, A ∈ 𝒮 → ∀ ⦃B⦄, B ∈ 𝒮 → A ≠ B → A ∩ B = K := by
  rfl

@[simp]
theorem isSunflowerWithCore_empty {α : Type*} [DecidableEq α] (K : Finset α) :
    IsSunflowerWithCore (∅ : Finset (Finset α)) K := by
  intro A hA
  exact absurd hA (Finset.notMem_empty A)

@[simp]
theorem isSunflowerWithCore_singleton {α : Type*} [DecidableEq α] (A K : Finset α) :
    IsSunflowerWithCore ({A} : Finset (Finset α)) K := by
  intro X hX Y hY hXY
  rw [Finset.mem_singleton] at hX hY
  exact absurd (hX.trans hY.symm) hXY

/-- Any subfamily of a sunflower with core `K` is again a sunflower with core `K`. -/
theorem IsSunflowerWithCore.subset {α : Type*} [DecidableEq α]
    {𝒮 𝒯 : Finset (Finset α)} {K : Finset α}
    (hsub : 𝒯 ⊆ 𝒮) (h𝒮 : IsSunflowerWithCore 𝒮 K) :
    IsSunflowerWithCore 𝒯 K :=
  fun _ hA _ hB hne ↦ h𝒮 (hsub hA) (hsub hB) hne

/-- If a sunflower has at least two petals, then its core is contained in every petal. -/
theorem IsSunflowerWithCore.core_subset_of_two_le {α : Type*} [DecidableEq α]
    {𝒮 : Finset (Finset α)} {K : Finset α}
    (h𝒮 : IsSunflowerWithCore 𝒮 K) (h2 : 2 ≤ #𝒮) {A : Finset α} (hA : A ∈ 𝒮) :
    K ⊆ A := by
  have hne : (𝒮.erase A).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hA]
    omega
  obtain ⟨B, hB⟩ := hne
  rw [← h𝒮 hA (Finset.mem_of_mem_erase hB) (Finset.ne_of_mem_erase hB).symm]
  exact Finset.inter_subset_left

/-- The petals `A \ K` of a sunflower with core `K` are pairwise disjoint. -/
theorem IsSunflowerWithCore.pairwiseDisjoint_sdiff {α : Type*} [DecidableEq α]
    {𝒮 : Finset (Finset α)} {K : Finset α}
    (h𝒮 : IsSunflowerWithCore 𝒮 K) :
    (𝒮 : Set (Finset α)).PairwiseDisjoint (fun A ↦ A \ K) := by
  intro A hA B hB hAB
  rw [Function.onFun, Finset.disjoint_left]
  intro x hxA hxB
  rw [Finset.mem_sdiff] at hxA hxB
  have hxK : x ∈ K := by
    rw [← h𝒮 hA hB hAB]
    exact Finset.mem_inter.mpr ⟨hxA.1, hxB.1⟩
  exact hxA.2 hxK

/-- Inserting an element `x` into every member of a sunflower with core `K` yields a sunflower
with core `insert x K`. -/
theorem IsSunflowerWithCore.image_insert {α : Type*} [DecidableEq α]
    {𝒮 : Finset (Finset α)} {K : Finset α} {x : α}
    (h𝒮 : IsSunflowerWithCore 𝒮 K) :
    IsSunflowerWithCore (𝒮.image (insert x)) (insert x K) := by
  intro A hA B hB hAB
  rw [Finset.mem_image] at hA hB
  obtain ⟨A', hA', rfl⟩ := hA
  obtain ⟨B', hB', rfl⟩ := hB
  have hne : A' ≠ B' := fun h ↦ hAB (by rw [h])
  rw [← Finset.insert_inter_distrib, h𝒮 hA' hB' hne]

/-- Every finite family contains an inclusion-maximal pairwise disjoint subfamily. -/
private lemma exists_maximal_pairwiseDisjoint {α : Type*} (ℱ : Finset (Finset α)) :
    ∃ ℳ ⊆ ℱ, (ℳ : Set (Finset α)).Pairwise Disjoint ∧
      ∀ A ∈ ℱ, A ∉ ℳ → ∃ M ∈ ℳ, ¬ Disjoint A M := by
  classical
  let P : Finset (Finset (Finset α)) :=
    ℱ.powerset.filter (fun ℳ ↦ (ℳ : Set (Finset α)).Pairwise Disjoint)
  have hPne : P.Nonempty := ⟨∅, by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset ℱ, by simp⟩⟩
  obtain ⟨ℳ, hℳP, hmax⟩ := Finset.exists_max_image P Finset.card hPne
  rw [Finset.mem_filter, Finset.mem_powerset] at hℳP
  refine ⟨ℳ, hℳP.1, hℳP.2, ?_⟩
  intro A hA hAℳ
  by_contra hdisj
  push Not at hdisj
  have hmem : insert A ℳ ∈ P := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset_iff.mpr ⟨hA, hℳP.1⟩, ?_⟩
    rw [Finset.coe_insert]
    exact hℳP.2.insert (fun M hM _ ↦ ⟨hdisj M hM, (hdisj M hM).symm⟩)
  have hle := hmax (insert A ℳ) hmem
  rw [Finset.card_insert_of_notMem hAℳ] at hle
  omega

/-- If `ℳ` is a pairwise disjoint family of sets, then `IsSunflowerWithCore ℳ ∅`. -/
private lemma isSunflowerWithCore_empty_of_pairwiseDisjoint {α : Type*} [DecidableEq α]
    {ℳ : Finset (Finset α)} (hℳ : (ℳ : Set (Finset α)).Pairwise Disjoint) :
    IsSunflowerWithCore ℳ ∅ := by
  intro A hA B hB hAB
  exact Finset.disjoint_iff_inter_eq_empty.mp (hℳ hA hB hAB)

/-- **Erdős–Rado Sunflower Lemma**: every finite family `ℱ` of finite sets of size at most `k`
with `k! * (r - 1)^k < #ℱ` contains an `r`-petal sunflower `𝒮 ⊆ ℱ` with some core `K`. -/
theorem erdos_rado_sunflower_exists {α : Type*} [DecidableEq α]
    {k r : ℕ} {ℱ : Finset (Finset α)}
    (hcard : ∀ A ∈ ℱ, #A ≤ k) (hgt : k.factorial * (r - 1) ^ k < #ℱ) :
    ∃ 𝒮 ⊆ ℱ, ∃ K : Finset α, #𝒮 = r ∧ IsSunflowerWithCore 𝒮 K := by
  induction k generalizing ℱ with
  | zero =>
    have hsub : ℱ ⊆ {∅} := by
      intro A hA
      rw [Finset.mem_singleton, ← Finset.card_eq_zero]
      exact Nat.eq_zero_of_le_zero (hcard A hA)
    have hle : #ℱ ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    simp only [Nat.factorial_zero, pow_zero, mul_one] at hgt
    omega
  | succ k ih =>
    by_cases hr0 : r = 0
    · subst hr0
      exact ⟨∅, Finset.empty_subset ℱ, ∅, rfl, isSunflowerWithCore_empty ∅⟩
    by_cases hr1 : r = 1
    · subst hr1
      obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < #ℱ)
      exact ⟨{A}, Finset.singleton_subset_iff.mpr hA, ∅, Finset.card_singleton A,
        isSunflowerWithCore_singleton A ∅⟩
    have hr2 : 2 ≤ r := by omega
    obtain ⟨ℳ, hℳℱ, hℳdisj, hℳmax⟩ := exists_maximal_pairwiseDisjoint ℱ
    by_cases hℳr : r ≤ #ℳ
    · obtain ⟨𝒮, h𝒮ℳ, h𝒮card⟩ := Finset.exists_subset_card_eq hℳr
      exact ⟨𝒮, h𝒮ℳ.trans hℳℱ, ∅, h𝒮card,
        (isSunflowerWithCore_empty_of_pairwiseDisjoint hℳdisj).subset h𝒮ℳ⟩
    · have hℳlt : #ℳ ≤ r - 1 := by omega
      let U : Finset α := ℳ.biUnion id
      let ℱ' : Finset (Finset α) := ℱ.erase ∅
      have hhit : ∀ A ∈ ℱ', ∃ x ∈ U, x ∈ A := by
        intro A hA
        have hAℱ : A ∈ ℱ := Finset.mem_of_mem_erase hA
        have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hA)
        by_cases hAℳ : A ∈ ℳ
        · obtain ⟨x, hx⟩ := hAne
          exact ⟨x, Finset.mem_biUnion.mpr ⟨A, hAℳ, hx⟩, hx⟩
        · obtain ⟨M, hM, hnd⟩ := hℳmax A hAℱ hAℳ
          obtain ⟨x, hxA, hxM⟩ := Finset.not_disjoint_iff.mp hnd
          exact ⟨x, Finset.mem_biUnion.mpr ⟨M, hM, hxM⟩, hxA⟩
      have hU_card : #U ≤ (if ∅ ∈ ℱ then r - 2 else r - 1) * (k + 1) := by
        have hℳe : U = (ℳ.erase ∅).biUnion id := by
          ext x
          simp only [U, Finset.mem_biUnion, id_eq, Finset.mem_erase]
          exact ⟨fun ⟨M, hM, hx⟩ ↦ ⟨M, ⟨Finset.ne_empty_of_mem hx, hM⟩, hx⟩,
            fun ⟨M, ⟨_, hM⟩, hx⟩ ↦ ⟨M, hM, hx⟩⟩
        rw [hℳe]
        have hle1 : ∑ M ∈ ℳ.erase ∅, #M ≤ #(ℳ.erase ∅) * (k + 1) := by
          simpa [Finset.sum_const, smul_eq_mul] using
            Finset.sum_le_sum (fun M hM ↦ hcard M (hℳℱ (Finset.mem_of_mem_erase hM)))
        have hcard_erase : #(ℳ.erase ∅) ≤ if ∅ ∈ ℱ then r - 2 else r - 1 := by
          split_ifs with h0
          · have h0ℳ : ∅ ∈ ℳ := by
              by_contra h0n
              obtain ⟨M, _, hnd⟩ := hℳmax ∅ h0 h0n
              exact hnd (Finset.disjoint_empty_left M)
            rw [Finset.card_erase_of_mem h0ℳ]
            omega
          · exact Finset.card_erase_le.trans hℳlt
        exact (Finset.card_biUnion_le.trans hle1).trans (Nat.mul_le_mul_right (k + 1) hcard_erase)
      let deg : α → ℕ := fun x ↦ #(ℱ'.filter (x ∈ ·))
      have hcov : #ℱ' ≤ ∑ x ∈ U, deg x := by
        refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
        intro A hA
        obtain ⟨x, hxU, hxA⟩ := hhit A hA
        exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
      have hexists_x : ∃ x ∈ U, k.factorial * (r - 1) ^ k < deg x := by
        by_contra hall
        push Not at hall
        have hsum_le : ∑ x ∈ U, deg x ≤ #U * (k.factorial * (r - 1) ^ k) := by
          simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hall
        have hℱ'_le : #ℱ' ≤
            (if ∅ ∈ ℱ then r - 2 else r - 1) * (k + 1) * (k.factorial * (r - 1) ^ k) :=
          (hcov.trans hsum_le).trans (Nat.mul_le_mul_right _ hU_card)
        have hfac : (k + 1).factorial * (r - 1) ^ (k + 1) =
            (r - 1) * (k + 1) * (k.factorial * (r - 1) ^ k) := by
          rw [Nat.factorial_succ, pow_succ]
          ring
        by_cases h0 : ∅ ∈ ℱ
        · simp only [h0, ite_true] at hℱ'_le
          have hcard_ℱ : #ℱ = #ℱ' + 1 := (Finset.card_erase_add_one h0).symm
          set M : ℕ := (k + 1) * (k.factorial * (r - 1) ^ k)
          have hpos : 1 ≤ M :=
            Nat.mul_pos (Nat.succ_pos k)
              (Nat.mul_pos (Nat.factorial_pos k) (Nat.pow_pos (by omega)))
          have hstep : (r - 2) * M + 1 ≤ (r - 1) * M := by
            have hsub : r - 1 = (r - 2) + 1 := by omega
            calc
              (r - 2) * M + 1 ≤ (r - 2) * M + M := Nat.add_le_add_left hpos _
              _ = ((r - 2) + 1) * M := by ring
              _ = (r - 1) * M := by rw [← hsub]
          have hℱ'_le' : #ℱ' ≤ (r - 2) * M := by simpa [M, mul_assoc] using hℱ'_le
          have hfac' : (k + 1).factorial * (r - 1) ^ (k + 1) = (r - 1) * M := by
            simpa [M, mul_assoc] using hfac
          omega
        · simp only [h0, ite_false] at hℱ'_le
          have hcard_ℱ : #ℱ' = #ℱ := by simp [ℱ', Finset.erase_eq_of_notMem h0]
          omega
      obtain ⟨x, _, hx_gt⟩ := hexists_x
      let ℱx : Finset (Finset α) := (ℱ'.filter (x ∈ ·)).image (fun A ↦ A.erase x)
      have hcard_ℱx : #ℱx = deg x := by
        apply Finset.card_image_of_injOn
        intro A hA B hB hEq
        dsimp only at hEq
        rw [Finset.mem_coe, Finset.mem_filter] at hA hB
        rw [← Finset.insert_erase hA.2, ← Finset.insert_erase hB.2, hEq]
      have hle_k : ∀ B ∈ ℱx, #B ≤ k := by
        intro B hB
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
        rw [Finset.mem_filter] at hA
        have hAcard := hcard A (Finset.mem_of_mem_erase hA.1)
        rw [Finset.card_erase_of_mem hA.2]
        omega
      rw [← hcard_ℱx] at hx_gt
      obtain ⟨𝒮', h𝒮'ℱx, K', h𝒮'card, h𝒮'sun⟩ := ih hle_k hx_gt
      refine ⟨𝒮'.image (insert x), ?_, insert x K', ?_, h𝒮'sun.image_insert⟩
      · intro A hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp (h𝒮'ℱx hB)
        rw [Finset.mem_filter] at hA'
        rw [Finset.insert_erase hA'.2]
        exact Finset.mem_of_mem_erase hA'.1
      · rw [Finset.card_image_of_injOn, h𝒮'card]
        intro B₁ hB₁ B₂ hB₂ hEq
        obtain ⟨A₁, _, rfl⟩ := Finset.mem_image.mp (h𝒮'ℱx hB₁)
        obtain ⟨A₂, _, rfl⟩ := Finset.mem_image.mp (h𝒮'ℱx hB₂)
        have e1 := Finset.erase_insert (Finset.notMem_erase x A₁)
        have e2 := Finset.erase_insert (Finset.notMem_erase x A₂)
        rw [← e1, ← e2, hEq]

/-- Explicit `(r - 1)^k` disjoint-blocks transversal lower bound for the sunflower problem:
on `Fin k × Fin (r - 1)`, the family of graphs of functions `Fin k → Fin (r - 1)` is `k`-uniform,
has cardinality `(r - 1)^k`, and contains no `r`-petal sunflower. -/
theorem sunflower_kernel_lowerBound_witness {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ∃ ℱ : Finset (Finset (Fin k × Fin (r - 1))),
      (ℱ : Set (Finset (Fin k × Fin (r - 1)))).Sized k ∧
      #ℱ = (r - 1) ^ k ∧
      ∀ 𝒮 ⊆ ℱ, ∀ K : Finset (Fin k × Fin (r - 1)),
        IsSunflowerWithCore 𝒮 K → #𝒮 < r := by
  let graphSet : (Fin k → Fin (r - 1)) → Finset (Fin k × Fin (r - 1)) :=
    fun f ↦ Finset.univ.image (fun i : Fin k ↦ (i, f i))
  have hgraph_inj : Function.Injective graphSet := by
    intro f g hfg
    funext i
    have hmem : (i, f i) ∈ graphSet g := by
      rw [← hfg]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have hij : j = i := congrArg Prod.fst hj
    subst hij
    exact (congrArg Prod.snd hj).symm
  have hgraph_card : ∀ f : Fin k → Fin (r - 1), #(graphSet f) = k := fun f ↦ by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Finset.card_univ,
      Fintype.card_fin]
  let ℱ : Finset (Finset (Fin k × Fin (r - 1))) := Finset.univ.image graphSet
  refine ⟨ℱ, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    exact hgraph_card f
  · rw [Finset.card_image_of_injective _ hgraph_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  · intro 𝒮 h𝒮ℱ K h𝒮sun
    by_contra hge
    push Not at hge
    by_cases hr1 : r = 1
    · subst hr1
      have hcard_ℱ : #ℱ = 0 := by
        rw [Finset.card_image_of_injective _ hgraph_inj, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Nat.sub_self, zero_pow (by omega : k ≠ 0)]
      have hle := Finset.card_le_card h𝒮ℱ
      omega
    have hr2 : 2 ≤ r := by omega
    have h𝒮2 : 2 ≤ #𝒮 := hr2.trans hge
    have hK_lt : #K < k := by
      obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < #𝒮)
      have hKA : K ⊆ A := h𝒮sun.core_subset_of_two_le h𝒮2 hA
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (h𝒮ℱ hA)
      have hAcard := hgraph_card f
      by_contra hKge
      push Not at hKge
      have hKeqA : K = graphSet f := Finset.eq_of_subset_of_card_le hKA (by omega)
      have hne2 : (𝒮.erase (graphSet f)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hA]
        omega
      obtain ⟨B, hB⟩ := hne2
      have hB𝒮 : B ∈ 𝒮 := Finset.mem_of_mem_erase hB
      have hKB : K ⊆ B := h𝒮sun.core_subset_of_two_le h𝒮2 hB𝒮
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (h𝒮ℱ hB𝒮)
      have hBcard := hgraph_card g
      have hKeqB : K = graphSet g := Finset.eq_of_subset_of_card_le hKB (by omega)
      exact Finset.ne_of_mem_erase hB (hKeqB.symm.trans hKeqA)
    have hmiss : ∃ i : Fin k, ∀ j : Fin (r - 1), (i, j) ∉ K := by
      have hlt : #(K.image Prod.fst) < #(Finset.univ : Finset (Fin k)) := by
        calc
          #(K.image Prod.fst) ≤ #K := Finset.card_image_le
          _ < k := hK_lt
          _ = #(Finset.univ : Finset (Fin k)) := by rw [Finset.card_univ, Fintype.card_fin]
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨i, fun j hj ↦ hi (Finset.mem_image.mpr ⟨(i, j), hj, rfl⟩)⟩
    obtain ⟨i, hiK⟩ := hmiss
    have hfun : ∀ A ∈ 𝒮, ∃ j : Fin (r - 1), (i, j) ∈ A := by
      intro A hA
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (h𝒮ℱ hA)
      exact ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    classical
    let proj : Finset (Fin k × Fin (r - 1)) → Fin (r - 1) :=
      fun A ↦ if h : A ∈ 𝒮 then (hfun A h).choose else ⟨0, by omega⟩
    have hlt_card : #(Finset.univ : Finset (Fin (r - 1))) < #𝒮 := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨A, hA, B, hB, hAB, hprojEq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card
      (fun _ _ ↦ Finset.mem_univ _) (f := proj)
    have hmemA : (i, proj A) ∈ A := by
      simp only [proj, hA, dite_true]
      exact (hfun A hA).choose_spec
    have hmemB : (i, proj A) ∈ B := by
      rw [hprojEq]
      simp only [proj, hB, dite_true]
      exact (hfun B hB).choose_spec
    have hmemK : (i, proj A) ∈ K := by
      rw [← h𝒮sun hA hB hAB]
      exact Finset.mem_inter.mpr ⟨hmemA, hmemB⟩
    exact hiK (proj A) hmemK

/-- Non-vacuity and separation witness for `IsSunflowerWithCore`: on `Fin 4`, there is a
3-petal sunflower of 2-element sets with nonempty core `{0}`, and a 3-set 2-uniform family
that is not a sunflower for any core. -/
theorem exists_nontrivial_sunflower_witness :
    ∃ 𝒮 𝒯 : Finset (Finset (Fin 4)),
      #𝒮 = 3 ∧ IsSunflowerWithCore 𝒮 ({0} : Finset (Fin 4)) ∧
      #𝒯 = 3 ∧ ∀ K : Finset (Fin 4), ¬ IsSunflowerWithCore 𝒯 K := by
  refine ⟨{{0, 1}, {0, 2}, {0, 3}}, {{0, 1}, {0, 2}, {1, 2}}, by decide, ?_, by decide, ?_⟩
  · intro A hA B hB hAB
    fin_cases hA <;> fin_cases hB <;> first | exact absurd rfl hAB | decide
  · intro K hK
    have h1 : ({0, 1} : Finset (Fin 4)) ∩ {0, 2} = K := hK (by decide) (by decide) (by decide)
    have h2 : ({0, 1} : Finset (Fin 4)) ∩ {1, 2} = K := hK (by decide) (by decide) (by decide)
    have h3 : ({0} : Finset (Fin 4)) = {1} := by
      have e1 : ({0, 1} : Finset (Fin 4)) ∩ {0, 2} = {0} := by decide
      have e2 : ({0, 1} : Finset (Fin 4)) ∩ {1, 2} = {1} := by decide
      rw [← e1, h1, ← h2, e2]
    exact absurd h3 (by decide)

/-! ### Section 2: Erdős–Ko–Rado Theorem via Katona's Circle Method -/

/-- The cyclic `k`-element arc starting at `i : ZMod n`, consisting of `i, i + 1, ..., i + k - 1`
in `ZMod n`. -/
def cyclicArc (n k : ℕ) (i : ZMod n) : Finset (ZMod n) :=
  Finset.univ.image (fun j : Fin k ↦ i + (j.val : ZMod n))

/-- Definitional unfolding of `cyclicArc`. -/
theorem cyclicArc_def (n k : ℕ) (i : ZMod n) :
    cyclicArc n k i = Finset.univ.image (fun j : Fin k ↦ i + (j.val : ZMod n)) := by
  rfl

/-- Membership characterization for `cyclicArc`. -/
theorem mem_cyclicArc_iff {n k : ℕ} {i x : ZMod n} :
    x ∈ cyclicArc n k i ↔ ∃ j : Fin k, i + (j.val : ZMod n) = x := by
  simp only [cyclicArc, Finset.mem_image, Finset.mem_univ, true_and]

/-- Translating a cyclic arc by `c : ZMod n` shifts its starting point by `c`. -/
private lemma cyclicArc_add (n k : ℕ) (c i : ZMod n) :
    cyclicArc n k (c + i) = (cyclicArc n k i).image (c + ·) := by
  ext x
  simp only [mem_cyclicArc_iff, Finset.mem_image]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨i + (j.val : ZMod n), ⟨j, rfl⟩, (add_assoc c i _).symm⟩
  · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, add_assoc c i _⟩

/-- Translation preserves the cardinality of the intersection of two cyclic arcs. -/
private lemma card_inter_cyclicArc_shift (n k : ℕ) (c a b : ZMod n) :
    #(cyclicArc n k (a - c) ∩ cyclicArc n k (b - c)) = #(cyclicArc n k a ∩ cyclicArc n k b) := by
  have hshift :
      (cyclicArc n k (a - c) ∩ cyclicArc n k (b - c)).image (c + ·) =
        cyclicArc n k a ∩ cyclicArc n k b := by
    ext x
    simp only [Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      have h1 : c + y ∈ cyclicArc n k (c + (a - c)) := by
        rw [cyclicArc_add]
        exact Finset.mem_image.mpr ⟨y, hy1, rfl⟩
      have h2 : c + y ∈ cyclicArc n k (c + (b - c)) := by
        rw [cyclicArc_add]
        exact Finset.mem_image.mpr ⟨y, hy2, rfl⟩
      simpa [add_sub_cancel] using And.intro h1 h2
    · rintro ⟨hx1, hx2⟩
      refine ⟨x - c, ⟨?_, ?_⟩, add_sub_cancel c x⟩
      · have h1 : (-c) + x ∈ cyclicArc n k ((-c) + a) := by
          rw [cyclicArc_add]
          exact Finset.mem_image.mpr ⟨x, hx1, rfl⟩
        simpa [sub_eq_add_neg, add_comm] using h1
      · have h2 : (-c) + x ∈ cyclicArc n k ((-c) + b) := by
          rw [cyclicArc_add]
          exact Finset.mem_image.mpr ⟨x, hx2, rfl⟩
        simpa [sub_eq_add_neg, add_comm] using h2
  rw [← hshift, Finset.card_image_of_injective _ (add_right_injective c)]

/-- Every cyclic `k`-arc in `ZMod n` with `k ≤ n` has cardinality `k`. -/
theorem card_cyclicArc {n k : ℕ} (hkn : k ≤ n) (i : ZMod n) :
    #(cyclicArc n k i) = k := by
  rw [cyclicArc, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro j₁ j₂ hEq
  have hcast : (j₁.val : ZMod n) = (j₂.val : ZMod n) := add_left_cancel hEq
  have hmod : j₁.val % n = j₂.val % n := by
    simpa [ZMod.val_natCast] using congrArg ZMod.val hcast
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le j₁.isLt hkn),
      Nat.mod_eq_of_lt (lt_of_lt_of_le j₂.isLt hkn)] at hmod
  exact Fin.ext hmod

/-- The intersection of `cyclicArc n k 0` and `cyclicArc n k j` has size strictly less than `t`
whenever `k - t < j.val < n - (k - t)` (under `1 ≤ t ≤ k` and `2 * k < n + t`). -/
private lemma card_inter_cyclicArc_zero_lt {n k t : ℕ} [NeZero n]
    (ht : 1 ≤ t) (htk : t ≤ k) (h2k : 2 * k < n + t) {j : ZMod n}
    (hlo : k - t < j.val) (hhi : j.val < n - (k - t)) :
    #(cyclicArc n k 0 ∩ cyclicArc n k j) < t := by
  have hkn : k ≤ n := by omega
  have hle : #(cyclicArc n k 0 ∩ cyclicArc n k j) ≤ (k - j.val) + (j.val + k - n) := by
    let S₁ : Finset (ZMod n) := (Finset.Ico j.val k).image (fun m : ℕ ↦ (m : ZMod n))
    let S₂ : Finset (ZMod n) := (Finset.range (j.val + k - n)).image (fun m : ℕ ↦ (m : ZMod n))
    have hsub : cyclicArc n k 0 ∩ cyclicArc n k j ⊆ S₁ ∪ S₂ := by
      intro x hx
      rw [Finset.mem_inter, mem_cyclicArc_iff, mem_cyclicArc_iff] at hx
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
      simp only [zero_add] at ha
      have hval_x : x.val = a.val := by
        rw [← ha, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hkn)]
      have hval_sum : x.val = (j.val + b.val) % n := by
        rw [← hb]
        have hjcast : j = (j.val : ZMod n) := (ZMod.natCast_zmod_val j).symm
        conv_lhs => rw [hjcast, ← Nat.cast_add, ZMod.val_natCast]
      have hlt_2n : j.val + b.val < 2 * n := by
        have hjlt : j.val < n := ZMod.val_lt j
        omega
      rw [Finset.mem_union]
      by_cases hwrap : j.val + b.val < n
      · left
        rw [Nat.mod_eq_of_lt hwrap] at hval_sum
        exact Finset.mem_image.mpr ⟨a.val, Finset.mem_Ico.mpr ⟨by omega, a.isLt⟩, ha⟩
      · right
        have hmod : (j.val + b.val) % n = j.val + b.val - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hval_sum
        exact Finset.mem_image.mpr ⟨a.val, Finset.mem_range.mpr (by omega), ha⟩
    calc
      #(cyclicArc n k 0 ∩ cyclicArc n k j) ≤ #(S₁ ∪ S₂) := Finset.card_le_card hsub
      _ ≤ #S₁ + #S₂ := Finset.card_union_le S₁ S₂
      _ ≤ #(Finset.Ico j.val k) + #(Finset.range (j.val + k - n)) :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = (k - j.val) + (j.val + k - n) := by rw [Nat.card_Ico, Finset.card_range]
  omega

/-- **Katona's Cyclic Arc Lemma (`t`-intersecting form)**: if `1 ≤ t ≤ k` and `2 * k < n + t`,
then at most `k - t + 1` cyclic `k`-arcs in `ZMod n` can pairwise intersect in at least `t`
elements. -/
theorem katona_cyclic_tIntersecting_card_le {n k t : ℕ} [NeZero n]
    (ht : 1 ≤ t) (htk : t ≤ k) (h2k : 2 * k < n + t) {𝒜 : Finset (ZMod n)}
    (hint : ∀ i ∈ 𝒜, ∀ j ∈ 𝒜, t ≤ #(cyclicArc n k i ∩ cyclicArc n k j)) :
    #𝒜 ≤ k - t + 1 := by
  by_cases hne : 𝒜.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hne
    let ℬ : Finset (ZMod n) := 𝒜.image (fun i ↦ i - i₀)
    have hℬ_card : #ℬ = #𝒜 :=
      Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h)
    have h0ℬ : (0 : ZMod n) ∈ ℬ := Finset.mem_image.mpr ⟨i₀, hi₀, sub_self i₀⟩
    have hℬ_int : ∀ i ∈ ℬ, ∀ j ∈ ℬ, t ≤ #(cyclicArc n k i ∩ cyclicArc n k j) := by
      intro i hi j hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      rw [card_inter_cyclicArc_shift]
      exact hint a ha b hb
    let d : ℕ := k - t
    let pairSet : Fin d → Finset (ZMod n) := fun s ↦
      {((s.val + 1 : ℕ) : ZMod n), ((n - (d - s.val) : ℕ) : ZMod n)}
    have hℬ_sub : ℬ ⊆ {0} ∪ Finset.univ.biUnion pairSet := by
      intro j hj
      rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion]
      by_cases hj0 : j = 0
      · exact Or.inl hj0
      · right
        have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ hj0 ((ZMod.val_eq_zero j).mp h))
        have hlt_n : j.val < n := ZMod.val_lt j
        have hnotmid : ¬ (d < j.val ∧ j.val < n - d) := fun hmid ↦ by
          have hlt := card_inter_cyclicArc_zero_lt ht htk h2k hmid.1 hmid.2
          have hge := hℬ_int 0 h0ℬ j hj
          omega
        by_cases hle : j.val ≤ d
        · refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton]
          left
          have hsub : j.val - 1 + 1 = j.val := by omega
          rw [hsub, ZMod.natCast_zmod_val]
        · refine ⟨⟨j.val + d - n, by omega⟩, Finset.mem_univ _, ?_⟩
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton]
          right
          have hsub : n - (d - (j.val + d - n)) = j.val := by omega
          rw [hsub, ZMod.natCast_zmod_val]
    have hpair_le : ∀ s : Fin d, #(ℬ ∩ pairSet s) ≤ 1 := by
      intro s
      by_contra hgt
      push Not at hgt
      let u : ZMod n := ((s.val + 1 : ℕ) : ZMod n)
      let v : ZMod n := ((n - (d - s.val) : ℕ) : ZMod n)
      have hu : u ∈ ℬ := by
        by_contra hun
        have hsub : ℬ ∩ pairSet s ⊆ {v} := fun x hx ↦ by
          rw [Finset.mem_inter] at hx
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          exact hx.2.resolve_left (fun h ↦ hun (by simpa [u, ← h] using hx.1))
        have hle := (Finset.card_le_card hsub).trans (Finset.card_singleton v).le; omega
      have hv : v ∈ ℬ := by
        by_contra hvn
        have hsub : ℬ ∩ pairSet s ⊆ {u} := fun x hx ↦ by
          rw [Finset.mem_inter] at hx
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          exact hx.2.resolve_right (fun h ↦ hvn (by simpa [v, ← h] using hx.1))
        have hle := (Finset.card_le_card hsub).trans (Finset.card_singleton u).le; omega
      have huv_ge : t ≤ #(cyclicArc n k (u - u) ∩ cyclicArc n k (v - u)) := by
        rw [card_inter_cyclicArc_shift]; exact hℬ_int u hu v hv
      rw [sub_self] at huv_ge
      have hvu_eq : v - u = ((n - d - 1 : ℕ) : ZMod n) := by
        have h1 : (n - d - 1 : ℕ) + (s.val + 1) = n - (d - s.val) := by omega
        exact sub_eq_iff_eq_add.mpr (by dsimp only [u, v]; rw [← Nat.cast_add, h1])
      have hvu_val : (v - u).val = n - d - 1 := by
        rw [hvu_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hlt := card_inter_cyclicArc_zero_lt ht htk h2k (j := v - u)
        (by rw [hvu_val]; omega) (by rw [hvu_val]; omega)
      omega
    have hcard_ℬ : #ℬ ≤ 1 + d := by
      calc #ℬ = #(ℬ ∩ ({0} ∪ Finset.univ.biUnion pairSet)) := by
              rw [Finset.inter_eq_left.mpr hℬ_sub]
        _ = #((ℬ ∩ {0}) ∪ Finset.univ.biUnion (fun s ↦ ℬ ∩ pairSet s)) := by
              rw [Finset.inter_union_distrib_left, Finset.inter_biUnion]
        _ ≤ #(ℬ ∩ {0}) + #(Finset.univ.biUnion (fun s ↦ ℬ ∩ pairSet s)) := Finset.card_union_le _ _
        _ ≤ 1 + ∑ s : Fin d, #(ℬ ∩ pairSet s) :=
              Nat.add_le_add ((Finset.card_le_card Finset.inter_subset_right).trans (by simp))
                Finset.card_biUnion_le
        _ ≤ 1 + ∑ _s : Fin d, 1 := Nat.add_le_add_left (Finset.sum_le_sum (fun s _ ↦ hpair_le s)) 1
        _ = 1 + d := by simp
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty]; exact Nat.zero_le _

/-- For finite types `α, β` of equal cardinality `n` and fixed `k`-subsets `S ⊆ α` and `A ⊆ β`,
the number of bijections `e : α ≃ β` mapping `S` onto `A` is `k! * (n - k)!`. -/
private lemma card_equiv_map_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {k : ℕ}
    (hcard : Fintype.card α = Fintype.card β)
    {S : Finset α} {A : Finset β} (hS : #S = k) (hA : #A = k) :
    #(Finset.univ.filter (fun e : α ≃ β ↦ S.map e.toEmbedding = A)) =
      k.factorial * (Fintype.card α - k).factorial := by
  classical
  have hScard : Fintype.card {x : α // x ∈ S} = k := by simp [hS]
  have hAcard : Fintype.card {y : β // y ∈ A} = k := by simp [hA]
  have hScompl : Fintype.card {x : α // x ∉ S} = Fintype.card α - k := by
    rw [Fintype.card_subtype_compl, hScard]
  have hAcompl : Fintype.card {y : β // y ∉ A} = Fintype.card α - k := by
    rw [Fintype.card_subtype_compl, ← hcard, hAcard]
  have hEquiv :
      {e : α ≃ β // S.map e.toEmbedding = A} ≃
        ({x : α // x ∈ S} ≃ {y : β // y ∈ A}) × ({x : α // x ∉ S} ≃ {y : β // y ∉ A}) :=
    { toFun := fun ⟨e, he⟩ ↦
        ( { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, by rw [← he, Finset.mem_map]; exact ⟨x, hx, rfl⟩⟩
            invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by
              rw [← he, Finset.mem_map] at hy
              obtain ⟨x, hx, hxy⟩ := hy
              have hxy' : e x = y := hxy
              rw [show e.symm y = x by rw [← hxy', Equiv.symm_apply_apply]]; exact hx⟩
            left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
            right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) },
          { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, fun hy ↦ by
              rw [← he, Finset.mem_map] at hy
              obtain ⟨x', hx', hxx'⟩ := hy
              exact hx (e.injective hxx' ▸ hx')⟩
            invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, fun hx ↦
              hy (by rw [← he, Finset.mem_map]; exact ⟨e.symm y, hx, e.apply_symm_apply y⟩)⟩
            left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
            right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) } )
      invFun := fun ⟨e₁, e₂⟩ ↦
        ⟨ { toFun := fun x ↦ if hx : x ∈ S then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, hx⟩).1
            invFun := fun y ↦ if hy : y ∈ A then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y, hy⟩).1
            left_inv := fun x ↦ by
              by_cases hx : x ∈ S; · simp [hx]
              · simp [hx, (e₂ ⟨x, hx⟩).2]
            right_inv := fun y ↦ by
              by_cases hy : y ∈ A; · simp [hy]
              · simp [hy, (e₂.symm ⟨y, hy⟩).2] },
          by
            ext y
            simp only [Finset.mem_map, Equiv.coe_fn_mk, Equiv.toEmbedding_apply]
            exact ⟨fun ⟨x, hx, h⟩ ↦ by subst h; simp only [hx, dite_true]; exact (e₁ ⟨x, hx⟩).2,
              fun hy ↦ ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, by simp⟩⟩ ⟩
      left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ by by_cases hx : x ∈ S <;> simp)
      right_inv := fun ⟨_, _⟩ ↦
        Prod.ext (Equiv.ext fun ⟨_, _⟩ ↦ Subtype.ext (by simp))
          (Equiv.ext fun ⟨_, hx⟩ ↦ Subtype.ext (by simp [hx])) }
  rw [← Fintype.card_subtype, Fintype.card_congr hEquiv, Fintype.card_prod]
  obtain ⟨f₁⟩ : Nonempty ({x : α // x ∈ S} ≃ {y : β // y ∈ A}) :=
    ⟨Fintype.equivOfCardEq (hScard.trans hAcard.symm)⟩
  obtain ⟨f₂⟩ : Nonempty ({x : α // x ∉ S} ≃ {y : β // y ∉ A}) :=
    ⟨Fintype.equivOfCardEq (hScompl.trans hAcompl.symm)⟩
  rw [Fintype.card_equiv f₁, Fintype.card_equiv f₂, hScard, hScompl]

/-- **Katona's Circle-Method Bound for `t`-Intersecting Families**: if `1 ≤ t ≤ k` and
`2 * k < Fintype.card α + t`, then every `k`-uniform `t`-intersecting family `ℱ` satisfies
`#ℱ * k ≤ (k - t + 1) * (Fintype.card α - 1).choose (k - 1)`. -/
theorem katona_tIntersecting_card_mul_le {α : Type*} [Fintype α] [DecidableEq α]
    {k t : ℕ} {ℱ : Finset (Finset α)}
    (ht : 1 ≤ t) (htk : t ≤ k) (h2k : 2 * k < Fintype.card α + t)
    (hsz : (ℱ : Set (Finset α)).Sized k)
    (hint : ∀ A ∈ ℱ, ∀ B ∈ ℱ, t ≤ #(A ∩ B)) :
    #ℱ * k ≤ (k - t + 1) * (Fintype.card α - 1).choose (k - 1) := by
  classical
  set n : ℕ := Fintype.card α
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  have hkn : k ≤ n := by omega
  let P : (ZMod n ≃ α) → ZMod n → Prop := fun e i ↦ (cyclicArc n k i).map e.toEmbedding ∈ ℱ
  have hLHS :
      ∑ e : ZMod n ≃ α, #(Finset.univ.filter (P e)) =
        #ℱ * (n * (k.factorial * (n - k).factorial)) := by
    calc
      ∑ e : ZMod n ≃ α, #(Finset.univ.filter (P e))
          = ∑ e : ZMod n ≃ α, ∑ i : ZMod n, if P e i then 1 else 0 := by
            simp only [Finset.card_filter]
      _ = ∑ i : ZMod n, ∑ e : ZMod n ≃ α, if P e i then 1 else 0 := Finset.sum_comm
      _ = ∑ i : ZMod n, ∑ A ∈ ℱ,
            #(Finset.univ.filter (fun e : ZMod n ≃ α ↦
              (cyclicArc n k i).map e.toEmbedding = A)) := by
            refine Finset.sum_congr rfl (fun i _ ↦ ?_)
            simp only [Finset.card_filter]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun e _ ↦
              (Finset.sum_ite_eq ℱ ((cyclicArc n k i).map e.toEmbedding) (fun _ ↦ 1)).symm)
      _ = ∑ _i : ZMod n, ∑ _A ∈ ℱ, (k.factorial * (n - k).factorial) := by
            refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun A hA ↦ ?_))
            have h := card_equiv_map_eq (α := ZMod n) (β := α) (by rw [ZMod.card])
              (card_cyclicArc hkn i) (hsz hA)
            simpa [ZMod.card] using h
      _ = #ℱ * (n * (k.factorial * (n - k).factorial)) := by
            simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]; ring
  have hRHS :
      ∑ e : ZMod n ≃ α, #(Finset.univ.filter (P e)) ≤ n.factorial * (k - t + 1) := by
    have hcard_eqv : Fintype.card (ZMod n ≃ α) = n.factorial := by
      obtain ⟨e₀⟩ : Nonempty (ZMod n ≃ α) := ⟨Fintype.equivOfCardEq (by rw [ZMod.card])⟩
      rw [Fintype.card_equiv e₀, ZMod.card]
    calc
      ∑ e : ZMod n ≃ α, #(Finset.univ.filter (P e))
          ≤ ∑ _e : ZMod n ≃ α, (k - t + 1) := by
            refine Finset.sum_le_sum (fun e _ ↦ ?_)
            apply katona_cyclic_tIntersecting_card_le ht htk h2k
            intro i hi j hj
            rw [Finset.mem_filter] at hi hj
            have hge := hint _ hi.2 _ hj.2
            have hinter :
                (cyclicArc n k i ∩ cyclicArc n k j).map e.toEmbedding =
                  (cyclicArc n k i).map e.toEmbedding ∩ (cyclicArc n k j).map e.toEmbedding := by
              ext y
              simp only [Finset.mem_map, Finset.mem_inter, Equiv.toEmbedding_apply]
              exact ⟨fun ⟨x, ⟨h1, h2⟩, h⟩ ↦ ⟨⟨x, h1, h⟩, ⟨x, h2, h⟩⟩,
                fun ⟨⟨x1, hx1, h1⟩, ⟨x2, hx2, h2⟩⟩ ↦
                  ⟨x1, ⟨hx1, e.injective (h1.trans h2.symm) ▸ hx2⟩, h1⟩⟩
            rw [← hinter, Finset.card_map] at hge; exact hge
      _ = n.factorial * (k - t + 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_eqv]
  have hcomb : #ℱ * (n * (k.factorial * (n - k).factorial)) ≤ n.factorial * (k - t + 1) := by
    omega
  have hfac_n : n.factorial = n * (n - 1).factorial := by
    cases hn : n with | zero => omega | succ m => simp [Nat.factorial_succ]
  have hfac_k : k.factorial = k * (k - 1).factorial := by
    cases hk : k with | zero => omega | succ m => simp [Nat.factorial_succ]
  have hchoose_mul :
      (n - 1).choose (k - 1) * ((k - 1).factorial * (n - k).factorial) = (n - 1).factorial := by
    rw [← show (n - 1) - (k - 1) = n - k by omega, ← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have hprod_pos : 0 < n * ((k - 1).factorial * (n - k).factorial) :=
    Nat.mul_pos hn_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  set P_fac : ℕ := n * ((k - 1).factorial * (n - k).factorial)
  have hmul_le : (#ℱ * k) * P_fac ≤ ((k - t + 1) * (n - 1).choose (k - 1)) * P_fac := by
    calc (#ℱ * k) * P_fac = #ℱ * (n * ((k * (k - 1).factorial) * (n - k).factorial)) := by ring
      _ = #ℱ * (n * (k.factorial * (n - k).factorial)) := by rw [← hfac_k]
      _ ≤ n.factorial * (k - t + 1) := hcomb
      _ = n * (n - 1).factorial * (k - t + 1) := by rw [hfac_n]
      _ = n * ((n - 1).choose (k - 1) * ((k - 1).factorial * (n - k).factorial)) * (k - t + 1) := by
            rw [← hchoose_mul]
      _ = ((k - t + 1) * (n - 1).choose (k - 1)) * P_fac := by ring
  exact Nat.le_of_mul_le_mul_right hmul_le hprod_pos

/-- **Erdős–Ko–Rado Theorem** (proved via Katona's circle method): every `k`-uniform intersecting
family `ℱ` on a finite ground set `α` with `2 * k ≤ Fintype.card α` satisfies
`#ℱ ≤ (Fintype.card α - 1).choose (k - 1)`. -/
theorem erdos_ko_rado_card_le {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k)
    (hint : (ℱ : Set (Finset α)).Intersecting)
    (h2k : 2 * k ≤ Fintype.card α) :
    #ℱ ≤ (Fintype.card α - 1).choose (k - 1) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hℱ : ℱ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      have hA0 : A = ∅ := Finset.card_eq_zero.mp (hsz hA)
      have hnd := hint hA hA
      rw [hA0] at hnd
      exact hnd (Finset.disjoint_empty_left ∅)
    rw [hℱ, Finset.card_empty]
    exact Nat.zero_le _
  · have hk1 : 1 ≤ k := by omega
    have h1int : ∀ A ∈ ℱ, ∀ B ∈ ℱ, 1 ≤ #(A ∩ B) := by
      intro A hA B hB
      obtain ⟨x, hxA, hxB⟩ := Finset.not_disjoint_iff.mp (hint hA hB)
      exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩
    have hmul := katona_tIntersecting_card_mul_le (t := 1) (le_refl 1) hk1 (by omega) hsz h1int
    have hsimp : k - 1 + 1 = k := by omega
    rw [hsimp, mul_comm k _] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- **Erdős–Ko–Rado Star Attainment**: for any `1 ≤ k` and `x₀ : α`, the star family
`{A ∈ powersetCard k univ | x₀ ∈ A}` is `k`-uniform, intersecting, and attains the exact
cardinality `(Fintype.card α - 1).choose (k - 1)`. -/
theorem erdos_ko_rado_star_attains {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : 1 ≤ k) (x₀ : α) :
    let 𝒮 := ((Finset.univ : Finset α).powersetCard k).filter (x₀ ∈ ·)
    (𝒮 : Set (Finset α)).Sized k ∧
    (𝒮 : Set (Finset α)).Intersecting ∧
    #𝒮 = (Fintype.card α - 1).choose (k - 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA
    exact hA.1.2
  · intro A hA B hB hdisj
    rw [Finset.mem_coe, Finset.mem_filter] at hA hB
    exact Finset.disjoint_left.mp hdisj hA.2 hB.2
  · have hbij :
        ((Finset.univ : Finset α).powersetCard k).filter (x₀ ∈ ·) =
          (((Finset.univ : Finset α).erase x₀).powersetCard (k - 1)).image (insert x₀) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hAcard, hx₀A⟩
        refine ⟨A.erase x₀, ⟨fun y hy ↦ Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hy,
          Finset.mem_univ y⟩, by rw [Finset.card_erase_of_mem hx₀A, hAcard]⟩,
          Finset.insert_erase hx₀A⟩
      · rintro ⟨B, ⟨hBsub, hBcard⟩, rfl⟩
        have hx₀B : x₀ ∉ B := fun h ↦ (Finset.mem_erase.mp (hBsub h)).1 rfl
        refine ⟨?_, Finset.mem_insert_self x₀ B⟩
        rw [Finset.card_insert_of_notMem hx₀B, hBcard]
        omega
    rw [hbij, Finset.card_image_of_injOn, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]
    intro B₁ hB₁ B₂ hB₂ hEq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hB₁ hB₂
    have hx1 : x₀ ∉ B₁ := fun h ↦ (Finset.mem_erase.mp (hB₁.1 h)).1 rfl
    have hx2 : x₀ ∉ B₂ := fun h ↦ (Finset.mem_erase.mp (hB₂.1 h)).1 rfl
    rw [← Finset.erase_insert hx1, ← Finset.erase_insert hx2, hEq]

/-- **Non-Uniform Max-`k` Erdős–Ko–Rado Corollary**: if `ℱ` is an intersecting family of subsets
of `α`, each of cardinality at most `k`, with `2 * k ≤ Fintype.card α`, then
`#ℱ ≤ ∑ i ∈ Finset.Icc 1 k, (Fintype.card α - 1).choose (i - 1)`. -/
theorem erdos_ko_rado_le_card_sum_le {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {ℱ : Finset (Finset α)}
    (hcard : ∀ A ∈ ℱ, #A ≤ k)
    (hint : (ℱ : Set (Finset α)).Intersecting)
    (h2k : 2 * k ≤ Fintype.card α) :
    #ℱ ≤ ∑ i ∈ Finset.Icc 1 k, (Fintype.card α - 1).choose (i - 1) := by
  have hpart : ℱ = (Finset.Icc 1 k).biUnion (fun i ↦ ℱ.filter (fun A ↦ #A = i)) := by
    ext A
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro hA
      obtain ⟨x, hx, _⟩ := Finset.not_disjoint_iff.mp (hint hA hA)
      exact ⟨#A, ⟨Finset.card_pos.mpr ⟨x, hx⟩, hcard A hA⟩, hA, rfl⟩
    · rintro ⟨_, _, hA, _⟩
      exact hA
  calc
    #ℱ = #((Finset.Icc 1 k).biUnion (fun i ↦ ℱ.filter (fun A ↦ #A = i))) := by rw [← hpart]
    _ ≤ ∑ i ∈ Finset.Icc 1 k, #(ℱ.filter (fun A ↦ #A = i)) := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.Icc 1 k, (Fintype.card α - 1).choose (i - 1) := by
      refine Finset.sum_le_sum (fun i hi ↦ ?_)
      rw [Finset.mem_Icc] at hi
      apply erdos_ko_rado_card_le
      · intro A hA
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
      · intro A hA B hB
        exact hint (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1
      · omega

/-- **`t`-Star Attainment Witness**: for any `t`-subset `T ⊆ α` with `t ≤ k`, the `t`-star
`{A ∈ powersetCard k univ | T ⊆ A}` is `k`-uniform, `t`-intersecting, and has cardinality
`(Fintype.card α - t).choose (k - t)`. -/
theorem erdos_ko_rado_tStar_attains {α : Type*} [Fintype α] [DecidableEq α]
    {k t : ℕ} (htk : t ≤ k) {T : Finset α} (hT : #T = t) :
    let 𝒮 := ((Finset.univ : Finset α).powersetCard k).filter (T ⊆ ·)
    (𝒮 : Set (Finset α)).Sized k ∧
    (∀ A ∈ 𝒮, ∀ B ∈ 𝒮, t ≤ #(A ∩ B)) ∧
    #𝒮 = (Fintype.card α - t).choose (k - t) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA
    exact hA.1.2
  · intro A hA B hB
    rw [Finset.mem_filter] at hA hB
    rw [← hT]
    exact Finset.card_le_card (Finset.subset_inter hA.2 hB.2)
  · have hbij :
        ((Finset.univ : Finset α).powersetCard k).filter (T ⊆ ·) =
          (((Finset.univ : Finset α) \ T).powersetCard (k - t)).image (T ∪ ·) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hAcard, hTA⟩
        refine ⟨A \ T, ⟨fun y hy ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ y,
          (Finset.mem_sdiff.mp hy).2⟩, by rw [Finset.card_sdiff_of_subset hTA, hAcard, hT]⟩,
          Finset.union_sdiff_of_subset hTA⟩
      · rintro ⟨B, ⟨hBsub, hBcard⟩, rfl⟩
        have hdisj : Disjoint T B := Finset.disjoint_left.mpr
          (fun x hxT hxB ↦ (Finset.mem_sdiff.mp (hBsub hxB)).2 hxT)
        refine ⟨?_, Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj, hT, hBcard]
        omega
    rw [hbij, Finset.card_image_of_injOn, Finset.card_powersetCard,
        Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hT]
    intro B₁ hB₁ B₂ hB₂ hEq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hB₁ hB₂
    have hd1 : Disjoint T B₁ := Finset.disjoint_left.mpr
      (fun x hxT hxB ↦ (Finset.mem_sdiff.mp (hB₁.1 hxB)).2 hxT)
    have hd2 : Disjoint T B₂ := Finset.disjoint_left.mpr
      (fun x hxT hxB ↦ (Finset.mem_sdiff.mp (hB₂.1 hxB)).2 hxT)
    have h1 : (T ∪ B₁) \ T = B₁ := Finset.union_sdiff_cancel_left hd1
    have h2 : (T ∪ B₂) \ T = B₂ := Finset.union_sdiff_cancel_left hd2
    rw [← h1, ← h2]
    exact congrArg (· \ T) hEq

/-! ### Section 3: Bollobás Set-Pairs Inequality and Tuza's Skew Set-Pairs Inequality -/

/-- A family of set pairs `(A i, B i)` is *cross-separated* (a Bollobás set-pair system) if
`A i` and `B i` are disjoint for every `i`, while `A i ∩ B j` is nonempty for all `i ≠ j`. -/
def IsCrossSeparatedPairs {α ι : Type*} [DecidableEq α]
    (A B : ι → Finset α) : Prop :=
  (∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i ≠ j → (A i ∩ B j).Nonempty

/-- Definitional unfolding of `IsCrossSeparatedPairs`. -/
theorem isCrossSeparatedPairs_def {α ι : Type*} [DecidableEq α]
    (A B : ι → Finset α) :
    IsCrossSeparatedPairs A B =
      ((∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i ≠ j → (A i ∩ B j).Nonempty) := by
  rfl

/-- Equivalence characterization of `IsCrossSeparatedPairs`. -/
theorem isCrossSeparatedPairs_iff {α ι : Type*} [DecidableEq α]
    {A B : ι → Finset α} :
    IsCrossSeparatedPairs A B ↔
      (∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i ≠ j → (A i ∩ B j).Nonempty :=
  Iff.rfl

/-- Symmetry of `IsCrossSeparatedPairs` under swapping `A` and `B`. -/
theorem IsCrossSeparatedPairs.symm {α ι : Type*} [DecidableEq α]
    {A B : ι → Finset α} (h : IsCrossSeparatedPairs A B) :
    IsCrossSeparatedPairs B A :=
  ⟨fun i ↦ (h.1 i).symm, fun i j hij ↦ by
    rw [Finset.inter_comm]
    exact h.2 hij.symm⟩

/-- An ordered family of set pairs `(A i, B i)` is *skew-separated* if `A i` and `B i` are
disjoint for every `i`, and `A i ∩ B j` is nonempty whenever `i < j`. -/
def IsSkewSeparatedPairs {α ι : Type*} [DecidableEq α] [Preorder ι]
    (A B : ι → Finset α) : Prop :=
  (∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i < j → (A i ∩ B j).Nonempty

/-- Definitional unfolding of `IsSkewSeparatedPairs`. -/
theorem isSkewSeparatedPairs_def {α ι : Type*} [DecidableEq α] [Preorder ι]
    (A B : ι → Finset α) :
    IsSkewSeparatedPairs A B =
      ((∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i < j → (A i ∩ B j).Nonempty) := by
  rfl

/-- Every cross-separated pair system is in particular skew-separated for any preorder on `ι`. -/
theorem IsCrossSeparatedPairs.isSkewSeparatedPairs {α ι : Type*} [DecidableEq α] [Preorder ι]
    {A B : ι → Finset α} (h : IsCrossSeparatedPairs A B) :
    IsSkewSeparatedPairs A B :=
  ⟨h.1, fun _ _ hij ↦ h.2 (ne_of_lt hij)⟩

/-- For disjoint `S, T ⊆ U` (with `Fintype U`, `m = Fintype.card U`), the number of orderings
`π : U ≃ Fin m` placing all of `S` before all of `T` satisfies
`((#S + #T).choose #S) * #{π | ∀ x ∈ S, ∀ y ∈ T, π x < π y} = m!`. -/
private lemma card_perm_separates_mul_choose {U : Type*} [Fintype U] [DecidableEq U]
    {S T : Finset U} (hdisj : Disjoint S T) :
    ((#S + #T).choose #S) *
        #(Finset.univ.filter (fun π : U ≃ Fin (Fintype.card U) ↦
          ∀ x ∈ S, ∀ y ∈ T, π x < π y)) =
      (Fintype.card U).factorial := by
  classical
  set m : ℕ := Fintype.card U
  set a : ℕ := #S
  set b : ℕ := #T
  set ST : Finset U := S ∪ T
  have hST_card : #ST = a + b := Finset.card_union_of_disjoint hdisj
  let Sep : (U ≃ Fin m) → Prop := fun π ↦ ∀ x ∈ S, ∀ y ∈ T, π x < π y
  let extPerm : Equiv.Perm ↥ST → Equiv.Perm U := fun g ↦
    { toFun := fun u ↦ if hu : u ∈ ST then (g ⟨u, hu⟩).1 else u
      invFun := fun u ↦ if hu : u ∈ ST then (g.symm ⟨u, hu⟩).1 else u
      left_inv := fun u ↦ by
        by_cases hu : u ∈ ST
        · simp [hu]
        · simp [hu]
      right_inv := fun u ↦ by
        by_cases hu : u ∈ ST
        · simp [hu]
        · simp [hu] }
  have hcount_lhs :
      ∑ g : Equiv.Perm ↥ST, #(Finset.univ.filter (fun π : U ≃ Fin m ↦ Sep ((extPerm g).trans π))) =
        (a + b).factorial * #(Finset.univ.filter Sep) := by
    have heach : ∀ g : Equiv.Perm ↥ST,
        #(Finset.univ.filter (fun π : U ≃ Fin m ↦ Sep ((extPerm g).trans π))) =
          #(Finset.univ.filter Sep) := by
      intro g
      refine Finset.card_bij (fun π _ ↦ (extPerm g).trans π) ?_ ?_ ?_
      · intro π hπ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩
      · intro π₁ _ π₂ _ hEq
        apply Equiv.ext
        intro u
        have h1 := Equiv.congr_fun hEq ((extPerm g).symm u)
        simpa [Equiv.trans_apply] using h1
      · intro π hπ
        refine ⟨(extPerm g).symm.trans π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · convert (Finset.mem_filter.mp hπ).2 using 1
          apply Equiv.ext
          intro u
          simp [Equiv.trans_apply]
        · apply Equiv.ext
          intro u
          simp [Equiv.trans_apply]
    simp only [heach, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_perm,
      Fintype.card_coe, hST_card]
  have hcount_rhs :
      ∑ π : U ≃ Fin m, #(Finset.univ.filter (fun g : Equiv.Perm ↥ST ↦ Sep ((extPerm g).trans π))) =
        m.factorial * (a.factorial * b.factorial) := by
    have heach : ∀ π : U ≃ Fin m,
        #(Finset.univ.filter (fun g : Equiv.Perm ↥ST ↦ Sep ((extPerm g).trans π))) =
          a.factorial * b.factorial := by
      intro π
      let R : Finset (Fin m) := ST.image π
      have hR_card : #R = a + b := by
        rw [Finset.card_image_of_injective _ π.injective, hST_card]
      let emb : Fin (a + b) ↪o Fin m := R.orderEmbOfFin hR_card
      let P : Finset ↥ST :=
        Finset.univ.filter (fun z : ↥ST ↦ ∃ idx : Fin (a + b), idx.val < a ∧ emb idx = π z.1)
      have hP_card : #P = a := by
        have hP_eq : P =
            (Finset.univ : Finset (Fin a)).image (fun i : Fin a ↦
              ⟨π.symm (emb ⟨i.val, by omega⟩), by
                have hmem : emb ⟨i.val, by omega⟩ ∈ R := Finset.orderEmbOfFin_mem R hR_card _
                obtain ⟨u, hu, huEq⟩ := Finset.mem_image.mp hmem
                have : π.symm (emb ⟨i.val, by omega⟩) = u := by
                  rw [← huEq, Equiv.symm_apply_apply]
                rw [this]
                exact hu⟩) := by
          ext z
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨idx, hlt, hEq⟩
            refine ⟨⟨idx.val, hlt⟩, Subtype.ext ?_⟩
            change π.symm (emb ⟨idx.val, by omega⟩) = z.1
            rw [show (⟨idx.val, by omega⟩ : Fin (a + b)) = idx from Fin.ext rfl,
              hEq, Equiv.symm_apply_apply]
          · rintro ⟨i, rfl⟩
            exact ⟨⟨i.val, by omega⟩, i.isLt, (Equiv.apply_symm_apply π _).symm⟩
        rw [hP_eq, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
        intro i₁ i₂ hEq
        have hval := congrArg (fun z : ↥ST ↦ π z.1) hEq
        simp only [Equiv.apply_symm_apply] at hval
        have hfin : (⟨i₁.val, by omega⟩ : Fin (a + b)) = ⟨i₂.val, by omega⟩ := emb.injective hval
        exact Fin.ext (congrArg (Fin.val (n := a + b)) hfin)
      let S' : Finset ↥ST := Finset.univ.filter (fun z : ↥ST ↦ z.1 ∈ S)
      have hS'_card : #S' = a := by
        have hS'_eq : S' = S.attach.image (fun x ↦ ⟨x.1, Finset.mem_union_left T x.2⟩) := by
          ext z
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and]
          exact ⟨fun hz ↦ ⟨⟨z.1, hz⟩, rfl⟩, fun ⟨⟨_, hu⟩, hEq⟩ ↦ hEq ▸ hu⟩
        rw [hS'_eq, Finset.card_image_of_injective, Finset.card_attach]
        intro x₁ x₂ hEq
        dsimp only at hEq
        exact Subtype.ext (congrArg (Subtype.val (p := (· ∈ ST))) hEq)
      have hsep_iff : ∀ g : Equiv.Perm ↥ST,
          Sep ((extPerm g).trans π) ↔ S'.map g.toEmbedding = P := by
        intro g
        have hlt_iff : ∀ z₁ z₂ : ↥ST, z₁ ∈ P → z₂ ∉ P → π z₁.1 < π z₂.1 := by
          intro z₁ z₂ hz₁ hz₂
          rw [Finset.mem_filter] at hz₁ hz₂
          obtain ⟨idx₁, hlt₁, hEq₁⟩ := hz₁.2
          have hrange : π z₂.1 ∈ Set.range emb := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_image.mpr ⟨z₂.1, z₂.2, rfl⟩
          obtain ⟨idx₂, hEq₂⟩ := hrange
          have hge₂ : a ≤ idx₂.val := by
            by_contra hlt₂
            push Not at hlt₂
            exact hz₂ ⟨Finset.mem_univ z₂, idx₂, hlt₂, hEq₂⟩
          rw [← hEq₁, ← hEq₂]
          exact emb.strictMono (Fin.mk_lt_mk.mpr (lt_of_lt_of_le hlt₁ hge₂))
        constructor
        · intro hsep
          apply Finset.eq_of_subset_of_card_le
          · intro w hw
            obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hw
            rw [Finset.mem_filter] at hz
            by_contra hwP
            have hnot_sub : ¬ (P ⊆ S'.map g.toEmbedding) := fun hsub ↦ by
              have hEq := Finset.eq_of_subset_of_card_le hsub
                (by rw [Finset.card_map, hS'_card, hP_card])
              rw [hEq] at hwP
              exact hwP (Finset.mem_map.mpr ⟨z, Finset.mem_filter.mpr hz, rfl⟩)
            obtain ⟨w', hw'P, hw'n⟩ := Finset.not_subset.mp hnot_sub
            let z' : ↥ST := g.symm w'
            have hz'S : z'.1 ∉ S := fun hz'S ↦ hw'n (Finset.mem_map.mpr
              ⟨z', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'S⟩, g.apply_symm_apply w'⟩)
            have hz'T : z'.1 ∈ T := (Finset.mem_union.mp z'.2).resolve_left hz'S
            have h1 : π (g z).1 < π (g z').1 := by
              have h := hsep z.1 hz.2 z'.1 hz'T
              simp only [Equiv.trans_apply, extPerm, Equiv.coe_fn_mk, z.2, z'.2, dite_true] at h
              exact h
            have h2 : π w'.1 < π (g z).1 := hlt_iff w' (g z) hw'P hwP
            rw [show g z' = w' from g.apply_symm_apply w'] at h1
            exact lt_asymm h1 h2
          · rw [Finset.card_map, hS'_card, hP_card]
        · intro hEq x hx y hy
          have hxST : x ∈ ST := Finset.mem_union_left T hx
          have hyST : y ∈ ST := Finset.mem_union_right S hy
          simp only [Equiv.trans_apply, extPerm, Equiv.coe_fn_mk, hxST, hyST, dite_true]
          have hgxP : g ⟨x, hxST⟩ ∈ P := by
            rw [← hEq, Finset.mem_map]
            exact ⟨⟨x, hxST⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
          have hgyP : g ⟨y, hyST⟩ ∉ P := fun hmem ↦ by
            rw [← hEq, Finset.mem_map] at hmem
            obtain ⟨z, hz, hgz⟩ := hmem
            have hzy : z.1 = y := congrArg Subtype.val (g.injective hgz)
            have hyS : y ∈ S := hzy ▸ (Finset.mem_filter.mp hz).2
            exact Finset.disjoint_left.mp hdisj hyS hy
          exact hlt_iff (g ⟨x, hxST⟩) (g ⟨y, hyST⟩) hgxP hgyP
      have hfilt :
          Finset.univ.filter (fun g : Equiv.Perm ↥ST ↦ Sep ((extPerm g).trans π)) =
            Finset.univ.filter (fun g : Equiv.Perm ↥ST ↦ S'.map g.toEmbedding = P) := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsep_iff]
      rw [hfilt]
      have h := card_equiv_map_eq (α := ↥ST) (β := ↥ST) rfl hS'_card hP_card
      simpa [Fintype.card_coe, hST_card, Nat.add_sub_cancel_left] using h
    have hcard_eqv : Fintype.card (U ≃ Fin m) = m.factorial := by
      obtain ⟨e₀⟩ : Nonempty (U ≃ Fin m) := ⟨Fintype.equivFin U⟩
      rw [Fintype.card_equiv e₀]
    simp only [heach, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_eqv]
  have heq_double :
      (a + b).factorial * #(Finset.univ.filter Sep) =
        m.factorial * (a.factorial * b.factorial) := by
    rw [← hcount_lhs, ← hcount_rhs]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hchoose_fac : (a + b).choose a * (a.factorial * b.factorial) = (a + b).factorial := by
    rw [← mul_assoc]
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos b))
  calc
    ((a + b).choose a * #(Finset.univ.filter Sep)) * (a.factorial * b.factorial)
        = ((a + b).choose a * (a.factorial * b.factorial)) * #(Finset.univ.filter Sep) := by ring
    _ = (a + b).factorial * #(Finset.univ.filter Sep) := by rw [hchoose_fac]
    _ = m.factorial * (a.factorial * b.factorial) := heq_double

/-- **Bollobás Set-Pairs Inequality**: for any finite cross-separated system `(A, B)` of finite
sets over any type `α` and any linearly ordered field `𝕜`,
`∑ i, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ ≤ 1`. -/
theorem bollobas_setPairs_sum_inv_choose_le_one
    {α ι 𝕜 : Type*} [DecidableEq α] [Fintype ι]
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {A B : ι → Finset α} (h : IsCrossSeparatedPairs A B) :
    ∑ i : ι, (((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) ≤ 1 := by
  classical
  let U : Finset α := Finset.univ.biUnion (fun i ↦ A i ∪ B i)
  let m : ℕ := Fintype.card ↥U
  let restrict : Finset α → Finset ↥U := fun S ↦ Finset.univ.filter (fun u : ↥U ↦ u.1 ∈ S)
  have hcard_rest : ∀ S : Finset α, S ⊆ U → #(restrict S) = #S := fun S hSU ↦
    Finset.card_bij (fun u _ ↦ u.1)
      (fun u hu ↦ (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
      (fun x hx ↦ ⟨⟨x, hSU hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
  have hAsub : ∀ i : ι, A i ⊆ U := fun i x hx ↦
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left (B i) hx⟩
  have hBsub : ∀ i : ι, B i ⊆ U := fun i x hx ↦
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right (A i) hx⟩
  let E : ι → Finset (↥U ≃ Fin m) := fun i ↦
    Finset.univ.filter (fun π : ↥U ≃ Fin m ↦
      ∀ x ∈ restrict (A i), ∀ y ∈ restrict (B i), π x < π y)
  have hE_disj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint E := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro π hπi hπj
    rw [Finset.mem_filter] at hπi hπj
    obtain ⟨x, hx⟩ := h.2 hij
    obtain ⟨y, hy⟩ := h.2 hij.symm
    rw [Finset.mem_inter] at hx hy
    have h1 : π ⟨x, hAsub i hx.1⟩ < π ⟨y, hAsub j hy.1⟩ := hπi.2 _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩) _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩)
    have h2 : π ⟨y, hAsub j hy.1⟩ < π ⟨x, hAsub i hx.1⟩ := hπj.2 _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1⟩) _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩)
    exact lt_asymm h1 h2
  have hE_card : ∀ i : ι, ((#(A i) + #(B i)).choose #(A i)) * #(E i) = m.factorial := by
    intro i
    have hdisj : Disjoint (restrict (A i)) (restrict (B i)) := Finset.disjoint_left.mpr
      (fun u huA huB ↦ Finset.disjoint_left.mp (h.1 i)
        (Finset.mem_filter.mp huA).2 (Finset.mem_filter.mp huB).2)
    have hEq := card_perm_separates_mul_choose hdisj
    rw [hcard_rest (A i) (hAsub i), hcard_rest (B i) (hBsub i)] at hEq
    exact hEq
  have hsum_le : ∑ i : ι, #(E i) ≤ m.factorial := by
    have hcard_eqv : Fintype.card (↥U ≃ Fin m) = m.factorial := by
      obtain ⟨e₀⟩ : Nonempty (↥U ≃ Fin m) := ⟨Fintype.equivFin ↥U⟩
      rw [Fintype.card_equiv e₀]
    calc
      ∑ i : ι, #(E i) = #(Finset.univ.biUnion E) :=
        (Finset.card_biUnion (fun i hi j hj hij ↦ hE_disj hi hj hij)).symm
      _ ≤ #(Finset.univ : Finset (↥U ≃ Fin m)) := Finset.card_le_card (Finset.subset_univ _)
      _ = m.factorial := by rw [Finset.card_univ, hcard_eqv]
  have hm_pos : (0 : 𝕜) < (m.factorial : 𝕜) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hterm : ∀ i : ι,
      ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ = (#(E i) : 𝕜) / (m.factorial : 𝕜) := by
    intro i
    have hc_pos : (0 : 𝕜) < ((#(A i) + #(B i)).choose #(A i) : 𝕜) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))
    rw [eq_div_iff (ne_of_gt hm_pos), inv_mul_eq_iff_eq_mul₀ (ne_of_gt hc_pos)]
    have hcast : ((#(A i) + #(B i)).choose #(A i) : 𝕜) * (#(E i) : 𝕜) = (m.factorial : 𝕜) := by
      exact_mod_cast hE_card i
    linarith
  calc
    ∑ i : ι, (((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹)
        = ∑ i : ι, (#(E i) : 𝕜) / (m.factorial : 𝕜) :=
          Finset.sum_congr rfl (fun i _ ↦ hterm i)
    _ = (∑ i : ι, (#(E i) : 𝕜)) / (m.factorial : 𝕜) := (Finset.sum_div _ _ _).symm
    _ ≤ (m.factorial : 𝕜) / (m.factorial : 𝕜) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hm_pos)
          exact_mod_cast hsum_le
    _ = 1 := div_self (ne_of_gt hm_pos)

/-- Monotonicity of `(a + b).choose a` in both `a` and `b`. -/
private lemma choose_add_le_choose_add {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (a₁ + b₁).choose a₁ ≤ (a₂ + b₂).choose a₂ :=
  calc
    (a₁ + b₁).choose a₁ ≤ (a₁ + b₂).choose a₁ := Nat.choose_le_choose a₁ (Nat.add_le_add_left hb a₁)
    _ = (a₁ + b₂).choose b₂ := Nat.choose_symm_add
    _ ≤ (a₂ + b₂).choose b₂ := Nat.choose_le_choose b₂ (Nat.add_le_add_right ha b₂)
    _ = (a₂ + b₂).choose a₂ := Nat.choose_symm_add.symm

/-- **Uniform Bollobás Set-Pairs Bound**: if `(A, B)` is a cross-separated pair system with
`#(A i) ≤ a` and `#(B i) ≤ b` for all `i`, then `Fintype.card ι ≤ (a + b).choose a`. -/
theorem bollobas_uniform_card_le_choose {α ι : Type*} [DecidableEq α] [Fintype ι]
    {A B : ι → Finset α} {a b : ℕ}
    (h : IsCrossSeparatedPairs A B)
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) ≤ b) :
    Fintype.card ι ≤ (a + b).choose a := by
  have hbol := bollobas_setPairs_sum_inv_choose_le_one (𝕜 := ℚ) h
  have hpos : (0 : ℚ) < ((a + b).choose a : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right a b))
  have hle_sum :
      ∑ _i : ι, (((a + b).choose a : ℚ)⁻¹) ≤
        ∑ i : ι, (((#(A i) + #(B i)).choose #(A i) : ℚ)⁻¹) := by
    refine Finset.sum_le_sum (fun i _ ↦ ?_)
    have hci_pos : (0 : ℚ) < ((#(A i) + #(B i)).choose #(A i) : ℚ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))
    have hmono : ((#(A i) + #(B i)).choose #(A i) : ℚ) ≤ ((a + b).choose a : ℚ) := by
      exact_mod_cast choose_add_le_choose_add (hA i) (hB i)
    exact inv_anti₀ hci_pos hmono
  have h1 : (Fintype.card ι : ℚ) * ((a + b).choose a : ℚ)⁻¹ ≤ 1 := by
    have hsum : ∑ _i : ι, (((a + b).choose a : ℚ)⁻¹) =
        (Fintype.card ι : ℚ) * ((a + b).choose a : ℚ)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have h2 : (Fintype.card ι : ℚ) ≤ ((a + b).choose a : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
    rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one, one_mul] at hmul
  exact_mod_cast h2

/-- **Uniform Bollobás Equality Attainment**: on `Fin (a + b)`, pairing every `a`-subset with
its complement yields a cross-separated system of cardinality `(a + b).choose a`. -/
theorem bollobas_uniform_attains (a b : ℕ) :
    let ι := ↥((Finset.univ : Finset (Fin (a + b))).powersetCard a)
    ∃ A B : ι → Finset (Fin (a + b)),
      IsCrossSeparatedPairs A B ∧
      (∀ i, #(A i) = a) ∧
      (∀ i, #(B i) = b) ∧
      Fintype.card ι = (a + b).choose a := by
  dsimp only
  refine ⟨fun i ↦ i.1, fun i ↦ (Finset.univ : Finset (Fin (a + b))) \ i.1, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i ↦ Finset.disjoint_sdiff, fun i j hij ↦ ?_⟩
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    have hi : #i.1 = a := (Finset.mem_powersetCard.mp i.2).2
    have hj : #j.1 = a := (Finset.mem_powersetCard.mp j.2).2
    have hnot : ¬ (i.1 ⊆ j.1) := fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨x, hxi, hxj⟩ := Finset.not_subset.mp hnot
    exact ⟨x, Finset.mem_inter.mpr ⟨hxi, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxj⟩⟩⟩
  · intro i
    exact (Finset.mem_powersetCard.mp i.2).2
  · intro i
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      (Finset.mem_powersetCard.mp i.2).2, Nat.add_sub_cancel_left]
  · rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Helper identity: summing `p ^ #S * (1 - p) ^ #(U \ S)` over all subsets `S ⊆ U` equals `1`. -/
private lemma sum_powerset_binomial_weight {α 𝕜 : Type*} [DecidableEq α] [CommRing 𝕜]
    (U : Finset α) (p : 𝕜) :
    ∑ S ∈ U.powerset, p ^ #S * (1 - p) ^ #(U \ S) = 1 := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ S ∈ U.powerset, p ^ #S * (1 - p) ^ #(insert a U \ S) =
          (1 - p) * ∑ S ∈ U.powerset, p ^ #S * (1 - p) ^ #(U \ S) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S hS ↦ ?_)
        have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
        have haUS : a ∉ U \ S := fun h ↦ ha (Finset.mem_sdiff.mp h).1
        rw [Finset.insert_sdiff_of_notMem U haS, Finset.card_insert_of_notMem haUS, pow_succ]
        ring
      have h2 : ∑ S ∈ U.powerset.image (insert a), p ^ #S * (1 - p) ^ #(insert a U \ S) =
          p * ∑ S ∈ U.powerset, p ^ #S * (1 - p) ^ #(U \ S) := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun S hS ↦ ?_)
          have haS : a ∉ S := fun h ↦ ha (Finset.mem_powerset.mp hS h)
          have hsd : insert a U \ insert a S = U \ S := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
            exact ⟨fun ⟨hx, hne, hS⟩ ↦ ⟨hx.resolve_left hne, hS⟩,
              fun ⟨hU, hS⟩ ↦ ⟨Or.inr hU, fun h ↦ ha (h ▸ hU), hS⟩⟩
          rw [Finset.card_insert_of_notMem haS, hsd, pow_succ]
          ring
        · intro S₁ hS₁ S₂ hS₂ hEq
          have ha1 : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp hS₁ h)
          have ha2 : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp hS₂ h)
          rw [← Finset.erase_insert ha1, ← Finset.erase_insert ha2, hEq]
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro S hS hSim
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hSim
      exact ha (Finset.mem_powerset.mp hS (Finset.mem_insert_self a T))

/-- **Tuza's Skew Set-Pairs Inequality**: if `(A, B)` is an ordered skew-separated pair system
(`A i ∩ B i = ∅` and `(A i ∩ B j).Nonempty` for all `i < j`), then for every `p ∈ [0, 1]` in
a linearly ordered commutative ring `𝕜`, `∑ i, p ^ #(A i) * (1 - p) ^ #(B i) ≤ 1`. -/
theorem tuza_skew_setPairs_sum_pow_le_one
    {α ι 𝕜 : Type*} [DecidableEq α] [Fintype ι] [LinearOrder ι]
    [CommRing 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {A B : ι → Finset α} (h : IsSkewSeparatedPairs A B)
    {p : 𝕜} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ i : ι, p ^ #(A i) * (1 - p) ^ #(B i) ≤ 1 := by
  let U : Finset α := Finset.univ.biUnion (fun i ↦ A i ∪ B i)
  let w : Finset α → 𝕜 := fun S ↦ p ^ #S * (1 - p) ^ #(U \ S)
  let E : ι → Finset (Finset α) := fun i ↦
    U.powerset.filter (fun S ↦ A i ⊆ S ∧ Disjoint (B i) S)
  have hE_disj : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint E := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro S hSi hSj
    rw [Finset.mem_filter] at hSi hSj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨x, hx⟩ := h.2 hlt
      exact Finset.disjoint_left.mp hSj.2.2 (Finset.mem_inter.mp hx).2
        (hSi.2.1 (Finset.mem_inter.mp hx).1)
    · obtain ⟨x, hx⟩ := h.2 hgt
      exact Finset.disjoint_left.mp hSi.2.2 (Finset.mem_inter.mp hx).2
        (hSj.2.1 (Finset.mem_inter.mp hx).1)
  have hE_sum : ∀ i : ι, ∑ S ∈ E i, w S = p ^ #(A i) * (1 - p) ^ #(B i) := by
    intro i
    let V : Finset α := U \ (A i ∪ B i)
    have hAsub : A i ⊆ U := fun x hx ↦
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left (B i) hx⟩
    have hBsub : B i ⊆ U := fun x hx ↦
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right (A i) hx⟩
    have hdisjAV : ∀ T ⊆ V, Disjoint (A i) T := fun T hTV ↦ Finset.disjoint_left.mpr
      (fun x hxA hxT ↦ (Finset.mem_sdiff.mp (hTV hxT)).2 (Finset.mem_union_left (B i) hxA))
    have hE_eq : E i = V.powerset.image (A i ∪ ·) := by
      ext S
      simp only [E, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨hSU, hAS, hBS⟩
        refine ⟨S \ A i, fun x hx ↦ Finset.mem_sdiff.mpr ⟨hSU (Finset.mem_sdiff.mp hx).1,
          fun hu ↦ (Finset.mem_union.mp hu).elim (Finset.mem_sdiff.mp hx).2
            (fun hxB ↦ Finset.disjoint_left.mp hBS hxB (Finset.mem_sdiff.mp hx).1)⟩,
          Finset.union_sdiff_of_subset hAS⟩
      · rintro ⟨T, hTV, rfl⟩
        exact ⟨Finset.union_subset hAsub (hTV.trans Finset.sdiff_subset), Finset.subset_union_left,
          Finset.disjoint_union_right.mpr ⟨(h.1 i).symm, Finset.disjoint_left.mpr
            (fun x hxB hxT ↦ (Finset.mem_sdiff.mp (hTV hxT)).2 (Finset.mem_union_right (A i) hxB))⟩⟩
    rw [hE_eq, Finset.sum_image]
    · have hrewrite : ∑ T ∈ V.powerset, w (A i ∪ T) =
          (p ^ #(A i) * (1 - p) ^ #(B i)) * ∑ T ∈ V.powerset, p ^ #T * (1 - p) ^ #(V \ T) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T hT ↦ ?_)
        have hTV : T ⊆ V := Finset.mem_powerset.mp hT
        have hdBVT : Disjoint (B i) (V \ T) := Finset.disjoint_left.mpr (fun x hxB hx ↦
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 (Finset.mem_union_right (A i) hxB))
        have hUsdiff : U \ (A i ∪ T) = B i ∪ (V \ T) := by
          ext x
          simp only [V, Finset.mem_sdiff, Finset.mem_union, not_or]
          constructor
          · rintro ⟨hxU, hxA, hxT⟩
            by_cases hxB : x ∈ B i
            · exact Or.inl hxB
            · exact Or.inr ⟨⟨hxU, hxA, hxB⟩, hxT⟩
          · rintro (hxB | ⟨⟨hxU, hxA, _⟩, hxT⟩)
            · exact ⟨hBsub hxB, fun hxA ↦ Finset.disjoint_left.mp (h.1 i) hxA hxB,
                fun hxT ↦ (Finset.mem_sdiff.mp (hTV hxT)).2 (Finset.mem_union_right (A i) hxB)⟩
            · exact ⟨hxU, hxA, hxT⟩
        dsimp only [w]
        rw [Finset.card_union_of_disjoint (hdisjAV T hTV), hUsdiff,
          Finset.card_union_of_disjoint hdBVT, pow_add, pow_add]
        ring
      rw [hrewrite, sum_powerset_binomial_weight V p, mul_one]
    · intro T₁ hT₁ T₂ hT₂ hEq
      rw [← Finset.union_sdiff_cancel_left (hdisjAV T₁ (Finset.mem_powerset.mp hT₁)),
        ← Finset.union_sdiff_cancel_left (hdisjAV T₂ (Finset.mem_powerset.mp hT₂))]
      exact congrArg (· \ A i) hEq
  calc
    ∑ i : ι, p ^ #(A i) * (1 - p) ^ #(B i)
        = ∑ i : ι, ∑ S ∈ E i, w S := Finset.sum_congr rfl (fun i _ ↦ (hE_sum i).symm)
    _ = ∑ S ∈ Finset.univ.biUnion E, w S :=
          (Finset.sum_biUnion (fun i hi j hj hij ↦ hE_disj hi hj hij)).symm
    _ ≤ ∑ S ∈ U.powerset, w S := Finset.sum_le_sum_of_subset_of_nonneg
          (fun S hS ↦ (Finset.mem_filter.mp (Finset.mem_biUnion.mp hS).choose_spec.2).1)
          (fun S _ _ ↦ mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _))
    _ = 1 := sum_powerset_binomial_weight U p

/-- Non-vacuity and separation witness for `IsSkewSeparatedPairs` vs. `IsCrossSeparatedPairs`:
on `Fin 2`, there is a 3-pair ordered skew-separated system that is not cross-separated and
exceeds the symmetric Bollobás reciprocal-binomial sum bound `1` (showing why Tuza's weighted
inequality is the sharp nonuniform skew bound). -/
theorem exists_skew_not_crossSeparated_witness :
    ∃ A B : Fin 3 → Finset (Fin 2),
      IsSkewSeparatedPairs A B ∧
      ¬ IsCrossSeparatedPairs A B ∧
      (1 : ℚ) < ∑ i : Fin 3, (((#(A i) + #(B i)).choose #(A i) : ℚ)⁻¹) := by
  let A : Fin 3 → Finset (Fin 2) := ![{0, 1}, {0}, ∅]
  let B : Fin 3 → Finset (Fin 2) := ![∅, {1}, {0, 1}]
  refine ⟨A, B, ⟨fun i ↦ by fin_cases i <;> decide,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide⟩,
    fun hcross ↦
      absurd (hcross.2 (i := (1 : Fin 3)) (j := (0 : Fin 3)) (by decide)) (by decide), ?_⟩
  norm_num [Fin.sum_univ_three, A, B]

end Finset.ExtremalSetToolkit

end
