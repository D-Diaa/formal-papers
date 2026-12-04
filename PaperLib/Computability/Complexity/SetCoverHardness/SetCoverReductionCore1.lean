module

public import PaperLib.Computability.Complexity.SetCoverHardness.ParallelRepetition
public import PaperLib.Computability.Complexity.SetCoverHardness.HypercubePartition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic

/-!
# Optimal `(1 - ε) ln n` Inapproximability Reduction from 3SAT to Set Cover

This module formalizes the reduction from 3SAT (via gap-amplified Label Cover) to Set Cover
achieving the sharp `(1 - ε) ln N` inapproximability threshold, where `N` is the universe size
of the resulting Set Cover instance.

## Main Results

1. `exists_collisionFreeSound_partitionSystem`: Probabilistic existence (via finite counting) of
   a `d`-collision-free-sound partition system `PS : PartitionSystem (Fin N₀) L k` whenever
   `(L * k + 1)^d * (1 - (1 - 1/k)^d)^{N₀} < 1`.
2. `labelCoverToSetCover_completeness` and `labelCoverToSetCover_soundness`: Completeness and
   soundness of the Set Cover reduction `labelCoverToSetCover P PS` from any projection game `P`
   with uniform left marginal.
3. `labelCoverToSetCover_inapproximability`: For any `ε ∈ (0, 1)`, explicit parameters `k, d, N₀`
   and a partition system `PS : PartitionSystem (Fin N₀) L k` yielding a `(1 - ε) ln N` Set Cover
   gap from low-soundness Label Cover.
4. `satToSetCover_completeness` and `satToSetCover_inapproximability`: Composition with the
   `r`-fold parallel repetition of the clause-variable projection game for 3SAT, mapping
   satisfiable formulas to Set Cover instances of optimum `≤ m^r` and low-value instances to
   Set Cover instances with optimum `> (1 - ε) ln N · m^r`.
-/

@[expose] public section

namespace PaperLib.Computability.Complexity.SetCoverHardness.SetCoverReduction

open PaperLib.Computability.Complexity.SetCoverHardness.ParallelRepetition
open PaperLib.Computability.Complexity.SetCoverHardness.HypercubePartition
open scoped BigOperators

/-! ### Section 1: Abstract Set Cover Instances -/

/-- A finite Set Cover instance consisting of a universe `U` and a family of subsets
indexed by `I`. -/
structure SetCoverInstance (U I : Type*) [Fintype U] [DecidableEq U]
    [Fintype I] [DecidableEq I] where
  /-- The family of subsets of `U` indexed by `I`. -/
  sets : I → Finset U

namespace SetCoverInstance

variable {U I : Type*} [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]

/-- A subcollection `C : Finset I` is a valid cover if every element of `U` belongs to at least
one set indexed by `C`. -/
def IsCover (S : SetCoverInstance U I) (C : Finset I) : Prop :=
  ∀ u : U, ∃ i ∈ C, u ∈ S.sets i

/-- The minimum cardinality of a valid cover of `S` (or `0` if no cover exists). -/
noncomputable def opt (S : SetCoverInstance U I) : ℕ :=
  sInf { m : ℕ | ∃ C : Finset I, S.IsCover C ∧ C.card = m }

/-- Any valid cover gives an upper bound on `S.opt`. -/
lemma opt_le_of_isCover (S : SetCoverInstance U I) {C : Finset I} (hC : S.IsCover C) :
    S.opt ≤ C.card :=
  Nat.sInf_le ⟨C, hC, rfl⟩

/-- If every valid cover has size at least `m` (and at least one cover exists), then
`m ≤ S.opt`. -/
lemma le_opt_of_forall_isCover (S : SetCoverInstance U I) {m : ℕ}
    (hex : ∃ C : Finset I, S.IsCover C) (h : ∀ C : Finset I, S.IsCover C → m ≤ C.card) :
    m ≤ S.opt := by
  obtain ⟨C, hC⟩ := hex
  exact le_csInf ⟨C.card, C, hC, rfl⟩ fun _ ⟨C', hC', hcard⟩ => hcard ▸ h C' hC'

/-- Whenever a valid cover exists, `S.opt` is attained by some valid cover. -/
lemma exists_isCover_card_eq_opt (S : SetCoverInstance U I) (hex : ∃ C : Finset I, S.IsCover C) :
    ∃ C : Finset I, S.IsCover C ∧ C.card = S.opt := by
  obtain ⟨C, hC⟩ := hex
  exact Nat.sInf_mem (s := { m : ℕ | ∃ C : Finset I, S.IsCover C ∧ C.card = m }) ⟨C.card, C, hC,
      rfl⟩

end SetCoverInstance

/-! ### Section 2: Collision-Free-Sound Partition Systems -/

/-- A partition system `P` is `d`-collision-free-sound if every collision-free cover of `U`
has cardinality strictly greater than `d`. -/
def IsCollisionFreeSound {U : Type*} {L k : ℕ}
    (P : PartitionSystem U L k) (d : ℕ) : Prop :=
  ∀ C : Finset (Fin L × Fin k), P.IsCover C → PartitionSystem.CollisionFree C → d + 1 ≤ C.card

/-- The number of subsets of a finite type `α` of cardinality at most `d` is at most
`(Fintype.card α + 1) ^ d`. -/
lemma card_finsets_le_size {α : Type*} [Fintype α] (d : ℕ) :
    (Finset.univ.powerset.filter fun C : Finset α => C.card ≤ d).card ≤
      (Fintype.card α + 1) ^ d := by
  classical
  induction d with
  | zero =>
    have hsub : (Finset.univ.powerset.filter fun C : Finset α => C.card ≤ 0) ⊆ {∅} := by
      intro C hC
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Nat.le_zero, Finset.card_eq_zero] at hC
      simp [hC]
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ d ih =>
    let f : Option α × Finset α → Finset α := fun p =>
      match p.1 with
      | none => p.2
      | some a => insert a p.2
    have hsub :
        (Finset.univ.powerset.filter fun C : Finset α => C.card ≤ d + 1) ⊆
          ((Finset.univ : Finset (Option α)) ×ˢ
            (Finset.univ.powerset.filter fun C : Finset α => C.card ≤ d)).image f := by
      intro C hC
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hC
      rw [Finset.mem_image]
      by_cases hd : C.card ≤ d
      · exact ⟨(none, C), by simp [hd], rfl⟩
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
        refine ⟨(some a, C.erase a), ?_, Finset.insert_erase ha⟩
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
          Finset.mem_powerset, Finset.subset_univ]
        have := Finset.card_erase_of_mem ha
        omega
    calc
      (Finset.univ.powerset.filter fun C : Finset α => C.card ≤ d + 1).card
          ≤ (((Finset.univ : Finset (Option α)) ×ˢ
              (Finset.univ.powerset.filter fun C : Finset α => C.card ≤ d)).image f).card :=
            Finset.card_le_card hsub
      _ ≤ ((Finset.univ : Finset (Option α)) ×ˢ
            (Finset.univ.powerset.filter fun C : Finset α => C.card ≤ d)).card :=
            Finset.card_image_le
      _ = (Finset.univ : Finset (Option α)).card *
            (Finset.univ.powerset.filter fun C : Finset α => C.card ≤ d).card :=
            Finset.card_product _ _
      _ = (Fintype.card α + 1) *
            (Finset.univ.powerset.filter fun C : Finset α => C.card ≤ d).card := by
            simp [Fintype.card_option]
      _ ≤ (Fintype.card α + 1) * (Fintype.card α + 1) ^ d := Nat.mul_le_mul_left _ ih
      _ = (Fintype.card α + 1) ^ (d + 1) := by ring

/-- For a collision-free subset `C ⊆ Fin L × Fin k`, the number of functions `g : Fin L → Fin k`
avoiding every `(i, j) ∈ C` is `(k - 1) ^ C.card * k ^ (L - C.card)`. -/
lemma card_avoiding_colorings {L k : ℕ} (C : Finset (Fin L × Fin k))
    (hcf : PartitionSystem.CollisionFree C) :
    (Finset.univ.filter fun g : Fin L → Fin k => ∀ p ∈ C, g p.1 ≠ p.2).card =
      (k - 1) ^ C.card * k ^ (L - C.card) := by
  have hinj : Set.InjOn Prod.fst (C : Set (Fin L × Fin k)) := by
    intro p₁ h₁ p₂ h₂ h
    by_contra hne
    have hsub : ({p₁, p₂} : Finset _) ⊆ C.filter fun p => p.1 = p₁.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp h₁, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp h₂, h.symm⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcard
    rw [PartitionSystem.collisionFree_iff] at hcf
    have := hcf p₁.1
    omega
  let S : Finset (Fin L) := C.image Prod.fst
  have hScard : S.card = C.card := Finset.card_image_of_injOn hinj
  let allowed : Fin L → Finset (Fin k) :=
    fun i => Finset.univ.filter fun j => ∀ p ∈ C, p.1 = i → j ≠ p.2
  have hset : (Finset.univ.filter fun g : Fin L → Fin k => ∀ p ∈ C, g p.1 ≠ p.2) =
      Fintype.piFinset allowed := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, allowed]
    exact ⟨fun h i p hp hi => hi ▸ h p hp, fun h p hp => h p.1 p hp rfl⟩
  rw [hset, Fintype.card_piFinset, ← Finset.prod_mul_prod_compl S]
  have hS : ∀ i ∈ S, (allowed i).card = k - 1 := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    have hall : allowed p.1 = Finset.univ.erase p.2 := by
      ext j
      simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      refine ⟨fun h => h p hp rfl, fun hj q hq hqp => ?_⟩
      have hpeq : p = q := hinj hp hq hqp.symm
      exact hpeq ▸ hj
    rw [hall, Finset.card_erase_of_mem (Finset.mem_univ p.2), Finset.card_fin]
  have hSc : ∀ i ∈ Sᶜ, (allowed i).card = k := by
    intro i hi
    rw [Finset.mem_compl] at hi
    have hall : allowed i = Finset.univ := by
      ext j
      simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro p hp hpi
      exact absurd (Finset.mem_image.mpr ⟨p, hp, hpi⟩) hi
    rw [hall, Finset.card_fin]
  rw [Finset.prod_congr rfl hS, Finset.prod_congr rfl hSc,
    Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin, hScard]

/-- For a collision-free subset `C ⊆ Fin L × Fin k` of size at most `d`, the number of
partition systems on `Fin N₀` covered by `C` is at most
`k ^ (L * N₀) * (1 - (1 - 1 / k) ^ d) ^ N₀`. -/
lemma card_covering_partitionSystems_le {L k d N₀ : ℕ} (hk : 2 ≤ k)
    (C : Finset (Fin L × Fin k)) (hcf : PartitionSystem.CollisionFree C) (hC : C.card ≤ d) :
    ((Finset.univ.filter fun c : Fin L → Fin N₀ → Fin k =>
        ∀ u : Fin N₀, ∃ p ∈ C, c p.1 u = p.2).card : ℝ) ≤
      ((k : ℝ) ^ (L * N₀)) * (1 - (1 - 1 / (k : ℝ)) ^ d) ^ N₀ := by
  let S : Finset (Fin L → Fin k) :=
    Finset.univ.filter fun g => ∃ p ∈ C, g p.1 = p.2
  let A : Finset (Fin L → Fin k) :=
    Finset.univ.filter fun g => ∀ p ∈ C, g p.1 ≠ p.2
  have hcard :
      (Finset.univ.filter fun c : Fin L → Fin N₀ → Fin k =>
        ∀ u : Fin N₀, ∃ p ∈ C, c p.1 u = p.2).card = S.card ^ N₀ := by
    have hbij :
        (Finset.univ.filter fun c : Fin L → Fin N₀ → Fin k =>
          ∀ u : Fin N₀, ∃ p ∈ C, c p.1 u = p.2).card =
          (Fintype.piFinset (fun _ : Fin N₀ => S)).card := by
      refine Finset.card_bij (fun c _ u i => c i u) ?_ ?_ ?_
      · intro c hc
        simp only [Fintype.mem_piFinset, S, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact hc
      · intro c₁ _ c₂ _ h
        funext i u
        exact congr_fun (congr_fun h u) i
      · intro f hf
        refine ⟨fun i u => f u i, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Fintype.mem_piFinset, S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact hf
    rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hSA : S.card + A.card = k ^ L := by
    have hdisj : Disjoint S A := by
      rw [Finset.disjoint_filter]
      intro g _ h1 h2
      obtain ⟨p, hp, hgp⟩ := h1
      exact h2 p hp hgp
    have hunion : S ∪ A = Finset.univ := by
      ext g
      simp only [S, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h : ∀ p ∈ C, g p.1 ≠ p.2
      · exact Or.inr h
      · push Not at h
        exact Or.inl h
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hSA_real : (S.card : ℝ) + (A.card : ℝ) = (k : ℝ) ^ L := by
    exact_mod_cast hSA
  have hA : A.card = (k - 1) ^ C.card * k ^ (L - C.card) :=
    card_avoiding_colorings C hcf
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (by omega : 0 < k)
  have h1 : 1 - 1 / (k : ℝ) = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    field_simp [hk_pos.ne']
  have hA_ge : (k : ℝ) ^ L * (1 - 1 / (k : ℝ)) ^ C.card ≤ (A.card : ℝ) := by
    rw [hA, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, h1, div_pow]
    have hk_pow_pos : (0 : ℝ) < (k : ℝ) ^ C.card := pow_pos hk_pos _
    rw [mul_div_assoc', div_le_iff₀ hk_pow_pos, mul_assoc, ← pow_add]
    have hle : L ≤ L - C.card + C.card := by omega
    have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    calc (k : ℝ) ^ L * ((k - 1 : ℕ) : ℝ) ^ C.card
        = ((k - 1 : ℕ) : ℝ) ^ C.card * (k : ℝ) ^ L := mul_comm _ _
      _ ≤ ((k - 1 : ℕ) : ℝ) ^ C.card * (k : ℝ) ^ (L - C.card + C.card) := by
          gcongr
  have hpow : (1 - 1 / (k : ℝ)) ^ d ≤ (1 - 1 / (k : ℝ)) ^ C.card := by
    apply pow_le_pow_of_le_one
    · rw [h1]; positivity
    · linarith [show (0 : ℝ) < 1 / (k : ℝ) by positivity]
    · exact hC
  have hS_le : (S.card : ℝ) ≤ (k : ℝ) ^ L * (1 - (1 - 1 / (k : ℝ)) ^ d) := by
    have : (k : ℝ) ^ L * (1 - 1 / (k : ℝ)) ^ d ≤ (A.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hpow (pow_nonneg hk_pos.le L)) hA_ge
    linarith
  rw [hcard, Nat.cast_pow]
  calc (S.card : ℝ) ^ N₀
      ≤ ((k : ℝ) ^ L * (1 - (1 - 1 / (k : ℝ)) ^ d)) ^ N₀ :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hS_le N₀
    _ = (k : ℝ) ^ (L * N₀) * (1 - (1 - 1 / (k : ℝ)) ^ d) ^ N₀ := by
        rw [mul_pow, ← pow_mul]

/-- Probabilistic existence of a `d`-collision-free-sound partition system on `Fin N₀` via finite
counting and the union bound. -/
theorem exists_collisionFreeSound_partitionSystem (L k d N₀ : ℕ)
    (hk : 2 ≤ k)
    (hbound : ((L * k + 1 : ℝ) ^ d) * (1 - (1 - 1 / (k : ℝ)) ^ d) ^ N₀ < 1) :
    ∃ P : PartitionSystem (Fin N₀) L k, IsCollisionFreeSound P d := by
  classical
  let badSets : Finset (Finset (Fin L × Fin k)) :=
    Finset.univ.powerset.filter fun C => C.card ≤ d ∧ PartitionSystem.CollisionFree C
  let badColorings : Finset (Fin L → Fin N₀ → Fin k) :=
    Finset.univ.filter fun c => ∃ C ∈ badSets, ∀ u : Fin N₀, ∃ p ∈ C, c p.1 u = p.2
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h1 : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk_ge (le_of_lt hk_pos)
    linarith
  have h2 : (1 - 1 / (k : ℝ)) ^ d ≤ 1 := pow_le_one₀ h1 (sub_le_self 1 (by positivity))
  have h3 : (0 : ℝ) ≤ (1 - (1 - 1 / (k : ℝ)) ^ d) ^ N₀ := pow_nonneg (by linarith) N₀
  have hbadSets_card : badSets.card ≤ (L * k + 1) ^ d := by
    calc badSets.card
        ≤ (Finset.univ.powerset.filter fun C : Finset (Fin L × Fin k) => C.card ≤ d).card := by
          apply Finset.card_le_card
          intro C hC
          simp only [badSets, Finset.mem_filter] at hC ⊢
          exact ⟨hC.1, hC.2.1⟩
      _ ≤ (Fintype.card (Fin L × Fin k) + 1) ^ d := card_finsets_le_size d
      _ = (L * k + 1) ^ d := by simp [Fintype.card_prod, Fintype.card_fin]
  have hbadSets_real : (badSets.card : ℝ) ≤ ((L * k + 1 : ℝ) ^ d) := by
    exact_mod_cast hbadSets_card
  have hbad_le : (badColorings.card : ℝ) ≤
      (badSets.card : ℝ) * (((k : ℝ) ^ (L * N₀)) * (1 - (1 - 1 / (k : ℝ)) ^ d) ^ N₀) := by
    have hsub : badColorings ⊆ badSets.biUnion fun C =>
        Finset.univ.filter fun c : Fin L → Fin N₀ → Fin k =>
          ∀ u : Fin N₀, ∃ p ∈ C, c p.1 u = p.2 := by
      intro c hc
      simp only [badColorings, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨C, hC, hcov⟩ := hc
      exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcov⟩⟩
    have hcard : badColorings.card ≤
        ∑ C ∈ badSets, (Finset.univ.filter fun c : Fin L → Fin N₀ → Fin k =>
          ∀ u : Fin N₀, ∃ p ∈ C, c p.1 u = p.2).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc (badColorings.card : ℝ)
        ≤ ∑ C ∈ badSets, ((Finset.univ.filter fun c : Fin L → Fin N₀ → Fin k =>
            ∀ u : Fin N₀, ∃ p ∈ C, c p.1 u = p.2).card : ℝ) := by exact_mod_cast hcard
      _ ≤ ∑ _C ∈ badSets, (((k : ℝ) ^ (L * N₀)) * (1 - (1 - 1 / (k : ℝ)) ^ d) ^ N₀) := by
          apply Finset.sum_le_sum
          intro C hC
          simp only [badSets, Finset.mem_filter] at hC
          exact card_covering_partitionSystems_le hk C hC.2.2 hC.2.1
      _ = (badSets.card : ℝ) * (((k : ℝ) ^ (L * N₀)) * (1 - (1 - 1 / (k : ℝ)) ^ d) ^ N₀) := by
          simp
  have hlt_real : (badColorings.card : ℝ) < (k : ℝ) ^ (L * N₀) := by
    calc (badColorings.card : ℝ)
        ≤ (badSets.card : ℝ) * (((k : ℝ) ^ (L * N₀)) * (1 - (1 - 1 / (k : ℝ)) ^ d) ^ N₀) :=
          hbad_le
      _ ≤ ((L * k + 1 : ℝ) ^ d) * (((k : ℝ) ^ (L * N₀)) * (1 - (1 - 1 / (k : ℝ)) ^ d) ^ N₀) := by
          gcongr
      _ = ((k : ℝ) ^ (L * N₀)) * (((L * k + 1 : ℝ) ^ d) * (1 - (1 - 1 / (k : ℝ)) ^ d) ^ N₀) := by
          ring
      _ < ((k : ℝ) ^ (L * N₀)) * 1 := mul_lt_mul_of_pos_left hbound (by positivity)
      _ = (k : ℝ) ^ (L * N₀) := mul_one _
  have hlt_nat : badColorings.card < (Finset.univ : Finset (Fin L → Fin N₀ → Fin k)).card := by
    have hcard_univ : (Finset.univ : Finset (Fin L → Fin N₀ → Fin k)).card = k ^ (L * N₀) := by
      simp [Fintype.card_fin, ← pow_mul, mul_comm]
    rw [hcard_univ]
    exact_mod_cast hlt_real
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
  refine ⟨c, fun C hcov hcf => ?_⟩
  by_contra hlt
  have hC : C.card ≤ d := by omega
  apply hc
  simp only [badColorings, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨C, ?_, ?_⟩
  · simp only [badSets, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ C, hC, hcf⟩
  · intro u
    exact (PartitionSystem.isCover_iff _ _).mp hcov u

/-- Explicit parameter selection for the sharp `(1 - ε) ln N` threshold: given `ε ∈ (0, 1)` and
dimensions `L, q₁, q₂ ≥ 1`, there exist `k ≥ 2`, `d ≥ 1`, `N₀ ≥ 1` satisfying both the
partition-system existence condition and the `(1 - ε) ln N` slack bound. -/
lemma exists_sharp_partitionSystem_params (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (L q₁ q₂ : ℕ) (hL : 1 ≤ L) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    ∃ (k d N₀ : ℕ), 2 ≤ k ∧ 1 ≤ d ∧ 1 ≤ N₀ ∧
      ((L * k + 1 : ℝ) ^ d) * (1 - (1 - 1 / (k : ℝ)) ^ d) ^ N₀ < 1 ∧
      (k : ℝ) * ((1 - ε) * Real.log ((q₂ * q₁ ^ k * N₀ : ℕ) : ℝ)) ≤
        (1 - ε / 4) * (d : ℝ) := by
  set k : ℕ := max 2 (Nat.ceil (4 / ε))
  have hk2 : 2 ≤ k := le_max_left 2 _
  have hk_ge : 4 / ε ≤ (k : ℝ) :=
    (Nat.le_ceil (4 / ε)).trans (Nat.cast_le.mpr (le_max_right 2 _))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hk_ratio : (1 - ε) * ((k : ℝ) / ((k : ℝ) - 1)) ≤ 1 - ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hk1_pos]
    have hεk : 4 ≤ ε * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk_ge hε0.le
      rwa [mul_div_cancel₀ _ hε0.ne'] at this
    nlinarith
  set C : ℝ := Real.log ((L : ℝ) * (k : ℝ) + 1)
  have hLk_gt : (1 : ℝ) < (L : ℝ) * (k : ℝ) + 1 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    nlinarith
  have hC_pos : 0 < C := Real.log_pos hLk_gt
  set Q : ℝ := ((q₂ * q₁ ^ k : ℕ) : ℝ)
  have hQ_pos : 0 < Q := Nat.cast_pos.mpr (Nat.mul_pos hq₂ (Nat.pow_pos hq₁))
  set A : ℝ := Q * C
  set B : ℝ := 2 * Q
  have hA_pos : 0 < A := mul_pos hQ_pos hC_pos
  have hB_pos : 0 < B := mul_pos two_pos hQ_pos
  set M : ℝ := 8 * (k : ℝ) * A / ε
  have hM_pos : 0 < M := by positivity
  set R : ℝ := (1 - ε) * (k : ℝ) * (B / M + Real.log M)
  set d : ℕ := max 1 (Nat.ceil (8 * R / ε))
  have hd1 : 1 ≤ d := le_max_left 1 _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hR_le : R ≤ (ε / 8) * (d : ℝ) := by
    have h1 : 8 * R / ε ≤ (d : ℝ) :=
      (Nat.le_ceil (8 * R / ε)).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ε / 8)
    have h3 : ε / 8 * (8 * R / ε) = R := by field_simp
    linarith
  set p : ℝ := (1 - 1 / (k : ℝ)) ^ d
  have hbase_pos : 0 < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one hk_pos]
    linarith
  have hbase_le : 1 - 1 / (k : ℝ) ≤ 1 := by
    have : 0 < 1 / (k : ℝ) := div_pos one_pos hk_pos
    linarith
  have hp_pos : 0 < p := pow_pos hbase_pos d
  have hp_le : p ≤ 1 := pow_le_one₀ hbase_pos.le hbase_le
  set x : ℝ := ((d : ℝ) * C + 1) / p
  have hx_pos : 0 < x := by positivity
  set N₀ : ℕ := Nat.ceil x
  have hN₀1 : 1 ≤ N₀ := Nat.ceil_pos.mpr hx_pos
  have hN₀_ge : x ≤ (N₀ : ℝ) := Nat.le_ceil x
  have hN₀_le : (N₀ : ℝ) ≤ ((d : ℝ) * C + 2) / p := by
    have hlt : (N₀ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
    have h1p : 1 ≤ 1 / p := (one_le_div hp_pos).mpr hp_le
    have : x + 1 ≤ x + 1 / p := by linarith
    have hsum : x + 1 / p = ((d : ℝ) * C + 2) / p := by
      simp only [x]
      ring
    linarith
  refine ⟨k, d, N₀, hk2, hd1, hN₀1, ?_, ?_⟩
  · have h1 : ((L : ℝ) * (k : ℝ) + 1) ^ d = Real.exp ((d : ℝ) * C) := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < (L : ℝ) * (k : ℝ) + 1),
        ← Real.exp_nat_mul]
    have h2 : (1 - p) ^ N₀ ≤ Real.exp (-((N₀ : ℝ) * p)) := by
      have hsub : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
      calc (1 - p) ^ N₀
          ≤ (Real.exp (-p)) ^ N₀ := pow_le_pow_left₀ (by linarith) hsub N₀
        _ = Real.exp ((N₀ : ℝ) * (-p)) := (Real.exp_nat_mul (-p) N₀).symm
        _ = Real.exp (-((N₀ : ℝ) * p)) := by ring_nf
    have h3 : (d : ℝ) * C + 1 ≤ (N₀ : ℝ) * p := by
      have := mul_le_mul_of_nonneg_right hN₀_ge hp_pos.le
      rwa [div_mul_cancel₀ _ hp_pos.ne'] at this
    calc ((L : ℝ) * (k : ℝ) + 1) ^ d * (1 - p) ^ N₀
        ≤ Real.exp ((d : ℝ) * C) * Real.exp (-((N₀ : ℝ) * p)) := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp ((d : ℝ) * C - (N₀ : ℝ) * p) := by
          rw [← Real.exp_add]; ring_nf
      _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  · have hcast : ((q₂ * q₁ ^ k * N₀ : ℕ) : ℝ) = Q * (N₀ : ℝ) := by
      simp only [Q]; push_cast; ring
    rw [hcast]
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
    have hQN_le : Q * (N₀ : ℝ) ≤ (A * (d : ℝ) + B) / p := by
      have := mul_le_mul_of_nonneg_left hN₀_le hQ_pos.le
      have hEq : Q * (((d : ℝ) * C + 2) / p) = (A * (d : ℝ) + B) / p := by
        simp only [A, B]; ring
      linarith
    have hy_pos : 0 < A * (d : ℝ) + B := by positivity
    have hlog_le : Real.log (Q * (N₀ : ℝ)) ≤ Real.log (A * (d : ℝ) + B) - Real.log p := by
      calc Real.log (Q * (N₀ : ℝ))
          ≤ Real.log ((A * (d : ℝ) + B) / p) :=
            Real.log_le_log (mul_pos hQ_pos hN₀_pos) hQN_le
        _ = Real.log (A * (d : ℝ) + B) - Real.log p :=
            Real.log_div hy_pos.ne' hp_pos.ne'
    have hlog_y : Real.log (A * (d : ℝ) + B) ≤
        (A / M) * (d : ℝ) + (B / M + Real.log M) := by
      have hdiv : A * (d : ℝ) + B = (A * (d : ℝ) + B) / M * M := by
        rw [div_mul_cancel₀ _ hM_pos.ne']
      rw [hdiv, Real.log_mul (div_pos hy_pos hM_pos).ne' hM_pos.ne']
      have hsub := Real.log_le_sub_one_of_pos (div_pos hy_pos hM_pos)
      have hring : (A * (d : ℝ) + B) / M = (A / M) * (d : ℝ) + B / M := by ring
      linarith
    have hneg_log_p : -Real.log p ≤ (d : ℝ) / ((k : ℝ) - 1) := by
      have hbase_eq : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by
        field_simp
      have hp_log : Real.log p = (d : ℝ) * Real.log (((k : ℝ) - 1) / (k : ℝ)) := by
        simp only [p, hbase_eq, Real.log_pow]
      have hinv : -Real.log (((k : ℝ) - 1) / (k : ℝ)) = Real.log ((k : ℝ) / ((k : ℝ) - 1)) := by
        rw [Real.log_div hk1_pos.ne' hk_pos.ne', Real.log_div hk_pos.ne' hk1_pos.ne']
        ring
      have hle : Real.log ((k : ℝ) / ((k : ℝ) - 1)) ≤ 1 / ((k : ℝ) - 1) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        have h2 : (k : ℝ) / ((k : ℝ) - 1) - 1 = 1 / ((k : ℝ) - 1) := by
          field_simp; ring
        linarith
      rw [hp_log, ← mul_neg, hinv]
      have := mul_le_mul_of_nonneg_left hle hd_pos.le
      rwa [mul_one_div] at this
    have hAM : (1 - ε) * (k : ℝ) * (A / M) ≤ ε / 8 := by
      have h1 : (k : ℝ) * (A / M) = ε / 8 := by
        simp only [M]
        field_simp
      nlinarith
    have hlog_total : Real.log (Q * (N₀ : ℝ)) ≤
        (A / M) * (d : ℝ) + (B / M + Real.log M) + (d : ℝ) / ((k : ℝ) - 1) := by
      linarith
    have hcoeff_nonneg : 0 ≤ (1 - ε) * (k : ℝ) := mul_nonneg (by linarith) hk_pos.le
    have hmul := mul_le_mul_of_nonneg_left hlog_total hcoeff_nonneg
    have hterm1 : (1 - ε) * (k : ℝ) * ((A / M) * (d : ℝ)) ≤ (ε / 8) * (d : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hAM hd_pos.le
      have h2 : (1 - ε) * (k : ℝ) * ((A / M) * (d : ℝ)) =
          (1 - ε) * (k : ℝ) * (A / M) * (d : ℝ) := by ring
      linarith
    have hterm3 : (1 - ε) * (k : ℝ) * ((d : ℝ) / ((k : ℝ) - 1)) ≤ (1 - ε / 2) * (d : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hk_ratio hd_pos.le
      have h2 : (1 - ε) * (k : ℝ) * ((d : ℝ) / ((k : ℝ) - 1)) =
          (1 - ε) * ((k : ℝ) / ((k : ℝ) - 1)) * (d : ℝ) := by ring
      linarith
    have hdist : (1 - ε) * (k : ℝ) *
        ((A / M) * (d : ℝ) + (B / M + Real.log M) + (d : ℝ) / ((k : ℝ) - 1)) =
        (1 - ε) * (k : ℝ) * ((A / M) * (d : ℝ)) + R +
        (1 - ε) * (k : ℝ) * ((d : ℝ) / ((k : ℝ) - 1)) := by
      simp only [R]; ring
    have hlhs : (k : ℝ) * ((1 - ε) * Real.log (Q * (N₀ : ℝ))) =
        (1 - ε) * (k : ℝ) * Real.log (Q * (N₀ : ℝ)) := by ring
    linarith

/-! ### Section 3: Label Cover to Set Cover Reduction -/

section LabelCoverReduction

variable {Q₁ Q₂ A₁ U : Type*} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
  [Fintype A₁] [DecidableEq A₁] [Fintype U] [DecidableEq U] {L k : ℕ}

/-- A projection game has uniform left marginal if every question `q₁ : Q₁` has total
distribution weight `1 / Fintype.card Q₁`. -/
def HasUniformLeftMarginal {A₂ : Type*} [Fintype A₂]
    (P : ProjectionGame Q₁ Q₂ A₁ A₂) : Prop :=
  ∀ q₁ : Q₁, ∑ q₂ : Q₂, P.dist (q₁, q₂) = 1 / (Fintype.card Q₁ : ℝ)

/-- The universe of the Set Cover instance constructed from a projection game `P` and a
partition system `PS`: triples `(q₂, qs, u)` where every `qs j` is a neighbor of `q₂` in the
support of `P.dist`. -/
def SCUniverse (P : ProjectionGame Q₁ Q₂ A₁ (Fin L)) (_PS : PartitionSystem U L k) : Type _ :=
  { x : Q₂ × (Fin k → Q₁) × U // ∀ j : Fin k, 0 < P.dist (x.2.1 j, x.1) }

noncomputable instance (P : ProjectionGame Q₁ Q₂ A₁ (Fin L)) (PS : PartitionSystem U L k) :
    Fintype (SCUniverse P PS) := by
  classical
  exact Subtype.fintype _

instance (P : ProjectionGame Q₁ Q₂ A₁ (Fin L)) (PS : PartitionSystem U L k) :
    DecidableEq (SCUniverse P PS) :=
  inferInstanceAs (DecidableEq { _x : Q₂ × (Fin k → Q₁) × U // _ })

/-- The Set Cover instance obtained by composing a projection game `P` with a partition system
`PS`. Sets are indexed by `(q₁, a₁) : Q₁ × A₁`, and the set for `(q₁, a₁)` covers `(q₂, qs, u)`
iff some coordinate `j` satisfies `qs j = q₁` and `u ∈ PS.part (P.proj q₁ q₂ a₁) j`. -/
noncomputable def labelCoverToSetCover (P : ProjectionGame Q₁ Q₂ A₁ (Fin L))
    (PS : PartitionSystem U L k) : SetCoverInstance (SCUniverse P PS) (Q₁ × A₁) where
  sets p := by
    classical
    exact Finset.univ.filter fun x : SCUniverse P PS =>
      ∃ j : Fin k, x.1.2.1 j = p.1 ∧ x.1.2.2 ∈ PS.part (P.proj p.1 x.1.1 p.2) j

omit [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq A₁] [DecidableEq U] in
/-- Upper bound on the universe size of `labelCoverToSetCover P PS`. -/
lemma card_scUniverse_le (P : ProjectionGame Q₁ Q₂ A₁ (Fin L)) (PS : PartitionSystem U L k) :
    Fintype.card (SCUniverse P PS) ≤ Fintype.card Q₂ * Fintype.card Q₁ ^ k * Fintype.card U := by
  calc Fintype.card (SCUniverse P PS)
      ≤ Fintype.card (Q₂ × (Fin k → Q₁) × U) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = Fintype.card Q₂ * Fintype.card Q₁ ^ k * Fintype.card U := by
        simp [Fintype.card_prod, Fintype.card_fin, mul_assoc]

omit [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq A₁] [DecidableEq U] in
/-- The universe of `labelCoverToSetCover P PS` is nonempty whenever `U` is nonempty. -/
lemma card_scUniverse_pos (P : ProjectionGame Q₁ Q₂ A₁ (Fin L)) (PS : PartitionSystem U L k)
    [Nonempty U] :
    1 ≤ Fintype.card (SCUniverse P PS) := by
  have hex : ∃ p : Q₁ × Q₂, 0 < P.dist p := by
    by_contra h
    push Not at h
    have hle : ∑ p : Q₁ × Q₂, P.dist p ≤ 0 :=
      Finset.sum_nonpos fun p _ => h p
    linarith [P.dist_sum_eq_one]
  obtain ⟨⟨q₁, q₂⟩, hpos⟩ := hex
  obtain ⟨u⟩ := ‹Nonempty U›
  have : Nonempty (SCUniverse P PS) :=
    ⟨⟨(q₂, fun _ => q₁, u), fun _ => hpos⟩⟩
  exact Fintype.card_pos

/-- Completeness of the Label Cover to Set Cover reduction: if `val P.toGame = 1`, then
`labelCoverToSetCover P PS` admits a cover of size `Fintype.card Q₁`, so its optimum is at most
`Fintype.card Q₁`. -/
theorem labelCoverToSetCover_completeness (P : ProjectionGame Q₁ Q₂ A₁ (Fin L))
    (PS : PartitionSystem U L k) (hval : val P.toGame = 1) :
    (labelCoverToSetCover P PS).opt ≤ Fintype.card Q₁ := by
  rw [val_eq_one_iff] at hval
  obtain ⟨f₁, f₂, hf⟩ := hval
  simp only [ProjectionGame.toGame, decide_eq_true_eq, Prod.forall] at hf
  let C : Finset (Q₁ × A₁) := Finset.univ.image fun q₁ => (q₁, f₁ q₁)
  have hcov : (labelCoverToSetCover P PS).IsCover C := by
    rintro ⟨⟨q₂, qs, u⟩, hx⟩
    let j : Fin k := PS (f₂ q₂) u
    refine ⟨(qs j, f₁ (qs j)), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_univ _, j, rfl, ?_⟩
    rw [hf (qs j) q₂ (hx j)]
    simp [j]
  exact ((labelCoverToSetCover P PS).opt_le_of_isCover hcov).trans
    (Finset.card_image_le.trans (by simp))

/-- Right marginal `p₂(q₂) = ∑ q₁, P.dist (q₁, q₂)` of a projection game. -/
def rightMarginal (P : ProjectionGame Q₁ Q₂ A₁ (Fin L)) (q₂ : Q₂) : ℝ :=
  ∑ q₁ : Q₁, P.dist (q₁, q₂)

/-- Conditional distribution `μ(q₂, q₁) = P.dist (q₁, q₂) / rightMarginal P q₂`. -/
noncomputable def condDist (P : ProjectionGame Q₁ Q₂ A₁ (Fin L)) (q₂ : Q₂) (q₁ : Q₁) : ℝ :=
  if 0 < rightMarginal P q₂ then P.dist (q₁, q₂) / rightMarginal P q₂ else 0

/-- Number of answers selected for `q₁` in a cover `C : Finset (Q₁ × A₁)`. -/
def coverWeight (C : Finset (Q₁ × A₁)) (q₁ : Q₁) : ℕ :=
  (C.filter fun p => p.1 = q₁).card

/-- For a fixed `q₂` and `i : Fin L`, the conditional probability that a random neighbor `q₁` of
`q₂` has `coverWeight C q₁ ≤ d` and some selected answer projecting to `i`. -/
noncomputable def projHitProb (P : ProjectionGame Q₁ Q₂ A₁ (Fin L)) (C : Finset (Q₁ × A₁))
    (d : ℕ) (q₂ : Q₂) (i : Fin L) : ℝ := by
  classical
  exact ∑ q₁ : Q₁, condDist P q₂ q₁ *
    (if coverWeight C q₁ ≤ d ∧ ∃ a₁ : A₁, (q₁, a₁) ∈ C ∧ P.proj q₁ q₂ a₁ = i then 1 else 0)

/-- If `C` covers `labelCoverToSetCover P PS`, `PS` is `d`-collision-free-sound, every `qs j`
lies in the support of `P.dist (·, q₂)`, and `∑ j, coverWeight C (qs j) ≤ d`, then there is a
pairwise collision `j₁ ≠ j₂` whose chosen answers project to the same label `i : Fin L`. -/
lemma induced_collision_of_cover (P : ProjectionGame Q₁ Q₂ A₁ (Fin L))
    (PS : PartitionSystem U L k) (C : Finset (Q₁ × A₁)) (d : ℕ)
    (hsound : IsCollisionFreeSound PS d)
    (hcov : (labelCoverToSetCover P PS).IsCover C)
    (q₂ : Q₂) (qs : Fin k → Q₁) (hsupp : ∀ j : Fin k, 0 < P.dist (qs j, q₂))
    (hwt : ∑ j : Fin k, coverWeight C (qs j) ≤ d) :
    ∃ (j₁ j₂ : Fin k) (i : Fin L), j₁ ≠ j₂ ∧
      (∃ a₁ : A₁, (qs j₁, a₁) ∈ C ∧ P.proj (qs j₁) q₂ a₁ = i) ∧
      (∃ a₂ : A₁, (qs j₂, a₂) ∈ C ∧ P.proj (qs j₂) q₂ a₂ = i) := by
  let C_sub : Finset (Fin L × Fin k) :=
    Finset.univ.biUnion fun j : Fin k =>
      (C.filter fun p => p.1 = qs j).image fun p => (P.proj (qs j) q₂ p.2, j)
  have hC_card : C_sub.card ≤ d := by
    calc C_sub.card
        ≤ ∑ j : Fin k, ((C.filter fun p => p.1 = qs j).image fun p =>
            (P.proj (qs j) q₂ p.2, j)).card := Finset.card_biUnion_le
      _ ≤ ∑ j : Fin k, (C.filter fun p => p.1 = qs j).card :=
          Finset.sum_le_sum fun j _ => Finset.card_image_le
      _ = ∑ j : Fin k, coverWeight C (qs j) := rfl
      _ ≤ d := hwt
  have hC_cov : PS.IsCover C_sub :=
    (PartitionSystem.isCover_iff_mem_part PS C_sub).mpr fun u => by
      obtain ⟨p, hpC, hp_cov⟩ := hcov ⟨(q₂, qs, u), hsupp⟩
      obtain ⟨j, hjq, hu⟩ := (Finset.mem_filter.mp hp_cov).2
      dsimp only at hjq hu
      refine ⟨(P.proj (qs j) q₂ p.2, j), ?_, ?_⟩
      · simp only [C_sub, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_filter]
        exact ⟨j, p, ⟨hpC, hjq.symm⟩, rfl⟩
      · dsimp only
        rw [hjq]
        exact hu
  have hmem : ∀ i j, (i, j) ∈ C_sub → ∃ a : A₁, (qs j, a) ∈ C ∧ P.proj (qs j) q₂ a = i := by
    intro i j hij
    simp only [C_sub, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_filter, Prod.mk.injEq] at hij
    obtain ⟨j', ⟨q₁, a⟩, ⟨hmemC, hq₁⟩, hproj, rfl⟩ := hij
    exact ⟨a, hq₁ ▸ hmemC, hproj⟩
  by_contra hno
  have huniq : ∀ p₁ ∈ C_sub, ∀ p₂ ∈ C_sub, p₁.1 = p₂.1 → p₁.2 = p₂.2 := by
    intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hi
    dsimp only at hi ⊢
    subst hi
    by_contra hne
    exact hno ⟨j₁, j₂, i₁, hne, hmem i₁ j₁ h₁, hmem i₁ j₂ h₂⟩
  have hcf : PartitionSystem.CollisionFree C_sub :=
    (PartitionSystem.collisionFree_iff C_sub).mpr fun i => by
      rw [Finset.card_le_one]
      intro p₁ h₁ p₂ h₂
      simp only [Finset.mem_filter] at h₁ h₂
      exact Prod.ext (h₁.2.trans h₂.2.symm) (huniq p₁ h₁.1 p₂ h₂.1 (h₁.2.trans h₂.2.symm))
  have hle := hsound C_sub hC_cov hcf
  omega

omit [DecidableEq Q₂] [DecidableEq A₁] in
/-- Under a uniform left marginal, the expected total weight `∑ j, coverWeight C (qs j)` of a
random `k`-tuple `(q₂, qs)` equals `k * C.card / Fintype.card Q₁`. -/
lemma expected_tuple_weight (P : ProjectionGame Q₁ Q₂ A₁ (Fin L)) (C : Finset (Q₁ × A₁))
    (hunif : HasUniformLeftMarginal P) :
    ∑ q₂ : Q₂, rightMarginal P q₂ *
      ∑ qs : Fin k → Q₁, (∏ j : Fin k, condDist P q₂ (qs j)) *
        (∑ j : Fin k, (coverWeight C (qs j) : ℝ)) =
      (k : ℝ) * (C.card : ℝ) / (Fintype.card Q₁ : ℝ) := by
  have hcard : ∑ q₁ : Q₁, coverWeight C q₁ = C.card := by
    simpa [coverWeight] using
      (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := C) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)).symm
  have hq₂ : ∀ q₂ : Q₂,
      rightMarginal P q₂ *
        ∑ qs : Fin k → Q₁, (∏ j : Fin k, condDist P q₂ (qs j)) *
          (∑ j : Fin k, (coverWeight C (qs j) : ℝ)) =
        (k : ℝ) * ∑ q₁ : Q₁, P.dist (q₁, q₂) * (coverWeight C q₁ : ℝ) := by
    intro q₂
    by_cases hpos : 0 < rightMarginal P q₂
    · have hsum1 : ∑ q₁ : Q₁, condDist P q₂ q₁ = 1 := by
        simp only [condDist, ite_eq_left hpos, ← Finset.sum_div]
        exact div_self hpos.ne'
      have hinner :
          ∑ qs : Fin k → Q₁, (∏ j : Fin k, condDist P q₂ (qs j)) *
            (∑ j : Fin k, (coverWeight C (qs j) : ℝ)) =
          (k : ℝ) * ∑ q₁ : Q₁, condDist P q₂ q₁ * (coverWeight C q₁ : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hfix : ∀ j : Fin k,
            ∑ qs : Fin k → Q₁, (∏ j' : Fin k, condDist P q₂ (qs j')) *
              (coverWeight C (qs j) : ℝ) =
            ∑ q₁ : Q₁, condDist P q₂ q₁ * (coverWeight C q₁ : ℝ) := by
          intro j
          let f : Fin k → Q₁ → ℝ := fun j' q₁ =>
            if j' = j then condDist P q₂ q₁ * (coverWeight C q₁ : ℝ)
            else condDist P q₂ q₁
          have hprod : ∀ qs : Fin k → Q₁,
              (∏ j' : Fin k, condDist P q₂ (qs j')) * (coverWeight C (qs j) : ℝ) =
                ∏ j' : Fin k, f j' (qs j') := by
            intro qs
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
            simp only [f, ↓reduceIte]
            rw [mul_right_comm]
            congr 1
            refine Finset.prod_congr rfl fun j' hj' => ?_
            rw [ite_eq_right (Finset.ne_of_mem_erase hj')]
          simp_rw [hprod]
          rw [← Fintype.prod_sum f, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
          have hrest : ∏ j' ∈ Finset.univ.erase j, ∑ q₁ : Q₁, f j' q₁ = 1 := by
            refine Finset.prod_eq_one fun j' hj' => ?_
            simp only [f, ite_eq_right (Finset.ne_of_mem_erase hj'), hsum1]
          simp only [hrest, mul_one, f, ↓reduceIte]
        simp_rw [hfix]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      rw [hinner, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      simp only [condDist, ite_eq_left hpos, ← mul_assoc, mul_div_cancel₀ _ hpos.ne']
    · have hnn : ∀ q₁ : Q₁, 0 ≤ P.dist (q₁, q₂) := fun q₁ => P.dist_nonneg (q₁, q₂)
      have hrm0 : rightMarginal P q₂ = 0 :=
        le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg fun q₁ _ => hnn q₁)
      have hdist0 : ∀ q₁ : Q₁, P.dist (q₁, q₂) = 0 := fun q₁ =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun q₁ _ => hnn q₁)).mp hrm0 q₁ (Finset.mem_univ q₁)
      simp [hrm0, hdist0]
  calc
    ∑ q₂ : Q₂, rightMarginal P q₂ *
        ∑ qs : Fin k → Q₁, (∏ j : Fin k, condDist P q₂ (qs j)) *
          (∑ j : Fin k, (coverWeight C (qs j) : ℝ))
      = ∑ q₂ : Q₂, (k : ℝ) * ∑ q₁ : Q₁, P.dist (q₁, q₂) * (coverWeight C q₁ : ℝ) :=
        Finset.sum_congr rfl fun q₂ _ => hq₂ q₂
    _ = (k : ℝ) * ∑ q₂ : Q₂, ∑ q₁ : Q₁, P.dist (q₁, q₂) * (coverWeight C q₁ : ℝ) := by
        rw [Finset.mul_sum]
    _ = (k : ℝ) * ∑ q₁ : Q₁, ∑ q₂ : Q₂, P.dist (q₁, q₂) * (coverWeight C q₁ : ℝ) := by
        rw [Finset.sum_comm]
    _ = (k : ℝ) * ∑ q₁ : Q₁, (∑ q₂ : Q₂, P.dist (q₁, q₂)) * (coverWeight C q₁ : ℝ) := by
        congr 1
        exact Finset.sum_congr rfl fun q₁ _ => (Finset.sum_mul ..).symm
    _ = (k : ℝ) * ∑ q₁ : Q₁, (1 / (Fintype.card Q₁ : ℝ)) * (coverWeight C q₁ : ℝ) := by
        congr 1
        exact Finset.sum_congr rfl fun q₁ _ => by rw [hunif q₁]
    _ = (k : ℝ) * ((1 / (Fintype.card Q₁ : ℝ)) * ∑ q₁ : Q₁, (coverWeight C q₁ : ℝ)) := by
        rw [← Finset.mul_sum]
    _ = (k : ℝ) * (C.card : ℝ) / (Fintype.card Q₁ : ℝ) := by
        rw [← Nat.cast_sum, hcard]
        ring

omit [DecidableEq Q₂] [DecidableEq A₁] in
/-- Finite-sum Markov lower bound on the probability that `∑ j, coverWeight C (qs j) ≤ d`. -/
lemma markov_low_weight_prob (P : ProjectionGame Q₁ Q₂ A₁ (Fin L)) (C : Finset (Q₁ × A₁))
    (d : ℕ) (c : ℝ) (hunif : HasUniformLeftMarginal P)
    (hC : (C.card : ℝ) ≤ c * (Fintype.card Q₁ : ℝ)) :
    1 - (k : ℝ) * c / ((d : ℝ) + 1) ≤
      ∑ q₂ : Q₂, rightMarginal P q₂ *
        ∑ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
            ∑ j : Fin k, coverWeight C (qs j) ≤ d),
          ∏ j : Fin k, condDist P q₂ (qs j) := by
  classical
  have hsum_rm : ∑ q₂ : Q₂, rightMarginal P q₂ = 1 := by
    simp only [rightMarginal]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact P.dist_sum_eq_one
  have hrm_nonneg : ∀ q₂ : Q₂, 0 ≤ rightMarginal P q₂ := fun q₂ =>
    Finset.sum_nonneg fun q₁ _ => P.dist_nonneg (q₁, q₂)
  have hcd_nonneg : ∀ q₂ q₁, 0 ≤ condDist P q₂ q₁ := fun q₂ q₁ => by
    unfold condDist
    split_ifs with h
    · exact div_nonneg (P.dist_nonneg (q₁, q₂)) h.le
    · exact le_rfl
  have hQ₁_pos : (0 : ℝ) < (Fintype.card Q₁ : ℝ) := by
    by_contra h
    have h0 : Fintype.card Q₁ = 0 := by
      have : (Fintype.card Q₁ : ℝ) ≤ 0 := not_lt.mp h
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    have : IsEmpty Q₁ := Fintype.card_eq_zero_iff.mp h0
    have : ∑ q₂ : Q₂, rightMarginal P q₂ = 0 := by
      simp [rightMarginal]
    linarith
  have hprod_sum : ∀ q₂ : Q₂,
      rightMarginal P q₂ * ∑ qs : Fin k → Q₁, ∏ j : Fin k, condDist P q₂ (qs j) =
        rightMarginal P q₂ := by
    intro q₂
    by_cases hpos : 0 < rightMarginal P q₂
    · have h1 : ∑ q₁ : Q₁, condDist P q₂ q₁ = 1 := by
        simp only [condDist, ite_eq_left hpos, ← Finset.sum_div]
        exact div_self hpos.ne'
      have h2 : ∑ qs : Fin k → Q₁, ∏ j : Fin k, condDist P q₂ (qs j) = 1 := by
        rw [← Fintype.prod_sum]
        simp [h1]
      rw [h2, mul_one]
    · have h0 : rightMarginal P q₂ = 0 := le_antisymm (not_lt.mp hpos) (hrm_nonneg q₂)
      simp [h0]
  have hsplit :
      (∑ q₂ : Q₂, rightMarginal P q₂ *
        ∑ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
          ∑ j : Fin k, coverWeight C (qs j) ≤ d), ∏ j : Fin k, condDist P q₂ (qs j)) +
      (∑ q₂ : Q₂, rightMarginal P q₂ *
        ∑ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
          ¬ ∑ j : Fin k, coverWeight C (qs j) ≤ d), ∏ j : Fin k, condDist P q₂ (qs j)) = 1 := by
    rw [← Finset.sum_add_distrib]
    have : ∀ q₂ : Q₂,
        rightMarginal P q₂ *
          ∑ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
            ∑ j : Fin k, coverWeight C (qs j) ≤ d), ∏ j : Fin k, condDist P q₂ (qs j) +
        rightMarginal P q₂ *
          ∑ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
            ¬ ∑ j : Fin k, coverWeight C (qs j) ≤ d), ∏ j : Fin k, condDist P q₂ (qs j) =
        rightMarginal P q₂ := by
      intro q₂
      rw [← mul_add, Finset.sum_filter_add_sum_filter_not, hprod_sum q₂]
    simp_rw [this]
    exact hsum_rm
  have hhigh :
      ((d : ℝ) + 1) *
        (∑ q₂ : Q₂, rightMarginal P q₂ *
          ∑ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
            ¬ ∑ j : Fin k, coverWeight C (qs j) ≤ d), ∏ j : Fin k, condDist P q₂ (qs j)) ≤
      (k : ℝ) * (C.card : ℝ) / (Fintype.card Q₁ : ℝ) := by
    rw [← expected_tuple_weight P C hunif, Finset.mul_sum]
    refine Finset.sum_le_sum fun q₂ _ => ?_
    rw [← mul_assoc, mul_comm ((d : ℝ) + 1), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hrm_nonneg q₂)
    rw [Finset.mul_sum]
    calc
      ∑ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
            ¬ ∑ j : Fin k, coverWeight C (qs j) ≤ d),
          ((d : ℝ) + 1) * ∏ j : Fin k, condDist P q₂ (qs j)
        ≤ ∑ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
            ¬ ∑ j : Fin k, coverWeight C (qs j) ≤ d),
          (∏ j : Fin k, condDist P q₂ (qs j)) *
            (∑ j : Fin k, (coverWeight C (qs j) : ℝ)) := by
          refine Finset.sum_le_sum fun qs hqs => ?_
          rw [Finset.mem_filter] at hqs
          have hge : d + 1 ≤ ∑ j : Fin k, coverWeight C (qs j) := Nat.lt_of_not_le hqs.2
          have hge' : (d : ℝ) + 1 ≤ ∑ j : Fin k, (coverWeight C (qs j) : ℝ) := by
            exact_mod_cast hge
          rw [mul_comm ((d : ℝ) + 1)]
          exact mul_le_mul_of_nonneg_left hge'
            (Finset.prod_nonneg fun j _ => hcd_nonneg q₂ (qs j))
      _ ≤ ∑ qs : Fin k → Q₁,
          (∏ j : Fin k, condDist P q₂ (qs j)) *
            (∑ j : Fin k, (coverWeight C (qs j) : ℝ)) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun qs => ?_
          exact mul_nonneg (Finset.prod_nonneg fun j _ => hcd_nonneg q₂ (qs j))
            (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _)
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hkc : (k : ℝ) * (C.card : ℝ) / (Fintype.card Q₁ : ℝ) ≤ (k : ℝ) * c := by
    rw [div_le_iff₀ hQ₁_pos]
    calc
      (k : ℝ) * (C.card : ℝ) ≤ (k : ℝ) * (c * (Fintype.card Q₁ : ℝ)) :=
        mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg k)
      _ = (k : ℝ) * c * (Fintype.card Q₁ : ℝ) := by ring
  have hhigh_le :
      ∑ q₂ : Q₂, rightMarginal P q₂ *
        ∑ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
          ¬ ∑ j : Fin k, coverWeight C (qs j) ≤ d), ∏ j : Fin k, condDist P q₂ (qs j) ≤
      (k : ℝ) * c / ((d : ℝ) + 1) := by
    rw [le_div_iff₀ hd_pos, mul_comm]
    exact hhigh.trans hkc
  linarith

/-- For fixed `q₂` and `2 ≤ k`, the probability that a random `k`-tuple `qs` has total weight
`≤ d` is bounded by `k^2 * d * max_i projHitProb P C d q₂ i`. -/
lemma collision_prob_le_max_proj (P : ProjectionGame Q₁ Q₂ A₁ (Fin L))
    (PS : PartitionSystem U L k) (C : Finset (Q₁ × A₁)) (d : ℕ) (hk : 2 ≤ k)
    (hsound : IsCollisionFreeSound PS d)
    (hcov : (labelCoverToSetCover P PS).IsCover C)
    (q₂ : Q₂) (M : ℝ) (hM : ∀ i : Fin L, projHitProb P C d q₂ i ≤ M) (hM0 : 0 ≤ M) :
    ∑ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
        ∑ j : Fin k, coverWeight C (qs j) ≤ d),
      ∏ j : Fin k, condDist P q₂ (qs j) ≤
      (k : ℝ) ^ 2 * (d : ℝ) * M := by
  classical
  have hcd_nonneg : ∀ q₁ : Q₁, 0 ≤ condDist P q₂ q₁ := by
    intro q₁
    unfold condDist
    split_ifs with hrm
    · exact div_nonneg (P.dist_nonneg (q₁, q₂)) hrm.le
    · exact le_rfl
  by_cases hrm : 0 < rightMarginal P q₂
  · have hcd_sum : ∑ q₁ : Q₁, condDist P q₂ q₁ = 1 := by
      simp only [condDist, ite_eq_left hrm, ← Finset.sum_div]
      exact div_self hrm.ne'
    let hit : Fin L → Q₁ → ℝ := fun i q₁ =>
      if coverWeight C q₁ ≤ d ∧ ∃ a₁ : A₁, (q₁, a₁) ∈ C ∧ P.proj q₁ q₂ a₁ = i then 1 else 0
    have hhit_nonneg : ∀ i q₁, 0 ≤ hit i q₁ := fun i q₁ => by
      dsimp only [hit]; split_ifs <;> norm_num
    have hproj : ∀ i : Fin L, projHitProb P C d q₂ i = ∑ q₁ : Q₁, condDist P q₂ q₁ * hit i q₁ :=
      fun _ => rfl
    have hproj_nonneg : ∀ i : Fin L, 0 ≤ projHitProb P C d q₂ i := fun i => by
      rw [hproj]
      exact Finset.sum_nonneg fun q₁ _ => mul_nonneg (hcd_nonneg q₁) (hhit_nonneg i q₁)
    let g : (Fin k → Q₁) → Fin k → Fin k → ℝ := fun qs j₁ j₂ =>
      if j₁ ≠ j₂ then
        ∑ i : Fin L, (∏ j : Fin k, condDist P q₂ (qs j)) * (hit i (qs j₁) * hit i (qs j₂))
      else 0
    have hterm_nonneg : ∀ (qs : Fin k → Q₁) (j₁ j₂ : Fin k) (i : Fin L),
        0 ≤ (∏ j : Fin k, condDist P q₂ (qs j)) * (hit i (qs j₁) * hit i (qs j₂)) :=
      fun qs j₁ j₂ i => mul_nonneg (Finset.prod_nonneg fun j _ => hcd_nonneg (qs j))
        (mul_nonneg (hhit_nonneg i (qs j₁)) (hhit_nonneg i (qs j₂)))
    have hg_nonneg : ∀ (qs : Fin k → Q₁) (j₁ j₂ : Fin k), 0 ≤ g qs j₁ j₂ := by
      intro qs j₁ j₂
      dsimp only [g]
      split_ifs
      · exact Finset.sum_nonneg fun i _ => hterm_nonneg qs j₁ j₂ i
      · exact le_rfl
    have hpt : ∀ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
        ∑ j : Fin k, coverWeight C (qs j) ≤ d),
        ∏ j : Fin k, condDist P q₂ (qs j) ≤ ∑ j₁ : Fin k, ∑ j₂ : Fin k, g qs j₁ j₂ := by
      intro qs hqs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqs
      by_cases hsupp : ∀ j : Fin k, 0 < P.dist (qs j, q₂)
      · obtain ⟨j₁, j₂, i, hne, h1, h2⟩ :=
          induced_collision_of_cover P PS C d hsound hcov q₂ qs hsupp hqs
        have hw1 : coverWeight C (qs j₁) ≤ d :=
          (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j₁)).trans hqs
        have hw2 : coverWeight C (qs j₂) ≤ d :=
          (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j₂)).trans hqs
        have hhit1 : hit i (qs j₁) = 1 := ite_eq_left ⟨hw1, h1⟩
        have hhit2 : hit i (qs j₂) = 1 := ite_eq_left ⟨hw2, h2⟩
        calc ∏ j : Fin k, condDist P q₂ (qs j)
            = (∏ j : Fin k, condDist P q₂ (qs j)) * (hit i (qs j₁) * hit i (qs j₂)) := by
              rw [hhit1, hhit2, mul_one, mul_one]
          _ ≤ ∑ l : Fin L, (∏ j : Fin k, condDist P q₂ (qs j)) * (hit l (qs j₁) * hit l (qs j₂)) :=
              Finset.single_le_sum (fun l _ => hterm_nonneg qs j₁ j₂ l) (Finset.mem_univ i)
          _ = g qs j₁ j₂ := by simp only [g, ite_eq_left hne]
          _ ≤ ∑ j₂' : Fin k, g qs j₁ j₂' :=
              Finset.single_le_sum (fun j₂' _ => hg_nonneg qs j₁ j₂') (Finset.mem_univ j₂)
          _ ≤ ∑ j₁' : Fin k, ∑ j₂' : Fin k, g qs j₁' j₂' :=
              Finset.single_le_sum
                (fun j₁' _ => Finset.sum_nonneg fun j₂' _ => hg_nonneg qs j₁' j₂')
                (Finset.mem_univ j₁)
      · push Not at hsupp
        obtain ⟨j₀, hj₀⟩ := hsupp
        have hzero : P.dist (qs j₀, q₂) = 0 := le_antisymm hj₀ (P.dist_nonneg (qs j₀, q₂))
        have hcd0 : condDist P q₂ (qs j₀) = 0 := by
          simp only [condDist, ite_eq_left hrm, hzero, zero_div]
        have hprod0 : ∏ j : Fin k, condDist P q₂ (qs j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) hcd0
        rw [hprod0]
        exact Finset.sum_nonneg fun j₁ _ => Finset.sum_nonneg fun j₂ _ => hg_nonneg qs j₁ j₂
    have hstep1 :
        ∑ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
            ∑ j : Fin k, coverWeight C (qs j) ≤ d),
          ∏ j : Fin k, condDist P q₂ (qs j) ≤
        ∑ j₁ : Fin k, ∑ j₂ : Fin k, ∑ qs : Fin k → Q₁, g qs j₁ j₂ := by
      calc ∑ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
              ∑ j : Fin k, coverWeight C (qs j) ≤ d),
            ∏ j : Fin k, condDist P q₂ (qs j)
          ≤ ∑ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
              ∑ j : Fin k, coverWeight C (qs j) ≤ d),
            ∑ j₁ : Fin k, ∑ j₂ : Fin k, g qs j₁ j₂ := Finset.sum_le_sum hpt
        _ ≤ ∑ qs : Fin k → Q₁, ∑ j₁ : Fin k, ∑ j₂ : Fin k, g qs j₁ j₂ :=
            Finset.sum_le_univ_sum_of_nonneg fun qs =>
              Finset.sum_nonneg fun j₁ _ => Finset.sum_nonneg fun j₂ _ => hg_nonneg qs j₁ j₂
        _ = ∑ j₁ : Fin k, ∑ qs : Fin k → Q₁, ∑ j₂ : Fin k, g qs j₁ j₂ := Finset.sum_comm
        _ = ∑ j₁ : Fin k, ∑ j₂ : Fin k, ∑ qs : Fin k → Q₁, g qs j₁ j₂ := by
            refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    have hfactor : ∀ (j₁ j₂ : Fin k) (_hne : j₁ ≠ j₂) (i : Fin L),
        ∑ qs : Fin k → Q₁,
          (∏ j : Fin k, condDist P q₂ (qs j)) * (hit i (qs j₁) * hit i (qs j₂)) =
        projHitProb P C d q₂ i * projHitProb P C d q₂ i := by
      intro j₁ j₂ hne i
      let F : Fin k → Q₁ → ℝ := fun j q₁ =>
        condDist P q₂ q₁ *
          ((if j = j₁ then hit i q₁ else 1) * (if j = j₂ then hit i q₁ else 1))
      have hrewrite : ∀ qs : Fin k → Q₁,
          (∏ j : Fin k, condDist P q₂ (qs j)) * (hit i (qs j₁) * hit i (qs j₂)) =
          ∏ j : Fin k, F j (qs j) := by
        intro qs
        dsimp only [F]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_ite_eq' Finset.univ j₁ (fun j => hit i (qs j)),
          Finset.prod_ite_eq' Finset.univ j₂ (fun j => hit i (qs j)),
          ite_eq_left (Finset.mem_univ j₁), ite_eq_left (Finset.mem_univ j₂)]
      simp_rw [hrewrite]
      rw [(Fintype.prod_sum F).symm]
      have hterm : ∀ j : Fin k,
          (∑ q₁ : Q₁, F j q₁) =
          (if j = j₁ then projHitProb P C d q₂ i else 1) *
            (if j = j₂ then projHitProb P C d q₂ i else 1) := by
        intro j
        dsimp only [F]
        by_cases h1 : j = j₁
        · subst h1
          simp only [ite_true, ite_eq_right hne, mul_one, ← hproj]
        · by_cases h2 : j = j₂
          · subst h2
            simp only [ite_eq_right h1, ite_true, one_mul, ← hproj]
          · simp only [ite_eq_right h1, ite_eq_right h2, mul_one, hcd_sum]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib,
        Finset.prod_ite_eq' Finset.univ j₁ (fun _ => projHitProb P C d q₂ i),
        Finset.prod_ite_eq' Finset.univ j₂ (fun _ => projHitProb P C d q₂ i),
        ite_eq_left (Finset.mem_univ j₁), ite_eq_left (Finset.mem_univ j₂)]
    have hinner_le : ∀ j₁ j₂ : Fin k,
        ∑ qs : Fin k → Q₁, g qs j₁ j₂ ≤
          ∑ i : Fin L, projHitProb P C d q₂ i * projHitProb P C d q₂ i := by
      intro j₁ j₂
      by_cases hne : j₁ ≠ j₂
      · simp only [g, ite_eq_left hne]
        rw [Finset.sum_comm]
        exact le_of_eq (Finset.sum_congr rfl fun i _ => hfactor j₁ j₂ hne i)
      · simp only [g, ite_eq_right hne, Finset.sum_const_zero]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hproj_nonneg i) (hproj_nonneg i)
    have hsum_proj_le : ∑ i : Fin L, projHitProb P C d q₂ i ≤ (d : ℝ) := by
      have hhit_sum : ∀ q₁ : Q₁, ∑ i : Fin L, hit i q₁ ≤ (d : ℝ) := by
        intro q₁
        by_cases hw : coverWeight C q₁ ≤ d
        · have hsub : (Finset.univ.filter fun i : Fin L =>
              ∃ a₁ : A₁, (q₁, a₁) ∈ C ∧ P.proj q₁ q₂ a₁ = i) ⊆
              (C.filter fun p => p.1 = q₁).image (fun p => P.proj p.1 q₂ p.2) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            obtain ⟨a₁, ha₁, hpi⟩ := hi
            exact Finset.mem_image.mpr ⟨(q₁, a₁), Finset.mem_filter.mpr ⟨ha₁, rfl⟩, hpi⟩
          have hcard : (Finset.univ.filter fun i : Fin L =>
              ∃ a₁ : A₁, (q₁, a₁) ∈ C ∧ P.proj q₁ q₂ a₁ = i).card ≤ d :=
            ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hw
          have heq : ∑ i : Fin L, hit i q₁ =
              ((Finset.univ.filter fun i : Fin L =>
                ∃ a₁ : A₁, (q₁, a₁) ∈ C ∧ P.proj q₁ q₂ a₁ = i).card : ℝ) := by
            simp only [hit, hw, true_and, Finset.sum_boole]
          rw [heq]
          exact_mod_cast hcard
        · have hzero : ∀ i : Fin L, hit i q₁ = 0 := fun i => by
            dsimp only [hit]
            exact ite_eq_right (fun h => hw h.1)
          simp only [hzero, Finset.sum_const_zero]
          exact Nat.cast_nonneg d
      calc ∑ i : Fin L, projHitProb P C d q₂ i
          = ∑ i : Fin L, ∑ q₁ : Q₁, condDist P q₂ q₁ * hit i q₁ :=
            Finset.sum_congr rfl fun i _ => hproj i
        _ = ∑ q₁ : Q₁, ∑ i : Fin L, condDist P q₂ q₁ * hit i q₁ := Finset.sum_comm
        _ = ∑ q₁ : Q₁, condDist P q₂ q₁ * ∑ i : Fin L, hit i q₁ := by
            refine Finset.sum_congr rfl fun q₁ _ => (Finset.mul_sum ..).symm
        _ ≤ ∑ q₁ : Q₁, condDist P q₂ q₁ * (d : ℝ) :=
            Finset.sum_le_sum fun q₁ _ => mul_le_mul_of_nonneg_left (hhit_sum q₁) (hcd_nonneg q₁)
        _ = (∑ q₁ : Q₁, condDist P q₂ q₁) * (d : ℝ) := (Finset.sum_mul ..).symm
        _ = (d : ℝ) := by rw [hcd_sum, one_mul]
    have hsq_le : ∑ i : Fin L, projHitProb P C d q₂ i * projHitProb P C d q₂ i ≤ (d : ℝ) * M := by
      calc ∑ i : Fin L, projHitProb P C d q₂ i * projHitProb P C d q₂ i
          ≤ ∑ i : Fin L, projHitProb P C d q₂ i * M :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM i) (hproj_nonneg i)
        _ = (∑ i : Fin L, projHitProb P C d q₂ i) * M := (Finset.sum_mul ..).symm
        _ ≤ (d : ℝ) * M := mul_le_mul_of_nonneg_right hsum_proj_le hM0
    calc ∑ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
            ∑ j : Fin k, coverWeight C (qs j) ≤ d),
          ∏ j : Fin k, condDist P q₂ (qs j)
        ≤ ∑ j₁ : Fin k, ∑ j₂ : Fin k, ∑ qs : Fin k → Q₁, g qs j₁ j₂ := hstep1
      _ ≤ ∑ _j₁ : Fin k, ∑ _j₂ : Fin k,
            ∑ i : Fin L, projHitProb P C d q₂ i * projHitProb P C d q₂ i :=
          Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => hinner_le j₁ j₂
      _ = (k : ℝ) ^ 2 * ∑ i : Fin L, projHitProb P C d q₂ i * projHitProb P C d q₂ i := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (k : ℝ) ^ 2 * ((d : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hsq_le (sq_nonneg (k : ℝ))
      _ = (k : ℝ) ^ 2 * (d : ℝ) * M := by ring
  · have hzero : ∀ qs : Fin k → Q₁, ∏ j : Fin k, condDist P q₂ (qs j) = 0 := by
      intro qs
      have hcd0 : condDist P q₂ (qs ⟨0, by omega⟩) = 0 := by
        simp only [condDist, ite_eq_right hrm]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) hcd0
    simp only [hzero, Finset.sum_const_zero]
    positivity

omit [DecidableEq Q₂] in
/-- Greedy deterministic rounding: for any `f₂ : Q₂ → Fin L`,
`val P.toGame ≥ (1 / d) * ∑ q₂, rightMarginal P q₂ * projHitProb P C d q₂ (f₂ q₂)`. -/
lemma val_ge_of_projHitProb [Nonempty A₁] (P : ProjectionGame Q₁ Q₂ A₁ (Fin L))
    (C : Finset (Q₁ × A₁)) (d : ℕ) (hd : 1 ≤ d) (f₂ : Q₂ → Fin L) :
    (1 / (d : ℝ)) * ∑ q₂ : Q₂, rightMarginal P q₂ * projHitProb P C d q₂ (f₂ q₂) ≤
      val P.toGame := by
  classical
  let score : Q₁ → A₁ → ℝ := fun q₁ a₁ =>
    ∑ q₂ : Q₂, P.dist (q₁, q₂) * (if P.proj q₁ q₂ a₁ = f₂ q₂ then 1 else 0)
  have hscore_nonneg : ∀ q₁ a₁, 0 ≤ score q₁ a₁ := fun q₁ a₁ =>
    Finset.sum_nonneg fun q₂ _ => mul_nonneg (P.dist_nonneg (q₁, q₂)) (by split_ifs <;> norm_num)
  have hex : ∀ q₁ : Q₁, ∃ a₁ : A₁, ∀ a : A₁, score q₁ a ≤ score q₁ a₁ := fun q₁ => by
    obtain ⟨a₁, _, hmax⟩ := Finset.exists_max_image Finset.univ (score q₁) Finset.univ_nonempty
    exact ⟨a₁, fun a => hmax a (Finset.mem_univ a)⟩
  choose f₁ hf₁ using hex
  have hmain :
      ∑ q₂ : Q₂, rightMarginal P q₂ * projHitProb P C d q₂ (f₂ q₂) ≤
        (d : ℝ) * ∑ q₁ : Q₁, score q₁ (f₁ q₁) := by
    calc
      ∑ q₂ : Q₂, rightMarginal P q₂ * projHitProb P C d q₂ (f₂ q₂)
          = ∑ q₂ : Q₂, ∑ q₁ : Q₁,
              (rightMarginal P q₂ * condDist P q₂ q₁) *
                (if coverWeight C q₁ ≤ d ∧ ∃ a₁ : A₁, (q₁, a₁) ∈ C ∧ P.proj q₁ q₂ a₁ = f₂ q₂
                  then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun q₂ _ => ?_
            simp only [projHitProb, Finset.mul_sum, mul_assoc]
      _ ≤ ∑ q₂ : Q₂, ∑ q₁ : Q₁,
              P.dist (q₁, q₂) *
                (if coverWeight C q₁ ≤ d ∧ ∃ a₁ : A₁, (q₁, a₁) ∈ C ∧ P.proj q₁ q₂ a₁ = f₂ q₂
                  then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun q₂ _ => Finset.sum_le_sum fun q₁ _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> norm_num)
            unfold condDist
            split_ifs with hpos
            · rw [mul_div_cancel₀ _ (ne_of_gt hpos)]
            · rw [mul_zero]
              exact P.dist_nonneg (q₁, q₂)
      _ = ∑ q₁ : Q₁, ∑ q₂ : Q₂,
              P.dist (q₁, q₂) *
                (if coverWeight C q₁ ≤ d ∧ ∃ a₁ : A₁, (q₁, a₁) ∈ C ∧ P.proj q₁ q₂ a₁ = f₂ q₂
                  then (1 : ℝ) else 0) := Finset.sum_comm
      _ ≤ ∑ q₁ : Q₁, (d : ℝ) * score q₁ (f₁ q₁) := by
            refine Finset.sum_le_sum fun q₁ _ => ?_
            by_cases hwt : coverWeight C q₁ ≤ d
            · let S := C.filter fun p => p.1 = q₁
              have hS_card : S.card ≤ d := hwt
              calc
                ∑ q₂ : Q₂, P.dist (q₁, q₂) *
                    (if coverWeight C q₁ ≤ d ∧ ∃ a₁ : A₁, (q₁, a₁) ∈ C ∧ P.proj q₁ q₂ a₁ = f₂ q₂
                      then (1 : ℝ) else 0)
                    ≤ ∑ q₂ : Q₂, P.dist (q₁, q₂) *
                        ∑ p ∈ S, (if P.proj q₁ q₂ p.2 = f₂ q₂ then (1 : ℝ) else 0) := by
                      refine Finset.sum_le_sum fun q₂ _ =>
                        mul_le_mul_of_nonneg_left ?_ (P.dist_nonneg (q₁, q₂))
                      split_ifs with h
                      · obtain ⟨_, a₁, ha₁C, hproj⟩ := h
                        have hmem : (q₁, a₁) ∈ S := Finset.mem_filter.mpr ⟨ha₁C, rfl⟩
                        calc
                          (1 : ℝ) = if P.proj q₁ q₂ (q₁, a₁).2 = f₂ q₂ then (1 : ℝ) else 0 := by
                            simp [hproj]
                          _ ≤ ∑ p ∈ S, (if P.proj q₁ q₂ p.2 = f₂ q₂ then (1 : ℝ) else 0) :=
                            Finset.single_le_sum
                              (f := fun p : Q₁ × A₁ =>
                                if P.proj q₁ q₂ p.2 = f₂ q₂ then (1 : ℝ) else 0)
                              (fun p _ => by split_ifs <;> norm_num) hmem
                      · exact Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num
                _ = ∑ p ∈ S, score q₁ p.2 := by
                      simp only [Finset.mul_sum, score]
                      exact Finset.sum_comm
                _ ≤ ∑ _p ∈ S, score q₁ (f₁ q₁) :=
                      Finset.sum_le_sum fun p _ => hf₁ q₁ p.2
                _ = (S.card : ℝ) * score q₁ (f₁ q₁) := by
                      simp [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (d : ℝ) * score q₁ (f₁ q₁) :=
                      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_card)
                        (hscore_nonneg q₁ (f₁ q₁))
            · have hzero :
                  ∑ q₂ : Q₂, P.dist (q₁, q₂) *
                    (if coverWeight C q₁ ≤ d ∧ ∃ a₁ : A₁, (q₁, a₁) ∈ C ∧ P.proj q₁ q₂ a₁ = f₂ q₂
                      then (1 : ℝ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun q₂ _ => ?_
                simp [hwt]
              rw [hzero]
              exact mul_nonneg (Nat.cast_nonneg d) (hscore_nonneg q₁ (f₁ q₁))
      _ = (d : ℝ) * ∑ q₁ : Q₁, score q₁ (f₁ q₁) := by
            rw [Finset.mul_sum]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hdiv :
      (1 / (d : ℝ)) * ∑ q₂ : Q₂, rightMarginal P q₂ * projHitProb P C d q₂ (f₂ q₂) ≤
        ∑ q₁ : Q₁, score q₁ (f₁ q₁) := by
    calc
      (1 / (d : ℝ)) * ∑ q₂ : Q₂, rightMarginal P q₂ * projHitProb P C d q₂ (f₂ q₂)
          ≤ (1 / (d : ℝ)) * ((d : ℝ) * ∑ q₁ : Q₁, score q₁ (f₁ q₁)) :=
            mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = ∑ q₁ : Q₁, score q₁ (f₁ q₁) := by
            rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hd_pos), one_mul]
  have hscore_eq : ∑ q₁ : Q₁, score q₁ (f₁ q₁) = winProb P.toGame f₁ f₂ := by
    simp only [score, winProb, ProjectionGame.toGame, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
    split_ifs <;> simp_all
  have hle : winProb P.toGame f₁ f₂ ≤ val P.toGame := by
    unfold val
    exact le_csSup (Set.finite_range _).bddAbove ⟨(f₁, f₂), rfl⟩
  exact hdiv.trans (hscore_eq.le.trans hle)

/-- Soundness of the Label Cover to Set Cover reduction: any cover of `labelCoverToSetCover P PS`
of size at most `c * Fintype.card Q₁` implies a lower bound on `val P.toGame`. -/
theorem labelCoverToSetCover_soundness [Nonempty A₁] (P : ProjectionGame Q₁ Q₂ A₁ (Fin L))
    (PS : PartitionSystem U L k) (C : Finset (Q₁ × A₁)) (c : ℝ) (d : ℕ)
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hunif : HasUniformLeftMarginal P)
    (hsound : IsCollisionFreeSound PS d)
    (hcov : (labelCoverToSetCover P PS).IsCover C)
    (hC : (C.card : ℝ) ≤ c * (Fintype.card Q₁ : ℝ)) :
    (1 - (k : ℝ) * c / ((d : ℝ) + 1)) / ((k : ℝ) ^ 2 * (d : ℝ) ^ 2) ≤ val P.toGame := by
  have hmax : ∀ q₂ : Q₂, ∃ i : Fin L, ∀ j : Fin L,
      projHitProb P C d q₂ j ≤ projHitProb P C d q₂ i := fun q₂ => by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (projHitProb P C d q₂)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  choose f₂ hf₂ using hmax
  have hrm : ∀ q₂ : Q₂, 0 ≤ rightMarginal P q₂ := fun q₂ =>
    Finset.sum_nonneg fun q₁ _ => P.dist_nonneg (q₁, q₂)
  have hcd : ∀ q₂ q₁, 0 ≤ condDist P q₂ q₁ := fun q₂ q₁ => by
    unfold condDist
    split_ifs with h
    · exact div_nonneg (P.dist_nonneg (q₁, q₂)) h.le
    · exact le_rfl
  have hphp : ∀ q₂ i, 0 ≤ projHitProb P C d q₂ i := fun q₂ i => by
    unfold projHitProb
    refine Finset.sum_nonneg fun q₁ _ => mul_nonneg (hcd q₂ q₁) ?_
    split_ifs <;> norm_num
  have h1 := markov_low_weight_prob (k := k) P C d c hunif hC
  have h2 : ∑ q₂ : Q₂, rightMarginal P q₂ *
      ∑ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
          ∑ j : Fin k, coverWeight C (qs j) ≤ d),
        ∏ j : Fin k, condDist P q₂ (qs j) ≤
      (k : ℝ) ^ 2 * (d : ℝ) * ∑ q₂ : Q₂, rightMarginal P q₂ * projHitProb P C d q₂ (f₂ q₂) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q₂ _ => ?_
    have hcol := collision_prob_le_max_proj P PS C d hk hsound hcov q₂
      (projHitProb P C d q₂ (f₂ q₂)) (hf₂ q₂) (hphp q₂ (f₂ q₂))
    calc rightMarginal P q₂ *
          ∑ qs ∈ Finset.univ.filter (fun qs : Fin k → Q₁ =>
              ∑ j : Fin k, coverWeight C (qs j) ≤ d),
            ∏ j : Fin k, condDist P q₂ (qs j)
        ≤ rightMarginal P q₂ * ((k : ℝ) ^ 2 * (d : ℝ) * projHitProb P C d q₂ (f₂ q₂)) :=
          mul_le_mul_of_nonneg_left hcol (hrm q₂)
      _ = (k : ℝ) ^ 2 * (d : ℝ) * (rightMarginal P q₂ * projHitProb P C d q₂ (f₂ q₂)) := by ring
  have h3 := val_ge_of_projHitProb P C d hd f₂
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [div_le_iff₀ (by positivity)]
  have h3' : ∑ q₂ : Q₂, rightMarginal P q₂ * projHitProb P C d q₂ (f₂ q₂) ≤
      (d : ℝ) * val P.toGame := by
    have := mul_le_mul_of_nonneg_left h3 hd_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hd_pos.ne', one_mul] at this
  calc 1 - (k : ℝ) * c / ((d : ℝ) + 1)
      ≤ (k : ℝ) ^ 2 * (d : ℝ) *
          ∑ q₂ : Q₂, rightMarginal P q₂ * projHitProb P C d q₂ (f₂ q₂) := h1.trans h2
    _ ≤ (k : ℝ) ^ 2 * (d : ℝ) * ((d : ℝ) * val P.toGame) :=
        mul_le_mul_of_nonneg_left h3' (by positivity)
    _ = val P.toGame * ((k : ℝ) ^ 2 * (d : ℝ) ^ 2) := by ring

/-- Sharp `(1 - ε) ln N` inapproximability reduction from low-soundness Label Cover to Set Cover:
for every `ε ∈ (0, 1)` and projection game `P` with uniform left marginal, there exist `k, d, N₀`
and a partition system `PS : PartitionSystem (Fin N₀) L k` such that `val P.toGame = 1` implies
`opt ≤ |Q₁|`, while `val P.toGame < (ε / 4) / (k^2 * d^2)` implies every valid cover `C` has
`C.card > (1 - ε) * ln N * |Q₁|`. -/
theorem labelCoverToSetCover_inapproximability [Nonempty Q₁] [Nonempty Q₂] [Nonempty A₁]
    (P : ProjectionGame Q₁ Q₂ A₁ (Fin L)) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hL : 1 ≤ L) (hunif : HasUniformLeftMarginal P) :
    ∃ (k d N₀ : ℕ) (PS : PartitionSystem (Fin N₀) L k),
      2 ≤ k ∧ 1 ≤ d ∧ 1 ≤ N₀ ∧
      (val P.toGame = 1 → (labelCoverToSetCover P PS).opt ≤ Fintype.card Q₁) ∧
      (val P.toGame < (ε / 4) / ((k : ℝ) ^ 2 * (d : ℝ) ^ 2) →
        ∀ C : Finset (Q₁ × A₁), (labelCoverToSetCover P PS).IsCover C →
          (1 - ε) * Real.log (Fintype.card (SCUniverse P PS) : ℝ) * (Fintype.card Q₁ : ℝ) <
            (C.card : ℝ)) := by
  obtain ⟨k, d, N₀, hk, hd, hN₀, hbound, hslack⟩ :=
    exists_sharp_partitionSystem_params ε hε0 hε1 L (Fintype.card Q₁) (Fintype.card Q₂)
      hL Fintype.card_pos Fintype.card_pos
  obtain ⟨PS, hsound⟩ := exists_collisionFreeSound_partitionSystem L k d N₀ hk hbound
  refine ⟨k, d, N₀, PS, hk, hd, hN₀, fun hval => labelCoverToSetCover_completeness P PS hval, ?_⟩
  intro hval C hcov
  by_contra hnot
  push Not at hnot
  have hs := labelCoverToSetCover_soundness P PS C
    ((1 - ε) * Real.log (Fintype.card (SCUniverse P PS) : ℝ)) d hk hd hL hunif hsound hcov hnot
  have : Nonempty (Fin N₀) := ⟨⟨0, by omega⟩⟩
  have hpos : (0 : ℝ) < (Fintype.card (SCUniverse P PS) : ℝ) :=
    Nat.cast_pos.mpr (card_scUniverse_pos P PS)
  have hle : (Fintype.card (SCUniverse P PS) : ℝ) ≤
      ((Fintype.card Q₂ * Fintype.card Q₁ ^ k * N₀ : ℕ) : ℝ) := by
    exact_mod_cast (card_scUniverse_le P PS).trans_eq (by simp)
  have hlog : Real.log (Fintype.card (SCUniverse P PS) : ℝ) ≤
      Real.log ((Fintype.card Q₂ * Fintype.card Q₁ ^ k * N₀ : ℕ) : ℝ) :=
    Real.log_le_log hpos hle
  have hkc1 : (k : ℝ) * ((1 - ε) * Real.log (Fintype.card (SCUniverse P PS) : ℝ)) ≤
      (1 - ε / 4) * (d : ℝ) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by linarith))
      (Nat.cast_nonneg k)).trans hslack
  have hkc : (k : ℝ) * ((1 - ε) * Real.log (Fintype.card (SCUniverse P PS) : ℝ)) /
      ((d : ℝ) + 1) ≤ 1 - ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hden : (0 : ℝ) < (k : ℝ) ^ 2 * (d : ℝ) ^ 2 := by positivity
  have hval_ge : (ε / 4) / ((k : ℝ) ^ 2 * (d : ℝ) ^ 2) ≤ val P.toGame :=
    le_trans (div_le_div_of_nonneg_right (by linarith) hden.le) hs
  linarith

end LabelCoverReduction

end PaperLib.Computability.Complexity.SetCoverHardness.SetCoverReduction
