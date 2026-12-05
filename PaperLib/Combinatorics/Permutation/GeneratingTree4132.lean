module

public import PaperLib.Combinatorics.PermutationPattern.WestBijection
public import PaperLib.Combinatorics.PermutationPattern.BursteinConjecture
public import PaperLib.Combinatorics.PermutationPattern.BlockDecomp
public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import PaperLib.Combinatorics.PermutationPattern.Simple

/-!
# Generating Tree for `4132`- and `1342`-Avoiding Permutations

This module develops the generating tree for permutations avoiding `4132` (and, by inversion and
complementation, `1342`). Inserting the maximum value into a `4132`-avoiding permutation `w` of
length `m` at position `j` creates a `4132` occurrence iff the suffix `w[j..m-1]` contains a
`132` pattern. Tracking the active-site count together with the set of shifted predecessor
positions yields a finite-set-labeled generating tree whose succession rule is
`PatternPerm.bonaTreeChildren`.

## Main definitions

- `PatternPerm.bonaTreeChildren`, `PatternPerm.bonaTreeCount`: succession rule and depth-`m`
  descendant count for the `4132` generating tree.
- `Equiv.Perm.avoidingFibers`: fiber of `π`-avoiding permutations of length `n + m` restricting
  to `w : Equiv.Perm (Fin n)` on their `n` smallest entries.
- `Equiv.Perm.inactCount4132`, `Equiv.Perm.pred4132`, `Equiv.Perm.label4132`: inactive site
  count, left-predecessor index, and generating-tree label `(k, A)`.

## Main results

- `Equiv.Perm.card_avoidingFibers_succ`: general generating-tree branching recurrence.
- `Equiv.Perm.mem_activeSites_perm4132_iff`, `Equiv.Perm.inactCount4132_insertMax`: active-site
  characterization and inactive-count update for `4132`-avoiding permutations.
- `Equiv.Perm.map_label4132_activeSites_perm4132`: child-label multiset matches
  `PatternPerm.bonaTreeChildren`.
- `Equiv.Perm.card_avoidingFibers_perm4132`,
  `Equiv.Perm.card_avoidsPattern_perm4132_eq_bonaTreeCount`,
  `Equiv.Perm.card_avoidsPattern_perm1342_eq_bonaTreeCount`: enumeration of `4132`- and
  `1342`-avoiding permutations via `bonaTreeCount`.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

private lemma not_exists_quad4 {α : Type*} [LT α] {P : α → α → α → α → Prop} :
    (¬ ∃ i j k l : α, i < j ∧ j < k ∧ k < l ∧ P i j k l) ↔
      ∀ i j k l : α, i < j → j < k → k < l → ¬ P i j k l :=
  ⟨fun h i j k l hij hjk hkl hp ↦ h ⟨i, j, k, l, hij, hjk, hkl, hp⟩,
   fun h ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ h i j k l hij hjk hkl hp⟩

namespace PatternPerm

section Pattern1342And4132

@[simp, grind =] theorem inv_perm1342 : perm1342.inv = perm1423 := by decide

@[simp, grind =] theorem inv_perm1423 : perm1423.inv = perm1342 := by decide

@[simp, grind =] theorem complement_perm1423 : perm1423.complement = perm4132 := by decide

/-- `π` contains `1342` iff there exist `i < j < k < l` with `π(i) < π(l) < π(j) < π(k)`. -/
theorem perm1342_le_iff (π : PatternPerm) :
    perm1342 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm i < π.perm l ∧ π.perm l < π.perm j ∧ π.perm j < π.perm k := by
  have hinv : perm1342 ≤ π ↔ perm1423 ≤ π.inv := by
    simpa [inv_perm1342] using (invOrderIso.le_iff_le (x := perm1342) (y := π)).symm
  rw [hinv, perm1423_le_iff]
  change (∃ a b c d : Fin π.size, a < b ∧ b < c ∧ c < d ∧
      π.inv.perm a < π.inv.perm c ∧ π.inv.perm c < π.inv.perm d ∧ π.inv.perm d < π.inv.perm b) ↔ _
  simp only [perm_inv_apply]
  exact ⟨fun ⟨a, b, c, d, hab, hbc, hcd, hac, hcd', hdb⟩ ↦
      ⟨π.perm.symm a, π.perm.symm c, π.perm.symm d, π.perm.symm b, hac, hcd', hdb,
        by simpa using hab, by simpa using hbc, by simpa using hcd⟩,
    fun ⟨i, j, k, l, hij, hjk, hkl, hil, hlj, hjk'⟩ ↦
      ⟨π.perm i, π.perm l, π.perm j, π.perm k, hil, hlj, hjk',
        by simp only [Equiv.symm_apply_apply]; exact hij,
        by simp only [Equiv.symm_apply_apply]; exact hjk,
        by simp only [Equiv.symm_apply_apply]; exact hkl⟩⟩

/-- `π` avoids `1342` iff no `i < j < k < l` satisfies `π(i) < π(l) < π(j) < π(k)`. -/
theorem avoids_perm1342_iff (π : PatternPerm) :
    π.Avoids perm1342 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm i < π.perm l ∧ π.perm l < π.perm j ∧ π.perm j < π.perm k) :=
  (avoids_iff.trans (perm1342_le_iff π).not).trans not_exists_quad4

/-- `π` contains `4132` iff there exist `i < j < k < l` with `π(j) < π(l) < π(k) < π(i)`. -/
theorem perm4132_le_iff (π : PatternPerm) :
    perm4132 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm j < π.perm l ∧ π.perm l < π.perm k ∧ π.perm k < π.perm i := by
  have hcomp : perm4132 ≤ π ↔ perm1423 ≤ π.complement := by
    simpa [complement_perm1423, complement_complement] using
      complementOrderIso.le_iff_le (x := perm1423) (y := π.complement)
  rw [hcomp, perm1423_le_iff]
  rcases π with ⟨n, hn, p⟩
  constructor
  · rintro ⟨i, j, k, l, hij, hjk, hkl, h1, h2, h3⟩
    exact ⟨i, j, k, l, hij, hjk, hkl, Fin.rev_lt_rev.mp h3, Fin.rev_lt_rev.mp h2,
      Fin.rev_lt_rev.mp h1⟩
  · rintro ⟨i, j, k, l, hij, hjk, hkl, h1, h2, h3⟩
    exact ⟨i, j, k, l, hij, hjk, hkl, Fin.rev_lt_rev.mpr h3, Fin.rev_lt_rev.mpr h2,
      Fin.rev_lt_rev.mpr h1⟩

/-- `π` avoids `4132` iff no `i < j < k < l` satisfies `π(j) < π(l) < π(k) < π(i)`. -/
theorem avoids_perm4132_iff (π : PatternPerm) :
    π.Avoids perm4132 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm j < π.perm l ∧ π.perm l < π.perm k ∧ π.perm k < π.perm i) :=
  (avoids_iff.trans (perm4132_le_iff π).not).trans not_exists_quad4

end Pattern1342And4132

section BonaTree

/-- Multiset of child labels `(k', A')` produced from a generating-tree label `(k, A)` for
`4132`-avoiding permutations. -/
def bonaTreeChildren (k : ℕ) (A : Finset ℕ) : Multiset (ℕ × Finset ℕ) :=
  (A.val.map fun a ↦ (a, A.filter (· < a))) + {(k + 1, A)} +
    ((Finset.Icc 3 (k + 1) \ A).val.map fun b ↦ (k + 1, A ∪ Finset.Icc b (k + 1)))

/-- Number of descendants at depth `m` below a node labeled `(k, A)` in the generating tree
for `4132`-avoiding permutations. -/
def bonaTreeCount : ℕ → ℕ → Finset ℕ → ℕ
  | 0, _, _ => 1
  | m + 1, k, A => ((bonaTreeChildren k A).map fun p ↦ bonaTreeCount m p.1 p.2).sum

@[simp] theorem bonaTreeCount_zero (k : ℕ) (A : Finset ℕ) : bonaTreeCount 0 k A = 1 := rfl

theorem bonaTreeCount_succ (m k : ℕ) (A : Finset ℕ) :
    bonaTreeCount (m + 1) k A =
      ((bonaTreeChildren k A).map fun p ↦ bonaTreeCount m p.1 p.2).sum := rfl

/-- Every node in the `4132` generating tree has strictly positive descendant count. -/
theorem bonaTreeCount_pos (m k : ℕ) (A : Finset ℕ) : 0 < bonaTreeCount m k A := by
  induction m generalizing k A with
  | zero => simp
  | succ m ih =>
    rw [bonaTreeCount_succ]
    have hmem : (k + 1, A) ∈ bonaTreeChildren k A := by simp [bonaTreeChildren]
    exact lt_of_lt_of_le (ih (k + 1) A)
      (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun p ↦ bonaTreeCount m p.1 p.2) hmem))

/-- A valid node `(k, A)` (`2 ≤ k`, `A ⊆ [3, k]`) has exactly `k` children. -/
theorem bonaTreeChildren_card {k : ℕ} {A : Finset ℕ} (hk : 2 ≤ k) (hA : A ⊆ Finset.Icc 3 k) :
    (bonaTreeChildren k A).card = k := by
  have hA' : A ⊆ Finset.Icc 3 (k + 1) := hA.trans (Finset.Icc_subset_Icc_right (Nat.le_succ k))
  have hcard : A.card ≤ (Finset.Icc 3 (k + 1)).card := Finset.card_le_card hA'
  simp only [bonaTreeChildren, Multiset.card_add, Multiset.card_map, Multiset.card_singleton,
    Finset.card_val, Finset.card_sdiff_of_subset hA', Nat.card_Icc] at hcard ⊢
  omega

end BonaTree

end PatternPerm

namespace Equiv.Perm

open PatternPerm

section Pattern1342And4132

private lemma containsPattern_lift_exists4 {n : ℕ} {ω : Perm (Fin n)} {π : PatternPerm}
    {P : Fin n → Prop} (hpos : ∀ hn : 0 < n, π ≤ ofPerm hn ω ↔ ∃ i, P i) :
    ω.ContainsPattern π ↔ ∃ i, P i := by
  by_cases hn : 0 < n
  · rw [containsPattern_iff_le_ofPerm hn, hpos hn]
  · exact ⟨fun ⟨h, _⟩ ↦ absurd h hn, fun ⟨i, _⟩ ↦ absurd ((Nat.zero_le _).trans_lt i.isLt) hn⟩

/-- `ω` contains `4132` iff there exist `i < j < k < l` with `ω j < ω l < ω k < ω i`. -/
theorem containsPattern_perm4132_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm4132 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω j < ω l ∧ ω l < ω k ∧ ω k < ω i :=
  containsPattern_lift_exists4 fun hn ↦ perm4132_le_iff (ofPerm hn ω)

/-- `ω` avoids `4132` iff no `i < j < k < l` satisfies `ω j < ω l < ω k < ω i`. -/
theorem avoidsPattern_perm4132_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm4132 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω j < ω l ∧ ω l < ω k ∧ ω k < ω i) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm4132_iff ω).not.trans not_exists_quad4)

/-- `ω` contains `1342` iff there exist `i < j < k < l` with `ω i < ω l < ω j < ω k`. -/
theorem containsPattern_perm1342_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm1342 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω i < ω l ∧ ω l < ω j ∧ ω j < ω k :=
  containsPattern_lift_exists4 fun hn ↦ perm1342_le_iff (ofPerm hn ω)

/-- `ω` avoids `1342` iff no `i < j < k < l` satisfies `ω i < ω l < ω j < ω k`. -/
theorem avoidsPattern_perm1342_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm1342 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω i < ω l ∧ ω l < ω j ∧ ω j < ω k) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm1342_iff ω).not.trans not_exists_quad4)

end Pattern1342And4132

section AvoidingFibers

private lemma restrictSmallest_restrictSmallest {n k l : ℕ} (hlk : l ≤ k) (hkn : k ≤ n)
    (ω : Perm (Fin n)) :
    restrictSmallest l hlk (restrictSmallest k hkn ω) = restrictSmallest l (hlk.trans hkn) ω := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hkn; obtain rfl := Nat.eq_zero_of_le_zero hlk; simp
  | succ n ih =>
    by_cases hkn' : k = n + 1
    · subst hkn'; simp
    · have hkn'' : k ≤ n := by omega
      rw [← restrictSmallest_deleteMax hkn'' ω, ih hkn'' (deleteMax ω),
        restrictSmallest_deleteMax (hlk.trans hkn'') ω]

private lemma restrictSmallest_castPerm {m n k : ℕ} (h : m = n) (hk : k ≤ n) (ω : Perm (Fin m)) :
    restrictSmallest k hk (castPerm h ω) = restrictSmallest k (h ▸ hk) ω := by
  subst h; simp [castPerm_refl]

/-- The set of `π`-avoiding permutations of length `n + m` whose restriction to their `n`
smallest entries equals `w`. -/
def avoidingFibers (π : PatternPerm) (n m : ℕ) (w : Perm (Fin n)) :
    Finset (Perm (Fin (n + m))) :=
  Finset.univ.filter fun u ↦
    u.AvoidsPattern π ∧ restrictSmallest n (Nat.le_add_right n m) u = w

/-- At depth `0`, the fiber of `w` has cardinality `1` if `w` avoids `π` and `0` otherwise. -/
theorem card_avoidingFibers_zero (π : PatternPerm) (n : ℕ) (w : Perm (Fin n)) :
    (avoidingFibers π n 0 w).card = if w.AvoidsPattern π then 1 else 0 := by
  have hself : ∀ u : Perm (Fin (n + 0)), restrictSmallest n (Nat.le_add_right n 0) u = u :=
    fun u ↦ restrictSmallest_self u
  split_ifs with hw
  · rw [show avoidingFibers π n 0 w = {w} from by
      ext u; simp only [avoidingFibers, Finset.mem_filter, Finset.mem_univ, true_and, hself,
        Finset.mem_singleton]; exact ⟨(·.2), fun h ↦ ⟨h ▸ hw, h⟩⟩, Finset.card_singleton]
  · rw [show avoidingFibers π n 0 w = ∅ from by
      ext u; simp only [avoidingFibers, Finset.mem_filter, Finset.mem_univ, true_and, hself,
        Finset.notMem_empty, iff_false, not_and]; rintro hu rfl; exact hw hu, Finset.card_empty]

/-- General generating-tree branching identity: the depth `m + 1` fiber above `w` decomposes
disjointly into the depth `m` fibers above `insertMax w j` for active sites `j`. -/
theorem card_avoidingFibers_succ (π : PatternPerm) (n m : ℕ) (w : Perm (Fin n)) :
    (avoidingFibers π n (m + 1) w).card =
      ∑ j ∈ activeSites π w, (avoidingFibers π (n + 1) m (insertMax w j)).card := by
  have hadd : n + (m + 1) = (n + 1) + m := by omega
  have hbi : avoidingFibers π n (m + 1) w = (activeSites π w).biUnion fun j ↦
      (avoidingFibers π (n + 1) m (insertMax w j)).image (castPerm hadd.symm) := by
    ext u
    simp only [avoidingFibers, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, mem_activeSites, isActiveSite_def]
    constructor
    · rintro ⟨hu_av, hu_res⟩
      let v : Perm (Fin ((n + 1) + m)) := castPerm hadd u
      have hv_av : v.AvoidsPattern π := (avoidsPattern_castPerm_iff hadd u π).mpr hu_av
      let v₁ := restrictSmallest (n + 1) (Nat.le_add_right (n + 1) m) v
      have hdel : deleteMax v₁ = w := by
        rw [← restrictSmallest_succ_self, restrictSmallest_restrictSmallest,
          restrictSmallest_castPerm]; exact hu_res
      let j := v₁.symm (Fin.last n)
      have hins : insertMax w j = v₁ := hdel ▸ insertMax_deleteMax v₁
      refine ⟨j, hins.symm ▸ hv_av.restrictSmallest _, v, ⟨hv_av, hins.symm⟩, ?_⟩
      simp [v, castPerm_castPerm, castPerm_refl]
    · rintro ⟨j, _, v, ⟨hv_av, hv_res⟩, rfl⟩
      refine ⟨(avoidsPattern_castPerm_iff hadd.symm v π).mpr hv_av, ?_⟩
      rw [restrictSmallest_castPerm,
        ← restrictSmallest_restrictSmallest (Nat.le_succ n) (Nat.le_add_right (n + 1) m) v,
        hv_res, restrictSmallest_succ_self, deleteMax_insertMax]
  have hdisj : (activeSites π w : Set (Fin (n + 1))).PairwiseDisjoint fun j ↦
      (avoidingFibers π (n + 1) m (insertMax w j)).image (castPerm hadd.symm) := by
    intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro u hu1 hu2
    rcases Finset.mem_image.mp hu1 with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hu2 with ⟨v₂, hv₂, heq⟩
    obtain rfl := castPerm_injective hadd.symm heq
    have hins : insertMax w j₁ = insertMax w j₂ :=
      (Finset.mem_filter.mp hv₁).2.2.symm.trans (Finset.mem_filter.mp hv₂).2.2
    exact hne (by simpa only [insertMax_symm_last] using congrArg (·.symm (Fin.last n)) hins)
  rw [hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_image_of_injective _ (castPerm_injective _)

end AvoidingFibers

section Label4132

private def has132From {m : ℕ} (w : Perm (Fin m)) (j : ℕ) : Prop :=
  ∃ a b c : Fin m, j ≤ a.val ∧ a < b ∧ b < c ∧ w a < w c ∧ w c < w b

private lemma has132From_anti {m : ℕ} {w : Perm (Fin m)} {j₁ j₂ : ℕ}
    (hle : j₁ ≤ j₂) (h : has132From w j₂) : has132From w j₁ :=
  let ⟨a, b, c, ha, hab, hbc, hac, hcb⟩ := h; ⟨a, b, c, hle.trans ha, hab, hbc, hac, hcb⟩

private lemma not_has132From_of_add_two_ge {m : ℕ} (w : Perm (Fin m)) {j : ℕ}
    (hj : m ≤ j + 2) : ¬ has132From w j := by
  rintro ⟨a, b, c, ha, hab, hbc, _, _⟩
  have := Fin.lt_def.mp hab; have := Fin.lt_def.mp hbc; have := c.isLt; omega

private lemma succAbove_lt_iff_val {m : ℕ} (j : Fin (m + 1)) (a : Fin m) :
    j.succAbove a < j ↔ a.val < j.val := by
  by_cases h : a.castSucc < j <;>
    (simp [Fin.succAbove, h, Fin.lt_def]; rw [Fin.lt_def] at h; simp at h; omega)

private lemma lt_succAbove_iff_val {m : ℕ} (j : Fin (m + 1)) (a : Fin m) :
    j < j.succAbove a ↔ j.val ≤ a.val := by
  by_cases h : a.castSucc < j <;>
    simp [Fin.succAbove, h, Fin.lt_def]; rw [Fin.lt_def] at h; simp at h; omega

private lemma le_val_succAbove {m : ℕ} (j : Fin (m + 1)) (a : Fin m) :
    a.val ≤ (j.succAbove a).val := by
  by_cases h : a.castSucc < j <;> simp [Fin.succAbove, h]

/-- Number of inactive insertion sites of `w : Perm (Fin m)` for `4132`-avoidance, i.e.,
indices `j : Fin (m + 1)` from which a `132` pattern occurs in the suffix `w[j..m-1]`. -/
def inactCount4132 {m : ℕ} (w : Perm (Fin m)) : ℕ :=
  (Finset.univ.filter fun j : Fin (m + 1) ↦
    ∃ a b c : Fin m, j.val ≤ a.val ∧ a < b ∧ b < c ∧ w a < w c ∧ w c < w b).card

private lemma has132From_iff_lt_inactCount4132 {m : ℕ} (w : Perm (Fin m)) (j : ℕ) :
    has132From w j ↔ j < inactCount4132 w := by
  set S : Finset (Fin (m + 1)) := Finset.univ.filter fun i : Fin (m + 1) ↦
    ∃ a b c : Fin m, i.val ≤ a.val ∧ a < b ∧ b < c ∧ w a < w c ∧ w c < w b
  have hmemS : ∀ i : Fin (m + 1), i ∈ S ↔ has132From w i.val := fun i ↦ by simp [S, has132From]
  change has132From w j ↔ j < S.card
  by_cases hS : S.Nonempty
  · let M := S.max' hS
    have hM_has : has132From w M.val := (hmemS M).mp (Finset.max'_mem S hS)
    have hS_eq : S = Finset.Iic M := by
      ext i; rw [hmemS, Finset.mem_Iic]
      exact ⟨fun hi ↦ Finset.le_max' S i ((hmemS i).mpr hi),
        fun hi ↦ has132From_anti (Fin.le_def.mp hi) hM_has⟩
    rw [hS_eq, Fin.card_Iic]
    refine ⟨fun hj ↦ ?_, fun hj ↦ has132From_anti (Nat.lt_succ_iff.mp hj) hM_has⟩
    have hjm : j < m + 1 := by
      by_contra hge; exact not_has132From_of_add_two_ge w (by omega) hj
    exact Nat.lt_succ_of_le (Fin.le_def.mp (Finset.le_max' S ⟨j, hjm⟩ ((hmemS _).mpr hj)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    refine ⟨fun hj ↦ ?_, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
    have hjm : j < m + 1 := by
      by_contra hge; exact not_has132From_of_add_two_ge w (by omega) hj
    have hmem : (⟨j, hjm⟩ : Fin (m + 1)) ∈ S := (hmemS _).mpr hj
    rw [Finset.not_nonempty_iff_eq_empty.mp hS] at hmem; exact absurd hmem (Finset.notMem_empty _)

private lemma inactCount4132_add_one_le {m : ℕ} (hm : 0 < m) (w : Perm (Fin m)) :
    inactCount4132 w + 1 ≤ m := by
  by_contra h
  exact not_has132From_of_add_two_ge w (by omega)
    ((has132From_iff_lt_inactCount4132 w (m - 1)).mpr (by omega))

/-- Largest shifted index `a.val + 1` with `a < j` for which some `b ≥ j` satisfies `w a < w b`,
or `0` if no such `a` exists. -/
def pred4132 {m : ℕ} (w : Perm (Fin m)) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin m ↦
    a.val < j ∧ ∃ b : Fin m, j ≤ b.val ∧ w a < w b).sup fun a ↦ a.val + 1

private lemma pred4132_le_iff {m : ℕ} (w : Perm (Fin m)) (j k : ℕ) :
    pred4132 w j ≤ k ↔
      ∀ a : Fin m, a.val < j → (∃ b : Fin m, j ≤ b.val ∧ w a < w b) → a.val + 1 ≤ k := by
  simp only [pred4132, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and, and_imp]

private lemma lt_pred4132_iff {m : ℕ} (w : Perm (Fin m)) (j k : ℕ) :
    k < pred4132 w j ↔
      ∃ a : Fin m, k ≤ a.val ∧ a.val < j ∧ ∃ b : Fin m, j ≤ b.val ∧ w a < w b := by
  rw [← not_le, pred4132_le_iff]; push Not
  exact ⟨fun ⟨a, haj, hb, hka⟩ ↦ ⟨a, by omega, haj, hb⟩,
    fun ⟨a, hka, haj, hb⟩ ↦ ⟨a, haj, hb, by omega⟩⟩

private lemma pred4132_le_self {m : ℕ} (w : Perm (Fin m)) (j : ℕ) : pred4132 w j ≤ j :=
  (pred4132_le_iff w j j).mpr fun _ haj _ ↦ haj

private lemma pred4132_of_ge {m : ℕ} (w : Perm (Fin m)) {j : ℕ} (hj : m ≤ j) :
    pred4132 w j = 0 :=
  Nat.eq_zero_of_le_zero <| (pred4132_le_iff w j 0).mpr fun _ _ ⟨b, hjb, _⟩ ↦ by
    have := b.isLt; omega

/-- Generating-tree label `(k, A)` of a permutation `w : Perm (Fin m)` for `4132`-avoidance. -/
def label4132 {m : ℕ} (w : Perm (Fin m)) : ℕ × Finset ℕ :=
  let c := inactCount4132 w
  let k := m + 1 - c
  let A := ((Finset.Icc c (m - 1)).filter fun j ↦ c < pred4132 w j).image fun j ↦
    m + 2 - pred4132 w j
  (k, A)

/-- For a `4132`-avoiding permutation `w`, a site `j` is active iff `inactCount4132 w ≤ j.val`. -/
theorem mem_activeSites_perm4132_iff {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm4132) (j : Fin (m + 1)) :
    j ∈ activeSites perm4132 w ↔ inactCount4132 w ≤ j.val := by
  rw [mem_activeSites, isActiveSite_def, avoidsPattern_iff, ← not_lt,
    ← has132From_iff_lt_inactCount4132]
  refine not_congr ?_; rw [containsPattern_perm4132_iff]
  constructor
  · rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, h13, h32, h20⟩
    have hi1 : i₁ ≠ j :=
      fun h ↦ not_lt_of_ge (Fin.le_last _) (by rwa [h, insertMax_apply_self] at h13)
    have hi2 : i₂ ≠ j :=
      fun h ↦ not_lt_of_ge (Fin.le_last _) (by rwa [h, insertMax_apply_self] at h20)
    have hi3 : i₃ ≠ j :=
      fun h ↦ not_lt_of_ge (Fin.le_last _) (by rwa [h, insertMax_apply_self] at h32)
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi1
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hi2
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hi3
    simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at h13 h32
    by_cases hi0 : i₀ = j
    · rw [hi0, lt_succAbove_iff_val] at h01
      exact ⟨a, b, c, h01, (Fin.succAbove_lt_succAbove_iff (p := j)).mp h12,
        (Fin.succAbove_lt_succAbove_iff (p := j)).mp h23, h13, h32⟩
    · obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hi0
      simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at h20
      exact absurd ⟨d, a, b, c, (Fin.succAbove_lt_succAbove_iff (p := j)).mp h01,
        (Fin.succAbove_lt_succAbove_iff (p := j)).mp h12,
        (Fin.succAbove_lt_succAbove_iff (p := j)).mp h23, h13, h32, h20⟩
        ((containsPattern_perm4132_iff w).not.mp ((avoidsPattern_iff _ _).mp hw))
  · rintro ⟨a, b, c, ha, hab, hbc, hac, hcb⟩
    exact ⟨j, j.succAbove a, j.succAbove b, j.succAbove c, (lt_succAbove_iff_val j a).mpr ha,
      (Fin.succAbove_lt_succAbove_iff (p := j)).mpr hab,
      (Fin.succAbove_lt_succAbove_iff (p := j)).mpr hbc,
      by simpa [insertMax_apply_succAbove] using hac,
      by simpa [insertMax_apply_succAbove] using hcb,
      by rw [insertMax_apply_succAbove, insertMax_apply_self]; exact Fin.castSucc_lt_last _⟩

/-- The number of active sites of a `4132`-avoiding permutation equals `(label4132 w).1`. -/
theorem activeSiteCountFor_perm4132 {m : ℕ} {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm4132) : activeSiteCountFor perm4132 w = (label4132 w).1 := by
  rw [activeSiteCountFor_def, show activeSites perm4132 w =
    Finset.univ.filter fun j : Fin (m + 1) ↦ inactCount4132 w ≤ j.val from by
      ext j; simp [mem_activeSites_perm4132_iff hw]]
  have hcard : (Finset.univ.filter fun j : Fin (m + 1) ↦ inactCount4132 w ≤ j.val).card =
      (Finset.Icc (inactCount4132 w) m).card :=
    Finset.card_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hj).2, Nat.le_of_lt_succ j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hk).1⟩, rfl⟩)
  rw [hcard, Nat.card_Icc]; rfl

/-- Every nonempty permutation has at least `2` active sites in its `4132` label. -/
theorem two_le_label4132_fst {m : ℕ} (hm : 0 < m) (w : Perm (Fin m)) : 2 ≤ (label4132 w).1 := by
  have := inactCount4132_add_one_le hm w; dsimp only [label4132]; omega

/-- For `0 < m`, the label set `(label4132 w).2` is a subset of `Finset.Icc 3 (label4132 w).1`. -/
theorem label4132_snd_subset {m : ℕ} (hm : 0 < m) (w : Perm (Fin m)) :
    (label4132 w).2 ⊆ Finset.Icc 3 (label4132 w).1 := by
  intro a ha; dsimp only [label4132] at ha ⊢
  rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
  rcases Finset.mem_filter.mp hj with ⟨hjI, hlt⟩
  have := (Finset.mem_Icc.mp hjI).2; have := pred4132_le_self w j
  rw [Finset.mem_Icc]; omega

/-- Inserting the maximum at an active site `j ≥ inactCount4132 w` updates `inactCount4132` to
`max (inactCount4132 w) (pred4132 w j.val)`. -/
theorem inactCount4132_insertMax {m : ℕ} {w : Perm (Fin m)} {j : Fin (m + 1)}
    (hj : inactCount4132 w ≤ j.val) :
    inactCount4132 (insertMax w j) = max (inactCount4132 w) (pred4132 w j.val) := by
  have hiff : ∀ k : ℕ, k < inactCount4132 (insertMax w j) ↔
      k < max (inactCount4132 w) (pred4132 w j.val) := by
    intro k
    rw [← has132From_iff_lt_inactCount4132, lt_max_iff, ← has132From_iff_lt_inactCount4132,
      lt_pred4132_iff]
    constructor
    · rintro ⟨x, y, z, hkx, hxy, hyz, hxz, hzy⟩
      have hx : x ≠ j :=
        fun h ↦ not_lt_of_ge (Fin.le_last _) (by rwa [h, insertMax_apply_self] at hxz)
      have hz : z ≠ j :=
        fun h ↦ not_lt_of_ge (Fin.le_last _) (by rwa [h, insertMax_apply_self] at hzy)
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hx
      obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hz
      simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hxz
      by_cases hy : y = j
      · rw [hy, succAbove_lt_iff_val] at hxy; rw [hy, lt_succAbove_iff_val] at hyz
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hxy)] at hkx
        exact Or.inr ⟨a, by simpa using hkx, hxy, c, hyz, hxz⟩
      · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hy
        simp only [insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hzy
        have ha_has : has132From w a.val :=
          ⟨a, b, c, le_rfl, (Fin.succAbove_lt_succAbove_iff (p := j)).mp hxy,
            (Fin.succAbove_lt_succAbove_iff (p := j)).mp hyz, hxz, hzy⟩
        have ha_lt : a.val < j.val :=
          lt_of_lt_of_le ((has132From_iff_lt_inactCount4132 w a.val).mp ha_has) hj
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr ha_lt)] at hkx
        exact Or.inl (has132From_anti (by simpa using hkx) ha_has)
    · rintro (⟨a, b, c, hka, hab, hbc, hac, hcb⟩ | ⟨a, hka, haj, b, hjb, hab⟩)
      · exact ⟨j.succAbove a, j.succAbove b, j.succAbove c, hka.trans (le_val_succAbove j a),
          (Fin.succAbove_lt_succAbove_iff (p := j)).mpr hab,
          (Fin.succAbove_lt_succAbove_iff (p := j)).mpr hbc,
          by simpa [insertMax_apply_succAbove] using hac,
          by simpa [insertMax_apply_succAbove] using hcb⟩
      · exact ⟨j.succAbove a, j, j.succAbove b, hka.trans (le_val_succAbove j a),
          (succAbove_lt_iff_val j a).mpr haj, (lt_succAbove_iff_val j b).mpr hjb,
          by simpa [insertMax_apply_succAbove] using hab,
          by rw [insertMax_apply_succAbove, insertMax_apply_self]; exact Fin.castSucc_lt_last _⟩
  exact le_antisymm (not_lt.mp fun h ↦ Nat.lt_irrefl _ ((hiff _).mp h))
    (not_lt.mp fun h ↦ Nat.lt_irrefl _ ((hiff _).mpr h))

private lemma pred4132_eq_self_of_gt_inactCount {m : ℕ} (w : Perm (Fin m)) {j : ℕ}
    (hgt : inactCount4132 w < pred4132 w j) : pred4132 w j = j := by
  have hle := pred4132_le_self w j
  have hltm : j < m := by by_contra hge; rw [pred4132_of_ge w (by omega)] at hgt; omega
  by_contra hne
  obtain ⟨a, hpa, haj, b, hjb, hab⟩ := (lt_pred4132_iff w j (pred4132 w j - 1)).mp (by omega)
  have hap : a.val + 1 = pred4132 w j := by
    have := (pred4132_le_iff w j (pred4132 w j)).mp le_rfl a haj ⟨b, hjb, hab⟩; omega
  let a' : Fin m := ⟨j - 1, by omega⟩
  have haa' : a < a' := Fin.lt_def.mpr (by dsimp [a']; omega)
  have ha'b : a' < b := Fin.lt_def.mpr (by dsimp [a']; omega)
  have hba' : w b < w a' := by
    rcases lt_or_gt_of_ne (fun h ↦ ha'b.ne (w.injective h)) with hlt' | hgt'
    · exfalso
      have := (pred4132_le_iff w j (pred4132 w j)).mp le_rfl a' (by dsimp [a']; omega)
        ⟨b, hjb, hlt'⟩
      dsimp [a'] at this; omega
    · exact hgt'
  exact Nat.lt_irrefl _ ((has132From_iff_lt_inactCount4132 w _).mp
    ⟨a, a', b, by omega, haa', ha'b, hab, hba'⟩)

private lemma lt_pred4132_iff_exists_right {m : ℕ} (w : Perm (Fin m)) {j : ℕ}
    (hcj : inactCount4132 w < j) (hjm : j < m) :
    inactCount4132 w < pred4132 w j ↔ ∃ b : Fin m, j ≤ b.val ∧ w ⟨j - 1, by omega⟩ < w b := by
  constructor
  · intro hgt
    have heq := pred4132_eq_self_of_gt_inactCount w hgt
    obtain ⟨a, hja, haj, b, hjb, hab⟩ := (lt_pred4132_iff w j (j - 1)).mp (by omega)
    exact ⟨b, hjb, (show a = ⟨j - 1, by omega⟩ from Fin.ext (by simp; omega)) ▸ hab⟩
  · rintro ⟨b, hjb, hab⟩
    exact (lt_pred4132_iff w j (inactCount4132 w)).mpr
      ⟨⟨j - 1, by omega⟩, by simp; omega, by simp; omega, b, hjb, hab⟩

private lemma mem_label4132_snd_iff_pred {m : ℕ} (hm : 0 < m) (w : Perm (Fin m)) (a : ℕ) :
    a ∈ (label4132 w).2 ↔
      3 ≤ a ∧ a ≤ m + 1 - inactCount4132 w ∧ inactCount4132 w < pred4132 w (m + 2 - a) := by
  have hc := inactCount4132_add_one_le hm w
  dsimp only [label4132]
  constructor
  · intro ha
    rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    rcases Finset.mem_filter.mp hj with ⟨hjI, hgt⟩
    have := (Finset.mem_Icc.mp hjI).2
    have heq := pred4132_eq_self_of_gt_inactCount w hgt
    rw [heq] at hgt ⊢
    refine ⟨by omega, by omega, ?_⟩
    rw [show m + 2 - (m + 2 - j) = j by omega, heq]; exact hgt
  · rintro ⟨ha3, hak, hgt⟩
    have heq := pred4132_eq_self_of_gt_inactCount w hgt
    refine Finset.mem_image.mpr ⟨m + 2 - a, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgt⟩, ?_⟩
    rw [heq]; omega

private lemma exists_right_insertMax_iff {m : ℕ} (w : Perm (Fin m)) (j : Fin (m + 1))
    {x : ℕ} (hx : x < m + 1) :
    (∃ b : Fin (m + 1), x + 1 ≤ b.val ∧ insertMax w j ⟨x, hx⟩ < insertMax w j b) ↔
      x < j.val ∨
        (j.val < x ∧ ∃ (h : x - 1 < m) (b : Fin m), x ≤ b.val ∧ w ⟨x - 1, h⟩ < w b) := by
  by_cases hlt : x < j.val
  · simp only [hlt, true_or, iff_true]
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq
      (show (⟨x, hx⟩ : Fin (m + 1)) ≠ j from fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega)
    refine ⟨j, hlt, ?_⟩
    rw [← ha, insertMax_apply_succAbove, insertMax_apply_self]; exact Fin.castSucc_lt_last _
  · by_cases heq : x = j.val
    · subst heq; simp only [lt_irrefl, false_and, or_false, iff_false, not_exists, not_and]
      intro b _; rw [show (⟨j.val, hx⟩ : Fin (m + 1)) = j from Fin.ext rfl, insertMax_apply_self]
      exact not_lt_of_ge (Fin.le_last _)
    · have hgt : j.val < x := by omega
      simp only [hlt, hgt, true_and, false_or]
      have hx_sa : (⟨x, hx⟩ : Fin (m + 1)) = j.succAbove ⟨x - 1, by omega⟩ := by
        apply Fin.ext
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]
        simp; omega
      constructor
      · rintro ⟨b, hxb, hltb⟩
        obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq
          (show b ≠ j from fun h ↦ by have := congrArg Fin.val h; omega)
        have hjb' : j.val ≤ b'.val := (lt_succAbove_iff_val j b').mp (Fin.lt_def.mpr (by omega))
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hjb')] at hxb
        rw [hx_sa, insertMax_apply_succAbove, insertMax_apply_succAbove] at hltb
        exact ⟨by omega, b', by simp at hxb; omega, Fin.castSucc_lt_castSucc_iff.mp hltb⟩
      · rintro ⟨_, b', hxb', hltb'⟩
        refine ⟨j.succAbove b', ?_, ?_⟩
        · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp; omega
        · rw [hx_sa, insertMax_apply_succAbove, insertMax_apply_succAbove]
          exact Fin.castSucc_lt_castSucc_iff.mpr hltb'

private lemma mem_label4132_insertMax_snd_iff {m : ℕ} (hm : 0 < m) (w : Perm (Fin m))
    (j : Fin (m + 1)) (hj : inactCount4132 w ≤ j.val) (a : ℕ) :
    a ∈ (label4132 (insertMax w j)).2 ↔
      3 ≤ a ∧ a ≤ m + 2 - max (inactCount4132 w) (pred4132 w j.val) ∧
        (m + 2 - a < j.val ∨ (j.val < m + 2 - a ∧ a ∈ (label4132 w).2)) := by
  have hc := inactCount4132_add_one_le hm w
  rw [mem_label4132_snd_iff_pred (Nat.succ_pos m), inactCount4132_insertMax hj]
  refine and_congr_right fun ha3 ↦ and_congr_right fun hak ↦ ?_
  have hcj : max (inactCount4132 w) (pred4132 w j.val) < m + 3 - a := by omega
  have hltm : m + 3 - a < m + 1 := by omega
  change max (inactCount4132 w) (pred4132 w j.val) < (insertMax w j).pred4132 (m + 3 - a) ↔ _
  rw [← inactCount4132_insertMax hj,
    lt_pred4132_iff_exists_right (insertMax w j) (inactCount4132_insertMax hj ▸ hcj) hltm]
  have hsub : m + 3 - a - 1 = m + 2 - a := by omega
  have hex : (∃ b : Fin (m + 1), m + 3 - a ≤ b.val ∧
      insertMax w j ⟨m + 3 - a - 1, by omega⟩ < insertMax w j b) ↔
      (∃ b : Fin (m + 1), (m + 2 - a) + 1 ≤ b.val ∧
        insertMax w j ⟨m + 2 - a, by omega⟩ < insertMax w j b) := by
    refine exists_congr fun b ↦ and_congr (by omega) ?_
    exact Iff.of_eq (congrArg (· < _) (congrArg _ (Fin.ext hsub)))
  rw [hex, exists_right_insertMax_iff w j (by omega)]
  refine or_congr_right (and_congr_right fun hgt ↦ ?_)
  rw [mem_label4132_snd_iff_pred hm, lt_pred4132_iff_exists_right w (by omega) (by omega)]
  have hak' : a ≤ m + 1 - inactCount4132 w := by omega
  exact ⟨fun ⟨_, b, hxb, hwb⟩ ↦ ⟨ha3, hak', b, hxb, hwb⟩,
    fun ⟨_, _, b, hxb, hwb⟩ ↦ ⟨by omega, b, hxb, hwb⟩⟩

private lemma multiset_union_Icc_shift {k : ℕ} {A : Finset ℕ} (hk : 2 ≤ k)
    (hA : A ⊆ Finset.Icc 3 k) :
    ((Finset.Icc 2 k \ A).val.map fun x ↦ (k + 1, A ∪ Finset.Icc (x + 1) (k + 1))) =
      ((Finset.Icc 3 (k + 1) \ A).val.map fun b ↦ (k + 1, A ∪ Finset.Icc b (k + 1))) := by
  have hnd1 : ((Finset.Icc 2 k \ A).val.map fun x ↦
      (k + 1, A ∪ Finset.Icc (x + 1) (k + 1))).Nodup :=
    (Finset.Icc 2 k \ A).nodup.map_on fun x₁ hx₁ x₂ hx₂ heq ↦ by
      have hs : A ∪ Finset.Icc (x₁ + 1) (k + 1) = A ∪ Finset.Icc (x₂ + 1) (k + 1) :=
        congrArg Prod.snd heq
      simp only [Finset.mem_val, Finset.mem_sdiff, Finset.mem_Icc] at hx₁ hx₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm : x₂ ∈ A ∪ Finset.Icc (x₂ + 1) (k + 1) :=
          hs ▸ Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [Finset.mem_union, Finset.mem_Icc] at hm; exact hm.elim hx₂.2 (by omega)
      · have hm : x₁ ∈ A ∪ Finset.Icc (x₁ + 1) (k + 1) :=
          hs.symm ▸ Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [Finset.mem_union, Finset.mem_Icc] at hm; exact hm.elim hx₁.2 (by omega)
  have hnd2 : ((Finset.Icc 3 (k + 1) \ A).val.map fun b ↦
      (k + 1, A ∪ Finset.Icc b (k + 1))).Nodup :=
    (Finset.Icc 3 (k + 1) \ A).nodup.map_on fun b₁ hb₁ b₂ hb₂ heq ↦ by
      have hs : A ∪ Finset.Icc b₁ (k + 1) = A ∪ Finset.Icc b₂ (k + 1) := congrArg Prod.snd heq
      simp only [Finset.mem_val, Finset.mem_sdiff, Finset.mem_Icc] at hb₁ hb₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm : b₁ ∈ A ∪ Finset.Icc b₂ (k + 1) :=
          hs ▸ Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨le_rfl, hb₁.1.2⟩)
        rw [Finset.mem_union, Finset.mem_Icc] at hm; exact hm.elim hb₁.2 (by omega)
      · have hm : b₂ ∈ A ∪ Finset.Icc b₁ (k + 1) :=
          hs.symm ▸ Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨le_rfl, hb₂.1.2⟩)
        rw [Finset.mem_union, Finset.mem_Icc] at hm; exact hm.elim hb₂.2 (by omega)
  refine (Multiset.Nodup.ext hnd1 hnd2).mpr fun p ↦ ?_
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_sdiff, Finset.mem_Icc]
  constructor
  · rintro ⟨x, ⟨⟨hx2, hxk⟩, hxA⟩, rfl⟩
    let T := (Finset.Icc 3 (k + 1) \ A).filter (x < ·)
    have hTne : T.Nonempty := ⟨k + 1, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, fun h ↦ by have := Finset.mem_Icc.mp (hA h); omega⟩,
      by omega⟩⟩
    let b := T.min' hTne
    have hb := Finset.mem_filter.mp (Finset.min'_mem T hTne)
    have hb' := Finset.mem_sdiff.mp hb.1; have hbI := Finset.mem_Icc.mp hb'.1
    refine ⟨b, ⟨hbI, hb'.2⟩, Prod.ext rfl (by
      ext y; simp only [Finset.mem_union, Finset.mem_Icc]
      refine ⟨fun h ↦ h.elim Or.inl fun ⟨_, _⟩ ↦ Or.inr ⟨by omega, by omega⟩,
        fun h ↦ h.elim Or.inl fun ⟨hyx, hyk⟩ ↦ ?_⟩
      by_cases hyb : b ≤ y
      · exact Or.inr ⟨hyb, hyk⟩
      · left; by_contra hyA'
        have := Finset.min'_le T y (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hyk⟩, hyA'⟩, by omega⟩)
        omega)⟩
  · rintro ⟨b, ⟨⟨hb3, hbk⟩, hbA⟩, rfl⟩
    let T := (Finset.Icc 2 k \ A).filter (· < b)
    have hTne : T.Nonempty := ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, fun h ↦ by have := Finset.mem_Icc.mp (hA h); omega⟩,
      by omega⟩⟩
    let x := T.max' hTne
    have hx := Finset.mem_filter.mp (Finset.max'_mem T hTne)
    have hx' := Finset.mem_sdiff.mp hx.1; have hxI := Finset.mem_Icc.mp hx'.1
    refine ⟨x, ⟨hxI, hx'.2⟩, Prod.ext rfl (by
      ext y; simp only [Finset.mem_union, Finset.mem_Icc]
      refine ⟨fun h ↦ h.elim Or.inl fun ⟨hyx, hyk⟩ ↦ ?_,
        fun h ↦ h.elim Or.inl fun ⟨_, _⟩ ↦ Or.inr ⟨by omega, by omega⟩⟩
      by_cases hyb : b ≤ y
      · exact Or.inr ⟨hyb, hyk⟩
      · left; by_contra hyA'
        have := Finset.le_max' T y (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hyA'⟩, by omega⟩)
        omega)⟩

/-- The multiset of child labels obtained by inserting `Fin.last m` at all active sites of a
`4132`-avoiding permutation `w` equals `bonaTreeChildren (label4132 w).1 (label4132 w).2`. -/
theorem map_label4132_activeSites_perm4132 {m : ℕ} (hm : 0 < m) {w : Perm (Fin m)}
    (hw : w.AvoidsPattern perm4132) :
    ((activeSites perm4132 w).val.map fun j ↦ label4132 (insertMax w j)) =
      bonaTreeChildren (label4132 w).1 (label4132 w).2 := by
  set c := inactCount4132 w; set k := (label4132 w).1; set A := (label4132 w).2
  have hc : c + 1 ≤ m := inactCount4132_add_one_le hm w
  have hk_eq : k = m + 1 - c := rfl
  let j₀ : Fin (m + 1) := ⟨c, by omega⟩
  let S₁ := (activeSites perm4132 w).filter fun j ↦ c < pred4132 w j.val
  let S₂ := (activeSites perm4132 w).filter fun j ↦ c < j.val ∧ pred4132 w j.val ≤ c
  have hpart : activeSites perm4132 w = S₁ ∪ ({j₀} ∪ S₂) := by
    ext j
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      mem_activeSites_perm4132_iff hw]
    refine ⟨fun hj ↦ ?_, fun h ↦ h.elim (·.1) (fun h' ↦ h'.elim (fun h0 ↦ h0 ▸ le_rfl) (·.1))⟩
    by_cases hgt : c < pred4132 w j.val
    · exact Or.inl ⟨hj, hgt⟩
    · by_cases heq : j.val = c
      · exact Or.inr (Or.inl (Fin.ext heq))
      · exact Or.inr (Or.inr ⟨hj, by omega, by omega⟩)
  have hdisj02 : _root_.Disjoint ({j₀} : Finset (Fin (m + 1))) S₂ := by
    rw [Finset.disjoint_singleton_left]; simp [S₂, j₀]
  have hdisj1 : _root_.Disjoint S₁ ({j₀} ∪ S₂) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    have hgt := (Finset.mem_filter.mp hj1).2
    rcases Finset.mem_union.mp hj2 with hj0 | hj2'
    · rw [Finset.mem_singleton.mp hj0] at hgt
      have := pred4132_le_self w j₀.val; dsimp [j₀] at this hgt; omega
    · exact absurd hgt (not_lt_of_ge (Finset.mem_filter.mp hj2').2.2)
  have hval_part :
      (activeSites perm4132 w).val = S₁.val + ({j₀} : Finset (Fin (m + 1))).val + S₂.val := by
    rw [hpart, ← Finset.disjUnion_eq_union _ _ hdisj1, Finset.disjUnion_val,
      ← Finset.disjUnion_eq_union _ _ hdisj02, Finset.disjUnion_val, add_assoc]
  rw [hval_part, Multiset.map_add, Multiset.map_add]
  have hmap0 : ({j₀} : Finset (Fin (m + 1))).val.map (fun j ↦ label4132 (insertMax w j)) =
      {(k + 1, A)} := by
    simp only [Finset.singleton_val, Multiset.map_singleton, Multiset.singleton_inj]
    have hmax : max c (pred4132 w j₀.val) = c := max_eq_left (pred4132_le_self w c)
    refine Prod.ext (by dsimp [label4132]; rw [inactCount4132_insertMax le_rfl, hmax]; omega) ?_
    ext a; rw [mem_label4132_insertMax_snd_iff hm w j₀ le_rfl, hmax]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.elim (by dsimp [j₀]; omega) (·.2), fun ha ↦
      have := Finset.mem_Icc.mp (label4132_snd_subset hm w ha)
      ⟨this.1, by omega, Or.inr ⟨by dsimp [j₀]; omega, ha⟩⟩⟩
  have hmap1 : S₁.val.map (fun j ↦ label4132 (insertMax w j)) =
      A.val.map fun a ↦ (a, A.filter (· < a)) := by
    have hbij : S₁.image (fun j : Fin (m + 1) ↦ m + 2 - j.val) = A := by
      ext a
      simp only [Finset.mem_image, S₁, Finset.mem_filter, mem_activeSites_perm4132_iff hw]
      rw [mem_label4132_snd_iff_pred hm]
      constructor
      · rintro ⟨j, ⟨_, hgt⟩, rfl⟩
        have heq := pred4132_eq_self_of_gt_inactCount w hgt
        have hjm : j.val < m := by by_contra h; rw [pred4132_of_ge w (by omega)] at hgt; omega
        exact ⟨by omega, by omega, by rwa [show m + 2 - (m + 2 - j.val) = j.val by omega]⟩
      · rintro ⟨ha3, hak, hgt⟩
        exact ⟨⟨m + 2 - a, by omega⟩, ⟨by dsimp; omega, hgt⟩, by dsimp; omega⟩
    have hval : A.val = S₁.val.map (fun j : Fin (m + 1) ↦ m + 2 - j.val) := by
      rw [← hbij, Finset.image_val, Multiset.Nodup.dedup]
      exact S₁.nodup.map_on fun j₁ _ j₂ _ h ↦ Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega)
    rw [hval, Multiset.map_map]
    refine Multiset.map_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_filter.mp (Finset.mem_val.mp hj)
    have hcj := (mem_activeSites_perm4132_iff hw j).mp hj'.1
    have hpeq := pred4132_eq_self_of_gt_inactCount w hj'.2
    have hmax : max c (pred4132 w j.val) = j.val := by rw [hpeq]; exact max_eq_right hcj
    refine Prod.ext (by dsimp [label4132]; rw [inactCount4132_insertMax hcj, hmax]) ?_
    ext a
    dsimp only [Function.comp_apply]
    rw [mem_label4132_insertMax_snd_iff hm w j hcj, hmax, Finset.mem_filter]
    exact ⟨fun ⟨_, hak, h⟩ ↦ ⟨h.elim (by omega) (·.2), by omega⟩, fun ⟨ha, halt⟩ ↦
      have := Finset.mem_Icc.mp (label4132_snd_subset hm w ha)
      ⟨this.1, by omega, Or.inr ⟨by omega, ha⟩⟩⟩
  have hmap2 : S₂.val.map (fun j ↦ label4132 (insertMax w j)) =
      (Finset.Icc 3 (k + 1) \ A).val.map fun b ↦ (k + 1, A ∪ Finset.Icc b (k + 1)) := by
    have hbij : S₂.image (fun j : Fin (m + 1) ↦ m + 2 - j.val) = Finset.Icc 2 k \ A := by
      ext x
      simp only [Finset.mem_image, S₂, Finset.mem_filter, mem_activeSites_perm4132_iff hw,
        Finset.mem_sdiff, Finset.mem_Icc]
      rw [mem_label4132_snd_iff_pred hm]
      constructor
      · rintro ⟨j, ⟨_, hcj, hle⟩, rfl⟩
        have := j.isLt
        exact ⟨⟨by omega, by omega⟩, fun ⟨_, _, hgt⟩ ↦ by
          rw [show m + 2 - (m + 2 - j.val) = j.val by omega] at hgt; omega⟩
      · rintro ⟨⟨hx2, hxk⟩, hxA⟩
        refine ⟨⟨m + 2 - x, by omega⟩, ⟨by dsimp; omega, by dsimp; omega, ?_⟩, by dsimp; omega⟩
        by_contra hgt; push Not at hgt
        dsimp only at hgt
        have hjm : m + 2 - x < m := by
          by_contra h; rw [pred4132_of_ge w (by omega)] at hgt; omega
        exact hxA ⟨by omega, by omega, hgt⟩
    have hval : (Finset.Icc 2 k \ A).val = S₂.val.map (fun j : Fin (m + 1) ↦ m + 2 - j.val) := by
      rw [← hbij, Finset.image_val, Multiset.Nodup.dedup]
      exact S₂.nodup.map_on fun j₁ _ j₂ _ h ↦ Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega)
    rw [← multiset_union_Icc_shift (two_le_label4132_fst hm w) (label4132_snd_subset hm w),
      hval, Multiset.map_map]
    refine Multiset.map_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_filter.mp (Finset.mem_val.mp hj)
    have hcj := (mem_activeSites_perm4132_iff hw j).mp hj'.1
    have hmax : max c (pred4132 w j.val) = c := max_eq_left hj'.2.2
    have hjl := j.isLt
    refine Prod.ext (by dsimp [label4132]; rw [inactCount4132_insertMax hcj, hmax]; omega) ?_
    ext a
    dsimp only [Function.comp_apply]
    rw [mem_label4132_insertMax_snd_iff hm w j hcj, hmax, Finset.mem_union, Finset.mem_Icc]
    constructor
    · rintro ⟨_, hak, hlt | ⟨_, ha⟩⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl ha
    · rintro (ha | ⟨hlo, hhi⟩)
      · have hI := Finset.mem_Icc.mp (label4132_snd_subset hm w ha)
        have hne : a ≠ m + 2 - j.val := fun heq ↦ by
          have hgt := ((mem_label4132_snd_iff_pred hm w a).mp ha).2.2
          rw [heq, show m + 2 - (m + 2 - j.val) = j.val by omega] at hgt; omega
        exact ⟨hI.1, by omega, (lt_or_ge (m + 2 - a) j.val).imp_right fun h ↦ ⟨by omega, ha⟩⟩
      · exact ⟨by omega, by omega, Or.inl (by omega)⟩
  rw [hmap1, hmap0, hmap2]; rfl

/-- The cardinality of the depth-`m` fiber above a `4132`-avoiding permutation `w : Perm (Fin n)`
(`0 < n`) equals `bonaTreeCount m (label4132 w).1 (label4132 w).2`. -/
theorem card_avoidingFibers_perm4132 (n m : ℕ) (hn : 0 < n) (w : Perm (Fin n))
    (hw : w.AvoidsPattern perm4132) :
    (avoidingFibers perm4132 n m w).card = bonaTreeCount m (label4132 w).1 (label4132 w).2 := by
  induction m generalizing n w with
  | zero => rw [card_avoidingFibers_zero, ite_eq_left_iff.mpr fun h ↦ absurd hw h,
    bonaTreeCount_zero]
  | succ m ih =>
    rw [card_avoidingFibers_succ, bonaTreeCount_succ,
      ← map_label4132_activeSites_perm4132 hn hw, Multiset.map_map, Finset.sum_eq_multiset_sum]
    congr 1
    exact Multiset.map_congr rfl fun j hj ↦ ih (n + 1) (Nat.succ_pos n) (insertMax w j)
      ((isActiveSite_def _ _ _).mp ((mem_activeSites _ _ _).mp hj))

private lemma label4132_fin1 (w : Perm (Fin 1)) : label4132 w = (2, ∅) := by
  have hc : inactCount4132 w = 0 := by have := inactCount4132_add_one_le Nat.zero_lt_one w; omega
  refine Prod.ext (by dsimp [label4132]; omega) (Finset.eq_empty_of_forall_notMem fun a ha ↦ ?_)
  have := label4132_snd_subset Nat.zero_lt_one w ha; dsimp [label4132] at this; rw [hc] at this
  simp at this

/-- The number of `4132`-avoiding permutations of length `m + 1` equals `bonaTreeCount m 2 ∅`. -/
theorem card_avoidsPattern_perm4132_eq_bonaTreeCount (m : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin (m + 1)) ↦ ω.AvoidsPattern perm4132).card =
      bonaTreeCount m 2 ∅ := by
  have hw : (1 : Perm (Fin 1)).AvoidsPattern perm4132 := by
    rw [avoidsPattern_perm4132_iff]; intro i j _ _ hij
    exact absurd (Subsingleton.elim i j) (ne_of_lt hij)
  have h1 := card_avoidingFibers_perm4132 1 m Nat.zero_lt_one 1 hw
  rw [label4132_fin1] at h1; dsimp only at h1; rw [← h1]
  have hcomm : m + 1 = 1 + m := Nat.add_comm m 1
  exact Finset.card_bij (fun ω _ ↦ castPerm hcomm ω)
    (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (avoidsPattern_castPerm_iff hcomm ω perm4132).mpr (Finset.mem_filter.mp hω).2,
      Subsingleton.elim _ _⟩)
    (fun _ _ _ _ h ↦ castPerm_injective hcomm h)
    (fun u hu ↦ ⟨castPerm hcomm.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (avoidsPattern_castPerm_iff hcomm.symm u perm4132).mpr (Finset.mem_filter.mp hu).2.1⟩,
      by simp [castPerm_castPerm, castPerm_refl]⟩)

/-- The number of `1342`-avoiding permutations of length `m + 1` equals `bonaTreeCount m 2 ∅`. -/
theorem card_avoidsPattern_perm1342_eq_bonaTreeCount (m : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin (m + 1)) ↦ ω.AvoidsPattern perm1342).card =
      bonaTreeCount m 2 ∅ := by
  rw [← avoidsFinset_def, ← card_avoidsFinset_inv (m + 1) perm1342, inv_perm1342,
    ← card_avoidsFinset_complement (m + 1) perm1423, complement_perm1423, avoidsFinset_def,
    card_avoidsPattern_perm4132_eq_bonaTreeCount]

end Label4132

section Witnesses

/-- Concrete value `bonaTreeCount 5 2 ∅ = 512`, matching `|S₆(4132)| = |S₆(1342)| = 512`. -/
theorem bonaTreeCount_five_two_empty : bonaTreeCount 5 2 ∅ = 512 := by decide

/-- Concrete `Fin 4` witness separating `4132` from `1342` and exhibiting a nontrivial label
`(4, {3})` with `inactCount4132 = 1`. -/
theorem bonaTree4132_witness_fin4 :
    (perm4132.perm : Perm (Fin 4)).ContainsPattern perm4132 ∧
      (perm4132.perm : Perm (Fin 4)).AvoidsPattern perm1342 ∧
      (perm1342.perm : Perm (Fin 4)).ContainsPattern perm1342 ∧
      (perm1342.perm : Perm (Fin 4)).AvoidsPattern perm4132 ∧
      label4132 (Equiv.swap (1 : Fin 4) 3 * Equiv.swap 2 3) = (4, {3}) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end Witnesses

end Equiv.Perm
