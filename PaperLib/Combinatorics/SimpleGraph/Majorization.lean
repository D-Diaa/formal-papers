module

public import PaperLib.Combinatorics.SimpleGraph.HavelHakimi

import Mathlib.Algebra.BigOperators.Fin

/-!
# Descending Majorization and Unit-Transfer Decomposition

Develops the extremal subset-sum characterization of descending prefix sums, descending majorization
`SimpleGraph.MajorizesDesc` on `List ℕ`, and the unit-transfer decomposition theorem:

1. **Extremal subset sums**: prefix sums of `sortDesc L` are nondecreasing and characterize the
   maximum sum over `m`-element subsets of indices of `L`.
2. **Descending majorization (`MajorizesDesc`)**: reflexivity, transitivity, permutation and
   `sortDesc` invariance, and preservation of list length and total sum.
3. **Descending unit transfers (`IsDescUnitTransfer`)**: every descending unit transfer yields a
   majorization relation, and every pair `MajorizesDesc x y` of nonincreasing lists decomposes into
   a finite sequence of unit transfers decreasing the prefix-gap potential.

## Main declarations

* `SimpleGraph.take_sortDesc_sum_mono`, `SimpleGraph.sum_getElem_le_take_sortDesc_sum`,
  `SimpleGraph.exists_finset_card_eq_and_sum_eq_take_sortDesc`.
* `SimpleGraph.MajorizesDesc`, `SimpleGraph.majorizesDesc_def`, `SimpleGraph.MajorizesDesc.refl`,
  `SimpleGraph.MajorizesDesc.trans`, `SimpleGraph.majorizesDesc_perm_left`,
  `SimpleGraph.majorizesDesc_perm_right`, `SimpleGraph.majorizesDesc_sortDesc_left`,
  `SimpleGraph.majorizesDesc_sortDesc_right`, `SimpleGraph.MajorizesDesc.length_eq`,
  `SimpleGraph.MajorizesDesc.sum_eq`.
* `SimpleGraph.IsDescUnitTransfer`, `SimpleGraph.isDescUnitTransfer_def`,
  `SimpleGraph.majorizesDesc_of_unitTransfer`, `SimpleGraph.IsDescUnitTransfer.majorizesDesc`,
  `SimpleGraph.majorizesDesc_induction_unitTransfer`.
-/

public section

namespace SimpleGraph

open scoped Finset List

private lemma antitone_getElem_of_pairwise_ge {L : List ℕ} (hpw : L.Pairwise (· ≥ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) : L[j] ≤ L[i]'(by omega) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpw i j (by omega) hj hlt

private lemma list_sum_eq_sum_fin_of_len {a b : List ℕ} (hlen : a.length = b.length) :
    b.sum = ∑ i : Fin a.length, b[i.1]'(hlen ▸ i.2) := by
  have h : b = List.ofFn fun i : Fin a.length ↦ b[i.1]'(hlen ▸ i.2) :=
    List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp
  conv_lhs => rw [h, Fin.sum_ofFn]

private lemma exists_perm_getElem {L₁ L₂ : List ℕ} (hperm : L₁ ~ L₂) :
    ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i, L₂[e i] = L₁[i] := by
  induction hperm with
  | nil => exact ⟨Equiv.refl _, fun i ↦ i.elim0⟩
  | cons _ _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨⟨Fin.cases 0 (fun i ↦ (e i).succ), Fin.cases 0 (fun j ↦ (e.symm j).succ),
      Fin.cases rfl (fun _ ↦ by simp), Fin.cases rfl (fun _ ↦ by simp)⟩,
      Fin.cases rfl fun i ↦ by simpa using he i⟩
  | swap _ _ l =>
    exact ⟨Equiv.swap (0 : Fin (l.length + 2)) 1, fun ⟨k, hk⟩ ↦ by
      rcases k with _ | _ | k <;> simp [Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁; obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₂ (e₁ i)).trans (he₁ i)⟩

private lemma sum_take_eq_sum_fin {L : List ℕ} {m : ℕ} (hm : m ≤ L.length) :
    (L.take m).sum = ∑ i : Fin m, L[i.1]'(by omega) := by
  rw [show L.take m = List.ofFn fun i : Fin m ↦ L[i.1]'(by omega) from
    List.ext_getElem (by simp [Nat.min_eq_left hm]) fun _ _ _ ↦ by simp, Fin.sum_ofFn]

private lemma val_le_of_strictMono_fin' {j n : ℕ} {g : Fin j → Fin n} (hg : StrictMono g)
    (i : Fin j) : i.1 ≤ (g i).1 := by
  obtain ⟨k, hk⟩ := i; induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h1 : k ≤ (g ⟨k, Nat.lt_of_succ_lt hk⟩).1 := ih (Nat.lt_of_succ_lt hk)
    have h2 : (g ⟨k, Nat.lt_of_succ_lt hk⟩).1 < (g ⟨k + 1, hk⟩).1 :=
      Fin.lt_def.mp (hg (Fin.lt_def.mpr (Nat.lt_succ_self k)))
    change k + 1 ≤ (g ⟨k + 1, hk⟩).1; omega

/-- Prefix sums of `sortDesc L` are monotone nondecreasing in the prefix length. -/
theorem take_sortDesc_sum_mono (L : List ℕ) : Monotone fun m ↦ ((sortDesc L).take m).sum := by
  intro a b hab; dsimp only
  rw [show (sortDesc L).take b = (sortDesc L).take a ++ ((sortDesc L).drop a).take (b - a) by
    rw [← List.take_add, Nat.add_sub_of_le hab], List.sum_append]
  exact Nat.le_add_right _ _

/-- **Extremal subset-sum upper bound**: for any list `L : List ℕ` and any index subset
`S : Finset (Fin L.length)` of cardinality `m`, `∑ i ∈ S, L[i] ≤ ((sortDesc L).take m).sum`. -/
theorem sum_getElem_le_take_sortDesc_sum (L : List ℕ) {S : Finset (Fin L.length)} {m : ℕ}
    (hS : #S = m) : ∑ i ∈ S, L[i] ≤ ((sortDesc L).take m).sum := by
  obtain ⟨e, he⟩ := exists_perm_getElem (sortDesc_perm L)
  have hm : m ≤ (sortDesc L).length := by
    rw [length_sortDesc, ← hS]; exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin L.length)
  let T : Finset (Fin (sortDesc L).length) := S.map e.symm.toEmbedding
  let φ : Fin m ≃o T := T.orderIsoOfFin (by rw [Finset.card_map, hS])
  rw [sum_take_eq_sum_fin hm, show ∑ i ∈ S, L[i] = ∑ k ∈ T, (sortDesc L)[k] from by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ by simpa using he (e.symm i),
    ← (Equiv.sum_comp φ.toEquiv fun k : T ↦ (sortDesc L)[k.1]).trans
      (Finset.sum_coe_sort T fun k ↦ (sortDesc L)[k])]
  exact Finset.sum_le_sum fun i _ ↦ antitone_getElem_of_pairwise_ge (pairwise_ge_sortDesc L)
    (val_le_of_strictMono_fin' (fun _ _ h ↦ Subtype.coe_lt_coe.mpr (φ.strictMono h)) i) (φ i).1.2

/-- **Extremal subset-sum attainment**: for every `m ≤ L.length`, there exists an index subset
`S : Finset (Fin L.length)` of cardinality `m` with `∑ i ∈ S, L[i] = ((sortDesc L).take m).sum`. -/
theorem exists_finset_card_eq_and_sum_eq_take_sortDesc (L : List ℕ) {m : ℕ} (hm : m ≤ L.length) :
    ∃ S : Finset (Fin L.length), #S = m ∧ ∑ i ∈ S, L[i] = ((sortDesc L).take m).sum := by
  obtain ⟨e, he⟩ := exists_perm_getElem (sortDesc_perm L)
  have hm' : m ≤ (sortDesc L).length := by rwa [length_sortDesc]
  refine ⟨(Finset.univ : Finset (Fin m)).map ((Fin.castLEEmb hm').trans e.toEmbedding), by simp, ?_⟩
  rw [Finset.sum_map, sum_take_eq_sum_fin hm']
  exact Finset.sum_congr rfl fun i _ ↦ he (Fin.castLE hm' i)

/-- **Descending majorization** on `List ℕ`: `MajorizesDesc L₁ L₂` asserts that `L₁` and `L₂`
have the same length and sum, and every descending prefix sum of `L₁` is at most the corresponding
descending prefix sum of `L₂`. -/
def MajorizesDesc (L₁ L₂ : List ℕ) : Prop :=
  (sortDesc L₁).length = (sortDesc L₂).length ∧ (sortDesc L₁).sum = (sortDesc L₂).sum ∧
    ∀ m : ℕ, ((sortDesc L₁).take m).sum ≤ ((sortDesc L₂).take m).sum

/-- Definitional unfolding of `SimpleGraph.MajorizesDesc`. -/
theorem majorizesDesc_def (L₁ L₂ : List ℕ) :
    MajorizesDesc L₁ L₂ ↔ (sortDesc L₁).length = (sortDesc L₂).length ∧
      (sortDesc L₁).sum = (sortDesc L₂).sum ∧
      ∀ m : ℕ, ((sortDesc L₁).take m).sum ≤ ((sortDesc L₂).take m).sum := by rw [MajorizesDesc]

/-- Reflexivity of `MajorizesDesc`. -/
theorem MajorizesDesc.refl (L : List ℕ) : MajorizesDesc L L := ⟨rfl, rfl, fun _ ↦ le_rfl⟩

/-- Transitivity of `MajorizesDesc`. -/
theorem MajorizesDesc.trans {L₁ L₂ L₃ : List ℕ}
    (h₁₂ : MajorizesDesc L₁ L₂) (h₂₃ : MajorizesDesc L₂ L₃) : MajorizesDesc L₁ L₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, fun m ↦ (h₁₂.2.2 m).trans (h₂₃.2.2 m)⟩

/-- `MajorizesDesc` depends only on the permutation class of its left argument. -/
theorem majorizesDesc_perm_left {L₁ L₁' L₂ : List ℕ} (h : L₁ ~ L₁') :
    MajorizesDesc L₁ L₂ ↔ MajorizesDesc L₁' L₂ := by
  rw [majorizesDesc_def, majorizesDesc_def, sortDesc_eq_of_perm h]

/-- `MajorizesDesc` depends only on the permutation class of its right argument. -/
theorem majorizesDesc_perm_right {L₁ L₂ L₂' : List ℕ} (h : L₂ ~ L₂') :
    MajorizesDesc L₁ L₂ ↔ MajorizesDesc L₁ L₂' := by
  rw [majorizesDesc_def, majorizesDesc_def, sortDesc_eq_of_perm h]

@[simp] theorem majorizesDesc_sortDesc_left (L₁ L₂ : List ℕ) :
    MajorizesDesc (sortDesc L₁) L₂ ↔ MajorizesDesc L₁ L₂ :=
  majorizesDesc_perm_left (sortDesc_perm L₁)

@[simp] theorem majorizesDesc_sortDesc_right (L₁ L₂ : List ℕ) :
    MajorizesDesc L₁ (sortDesc L₂) ↔ MajorizesDesc L₁ L₂ :=
  majorizesDesc_perm_right (sortDesc_perm L₂)

/-- Lists related by `MajorizesDesc` have equal lengths. -/
theorem MajorizesDesc.length_eq {L₁ L₂ : List ℕ} (h : MajorizesDesc L₁ L₂) :
    L₁.length = L₂.length := by simpa only [length_sortDesc] using h.1

/-- Lists related by `MajorizesDesc` have equal sums. -/
theorem MajorizesDesc.sum_eq {L₁ L₂ : List ℕ} (h : MajorizesDesc L₁ L₂) :
    L₁.sum = L₂.sum := by simpa only [sum_sortDesc] using h.2.1

private lemma sum_eq_of_unit_transfer {u v : List ℕ} (hlen : u.length = v.length)
    {p q : ℕ} (hp : p < u.length) (hq : q < u.length) (hpq : p ≠ q)
    (hv_p : v[p]'(by omega) = u[p] + 1) (hv_q : v[q]'(by omega) = u[q] - 1) (hu_q : 1 ≤ u[q])
    (hv_eq : ∀ t (ht : t < u.length), t ≠ p → t ≠ q → v[t]'(by omega) = u[t]) :
    u.sum = v.sum := by
  rw [list_sum_eq_sum_fin_of_len rfl, list_sum_eq_sum_fin_of_len hlen]
  let fp : Fin u.length := ⟨p, hp⟩; let fq : Fin u.length := ⟨q, hq⟩
  have hfpq : fq ∈ (Finset.univ : Finset (Fin u.length)).erase fp :=
    Finset.mem_erase.mpr ⟨fun h ↦ hpq (congrArg Fin.val h).symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fp), ← Finset.add_sum_erase _ _ hfpq]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fp), ← Finset.add_sum_erase _ _ hfpq]
  rw [Finset.sum_congr rfl (g := fun x : Fin u.length ↦ v[x.1]'(hlen ▸ x.2)) fun x hx ↦ by
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    exact (hv_eq x.1 x.2 (fun h ↦ hx.2.1 (Fin.ext h)) (fun h ↦ hx.1 (Fin.ext h))).symm]
  dsimp [fp, fq]; rw [hv_p, hv_q]; omega

/-- One descending unit transfer on nonincreasing lists `x` and `y`: `y` is obtained from `x` by
incrementing entry `i` by `1` and decrementing entry `j > i` (with `1 ≤ x[j]`) by `1` while
preserving strict drops at `i - 1` and `j + 1`. -/
def IsDescUnitTransfer (x y : List ℕ) : Prop :=
  x.Pairwise (· ≥ ·) ∧ y.Pairwise (· ≥ ·) ∧
    ∃ (hlen : x.length = y.length) (i j : ℕ) (hi : i < x.length) (hj : j < x.length),
      i < j ∧ 1 ≤ x[j] ∧ (∀ h0 : 0 < i, x[i] < x[i - 1]'(by omega)) ∧
      (∀ h1 : j + 1 < x.length, x[j + 1] < x[j]) ∧ ∀ t (ht : t < x.length),
        y[t]'(hlen ▸ ht) = if t = i then x[t] + 1 else if t = j then x[t] - 1 else x[t]

/-- Definitional unfolding of `SimpleGraph.IsDescUnitTransfer`. -/
theorem isDescUnitTransfer_def (x y : List ℕ) :
    IsDescUnitTransfer x y ↔ x.Pairwise (· ≥ ·) ∧ y.Pairwise (· ≥ ·) ∧
      ∃ (hlen : x.length = y.length) (i j : ℕ) (hi : i < x.length) (hj : j < x.length),
        i < j ∧ 1 ≤ x[j] ∧ (∀ h0 : 0 < i, x[i] < x[i - 1]'(by omega)) ∧
        (∀ h1 : j + 1 < x.length, x[j + 1] < x[j]) ∧ ∀ t (ht : t < x.length),
          y[t]'(hlen ▸ ht) = if t = i then x[t] + 1 else if t = j then x[t] - 1 else x[t] := by
  rw [IsDescUnitTransfer]

/-- A single unit transfer increasing `u[p]` by `1` and decreasing `u[q]` by `1` produces a list
`v` majorized by `u` in descending order when `u[q] ≤ u[p] + 1`. -/
theorem majorizesDesc_of_unitTransfer {u v : List ℕ} (hlen : u.length = v.length)
    {p q : ℕ} (hp : p < u.length) (hq : q < u.length) (hpq : p ≠ q) (hu_le : u[q] ≤ u[p] + 1)
    (hv_p : v[p]'(by omega) = u[p] + 1) (hv_q : v[q]'(by omega) = u[q] - 1) (hu_q : 1 ≤ u[q])
    (hv_eq : ∀ t (ht : t < u.length), t ≠ p → t ≠ q → v[t]'(by omega) = u[t]) :
    MajorizesDesc u v := by
  have hsum := sum_eq_of_unit_transfer hlen hp hq hpq hv_p hv_q hu_q hv_eq
  refine ⟨by simp [hlen], by simp [hsum], fun m ↦ ?_⟩
  by_cases hm : m ≤ u.length
  · obtain ⟨S, hScard, hSsum⟩ := exists_finset_card_eq_and_sum_eq_take_sortDesc u hm
    rw [← hSsum]; let fp : Fin u.length := ⟨p, hp⟩; let fq : Fin u.length := ⟨q, hq⟩
    have hfpq : fp ≠ fq := fun h ↦ hpq (congrArg Fin.val h)
    have hbound : ∀ T : Finset (Fin u.length), #T = m →
        ∑ i ∈ T, v[i.1]'(hlen ▸ i.2) ≤ ((sortDesc v).take m).sum := fun T hT ↦ by
      rw [show ∑ i ∈ T, v[i.1]'(hlen ▸ i.2) =
        ∑ j ∈ T.map (finCongr hlen).toEmbedding, v[j] from by rw [Finset.sum_map]; rfl]
      exact sum_getElem_le_take_sortDesc_sum v (by rw [Finset.card_map, hT])
    have hv_congr : ∀ {A : Finset (Fin u.length)}, fp ∉ A → fq ∉ A →
        ∑ i ∈ A, u[i] = ∑ i ∈ A, v[i.1]'(hlen ▸ i.2) := fun hAp hAq ↦
      Finset.sum_congr rfl fun i hi ↦ (hv_eq i.1 i.2 (fun h ↦ hAp (Fin.ext (b := fp) h ▸ hi))
        (fun h ↦ hAq (Fin.ext (b := fq) h ▸ hi))).symm
    by_cases hswap : fq ∈ S ∧ fp ∉ S
    · let S' := insert fp (S.erase fq)
      refine (?_ : ∑ i ∈ S, u[i] ≤ ∑ i ∈ S', v[i.1]'(hlen ▸ i.2)).trans (hbound S' (by
        rw [Finset.card_insert_of_notMem fun h ↦ hswap.2 (Finset.mem_erase.mp h).2,
          Finset.card_erase_of_mem hswap.1]; have := Finset.card_pos.mpr ⟨fq, hswap.1⟩; omega))
      rw [← Finset.add_sum_erase _ _ hswap.1,
        Finset.sum_insert fun h ↦ hswap.2 (Finset.mem_erase.mp h).2,
        ← hv_congr (fun h ↦ hswap.2 (Finset.mem_erase.mp h).2) (Finset.notMem_erase _ _)]
      dsimp [fp, fq]; rw [hv_p]; omega
    · refine (?_ : ∑ i ∈ S, u[i] ≤ ∑ i ∈ S, v[i.1]'(hlen ▸ i.2)).trans (hbound S hScard)
      by_cases hfq : fq ∈ S
      · have hfp : fp ∈ S := by tauto
        have hfq' : fq ∈ S.erase fp := Finset.mem_erase.mpr ⟨hfpq.symm, hfq⟩
        rw [← Finset.add_sum_erase _ _ hfp, ← Finset.add_sum_erase _ _ hfq']
        conv_rhs => rw [← Finset.add_sum_erase _ _ hfp, ← Finset.add_sum_erase _ _ hfq']
        rw [← hv_congr (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl)
          (Finset.notMem_erase _ _)]
        dsimp [fp, fq]; rw [hv_p, hv_q]; omega
      · refine Finset.sum_le_sum fun i hi ↦ ?_
        by_cases hip : i.1 = p
        · have : i = fp := Fin.ext hip; subst this; change u[p] ≤ v[p]'(by omega); rw [hv_p]; omega
        · exact (hv_eq i.1 i.2 hip fun h ↦ hfq (Fin.ext (b := fq) h ▸ hi)).ge
  · rw [List.take_of_length_le (by rw [length_sortDesc]; omega),
      List.take_of_length_le (by rw [length_sortDesc]; omega), sum_sortDesc, sum_sortDesc, hsum]

/-- A descending unit transfer `IsDescUnitTransfer x y` implies `MajorizesDesc x y`. -/
theorem IsDescUnitTransfer.majorizesDesc {x y : List ℕ} (h : IsDescUnitTransfer x y) :
    MajorizesDesc x y := by
  obtain ⟨hx_pw, _, hlen, i, j, hi, hj, hij, hxj_pos, _, _, hy_def⟩ := h
  exact majorizesDesc_of_unitTransfer hlen hi hj hij.ne
    ((antitone_getElem_of_pairwise_ge hx_pw hij.le hj).trans (Nat.le_succ _))
    (by rw [hy_def i hi]; simp) (by rw [hy_def j hj]; simp [hij.ne.symm])
    hxj_pos fun t ht hti htj ↦ by rw [hy_def t ht]; split_ifs <;> tauto

private lemma take_sum_of_unit_transfer {a a' : List ℕ} {i j : ℕ}
    (hlen : a'.length = a.length) (hj : j < a.length) (hij : i < j) (haj : 1 ≤ a[j])
    (hget : ∀ t (ht : t < a.length),
      a'[t]'(by omega) = if t = i then a[t] + 1 else if t = j then a[t] - 1 else a[t])
    {m : ℕ} (hm : m ≤ a.length) :
    (a'.take m).sum = if i < m ∧ m ≤ j then (a.take m).sum + 1 else (a.take m).sum := by
  rw [sum_take_eq_sum_fin (by omega), sum_take_eq_sum_fin hm]
  simp_rw [show ∀ t : Fin m, a'[t.1]'(by omega) = if t.1 = i then a[t.1]'(by omega) + 1 else
    if t.1 = j then a[t.1]'(by omega) - 1 else a[t.1]'(by omega) from fun t ↦ hget t.1 (by omega)]
  by_cases h1 : m ≤ i
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega
  · by_cases h2 : m ≤ j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, h2⟩ h]; let fi : Fin m := ⟨i, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fi)]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fi)]
      rw [Finset.sum_congr rfl (g := fun t : Fin m ↦ a[t.1]'(by omega)) fun t ht ↦ by
        have : t.1 ≠ i := fun h ↦ (Finset.mem_erase.mp ht).1 (Fin.ext h); split_ifs <;> omega]
      simp [fi]; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      let fi : Fin m := ⟨i, by omega⟩; let fj : Fin m := ⟨j, by omega⟩
      have hfji : fj ∈ (Finset.univ : Finset (Fin m)).erase fi := Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [fi, fj] at this; omega, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fi), ← Finset.add_sum_erase _ _ hfji]
      conv_rhs =>
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fi), ← Finset.add_sum_erase _ _ hfji]
      rw [Finset.sum_congr rfl (g := fun t : Fin m ↦ a[t.1]'(by omega)) fun t ht ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at ht
        have : t.1 ≠ j := fun h ↦ ht.1 (Fin.ext h)
        have : t.1 ≠ i := fun h ↦ ht.2.1 (Fin.ext h); split_ifs <;> omega]
      dsimp [fi, fj]; simp only [↓reduceIte, show j ≠ i by omega]; omega

/-- **Unit-transfer induction principle**: any relation `P` on nonincreasing lists that is
reflexive and closed under backward descending unit-transfer steps holds for every pair `(x, y)`
satisfying `MajorizesDesc x y`. -/
theorem majorizesDesc_induction_unitTransfer {P : List ℕ → List ℕ → Prop}
    (hrefl : ∀ x, x.Pairwise (· ≥ ·) → P x x)
    (hstep : ∀ x x' y, IsDescUnitTransfer x x' → MajorizesDesc x' y → P x' y → P x y)
    {x y : List ℕ} (hx : x.Pairwise (· ≥ ·)) (hy : y.Pairwise (· ≥ ·))
    (hmaj : MajorizesDesc x y) : P x y := by
  let pot (a b : List ℕ) : ℕ := ∑ m ∈ Finset.range a.length, ((b.take m).sum - (a.take m).sum)
  suffices h : ∀ p (a b : List ℕ), a.Pairwise (· ≥ ·) → b.Pairwise (· ≥ ·) →
      MajorizesDesc a b → pot a b = p → P a b from h (pot x y) x y hx hy hmaj rfl
  intro p; induction p using Nat.strong_induction_on with | ind p ih =>
  intro a b ha hb hab hp; have hlen := hab.length_eq; have hsum := hab.sum_eq
  have htake : ∀ m, (a.take m).sum ≤ (b.take m).sum := fun m ↦ by
    simpa [sortDesc_eq_self_of_pairwise ha, sortDesc_eq_self_of_pairwise hb] using hab.2.2 m
  by_cases heq : a = b
  · subst heq; exact hrefl a ha
  · have hex_ne : ∃ k, ∃ hk : k < a.length, a[k]'hk ≠ b[k]'(by omega) := by
      by_contra hno; push Not at hno; exact heq (List.ext_getElem hlen fun k hk _ ↦ hno k hk)
    let i := Nat.find hex_ne; have hi : i < a.length := (Nat.find_spec hex_ne).1
    have hi_ne : a[i] ≠ b[i]'(hlen ▸ hi) := (Nat.find_spec hex_ne).2
    have hi_min : ∀ (t : ℕ) (ht : t < i), a[t]'(by omega) = b[t]'(by omega) := fun t ht ↦ by
      by_contra hne; exact Nat.find_min hex_ne ht ⟨by omega, hne⟩
    have htake_eq_i : (a.take i).sum = (b.take i).sum := by
      rw [sum_take_eq_sum_fin (by omega), sum_take_eq_sum_fin (by omega)]
      exact Finset.sum_congr rfl fun t _ ↦ hi_min t.1 t.2
    have htake_succ : ∀ (L : List ℕ) (k : ℕ) (hk : k < L.length),
        (L.take (k + 1)).sum = (L.take k).sum + L[k] := fun L k hk ↦ by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.sum_append,
        List.sum_singleton]
    have hai_lt : a[i] < b[i]'(hlen ▸ hi) := by
      have := htake (i + 1)
      rw [htake_succ a i hi, htake_succ b i (hlen ▸ hi), htake_eq_i] at this; omega
    have hi_drop : ∀ h0 : 0 < i, a[i] < a[i - 1]'(by omega) := fun h0 ↦ by
      have := hi_min (i - 1) (by omega)
      have := antitone_getElem_of_pairwise_ge hb (i := i - 1) (j := i) (by omega) (hlen ▸ hi); omega
    have hex_gt : ∃ k, i < k ∧ ∃ hk : k < a.length, b[k]'(by omega) < a[k]'hk := by
      by_contra hno; push Not at hno
      have hlt_sum := Finset.sum_lt_sum (s := Finset.univ) (f := fun k : Fin a.length ↦ a[k.1])
        (g := fun k : Fin a.length ↦ b[k.1]'(hlen ▸ k.2)) (fun k _ ↦ by
          rcases lt_trichotomy k.1 i with hlt | heq' | hgt
          · exact (hi_min k.1 hlt).le
          · simp only [heq']; exact hai_lt.le
          · exact hno k.1 hgt k.2) ⟨⟨i, hi⟩, Finset.mem_univ _, hai_lt⟩
      rw [← list_sum_eq_sum_fin_of_len rfl, ← list_sum_eq_sum_fin_of_len hlen] at hlt_sum; omega
    let j₀ := Nat.find hex_gt; have hij₀ : i < j₀ := (Nat.find_spec hex_gt).1
    have hj₀ : j₀ < a.length := (Nat.find_spec hex_gt).2.1
    have hj₀_gt : b[j₀]'(hlen ▸ hj₀) < a[j₀] := (Nat.find_spec hex_gt).2.2
    have hj₀_min : ∀ (t : ℕ), i < t → ∀ (htj : t < j₀), a[t]'(by omega) ≤ b[t]'(by omega) :=
      fun t hit htj ↦ by by_contra hlt; exact Nat.find_min hex_gt htj ⟨hit, by omega, by omega⟩
    let Sblk : Finset (Fin a.length) := Finset.univ.filter fun t ↦ j₀ ≤ t.1 ∧ a[t.1] = a[j₀]
    have hSblk_ne : Sblk.Nonempty :=
      ⟨⟨j₀, hj₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, rfl⟩⟩
    let jfin : Fin a.length := Sblk.max' hSblk_ne; let j : ℕ := jfin.1
    have hj : j < a.length := jfin.2
    obtain ⟨_, hj₀j, haj_eq⟩ := Finset.mem_filter.mp (Finset.max'_mem Sblk hSblk_ne)
    have hij : i < j := by omega
    have haj_pos : 1 ≤ a[j] := by rw [haj_eq]; omega
    have hj_drop : ∀ h1 : j + 1 < a.length, a[j + 1] < a[j] := fun h1 ↦ by
      have := antitone_getElem_of_pairwise_ge ha (i := j) (j := j + 1) (by omega) h1
      by_contra hnot
      have hle_val : (⟨j + 1, h1⟩ : Fin a.length).1 ≤ jfin.1 := Fin.le_def.mp
        (Finset.le_max' Sblk ⟨j + 1, h1⟩ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, le_trans hj₀j (Nat.le_succ j),
            show a[j + 1] = a[j₀] from by change a[j] = a[j₀] at haj_eq; omega⟩))
      change j + 1 ≤ j at hle_val; omega
    let a' : List ℕ := List.ofFn fun t : Fin a.length ↦
      if t.1 = i then a[t.1] + 1 else if t.1 = j then a[t.1] - 1 else a[t.1]
    have ha'_len : a'.length = a.length := by simp [a']
    have ha'_get : ∀ t (ht : t < a.length),
        a'[t]'(by omega) = if t = i then a[t] + 1 else if t = j then a[t] - 1 else a[t] :=
      fun _ _ ↦ by simp [a']
    have ha'_pw : a'.Pairwise (· ≥ ·) := by
      rw [List.pairwise_iff_getElem]; intro u v hu hv huv
      rw [ha'_get u (by omega), ha'_get v (by omega)]
      have := antitone_getElem_of_pairwise_ge ha (i := u) (j := v) (by omega) (by omega)
      split_ifs with _ _ _ huj _ _ huj2 <;> try omega
      · subst huj; have := hj_drop (by omega)
        have := antitone_getElem_of_pairwise_ge ha (i := j + 1) (j := v) (by omega) (by omega)
        omega
      · subst huj2; have := hi_drop (by omega)
        have := antitone_getElem_of_pairwise_ge ha (i := u) (j := i - 1) (by omega) (by omega)
        omega
    have ha'_take : ∀ m (hm : m ≤ a.length),
        (a'.take m).sum = if i < m ∧ m ≤ j then (a.take m).sum + 1 else (a.take m).sum :=
      fun _ hm ↦ take_sum_of_unit_transfer ha'_len hj hij haj_pos ha'_get hm
    have ha'_sum : a'.sum = a.sum := by
      have := ha'_take a.length le_rfl
      rwa [ite_eq_right_iff.mpr fun h ↦ by omega, List.take_of_length_le (by omega),
        List.take_of_length_le le_rfl] at this
    have ha'_maj : MajorizesDesc a' b := by
      rw [majorizesDesc_def, sortDesc_eq_self_of_pairwise ha'_pw, sortDesc_eq_self_of_pairwise hb]
      refine ⟨by omega, by omega, fun m ↦ ?_⟩
      by_cases hm : m ≤ a.length
      · rw [ha'_take m hm]; split_ifs with hmid
        · by_cases hmj₀ : m ≤ j₀
          · rw [sum_take_eq_sum_fin hm, sum_take_eq_sum_fin (by omega)]
            have hlt_m : ∑ t : Fin m, a[t.1]'(by omega) < ∑ t : Fin m, b[t.1]'(by omega) :=
              Finset.sum_lt_sum (fun t _ ↦ by
                rcases lt_trichotomy t.1 i with hlt | heq' | hgt
                · exact (hi_min t.1 hlt).le
                · simp only [heq']; exact hai_lt.le
                · exact hj₀_min t.1 hgt (by omega)) ⟨⟨i, hmid.1⟩, Finset.mem_univ _, hai_lt⟩
            omega
          · have h1 := antitone_getElem_of_pairwise_ge ha (i := j₀) (j := m) (by omega) (by omega)
            have h2 := antitone_getElem_of_pairwise_ge ha (i := m) (j := j) (by omega) hj
            have h3 := antitone_getElem_of_pairwise_ge hb (i := j₀) (j := m) (by omega) (by omega)
            have h4 := htake (m + 1)
            rw [htake_succ a m (by omega), htake_succ b m (by omega)] at h4
            have : a[m]'(by omega) = a[j₀] := by change a[j] = a[j₀] at haj_eq; omega
            omega
        · exact htake m
      · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]; omega
    have hpot_lt : pot a' b < pot a b := by
      simp only [pot, ha'_len]
      refine Finset.sum_lt_sum (fun m hm ↦ by
        rw [ha'_take m (by have := Finset.mem_range.mp hm; omega)]; split_ifs <;> omega)
        ⟨i + 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [ha'_take (i + 1) (by omega),
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.lt_succ_self i, by omega⟩ h,
        htake_succ a i hi, htake_succ b i (hlen ▸ hi), htake_eq_i]; omega
    exact hstep a a' b ⟨ha, ha'_pw, ha'_len.symm, i, j, hi, hj, hij, haj_pos, hi_drop, hj_drop,
      ha'_get⟩ ha'_maj (ih (pot a' b) (by omega) a' b ha'_pw hb ha'_maj rfl)

end SimpleGraph
