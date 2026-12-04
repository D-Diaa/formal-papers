module

public import Mathlib.Order.Interval.Finset.Nat

/-!
# The Hoffman Dual of a Composition

This module defines the Hoffman dual $\mathbf{m}^\vee$ of a finite sequence $\mathbf{m}$ of natural
numbers and establishes its fundamental combinatorial properties on compositions (lists with
positive entries): explicit base and step recurrences, preservation of positivity and total weight,
the involution identity $(\mathbf{m}^\vee)^\vee = \mathbf{m}$, the characterization via
complementary sets of internal partial sums in $\{1, \dots, |\mathbf{m}| - 1\}$, and concrete
evaluations.

## Main declarations

- `MultipleZeta.hoffmanDual`: the Hoffman dual $\mathbf{m}^\vee$ of a list of natural numbers
- `MultipleZeta.hoffmanDual_def`, `MultipleZeta.hoffmanDual_nil`,
  `MultipleZeta.hoffmanDual_singleton`, `MultipleZeta.hoffmanDual_replicate_one`: recursive
  characterization and base/all-unit evaluations
- `MultipleZeta.hoffmanDual_ne_nil`, `MultipleZeta.hoffmanDual_pos`,
  `MultipleZeta.hoffmanDual_sum`: preservation of nonemptiness, entrywise positivity, and total
  weight (`List.sum`) on compositions
- `MultipleZeta.hoffmanDual_hoffmanDual`: involution identity $(\mathbf{m}^\vee)^\vee = \mathbf{m}$
  on compositions
- `MultipleZeta.hoffmanDual_partialSums_compl`: internal partial sums of $\mathbf{m}^\vee$ form the
  complement in $\{1, \dots, |\mathbf{m}| - 1\}$ of the internal partial sums of $\mathbf{m}$
- `MultipleZeta.hoffmanDual_one_one_two_one`, `MultipleZeta.hoffmanDual_one_two_one_one`: concrete
  weight-$5$ evaluations $(1, 1, 2, 1)^\vee = (3, 2)$ and $(1, 2, 1, 1)^\vee = (2, 3)$
-/

namespace MultipleZeta

section HoffmanDual

/-- **Hoffman dual** $\mathbf{m}^\vee$ of a composition $\mathbf{m} = (m_1, \dots, m_p)$:
determined by $\varnothing^\vee = \varnothing$, $(k)^\vee = (\{1\}^k)$, and for $p \ge 2$ by
incrementing the head of $(m_2, \dots, m_p)^\vee$ when $m_1 \le 1$ and prepending $1$ to
$(m_1 - 1, m_2, \dots, m_p)^\vee$ when $m_1 \ge 2$. -/
@[expose]
public def hoffmanDual : List ℕ → List ℕ
  | [] => []
  | [k] => List.replicate k 1
  | k :: a :: rest =>
      List.replicate (k - 1) 1 ++ match hoffmanDual (a :: rest) with
        | [] => []
        | c :: cs => (c + 1) :: cs

/-- The Hoffman dual of the empty composition is empty. -/
@[simp, grind =]
public theorem hoffmanDual_nil : hoffmanDual [] = [] := rfl

/-- The Hoffman dual of a singleton $[k]$ is the all-unit list $\{1\}^k$. -/
@[simp, grind =]
public theorem hoffmanDual_singleton (k : ℕ) : hoffmanDual [k] = List.replicate k 1 := rfl

private lemma hoffmanDual_cons_cons_of_le_one {k a : ℕ} (hk : k ≤ 1) (rest : List ℕ) :
    hoffmanDual (k :: a :: rest) = match hoffmanDual (a :: rest) with
      | [] => []
      | c :: cs => (c + 1) :: cs := by
  have hk0 : k - 1 = 0 := by omega
  change List.replicate (k - 1) 1 ++ _ = _
  rw [hk0, List.replicate_zero, List.nil_append]

private lemma hoffmanDual_cons_cons_of_one_lt {k a : ℕ} (hk : 1 < k) (rest : List ℕ) :
    hoffmanDual (k :: a :: rest) = 1 :: hoffmanDual ((k - 1) :: a :: rest) := by
  change List.replicate (k - 1) 1 ++ _ = 1 :: (List.replicate (k - 1 - 1) 1 ++ _)
  conv_lhs => rw [show k - 1 = (k - 1 - 1) + 1 by omega]
  rw [List.replicate_succ, List.cons_append]

/-- Explicit recursive characterization of `MultipleZeta.hoffmanDual`. -/
public theorem hoffmanDual_def (m : List ℕ) :
    hoffmanDual m = match m with
      | [] => []
      | [k] => List.replicate k 1
      | k :: a :: rest =>
          if k ≤ 1 then match hoffmanDual (a :: rest) with
            | [] => []
            | c :: cs => (c + 1) :: cs
          else 1 :: hoffmanDual ((k - 1) :: a :: rest) := by
  rcases m with _ | ⟨k, _ | ⟨a, rest⟩⟩
  · rfl
  · rfl
  · dsimp only
    split_ifs with hk
    · exact hoffmanDual_cons_cons_of_le_one hk rest
    · exact hoffmanDual_cons_cons_of_one_lt (not_le.mp hk) rest

private lemma hoffmanDual_succ_cons {d : ℕ} (hd : 1 ≤ d) (ds : List ℕ) :
    hoffmanDual ((d + 1) :: ds) = 1 :: hoffmanDual (d :: ds) := by
  cases ds with
  | nil => simp [List.replicate_succ]
  | cons a rest => rw [hoffmanDual_cons_cons_of_one_lt (by omega), Nat.add_sub_cancel]

/-- The Hoffman dual of a nonempty composition is nonempty. -/
public theorem hoffmanDual_ne_nil {m : List ℕ} (hne : m ≠ []) (hm : ∀ c ∈ m, 1 ≤ c) :
    hoffmanDual m ≠ [] := by
  induction m with
  | nil => contradiction
  | cons k tl ih =>
    cases tl with
    | nil =>
      simp only [hoffmanDual_singleton, ne_eq, List.replicate_eq_nil_iff]
      exact Nat.ne_of_gt (hm k (List.mem_singleton_self k))
    | cons a rest =>
      have hrec := ih (List.cons_ne_nil a rest) (fun c hc ↦ hm c (List.mem_cons_of_mem k hc))
      by_cases hk : k ≤ 1
      · rw [hoffmanDual_cons_cons_of_le_one hk]
        cases h : hoffmanDual (a :: rest) with
        | nil => exact absurd h hrec
        | cons _ _ => simp
      · rw [hoffmanDual_cons_cons_of_one_lt (not_le.mp hk)]; simp

/-- For $n \ge 1$, the Hoffman dual of $(\{1\}^n)$ is $(n)$. -/
@[simp, grind =]
public theorem hoffmanDual_replicate_one {n : ℕ} (hn : 1 ≤ n) :
    hoffmanDual (List.replicate n 1) = [n] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show d + 1 + 1 = (d + 1) + 1 by rfl, List.replicate_succ,
      show List.replicate (d + 1) 1 = 1 :: List.replicate d 1 from List.replicate_succ,
      hoffmanDual_cons_cons_of_le_one le_rfl, ← List.replicate_succ, ih (Nat.succ_pos d)]

/-- Every entry of `hoffmanDual m` is positive whenever every entry of `m` is positive. -/
public theorem hoffmanDual_pos {m : List ℕ} (hm : ∀ c ∈ m, 1 ≤ c) :
    ∀ c ∈ hoffmanDual m, 1 ≤ c := by
  induction m with
  | nil => simp
  | cons k tl ih =>
    cases tl with
    | nil => intro c hc; rw [hoffmanDual_singleton] at hc; rw [List.eq_of_mem_replicate hc]
    | cons a rest =>
      have hrec := ih (fun c hc ↦ hm c (List.mem_cons_of_mem k hc))
      intro c hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · rw [List.eq_of_mem_replicate hc1]
      · cases h : hoffmanDual (a :: rest) with
        | nil => simp [h] at hc2
        | cons d ds =>
          rw [h] at hc2 hrec
          rcases List.mem_cons.mp hc2 with rfl | hc2'
          · omega
          · exact hrec c (List.mem_cons_of_mem d hc2')

/-- `hoffmanDual` preserves total weight (`List.sum`) on compositions (`∀ c ∈ m, 1 ≤ c`). -/
@[simp, grind =]
public theorem hoffmanDual_sum {m : List ℕ} (hm : ∀ c ∈ m, 1 ≤ c) :
    (hoffmanDual m).sum = m.sum := by
  induction m with
  | nil => rfl
  | cons k tl ih =>
    cases tl with
    | nil => simp
    | cons a rest =>
      have hk1 : 1 ≤ k := hm k List.mem_cons_self
      have htail : ∀ c ∈ a :: rest, 1 ≤ c := fun c hc ↦ hm c (List.mem_cons_of_mem k hc)
      have hih := ih htail
      change (List.replicate (k - 1) 1 ++ match hoffmanDual (a :: rest) with
        | [] => [] | d :: ds => (d + 1) :: ds).sum = (k :: a :: rest).sum
      cases h : hoffmanDual (a :: rest) with
      | nil => exact absurd h (hoffmanDual_ne_nil (List.cons_ne_nil a rest) htail)
      | cons d ds =>
        rw [h] at hih
        simp only [List.sum_append, List.sum_cons] at hih ⊢
        rw [show (List.replicate (k - 1) 1).sum = k - 1 by simp]
        omega

private lemma hoffmanDual_replicate_one_append (j : ℕ) {l : List ℕ} (hne : l ≠ [])
    (hl : ∀ c ∈ l, 1 ≤ c) :
    hoffmanDual (List.replicate j 1 ++ l) =
      match hoffmanDual l with
      | [] => []
      | c :: cs => (c + j) :: cs := by
  induction j with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    cases hoffmanDual l <;> simp
  | succ j ih =>
    have hne' : List.replicate j 1 ++ l ≠ [] := by simp [hne]
    cases hrep : List.replicate j 1 ++ l with
    | nil => exact absurd hrep hne'
    | cons b bs =>
      rw [List.replicate_succ, List.cons_append, hrep, hoffmanDual_cons_cons_of_le_one le_rfl,
        ← hrep, ih]
      cases hdl : hoffmanDual l with
      | nil => exact absurd hdl (hoffmanDual_ne_nil hne hl)
      | cons c cs => simp only [List.cons.injEq, and_true]; omega

/-- `hoffmanDual` is an involution on compositions (`∀ c ∈ m, 1 ≤ c`). -/
@[simp, grind =]
public theorem hoffmanDual_hoffmanDual {m : List ℕ} (hm : ∀ c ∈ m, 1 ≤ c) :
    hoffmanDual (hoffmanDual m) = m := by
  induction m with
  | nil => rfl
  | cons k tl ih =>
    cases tl with
    | nil =>
      rw [hoffmanDual_singleton]
      exact hoffmanDual_replicate_one (hm k (List.mem_singleton_self k))
    | cons a rest =>
      have hk1 : 1 ≤ k := hm k List.mem_cons_self
      have htail : ∀ c ∈ a :: rest, 1 ≤ c := fun c hc ↦ hm c (List.mem_cons_of_mem k hc)
      have hih := ih htail
      change hoffmanDual (List.replicate (k - 1) 1 ++ match hoffmanDual (a :: rest) with
        | [] => [] | d :: ds => (d + 1) :: ds) = k :: a :: rest
      cases h : hoffmanDual (a :: rest) with
      | nil => exact absurd h (hoffmanDual_ne_nil (List.cons_ne_nil a rest) htail)
      | cons d ds =>
        have hd1 : 1 ≤ d := by
          have hp := hoffmanDual_pos htail; rw [h] at hp; exact hp d List.mem_cons_self
        have hpos_dds : ∀ c ∈ (d + 1) :: ds, 1 ≤ c := fun c hc ↦ by
          rcases List.mem_cons.mp hc with rfl | hc'
          · omega
          · have hp := hoffmanDual_pos htail; rw [h] at hp
            exact hp c (List.mem_cons_of_mem d hc')
        rw [hoffmanDual_replicate_one_append (k - 1) (List.cons_ne_nil _ _) hpos_dds,
          hoffmanDual_succ_cons hd1, ← h, hih]
        dsimp only; congr 1; omega

private def compPartialSums (m : List ℕ) : Finset ℕ :=
  (Finset.Ioo 0 m.length).image fun j ↦ (m.take j).sum

private lemma compPartialSums_one_cons {l : List ℕ} (hl : l ≠ []) :
    compPartialSums (1 :: l) = insert 1 ((compPartialSums l).image (1 + ·)) := by
  ext x; simp only [compPartialSums, Finset.mem_image, Finset.mem_Ioo, List.length_cons,
    Finset.mem_insert]
  constructor
  · rintro ⟨j, ⟨hj0, hjl⟩, rfl⟩
    rcases j with _ | _ | j
    · omega
    · left; simp
    · right; exact ⟨(l.take (j + 1)).sum, ⟨j + 1, ⟨by omega, by omega⟩, rfl⟩,
        by simp [List.take_succ_cons]⟩
  · rintro (rfl | ⟨y, ⟨j, ⟨hj0, hjl⟩, rfl⟩, rfl⟩)
    · refine ⟨1, ⟨Nat.succ_pos 0, ?_⟩, by simp⟩
      have := List.length_pos_iff.mpr hl; omega
    · exact ⟨j + 1, ⟨by omega, by omega⟩, by simp [List.take_succ_cons]⟩

private lemma compPartialSums_succ_cons (k : ℕ) (l : List ℕ) :
    compPartialSums ((k + 1) :: l) = (compPartialSums (k :: l)).image (1 + ·) := by
  ext x; simp only [compPartialSums, Finset.mem_image, Finset.mem_Ioo, List.length_cons]
  constructor
  · rintro ⟨j, ⟨hj0, hjl⟩, rfl⟩
    cases j with
    | zero => omega
    | succ j =>
      refine ⟨((k :: l).take (j + 1)).sum, ⟨j + 1, ⟨Nat.succ_pos j, hjl⟩, rfl⟩, ?_⟩
      simp only [List.take_succ_cons, List.sum_cons]; omega
  · rintro ⟨y, ⟨j, ⟨hj0, hjl⟩, rfl⟩, rfl⟩
    cases j with
    | zero => omega
    | succ j =>
      refine ⟨j + 1, ⟨Nat.succ_pos j, hjl⟩, ?_⟩
      simp only [List.take_succ_cons, List.sum_cons]; omega

/-- **Complementary partial-sum characterization of `hoffmanDual`**: for any composition
$\mathbf{m} = (m_1, \dots, m_p)$ with positive entries, the set of internal partial sums
$\{\sum_{i=1}^j m_i^\vee : 1 \le j < p'\}$ is the set complement in
$\{1, \dots, |\mathbf{m}| - 1\}$ of $\{\sum_{i=1}^j m_i : 1 \le j < p\}$. -/
public theorem hoffmanDual_partialSums_compl {m : List ℕ} (hm : ∀ c ∈ m, 1 ≤ c) :
    ((Finset.Ioo 0 (hoffmanDual m).length).image fun j ↦ ((hoffmanDual m).take j).sum) =
      Finset.Ioo 0 m.sum \ ((Finset.Ioo 0 m.length).image fun j ↦ (m.take j).sum) := by
  change compPartialSums (hoffmanDual m) = Finset.Ioo 0 m.sum \ compPartialSums m
  have hmain : ∀ W : ℕ, ∀ (m : List ℕ), m.sum + m.length ≤ W → (∀ c ∈ m, 1 ≤ c) →
      compPartialSums (hoffmanDual m) = Finset.Ioo 0 m.sum \ compPartialSums m := by
    intro W; induction W with
    | zero => intro m hW _; cases m with | nil => simp [compPartialSums] | cons _ _ => simp at hW
    | succ W ih =>
      intro m hW hm
      rcases m with _ | ⟨k, _ | ⟨a, rest⟩⟩
      · simp [compPartialSums]
      · ext x
        simp only [compPartialSums, hoffmanDual_singleton, List.length_replicate,
          List.length_singleton, List.sum_singleton, Finset.mem_image, Finset.mem_Ioo,
          Finset.mem_sdiff]
        constructor
        · rintro ⟨j, ⟨hj0, hjk⟩, hxj⟩
          rw [List.take_replicate, min_eq_left (le_of_lt hjk),
            show (List.replicate j 1).sum = j by simp] at hxj
          exact ⟨hxj ▸ ⟨hj0, hjk⟩, fun ⟨i, ⟨hi0, hi1⟩, _⟩ ↦ by omega⟩
        · rintro ⟨⟨hx0, hxk⟩, _⟩
          exact ⟨x, ⟨hx0, hxk⟩, by
            rw [List.take_replicate, min_eq_left (le_of_lt hxk)]; simp⟩
      · by_cases hk : k ≤ 1
        · have hk1 : k = 1 := le_antisymm hk (hm k List.mem_cons_self)
          subst hk1
          have htail : ∀ c ∈ a :: rest, 1 ≤ c := fun c hc ↦ hm c (List.mem_cons_of_mem 1 hc)
          have hih := ih (a :: rest)
            (by simp only [List.sum_cons, List.length_cons] at hW ⊢; omega) htail
          rw [hoffmanDual_cons_cons_of_le_one le_rfl]
          cases hd : hoffmanDual (a :: rest) with
          | nil => exact absurd hd (hoffmanDual_ne_nil (List.cons_ne_nil a rest) htail)
          | cons d ds =>
            rw [hd] at hih
            rw [compPartialSums_succ_cons d ds, hih,
              compPartialSums_one_cons (List.cons_ne_nil a rest)]
            ext x
            simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_Ioo, Finset.mem_insert,
              List.sum_cons]
            constructor
            · rintro ⟨y, ⟨⟨hy0, hy_top⟩, hy_not⟩, rfl⟩
              refine ⟨⟨by omega, by omega⟩, ?_⟩
              rintro (h1 | ⟨z, hz, h1z⟩)
              · omega
              · exact hy_not (by convert hz; omega)
            · rintro ⟨⟨hx0, hxk⟩, hnot⟩
              have hx_ne1 : x ≠ 1 := fun h1 ↦ hnot (Or.inl h1)
              refine ⟨x - 1, ⟨⟨by omega, by omega⟩, fun hz ↦ ?_⟩, by omega⟩
              exact hnot (Or.inr ⟨x - 1, hz, by omega⟩)
        · have hk2 : 1 < k := not_le.mp hk
          have hsub : ∀ c ∈ (k - 1) :: a :: rest, 1 ≤ c := fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx'; · omega
            · exact hm x (List.mem_cons_of_mem k hx')
          have hih := ih ((k - 1) :: a :: rest)
            (by simp only [List.sum_cons, List.length_cons] at hW ⊢; omega) hsub
          have hne_dual := hoffmanDual_ne_nil (List.cons_ne_nil _ _) hsub
          have hk_succ : k = (k - 1) + 1 := by omega
          conv_rhs => rw [hk_succ]
          rw [hoffmanDual_cons_cons_of_one_lt hk2, compPartialSums_one_cons hne_dual, hih,
            compPartialSums_succ_cons (k - 1) (a :: rest)]
          have har_pos : 1 ≤ (a :: rest).sum := by
            have ha := hm a (List.mem_cons_of_mem k List.mem_cons_self)
            simp only [List.sum_cons]; omega
          ext x
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff, Finset.mem_Ioo,
            List.sum_cons]
          constructor
          · rintro (rfl | ⟨y, ⟨⟨hy0, hy_top⟩, hy_not⟩, rfl⟩)
            · refine ⟨⟨Nat.succ_pos 0, by omega⟩, ?_⟩
              rintro ⟨z, hz, h1z⟩
              have hz_pos : 1 ≤ z := by
                rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
                have hj0 : 0 < j := (Finset.mem_Ioo.mp hj).1
                cases j with
                | zero => omega
                | succ j => simp only [List.take_succ_cons, List.sum_cons]; omega
              omega
            · refine ⟨⟨by omega, by omega⟩, ?_⟩
              rintro ⟨z, hz, h1z⟩
              exact hy_not (by convert hz; omega)
          · rintro ⟨⟨hx0, hxk⟩, hnot⟩
            rcases eq_or_ne x 1 with rfl | hx1
            · left; rfl
            · right; refine ⟨x - 1, ⟨⟨by omega, by omega⟩, fun hz ↦ ?_⟩, by omega⟩
              exact hnot ⟨x - 1, hz, by omega⟩
  exact hmain (m.sum + m.length) m le_rfl hm

/-- Concrete evaluation: $(1, 1, 2, 1)^\vee = (3, 2)$. -/
public theorem hoffmanDual_one_one_two_one : hoffmanDual [1, 1, 2, 1] = [3, 2] := rfl

/-- Concrete evaluation: $(1, 2, 1, 1)^\vee = (2, 3)$. -/
public theorem hoffmanDual_one_two_one_one : hoffmanDual [1, 2, 1, 1] = [2, 3] := rfl

end HoffmanDual

end MultipleZeta
