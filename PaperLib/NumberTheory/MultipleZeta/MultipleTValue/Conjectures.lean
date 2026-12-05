module

public import PaperLib.NumberTheory.MultipleZeta.MultipleTValue.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Weight Subspaces, Padovan and Fibonacci Dimensions, and Open Conjectures for MZVs and MtVs

This module formalizes the weight-graded $\mathbb{Q}$-subspaces $\mathcal{Z}_n$ and
$\mathcal{T}_n$ of $\mathbb{R}$ spanned by admissible multiple zeta values and multiple $t$-values
of weight $n$, together with the canonical open-conjecture `Prop` predicates of Zagier, Hoffman,
and Saha, following:
* the Padovan sequence $(d_n)_{n \ge 0}$ (`PaperLib.MultipleTValue.padovanSeq`) with $d_0 = 1$,
  $d_1 = 0$, $d_2 = 1$, and $d_{n+3} = d_{n+1} + d_n$;
* the weight-$n$ $\mathbb{Q}$-subspaces $\mathcal{Z}_n$
  (`PaperLib.MultipleTValue.mzvWeightSubspace`) and $\mathcal{T}_n$
  (`PaperLib.MultipleTValue.mtvWeightSubspace`), unconditional finite-dimensionality
  (`PaperLib.MultipleTValue.finite_mzvWeightSubspace`,
  `PaperLib.MultipleTValue.finite_mtvWeightSubspace`) via finite indexing of admissible
  compositions of sum $n$, and unconditional low-weight evaluations in weights $0$, $1$, and $2$
  (plus the sharp failure of $\dim \mathcal{T}_n = F_n$ at $n = 0, 1$);
* canonical open-conjecture `Prop` predicates:
  - `PaperLib.MultipleTValue.ZagierMZVDimensionConjecture`: $\dim_{\mathbb{Q}} \mathcal{Z}_n =
    d_n$ for $n \ge 1$ (Zagier, 2012);
  - `PaperLib.MultipleTValue.HoffmanMtVDimensionConjecture`: $\dim_{\mathbb{Q}} \mathcal{T}_n =
    F_n$ for $n \ge 2$ (Hoffman, 2019);
  - `PaperLib.MultipleTValue.HoffmanMZVBasisConjecture`: $\mathbb{Q}$-linear independence and
    spanning of Hoffman's $\{2, 3\}$-basis `PaperLib.MultipleTValue.hoffmanZetaBasisSet` in
    $\mathcal{Z}_n$ for $n \ge 1$ (Hoffman, 1997; Brown, 2012);
  - `PaperLib.MultipleTValue.SahaMtVBasisConjecture`: $\mathbb{Q}$-linear independence and
    spanning of Saha's basis `PaperLib.MultipleTValue.sahaMtVBasisSet` (via
    `PaperLib.MultipleTValue.sahaIndex`) in $\mathcal{T}_n$ for $n \ge 2$ (Saha, 2017), together
    with membership of $t(\{2\}^N, 1)$ for $N \ge 1$, unconditional low-weight verifications, and
    conditional dimension inequalities.

## Main declarations

- `PaperLib.MultipleTValue.padovanSeq`, `PaperLib.MultipleTValue.padovanSeq_def`,
  `PaperLib.MultipleTValue.padovanSeq_zero` .. `PaperLib.MultipleTValue.padovanSeq_nine`:
  Padovan sequence
- `PaperLib.MultipleTValue.mzvWeightSubspace`, `PaperLib.MultipleTValue.mtvWeightSubspace`,
  `PaperLib.MultipleTValue.finite_mzvWeightSubspace`,
  `PaperLib.MultipleTValue.finite_mtvWeightSubspace`,
  `PaperLib.MultipleTValue.mzvWeightSubspace_one_eq_bot`,
  `PaperLib.MultipleTValue.mtvWeightSubspace_one_eq_bot`,
  `PaperLib.MultipleTValue.finrank_mzvWeightSubspace_two`,
  `PaperLib.MultipleTValue.finrank_mtvWeightSubspace_two`:
  weight-graded subspaces, unconditional finite dimensionality, and low-weight evaluations
- `PaperLib.MultipleTValue.ZagierMZVDimensionConjecture`,
  `PaperLib.MultipleTValue.HoffmanMtVDimensionConjecture`,
  `PaperLib.MultipleTValue.hoffmanZetaBasisSet`,
  `PaperLib.MultipleTValue.HoffmanMZVBasisConjecture`,
  `PaperLib.MultipleTValue.sahaIndex`, `PaperLib.MultipleTValue.sahaMtVBasisSet`,
  `PaperLib.MultipleTValue.SahaMtVBasisConjecture`,
  `PaperLib.MultipleTValue.multipleTValue_replicate_two_append_one_mem_sahaMtVBasisSet`:
  canonical open conjectures, basis sets, and conditional/unconditional consequences

## References

- D. Zagier, *Values of Zeta Functions and Their Applications*, First European Congress of
  Mathematics (Paris, 1992), Birkhäuser Basel, 1994, doi:10.1007/978-3-0348-9112-7_23.
- D. Zagier, *Evaluation of the multiple zeta values $\zeta(2,\dots,2,3,2,\dots,2)$*, Ann. of Math.
  **175** (2012), no. 2, 977--1000, doi:10.4007/annals.2012.175.2.11.
- M. E. Hoffman, *The algebra of multiple harmonic series*, J. Algebra **194** (1997), no. 2,
  477--495, doi:10.1006/jabr.1997.7127.
- M. E. Hoffman, *An odd variant of multiple zeta values*, Commun. Number Theory Phys. **13**
  (2019), no. 3, 529--567, doi:10.4310/cntp.2019.v13.n3.a2.
- F. Brown, *Mixed Tate motives over $\mathbb{Z}$*, Ann. of Math. **175** (2012), no. 2,
  949--976, doi:10.4007/annals.2012.175.2.10.
- S. Charlton, *On motivic multiple $t$ values, Saha's basis conjecture, and generators of
  alternating MZV's*, Math. Ann. **392** (2025), no. 2, 1995--2079,
  doi:10.1007/s00208-024-02928-3.
-/

public section

namespace PaperLib.MultipleTValue

/-! ### The Padovan Sequence -/

section Padovan

/-- The Padovan sequence $(d_n)_{n \ge 0}$ governing the conjectured $\mathbb{Q}$-dimensions of
weight-$n$ multiple zeta value spaces: $d_0 = 1$, $d_1 = 0$, $d_2 = 1$, and
$d_{n+3} = d_{n+1} + d_n$ for all $n \in \mathbb{N}$. -/
@[expose]
def padovanSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | n + 3 => padovanSeq (n + 1) + padovanSeq n

/-- Definitional equality for `PaperLib.MultipleTValue.padovanSeq`. -/
theorem padovanSeq_def (n : ℕ) :
    padovanSeq n =
      match n with
      | 0 => 1
      | 1 => 0
      | 2 => 1
      | m + 3 => padovanSeq (m + 1) + padovanSeq m := by
  rcases n with _ | _ | _ | m <;> rfl

/-- Initial value `padovanSeq 0 = 1`. -/
@[simp, grind =] theorem padovanSeq_zero : padovanSeq 0 = 1 := rfl

/-- Initial value `padovanSeq 1 = 0`. -/
@[simp, grind =] theorem padovanSeq_one : padovanSeq 1 = 0 := rfl

/-- Initial value `padovanSeq 2 = 1`. -/
@[simp, grind =] theorem padovanSeq_two : padovanSeq 2 = 1 := rfl

/-- Recurrence step `padovanSeq (n + 3) = padovanSeq (n + 1) + padovanSeq n`. -/
@[simp, grind =] theorem padovanSeq_add_three (n : ℕ) :
    padovanSeq (n + 3) = padovanSeq (n + 1) + padovanSeq n := rfl

/-- Explicit value `padovanSeq 3 = 1`. -/
theorem padovanSeq_three : padovanSeq 3 = 1 := rfl

/-- Explicit value `padovanSeq 4 = 1`. -/
theorem padovanSeq_four : padovanSeq 4 = 1 := rfl

/-- Explicit value `padovanSeq 5 = 2`. -/
theorem padovanSeq_five : padovanSeq 5 = 2 := rfl

/-- Explicit value `padovanSeq 6 = 2`. -/
theorem padovanSeq_six : padovanSeq 6 = 2 := rfl

/-- Explicit value `padovanSeq 7 = 3`. -/
theorem padovanSeq_seven : padovanSeq 7 = 3 := rfl

/-- Explicit value `padovanSeq 8 = 4`. -/
theorem padovanSeq_eight : padovanSeq 8 = 4 := rfl

/-- Explicit value `padovanSeq 9 = 5`. -/
theorem padovanSeq_nine : padovanSeq 9 = 5 := rfl

/-- For every `n ≥ 2`, `0 < padovanSeq n`. -/
theorem padovanSeq_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < padovanSeq n := by
  match n with
  | 0 | 1 => omega
  | 2 => simp
  | 3 => exact by decide
  | 4 => exact by decide
  | m + 5 =>
    have _h1 : 0 < padovanSeq (m + 3) := padovanSeq_pos_of_two_le (by omega)
    have h2 : 0 < padovanSeq (m + 2) := padovanSeq_pos_of_two_le (by omega)
    rw [padovanSeq_add_three]
    omega

end Padovan

/-! ### Weight-Graded MZV and MtV Subspaces and Finite Dimensionality -/

section WeightSubspaces

/-- The $\mathbb{Q}$-subspace $\mathcal{Z}_n \subseteq \mathbb{R}$ spanned by all admissible
multiple zeta values of weight $n$. -/
noncomputable def mzvWeightSubspace (n : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ {x : ℝ | ∃ s : List ℕ, IsAdmissible s ∧ s.sum = n ∧
    MultipleZeta.multipleZeta s = x}

/-- Definitional equality for `PaperLib.MultipleTValue.mzvWeightSubspace`. -/
theorem mzvWeightSubspace_def (n : ℕ) :
    mzvWeightSubspace n =
      Submodule.span ℚ {x : ℝ | ∃ s : List ℕ, IsAdmissible s ∧ s.sum = n ∧
        MultipleZeta.multipleZeta s = x} :=
  by rfl

/-- The $\mathbb{Q}$-subspace $\mathcal{T}_n \subseteq \mathbb{R}$ spanned by all admissible
multiple $t$-values of weight $n$. -/
noncomputable def mtvWeightSubspace (n : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ {x : ℝ | ∃ s : List ℕ, IsAdmissible s ∧ s.sum = n ∧ multipleTValue s = x}

/-- Definitional equality for `PaperLib.MultipleTValue.mtvWeightSubspace`. -/
theorem mtvWeightSubspace_def (n : ℕ) :
    mtvWeightSubspace n =
      Submodule.span ℚ {x : ℝ | ∃ s : List ℕ, IsAdmissible s ∧ s.sum = n ∧
        multipleTValue s = x} :=
  by rfl

/-- Every admissible multiple zeta value lies in `mzvWeightSubspace s.sum`. -/
theorem multipleZeta_mem_mzvWeightSubspace {s : List ℕ} (hs : IsAdmissible s) :
    MultipleZeta.multipleZeta s ∈ mzvWeightSubspace s.sum := by
  rw [mzvWeightSubspace_def]
  exact Submodule.subset_span ⟨s, hs, rfl, rfl⟩

/-- Every admissible multiple $t$-value lies in `mtvWeightSubspace s.sum`. -/
theorem multipleTValue_mem_mtvWeightSubspace {s : List ℕ} (hs : IsAdmissible s) :
    multipleTValue s ∈ mtvWeightSubspace s.sum := by
  rw [mtvWeightSubspace_def]
  exact Submodule.subset_span ⟨s, hs, rfl, rfl⟩

private lemma length_le_sum_of_one_le {s : List ℕ} (hs : ∀ i ∈ s, 1 ≤ i) : s.length ≤ s.sum := by
  induction s with
  | nil => simp
  | cons a rest ih =>
    have ha : 1 ≤ a := hs a List.mem_cons_self
    have hrest : rest.length ≤ rest.sum := ih fun i hi ↦ hs i (List.mem_cons_of_mem a hi)
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma getElem_le_sum {s : List ℕ} (i : Fin s.length) : s[i] ≤ s.sum := by
  induction s with
  | nil => exact i.elim0
  | cons a rest ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, List.sum_cons]
      have h := ih j
      dsimp only [Fin.getElem_fin] at h
      omega

private lemma finite_one_le_sum_eq (n : ℕ) :
    {s : List ℕ | (∀ i ∈ s, 1 ≤ i) ∧ s.sum = n}.Finite := by
  let f : {s : List ℕ // (∀ i ∈ s, 1 ≤ i) ∧ s.sum = n} → (Fin n → Fin (n + 1)) :=
    fun s i ↦ if h : i.1 < s.1.length then
      ⟨s.1[i.1], Nat.lt_succ_of_le ((getElem_le_sum ⟨i.1, h⟩).trans_eq s.2.2)⟩
    else 0
  have hf : Function.Injective f := by
    intro s₁ s₂ h
    have hlen₁ : s₁.1.length ≤ n := (length_le_sum_of_one_le s₁.2.1).trans_eq s₁.2.2
    have hlen₂ : s₂.1.length ≤ n := (length_le_sum_of_one_le s₂.2.1).trans_eq s₂.2.2
    have hlen : s₁.1.length = s₂.1.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h0 := congrArg (fun g ↦ (g ⟨s₁.1.length, by omega⟩).val) h
        simp only [f, lt_self_iff_false, ↓reduceDIte, Fin.val_zero, hlt] at h0
        have hpos := s₂.2.1 s₂.1[s₁.1.length] (List.getElem_mem _)
        omega
      · have h0 := congrArg (fun g ↦ (g ⟨s₂.1.length, by omega⟩).val) h
        simp only [f, lt_self_iff_false, ↓reduceDIte, Fin.val_zero, hlt] at h0
        have hpos := s₁.2.1 s₁.1[s₂.1.length] (List.getElem_mem _)
        omega
    apply Subtype.ext
    refine List.ext_getElem hlen fun i h1 h2 ↦ ?_
    have hi := congrArg (fun g ↦ (g ⟨i, by omega⟩).val) h
    simp only [f, h1, h2, ↓reduceDIte] at hi
    exact hi
  exact @Set.toFinite _ _ (Finite.of_injective f hf)

/-- For every weight $n \in \mathbb{N}$, there are only finitely many admissible multi-indices of
weight $n$. -/
theorem finite_admissible_weight (n : ℕ) :
    {s : List ℕ | IsAdmissible s ∧ s.sum = n}.Finite :=
  (finite_one_le_sum_eq n).subset fun _ ⟨hs, hsum⟩ ↦ ⟨hs.1, hsum⟩

/-- Unconditional finite dimensionality of the weight-$n$ MZV subspace $\mathcal{Z}_n$ over
$\mathbb{Q}$. -/
theorem finite_mzvWeightSubspace (n : ℕ) : Module.Finite ℚ (mzvWeightSubspace n) := by
  have himg : {x : ℝ | ∃ s : List ℕ, IsAdmissible s ∧ s.sum = n ∧
      MultipleZeta.multipleZeta s = x} =
      MultipleZeta.multipleZeta '' {s : List ℕ | IsAdmissible s ∧ s.sum = n} := by
    ext x; simp [and_assoc]
  rw [mzvWeightSubspace_def, himg]
  exact Module.Finite.span_of_finite ℚ ((finite_admissible_weight n).image _)

/-- Unconditional finite dimensionality of the weight-$n$ MtV subspace $\mathcal{T}_n$ over
$\mathbb{Q}$. -/
theorem finite_mtvWeightSubspace (n : ℕ) : Module.Finite ℚ (mtvWeightSubspace n) := by
  have himg : {x : ℝ | ∃ s : List ℕ, IsAdmissible s ∧ s.sum = n ∧ multipleTValue s = x} =
      multipleTValue '' {s : List ℕ | IsAdmissible s ∧ s.sum = n} := by
    ext x; simp [and_assoc]
  rw [mtvWeightSubspace_def, himg]
  exact Module.Finite.span_of_finite ℚ ((finite_admissible_weight n).image _)

private lemma admissible_sum_zero_iff {s : List ℕ} :
    (IsAdmissible s ∧ s.sum = 0) ↔ s = [] := by
  constructor
  · rintro ⟨hs, hsum⟩
    have hlen := (length_le_sum_of_one_le hs.1).trans_eq hsum
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
  · rintro rfl; simp

private lemma admissible_sum_one_false {s : List ℕ} : ¬ (IsAdmissible s ∧ s.sum = 1) := by
  rintro ⟨hs, hsum⟩
  rcases s with _ | ⟨a, rest⟩
  · simp at hsum
  · rw [isAdmissible_cons] at hs
    simp only [List.sum_cons] at hsum
    omega

private lemma admissible_sum_two_iff {s : List ℕ} :
    (IsAdmissible s ∧ s.sum = 2) ↔ s = [2] := by
  constructor
  · rintro ⟨hs, hsum⟩
    rcases s with _ | ⟨a, rest⟩
    · simp at hsum
    · rw [isAdmissible_cons] at hs
      simp only [List.sum_cons] at hsum
      have ha : a = 2 := by omega
      have hr : rest.sum = 0 := by omega
      have hlen := (length_le_sum_of_one_le hs.2).trans_eq hr
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst ha hnil; rfl
  · rintro rfl; simp

private lemma admissible_sum_three_iff {s : List ℕ} :
    (IsAdmissible s ∧ s.sum = 3) ↔ s = [3] ∨ s = [2, 1] := by
  constructor
  · rintro ⟨hs, hsum⟩
    rcases s with _ | ⟨a, rest⟩
    · simp at hsum
    · rw [isAdmissible_cons] at hs
      simp only [List.sum_cons] at hsum
      have hrest : rest.length ≤ rest.sum := length_le_sum_of_one_le hs.2
      rcases rest with _ | ⟨b, tail⟩
      · simp only [List.sum_nil, add_zero] at hsum; subst hsum; exact Or.inl rfl
      · have hb : 1 ≤ b := hs.2 b List.mem_cons_self
        have htail : tail.length ≤ tail.sum :=
          length_le_sum_of_one_le fun i hi ↦ hs.2 i (List.mem_cons_of_mem b hi)
        simp only [List.sum_cons] at hsum
        have ha : a = 2 := by omega
        have hb1 : b = 1 := by omega
        have htnil : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst ha hb1 htnil; exact Or.inr rfl
  · rintro (rfl | rfl) <;> simp

/-- In weight $0$, `mzvWeightSubspace 0` is the $1$-dimensional span of `1`. -/
theorem mzvWeightSubspace_zero_eq_span_one :
    mzvWeightSubspace 0 = Submodule.span ℚ {(1 : ℝ)} := by
  rw [mzvWeightSubspace_def]
  congr 1; ext x; simp [← and_assoc, admissible_sum_zero_iff]

/-- In weight $0$, `mtvWeightSubspace 0` is the $1$-dimensional span of `1`. -/
theorem mtvWeightSubspace_zero_eq_span_one :
    mtvWeightSubspace 0 = Submodule.span ℚ {(1 : ℝ)} := by
  rw [mtvWeightSubspace_def]
  congr 1; ext x; simp [← and_assoc, admissible_sum_zero_iff]

/-- In weight $0$, `Module.finrank ℚ (mzvWeightSubspace 0) = 1`. -/
theorem finrank_mzvWeightSubspace_zero : Module.finrank ℚ (mzvWeightSubspace 0) = 1 := by
  rw [mzvWeightSubspace_zero_eq_span_one]
  exact finrank_span_singleton one_ne_zero

/-- In weight $0$, `Module.finrank ℚ (mtvWeightSubspace 0) = 1`. -/
theorem finrank_mtvWeightSubspace_zero : Module.finrank ℚ (mtvWeightSubspace 0) = 1 := by
  rw [mtvWeightSubspace_zero_eq_span_one]
  exact finrank_span_singleton one_ne_zero

/-- In weight $1$, there are no admissible indices, so `mzvWeightSubspace 1 = ⊥`. -/
theorem mzvWeightSubspace_one_eq_bot : mzvWeightSubspace 1 = ⊥ := by
  rw [mzvWeightSubspace_def]
  have hempty : {x : ℝ | ∃ s : List ℕ, IsAdmissible s ∧ s.sum = 1 ∧
      MultipleZeta.multipleZeta s = x} = ∅ := by
    ext x; simp [← and_assoc, admissible_sum_one_false]
  rw [hempty, Submodule.span_empty]

/-- In weight $1$, there are no admissible indices, so `mtvWeightSubspace 1 = ⊥`. -/
theorem mtvWeightSubspace_one_eq_bot : mtvWeightSubspace 1 = ⊥ := by
  rw [mtvWeightSubspace_def]
  have hempty : {x : ℝ | ∃ s : List ℕ, IsAdmissible s ∧ s.sum = 1 ∧
      multipleTValue s = x} = ∅ := by
    ext x; simp [← and_assoc, admissible_sum_one_false]
  rw [hempty, Submodule.span_empty]

/-- In weight $1$, `Module.finrank ℚ (mzvWeightSubspace 1) = 0`. -/
theorem finrank_mzvWeightSubspace_one : Module.finrank ℚ (mzvWeightSubspace 1) = 0 := by
  rw [mzvWeightSubspace_one_eq_bot, finrank_bot]

/-- In weight $1$, `Module.finrank ℚ (mtvWeightSubspace 1) = 0`. -/
theorem finrank_mtvWeightSubspace_one : Module.finrank ℚ (mtvWeightSubspace 1) = 0 := by
  rw [mtvWeightSubspace_one_eq_bot, finrank_bot]

/-- Sharpness witness for the lower bound `2 ≤ n` in `HoffmanMtVDimensionConjecture`:
at `n = 1`, `Module.finrank ℚ (mtvWeightSubspace 1) = 0 ≠ 1 = Nat.fib 1`. -/
theorem finrank_mtvWeightSubspace_one_ne_fib_one :
    Module.finrank ℚ (mtvWeightSubspace 1) ≠ Nat.fib 1 := by
  rw [finrank_mtvWeightSubspace_one, Nat.fib_one]
  decide

/-- In weight $2$, `mzvWeightSubspace 2` is spanned by $\zeta(2)$. -/
theorem mzvWeightSubspace_two_eq_span :
    mzvWeightSubspace 2 = Submodule.span ℚ {MultipleZeta.multipleZeta [2]} := by
  rw [mzvWeightSubspace_def]
  congr 1; ext x; simp [← and_assoc, admissible_sum_two_iff, eq_comm]

/-- In weight $2$, `mtvWeightSubspace 2` is spanned by $t(2)$. -/
theorem mtvWeightSubspace_two_eq_span :
    mtvWeightSubspace 2 = Submodule.span ℚ {multipleTValue [2]} := by
  rw [mtvWeightSubspace_def]
  congr 1; ext x; simp [← and_assoc, admissible_sum_two_iff, eq_comm]

/-- Unconditionally, $\dim_{\mathbb{Q}} \mathcal{Z}_2 = 1$. -/
theorem finrank_mzvWeightSubspace_two : Module.finrank ℚ (mzvWeightSubspace 2) = 1 := by
  rw [mzvWeightSubspace_two_eq_span]
  exact finrank_span_singleton (MultipleZeta.multipleZeta_singleton_pos le_rfl).ne'

/-- Unconditionally, $\dim_{\mathbb{Q}} \mathcal{T}_2 = 1$. -/
theorem finrank_mtvWeightSubspace_two : Module.finrank ℚ (mtvWeightSubspace 2) = 1 := by
  rw [mtvWeightSubspace_two_eq_span]
  exact finrank_span_singleton (multipleTValue_singleton_pos le_rfl).ne'

/-- Unconditionally, $\dim_{\mathbb{Q}} \mathcal{Z}_3 \le 2$. -/
theorem finrank_mzvWeightSubspace_three_le :
    Module.finrank ℚ (mzvWeightSubspace 3) ≤ 2 := by
  rw [mzvWeightSubspace_def]
  have hset : {x : ℝ | ∃ s : List ℕ, IsAdmissible s ∧ s.sum = 3 ∧
      MultipleZeta.multipleZeta s = x} =
      ({MultipleZeta.multipleZeta [3], MultipleZeta.multipleZeta [2, 1]} : Set ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, hsum, rfl⟩
      rcases admissible_sum_three_iff.mp ⟨hs, hsum⟩ with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨[3], admissible_sum_three_iff.mpr (Or.inl rfl) |>.1, rfl, rfl⟩
      · exact ⟨[2, 1], admissible_sum_three_iff.mpr (Or.inr rfl) |>.1, rfl, rfl⟩
  rw [hset]
  refine (finrank_span_le_ncard _ (Set.toFinite _)).trans ?_
  exact (Set.ncard_insert_le _ _).trans (by simp)

/-- Unconditionally, $\dim_{\mathbb{Q}} \mathcal{T}_3 \le 2 = F_3$. -/
theorem finrank_mtvWeightSubspace_three_le :
    Module.finrank ℚ (mtvWeightSubspace 3) ≤ 2 := by
  rw [mtvWeightSubspace_def]
  have hset : {x : ℝ | ∃ s : List ℕ, IsAdmissible s ∧ s.sum = 3 ∧ multipleTValue s = x} =
      ({multipleTValue [3], multipleTValue [2, 1]} : Set ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, hsum, rfl⟩
      rcases admissible_sum_three_iff.mp ⟨hs, hsum⟩ with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨[3], admissible_sum_three_iff.mpr (Or.inl rfl) |>.1, rfl, rfl⟩
      · exact ⟨[2, 1], admissible_sum_three_iff.mpr (Or.inr rfl) |>.1, rfl, rfl⟩
  rw [hset]
  refine (finrank_span_le_ncard _ (Set.toFinite _)).trans ?_
  exact (Set.ncard_insert_le _ _).trans (by simp)

end WeightSubspaces

/-! ### Canonical Open Conjectures and Basis Sets -/

section Conjectures

/-- **Zagier's MZV dimension conjecture** (Zagier, 1994/2012; *Ann. of Math.* 175 (2012),
977--1000): for every integer weight $n \ge 1$, the $\mathbb{Q}$-dimension of the weight-$n$
multiple zeta value subspace $\mathcal{Z}_n$ equals the Padovan number $d_n$:
$$\dim_{\mathbb{Q}} \mathcal{Z}_n = d_n.$$ -/
@[expose]
def ZagierMZVDimensionConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → Module.finrank ℚ (mzvWeightSubspace n) = padovanSeq n

/-- Definitional equality for `PaperLib.MultipleTValue.ZagierMZVDimensionConjecture`. -/
theorem zagierMZVDimensionConjecture_def :
    ZagierMZVDimensionConjecture =
      (∀ n : ℕ, 1 ≤ n → Module.finrank ℚ (mzvWeightSubspace n) = padovanSeq n) :=
  rfl

/-- Unfolding characterization of `PaperLib.MultipleTValue.ZagierMZVDimensionConjecture`. -/
theorem zagierMZVDimensionConjecture_iff :
    ZagierMZVDimensionConjecture ↔
      ∀ n : ℕ, 1 ≤ n → Module.finrank ℚ (mzvWeightSubspace n) = padovanSeq n :=
  Iff.rfl

/-- **Hoffman's MtV dimension conjecture** (Hoffman, *Commun. Number Theory Phys.* 13 (2019),
529--567): for every integer weight $n \ge 2$, the $\mathbb{Q}$-dimension of the weight-$n$
multiple $t$-value subspace $\mathcal{T}_n$ equals the Fibonacci number $F_n$:
$$\dim_{\mathbb{Q}} \mathcal{T}_n = F_n.$$ -/
@[expose]
def HoffmanMtVDimensionConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → Module.finrank ℚ (mtvWeightSubspace n) = Nat.fib n

/-- Definitional equality for `PaperLib.MultipleTValue.HoffmanMtVDimensionConjecture`. -/
theorem hoffmanMtVDimensionConjecture_def :
    HoffmanMtVDimensionConjecture =
      (∀ n : ℕ, 2 ≤ n → Module.finrank ℚ (mtvWeightSubspace n) = Nat.fib n) :=
  rfl

/-- Unfolding characterization of `PaperLib.MultipleTValue.HoffmanMtVDimensionConjecture`. -/
theorem hoffmanMtVDimensionConjecture_iff :
    HoffmanMtVDimensionConjecture ↔
      ∀ n : ℕ, 2 ≤ n → Module.finrank ℚ (mtvWeightSubspace n) = Nat.fib n :=
  Iff.rfl

/-- The set of weight-$n$ Hoffman basis multiple zeta values
$\{\zeta(i_1, \dots, i_k) \mid i_1 + \cdots + i_k = n,\; i_j \in \{2, 3\}\}$. -/
noncomputable def hoffmanZetaBasisSet (n : ℕ) : Set ℝ :=
  {x : ℝ | ∃ s : List ℕ, (∀ i ∈ s, i = 2 ∨ i = 3) ∧ s.sum = n ∧
    MultipleZeta.multipleZeta s = x}

/-- Definitional equality for `PaperLib.MultipleTValue.hoffmanZetaBasisSet`. -/
theorem hoffmanZetaBasisSet_def (n : ℕ) :
    hoffmanZetaBasisSet n =
      {x : ℝ | ∃ s : List ℕ, (∀ i ∈ s, i = 2 ∨ i = 3) ∧ s.sum = n ∧
        MultipleZeta.multipleZeta s = x} :=
  by rfl

/-- Membership characterization for `PaperLib.MultipleTValue.hoffmanZetaBasisSet`. -/
theorem mem_hoffmanZetaBasisSet_iff (n : ℕ) (x : ℝ) :
    x ∈ hoffmanZetaBasisSet n ↔
      ∃ s : List ℕ, (∀ i ∈ s, i = 2 ∨ i = 3) ∧ s.sum = n ∧ MultipleZeta.multipleZeta s = x :=
  by rfl

private lemma isAdmissible_of_mem_two_three {s : List ℕ} (hs : ∀ i ∈ s, i = 2 ∨ i = 3) :
    IsAdmissible s := by
  refine ⟨fun i hi ↦ ?_, fun hne ↦ ?_⟩
  · rcases hs i hi with rfl | rfl <;> omega
  · rcases hs (s.head hne) (List.head_mem hne) with h2 | h3 <;> omega

/-- Every element of `hoffmanZetaBasisSet n` belongs to `mzvWeightSubspace n`. -/
theorem hoffmanZetaBasisSet_subset_mzvWeightSubspace (n : ℕ) :
    hoffmanZetaBasisSet n ⊆ mzvWeightSubspace n := by
  rintro x ⟨s, hs, hsum, rfl⟩
  exact hsum ▸ multipleZeta_mem_mzvWeightSubspace (isAdmissible_of_mem_two_three hs)

private lemma finite_two_three_sum_eq (n : ℕ) :
    {s : List ℕ | (∀ i ∈ s, i = 2 ∨ i = 3) ∧ s.sum = n}.Finite :=
  (finite_admissible_weight n).subset fun _ ⟨hs, hsum⟩ ↦ ⟨isAdmissible_of_mem_two_three hs, hsum⟩

/-- For every weight $n \in \mathbb{N}$, `hoffmanZetaBasisSet n` is finite. -/
theorem finite_hoffmanZetaBasisSet (n : ℕ) : (hoffmanZetaBasisSet n).Finite := by
  have himg : hoffmanZetaBasisSet n =
      MultipleZeta.multipleZeta '' {s : List ℕ | (∀ i ∈ s, i = 2 ∨ i = 3) ∧ s.sum = n} := by
    ext x; simp [mem_hoffmanZetaBasisSet_iff, and_assoc]
  rw [himg]
  exact (finite_two_three_sum_eq n).image _

private lemma ncard_two_three_sum_eq_le_padovanSeq (n : ℕ) :
    {s : List ℕ | (∀ i ∈ s, i = 2 ∨ i = 3) ∧ s.sum = n}.ncard ≤ padovanSeq n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      have hset : {s : List ℕ | (∀ i ∈ s, i = 2 ∨ i = 3) ∧ s.sum = 0} = {[]} := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hs, hsum⟩
          have hlen := (length_le_sum_of_one_le (isAdmissible_of_mem_two_three hs).1).trans_eq hsum
          exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        · rintro rfl; simp
      rw [hset, Set.ncard_singleton, padovanSeq_zero]
    | 1 =>
      have hset : {s : List ℕ | (∀ i ∈ s, i = 2 ∨ i = 3) ∧ s.sum = 1} = ∅ := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hs
        rcases s with _ | ⟨a, rest⟩
        · simp
        · rcases hs a List.mem_cons_self with rfl | rfl <;> simp <;> omega
      rw [hset, Set.ncard_empty, padovanSeq_one]
    | 2 =>
      have hset : {s : List ℕ | (∀ i ∈ s, i = 2 ∨ i = 3) ∧ s.sum = 2} = {[2]} := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hs, hsum⟩
          rcases s with _ | ⟨a, rest⟩
          · simp at hsum
          · rcases hs a List.mem_cons_self with rfl | rfl
            · simp only [List.sum_cons] at hsum
              have hlen := (length_le_sum_of_one_le
                (fun i hi ↦ (isAdmissible_of_mem_two_three hs).1 i
                  (List.mem_cons_of_mem 2 hi))).trans_eq (by omega : rest.sum = 0)
              have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
              subst hnil; rfl
            · simp at hsum; omega
        · rintro rfl; simp
      rw [hset, Set.ncard_singleton, padovanSeq_two]
    | m + 3 =>
      let H (k : ℕ) : Set (List ℕ) := {s : List ℕ | (∀ i ∈ s, i = 2 ∨ i = 3) ∧ s.sum = k}
      have hsub : H (m + 3) ⊆ (List.cons 2 '' H (m + 1)) ∪ (List.cons 3 '' H m) := by
        intro s hs
        rcases s with _ | ⟨a, rest⟩
        · simp [H] at hs
        · have ha : a = 2 ∨ a = 3 := hs.1 a List.mem_cons_self
          have hrest : ∀ i ∈ rest, i = 2 ∨ i = 3 := fun i hi ↦ hs.1 i (List.mem_cons_of_mem a hi)
          have hsum : a + rest.sum = m + 3 := by simpa [List.sum_cons] using hs.2
          rcases ha with rfl | rfl
          · exact Or.inl ⟨rest, ⟨hrest, by omega⟩, rfl⟩
          · exact Or.inr ⟨rest, ⟨hrest, by omega⟩, rfl⟩
      have hfin : ((List.cons 2 '' H (m + 1)) ∪ (List.cons 3 '' H m)).Finite :=
        ((finite_two_three_sum_eq (m + 1)).image _).union ((finite_two_three_sum_eq m).image _)
      calc (H (m + 3)).ncard
          ≤ ((List.cons 2 '' H (m + 1)) ∪ (List.cons 3 '' H m)).ncard :=
            Set.ncard_le_ncard hsub hfin
        _ ≤ (List.cons 2 '' H (m + 1)).ncard + (List.cons 3 '' H m).ncard :=
            Set.ncard_union_le _ _
        _ ≤ (H (m + 1)).ncard + (H m).ncard :=
            add_le_add (Set.ncard_image_le (hs := finite_two_three_sum_eq (m + 1)))
              (Set.ncard_image_le (hs := finite_two_three_sum_eq m))
        _ ≤ padovanSeq (m + 1) + padovanSeq m :=
            add_le_add (ih (m + 1) (by omega)) (ih m (by omega))
        _ = padovanSeq (m + 3) := (padovanSeq_add_three m).symm

/-- For every weight $n \in \mathbb{N}$, the cardinality of `hoffmanZetaBasisSet n` is at most
`padovanSeq n`. -/
theorem ncard_hoffmanZetaBasisSet_le_padovanSeq (n : ℕ) :
    (hoffmanZetaBasisSet n).ncard ≤ padovanSeq n := by
  have himg : hoffmanZetaBasisSet n =
      MultipleZeta.multipleZeta '' {s : List ℕ | (∀ i ∈ s, i = 2 ∨ i = 3) ∧ s.sum = n} := by
    ext x; simp [mem_hoffmanZetaBasisSet_iff, and_assoc]
  rw [himg]
  exact (Set.ncard_image_le (hs := finite_two_three_sum_eq n)).trans
    (ncard_two_three_sum_eq_le_padovanSeq n)

/-- At weight $1$, `hoffmanZetaBasisSet 1 = ∅`. -/
theorem hoffmanZetaBasisSet_one : hoffmanZetaBasisSet 1 = ∅ := by
  ext x
  simp only [mem_hoffmanZetaBasisSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro s hs hsum _
  rcases s with _ | ⟨a, rest⟩
  · simp at hsum
  · rcases hs a List.mem_cons_self with rfl | rfl <;> simp at hsum <;> omega

/-- At weight $2$, `hoffmanZetaBasisSet 2 = {MultipleZeta.multipleZeta [2]}`. -/
theorem hoffmanZetaBasisSet_two :
    hoffmanZetaBasisSet 2 = {MultipleZeta.multipleZeta [2]} := by
  ext x
  simp only [mem_hoffmanZetaBasisSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, hs, hsum, rfl⟩
    have hadm : IsAdmissible s ∧ s.sum = 2 := ⟨isAdmissible_of_mem_two_three hs, hsum⟩
    rw [admissible_sum_two_iff.mp hadm]
  · rintro rfl
    exact ⟨[2], fun i hi ↦ by simp only [List.mem_singleton] at hi; left; exact hi, rfl, rfl⟩

/-- **Hoffman's MZV basis conjecture** (Hoffman, *J. Algebra* 194 (1997); *Commun. Number Theory
Phys.* 13 (2019), 529--567; cf. Brown, *Ann. of Math.* 175 (2012), 949--976 for spanning): for
every integer weight $n \ge 1$, the set of weight-$n$ Hoffman elements `hoffmanZetaBasisSet n`
forms a $\mathbb{Q}$-basis of $\mathcal{Z}_n$. -/
@[expose]
def HoffmanMZVBasisConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    LinearIndependent ℚ (Subtype.val : hoffmanZetaBasisSet n → ℝ) ∧
      Submodule.span ℚ (hoffmanZetaBasisSet n) = mzvWeightSubspace n

/-- Definitional equality for `PaperLib.MultipleTValue.HoffmanMZVBasisConjecture`. -/
theorem hoffmanMZVBasisConjecture_def :
    HoffmanMZVBasisConjecture =
      (∀ n : ℕ, 1 ≤ n →
        LinearIndependent ℚ (Subtype.val : hoffmanZetaBasisSet n → ℝ) ∧
          Submodule.span ℚ (hoffmanZetaBasisSet n) = mzvWeightSubspace n) :=
  rfl

/-- Unfolding characterization of `PaperLib.MultipleTValue.HoffmanMZVBasisConjecture`. -/
theorem hoffmanMZVBasisConjecture_iff :
    HoffmanMZVBasisConjecture ↔
      ∀ n : ℕ, 1 ≤ n →
        LinearIndependent ℚ (Subtype.val : hoffmanZetaBasisSet n → ℝ) ∧
          Submodule.span ℚ (hoffmanZetaBasisSet n) = mzvWeightSubspace n :=
  Iff.rfl

/-- Saha's index shift mapping $(a_1, a_2, \dots, a_r)$ to $(a_1 + 1, a_2, \dots, a_r)$
(fixing the empty list). -/
@[expose]
def sahaIndex : List ℕ → List ℕ
  | [] => []
  | a₁ :: rest => (a₁ + 1) :: rest

/-- Definitional equality for `PaperLib.MultipleTValue.sahaIndex`. -/
theorem sahaIndex_def (a : List ℕ) :
    sahaIndex a =
      match a with
      | [] => []
      | a₁ :: rest => (a₁ + 1) :: rest := by
  cases a <;> rfl

/-- On the empty list, `sahaIndex [] = []`. -/
@[simp, grind =] theorem sahaIndex_nil : sahaIndex [] = [] := rfl

/-- On `a₁ :: rest`, `sahaIndex (a₁ :: rest) = (a₁ + 1) :: rest`. -/
@[simp, grind =] theorem sahaIndex_cons (a₁ : ℕ) (rest : List ℕ) :
    sahaIndex (a₁ :: rest) = (a₁ + 1) :: rest := rfl

/-- Every nonempty word in $\{1, 2\}^\ast$ maps via `sahaIndex` to an admissible index. -/
theorem isAdmissible_sahaIndex {a : List ℕ} (ha : ∀ i ∈ a, i = 1 ∨ i = 2) (hne : a ≠ []) :
    IsAdmissible (sahaIndex a) := by
  rcases a with _ | ⟨a₁, rest⟩
  · exact (hne rfl).elim
  · rw [sahaIndex_cons, isAdmissible_cons]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rcases ha a₁ List.mem_cons_self with rfl | rfl <;> omega
    · rcases ha i (List.mem_cons_of_mem a₁ hi) with rfl | rfl <;> omega

/-- For any nonempty list `a`, `(sahaIndex a).sum = a.sum + 1`. -/
theorem sahaIndex_sum {a : List ℕ} (hne : a ≠ []) : (sahaIndex a).sum = a.sum + 1 := by
  rcases a with _ | ⟨a₁, rest⟩
  · exact (hne rfl).elim
  · simp [sahaIndex_cons]; omega

/-- Saha's conjectured $\mathbb{Q}$-basis set of weight-$n$ multiple $t$-values:
$\{t(a_1 + 1, a_2, \dots, a_r) \mid a_1 + \cdots + a_r = n - 1,\; a_i \in \{1, 2\},\;
1 \le r \le n - 1\}$. -/
noncomputable def sahaMtVBasisSet (n : ℕ) : Set ℝ :=
  {x : ℝ | ∃ a : List ℕ, (∀ i ∈ a, i = 1 ∨ i = 2) ∧ 1 ≤ a.length ∧ a.length ≤ n - 1 ∧
    a.sum = n - 1 ∧ multipleTValue (sahaIndex a) = x}

/-- Definitional equality for `PaperLib.MultipleTValue.sahaMtVBasisSet`. -/
theorem sahaMtVBasisSet_def (n : ℕ) :
    sahaMtVBasisSet n =
      {x : ℝ | ∃ a : List ℕ, (∀ i ∈ a, i = 1 ∨ i = 2) ∧ 1 ≤ a.length ∧ a.length ≤ n - 1 ∧
        a.sum = n - 1 ∧ multipleTValue (sahaIndex a) = x} :=
  by rfl

/-- Membership characterization for `PaperLib.MultipleTValue.sahaMtVBasisSet`. -/
theorem mem_sahaMtVBasisSet_iff (n : ℕ) (x : ℝ) :
    x ∈ sahaMtVBasisSet n ↔
      ∃ a : List ℕ, (∀ i ∈ a, i = 1 ∨ i = 2) ∧ 1 ≤ a.length ∧ a.length ≤ n - 1 ∧
        a.sum = n - 1 ∧ multipleTValue (sahaIndex a) = x :=
  by rfl

/-- Every element of `sahaMtVBasisSet n` belongs to `mtvWeightSubspace n`. -/
theorem sahaMtVBasisSet_subset_mtvWeightSubspace (n : ℕ) :
    sahaMtVBasisSet n ⊆ mtvWeightSubspace n := by
  rintro x ⟨a, ha, hlen, _, hsum, rfl⟩
  have hne : a ≠ [] := List.ne_nil_of_length_pos hlen
  have h1 : 1 ≤ a.sum := hlen.trans (length_le_sum_of_one_le fun i hi ↦ by
    rcases ha i hi with rfl | rfl <;> omega)
  have hwt : (sahaIndex a).sum = n := by rw [sahaIndex_sum hne, hsum]; omega
  exact hwt ▸ multipleTValue_mem_mtvWeightSubspace (isAdmissible_sahaIndex ha hne)

private lemma finite_one_two_sum_eq (m : ℕ) :
    {a : List ℕ | (∀ i ∈ a, i = 1 ∨ i = 2) ∧ 1 ≤ a.length ∧ a.sum = m}.Finite := by
  refine (finite_one_le_sum_eq m).subset fun a ⟨ha, _, hsum⟩ ↦ ⟨fun i hi ↦ ?_, hsum⟩
  rcases ha i hi with rfl | rfl <;> omega

/-- For every weight $n \in \mathbb{N}$, `sahaMtVBasisSet n` is finite. -/
theorem finite_sahaMtVBasisSet (n : ℕ) : (sahaMtVBasisSet n).Finite := by
  have hsub : sahaMtVBasisSet n ⊆ (fun a ↦ multipleTValue (sahaIndex a)) ''
      {a : List ℕ | (∀ i ∈ a, i = 1 ∨ i = 2) ∧ 1 ≤ a.length ∧ a.sum = n - 1} := by
    rintro x ⟨a, ha, hlen, _, hsum, rfl⟩
    exact ⟨a, ⟨ha, hlen, hsum⟩, rfl⟩
  exact ((finite_one_two_sum_eq (n - 1)).image _).subset hsub

private lemma ncard_one_two_sum_eq_le_fib :
    ∀ m : ℕ, 1 ≤ m →
      {a : List ℕ | (∀ i ∈ a, i = 1 ∨ i = 2) ∧ 1 ≤ a.length ∧ a.sum = m}.ncard ≤
        Nat.fib (m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    match m with
    | 0 => omega
    | 1 =>
      have hset : {a : List ℕ | (∀ i ∈ a, i = 1 ∨ i = 2) ∧ 1 ≤ a.length ∧ a.sum = 1} = {[1]} := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨ha, hlen, hsum⟩
          rcases a with _ | ⟨x, rest⟩
          · simp at hlen
          · rcases ha x List.mem_cons_self with rfl | rfl
            · simp only [List.sum_cons] at hsum
              have hrlen := (length_le_sum_of_one_le fun i hi ↦ by
                rcases ha i (List.mem_cons_of_mem 1 hi) with rfl | rfl <;> omega).trans_eq
                  (by omega : rest.sum = 0)
              have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hrlen)
              subst hnil; rfl
            · simp at hsum; omega
        · rintro rfl; simp
      rw [hset, Set.ncard_singleton, Nat.fib_two]
    | 2 =>
      have hset : {a : List ℕ | (∀ i ∈ a, i = 1 ∨ i = 2) ∧ 1 ≤ a.length ∧ a.sum = 2} =
          {[2], [1, 1]} := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨ha, _, hsum⟩
          rcases a with _ | ⟨x, rest⟩
          · simp at hsum
          · rcases ha x List.mem_cons_self with rfl | rfl
            · rcases rest with _ | ⟨y, tail⟩
              · simp at hsum
              · rcases ha y (List.mem_cons_of_mem 1 List.mem_cons_self) with rfl | rfl
                · simp only [List.sum_cons] at hsum
                  have htlen := (length_le_sum_of_one_le fun i hi ↦ by
                    rcases ha i (List.mem_cons_of_mem 1 (List.mem_cons_of_mem 1 hi)) with
                      rfl | rfl <;> omega).trans_eq (by omega : tail.sum = 0)
                  have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero htlen)
                  subst hnil; exact Or.inr rfl
                · simp at hsum; omega
            · simp only [List.sum_cons] at hsum
              have hrlen := (length_le_sum_of_one_le fun i hi ↦ by
                rcases ha i (List.mem_cons_of_mem 2 hi) with rfl | rfl <;> omega).trans_eq
                  (by omega : rest.sum = 0)
              have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hrlen)
              subst hnil; exact Or.inl rfl
        · rintro (rfl | rfl) <;> simp
      have hfib3 : Nat.fib 3 = 2 := by rw [Nat.fib_add_two]; simp
      rw [hset, hfib3]
      exact (Set.ncard_insert_le _ _).trans (by simp)
    | k + 3 =>
      let S (p : ℕ) : Set (List ℕ) :=
        {a : List ℕ | (∀ i ∈ a, i = 1 ∨ i = 2) ∧ 1 ≤ a.length ∧ a.sum = p}
      have hsub : S (k + 3) ⊆ (List.cons 1 '' S (k + 2)) ∪ (List.cons 2 '' S (k + 1)) := by
        intro a ha
        rcases a with _ | ⟨x, rest⟩
        · simp [S] at ha
        · have hx : x = 1 ∨ x = 2 := ha.1 x List.mem_cons_self
          have hrest : ∀ i ∈ rest, i = 1 ∨ i = 2 := fun i hi ↦ ha.1 i (List.mem_cons_of_mem x hi)
          have hsum : x + rest.sum = k + 3 := by simpa [List.sum_cons] using ha.2.2
          have hpos : 1 ≤ rest.length := by
            by_contra h0
            have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hnil; simp at hsum; rcases hx with rfl | rfl <;> omega
          rcases hx with rfl | rfl
          · exact Or.inl ⟨rest, ⟨hrest, hpos, by omega⟩, rfl⟩
          · exact Or.inr ⟨rest, ⟨hrest, hpos, by omega⟩, rfl⟩
      have hfin : ((List.cons 1 '' S (k + 2)) ∪ (List.cons 2 '' S (k + 1))).Finite :=
        ((finite_one_two_sum_eq (k + 2)).image _).union ((finite_one_two_sum_eq (k + 1)).image _)
      calc (S (k + 3)).ncard
          ≤ ((List.cons 1 '' S (k + 2)) ∪ (List.cons 2 '' S (k + 1))).ncard :=
            Set.ncard_le_ncard hsub hfin
        _ ≤ (List.cons 1 '' S (k + 2)).ncard + (List.cons 2 '' S (k + 1)).ncard :=
            Set.ncard_union_le _ _
        _ ≤ (S (k + 2)).ncard + (S (k + 1)).ncard :=
            add_le_add (Set.ncard_image_le (hs := finite_one_two_sum_eq (k + 2)))
              (Set.ncard_image_le (hs := finite_one_two_sum_eq (k + 1)))
        _ ≤ Nat.fib (k + 3) + Nat.fib (k + 2) :=
            add_le_add (ih (k + 2) (by omega) (by omega)) (ih (k + 1) (by omega) (by omega))
        _ = Nat.fib (k + 4) := by rw [Nat.fib_add_two (n := k + 2), add_comm]

/-- For every weight $n \ge 2$, the cardinality of `sahaMtVBasisSet n` is at most `Nat.fib n`. -/
theorem ncard_sahaMtVBasisSet_le_fib {n : ℕ} (hn : 2 ≤ n) :
    (sahaMtVBasisSet n).ncard ≤ Nat.fib n := by
  let S : Set (List ℕ) :=
    {a : List ℕ | (∀ i ∈ a, i = 1 ∨ i = 2) ∧ 1 ≤ a.length ∧ a.sum = n - 1}
  have hsub : sahaMtVBasisSet n ⊆ (fun a ↦ multipleTValue (sahaIndex a)) '' S := by
    rintro x ⟨a, ha, hlen, _, hsum, rfl⟩
    exact ⟨a, ⟨ha, hlen, hsum⟩, rfl⟩
  have hfin : ((fun a ↦ multipleTValue (sahaIndex a)) '' S).Finite :=
    (finite_one_two_sum_eq (n - 1)).image _
  have hle := (Set.ncard_le_ncard hsub hfin).trans
    (Set.ncard_image_le (hs := finite_one_two_sum_eq (n - 1)))
  have hfib := ncard_one_two_sum_eq_le_fib (n - 1) (by omega)
  have hsucc : n - 1 + 1 = n := by omega
  rw [hsucc] at hfib
  exact hle.trans hfib

/-- At weight $2$, `sahaMtVBasisSet 2 = {multipleTValue [2]}`. -/
theorem sahaMtVBasisSet_two : sahaMtVBasisSet 2 = {multipleTValue [2]} := by
  ext x
  simp only [mem_sahaMtVBasisSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, hlen, hle, hsum, rfl⟩
    rcases a with _ | ⟨x, rest⟩
    · simp at hlen
    · simp only [List.length_cons] at hle
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      have hx : x = 1 := by omega
      subst hx; rfl
  · rintro rfl
    exact ⟨[1], fun i hi ↦ by simp only [List.mem_singleton] at hi; left; exact hi,
      by decide, by decide, rfl, rfl⟩

/-- For every $N \ge 1$, the multiple $t$-value $t(\{2\}^N, 1)$ belongs to Saha's basis set
`sahaMtVBasisSet (2 * N + 1)`. -/
theorem multipleTValue_replicate_two_append_one_mem_sahaMtVBasisSet {N : ℕ} (hN : 1 ≤ N) :
    multipleTValue (List.replicate N 2 ++ [1]) ∈ sahaMtVBasisSet (2 * N + 1) := by
  refine ⟨1 :: (List.replicate (N - 1) 2 ++ [1]), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hi
    rcases hi with rfl | ⟨_, rfl⟩ | hi
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp only [List.not_mem_nil, or_false] at hi; exact Or.inl hi
  · simp
  · simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil]
    omega
  · simp only [List.sum_cons, List.sum_append, List.sum_replicate, smul_eq_mul, List.sum_nil]
    omega
  · rw [sahaIndex_cons]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [Nat.add_sub_cancel, List.replicate_succ, List.cons_append]

/-- **Saha's MtV basis conjecture** (Saha, preprint arXiv:1712.06325, 2017): for every integer
weight $n \ge 2$, the set `sahaMtVBasisSet n` forms a $\mathbb{Q}$-basis of $\mathcal{T}_n$. -/
@[expose]
def SahaMtVBasisConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    LinearIndependent ℚ (Subtype.val : sahaMtVBasisSet n → ℝ) ∧
      Submodule.span ℚ (sahaMtVBasisSet n) = mtvWeightSubspace n

/-- Definitional equality for `PaperLib.MultipleTValue.SahaMtVBasisConjecture`. -/
theorem sahaMtVBasisConjecture_def :
    SahaMtVBasisConjecture =
      (∀ n : ℕ, 2 ≤ n →
        LinearIndependent ℚ (Subtype.val : sahaMtVBasisSet n → ℝ) ∧
          Submodule.span ℚ (sahaMtVBasisSet n) = mtvWeightSubspace n) :=
  rfl

/-- Unfolding characterization of `PaperLib.MultipleTValue.SahaMtVBasisConjecture`. -/
theorem sahaMtVBasisConjecture_iff :
    SahaMtVBasisConjecture ↔
      ∀ n : ℕ, 2 ≤ n →
        LinearIndependent ℚ (Subtype.val : sahaMtVBasisSet n → ℝ) ∧
          Submodule.span ℚ (sahaMtVBasisSet n) = mtvWeightSubspace n :=
  Iff.rfl

end Conjectures

/-! ### Unconditional Base Cases and Conditional Consequences -/

section SanityAndConsequences

/-- Unconditional verification of `ZagierMZVDimensionConjecture` at weight $1$. -/
theorem zagierMZVDimension_holds_at_one :
    Module.finrank ℚ (mzvWeightSubspace 1) = padovanSeq 1 := by
  rw [finrank_mzvWeightSubspace_one, padovanSeq_one]

/-- Unconditional verification of `ZagierMZVDimensionConjecture` at weight $2$. -/
theorem zagierMZVDimension_holds_at_two :
    Module.finrank ℚ (mzvWeightSubspace 2) = padovanSeq 2 := by
  rw [finrank_mzvWeightSubspace_two, padovanSeq_two]

/-- Unconditional verification of `HoffmanMtVDimensionConjecture` at weight $2$. -/
theorem hoffmanMtVDimension_holds_at_two :
    Module.finrank ℚ (mtvWeightSubspace 2) = Nat.fib 2 := by
  rw [finrank_mtvWeightSubspace_two, Nat.fib_two]

/-- Unconditional verification of `HoffmanMZVBasisConjecture` at weight $1$. -/
theorem hoffmanMZVBasis_holds_at_one :
    LinearIndependent ℚ (Subtype.val : hoffmanZetaBasisSet 1 → ℝ) ∧
      Submodule.span ℚ (hoffmanZetaBasisSet 1) = mzvWeightSubspace 1 := by
  rw [hoffmanZetaBasisSet_one, mzvWeightSubspace_one_eq_bot]
  exact ⟨linearIndepOn_empty ℚ id, Submodule.span_empty⟩

/-- Unconditional verification of `HoffmanMZVBasisConjecture` at weight $2$. -/
theorem hoffmanMZVBasis_holds_at_two :
    LinearIndependent ℚ (Subtype.val : hoffmanZetaBasisSet 2 → ℝ) ∧
      Submodule.span ℚ (hoffmanZetaBasisSet 2) = mzvWeightSubspace 2 := by
  rw [hoffmanZetaBasisSet_two, mzvWeightSubspace_two_eq_span]
  exact ⟨(linearIndepOn_singleton_iff (R := ℚ) (v := id)).mpr
    (MultipleZeta.multipleZeta_singleton_pos le_rfl).ne', rfl⟩

/-- Unconditional verification of `SahaMtVBasisConjecture` at weight $2$. -/
theorem sahaMtVBasis_holds_at_two :
    LinearIndependent ℚ (Subtype.val : sahaMtVBasisSet 2 → ℝ) ∧
      Submodule.span ℚ (sahaMtVBasisSet 2) = mtvWeightSubspace 2 := by
  rw [sahaMtVBasisSet_two, mtvWeightSubspace_two_eq_span]
  exact ⟨(linearIndepOn_singleton_iff (R := ℚ) (v := id)).mpr
    (multipleTValue_singleton_pos le_rfl).ne', rfl⟩

/-- Conditional evaluation of $\dim_{\mathbb{Q}} \mathcal{Z}_n$ under Zagier's conjecture. -/
theorem ZagierMZVDimensionConjecture.finrank_eq (h : ZagierMZVDimensionConjecture)
    {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℚ (mzvWeightSubspace n) = padovanSeq n :=
  h n hn

/-- Conditional evaluation of $\dim_{\mathbb{Q}} \mathcal{T}_n$ under Hoffman's dimension
conjecture. -/
theorem HoffmanMtVDimensionConjecture.finrank_eq (h : HoffmanMtVDimensionConjecture)
    {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℚ (mtvWeightSubspace n) = Nat.fib n :=
  h n hn

/-- Under Hoffman's MZV basis conjecture, $\dim_{\mathbb{Q}} \mathcal{Z}_n$ equals the
cardinality of `hoffmanZetaBasisSet n`. -/
theorem HoffmanMZVBasisConjecture.finrank_eq_ncard (h : HoffmanMZVBasisConjecture)
    {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℚ (mzvWeightSubspace n) = (hoffmanZetaBasisSet n).ncard := by
  obtain ⟨hli, hspan⟩ := h n hn
  rw [← hspan]
  exact finrank_span_set_eq_ncard hli

/-- Under Hoffman's MZV basis conjecture, $\dim_{\mathbb{Q}} \mathcal{Z}_n \le d_n$ for all
$n \ge 1$. -/
theorem HoffmanMZVBasisConjecture.finrank_le_padovanSeq (h : HoffmanMZVBasisConjecture)
    {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℚ (mzvWeightSubspace n) ≤ padovanSeq n :=
  (h.finrank_eq_ncard hn).symm ▸ ncard_hoffmanZetaBasisSet_le_padovanSeq n

/-- Under Hoffman's MZV basis conjecture, every admissible MZV of weight $n \ge 1$ lies in the
$\mathbb{Q}$-span of `hoffmanZetaBasisSet n`. -/
theorem HoffmanMZVBasisConjecture.mem_span_hoffmanZetaBasisSet (h : HoffmanMZVBasisConjecture)
    {s : List ℕ} (hs : IsAdmissible s) (hsum : 1 ≤ s.sum) :
    MultipleZeta.multipleZeta s ∈ Submodule.span ℚ (hoffmanZetaBasisSet s.sum) := by
  rw [(h s.sum hsum).2]
  exact multipleZeta_mem_mzvWeightSubspace hs

/-- Under Saha's MtV basis conjecture, $\dim_{\mathbb{Q}} \mathcal{T}_n$ equals the cardinality of
`sahaMtVBasisSet n`. -/
theorem SahaMtVBasisConjecture.finrank_eq_ncard (h : SahaMtVBasisConjecture)
    {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℚ (mtvWeightSubspace n) = (sahaMtVBasisSet n).ncard := by
  obtain ⟨hli, hspan⟩ := h n hn
  rw [← hspan]
  exact finrank_span_set_eq_ncard hli

/-- Under Saha's MtV basis conjecture, $\dim_{\mathbb{Q}} \mathcal{T}_n \le F_n$ for all
$n \ge 2$. -/
theorem SahaMtVBasisConjecture.finrank_le_fib (h : SahaMtVBasisConjecture)
    {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℚ (mtvWeightSubspace n) ≤ Nat.fib n :=
  (h.finrank_eq_ncard hn).symm ▸ ncard_sahaMtVBasisSet_le_fib hn

/-- Under Saha's MtV basis conjecture, every admissible MtV of weight $n \ge 2$ lies in the
$\mathbb{Q}$-span of `sahaMtVBasisSet n`. -/
theorem SahaMtVBasisConjecture.mem_span_sahaMtVBasisSet (h : SahaMtVBasisConjecture)
    {s : List ℕ} (hs : IsAdmissible s) (hsum : 2 ≤ s.sum) :
    multipleTValue s ∈ Submodule.span ℚ (sahaMtVBasisSet s.sum) := by
  rw [(h s.sum hsum).2]
  exact multipleTValue_mem_mtvWeightSubspace hs

end SanityAndConsequences

end PaperLib.MultipleTValue
