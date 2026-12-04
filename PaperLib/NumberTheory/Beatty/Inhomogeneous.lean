module

public import PaperLib.NumberTheory.Beatty.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Inhomogeneous Beatty Sequences, Natural-Number Partitions, and Fraenkel's Conjecture

This module develops the general theory of inhomogeneous Beatty sequences
$n \mapsto \lfloor \alpha n + \beta \rfloor$ and exact partitions of $\mathbb{N}$ into $k$
inhomogeneous Beatty sequences. We establish the automatic slope bound $\alpha_i > 1$ for
$k \ge 2$, unique representation on $\mathbb{N}$, exact prefix counting formulas, the
reciprocal-density identity $\sum_i \alpha_i^{-1} = 1$, the fractional-part intercept identity,
the intercept bound $\beta_i \le \alpha_i$, the fractional-part membership criterion for
$N \ge 1$, the balancedness and asymptotic letter densities of the associated partition word over
$\mathrm{Fin}\,k$, Fraenkel's $(k, 2)$-power family, Fraenkel's conjecture for $k \ge 3$, and the
$k = 2$ golden-ratio counterexample demonstrating sharpness of $k \ge 3$.

## Main declarations

* `Beatty.inhomogSeq`: the inhomogeneous Beatty sequence
  $n \mapsto \lfloor \alpha n + \beta \rfloor$.
* `Beatty.PartitionsNat`: predicate that $(\alpha, \beta) \in \mathbb{R}^k \times \mathbb{R}^k$
  partitions $\mathbb{N}$ via its inhomogeneous Beatty sequences.
* `Beatty.one_lt_of_partitionsNat`, `Beatty.existsUnique_of_partitionsNat`,
  `Beatty.partitionsNat_of_existsUnique`: automatic slope bound $\alpha_i > 1$ ($k \ge 2$) and
  unique-representation equivalence.
* `Beatty.setOf_inhomogSeq_lt_eq_coe_range`, `Beatty.natCast_card_range_ceil_sub_div`,
  `Beatty.sum_ceil_sub_div_eq_of_partitionsNat`,
  `Beatty.sum_neg_floor_sub_div_eq_of_partitionsNat`,
  `Beatty.sum_inv_eq_one_of_partitionsNat`,
  `Beatty.sum_fract_sub_div_eq_of_partitionsNat`,
  `Beatty.beta_le_alpha_of_partitionsNat`,
  `Beatty.mem_range_inhomogSeq_iff_fract_lt`: exact prefix counting, density sum, fractional-part
  identity, intercept upper bound, and fractional-part membership characterization for $N \ge 1$.
* `Beatty.partitionWord`, `Beatty.partitionWord_eq_iff`, `Beatty.partitionWord_eq_iff_fract_lt`,
  `Beatty.partitionWord_inhomogSeq`, `Beatty.abs_card_filter_partitionWord_sub_le_one`,
  `Beatty.tendsto_card_filter_partitionWord_div`: balanced coding word of a Beatty partition and
  its asymptotic letter densities $\alpha_i^{-1}$.
* `Beatty.twoPowerSlope`, `Beatty.twoPowerHalfIntercept`, `Beatty.partitionsNat_twoPowerSlope`:
  Fraenkel's $(k, 2)$-power Beatty partition of $\mathbb{N}$.
* `Beatty.FraenkelConjectureAt`, `Beatty.FraenkelConjecture`,
  `Beatty.exists_irrational_partitionsNat_two`, `Beatty.not_fraenkelConjectureAt_two`: Fraenkel's
  conjecture and its $k = 2$ irrational sharpness counterexample under standard Lean axioms.
-/

@[expose] public section

namespace Beatty

/-!
## Inhomogeneous Beatty sequences
-/

section InhomogSeq

/-- The inhomogeneous Beatty sequence associated with slope $\alpha \in \mathbb{R}$ and intercept
$\beta \in \mathbb{R}$, sending $n \in \mathbb{N}$ to $\lfloor \alpha n + \beta \rfloor \in
\mathbb{Z}$. -/
noncomputable def inhomogSeq (α β : ℝ) (n : ℕ) : ℤ :=
  ⌊α * (n : ℝ) + β⌋

/-- Definitional unfolding of `Beatty.inhomogSeq`. -/
theorem inhomogSeq_def (α β : ℝ) (n : ℕ) : inhomogSeq α β n = ⌊α * (n : ℝ) + β⌋ :=
  rfl

/-- At $n = 0$, `inhomogSeq α β 0` equals $\lfloor \beta \rfloor$. -/
@[simp, grind =]
theorem inhomogSeq_zero (α β : ℝ) : inhomogSeq α β 0 = ⌊β⌋ := by
  simp [inhomogSeq]

/-- Shifting the intercept by an integer $z$ shifts every term of `inhomogSeq` by $z$. -/
@[simp, grind =]
theorem inhomogSeq_add_intCast (α β : ℝ) (z : ℤ) (n : ℕ) :
    inhomogSeq α (β + (z : ℝ)) n = inhomogSeq α β n + z := by
  rw [inhomogSeq, inhomogSeq, ← add_assoc, Int.floor_add_intCast]

/-- For $\alpha \ge 0$, `inhomogSeq α β` is monotone on $\mathbb{N}$. -/
theorem monotone_inhomogSeq {α : ℝ} (hα : 0 ≤ α) (β : ℝ) : Monotone (inhomogSeq α β) := by
  intro m n hmn
  rw [inhomogSeq, inhomogSeq]
  exact Int.floor_mono (by nlinarith [ (Nat.cast_le (α := ℝ)).2 hmn ])

/-- For $\alpha \ge 1$, `inhomogSeq α β` is strictly increasing on $\mathbb{N}$. -/
theorem strictMono_inhomogSeq {α : ℝ} (hα : 1 ≤ α) (β : ℝ) : StrictMono (inhomogSeq α β) := by
  intro m n hmn
  rw [inhomogSeq, inhomogSeq]
  have hcast : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
  have hstep : α * (m : ℝ) + β + 1 ≤ α * (n : ℝ) + β := by nlinarith
  have hle : ⌊α * (m : ℝ) + β⌋ + 1 ≤ ⌊α * (n : ℝ) + β⌋ := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono hstep
  omega

/-- For $\alpha \ge 1$, `inhomogSeq α β` is injective on $\mathbb{N}$. -/
theorem injective_inhomogSeq {α : ℝ} (hα : 1 ≤ α) (β : ℝ) : Function.Injective (inhomogSeq α β) :=
  (strictMono_inhomogSeq hα β).injective

end InhomogSeq

/-!
## Partitions of `ℕ` by inhomogeneous Beatty sequences
-/

section PartitionsNat

/-- A pair of real tuples $(\alpha, \beta) \in \mathbb{R}^k \times \mathbb{R}^k$ partitions
$\mathbb{N}$ if every term $\lfloor \alpha_i n + \beta_i \rfloor$ is nonnegative, the ranges of
the $k$ inhomogeneous Beatty sequences are pairwise disjoint, and every natural number lies in at
least one of the $k$ sequences. -/
def PartitionsNat {k : ℕ} (α β : Fin k → ℝ) : Prop :=
  (∀ i n, 0 ≤ inhomogSeq (α i) (β i) n) ∧
    Pairwise (fun i j ↦
      Disjoint (Set.range (inhomogSeq (α i) (β i))) (Set.range (inhomogSeq (α j) (β j)))) ∧
    ∀ m : ℕ, ∃ i n, inhomogSeq (α i) (β i) n = (m : ℤ)

/-- Definitional unfolding of `Beatty.PartitionsNat`. -/
theorem partitionsNat_def {k : ℕ} (α β : Fin k → ℝ) :
    PartitionsNat α β ↔
      (∀ i n, 0 ≤ inhomogSeq (α i) (β i) n) ∧
        Pairwise (fun i j ↦
          Disjoint (Set.range (inhomogSeq (α i) (β i))) (Set.range (inhomogSeq (α j) (β j)))) ∧
        ∀ m : ℕ, ∃ i n, inhomogSeq (α i) (β i) n = (m : ℤ) :=
  Iff.rfl

/-- Every term of a Beatty partition of $\mathbb{N}$ is nonnegative. -/
theorem PartitionsNat.nonneg {k : ℕ} {α β : Fin k → ℝ} (hP : PartitionsNat α β) (i : Fin k)
    (n : ℕ) : 0 ≤ inhomogSeq (α i) (β i) n :=
  hP.1 i n

/-- The component ranges of a Beatty partition of $\mathbb{N}$ are pairwise disjoint. -/
theorem PartitionsNat.pairwise_disjoint {k : ℕ} {α β : Fin k → ℝ} (hP : PartitionsNat α β) :
    Pairwise (fun i j ↦
      Disjoint (Set.range (inhomogSeq (α i) (β i))) (Set.range (inhomogSeq (α j) (β j)))) :=
  hP.2.1

/-- Every natural number is attained by some sequence of a Beatty partition of $\mathbb{N}$. -/
theorem PartitionsNat.exists_eq {k : ℕ} {α β : Fin k → ℝ} (hP : PartitionsNat α β) (m : ℕ) :
    ∃ i n, inhomogSeq (α i) (β i) n = (m : ℤ) :=
  hP.2.2 m

/-- Any Beatty partition of $\mathbb{N}$ has at least one sequence ($k > 0$). -/
theorem PartitionsNat.pos {k : ℕ} {α β : Fin k → ℝ} (hP : PartitionsNat α β) : 0 < k := by
  obtain ⟨i, _, _⟩ := hP.exists_eq 0
  exact i.pos

/-- Every intercept $\beta_i$ in a Beatty partition of $\mathbb{N}$ is nonnegative. -/
theorem PartitionsNat.beta_nonneg {k : ℕ} {α β : Fin k → ℝ} (hP : PartitionsNat α β) (i : Fin k) :
    0 ≤ β i := by
  have h0 : 0 ≤ ⌊β i⌋ := by simpa using hP.nonneg i 0
  exact Int.floor_nonneg.1 h0

/-- If $(\alpha, \beta)$ partitions $\mathbb{N}$ and $\beta_i = g(\alpha_i)$ is functionally
determined by $\alpha_i$, then $\alpha$ is injective. -/
theorem injective_of_partitionsNat_of_comp {k : ℕ} {α β : Fin k → ℝ} {g : ℝ → ℝ}
    (hβ : ∀ i, β i = g (α i)) (hP : PartitionsNat α β) : Function.Injective α := by
  intro i j hij
  by_contra hne
  have hb : β i = β j := by rw [hβ i, hβ j, hij]
  exact Set.disjoint_left.1 (hP.pairwise_disjoint hne) ⟨0, rfl⟩ ⟨0, by rw [hij, hb]⟩

/-- If $(\alpha, \alpha / 2)$ partitions $\mathbb{N}$, then the slopes $\alpha_i$ are pairwise
distinct. -/
theorem injective_of_partitionsNat_half {k : ℕ} {α : Fin k → ℝ}
    (hP : PartitionsNat α (fun i ↦ α i / 2)) : Function.Injective α :=
  injective_of_partitionsNat_of_comp (g := fun x ↦ x / 2) (fun _ ↦ rfl) hP

private lemma discrete_ivt_int {a : ℕ → ℤ} (hstep : ∀ n, a (n + 1) ≤ a n + 1) {N : ℕ} {z : ℤ}
    (h0 : a 0 ≤ z) (hN : z ≤ a N) : ∃ n ≤ N, a n = z := by
  induction N with
  | zero => exact ⟨0, le_rfl, le_antisymm h0 hN⟩
  | succ N ih =>
    by_cases hz : z ≤ a N
    · obtain ⟨n, hn, rfl⟩ := ih hz
      exact ⟨n, Nat.le_succ_of_le hn, rfl⟩
    · exact ⟨N + 1, le_rfl, by have := hstep N; omega⟩

/-- **Automatic slope bound**: in any partition of $\mathbb{N}$ into $k \ge 2$ inhomogeneous
Beatty sequences with positive slopes $\alpha_i > 0$, every slope satisfies $\alpha_i > 1$. -/
theorem one_lt_of_partitionsNat {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) : ∀ i, 1 < α i := by
  intro i
  by_contra hle
  push Not at hle
  have hstep : ∀ n, inhomogSeq (α i) (β i) (n + 1) ≤ inhomogSeq (α i) (β i) n + 1 := fun n ↦ by
    rw [inhomogSeq, inhomogSeq, ← Int.floor_add_one]
    exact Int.floor_mono (by push_cast; linarith)
  let j : Fin k := ⟨if i.val = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hji : j ≠ i := by
    intro hEq
    have hv : j.val = i.val := congrArg Fin.val hEq
    change (if i.val = 0 then 1 else 0) = i.val at hv
    split_ifs at hv <;> omega
  have hjpos : 0 < α j := hpos j
  let z0 : ℤ := inhomogSeq (α i) (β i) 0
  let m : ℕ := ⌈((z0 : ℝ) - β j) / α j⌉₊
  have hz0_le : z0 ≤ inhomogSeq (α j) (β j) m := by
    rw [inhomogSeq, Int.le_floor]
    have hm : ((z0 : ℝ) - β j) / α j ≤ (m : ℝ) := Nat.le_ceil _
    have hmul : (z0 : ℝ) - β j ≤ α j * (m : ℝ) := by linarith [(div_le_iff₀ hjpos).1 hm]
    linarith
  let z : ℤ := inhomogSeq (α j) (β j) m
  have hipos : 0 < α i := hpos i
  let N : ℕ := ⌈((z : ℝ) - β i) / α i⌉₊
  have hz_le : z ≤ inhomogSeq (α i) (β i) N := by
    rw [inhomogSeq, Int.le_floor]
    have hN : ((z : ℝ) - β i) / α i ≤ (N : ℝ) := Nat.le_ceil _
    have hmul : (z : ℝ) - β i ≤ α i * (N : ℝ) := by linarith [(div_le_iff₀ hipos).1 hN]
    linarith
  obtain ⟨n, -, hn⟩ := discrete_ivt_int hstep hz0_le hz_le
  exact Set.disjoint_left.1 (hP.pairwise_disjoint hji.symm) ⟨n, hn⟩ ⟨m, rfl⟩

/-- In any partition of $\mathbb{N}$ into $k \ge 2$ inhomogeneous Beatty sequences with positive
slopes, every $m \in \mathbb{N}$ is represented by a unique pair
$(i, n) \in \mathrm{Fin}\,k \times \mathbb{N}$. -/
theorem existsUnique_of_partitionsNat {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) (m : ℕ) :
    ∃! p : Fin k × ℕ, inhomogSeq (α p.1) (β p.1) p.2 = (m : ℤ) := by
  obtain ⟨i, n, hin⟩ := hP.exists_eq m
  refine ⟨(i, n), hin, ?_⟩
  rintro ⟨i', n'⟩ hin'
  have hi_eq : i' = i := by
    by_contra hne
    exact Set.disjoint_left.1 (hP.pairwise_disjoint hne) ⟨n', hin'⟩ ⟨n, hin⟩
  subst hi_eq
  have h1 : 1 ≤ α i' := (one_lt_of_partitionsNat hk hpos hP i').le
  exact Prod.ext rfl (injective_inhomogSeq h1 (β i') (hin'.trans hin.symm))

/-- Converse constructor for `Beatty.PartitionsNat`: if every term is nonnegative and every
$m \in \mathbb{N}$ has a unique representation $(i, n) \in \mathrm{Fin}\,k \times \mathbb{N}$,
then $(\alpha, \beta)$ partitions $\mathbb{N}$. -/
theorem partitionsNat_of_existsUnique {k : ℕ} {α β : Fin k → ℝ}
    (hnn : ∀ i n, 0 ≤ inhomogSeq (α i) (β i) n)
    (huniq : ∀ m : ℕ, ∃! p : Fin k × ℕ, inhomogSeq (α p.1) (β p.1) p.2 = (m : ℤ)) :
    PartitionsNat α β := by
  refine ⟨hnn, ?_, fun m ↦ ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨n, rfl⟩ ⟨n', hn'⟩
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hnn i n)
    have h1 : inhomogSeq (α i) (β i) n = (m : ℤ) := hm
    have h2 : inhomogSeq (α j) (β j) n' = (m : ℤ) := hn'.trans hm
    have hp : ((i, n) : Fin k × ℕ) = (j, n') := (huniq m).unique h1 h2
    exact hij (congrArg Prod.fst hp)
  · obtain ⟨⟨i, n⟩, hm, -⟩ := huniq m
    exact ⟨i, n, hm⟩

end PartitionsNat

/-!
## Exact prefix counting, density sum, fractional-part identity, and intercept bound
-/

section PrefixCounting

/-- For $\alpha > 0$, $M \in \mathbb{Z}$, and $n \in \mathbb{N}$,
$\lfloor \alpha n + \beta \rfloor < M$ holds if and only if $n < \lceil (M - \beta) / \alpha
\rceil_+$. -/
theorem inhomogSeq_lt_iff_lt_ceil {α : ℝ} (hα : 0 < α) (β : ℝ) (M : ℤ) (n : ℕ) :
    inhomogSeq α β n < M ↔ n < ⌈((M : ℝ) - β) / α⌉₊ := by
  rw [inhomogSeq, Int.floor_lt, Nat.lt_ceil, lt_div_iff₀ hα, mul_comm]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $\alpha > 0$ and $M \in \mathbb{Z}$, the set of natural indices $n$ with
`inhomogSeq α β n < M` equals `Finset.range ⌈((M : ℝ) - β) / α⌉₊`. -/
theorem setOf_inhomogSeq_lt_eq_coe_range {α : ℝ} (hα : 0 < α) (β : ℝ) (M : ℤ) :
    {n : ℕ | inhomogSeq α β n < M} = ↑(Finset.range ⌈((M : ℝ) - β) / α⌉₊) := by
  ext n
  simp [inhomogSeq_lt_iff_lt_ceil hα]

/-- For $\alpha > 0$ and $\beta \le M$ ($M \in \mathbb{Z}$), the integer-cast prefix count
`((Finset.range ⌈((M : ℝ) - β) / α⌉₊).card : ℤ)` equals `-⌊(β - (M : ℝ)) / α⌋` with no integer
boundary exceptions. -/
theorem natCast_card_range_ceil_sub_div {α : ℝ} (hα : 0 < α) {β : ℝ} {M : ℤ}
    (hβM : β ≤ (M : ℝ)) :
    ((Finset.range ⌈((M : ℝ) - β) / α⌉₊).card : ℤ) = -⌊(β - (M : ℝ)) / α⌋ := by
  rw [Finset.card_range]
  have hx : 0 ≤ ((M : ℝ) - β) / α := div_nonneg (sub_nonneg.2 hβM) hα.le
  rw [Int.natCast_ceil_eq_ceil hx, Int.ceil_eq_iff]
  have hfl1 : (⌊(β - (M : ℝ)) / α⌋ : ℝ) ≤ (β - (M : ℝ)) / α := Int.floor_le _
  have hfl2 : (β - (M : ℝ)) / α < (⌊(β - (M : ℝ)) / α⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hneg : -((β - (M : ℝ)) / α) = ((M : ℝ) - β) / α := by ring
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- Exact natural-number prefix counting identity: for any partition $(\alpha, \beta)$ of
$\mathbb{N}$ with $k \ge 2$ and $\alpha_i > 0$, and every $N \in \mathbb{N}$,
$\sum_{i=0}^{k-1} \lceil (N - \beta_i) / \alpha_i \rceil_+ = N$. -/
theorem sum_ceil_sub_div_eq_of_partitionsNat {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) (N : ℕ) :
    ∑ i : Fin k, ⌈((N : ℝ) - β i) / α i⌉₊ = N := by
  let S : Fin k → Finset ℕ := fun i ↦ Finset.range ⌈((N : ℝ) - β i) / α i⌉₊
  have hcard : (Finset.univ.sigma S).card = (Finset.range N).card := by
    refine Finset.card_bij (fun p _ ↦ (inhomogSeq (α p.1) (β p.1) p.2).natAbs) ?_ ?_ ?_
    · rintro ⟨i, n⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, S, Finset.mem_range] at hp
      have hlt : inhomogSeq (α i) (β i) n < (N : ℤ) :=
        (inhomogSeq_lt_iff_lt_ceil (hpos i) (β i) N n).2 hp
      have hnn : 0 ≤ inhomogSeq (α i) (β i) n := hP.nonneg i n
      dsimp only
      rw [Finset.mem_range]
      omega
    · rintro ⟨i₁, n₁⟩ _ ⟨i₂, n₂⟩ _ hEq
      dsimp only at hEq
      have hnn₁ := hP.nonneg i₁ n₁
      have hnn₂ := hP.nonneg i₂ n₂
      let m : ℕ := (inhomogSeq (α i₁) (β i₁) n₁).natAbs
      have hm₁ : inhomogSeq (α i₁) (β i₁) n₁ = (m : ℤ) := by dsimp [m]; omega
      have hm₂ : inhomogSeq (α i₂) (β i₂) n₂ = (m : ℤ) := by dsimp [m]; omega
      have huniq := (existsUnique_of_partitionsNat hk hpos hP m).unique (y₁ := (i₁, n₁))
        (y₂ := (i₂, n₂)) hm₁ hm₂
      exact Sigma.ext (congrArg Prod.fst huniq) (heq_of_eq (congrArg Prod.snd huniq))
    · intro m hm
      rw [Finset.mem_range] at hm
      obtain ⟨i, n, hin⟩ := hP.exists_eq m
      refine ⟨⟨i, n⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, S, Finset.mem_range]
        exact (inhomogSeq_lt_iff_lt_ceil (hpos i) (β i) N n).1 (hin ▸ Nat.cast_lt.2 hm)
      · dsimp only
        rw [hin]
        exact Int.natAbs_natCast m
  simpa [S, Finset.card_sigma, Finset.card_range] using hcard

/-- Exact integer prefix counting identity: for any partition $(\alpha, \beta)$ of $\mathbb{N}$
with $k \ge 2$ and $\alpha_i > 0$, and every $M \in \mathbb{Z}$ with $0 \le M$ and
$\forall i, \beta_i \le M$, $\sum_{i=0}^{k-1} (-\lfloor (\beta_i - M) / \alpha_i \rfloor) = M$. -/
theorem sum_neg_floor_sub_div_eq_of_partitionsNat {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) {M : ℤ} (hM : 0 ≤ M)
    (hβM : ∀ i, β i ≤ (M : ℝ)) :
    ∑ i : Fin k, (-⌊(β i - (M : ℝ)) / α i⌋) = M := by
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hM
  have hsum : (∑ i : Fin k, (⌈((N : ℝ) - β i) / α i⌉₊ : ℤ)) = (N : ℤ) := by
    exact_mod_cast sum_ceil_sub_div_eq_of_partitionsNat hk hpos hP N
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hsum
  have h := natCast_card_range_ceil_sub_div (hpos i) (M := (N : ℤ)) (by simpa using hβM i)
  simpa using h.symm

/-- **Reciprocal-density identity**: if $(\alpha, \beta)$ partitions $\mathbb{N}$ into $k \ge 2$
inhomogeneous Beatty sequences with $\alpha_i > 0$, then $\sum_{i=0}^{k-1} \alpha_i^{-1} = 1$. -/
theorem sum_inv_eq_one_of_partitionsNat {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) :
    ∑ i : Fin k, (α i)⁻¹ = 1 := by
  let S : ℝ := ∑ i : Fin k, (α i)⁻¹
  let B : ℝ := ∑ i : Fin k, β i / α i
  by_contra hne
  have hdiff : 0 < |S - 1| := abs_pos.2 (sub_ne_zero.2 hne)
  let M₀ : ℕ := ⌈∑ i : Fin k, β i⌉₊ + ⌈(|B| + (k : ℝ) + 1) / |S - 1|⌉₊ + 1
  have hβM₀ : ∀ i : Fin k, β i ≤ (M₀ : ℝ) := by
    intro i
    have hi_le : β i ≤ ∑ j : Fin k, β j :=
      Finset.single_le_sum (fun j _ ↦ hP.beta_nonneg j) (Finset.mem_univ i)
    have hceil : ∑ j : Fin k, β j ≤ (⌈∑ j : Fin k, β j⌉₊ : ℝ) := Nat.le_ceil _
    have hM_nat : ⌈∑ j : Fin k, β j⌉₊ ≤ M₀ := by dsimp [M₀]; omega
    have hM : (⌈∑ j : Fin k, β j⌉₊ : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM_nat
    linarith
  have hid := sum_neg_floor_sub_div_eq_of_partitionsNat hk hpos hP (M := (M₀ : ℤ))
    (Nat.cast_nonneg M₀) (by simpa using hβM₀)
  have hidR : (∑ i : Fin k, (-(⌊(β i - (M₀ : ℝ)) / α i⌋ : ℝ))) = (M₀ : ℝ) := by
    exact_mod_cast hid
  have hlo : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      ((M₀ : ℝ) - β i) / α i ≤ -(⌊(β i - (M₀ : ℝ)) / α i⌋ : ℝ) := by
    intro i _
    have hle : (⌊(β i - (M₀ : ℝ)) / α i⌋ : ℝ) ≤ (β i - (M₀ : ℝ)) / α i := Int.floor_le _
    have heq : -((β i - (M₀ : ℝ)) / α i) = ((M₀ : ℝ) - β i) / α i := by ring
    rw [← heq]; linarith
  have hhi : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      -(⌊(β i - (M₀ : ℝ)) / α i⌋ : ℝ) ≤ ((M₀ : ℝ) - β i) / α i + 1 := by
    intro i _
    have hlt : (β i - (M₀ : ℝ)) / α i < (⌊(β i - (M₀ : ℝ)) / α i⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have heq : -((β i - (M₀ : ℝ)) / α i) = ((M₀ : ℝ) - β i) / α i := by ring
    rw [← heq]; linarith
  have hsum_lin : ∑ i : Fin k, ((M₀ : ℝ) - β i) / α i = (M₀ : ℝ) * S - B := by
    dsimp [S, B]; simp_rw [sub_div, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.mul_sum]
  have h1 : (M₀ : ℝ) * S - B ≤ (M₀ : ℝ) := by
    have := Finset.sum_le_sum hlo
    rwa [hsum_lin, hidR] at this
  have h2 : (M₀ : ℝ) ≤ (M₀ : ℝ) * S - B + (k : ℝ) := by
    have := Finset.sum_le_sum hhi
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum_lin, hidR] at this
    exact this
  have habs : |(M₀ : ℝ) * (S - 1)| ≤ |B| + (k : ℝ) := by
    rw [abs_le]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    constructor <;> linarith [neg_abs_le B, le_abs_self B]
  have hM₀_gt : (|B| + (k : ℝ) + 1) / |S - 1| < (M₀ : ℝ) := by
    have hlt_nat : ⌈(|B| + (k : ℝ) + 1) / |S - 1|⌉₊ < M₀ := by dsimp [M₀]; omega
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hlt_nat)
  have hmul_gt : |B| + (k : ℝ) + 1 < (M₀ : ℝ) * |S - 1| := by
    linarith [(div_lt_iff₀ hdiff).1 hM₀_gt]
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M₀)] at habs
  linarith

/-- **Fractional-part intercept identity**: for any partition $(\alpha, \beta)$ of $\mathbb{N}$
with $k \ge 2$ and $\alpha_i > 0$, and every $M \in \mathbb{Z}$ with $0 \le M$ and
$\forall i, \beta_i \le M$,
$\sum_{i=0}^{k-1} \mathrm{fract}((\beta_i - M) / \alpha_i) =
\sum_{i=0}^{k-1} \beta_i / \alpha_i$. -/
theorem sum_fract_sub_div_eq_of_partitionsNat {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) {M : ℤ} (hM : 0 ≤ M)
    (hβM : ∀ i, β i ≤ (M : ℝ)) :
    ∑ i : Fin k, Int.fract ((β i - (M : ℝ)) / α i) = ∑ i : Fin k, β i / α i := by
  have hid := sum_neg_floor_sub_div_eq_of_partitionsNat hk hpos hP hM hβM
  have hidR : (∑ i : Fin k, (-(⌊(β i - (M : ℝ)) / α i⌋ : ℝ))) = (M : ℝ) := by
    exact_mod_cast hid
  have hinv := sum_inv_eq_one_of_partitionsNat hk hpos hP
  have hterm : ∀ i : Fin k,
      Int.fract ((β i - (M : ℝ)) / α i) =
        (-(⌊(β i - (M : ℝ)) / α i⌋ : ℝ)) + β i / α i - (M : ℝ) * (α i)⁻¹ := fun i ↦ by
    rw [Int.fract]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hidR, hinv]
  ring

private lemma exists_nat_mul_approx_int {k : ℕ} (w : Fin k → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ p : Fin k → ℤ, ∀ j, |(m : ℝ) * w j - (p j : ℝ)| < η := by
  let B : ℕ := ⌈1 / η⌉₊ + 1
  have hBpos : 0 < B := Nat.succ_pos _
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hBpos
  have hinvB : 1 / (B : ℝ) < η := by
    have hlt : 1 / η < (B : ℝ) := by
      have hle : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
      dsimp [B]
      push_cast
      linarith
    rw [div_lt_iff₀ hBR]
    have := (div_lt_iff₀ hη).1 hlt
    linarith
  let cell : Fin (B ^ k + 1) → (Fin k → Fin B) := fun t j ↦
    ⟨⌊Int.fract ((t : ℝ) * w j) * (B : ℝ)⌋₊, by
      have h1 : Int.fract ((t : ℝ) * w j) < 1 := Int.fract_lt_one _
      have h0 : 0 ≤ Int.fract ((t : ℝ) * w j) := Int.fract_nonneg _
      have hmul : Int.fract ((t : ℝ) * w j) * (B : ℝ) < (B : ℝ) := by nlinarith
      have hfl : (⌊Int.fract ((t : ℝ) * w j) * (B : ℝ)⌋₊ : ℝ) ≤
          Int.fract ((t : ℝ) * w j) * (B : ℝ) := Nat.floor_le (by positivity)
      exact_mod_cast hfl.trans_lt hmul⟩
  have hcard : Fintype.card (Fin k → Fin B) < Fintype.card (Fin (B ^ k + 1)) := by
    simp
  obtain ⟨t₁, t₂, hne, hcell⟩ := Fintype.exists_ne_map_eq_of_card_lt cell hcard
  have hwlog : ∃ a b : Fin (B ^ k + 1), a < b ∧ cell a = cell b := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨t₁, t₂, hlt, hcell⟩
    · exact ⟨t₂, t₁, hgt, hcell.symm⟩
  obtain ⟨a, b, hab, hab_eq⟩ := hwlog
  refine ⟨(b : ℕ) - (a : ℕ), by omega,
    fun j ↦ ⌊((b : ℕ) : ℝ) * w j⌋ - ⌊((a : ℕ) : ℝ) * w j⌋, fun j ↦ ?_⟩
  have hj := congrArg (fun f ↦ (f j).val) hab_eq
  dsimp [cell] at hj
  let fa := Int.fract (((a : ℕ) : ℝ) * w j)
  let fb := Int.fract (((b : ℕ) : ℝ) * w j)
  have hfa0 : 0 ≤ fa := Int.fract_nonneg _
  have hfb0 : 0 ≤ fb := Int.fract_nonneg _
  let c : ℕ := ⌊fa * (B : ℝ)⌋₊
  have ha1 : (c : ℝ) ≤ fa * (B : ℝ) := Nat.floor_le (by positivity)
  have ha2 : fa * (B : ℝ) < (c : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb1 : (c : ℝ) ≤ fb * (B : ℝ) := by
    rw [show c = ⌊fb * (B : ℝ)⌋₊ from hj]
    exact Nat.floor_le (by positivity)
  have hb2 : fb * (B : ℝ) < (c : ℝ) + 1 := by
    rw [show c = ⌊fb * (B : ℝ)⌋₊ from hj]
    exact Nat.lt_floor_add_one _
  have hdiffB : |fb - fa| * (B : ℝ) < 1 := by
    rw [← abs_of_pos hBR, ← abs_mul, sub_mul, abs_lt]; constructor <;> linarith
  have hdiff : |fb - fa| < 1 / (B : ℝ) := (lt_div_iff₀ hBR).2 hdiffB
  have hcast : (((b : ℕ) - (a : ℕ) : ℕ) : ℝ) * w j -
      ((⌊((b : ℕ) : ℝ) * w j⌋ - ⌊((a : ℕ) : ℝ) * w j⌋ : ℤ) : ℝ) = fb - fa := by
    rw [Nat.cast_sub hab.le]; dsimp [fa, fb]; rw [Int.fract, Int.fract]; push_cast; ring
  rw [hcast]
  exact hdiff.trans hinvB

private lemma exists_nat_mul_approx_int_le {k : ℕ} (v : Fin k → ℝ) (j₁ : Fin k) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ q : Fin k → ℤ,
      (∀ j, |(M : ℝ) * v j - (q j : ℝ)| < δ) ∧ (M : ℝ) * v j₁ ≤ (q j₁ : ℝ) := by
  obtain ⟨P₁, hP₁, p₁, hp₁⟩ := exists_nat_mul_approx_int v (half_pos hδ0)
  let r₁ : ℝ := (P₁ : ℝ) * v j₁ - (p₁ j₁ : ℝ)
  by_cases hr₁ : r₁ ≤ 0
  · refine ⟨P₁, hP₁, p₁, fun j ↦ (hp₁ j).trans (by linarith), ?_⟩
    dsimp [r₁] at hr₁; linarith
  · push Not at hr₁
    have hr₁_lt : r₁ < δ / 2 := (abs_lt.1 (hp₁ j₁)).2
    obtain ⟨m, hm1, p₂, hp₂⟩ :=
      exists_nat_mul_approx_int (fun j ↦ (P₁ : ℝ) * v j) (half_pos hr₁)
    have hm_ne : m ≠ 1 := by
      rintro rfl
      have h2 := hp₂ j₁
      simp only [Nat.cast_one, one_mul] at h2
      have hdiff_int : |((p₁ j₁ - p₂ j₁ : ℤ) : ℝ)| < 1 := by
        have h1 := hp₁ j₁
        rw [abs_lt] at h1 h2 ⊢; push_cast; constructor <;> linarith
      have hp_eq : p₁ j₁ = p₂ j₁ := by
        have hlt : |p₁ j₁ - p₂ j₁| < 1 := by exact_mod_cast hdiff_int
        rw [abs_lt] at hlt; omega
      rw [← hp_eq] at h2
      linarith [(le_abs_self r₁).trans_lt h2]
    have hm2 : 2 ≤ m := by omega
    refine ⟨(m - 1) * P₁, Nat.mul_pos (by omega) hP₁, fun j ↦ p₂ j - p₁ j, fun j ↦ ?_, ?_⟩
    · have heq : (((m - 1) * P₁ : ℕ) : ℝ) * v j - ((p₂ j - p₁ j : ℤ) : ℝ) =
          ((m : ℝ) * ((P₁ : ℝ) * v j) - (p₂ j : ℝ)) - ((P₁ : ℝ) * v j - (p₁ j : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; push_cast; ring
      rw [heq]
      calc |((m : ℝ) * ((P₁ : ℝ) * v j) - (p₂ j : ℝ)) - ((P₁ : ℝ) * v j - (p₁ j : ℝ))|
          ≤ |(m : ℝ) * ((P₁ : ℝ) * v j) - (p₂ j : ℝ)| + |(P₁ : ℝ) * v j - (p₁ j : ℝ)| :=
            abs_sub _ _
        _ < r₁ / 2 + δ / 2 := add_lt_add (hp₂ j) (hp₁ j)
        _ < δ := by linarith
    · have heq : (((m - 1) * P₁ : ℕ) : ℝ) * v j₁ - ((p₂ j₁ - p₁ j₁ : ℤ) : ℝ) =
          ((m : ℝ) * ((P₁ : ℝ) * v j₁) - (p₂ j₁ : ℝ)) - r₁ := by
        dsimp [r₁]; rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; push_cast; ring
      linarith [(abs_lt.1 (hp₂ j₁)).2]

private lemma not_partitionsNat_of_ceil_deficit {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) (i₀ : Fin k) {S : ℕ} (hS : 1 ≤ S)
    {ε : ℝ} (hε : 0 < ε)
    (hi₀_bound : ∀ (M' : ℕ) (q₀ : ℤ), 1 ≤ M' →
      |((S * M' : ℕ) : ℝ) / α i₀ - (q₀ : ℝ)| < ε → 1 ≤ q₀ →
      (⌈(((S * M' : ℕ) : ℝ) - β i₀) / α i₀⌉₊ : ℤ) ≤ q₀ - 1)
    (hi₀_ge_one : 1 ≤ β i₀) : False := by
  classical
  have hinv := sum_inv_eq_one_of_partitionsNat hk hpos hP
  let A : ℝ := 1 + ∑ j : Fin k, α j
  have hA_gt : ∀ j : Fin k, α j < A := fun j ↦ by
    have hle := Finset.single_le_sum (fun l _ ↦ (hpos l).le) (Finset.mem_univ j)
    dsimp [A]; linarith
  have hApos : 0 < A := lt_trans (hpos i₀) (hA_gt i₀)
  let δ : ℝ := min (min (1 / (2 * (k : ℝ) + 2)) (ε / 2)) (1 / (2 * A))
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_half : δ < 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (k : ℝ) + 2) := (min_le_left _ _).trans (min_le_left _ _)
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2 : 1 / (2 * (k : ℝ) + 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    exact h1.trans_lt h2
  let j₁ : Fin k := if h : ∃ j : Fin k, β j < 1 then Classical.choose h else i₀
  have hj₁_uniq : ∀ j : Fin k, β j < 1 → j = j₁ := by
    intro j hj
    have hex : ∃ l : Fin k, β l < 1 := ⟨j, hj⟩
    have hj₁_lt : β j₁ < 1 := by dsimp [j₁]; split_ifs; exact Classical.choose_spec hex
    by_contra hne
    have hfl_j : ⌊β j⌋ = 0 :=
      Int.floor_eq_iff.2 ⟨by simpa using hP.beta_nonneg j, by simpa using hj⟩
    have hfl_j₁ : ⌊β j₁⌋ = 0 :=
      Int.floor_eq_iff.2 ⟨by simpa using hP.beta_nonneg j₁, by simpa using hj₁_lt⟩
    have h0_j : (0 : ℤ) ∈ Set.range (inhomogSeq (α j) (β j)) := ⟨0, by simp [hfl_j]⟩
    have h0_j₁ : (0 : ℤ) ∈ Set.range (inhomogSeq (α j₁) (β j₁)) := ⟨0, by simp [hfl_j₁]⟩
    exact Set.disjoint_left.1 (hP.pairwise_disjoint hne) h0_j h0_j₁
  let S' : ℕ := S * (⌈α i₀⌉₊ + 1)
  obtain ⟨M'', hM'', q, hq_approx, hq_j₁⟩ :=
    exists_nat_mul_approx_int_le (fun j ↦ (S' : ℝ) / α j) j₁ hδ0 hδ_half
  let M' : ℕ := (⌈α i₀⌉₊ + 1) * M''
  have hM' : 1 ≤ M' := Nat.mul_pos (Nat.succ_pos _) hM''
  let N : ℕ := S * M'
  have hNpos : 0 < (N : ℝ) := by
    have : 0 < N := Nat.mul_pos hS hM'
    exact_mod_cast this
  have hN_eq : (N : ℝ) = (M'' : ℝ) * (S' : ℝ) := by dsimp [N, M', S']; push_cast; ring
  have hq_N : ∀ j : Fin k, |(N : ℝ) / α j - (q j : ℝ)| < δ := fun j ↦ by
    simpa [hN_eq, mul_div_assoc] using hq_approx j
  have hq_nonneg : ∀ j : Fin k, 0 ≤ q j := by
    intro j
    have h1 := (abs_lt.1 (hq_N j)).2
    have h2 : 0 < (N : ℝ) / α j := div_pos hNpos (hpos j)
    have hgt : (-1 : ℝ) < (q j : ℝ) := by linarith
    have hgt_int : (-1 : ℤ) < q j := by exact_mod_cast hgt
    omega
  have hqi₀_ge : 1 ≤ q i₀ := by
    have h1 := (abs_lt.1 (hq_N i₀)).2
    have hN_ge : α i₀ < (N : ℝ) := by
      have hceil : α i₀ ≤ (⌈α i₀⌉₊ : ℝ) := Nat.le_ceil _
      have hle_nat : ⌈α i₀⌉₊ + 1 ≤ N := by
        dsimp [N, M']
        calc ⌈α i₀⌉₊ + 1 = 1 * ((⌈α i₀⌉₊ + 1) * 1) := by ring
          _ ≤ S * ((⌈α i₀⌉₊ + 1) * M'') := Nat.mul_le_mul hS (Nat.mul_le_mul_left _ hM'')
      have hle_R : (⌈α i₀⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hle_nat
      linarith
    have hdiv_gt : 1 < (N : ℝ) / α i₀ := (one_lt_div (hpos i₀)).2 hN_ge
    have hq_gt : (0 : ℝ) < (q i₀ : ℝ) := by linarith
    have hq_gt_int : (0 : ℤ) < q i₀ := by exact_mod_cast hq_gt
    omega
  have hsum_q : ∑ j : Fin k, q j = (N : ℤ) := by
    have hsum_N : ∑ j : Fin k, (N : ℝ) / α j = (N : ℝ) := by
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum, hinv, mul_one]
    have hdiff : |((∑ j : Fin k, q j : ℤ) : ℝ) - (N : ℝ)| < 1 := by
      rw [Int.cast_sum, ← hsum_N, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
      have hle : ∑ j : Fin k, |(q j : ℝ) - (N : ℝ) / α j| ≤ ∑ _j : Fin k, δ :=
        Finset.sum_le_sum fun j _ ↦ by rw [abs_sub_comm]; exact (hq_N j).le
      have hδk : (k : ℝ) * δ < 1 := by
        have h1 : δ ≤ 1 / (2 * (k : ℝ) + 2) := (min_le_left _ _).trans (min_le_left _ _)
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hmul : (k : ℝ) * δ ≤ (k : ℝ) * (1 / (2 * (k : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left h1 hk0
        have hlt : (k : ℝ) * (1 / (2 * (k : ℝ) + 2)) < 1 := by
          rw [mul_one_div, div_lt_one (by linarith)]; linarith
        exact hmul.trans_lt hlt
      calc ∑ j : Fin k, |(q j : ℝ) - (N : ℝ) / α j| ≤ ∑ _j : Fin k, δ := hle
        _ = (k : ℝ) * δ := by simp
        _ < 1 := hδk
    have hdiff_int : |(∑ j : Fin k, q j) - (N : ℤ)| < 1 := by exact_mod_cast hdiff
    rw [abs_lt] at hdiff_int; omega
  have hterm_le : ∀ j : Fin k,
      (⌈((N : ℝ) - β j) / α j⌉₊ : ℤ) ≤ if j = i₀ then q i₀ - 1 else q j := by
    intro j
    split_ifs with hji₀
    · subst hji₀
      have hδ_ε : δ < ε := (min_le_left _ _).trans_lt
        ((min_le_right _ _).trans_lt (half_lt_self hε))
      exact hi₀_bound M' (q j) hM' ((hq_N j).trans hδ_ε) hqi₀_ge
    · obtain ⟨qj_nat, hqj_nat⟩ := Int.eq_ofNat_of_zero_le (hq_nonneg j)
      rw [hqj_nat]
      suffices hle_nat : ⌈((N : ℝ) - β j) / α j⌉₊ ≤ qj_nat by exact_mod_cast hle_nat
      rw [Nat.ceil_le]
      have hαj : 0 < α j := hpos j
      have hqj_R : (q j : ℝ) = (qj_nat : ℝ) := by exact_mod_cast hqj_nat
      by_cases hβ1 : 1 ≤ β j
      · have hδA : δ ≤ 1 / (2 * A) := min_le_right _ _
        have hαA : α j < A := hA_gt j
        have hδ_α : δ < 1 / (2 * α j) := by
          refine hδA.trans_lt ?_
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
        have h1 := (abs_lt.1 (hq_N j)).2
        have hβdiv : 1 / α j ≤ β j / α j := div_le_div_of_nonneg_right hβ1 hαj.le
        have hhalf : δ < 1 / α j := by
          refine hδ_α.trans ?_
          rw [div_lt_div_iff₀ (by positivity) hαj]; linarith
        rw [sub_div]; linarith
      · push Not at hβ1
        have hjj₁ : j = j₁ := hj₁_uniq j hβ1
        have hle1 : (N : ℝ) / α j ≤ (q j : ℝ) := by
          rw [hjj₁]; simpa [hN_eq, mul_div_assoc] using hq_j₁
        have hβ0 : 0 ≤ β j / α j := div_nonneg (hP.beta_nonneg j) hαj.le
        rw [sub_div]; linarith
  have hsum_ceil : (∑ j : Fin k, (⌈((N : ℝ) - β j) / α j⌉₊ : ℤ)) = (N : ℤ) := by
    exact_mod_cast sum_ceil_sub_div_eq_of_partitionsNat hk hpos hP N
  have hsum_rhs : (∑ j : Fin k, (if j = i₀ then q i₀ - 1 else q j)) = (N : ℤ) - 1 := by
    have hsplit : ∀ j : Fin k,
        (if j = i₀ then q i₀ - 1 else q j) = q j - (if j = i₀ then 1 else 0) := fun j ↦ by
      split_ifs with h <;> subst_vars <;> omega
    simp_rw [hsplit, Finset.sum_sub_distrib, hsum_q]; simp
  have hcontra : (N : ℤ) ≤ (N : ℤ) - 1 := by
    have := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm_le j
    rwa [hsum_ceil, hsum_rhs] at this
  omega

/-- **Intercept upper bound**: in any partition $(\alpha, \beta)$ of $\mathbb{N}$ into $k \ge 2$
inhomogeneous Beatty sequences with positive slopes, every intercept satisfies
$\beta_i \le \alpha_i$. -/
theorem beta_le_alpha_of_partitionsNat {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) (i : Fin k) :
    β i ≤ α i := by
  by_contra hlt
  push Not at hlt
  have h1 : 1 < α i := one_lt_of_partitionsNat hk hpos hP i
  let ε : ℝ := (β i - α i) / α i
  have hε : 0 < ε := div_pos (sub_pos.2 hlt) (hpos i)
  refine not_partitionsNat_of_ceil_deficit hk hpos hP i (S := 1) le_rfl hε ?_ (by linarith)
  intro M' q₀ _ happrox hq₀
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a := q₀ - 1) (by omega)
  rw [hm]
  suffices hceil : ⌈(((1 * M' : ℕ) : ℝ) - β i) / α i⌉₊ ≤ m by exact_mod_cast hceil
  rw [Nat.ceil_le]
  have hup := (abs_lt.1 happrox).2
  have hdiv : (((1 * M' : ℕ) : ℝ) - β i) / α i =
      ((1 * M' : ℕ) : ℝ) / α i - 1 - ε := by
    dsimp [ε]; field_simp [(hpos i).ne']; ring
  have hmR : (q₀ : ℝ) - 1 = (m : ℝ) := by
    have : ((q₀ - 1 : ℤ) : ℝ) = (m : ℝ) := by exact_mod_cast hm
    simpa using this
  linarith

/-- **Fractional-part membership characterization**: for any partition $(\alpha, \beta)$ of
$\mathbb{N}$ into $k \ge 2$ inhomogeneous Beatty sequences with positive slopes, every index
$i \in \mathrm{Fin}\,k$, and every positive natural number $N \ge 1$, the integer $N$ belongs to
the range of `inhomogSeq (α i) (β i)` if and only if
$\mathrm{fract}(\beta_i / \alpha_i - N / \alpha_i) < \alpha_i^{-1}$. -/
theorem mem_range_inhomogSeq_iff_fract_lt {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) (i : Fin k) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℤ) ∈ Set.range (inhomogSeq (α i) (β i)) ↔
      Int.fract (β i / α i - (N : ℝ) / α i) < (α i)⁻¹ := by
  have hα : 0 < α i := hpos i
  have hα1 : 1 < α i := one_lt_of_partitionsNat hk hpos hP i
  have hinv_lt : (α i)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα1
  let x : ℝ := β i / α i - (N : ℝ) / α i
  change (N : ℤ) ∈ Set.range (inhomogSeq (α i) (β i)) ↔ Int.fract x < (α i)⁻¹
  have hmul : ∀ t : ℝ, (x + t) * α i = α i * t + β i - (N : ℝ) := fun t ↦ by
    dsimp [x]; field_simp [hα.ne']; ring
  constructor
  · rintro ⟨n, hn⟩
    rw [inhomogSeq, Int.floor_eq_iff] at hn
    push_cast at hn
    have h0 : 0 ≤ x + (n : ℝ) := by
      have : 0 ≤ (x + (n : ℝ)) * α i := by rw [hmul]; linarith [hn.1]
      exact nonneg_of_mul_nonneg_left this hα
    have hlt : x + (n : ℝ) < (α i)⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hα, hmul]; linarith [hn.2]
    have hfl : ⌊x⌋ = -(n : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    rw [Int.fract, hfl]; push_cast; linarith
  · intro hfr
    have hβ_le : β i ≤ α i := beta_le_alpha_of_partitionsNat hk hpos hP i
    have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hx_lt : x < 1 := by
      dsimp [x]
      rw [← sub_div, div_lt_one hα]
      linarith
    have hfl_lt : ⌊x⌋ < 1 := Int.floor_lt.2 (by simpa using hx_lt)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (a := -⌊x⌋) (by omega)
    have hfl_eq : (⌊x⌋ : ℝ) = -(n : ℝ) := by
      have hZ : ⌊x⌋ = -(n : ℤ) := by omega
      exact_mod_cast hZ
    have h0 : 0 ≤ x + (n : ℝ) := by
      have := Int.fract_nonneg x
      rw [Int.fract, hfl_eq] at this
      linarith
    have hlt : x + (n : ℝ) < (α i)⁻¹ := by
      rw [Int.fract, hfl_eq] at hfr
      linarith
    have hlo : 0 ≤ (x + (n : ℝ)) * α i := mul_nonneg h0 hα.le
    have hhi : (x + (n : ℝ)) * α i < 1 := by
      calc (x + (n : ℝ)) * α i < (α i)⁻¹ * α i := mul_lt_mul_of_pos_right hlt hα
        _ = 1 := inv_mul_cancel₀ hα.ne'
    rw [hmul] at hlo hhi
    refine ⟨n, ?_⟩
    rw [inhomogSeq, Int.floor_eq_iff]
    push_cast
    exact ⟨by linarith, by linarith⟩

private lemma div_ne_natCast_of_beta_eq_alpha {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) {i : Fin k} (hβα : β i = α i)
    {L : ℕ} (hL : 1 ≤ L) (m : ℕ) :
    (L : ℝ) / α i ≠ (m : ℝ) := by
  intro heq
  have hm_pos : 1 ≤ m := by
    have hdiv_pos : 0 < (L : ℝ) / α i := div_pos (by exact_mod_cast hL) (hpos i)
    rw [heq] at hdiv_pos
    have : 0 < m := by exact_mod_cast hdiv_pos
    omega
  have h1 : 1 < α i := one_lt_of_partitionsNat hk hpos hP i
  refine not_partitionsNat_of_ceil_deficit hk hpos hP i hL (ε := 1 / 2) (by norm_num) ?_
    (by linarith)
  intro M' q₀ _ happrox hq₀
  have hexact : ((L * M' : ℕ) : ℝ) / α i = ((m * M' : ℕ) : ℝ) := by
    rw [Nat.cast_mul, mul_comm (L : ℝ), mul_div_assoc, heq, Nat.cast_mul, mul_comm]
  rw [hexact] at happrox
  have hq_eq : q₀ = ((m * M' : ℕ) : ℤ) := by
    have hlt : |((m * M' : ℕ) : ℤ) - q₀| < 1 := by
      have hltR : |(((m * M' : ℕ) : ℝ) - (q₀ : ℝ))| < 1 := happrox.trans (by norm_num)
      exact_mod_cast hltR
    rw [abs_lt] at hlt
    omega
  obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (a := q₀ - 1) (by omega)
  rw [hu]
  suffices hceil : ⌈(((L * M' : ℕ) : ℝ) - β i) / α i⌉₊ ≤ u by exact_mod_cast hceil
  rw [Nat.ceil_le, sub_div, hexact, hβα, div_self (hpos i).ne']
  have huR : (q₀ : ℝ) - 1 = (u : ℝ) := by
    have : ((q₀ - 1 : ℤ) : ℝ) = (u : ℝ) := by exact_mod_cast hu
    simpa using this
  have hqR : (q₀ : ℝ) = ((m * M' : ℕ) : ℝ) := by exact_mod_cast hq_eq
  linarith

end PrefixCounting

/-!
## Partition coding word, balancedness, and letter densities
-/

section PartitionWord

/-- The coding word $w : \mathbb{N} \to \mathrm{Fin}\,k$ associated with a Beatty partition
$(\alpha, \beta)$ of $\mathbb{N}$, sending each $m \in \mathbb{N}$ to the index $i$ of the
component sequence containing $m$. -/
noncomputable def partitionWord {k : ℕ} {α β : Fin k → ℝ} (hP : PartitionsNat α β) (m : ℕ) :
    Fin k :=
  Classical.choose (hP.exists_eq m)

/-- Definitional unfolding of `Beatty.partitionWord`. -/
theorem partitionWord_def {k : ℕ} {α β : Fin k → ℝ} (hP : PartitionsNat α β) (m : ℕ) :
    partitionWord hP m = Classical.choose (hP.exists_eq m) :=
  rfl

/-- Every $m \in \mathbb{N}$ lies in the range of the `partitionWord hP m`-th Beatty sequence. -/
theorem exists_inhomogSeq_partitionWord {k : ℕ} {α β : Fin k → ℝ} (hP : PartitionsNat α β)
    (m : ℕ) :
    ∃ n : ℕ, inhomogSeq (α (partitionWord hP m)) (β (partitionWord hP m)) n = (m : ℤ) :=
  Classical.choose_spec (hP.exists_eq m)

/-- Exact characterization of `partitionWord`: `partitionWord hP m = i` holds if and only if $m$
appears in the $i$-th inhomogeneous Beatty sequence. -/
theorem partitionWord_eq_iff {k : ℕ} {α β : Fin k → ℝ} (hP : PartitionsNat α β) (m : ℕ)
    (i : Fin k) :
    partitionWord hP m = i ↔ ∃ n : ℕ, inhomogSeq (α i) (β i) n = (m : ℤ) := by
  constructor
  · rintro rfl
    exact exists_inhomogSeq_partitionWord hP m
  · rintro ⟨n, hin⟩
    obtain ⟨n', hin'⟩ := exists_inhomogSeq_partitionWord hP m
    by_contra hne
    exact Set.disjoint_left.1 (hP.pairwise_disjoint hne) ⟨n', hin'⟩ ⟨n, hin⟩

/-- For $k \ge 2$, positive slopes $\alpha_i > 0$, and $N \ge 1$, the coding word satisfies
`partitionWord hP N = i` if and only if
$\mathrm{fract}(\beta_i / \alpha_i - N / \alpha_i) < \alpha_i^{-1}$. -/
theorem partitionWord_eq_iff_fract_lt {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) (i : Fin k) {N : ℕ} (hN : 1 ≤ N) :
    partitionWord hP N = i ↔ Int.fract (β i / α i - (N : ℝ) / α i) < (α i)⁻¹ := by
  rw [partitionWord_eq_iff, ← Set.mem_range,
    mem_range_inhomogSeq_iff_fract_lt hk hpos hP i hN]

/-- If `inhomogSeq (α i) (β i) n = m`, then `partitionWord hP m = i`. -/
theorem partitionWord_eq_of_inhomogSeq_eq {k : ℕ} {α β : Fin k → ℝ} (hP : PartitionsNat α β)
    {m n : ℕ} {i : Fin k} (hm : inhomogSeq (α i) (β i) n = (m : ℤ)) :
    partitionWord hP m = i :=
  (partitionWord_eq_iff hP m i).2 ⟨n, hm⟩

/-- Evaluating `partitionWord hP` at `(inhomogSeq (α i) (β i) n).natAbs` recovers the sequence
index $i$. -/
theorem partitionWord_inhomogSeq {k : ℕ} {α β : Fin k → ℝ} (hP : PartitionsNat α β) (i : Fin k)
    (n : ℕ) :
    partitionWord hP (inhomogSeq (α i) (β i) n).natAbs = i := by
  refine partitionWord_eq_of_inhomogSeq_eq hP (n := n) ?_
  exact Int.natAbs_of_nonneg (hP.nonneg i n) ▸ Int.toNat_of_nonneg (hP.nonneg i n)

/-- Exact prefix letter count of `partitionWord` on `[0, N)`: for $k \ge 2$ and $\alpha_i > 0$,
the number of $m < N$ with `partitionWord hP m = i` equals $\lceil (N - \beta_i) / \alpha_i
\rceil_+$. -/
theorem card_filter_partitionWord_range {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) (i : Fin k) (N : ℕ) :
    ((Finset.range N).filter fun m ↦ partitionWord hP m = i).card =
      ⌈((N : ℝ) - β i) / α i⌉₊ := by
  classical
  have h1 : 1 ≤ α i := (one_lt_of_partitionsNat hk hpos hP i).le
  have hbij : (Finset.range ⌈((N : ℝ) - β i) / α i⌉₊).card =
      ((Finset.range N).filter fun m ↦ partitionWord hP m = i).card := by
    refine Finset.card_bij (fun n _ ↦ (inhomogSeq (α i) (β i) n).natAbs) ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_range] at hn
      have hlt : inhomogSeq (α i) (β i) n < (N : ℤ) :=
        (inhomogSeq_lt_iff_lt_ceil (hpos i) (β i) N n).2 hn
      have hnn := hP.nonneg i n
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, partitionWord_inhomogSeq hP i n⟩
    · intro n₁ _ n₂ _ hEq
      have hnn₁ := hP.nonneg i n₁
      have hnn₂ := hP.nonneg i n₂
      exact injective_inhomogSeq h1 (β i) (by omega)
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_range, partitionWord_eq_iff] at hm
      obtain ⟨hmN, n, hin⟩ := hm
      refine ⟨n, ?_, ?_⟩
      · rw [Finset.mem_range]
        exact (inhomogSeq_lt_iff_lt_ceil (hpos i) (β i) N n).1 (hin ▸ Nat.cast_lt.2 hmN)
      · rw [hin]
        exact Int.natAbs_natCast m
  simpa using hbij.symm

private lemma card_filter_partitionWord_shift {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) (i : Fin k) (a L : ℕ) :
    ((Finset.range L).filter fun j ↦ partitionWord hP (a + j) = i).card +
      ⌈((a : ℝ) - β i) / α i⌉₊ = ⌈(((a + L : ℕ) : ℝ) - β i) / α i⌉₊ := by
  classical
  have h1 := card_filter_partitionWord_range hk hpos hP i a
  have h2 := card_filter_partitionWord_range hk hpos hP i (a + L)
  rw [← h1, ← h2]
  simp only [Finset.card_filter]
  have hsplit :=
    Finset.sum_range_add (fun m ↦ if partitionWord hP m = i then (1 : ℕ) else 0) a L
  omega

private lemma natCast_natCeil_eq_intCeil_of_gt_neg_one {x : ℝ} (hx : -1 < x) :
    (⌈x⌉₊ : ℤ) = ⌈x⌉ := by
  by_cases hx0 : 0 ≤ x
  · exact Int.natCast_ceil_eq_ceil hx0
  · push Not at hx0
    have hnat : ⌈x⌉₊ = 0 := Nat.ceil_eq_zero.2 hx0.le
    have hint_le : ⌈x⌉ ≤ 0 := Int.ceil_le.2 (by simpa using hx0.le)
    have hint_gt : -1 < ⌈x⌉ := Int.lt_ceil.2 (by simpa using hx)
    rw [hnat]
    omega

private lemma slice_count_bounds_int {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) (i : Fin k) (a : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    ⌊(L : ℝ) / α i⌋ ≤
        (((Finset.range L).filter fun j ↦ partitionWord hP (a + j) = i).card : ℤ) ∧
      (((Finset.range L).filter fun j ↦ partitionWord hP (a + j) = i).card : ℤ) ≤
        ⌊(L : ℝ) / α i⌋ + 1 := by
  classical
  let c : ℤ := (((Finset.range L).filter fun j ↦ partitionWord hP (a + j) = i).card : ℤ)
  let δ : ℝ := (L : ℝ) / α i
  change ⌊δ⌋ ≤ c ∧ c ≤ ⌊δ⌋ + 1
  have hshift :
      c = (⌈(((a + L : ℕ) : ℝ) - β i) / α i⌉₊ : ℤ) - (⌈((a : ℝ) - β i) / α i⌉₊ : ℤ) := by
    have h := card_filter_partitionWord_shift hk hpos hP i a L
    have hZ : c + (⌈((a : ℝ) - β i) / α i⌉₊ : ℤ) =
        (⌈(((a + L : ℕ) : ℝ) - β i) / α i⌉₊ : ℤ) := by
      dsimp [c]
      exact_mod_cast h
    linarith
  have hδ_pos : 0 < δ := div_pos (by exact_mod_cast hL) (hpos i)
  have hβ_le : β i ≤ α i := beta_le_alpha_of_partitionsNat hk hpos hP i
  let xa : ℝ := ((a : ℝ) - β i) / α i
  have hxaL_eq : (((a + L : ℕ) : ℝ) - β i) / α i = xa + δ := by
    dsimp [xa, δ]; push_cast; ring
  by_cases hcorner : β i = α i ∧ a = 0
  · rcases hcorner with ⟨hβ_eq, rfl⟩
    have hxa_val : xa = -1 := by
      dsimp [xa]
      rw [Nat.cast_zero, zero_sub, hβ_eq, neg_div_self (hpos i).ne']
    have hceil0 : ⌈xa⌉₊ = 0 := hxa_val ▸ Nat.ceil_eq_zero.2 (by norm_num)
    have hxaL_gt : -1 < xa + δ := by linarith
    have hc_eq2 : c = ⌈δ⌉ - 1 := by
      rw [hshift, hxaL_eq, hceil0, Nat.cast_zero, sub_zero,
        natCast_natCeil_eq_intCeil_of_gt_neg_one hxaL_gt, hxa_val]
      have : -1 + δ = δ + ((-1 : ℤ) : ℝ) := by push_cast; ring
      rw [this, Int.ceil_add_intCast]
      ring
    have hnot_int : (⌊δ⌋ : ℝ) ≠ δ := by
      intro hEq
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 hδ_pos.le)
      have hmR : (m : ℝ) = δ := by rw [← hEq, hm]; rfl
      exact div_ne_natCast_of_beta_eq_alpha hk hpos hP hβ_eq hL m hmR.symm
    have hfl_lt : (⌊δ⌋ : ℝ) < δ := lt_of_le_of_ne (Int.floor_le δ) hnot_int
    have hceil_eq : ⌈δ⌉ = ⌊δ⌋ + 1 := by
      refine le_antisymm (Int.ceil_le.2 (by simpa using (Int.lt_floor_add_one δ).le)) ?_
      have : ⌊δ⌋ < ⌈δ⌉ := Int.lt_ceil.2 hfl_lt
      omega
    rw [hc_eq2, hceil_eq]
    exact ⟨by omega, by omega⟩
  · have hxa_gt : -1 < xa := by
      dsimp [xa]
      rw [lt_div_iff₀ (hpos i)]
      rcases lt_or_eq_of_le hβ_le with hβ_lt | hβ_eq
      · have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        linarith
      · have ha_pos : 1 ≤ a := by
          rcases Nat.eq_zero_or_pos a with rfl | hpos_a
          · exact False.elim (hcorner ⟨hβ_eq, rfl⟩)
          · exact hpos_a
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
        linarith
    have hxaL_gt : -1 < xa + δ := by linarith
    have hc_eq : c = ⌈xa + δ⌉ - ⌈xa⌉ := by
      rw [hshift, hxaL_eq, natCast_natCeil_eq_intCeil_of_gt_neg_one hxaL_gt,
        natCast_natCeil_eq_intCeil_of_gt_neg_one hxa_gt]
    have h1 : xa + δ ≤ (⌈xa + δ⌉ : ℝ) := Int.le_ceil _
    have h2 : (⌈xa + δ⌉ : ℝ) < xa + δ + 1 := Int.ceil_lt_add_one _
    have h3 : xa ≤ (⌈xa⌉ : ℝ) := Int.le_ceil _
    have h4 : (⌈xa⌉ : ℝ) < xa + 1 := Int.ceil_lt_add_one _
    have hfl1 : (⌊δ⌋ : ℝ) ≤ δ := Int.floor_le δ
    have hfl2 : δ < (⌊δ⌋ : ℝ) + 1 := Int.lt_floor_add_one δ
    have hloR : (⌊δ⌋ : ℝ) - 1 < (c : ℝ) := by rw [hc_eq, Int.cast_sub]; linarith
    have hhiR : (c : ℝ) < (⌊δ⌋ : ℝ) + 2 := by rw [hc_eq, Int.cast_sub]; linarith
    have hloZ : ⌊δ⌋ - 1 < c := by exact_mod_cast hloR
    have hhiZ : c < ⌊δ⌋ + 2 := by exact_mod_cast hhiR
    exact ⟨by omega, by omega⟩

/-- **Balancedness of the Beatty partition word**: for $k \ge 2$, $\alpha_i > 0$, any letter
$i \in \mathrm{Fin}\,k$, and any two windows $[a, a + L)$ and $[b, b + L)$ of equal length $L$,
the counts of occurrences of $i$ in `partitionWord hP` differ by at most $1$. -/
theorem abs_card_filter_partitionWord_sub_le_one {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) (i : Fin k) (a b L : ℕ) :
    |(((Finset.range L).filter fun j ↦ partitionWord hP (a + j) = i).card : ℤ) -
      (((Finset.range L).filter fun j ↦ partitionWord hP (b + j) = i).card : ℤ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · obtain ⟨ha1, ha2⟩ := slice_count_bounds_int hk hpos hP i a hL
    obtain ⟨hb1, hb2⟩ := slice_count_bounds_int hk hpos hP i b hL
    rw [abs_le]
    exact ⟨by omega, by omega⟩

/-- Natural-number form of the balancedness bound for `partitionWord hP`: in any two windows of
equal length $L$, the occurrence count of $i$ in `[a, a + L)` is at most $1$ plus that in
`[b, b + L)`. -/
theorem card_filter_partitionWord_le_add_one {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) (i : Fin k) (a b L : ℕ) :
    ((Finset.range L).filter fun j ↦ partitionWord hP (a + j) = i).card ≤
      ((Finset.range L).filter fun j ↦ partitionWord hP (b + j) = i).card + 1 := by
  have h := abs_card_filter_partitionWord_sub_le_one hk hpos hP i a b L
  rw [abs_le] at h
  omega

/-- **Asymptotic letter density of `partitionWord`**: for $k \ge 2$ and $\alpha_i > 0$, the
proportion of $m \in [0, L)$ with `partitionWord hP m = i` converges to $\alpha_i^{-1}$ as
$L \to \infty$. -/
theorem tendsto_card_filter_partitionWord_div {k : ℕ} (hk : 2 ≤ k) {α β : Fin k → ℝ}
    (hpos : ∀ i, 0 < α i) (hP : PartitionsNat α β) (i : Fin k) :
    Filter.Tendsto
      (fun L : ℕ ↦
        (((Finset.range L).filter fun m ↦ partitionWord hP m = i).card : ℝ) / (L : ℝ))
      Filter.atTop (nhds (α i)⁻¹) := by
  let lo : ℕ → ℝ := fun L ↦ (α i)⁻¹ - (β i / α i) / (L : ℝ)
  let hi : ℕ → ℝ := fun L ↦ (α i)⁻¹ + (1 - β i / α i) / (L : ℝ)
  have hlo_lim : Filter.Tendsto lo Filter.atTop (nhds (α i)⁻¹) := by
    simpa [lo, sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (β i / α i))
  have hhi_lim : Filter.Tendsto hi Filter.atTop (nhds (α i)⁻¹) := by
    simpa [hi, add_zero] using
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 - β i / α i))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    rw [card_filter_partitionWord_range hk hpos hP i L]
    have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hle : ((L : ℝ) - β i) / α i ≤ (⌈((L : ℝ) - β i) / α i⌉₊ : ℝ) := Nat.le_ceil _
    have hdiv := div_le_div_of_nonneg_right hle hLR.le
    have heq : (((L : ℝ) - β i) / α i) / (L : ℝ) = lo L := by
      dsimp [lo]
      field_simp [hLR.ne', (hpos i).ne']
    rwa [heq] at hdiv
  · filter_upwards [Filter.eventually_ge_atTop (⌈β i⌉₊ + 1)] with L hL
    rw [card_filter_partitionWord_range hk hpos hP i L]
    have hLR : (0 : ℝ) < (L : ℝ) := by
      have : 1 ≤ L := by omega
      exact_mod_cast this
    have hβL : β i ≤ (L : ℝ) := by
      have h1 : β i ≤ (⌈β i⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈β i⌉₊ : ℝ) ≤ (L : ℝ) := by
        have : ⌈β i⌉₊ ≤ L := by omega
        exact_mod_cast this
      linarith
    have hx0 : 0 ≤ ((L : ℝ) - β i) / α i := div_nonneg (sub_nonneg.2 hβL) (hpos i).le
    have hle : (⌈((L : ℝ) - β i) / α i⌉₊ : ℝ) ≤ ((L : ℝ) - β i) / α i + 1 :=
      (Nat.ceil_lt_add_one hx0).le
    have hdiv := div_le_div_of_nonneg_right hle hLR.le
    have heq : (((L : ℝ) - β i) / α i + 1) / (L : ℝ) = hi L := by
      dsimp [hi]
      field_simp [hLR.ne', (hpos i).ne']
      ring
    rwa [heq] at hdiv

end PartitionWord

/-!
## Fraenkel's `(k, 2)`-power Beatty partition and Fraenkel's Conjecture
-/

section FraenkelConjecture

/-- Fraenkel's $(k, 2)$-power slope tuple $\alpha_i = (2^k - 1) / 2^{k - 1 - i}$ for
$i \in \mathrm{Fin}\,k$. -/
noncomputable def twoPowerSlope (k : ℕ) (i : Fin k) : ℝ :=
  ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ (k - 1 - (i : ℕ))

/-- Fraenkel's symmetric half-slope intercept tuple $\beta_i = \alpha_i / 2$ associated with
`twoPowerSlope k`. -/
noncomputable def twoPowerHalfIntercept (k : ℕ) (i : Fin k) : ℝ :=
  twoPowerSlope k i / 2

/-- Definitional unfolding of `Beatty.twoPowerSlope`. -/
theorem twoPowerSlope_def (k : ℕ) (i : Fin k) :
    twoPowerSlope k i = ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ (k - 1 - (i : ℕ)) :=
  rfl

/-- Definitional unfolding of `Beatty.twoPowerHalfIntercept`. -/
theorem twoPowerHalfIntercept_def (k : ℕ) (i : Fin k) :
    twoPowerHalfIntercept k i = twoPowerSlope k i / 2 :=
  rfl

/-- Every entry of `twoPowerSlope k` is strictly positive. -/
theorem twoPowerSlope_pos {k : ℕ} (i : Fin k) : 0 < twoPowerSlope k i := by
  rw [twoPowerSlope]
  have hk : 1 ≤ k := Nat.zero_lt_of_lt i.isLt
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast this
  exact div_pos (by linarith) (by positivity)

/-- `twoPowerSlope k` is strictly increasing on `Fin k`. -/
theorem strictMono_twoPowerSlope (k : ℕ) : StrictMono (twoPowerSlope k) := by
  intro i j hij
  rw [twoPowerSlope, twoPowerSlope]
  have hk : 1 ≤ k := Nat.zero_lt_of_lt i.isLt
  have hpow_k : (1 : ℝ) < (2 : ℝ) ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hR : (2 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast this
    linarith
  have hexp : k - 1 - (j : ℕ) < k - 1 - (i : ℕ) := by
    have hi := i.isLt
    have hj := j.isLt
    have hij_val : (i : ℕ) < (j : ℕ) := hij
    omega
  have hden : (2 : ℝ) ^ (k - 1 - (j : ℕ)) < (2 : ℝ) ^ (k - 1 - (i : ℕ)) := by
    have : 2 ^ (k - 1 - (j : ℕ)) < 2 ^ (k - 1 - (i : ℕ)) :=
      Nat.pow_lt_pow_right (by norm_num) hexp
    exact_mod_cast this
  exact div_lt_div_of_pos_left (by linarith) (by positivity) hden

private lemma inhomogSeq_twoPowerSlope_formula {k : ℕ} (i : Fin k) (n : ℕ) :
    inhomogSeq (twoPowerSlope k i) (twoPowerHalfIntercept k i) n =
      (((n / 2 ^ (k - 1 - (i : ℕ))) * (2 ^ k - 1) +
        ((2 * (n % 2 ^ (k - 1 - (i : ℕ))) + 1) * 2 ^ (i : ℕ) - 1) : ℕ) : ℤ) := by
  let e : ℕ := k - 1 - (i : ℕ)
  let q : ℕ := n / 2 ^ e
  let r : ℕ := n % 2 ^ e
  have he_add : e + (i : ℕ) + 1 = k := by
    have hi := i.isLt; dsimp [e]; omega
  have h2e_pos : 0 < 2 ^ e := Nat.pow_pos (by norm_num)
  have hr_lt : r < 2 ^ e := Nat.mod_lt n h2e_pos
  have hn_eq : n = q * 2 ^ e + r := by
    dsimp [q, r]; linarith [Nat.div_add_mod n (2 ^ e)]
  have hk_pos : 1 ≤ k := Nat.zero_lt_of_lt i.isLt
  have h2k_ge : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_pos
  have hprod_ge : 1 ≤ (2 * r + 1) * 2 ^ (i : ℕ) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by norm_num))
  let M : ℕ := q * (2 ^ k - 1) + ((2 * r + 1) * 2 ^ (i : ℕ) - 1)
  change inhomogSeq (twoPowerSlope k i) (twoPowerHalfIntercept k i) n = (M : ℤ)
  rw [inhomogSeq, twoPowerHalfIntercept, twoPowerSlope, Int.floor_eq_iff]
  have hpow_split : (2 : ℝ) ^ k = (2 : ℝ) ^ e * (2 * (2 : ℝ) ^ (i : ℕ)) := by
    conv_lhs => rw [← he_add]
    rw [pow_add, pow_add, pow_one]
    ring
  have h2eR_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hMR : (M : ℝ) = (q : ℝ) * ((2 : ℝ) ^ k - 1) +
      ((2 * (r : ℝ) + 1) * (2 : ℝ) ^ (i : ℕ) - 1) := by
    dsimp [M]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hprod_ge]
    push_cast; ring
  have hnR : (n : ℝ) = (q : ℝ) * (2 : ℝ) ^ e + (r : ℝ) := by
    conv_lhs => rw [hn_eq]
    push_cast; ring
  have hval : ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ e * (n : ℝ) +
      ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ e / 2 =
      (M : ℝ) + (1 - (2 * (r : ℝ) + 1) / (2 * (2 : ℝ) ^ e)) := by
    rw [hMR, hnR, hpow_split]
    field_simp [h2eR_pos.ne']
    ring
  rw [hval]
  have hrR_lt : 2 * (r : ℝ) + 1 < 2 * (2 : ℝ) ^ e := by
    have hnat : 2 * r + 1 < 2 * 2 ^ e := by omega
    exact_mod_cast hnat
  have hdiv_pos : 0 < (2 * (r : ℝ) + 1) / (2 * (2 : ℝ) ^ e) := by positivity
  have hdiv_lt : (2 * (r : ℝ) + 1) / (2 * (2 : ℝ) ^ e) < 1 :=
    (div_lt_one (by positivity)).2 hrR_lt
  push_cast
  exact ⟨by linarith, by linarith⟩

private lemma exists_odd_mul_two_pow :
    ∀ (k x : ℕ), 1 ≤ x → x < 2 ^ k → ∃ a < k, ∃ r < 2 ^ (k - 1 - a), x = (2 * r + 1) * 2 ^ a
  | 0, x, hx1, hxk => by simp at hxk; omega
  | k + 1, x, hx1, hxk => by
    rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
    · have hy1 : 1 ≤ y := by omega
      have hyk : y < 2 ^ k := by rw [pow_succ'] at hxk; omega
      obtain ⟨a, ha, r, hr, rfl⟩ := exists_odd_mul_two_pow k y hy1 hyk
      refine ⟨a + 1, Nat.succ_lt_succ ha, r, ?_, ?_⟩
      · rwa [show k + 1 - 1 - (a + 1) = k - 1 - a by omega]
      · rw [pow_succ]; ring
    · refine ⟨0, Nat.succ_pos k, y, ?_, by simp⟩
      rw [Nat.add_sub_cancel, Nat.sub_zero]
      rw [pow_succ'] at hxk
      omega

private lemma odd_mul_two_pow_unique :
    ∀ {a₁ a₂ r₁ r₂ : ℕ}, (2 * r₁ + 1) * 2 ^ a₁ = (2 * r₂ + 1) * 2 ^ a₂ → a₁ = a₂ ∧ r₁ = r₂
  | 0, 0, r₁, r₂, h => by simp at h; exact ⟨rfl, by omega⟩
  | 0, a₂ + 1, r₁, r₂, h => by
    have h2 : 2 * r₁ + 1 = 2 * ((2 * r₂ + 1) * 2 ^ a₂) := by
      simpa [pow_succ] using h.trans (by ring)
    omega
  | a₁ + 1, 0, r₁, r₂, h => by
    have h2 : 2 * ((2 * r₁ + 1) * 2 ^ a₁) = 2 * r₂ + 1 := by
      have h' : (2 * r₁ + 1) * (2 ^ a₁ * 2) = 2 * r₂ + 1 := by simpa [pow_succ] using h
      linarith
    omega
  | a₁ + 1, a₂ + 1, r₁, r₂, h => by
    have h' : (2 * r₁ + 1) * 2 ^ a₁ = (2 * r₂ + 1) * 2 ^ a₂ := by
      refine Nat.mul_right_cancel (by norm_num : 0 < 2) ?_
      simpa [pow_succ, mul_assoc] using h
    obtain ⟨rfl, rfl⟩ := odd_mul_two_pow_unique h'
    exact ⟨rfl, rfl⟩

/-- **Fraenkel's $(k, 2)$-power Beatty partition**: for every $k > 0$, `twoPowerSlope k` and
`twoPowerHalfIntercept k` partition $\mathbb{N}$. -/
theorem partitionsNat_twoPowerSlope {k : ℕ} (hk : 0 < k) :
    PartitionsNat (twoPowerSlope k) (twoPowerHalfIntercept k) := by
  refine partitionsNat_of_existsUnique (fun i n ↦ ?_) (fun m ↦ ?_)
  · rw [inhomogSeq_twoPowerSlope_formula]
    exact Nat.cast_nonneg _
  · let P : ℕ := 2 ^ k - 1
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hP_pos : 0 < P := by dsimp [P]; omega
    let q : ℕ := m / P
    let u : ℕ := m % P
    have hu_lt : u < P := Nat.mod_lt m hP_pos
    have hm_decomp : m = q * P + u := by dsimp [q, u]; linarith [Nat.div_add_mod m P]
    have hu1_lt : u + 1 < 2 ^ k := by dsimp [P] at hu_lt; omega
    obtain ⟨a, ha, r, hr, hu_fac⟩ := exists_odd_mul_two_pow k (u + 1) (Nat.succ_pos u) hu1_lt
    let i : Fin k := ⟨a, ha⟩
    let n : ℕ := q * 2 ^ (k - 1 - a) + r
    have h2e_pos : 0 < 2 ^ (k - 1 - a) := Nat.pow_pos (by norm_num)
    have hn_div : n / 2 ^ (k - 1 - a) = q := by
      dsimp [n]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ h2e_pos, Nat.div_eq_of_lt hr, zero_add]
    have hn_mod : n % 2 ^ (k - 1 - a) = r := by
      dsimp [n]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have hin : inhomogSeq (twoPowerSlope k i) (twoPowerHalfIntercept k i) n = (m : ℤ) := by
      rw [inhomogSeq_twoPowerSlope_formula]
      dsimp only [i]
      rw [hn_div, hn_mod, ← hu_fac]
      exact_mod_cast hm_decomp.symm
    refine ⟨(i, n), hin, ?_⟩
    rintro ⟨i', n'⟩ hin'
    rw [inhomogSeq_twoPowerSlope_formula] at hin'
    have hnat_eq :
        (n' / 2 ^ (k - 1 - (i' : ℕ))) * P +
          ((2 * (n' % 2 ^ (k - 1 - (i' : ℕ))) + 1) * 2 ^ (i' : ℕ) - 1) = m :=
      Int.ofNat.inj hin'
    let q' : ℕ := n' / 2 ^ (k - 1 - (i' : ℕ))
    let r' : ℕ := n' % 2 ^ (k - 1 - (i' : ℕ))
    have hr'_lt : r' < 2 ^ (k - 1 - (i' : ℕ)) := Nat.mod_lt n' (Nat.pow_pos (by norm_num))
    have hprod'_le : (2 * r' + 1) * 2 ^ (i' : ℕ) ≤ 2 ^ k - 2 ^ (i' : ℕ) := by
      have hexp : (k - 1 - (i' : ℕ)) + (i' : ℕ) + 1 = k := by have := i'.isLt; omega
      have hr1 : 2 * r' + 1 ≤ 2 * 2 ^ (k - 1 - (i' : ℕ)) - 1 := by omega
      have hmul := Nat.mul_le_mul_right (2 ^ (i' : ℕ)) hr1
      have hpow_eq : 2 * 2 ^ (k - 1 - (i' : ℕ)) * 2 ^ (i' : ℕ) = 2 ^ k := by
        conv_rhs => rw [← hexp]
        rw [pow_succ, pow_add]; ring
      rw [Nat.sub_mul, one_mul, hpow_eq] at hmul
      exact hmul
    have h2i_pos : 1 ≤ 2 ^ (i' : ℕ) := Nat.pow_pos (by norm_num)
    let u' : ℕ := (2 * r' + 1) * 2 ^ (i' : ℕ) - 1
    have hu'_lt : u' < P := by dsimp [u', P]; omega
    have hm_eq' : q' * P + u' = q * P + u := by
      change q' * P + u' = m at hnat_eq; omega
    have hq_eq : q' = q := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (q' + 1) * P ≤ q * P := Nat.mul_le_mul_right P hlt
        have : q' * P + P ≤ q * P := by linarith
        omega
      · have : (q + 1) * P ≤ q' * P := Nat.mul_le_mul_right P hgt
        have : q * P + P ≤ q' * P := by linarith
        omega
    have hu_eq : u' = u := by rw [hq_eq] at hm_eq'; omega
    have hfac_eq : (2 * r' + 1) * 2 ^ (i' : ℕ) = (2 * r + 1) * 2 ^ a := by
      have hpos' : 1 ≤ (2 * r' + 1) * 2 ^ (i' : ℕ) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by norm_num))
      dsimp [u'] at hu_eq; omega
    obtain ⟨hai', hri'⟩ := odd_mul_two_pow_unique hfac_eq
    have hi_eq : i' = i := Fin.ext hai'
    have hn_eq : n' = n := by
      have hn' : n' = q' * 2 ^ (k - 1 - (i' : ℕ)) + r' := by
        dsimp [q', r']; linarith [Nat.div_add_mod n' (2 ^ (k - 1 - (i' : ℕ)))]
      rw [hn', hq_eq, hai', hri']
    exact Prod.ext hi_eq hn_eq

/-- **Fraenkel's conjecture at multiplicity $k$**: every partition $(\alpha, \beta)$ of
$\mathbb{N}$ into $k$ inhomogeneous Beatty sequences with strictly increasing positive slopes
$0 < \alpha_0 < \dots < \alpha_{k - 1}$ has $\alpha = \mathrm{twoPowerSlope}\,k$. -/
def FraenkelConjectureAt (k : ℕ) : Prop :=
  ∀ (α β : Fin k → ℝ),
    StrictMono α → (∀ i, 0 < α i) → PartitionsNat α β → α = twoPowerSlope k

/-- **Fraenkel's conjecture**: `FraenkelConjectureAt k` holds for every $k \ge 3$. -/
def FraenkelConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → FraenkelConjectureAt k

/-- Definitional unfolding of `Beatty.FraenkelConjectureAt`. -/
theorem fraenkelConjectureAt_def (k : ℕ) :
    FraenkelConjectureAt k ↔
      ∀ (α β : Fin k → ℝ),
        StrictMono α → (∀ i, 0 < α i) → PartitionsNat α β → α = twoPowerSlope k :=
  Iff.rfl

/-- Definitional unfolding of `Beatty.FraenkelConjecture`. -/
theorem fraenkelConjecture_def :
    FraenkelConjecture ↔ ∀ k : ℕ, 3 ≤ k → FraenkelConjectureAt k :=
  Iff.rfl

private lemma inhomogSeq_sub_one_eq_natSeq_succ {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    inhomogSeq r (r - 1) n = (natSeq r (n + 1) : ℤ) - 1 := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hcast : r * (n : ℝ) + (r - 1) = ((n + 1 : ℕ) : ℝ) * r + ((-1 : ℤ) : ℝ) := by
    push_cast; ring
  rw [inhomogSeq, hcast, Int.floor_add_intCast, natSeq_eq_beattySeq hr0 (n + 1), beattySeq]
  push_cast; ring

/-- **Sharpness witness at $k = 2$**: the golden-ratio slopes $\alpha = (\varphi, \varphi^2)$ and
intercepts $\beta = (\varphi - 1, \varphi^2 - 1)$ satisfy $0 < \alpha_0 < \alpha_1$, partition
$\mathbb{N}$, and have irrational entries, showing that $k \ge 3$ is indispensable in both
Graham's rationality theorem and Fraenkel's conjecture. -/
theorem exists_irrational_partitionsNat_two :
    ∃ α β : Fin 2 → ℝ,
      StrictMono α ∧ (∀ i, 0 < α i) ∧ PartitionsNat α β ∧ ∀ i, Irrational (α i) := by
  let α : Fin 2 → ℝ := ![Real.goldenRatio, Real.goldenRatio ^ 2]
  let β : Fin 2 → ℝ := ![Real.goldenRatio - 1, Real.goldenRatio ^ 2 - 1]
  have hα0 : fraenkelAlpha 1 = Real.goldenRatio := fraenkelAlpha_one
  have hα1 : fraenkelBeta 1 = Real.goldenRatio ^ 2 := fraenkelBeta_one
  have hφ_gt : 1 < Real.goldenRatio := hα0 ▸ one_lt_fraenkelAlpha 1
  have hφ2_gt : 1 < Real.goldenRatio ^ 2 := hα1 ▸ one_lt_fraenkelBeta 1
  have hrs : Real.goldenRatio.HolderConjugate (Real.goldenRatio ^ 2) := by
    simpa [hα0, hα1] using holderConjugate_fraenkel 1
  have hirr0 : Irrational Real.goldenRatio := hα0 ▸ irrational_fraenkelAlpha le_rfl
  have hirr1 : Irrational (Real.goldenRatio ^ 2) := hα1 ▸ irrational_fraenkelBeta le_rfl
  refine ⟨α, β, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢
  · intro i
    fin_cases i <;> dsimp [α] <;> linarith
  · refine partitionsNat_of_existsUnique ?_ ?_
    · intro i n
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, α, β]
        rw [inhomogSeq_sub_one_eq_natSeq_succ hφ_gt.le n]
        have hpos : 0 < natSeq Real.goldenRatio (n + 1) := natSeq_pos hφ_gt.le (Nat.add_one_pos n)
        omega
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, α, β]
        rw [inhomogSeq_sub_one_eq_natSeq_succ hφ2_gt.le n]
        have hpos : 0 < natSeq (Real.goldenRatio ^ 2) (n + 1) :=
          natSeq_pos hφ2_gt.le (Nat.add_one_pos n)
        omega
    · intro m
      obtain ⟨idx, ⟨hidx_pos, hor⟩, huniq⟩ :=
        existsUnique_natSeq_pos hrs hirr0 (Nat.succ_pos m)
      let n : ℕ := idx - 1
      have hn_succ : n + 1 = idx := Nat.sub_add_cancel hidx_pos
      rcases hor with h0 | h1
      · refine ⟨(0, n), ?_, ?_⟩
        · simp only [Matrix.cons_val_zero, α, β]
          rw [inhomogSeq_sub_one_eq_natSeq_succ hφ_gt.le n, hn_succ, h0]; omega
        · rintro ⟨i', n'⟩ hi'
          fin_cases i'
          · simp only [Fin.zero_eta, Matrix.cons_val_zero, α, β] at hi'
            rw [inhomogSeq_sub_one_eq_natSeq_succ hφ_gt.le n'] at hi'
            have hnat : natSeq Real.goldenRatio (n' + 1) = m + 1 := by omega
            have hidx_eq : n' + 1 = idx := huniq (n' + 1) ⟨Nat.add_one_pos n', Or.inl hnat⟩
            exact Prod.ext rfl (by omega)
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, α, β] at hi'
            rw [inhomogSeq_sub_one_eq_natSeq_succ hφ2_gt.le n'] at hi'
            have hnat : natSeq (Real.goldenRatio ^ 2) (n' + 1) = m + 1 := by omega
            exact False.elim (Set.disjoint_left.1 (disjoint_natSeq_pos hrs hirr0)
              ⟨idx, hidx_pos, h0⟩ ⟨n' + 1, Nat.add_one_pos n', hnat⟩)
      · refine ⟨(1, n), ?_, ?_⟩
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, α, β]
          rw [inhomogSeq_sub_one_eq_natSeq_succ hφ2_gt.le n, hn_succ, h1]; omega
        · rintro ⟨i', n'⟩ hi'
          fin_cases i'
          · simp only [Fin.zero_eta, Matrix.cons_val_zero, α, β] at hi'
            rw [inhomogSeq_sub_one_eq_natSeq_succ hφ_gt.le n'] at hi'
            have hnat : natSeq Real.goldenRatio (n' + 1) = m + 1 := by omega
            exact False.elim (Set.disjoint_left.1 (disjoint_natSeq_pos hrs hirr0)
              ⟨n' + 1, Nat.add_one_pos n', hnat⟩ ⟨idx, hidx_pos, h1⟩)
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, α, β] at hi'
            rw [inhomogSeq_sub_one_eq_natSeq_succ hφ2_gt.le n'] at hi'
            have hnat : natSeq (Real.goldenRatio ^ 2) (n' + 1) = m + 1 := by omega
            have hidx_eq : n' + 1 = idx := huniq (n' + 1) ⟨Nat.add_one_pos n', Or.inr hnat⟩
            exact Prod.ext rfl (by omega)
  · intro i
    fin_cases i
    · simpa [α] using hirr0
    · simpa [α] using hirr1

/-- Fraenkel's conjecture fails at $k = 2$: `¬ FraenkelConjectureAt 2`. -/
theorem not_fraenkelConjectureAt_two : ¬ FraenkelConjectureAt 2 := by
  intro hF
  obtain ⟨α, β, hmono, hpos, hP, hirr⟩ := exists_irrational_partitionsNat_two
  have hEq := hF α β hmono hpos hP
  have hval : α 0 = (3 : ℝ) / 2 := by
    rw [hEq, twoPowerSlope]
    norm_num
  exact hirr 0 ⟨3 / 2, by norm_num [hval]⟩

end FraenkelConjecture

end Beatty
