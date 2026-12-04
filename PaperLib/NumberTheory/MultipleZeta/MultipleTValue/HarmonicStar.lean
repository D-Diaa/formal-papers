module

public import PaperLib.NumberTheory.MultipleZeta.MultipleTValue.Basic

import PaperLib.NumberTheory.MultipleZeta.EulerSum

/-!
# Finite, Interval, and Shifted Multiple $t$-Harmonic Star Sums

This module develops finite multiple $t$-harmonic star sums $t_n^\star(\boldsymbol{s})$, interval
multiple $t$-harmonic star sums $t_{n,m}^\star(\boldsymbol{s})$, and shifted infinite multiple
$t$-star tail sums $t_{\infty,m}^\star(\boldsymbol{s})$ atop
`PaperLib.MultipleTValue.multipleTValueStar` from
`PaperLib.NumberTheory.MultipleZeta.MultipleTValue.Basic`, following:
* boundary evaluations at the empty index and $n = 0, 1$, lower-endpoint identifications at
  $m = 1$, and nonnegativity for $m \ge 1$;
* upper-endpoint step recurrences for finite and interval multiple $t$-harmonic star sums,
  including leading blocks $\{2\}^a$;
* arbitrary-depth summability of shifted tail sums $t_{\infty,m}^\star(\boldsymbol{s})$ and
  monotone convergence of $t_n^\star(\boldsymbol{s}) \to t^\star(\boldsymbol{s})$ and
  $t_{n,m}^\star(\boldsymbol{s}) \to t_{\infty,m}^\star(\boldsymbol{s})$ for admissible weights.

## Main declarations

- `PaperLib.MultipleTValue.multipleTHarmonicStar`,
  `PaperLib.MultipleTValue.multipleTHarmonicStarIcc`,
  `PaperLib.MultipleTValue.multipleTValueStarFrom`: finite, interval, and shifted multiple
  $t$-harmonic star sums
- `PaperLib.MultipleTValue.multipleTHarmonicStarIcc_cons`,
  `PaperLib.MultipleTValue.multipleTHarmonicStar_cons`,
  `PaperLib.MultipleTValue.multipleTHarmonicStarIcc_replicate_two`,
  `PaperLib.MultipleTValue.multipleTHarmonicStar_replicate_two`,
  `PaperLib.MultipleTValue.multipleTHarmonicStar_replicate_two_append_cons`: upper-endpoint step
  recurrences
- `PaperLib.MultipleTValue.summable_multipleTValueStarFrom`,
  `PaperLib.MultipleTValue.monotone_multipleTHarmonicStar`,
  `PaperLib.MultipleTValue.tendsto_multipleTHarmonicStar`,
  `PaperLib.MultipleTValue.multipleTHarmonicStar_le_multipleTValueStar`,
  `PaperLib.MultipleTValue.monotone_multipleTHarmonicStarIcc`,
  `PaperLib.MultipleTValue.tendsto_multipleTHarmonicStarIcc`,
  `PaperLib.MultipleTValue.multipleTHarmonicStarIcc_le_multipleTValueStarFrom`: arbitrary-depth
  summability and monotone convergence

## References

- M. E. Hoffman, *An odd variant of multiple zeta values*, Commun. Number Theory Phys. **13**
  (2019), no. 3, 529--567, doi:10.4310/cntp.2019.v13.n3.a2.
- K. Ihara, J. Kajikawa, Y. Ohno, and J. Okuda, *Multiple zeta values vs. multiple zeta-star
  values*, J. Algebra **332** (2011), no. 1, 187--208, doi:10.1016/j.jalgebra.2010.12.029.
- D. M. Bradley, *Duality for finite multiple harmonic q-series*, Discrete Math. **300** (2005),
  no. 1--3, 44--56, doi:10.1016/j.disc.2005.06.008.
- J. Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*, World
  Scientific, 2015, doi:10.1142/9634.
-/

public section

namespace PaperLib.MultipleTValue

open Filter Finset MultipleZeta
open scoped Topology

section Definitions

/-- The finite multiple $t$-harmonic star sum
$t_n^\star(s_1, \dots, s_r) = \sum_{n \ge k_1 \ge \cdots \ge k_r \ge 1}
\frac{1}{(2k_1-1)^{s_1}\cdots(2k_r-1)^{s_r}},$
indexed over antitone tuples $k : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$ via $k_i = k(i) + 1$. -/
noncomputable def multipleTHarmonicStar (n : ℕ) (s : List ℕ) : ℝ :=
  ∑ k : {k : Fin s.length → Fin n // Antitone k},
    ∏ i : Fin s.length, 1 / ((2 * ((k.1 i : ℕ) : ℝ) + 1) ^ s[i])

/-- Explicit finite sum definition of `PaperLib.MultipleTValue.multipleTHarmonicStar`. -/
theorem multipleTHarmonicStar_def (n : ℕ) (s : List ℕ) :
    multipleTHarmonicStar n s =
      ∑ k : {k : Fin s.length → Fin n // Antitone k},
        ∏ i : Fin s.length, 1 / ((2 * ((k.1 i : ℕ) : ℝ) + 1) ^ s[i]) := by rfl

/-- The interval multiple $t$-harmonic star sum
$t_{n, m}^\star(s_1, \dots, s_r) = \sum_{n \ge k_1 \ge \cdots \ge k_r \ge m}
\frac{1}{(2k_1-1)^{s_1}\cdots(2k_r-1)^{s_r}},$
indexed over antitone tuples in $\mathrm{Finset.Icc}\,m\,n$. -/
noncomputable def multipleTHarmonicStarIcc (m n : ℕ) (s : List ℕ) : ℝ :=
  ∑ k : {k : Fin s.length → Finset.Icc m n // Antitone k},
    ∏ i : Fin s.length, 1 / ((2 * ((k.1 i : ℕ) : ℝ) - 1) ^ s[i])

/-- Explicit finite sum definition of `PaperLib.MultipleTValue.multipleTHarmonicStarIcc`. -/
theorem multipleTHarmonicStarIcc_def (m n : ℕ) (s : List ℕ) :
    multipleTHarmonicStarIcc m n s =
      ∑ k : {k : Fin s.length → Finset.Icc m n // Antitone k},
        ∏ i : Fin s.length, 1 / ((2 * ((k.1 i : ℕ) : ℝ) - 1) ^ s[i]) := by rfl

/-- The shifted infinite multiple $t$-star tail sum
$t_{\infty, m}^\star(s_1, \dots, s_r) = \sum_{k_1 \ge \cdots \ge k_r \ge m}
\frac{1}{(2k_1-1)^{s_1}\cdots(2k_r-1)^{s_r}},$
parameterized over antitone tuples $k : \mathrm{Fin}\,r \to \mathbb{N}$ via $k_i = k(i) + m$. -/
noncomputable def multipleTValueStarFrom (m : ℕ) (s : List ℕ) : ℝ :=
  ∑' k : {k : Fin s.length → ℕ // Antitone k},
    ∏ i : Fin s.length, 1 / ((2 * ((k.1 i + m : ℕ) : ℝ) - 1) ^ s[i])

/-- Explicit series definition of `PaperLib.MultipleTValue.multipleTValueStarFrom`. -/
theorem multipleTValueStarFrom_def (m : ℕ) (s : List ℕ) :
    multipleTValueStarFrom m s =
      ∑' k : {k : Fin s.length → ℕ // Antitone k},
        ∏ i : Fin s.length, 1 / ((2 * ((k.1 i + m : ℕ) : ℝ) - 1) ^ s[i]) := by rfl

end Definitions

section BasicAPI

@[instance_reducible]
private def antitoneFinZeroUnique (α : Type*) [Preorder α] :
    Unique {k : Fin 0 → α // Antitone k} where
  default := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  uniq _ := Subtype.ext (funext fun i ↦ i.elim0)

/-- At empty index list, `PaperLib.MultipleTValue.multipleTHarmonicStar` evaluates to $1$. -/
@[simp, grind =]
theorem multipleTHarmonicStar_nil (n : ℕ) : multipleTHarmonicStar n [] = 1 := by
  rw [multipleTHarmonicStar_def]
  let := antitoneFinZeroUnique (Fin n)
  rw [Fintype.sum_unique]
  simp only [List.length_nil, univ_eq_empty, prod_empty]

/-- At empty index list, `PaperLib.MultipleTValue.multipleTHarmonicStarIcc` evaluates to
$1$. -/
@[simp, grind =]
theorem multipleTHarmonicStarIcc_nil (m n : ℕ) : multipleTHarmonicStarIcc m n [] = 1 := by
  rw [multipleTHarmonicStarIcc_def]
  let := antitoneFinZeroUnique (Finset.Icc m n)
  rw [Fintype.sum_unique]
  simp only [List.length_nil, univ_eq_empty, prod_empty]

/-- At empty index list, `PaperLib.MultipleTValue.multipleTValueStarFrom` evaluates to $1$. -/
@[simp, grind =]
theorem multipleTValueStarFrom_nil (m : ℕ) : multipleTValueStarFrom m [] = 1 := by
  rw [multipleTValueStarFrom_def]
  dsimp only [List.length_nil]
  rw [← antitoneFinZeroEquiv.symm.tsum_eq, tsum_fintype]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.sum_const, Finset.card_singleton, one_smul]

/-- At $n = 0$, for any nonempty weight list $s$,
`PaperLib.MultipleTValue.multipleTHarmonicStar` vanishes. -/
theorem multipleTHarmonicStar_zero_of_ne_nil {s : List ℕ} (hs : s ≠ []) :
    multipleTHarmonicStar 0 s = 0 := by
  rw [multipleTHarmonicStar_def]
  let : IsEmpty {k : Fin s.length → Fin 0 // Antitone k} :=
    ⟨fun k ↦ (k.1 ⟨0, List.length_pos_of_ne_nil hs⟩).elim0⟩
  exact Fintype.sum_empty _

/-- When $n < m$ and $s \ne []$, `PaperLib.MultipleTValue.multipleTHarmonicStarIcc`
vanishes. -/
theorem multipleTHarmonicStarIcc_of_lt_of_ne_nil {m n : ℕ} {s : List ℕ}
    (hmn : n < m) (hs : s ≠ []) :
    multipleTHarmonicStarIcc m n s = 0 := by
  rw [multipleTHarmonicStarIcc_def]
  let : IsEmpty {k : Fin s.length → Finset.Icc m n // Antitone k} :=
    ⟨fun k ↦ by
      have hmem := Finset.mem_Icc.mp (k.1 ⟨0, List.length_pos_of_ne_nil hs⟩).2
      omega⟩
  exact Fintype.sum_empty _

/-- At $n = 1$, for every weight list $s$,
`PaperLib.MultipleTValue.multipleTHarmonicStar 1 s = 1`. -/
@[simp, grind =]
theorem multipleTHarmonicStar_one (s : List ℕ) : multipleTHarmonicStar 1 s = 1 := by
  rw [multipleTHarmonicStar_def]
  let : Unique {k : Fin s.length → Fin 1 // Antitone k} :=
    ⟨⟨⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩⟩,
      fun k ↦ Subtype.ext (funext fun i ↦ Fin.eq_zero (k.1 i))⟩
  rw [Fintype.sum_unique]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp

/-- At lower bound $m = 1$, `PaperLib.MultipleTValue.multipleTHarmonicStarIcc` agrees with
`PaperLib.MultipleTValue.multipleTHarmonicStar`. -/
@[simp, grind =]
theorem multipleTHarmonicStarIcc_one_left (n : ℕ) (s : List ℕ) :
    multipleTHarmonicStarIcc 1 n s = multipleTHarmonicStar n s := by
  rw [multipleTHarmonicStarIcc_def, multipleTHarmonicStar_def]
  let e : {k : Fin s.length → Fin n // Antitone k} ≃
      {k : Fin s.length → Finset.Icc 1 n // Antitone k} :=
    { toFun := fun k ↦
        ⟨fun i ↦ ⟨(k.1 i : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, by have := (k.1 i).2; omega⟩⟩,
          fun i j hij ↦ Subtype.mk_le_mk.mpr (Nat.add_le_add_right (k.2 hij) 1)⟩
      invFun := fun k ↦
        ⟨fun i ↦ ⟨(k.1 i : ℕ) - 1, by
            have hmem := Finset.mem_Icc.mp (k.1 i).2
            omega⟩,
          fun i j hij ↦ Fin.mk_le_mk.mpr (Nat.sub_le_sub_right (k.2 hij) 1)⟩
      left_inv := fun k ↦ Subtype.ext (funext fun i ↦ Fin.ext (Nat.add_sub_cancel _ 1))
      right_inv := fun k ↦ Subtype.ext (funext fun i ↦
        Subtype.ext (Nat.sub_add_cancel (Finset.mem_Icc.mp (k.1 i).2).1)) }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  change 1 / ((2 * (((k.1 i : ℕ) + 1 : ℕ) : ℝ) - 1) ^ s[i]) =
    1 / ((2 * ((k.1 i : ℕ) : ℝ) + 1) ^ s[i])
  push_cast
  ring_nf

/-- At lower bound $m = 1$, `PaperLib.MultipleTValue.multipleTValueStarFrom` agrees with
`PaperLib.MultipleTValue.multipleTValueStar`. -/
@[simp, grind =]
theorem multipleTValueStarFrom_one (s : List ℕ) :
    multipleTValueStarFrom 1 s = multipleTValueStar s := by
  rw [multipleTValueStarFrom_def, multipleTValueStar_def]
  refine tsum_congr fun k ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  have hcast : 2 * (((k.1 i + 1 : ℕ) : ℝ)) - 1 = 2 * (k.1 i : ℝ) + 1 := by
    push_cast
    ring
  rw [hcast]

/-- Every finite multiple $t$-harmonic star sum is nonnegative. -/
theorem multipleTHarmonicStar_nonneg (n : ℕ) (s : List ℕ) : 0 ≤ multipleTHarmonicStar n s :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- For $m \ge 1$, every interval multiple $t$-harmonic star sum is nonnegative. -/
theorem multipleTHarmonicStarIcc_nonneg {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (s : List ℕ) :
    0 ≤ multipleTHarmonicStarIcc m n s := by
  rw [multipleTHarmonicStarIcc_def]
  refine Finset.sum_nonneg fun k _ ↦ Finset.prod_nonneg fun i _ ↦ ?_
  have hki : (1 : ℝ) ≤ ((k.1 i : ℕ) : ℝ) := by
    exact_mod_cast le_trans hm (Finset.mem_Icc.mp (k.1 i).2).1
  have hden : 0 < 2 * ((k.1 i : ℕ) : ℝ) - 1 := by linarith
  positivity

/-- For $m \ge 1$, every shifted multiple $t$-star value is nonnegative. -/
theorem multipleTValueStarFrom_nonneg {m : ℕ} (hm : 1 ≤ m) (s : List ℕ) :
    0 ≤ multipleTValueStarFrom m s := by
  rw [multipleTValueStarFrom_def]
  refine tsum_nonneg fun k ↦ Finset.prod_nonneg fun i _ ↦ ?_
  have hki : (1 : ℝ) ≤ ((k.1 i + m : ℕ) : ℝ) := by exact_mod_cast le_trans hm (Nat.le_add_left m _)
  have hden : 0 < 2 * ((k.1 i + m : ℕ) : ℝ) - 1 := by linarith
  positivity

/-- Step recurrence in $n$ for `PaperLib.MultipleTValue.multipleTHarmonicStarIcc`
when $1 \le m \le n$:
$t_{n,m}^\star(c, s) = t_{n-1,m}^\star(c, s) + \frac{1}{(2n-1)^c}\, t_{n,m}^\star(s)$. -/
theorem multipleTHarmonicStarIcc_cons {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (c : ℕ) (s : List ℕ) :
    multipleTHarmonicStarIcc m n (c :: s) =
      multipleTHarmonicStarIcc m (n - 1) (c :: s) +
        (1 / (2 * (n : ℝ) - 1) ^ c) * multipleTHarmonicStarIcc m n s := by
  obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel (hm.trans hmn)).symm⟩
  rw [Nat.add_sub_cancel, multipleTHarmonicStarIcc_def, multipleTHarmonicStarIcc_def,
    multipleTHarmonicStarIcc_def]
  dsimp only [List.length_cons]
  let e : ({k : Fin (s.length + 1) → Finset.Icc m n' // Antitone k} ⊕
      {k : Fin s.length → Finset.Icc m (n' + 1) // Antitone k}) ≃
      {k : Fin (s.length + 1) → Finset.Icc m (n' + 1) // Antitone k} :=
    { toFun := fun x ↦ match x with
        | Sum.inl k =>
          ⟨fun i ↦ ⟨(k.1 i).1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (k.1 i).2).1,
              Nat.le_succ_of_le (Finset.mem_Icc.mp (k.1 i).2).2⟩⟩,
            fun _ _ hij ↦ k.2 hij⟩
        | Sum.inr k =>
          ⟨Fin.cons ⟨n' + 1, Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩⟩ k.1, by
            intro i₁ i₂
            refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;>
              refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hij
            · exact le_rfl
            · rw [Fin.cons_zero, Fin.cons_succ]
              exact (Finset.mem_Icc.mp (k.1 i₂').2).2
            · exact (not_le_of_gt (Fin.succ_pos i₁') hij).elim
            · rw [Fin.cons_succ, Fin.cons_succ]
              exact k.2 (Fin.succ_le_succ_iff.mp hij)⟩
      invFun := fun k ↦
        if h : (k.1 0 : ℕ) ≤ n' then
          Sum.inl ⟨fun i ↦ ⟨(k.1 i).1, Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp (k.1 i).2).1, le_trans (k.2 (Fin.zero_le i)) h⟩⟩,
            fun _ _ hij ↦ k.2 hij⟩
        else
          Sum.inr ⟨fun i ↦ k.1 i.succ, fun _ _ hij ↦ k.2 (Fin.succ_le_succ_iff.mpr hij)⟩
      left_inv := fun x ↦ by
        rcases x with k | k
        · dsimp only
          split_ifs with h
          · rfl
          · exact (h (Finset.mem_Icc.mp (k.1 0).2).2).elim
        · have h : ¬ (n' + 1 ≤ n') := by omega
          simp [h]
      right_inv := fun k ↦ by
        dsimp only
        split_ifs with h
        · rfl
        · dsimp only
          have h0 : (k.1 0 : ℕ) = n' + 1 := by
            have hhi := (Finset.mem_Icc.mp (k.1 0).2).2
            omega
          refine Subtype.ext (funext fun i ↦ ?_)
          refine Fin.cases ?_ (fun _ ↦ rfl) i
          exact Subtype.ext h0.symm }
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.prod_univ_succ]
  simp [e]

/-- Step recurrence in $n \ge 1$ for `PaperLib.MultipleTValue.multipleTHarmonicStar`:
$t_n^\star(c, s) = t_{n-1}^\star(c, s) + \frac{1}{(2n-1)^c}\, t_n^\star(s)$. -/
theorem multipleTHarmonicStar_cons {n : ℕ} (hn : 1 ≤ n) (c : ℕ) (s : List ℕ) :
    multipleTHarmonicStar n (c :: s) =
      multipleTHarmonicStar (n - 1) (c :: s) +
        (1 / (2 * (n : ℝ) - 1) ^ c) * multipleTHarmonicStar n s := by
  rw [← multipleTHarmonicStarIcc_one_left, ← multipleTHarmonicStarIcc_one_left,
    ← multipleTHarmonicStarIcc_one_left]
  exact multipleTHarmonicStarIcc_cons le_rfl hn c s

/-- Step recurrence in $n$ for `PaperLib.MultipleTValue.multipleTHarmonicStarIcc` on a block
$\{2\}^a$ when $1 \le m \le n$:
$t_{n, m}^\star(\{2\}^a) = \sum_{k=0}^a \frac{1}{(2n-1)^{2(a-k)}}\, t_{n-1, m}^\star(\{2\}^k)$. -/
theorem multipleTHarmonicStarIcc_replicate_two {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (a : ℕ) :
    multipleTHarmonicStarIcc m n (List.replicate a 2) =
      ∑ k ∈ range (a + 1),
        (1 / (2 * (n : ℝ) - 1) ^ (2 * (a - k))) *
          multipleTHarmonicStarIcc m (n - 1) (List.replicate k 2) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, multipleTHarmonicStarIcc_cons hm hmn, ih, Finset.mul_sum,
      Finset.sum_range_succ _ (a + 1), Nat.sub_self, mul_zero, pow_zero, div_one, one_mul,
      add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : 2 + 2 * (a - k) = 2 * (a + 1 - k) := by omega
    rw [← mul_assoc, one_div_mul_one_div, ← pow_add, hexp]

/-- Step recurrence in $n \ge 1$ for `PaperLib.MultipleTValue.multipleTHarmonicStar` on
$\{2\}^a$:
$t_n^\star(\{2\}^a) = \sum_{k=0}^a \frac{1}{(2n-1)^{2(a-k)}}\, t_{n-1}^\star(\{2\}^k)$. -/
theorem multipleTHarmonicStar_replicate_two {n : ℕ} (hn : 1 ≤ n) (a : ℕ) :
    multipleTHarmonicStar n (List.replicate a 2) =
      ∑ k ∈ range (a + 1),
        (1 / (2 * (n : ℝ) - 1) ^ (2 * (a - k))) *
          multipleTHarmonicStar (n - 1) (List.replicate k 2) := by
  rw [← multipleTHarmonicStarIcc_one_left, multipleTHarmonicStarIcc_replicate_two le_rfl hn a]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [multipleTHarmonicStarIcc_one_left]

/-- Step recurrence in $n \ge 1$ for `PaperLib.MultipleTValue.multipleTHarmonicStar` on a
leading block $\{2\}^a$ followed by $c :: \mathrm{rest}$:
$t_n^\star(\{2\}^a, c, \mathrm{rest}) = \frac{1}{(2n-1)^{2a+c}}\,t_n^\star(\mathrm{rest})
  + \sum_{k=0}^a \frac{1}{(2n-1)^{2(a-k)}}\,t_{n-1}^\star(\{2\}^k, c, \mathrm{rest})$. -/
theorem multipleTHarmonicStar_replicate_two_append_cons {n : ℕ} (hn : 1 ≤ n) (a c : ℕ)
    (rest : List ℕ) :
    multipleTHarmonicStar n (List.replicate a 2 ++ c :: rest) =
      (1 / (2 * (n : ℝ) - 1) ^ (2 * a + c)) * multipleTHarmonicStar n rest +
        ∑ k ∈ range (a + 1),
          (1 / (2 * (n : ℝ) - 1) ^ (2 * (a - k))) *
            multipleTHarmonicStar (n - 1) (List.replicate k 2 ++ c :: rest) := by
  induction a with
  | zero => simp [multipleTHarmonicStar_cons hn, add_comm]
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, multipleTHarmonicStar_cons hn, ih, mul_add,
      Finset.mul_sum, Finset.sum_range_succ _ (a + 1), Nat.sub_self, mul_zero, pow_zero, div_one,
      one_mul, ← List.cons_append, ← List.replicate_succ]
    have hfirst : (1 / (2 * (n : ℝ) - 1) ^ 2) *
          ((1 / (2 * (n : ℝ) - 1) ^ (2 * a + c)) * multipleTHarmonicStar n rest) =
        (1 / (2 * (n : ℝ) - 1) ^ (2 * (a + 1) + c)) * multipleTHarmonicStar n rest := by
      have hexp : 2 + (2 * a + c) = 2 * (a + 1) + c := by omega
      rw [← mul_assoc, one_div_mul_one_div, ← pow_add, hexp]
    rw [hfirst]
    have hsum : (∑ x ∈ range (a + 1), (1 / (2 * (n : ℝ) - 1) ^ 2) *
          ((1 / (2 * (n : ℝ) - 1) ^ (2 * (a - x))) *
            multipleTHarmonicStar (n - 1) (List.replicate x 2 ++ c :: rest))) =
        ∑ x ∈ range (a + 1), (1 / (2 * (n : ℝ) - 1) ^ (2 * (a + 1 - x))) *
          multipleTHarmonicStar (n - 1) (List.replicate x 2 ++ c :: rest) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxa : x ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hexp : 2 + 2 * (a - x) = 2 * (a + 1 - x) := by omega
      rw [← mul_assoc, one_div_mul_one_div, ← pow_add, hexp]
    rw [hsum]
    ring

end BasicAPI

section Convergence

open Filter Finset
open scoped Topology

/-- For any $m \ge 1$ and admissible weight list $s$, the shifted series defining
`PaperLib.MultipleTValue.multipleTValueStarFrom` is summable. -/
theorem summable_multipleTValueStarFrom {m : ℕ} (hm : 1 ≤ m) {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c)
    (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) :
    Summable (fun k : {k : Fin s.length → ℕ // Antitone k} ↦
      ∏ i : Fin s.length, 1 / ((2 * ((k.1 i + m : ℕ) : ℝ) - 1) ^ s[i])) := by
  refine (summable_multipleZetaStar hs hhead).of_nonneg_of_le
    (fun k ↦ Finset.prod_nonneg fun i _ ↦ by
      have hki : (1 : ℝ) ≤ ((k.1 i + m : ℕ) : ℝ) :=
        by exact_mod_cast le_trans hm (Nat.le_add_left m _)
      have hden : 0 < 2 * ((k.1 i + m : ℕ) : ℝ) - 1 := by linarith
      positivity)
    (fun k ↦ Finset.prod_le_prod₀ (fun i _ ↦ by
      have hki : (1 : ℝ) ≤ ((k.1 i + m : ℕ) : ℝ) :=
        by exact_mod_cast le_trans hm (Nat.le_add_left m _)
      have hden : 0 < 2 * ((k.1 i + m : ℕ) : ℝ) - 1 := by linarith
      positivity)
      fun i _ ↦ ?_)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have _hk0 : (0 : ℝ) ≤ (k.1 i : ℝ) := Nat.cast_nonneg _
  have hle : (k.1 i : ℝ) + 1 ≤ 2 * ((k.1 i + m : ℕ) : ℝ) - 1 := by
    push_cast; linarith
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle s[i])

/-- Monotonicity of `PaperLib.MultipleTValue.multipleTHarmonicStar` in the upper bound $n$. -/
theorem monotone_multipleTHarmonicStar (s : List ℕ) :
    Monotone (fun n ↦ multipleTHarmonicStar n s) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [multipleTHarmonicStar_def, multipleTHarmonicStar_def]
  let emb : {k : Fin s.length → Fin n // Antitone k} ↪
      {k : Fin s.length → Fin (n + 1) // Antitone k} :=
    ⟨fun k ↦ ⟨fun i ↦ Fin.castSucc (k.1 i),
        fun _ _ hij ↦ Fin.castSucc_le_castSucc_iff.mpr (k.2 hij)⟩,
      fun k₁ k₂ h ↦ Subtype.ext (funext fun i ↦
        Fin.castSucc_injective n (congrFun (Subtype.mk.inj h) i))⟩
  have hmap : (∑ k : {k : Fin s.length → Fin n // Antitone k},
        ∏ i : Fin s.length, 1 / ((2 * ((k.1 i : ℕ) : ℝ) + 1) ^ s[i])) =
      ∑ k ∈ Finset.univ.map emb,
        ∏ i : Fin s.length, 1 / ((2 * ((k.1 i : ℕ) : ℝ) + 1) ^ s[i]) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    have hval : ((emb k).1 i : ℕ) = (k.1 i : ℕ) := Fin.val_castSucc (k.1 i)
    rw [hval]
  rw [hmap]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- Convergence of finite multiple $t$-harmonic star sums $t_n^\star(s)$ to
`PaperLib.MultipleTValue.multipleTValueStar` for admissible weights $s$. -/
theorem tendsto_multipleTHarmonicStar {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c)
    (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) :
    Tendsto (fun n ↦ multipleTHarmonicStar n s) atTop (𝓝 (multipleTValueStar s)) := by
  rw [multipleTValueStar_def]
  exact (tendsto_sum_finAntitone_tsum (summable_multipleTValueStar ⟨hs, hhead⟩)).congr fun n ↦
    (multipleTHarmonicStar_def n s).symm

/-- Upper bound $t_n^\star(s) \le t^\star(s)$ for all admissible weights $s$ and all
$n \in \mathbb{N}$. -/
theorem multipleTHarmonicStar_le_multipleTValueStar {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c)
    (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) (n : ℕ) :
    multipleTHarmonicStar n s ≤ multipleTValueStar s :=
  (monotone_multipleTHarmonicStar s).ge_of_tendsto (tendsto_multipleTHarmonicStar hs hhead) n

/-- Monotonicity of `PaperLib.MultipleTValue.multipleTHarmonicStarIcc` in the upper bound
$n$ for $m \ge 1$. -/
theorem monotone_multipleTHarmonicStarIcc {m : ℕ} (hm : 1 ≤ m) (s : List ℕ) :
    Monotone (fun n ↦ multipleTHarmonicStarIcc m n s) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [multipleTHarmonicStarIcc_def, multipleTHarmonicStarIcc_def]
  let emb : {k : Fin s.length → Finset.Icc m n // Antitone k} ↪
      {k : Fin s.length → Finset.Icc m (n + 1) // Antitone k} :=
    ⟨fun k ↦ ⟨fun i ↦ ⟨(k.1 i).1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (k.1 i).2).1,
        Nat.le_succ_of_le (Finset.mem_Icc.mp (k.1 i).2).2⟩⟩, fun _ _ hij ↦ k.2 hij⟩,
      fun k₁ k₂ h ↦ Subtype.ext (funext fun i ↦ Subtype.ext (Subtype.mk.inj
        (congrFun (Subtype.mk.inj h) i)))⟩
  have hmap : (∑ k : {k : Fin s.length → Finset.Icc m n // Antitone k},
        ∏ i : Fin s.length, 1 / ((2 * ((k.1 i : ℕ) : ℝ) - 1) ^ s[i])) =
      ∑ k ∈ Finset.univ.map emb,
        ∏ i : Fin s.length, 1 / ((2 * ((k.1 i : ℕ) : ℝ) - 1) ^ s[i]) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    have hval : ((emb k).1 i : ℕ) = (k.1 i : ℕ) := rfl
    rw [hval]
  rw [hmap]
  refine Finset.sum_le_univ_sum_of_nonneg fun k ↦ Finset.prod_nonneg fun i _ ↦ ?_
  have hki : (1 : ℝ) ≤ ((k.1 i : ℕ) : ℝ) := by
    exact_mod_cast le_trans hm (Finset.mem_Icc.mp (k.1 i).2).1
  have hden : 0 < 2 * ((k.1 i : ℕ) : ℝ) - 1 := by linarith
  positivity

/-- Convergence of interval multiple $t$-harmonic star sums $t_{n,m}^\star(s)$ to
$t_{\infty,m}^\star(s)$ for $m \ge 1$ and admissible weights $s$. -/
theorem tendsto_multipleTHarmonicStarIcc {m : ℕ} (hm : 1 ≤ m) {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c)
    (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) :
    Tendsto (fun n ↦ multipleTHarmonicStarIcc m n s) atTop
      (𝓝 (multipleTValueStarFrom m s)) := by
  rw [multipleTValueStarFrom_def]
  let e : ∀ n : ℕ, {k : Fin s.length → Finset.Icc m (n + m - 1) // Antitone k} ≃
      {k : Fin s.length → Fin n // Antitone k} :=
    fun n ↦
      { toFun := fun k ↦
          ⟨fun i ↦ ⟨(k.1 i : ℕ) - m, by
              have hmem := Finset.mem_Icc.mp (k.1 i).2
              omega⟩,
            fun _ _ hij ↦ Fin.mk_le_mk.mpr (Nat.sub_le_sub_right (k.2 hij) m)⟩
        invFun := fun k ↦
          ⟨fun i ↦ ⟨(k.1 i : ℕ) + m, Finset.mem_Icc.mpr ⟨by omega, by
              have hlt := (k.1 i).2
              omega⟩⟩,
            fun _ _ hij ↦ Subtype.mk_le_mk.mpr (Nat.add_le_add_right (k.2 hij) m)⟩
        left_inv := fun k ↦ Subtype.ext (funext fun i ↦ Subtype.ext
          (Nat.sub_add_cancel (Finset.mem_Icc.mp (k.1 i).2).1))
        right_inv := fun k ↦ Subtype.ext (funext fun i ↦ Fin.ext (Nat.add_sub_cancel _ m)) }
  have h_shift : Tendsto (fun n ↦ multipleTHarmonicStarIcc m (n + m - 1) s) atTop
      (𝓝 (∑' k : {k : Fin s.length → ℕ // Antitone k},
        ∏ i : Fin s.length, 1 / ((2 * ((k.1 i + m : ℕ) : ℝ) - 1) ^ s[i]))) := by
    refine (tendsto_sum_finAntitone_tsum (summable_multipleTValueStarFrom hm hs hhead)).congr
      fun n ↦ ?_
    rw [multipleTHarmonicStarIcc_def, ← (e n).sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    have hk : ((e n k).1 i : ℕ) + m = (k.1 i : ℕ) := by
      simp [e, Nat.sub_add_cancel (Finset.mem_Icc.mp (k.1 i).2).1]
    rw [hk]
  have hid : Tendsto (fun n ↦ n - m + 1) atTop atTop :=
    tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N + m, fun n hn ↦ by omega⟩
  refine (h_shift.comp hid).congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hmn
  dsimp only [Function.comp_apply]
  congr 1
  omega

/-- Upper bound $t_{n,m}^\star(s) \le t_{\infty,m}^\star(s)$ for $m \ge 1$ and admissible
weights $s$. -/
theorem multipleTHarmonicStarIcc_le_multipleTValueStarFrom {m : ℕ} (hm : 1 ≤ m) {s : List ℕ}
    (hs : ∀ c ∈ s, 1 ≤ c) (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) (n : ℕ) :
    multipleTHarmonicStarIcc m n s ≤ multipleTValueStarFrom m s :=
  (monotone_multipleTHarmonicStarIcc hm s).ge_of_tendsto
    (tendsto_multipleTHarmonicStarIcc hm hs hhead) n

end Convergence

end PaperLib.MultipleTValue
