module

public import PaperLib.NumberTheory.LSeries.DirichletBeta.Basic
public import PaperLib.NumberTheory.MultipleZeta.MultipleTValue.Basic
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic

import PaperLib.NumberTheory.LSeries.DirichletBeta.Values
import PaperLib.NumberTheory.MultipleZeta.EulerSum

/-!
# Alternating Multiple $t$-Values

This module develops alternating multiple $t$-values $t(\boldsymbol{s}; \boldsymbol{\sigma})$
indexed by `MultipleZeta.SignedIndex` and their finite partial sums
`PaperLib.MultipleTValue.altMultipleTHarmonic`, atop `PaperLib.MultipleTValue.multipleTValue` from
`PaperLib.NumberTheory.MultipleZeta.MultipleTValue.Basic` and `PaperLib.DirichletBeta.dirichletBeta`
from `PaperLib.NumberTheory.LSeries.DirichletBeta.Basic`, following:
* boundary evaluations at the empty index and below depth, together with depth-$1$ partial-sum
  reductions;
* absolute summability and unconditional series representation whenever the leading signed weight
  has absolute value at least $2$, and agreement with `PaperLib.MultipleTValue.multipleTValue` on
  positive indices;
* the Leibniz evaluation $t(\overline{1}) = -\pi / 4$ and the depth-$1$ identity
  $t(\overline{s}) = -\mathrm{Re}\,\beta(s)$ linking `PaperLib.MultipleTValue.altMultipleTValue` to
  `PaperLib.DirichletBeta.dirichletBeta`.

## Main declarations

- `PaperLib.MultipleTValue.altMultipleTHarmonic`,
  `PaperLib.MultipleTValue.altMultipleTValueTerm`, `PaperLib.MultipleTValue.altMultipleTValue`:
  alternating multiple $t$-values and finite partial sums
- `PaperLib.MultipleTValue.altMultipleTHarmonic_nil`,
  `PaperLib.MultipleTValue.altMultipleTValue_nil`,
  `PaperLib.MultipleTValue.altMultipleTHarmonic_of_lt_length`,
  `PaperLib.MultipleTValue.altMultipleTHarmonic_zero_of_ne_nil`,
  `PaperLib.MultipleTValue.altMultipleTHarmonic_singleton`: boundary and depth-$1$ finite sum
  identities
- `PaperLib.MultipleTValue.summable_norm_altMultipleTValueTerm`,
  `PaperLib.MultipleTValue.summable_altMultipleTValueTerm`,
  `PaperLib.MultipleTValue.tendsto_altMultipleTHarmonic`,
  `PaperLib.MultipleTValue.altMultipleTValue_eq_tsum`,
  `PaperLib.MultipleTValue.altMultipleTValue_pos_eq_multipleTValue`: arbitrary-depth convergence and
  compatibility with unsigned multiple $t$-values
- `PaperLib.MultipleTValue.altMultipleTValue_neg_one`,
  `PaperLib.MultipleTValue.altMultipleTValue_neg_eq_neg_dirichletBeta`,
  `PaperLib.MultipleTValue.tendsto_altMultipleTHarmonic_neg_singleton`: depth-$1$ alternating
  evaluations in terms of `PaperLib.DirichletBeta.dirichletBeta`

## References

- M. E. Hoffman, *An odd variant of multiple zeta values*, Commun. Number Theory Phys. **13**
  (2019), no. 3, 529--567, doi:10.4310/cntp.2019.v13.n3.a2.
- W. Wang and C. Xu, *Alternating multiple zeta values, and explicit formulas of some
  Euler--Apéry-type series*, European J. Combin. **93** (2020), 103283,
  doi:10.1016/j.ejc.2020.103283.
- M. Kaneko and H. Tsumura, *On multiple zeta values of level two*, Tsukuba J. Math. **44**
  (2020), no. 2, 213--234, doi:10.21099/tkbjm/20204402213.
- J. Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*, World
  Scientific, 2015, doi:10.1142/9634.
-/

public section

namespace PaperLib.MultipleTValue

open Filter Finset MultipleZeta
open scoped Topology

section Definitions

/-- Finite partial sum of the alternating multiple $t$-value
$t_n(s_1, \dots, s_r) = \sum_{n \ge k_1 > \cdots > k_r \ge 1}
\prod_{i=1}^r \frac{\mathrm{sgn}(s_i)^{k_i}}{(2k_i - 1)^{|s_i|}}.$ -/
noncomputable def altMultipleTHarmonic (n : ℕ) (s : List SignedIndex) : ℝ :=
  ∑ k : {k : Fin s.length → Fin n // StrictAnti k},
    ∏ i : Fin s.length, s[i].sgn ^ ((k.1 i : ℕ) + 1) / ((2 * ((k.1 i : ℕ) : ℝ) + 1) ^ s[i].abs)

/-- Explicit finite sum definition of `PaperLib.MultipleTValue.altMultipleTHarmonic`. -/
theorem altMultipleTHarmonic_def (n : ℕ) (s : List SignedIndex) :
    altMultipleTHarmonic n s =
      ∑ k : {k : Fin s.length → Fin n // StrictAnti k},
        ∏ i : Fin s.length,
          s[i].sgn ^ ((k.1 i : ℕ) + 1) / ((2 * ((k.1 i : ℕ) : ℝ) + 1) ^ s[i].abs) := by
  rfl

/-- The summand of the infinite alternating multiple $t$-value series at strictly antitone tuple
$k : \mathrm{Fin}\,r \to \mathbb{N}$ via $k_i = k(i) + 1$. -/
noncomputable def altMultipleTValueTerm (s : List SignedIndex)
    (k : {k : Fin s.length → ℕ // StrictAnti k}) : ℝ :=
  ∏ i : Fin s.length, s[i].sgn ^ (k.1 i + 1) / ((2 * (k.1 i : ℝ) + 1) ^ s[i].abs)

/-- Explicit product definition of `PaperLib.MultipleTValue.altMultipleTValueTerm`. -/
theorem altMultipleTValueTerm_def (s : List SignedIndex)
    (k : {k : Fin s.length → ℕ // StrictAnti k}) :
    altMultipleTValueTerm s k =
      ∏ i : Fin s.length, s[i].sgn ^ (k.1 i + 1) / ((2 * (k.1 i : ℝ) + 1) ^ s[i].abs) := by
  rfl

/-- The alternating multiple $t$-value
$t(s_1, \dots, s_r) = \lim_{n \to \infty} t_n(s_1, \dots, s_r),$
defined as the limit of finite partial sums `PaperLib.MultipleTValue.altMultipleTHarmonic` along
`Filter.atTop` so that conditionally convergent cases such as $t(\overline{1}) = -\pi / 4$ are
captured uniformly. -/
noncomputable def altMultipleTValue (s : List SignedIndex) : ℝ :=
  limUnder atTop (fun n ↦ altMultipleTHarmonic n s)

/-- Explicit limit definition of `PaperLib.MultipleTValue.altMultipleTValue`. -/
theorem altMultipleTValue_def (s : List SignedIndex) :
    altMultipleTValue s = limUnder atTop (fun n ↦ altMultipleTHarmonic n s) := by
  rfl

end Definitions

section BoundaryAndDepthOne

@[instance_reducible]
private def strictAntiFinZeroUnique (α : Type*) [Preorder α] :
    Unique {k : Fin 0 → α // StrictAnti k} where
  default := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  uniq _ := Subtype.ext (funext fun i ↦ i.elim0)

/-- At empty index list, `PaperLib.MultipleTValue.altMultipleTHarmonic` evaluates to $1$. -/
@[simp, grind =]
theorem altMultipleTHarmonic_nil (n : ℕ) : altMultipleTHarmonic n [] = 1 := by
  rw [altMultipleTHarmonic_def]
  let := strictAntiFinZeroUnique (Fin n)
  rw [Fintype.sum_unique]
  simp only [List.length_nil, univ_eq_empty, prod_empty]

/-- At empty index list, `PaperLib.MultipleTValue.altMultipleTValue` evaluates to $1$. -/
@[simp, grind =]
theorem altMultipleTValue_nil : altMultipleTValue [] = 1 := by
  rw [altMultipleTValue_def]
  simp_rw [altMultipleTHarmonic_nil]
  exact tendsto_const_nhds.limUnder_eq

/-- When the summation bound $n$ is strictly less than `s.length`,
`PaperLib.MultipleTValue.altMultipleTHarmonic` vanishes. -/
theorem altMultipleTHarmonic_of_lt_length {n : ℕ} {s : List SignedIndex} (h : n < s.length) :
    altMultipleTHarmonic n s = 0 := by
  rw [altMultipleTHarmonic_def]
  let : IsEmpty {k : Fin s.length → Fin n // StrictAnti k} :=
    ⟨fun k ↦ by
      have hle := Fintype.card_le_of_injective k.1 k.2.injective
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      omega⟩
  exact Fintype.sum_empty _

/-- At $n = 0$, for any nonempty signed index list $s$,
`PaperLib.MultipleTValue.altMultipleTHarmonic` vanishes. -/
theorem altMultipleTHarmonic_zero_of_ne_nil {s : List SignedIndex} (hs : s ≠ []) :
    altMultipleTHarmonic 0 s = 0 :=
  altMultipleTHarmonic_of_lt_length (List.length_pos_of_ne_nil hs)

/-- In depth $1$, the finite alternating multiple $t$-sum reduces to
$\sum_{k=0}^{n-1} \frac{\mathrm{sgn}(x)^{k+1}}{(2k+1)^{|x|}}$. -/
theorem altMultipleTHarmonic_singleton (n : ℕ) (x : SignedIndex) :
    altMultipleTHarmonic n [x] =
      ∑ k ∈ Finset.range n, x.sgn ^ (k + 1) / ((2 * (k : ℝ) + 1) ^ x.abs) := by
  rw [altMultipleTHarmonic_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  let e : {k : Fin 1 → Fin n // StrictAnti k} ≃ Fin n :=
    { toFun := fun k ↦ k.1 0
      invFun := fun m ↦ ⟨fun _ ↦ m, fun i j hij ↦
        (lt_irrefl (0 : Fin 1) (by rwa [Fin.eq_zero i, Fin.eq_zero j] at hij)).elim⟩
      left_inv := fun k ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
      right_inv := fun _ ↦ rfl }
  rw [← e.symm.sum_comp]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (Fin.sum_univ_eq_sum_range (fun k ↦ x.sgn ^ (k + 1) / ((2 * (k : ℝ) + 1) ^ x.abs)) n)
  rw [Fin.prod_univ_one]
  rfl

end BoundaryAndDepthOne

section Convergence

open Filter Finset
open scoped Topology

/-- Absolute summability of `PaperLib.MultipleTValue.altMultipleTValueTerm` whenever the leading
weight has absolute value $\ge 2$. -/
theorem summable_norm_altMultipleTValueTerm {s : List SignedIndex}
    (hhead : ∀ hne : s ≠ [], 2 ≤ (s.head hne).abs) :
    Summable (fun k ↦ ‖altMultipleTValueTerm s k‖) := by
  have hs_abs : ∀ c ∈ s.map SignedIndex.abs, 1 ≤ c := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨x, _, rfl⟩
    exact x.one_le_abs
  have hhead_abs : ∀ hne : s.map SignedIndex.abs ≠ [], 2 ≤ (s.map SignedIndex.abs).head hne := by
    rcases s with _ | ⟨x, t⟩
    · intro hne; exact (hne rfl).elim
    · intro _; exact hhead (List.cons_ne_nil x t)
  have hlen : (s.map SignedIndex.abs).length = s.length := List.length_map _
  let e : {k : Fin s.length → ℕ // StrictAnti k} ≃
      {k : Fin (s.map SignedIndex.abs).length → ℕ // StrictAnti k} :=
    { toFun := fun k ↦ ⟨fun i ↦ k.1 (i.cast hlen), fun _ _ hij ↦ k.2 hij⟩
      invFun := fun k ↦ ⟨fun i ↦ k.1 (i.cast hlen.symm), fun _ _ hij ↦ k.2 hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ((summable_multipleTValue ⟨hs_abs, hhead_abs⟩).comp_injective e.injective).congr fun k ↦
    ?_
  dsimp only [Function.comp_apply]
  rw [altMultipleTValueTerm_def, Real.norm_eq_abs, abs_prod]
  rw [← (finCongr hlen).prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [abs_div, SignedIndex.abs_sgn_pow, abs_of_pos (by positivity)]
  simp [e]

/-- Summability of `PaperLib.MultipleTValue.altMultipleTValueTerm` whenever the leading weight has
absolute value $\ge 2$. -/
theorem summable_altMultipleTValueTerm {s : List SignedIndex}
    (hhead : ∀ hne : s ≠ [], 2 ≤ (s.head hne).abs) :
    Summable (altMultipleTValueTerm s) :=
  (summable_norm_altMultipleTValueTerm hhead).of_norm

/-- Convergence of finite partial sums `PaperLib.MultipleTValue.altMultipleTHarmonic` to the
infinite series of `PaperLib.MultipleTValue.altMultipleTValueTerm` when the leading weight has
absolute value $\ge 2$. -/
theorem tendsto_altMultipleTHarmonic {s : List SignedIndex}
    (hhead : ∀ hne : s ≠ [], 2 ≤ (s.head hne).abs) :
    Tendsto (fun n ↦ altMultipleTHarmonic n s) atTop (𝓝 (∑' k, altMultipleTValueTerm s k)) := by
  refine (tendsto_sum_finStrictAnti_tsum (summable_altMultipleTValueTerm hhead)).congr fun n ↦ ?_
  rw [altMultipleTHarmonic_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [altMultipleTValueTerm_def]

/-- Series representation of `PaperLib.MultipleTValue.altMultipleTValue` when the leading weight
has absolute value $\ge 2$. -/
theorem altMultipleTValue_eq_tsum {s : List SignedIndex}
    (hhead : ∀ hne : s ≠ [], 2 ≤ (s.head hne).abs) :
    altMultipleTValue s = ∑' k, altMultipleTValueTerm s k := by
  rw [altMultipleTValue_def]
  exact (tendsto_altMultipleTHarmonic hhead).limUnder_eq

/-- On an admissible list of positive weights lifted via `MultipleZeta.SignedIndex.ofPosList`,
`PaperLib.MultipleTValue.altMultipleTValue` agrees with
`PaperLib.MultipleTValue.multipleTValue`. -/
theorem altMultipleTValue_pos_eq_multipleTValue {s : List ℕ} (hs : ∀ c ∈ s, 1 ≤ c)
    (hhead : ∀ hne : s ≠ [], 2 ≤ s.head hne) :
    altMultipleTValue (SignedIndex.ofPosList s hs) = multipleTValue s := by
  have hhead' : ∀ hne : SignedIndex.ofPosList s hs ≠ [],
      2 ≤ ((SignedIndex.ofPosList s hs).head hne).abs := by
    rcases s with _ | ⟨c, t⟩
    · intro hne; exact (hne rfl).elim
    · intro _; exact hhead (List.cons_ne_nil c t)
  rw [altMultipleTValue_eq_tsum hhead', multipleTValue_def]
  simp_rw [altMultipleTValueTerm_def]
  have hlen : (SignedIndex.ofPosList s hs).length = s.length :=
    SignedIndex.length_ofPosList s hs
  let e : {k : Fin s.length → ℕ // StrictAnti k} ≃
      {k : Fin (SignedIndex.ofPosList s hs).length → ℕ // StrictAnti k} :=
    { toFun := fun k ↦ ⟨fun i ↦ k.1 (i.cast hlen), fun _ _ hij ↦ k.2 hij⟩
      invFun := fun k ↦ ⟨fun i ↦ k.1 (i.cast hlen.symm), fun _ _ hij ↦ k.2 hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [← (finCongr hlen.symm).prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (SignedIndex.ofPosList s hs)[i.cast hlen.symm].sgn ^ (k.1 i + 1) /
      ((2 * (k.1 i : ℝ) + 1) ^ (SignedIndex.ofPosList s hs)[i.cast hlen.symm].abs) =
    1 / ((2 * (k.1 i : ℝ) + 1) ^ s[i])
  rw [SignedIndex.getElem_ofPosList_sgn, SignedIndex.getElem_ofPosList_abs, one_pow]

/-- Alternating multiple $t$-value at $\overline{1}$: $t(\overline{1}) = -\pi / 4$. -/
@[simp, grind =]
theorem altMultipleTValue_neg_one : altMultipleTValue [SignedIndex.neg 1] = -Real.pi / 4 := by
  rw [altMultipleTValue_def]
  have hlim : Tendsto (fun n ↦ altMultipleTHarmonic n [SignedIndex.neg 1]) atTop
      (𝓝 (-Real.pi / 4)) := by
    have hneg : Tendsto
        (fun n ↦ -(∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)))
        atTop (𝓝 (-Real.pi / 4)) := by
      simpa [neg_div] using
        PaperLib.DirichletBeta.tendsto_sum_alternating_inv_odd_eq_pi_div_four.neg
    refine hneg.congr fun n ↦ ?_
    rw [altMultipleTHarmonic_singleton, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [SignedIndex.neg_sgn, SignedIndex.neg_abs, pow_succ', neg_div]
  exact hlim.limUnder_eq

private lemma tendsto_sum_alternating_inv_odd_pow_nat {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ s)
      atTop (𝓝 (PaperLib.DirichletBeta.dirichletBeta (s : ℂ)).re) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  refine (PaperLib.DirichletBeta.tendsto_sum_dirichletBetaTerm_real_of_pos hs_pos).congr
    fun n ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.rpow_natCast]

/-- Depth-$1$ relation $t(\overline{s}) = -\mathrm{Re}\,\beta(s)$ for every integer $s \ge 1$,
expressed via the canonical `PaperLib.DirichletBeta.dirichletBeta`. -/
theorem altMultipleTValue_neg_eq_neg_dirichletBeta {s : ℕ} (hs : 1 ≤ s) :
    altMultipleTValue [SignedIndex.ofNeg hs] =
      -(PaperLib.DirichletBeta.dirichletBeta (s : ℂ)).re := by
  rw [altMultipleTValue_def]
  have hneg : Tendsto
      (fun n ↦ -(∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ s))
      atTop (𝓝 (-(PaperLib.DirichletBeta.dirichletBeta (s : ℂ)).re)) :=
    (tendsto_sum_alternating_inv_odd_pow_nat hs).neg
  refine Tendsto.limUnder_eq (hneg.congr fun n ↦ ?_)
  rw [altMultipleTHarmonic_singleton, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [SignedIndex.ofNeg_sgn, SignedIndex.ofNeg_abs, pow_succ', neg_mul, one_mul, neg_div]

/-- Convergence of the finite alternating partial sums $t_n(\overline{s})$ to $t(\overline{s})$
for every $s \ge 1$. -/
theorem tendsto_altMultipleTHarmonic_neg_singleton {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun n ↦ altMultipleTHarmonic n [SignedIndex.ofNeg hs]) atTop
      (𝓝 (altMultipleTValue [SignedIndex.ofNeg hs])) := by
  rw [altMultipleTValue_neg_eq_neg_dirichletBeta hs]
  refine (tendsto_sum_alternating_inv_odd_pow_nat hs).neg.congr fun n ↦ ?_
  rw [altMultipleTHarmonic_singleton, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [SignedIndex.ofNeg_sgn, SignedIndex.ofNeg_abs, pow_succ', neg_mul, one_mul, neg_div]

end Convergence

end PaperLib.MultipleTValue
