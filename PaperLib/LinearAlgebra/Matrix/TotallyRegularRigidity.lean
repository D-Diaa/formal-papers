/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.TotallyRegular
public import PaperLib.InformationTheory.Coding.StreamingCode.Superregular
public import PaperLib.LinearAlgebra.Matrix.CauchyMatrix.Basic
public import PaperLib.LinearAlgebra.Matrix.Rigidity

import CslibFrontier.Foundations.Combinatorics.KovariSosTuran
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import PaperLib.InformationTheory.Coding.CauchyGRS

/-!
# Rigidity of Totally Nonsingular and Cauchy Matrices via Kővári–Sós–Turán

This module establishes the Shokrollahi–Spielman–Stemann (1997) matrix rigidity lower bound for
totally nonsingular (equivalently, totally regular) matrices over arbitrary fields and instantiates
it for Cauchy matrices over arbitrary fields as well as explicit Cauchy matrices over any finite
field `F` of cardinality `q = Fintype.card F ≥ 2 n`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Starting from the Kővári–Sós–Turán bound (`Cslib.kovari_sos_turan`), we generalize the base-`2`
untouched-rectangle lemma (`Cslib.exists_disjoint_product_of_card_lt`) to any real base `b ≥ 2`
(`PaperLib.Matrix.exists_disjoint_product_of_card_lt_logb`). Consequently, any `m × n` totally
nonsingular matrix `M` satisfies
`(|n| (|m| - r) / (2 (r + 1))) * Real.logb b (|n| / r) ≤ M.rigidity r` whenever
`|n| ≤ r * b ^ (r + 1)` (`PaperLib.Matrix.IsTotallyNonsingular.le_rigidity_logb`). For square
`n × n` matrices in the regime `1 ≤ r`, `(Real.logb b n) ^ 2 ≤ r`, and `4 * r ≤ n`, this yields
the canonical bound `(3 / 16) * (n ^ 2 / r) * Real.logb b (n / r) ≤ M.rigidity r`
(`PaperLib.Matrix.IsTotallyNonsingular.le_rigidity_of_sq_logb_le`), together with the immediate
weaker `(n ^ 2 - n) / r` corollary
(`PaperLib.Matrix.IsTotallyNonsingular.le_rigidity_sub_of_sq_logb_le`).

We also bridge `PaperLib.Matrix.IsTotallyNonsingular` with `_root_.Matrix.IsTotallyRegular` over
fields, bridge `PaperLib.Matrix.cauchy a (-b)` with `_root_.Matrix.cauchy a b`, prove transpose
invariance of `_root_.Matrix.rigidity`, prove total nonsingularity and general base-`b` (and
base-`2`) rigidity bounds for difference-kernel Cauchy matrices over arbitrary fields, and
construct an explicit totally nonsingular `n × n` Cauchy matrix
`PaperLib.Matrix.cauchyDisjoint F hq` (with implicit `n`) over any finite field `F` with
`hq : 2 * n ≤ Fintype.card F`.

## Main definitions

* `PaperLib.Matrix.cauchyDisjoint`: explicit `n × n` Cauchy matrix `(a_i - b_j)⁻¹` over any finite
  field `F` with `hq : 2 * n ≤ Fintype.card F` (`n` implicit), built from disjoint index halves
  under `Fintype.equivFin F`.

## Main results

* `PaperLib.Matrix.rigidity_transpose`: transpose invariance `Aᵀ.rigidity r = A.rigidity r`.
* `PaperLib.Matrix.isTotallyNonsingular_iff_isTotallyRegular`: equivalence between
  `PaperLib.Matrix.IsTotallyNonsingular` and `_root_.Matrix.IsTotallyRegular` over fields.
* `PaperLib.Matrix.cauchy_neg_eq_sub`: `PaperLib.Matrix.cauchy a (-b) = _root_.Matrix.cauchy a b`.
* `PaperLib.Matrix.exists_disjoint_product_of_card_lt_logb`: base-`b` (`2 ≤ b`) untouched
  `(r + 1) × (r + 1)` rectangle lemma via `Cslib.kovari_sos_turan`.
* `PaperLib.Matrix.IsTotallyNonsingular.rigidity_zero`: rank-`0` rigidity of a totally nonsingular
  matrix equals `Fintype.card m * Fintype.card n`.
* `PaperLib.Matrix.IsTotallyNonsingular.le_rigidity_logb`,
  `PaperLib.Matrix.IsTotallyNonsingular.le_rigidity_of_sq_logb_le`,
  `PaperLib.Matrix.IsTotallyNonsingular.le_rigidity_sub_of_sq_logb_le`:
  Shokrollahi–Spielman–Stemann rigidity lower bounds for totally nonsingular matrices (with
  `le_rigidity_of_sq_logb_le` as the canonical square `n ^ 2 / r` bound).
* `PaperLib.Matrix.isTotallyNonsingular_cauchy_sub`,
  `PaperLib.Matrix.le_rigidity_cauchy_of_sq_logb_le`,
  `PaperLib.Matrix.le_rigidity_cauchy_of_sq_log2_le`,
  `PaperLib.Matrix.le_rigidity_cauchy_sub_of_sq_logb_le`: total nonsingularity and rigidity lower
  bounds for difference-kernel Cauchy matrices over arbitrary fields (and the base-`q` corollary).
* `PaperLib.Matrix.cauchyDisjoint_apply`,
  `PaperLib.Matrix.isTotallyNonsingular_cauchyDisjoint`,
  `PaperLib.Matrix.le_rigidity_cauchyDisjoint_of_sq_logb_le`,
  `PaperLib.Matrix.le_rigidity_cauchyDisjoint_of_sq_log2_le`,
  `PaperLib.Matrix.le_rigidity_cauchyDisjoint_logb_card`,
  `PaperLib.Matrix.le_rigidity_cauchyDisjoint`: explicit Cauchy matrix instantiations over finite
  fields with `2 * n ≤ Fintype.card F` (general base `b ≥ 2`, base `2`, and base `q = |F|`).

## References

* M. A. Shokrollahi, D. A. Spielman, and V. Stemann, *A remark on matrix rigidity*, Information
  Processing Letters **64** (1997), no. 6, 283–285, `doi:10.1016/S0020-0190(97)00190-7`.
* S. V. Lokam, *Complexity Lower Bounds using Linear Algebra*, Foundations and Trends in
  Theoretical Computer Science **4** (2009), no. 1–2, 1–155, `doi:10.1561/0400000011`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, New York,
  1998, Section IV.2, Theorem 10, `doi:10.1007/978-1-4612-0619-4`.
* R. M. Roth and A. Lempel, *On MDS codes via Cauchy matrices*, IEEE Transactions on Information
  Theory **35** (1989), no. 6, 1314–1319, `doi:10.1109/18.45291`.
* T. Kővári, V. T. Sós, and P. Turán, *On a problem of K. Zarankiewicz*, Colloquium Mathematicum
  **3** (1954), no. 1, 50–57, `doi:10.4064/cm-3-1-50-57`.

## Tags

matrix rigidity, totally nonsingular, totally regular, Cauchy matrix, Kővári–Sós–Turán, finite field
-/

public section

namespace PaperLib.Matrix

open Finset
open scoped _root_.Matrix

/-! ### 1. Transpose invariance and total nonsingularity bridges -/

section Bridges

variable {m n F : Type*} [Field F]

/-- Transpose invariance of matrix rigidity: `Aᵀ.rigidity r = A.rigidity r`. -/
@[simp]
theorem rigidity_transpose [Fintype m] [Fintype n] (A : _root_.Matrix m n F) (r : ℕ) :
    Aᵀ.rigidity r = A.rigidity r := by
  classical
  have hle : ∀ (M : _root_.Matrix m n F), Mᵀ.rigidity r ≤ M.rigidity r := by
    intro M
    obtain ⟨B, hBrk, hBcard⟩ := _root_.Matrix.exists_rigidity_eq M r
    have hBTrk : Bᵀ.rank ≤ r := by
      simpa only [_root_.Matrix.rank_transpose] using hBrk
    have hdiff : _root_.Matrix.diffCount Mᵀ Bᵀ = _root_.Matrix.diffCount M B := by
      rw [_root_.Matrix.diffCount_eq_card_filter, _root_.Matrix.diffCount_eq_card_filter]
      refine Finset.card_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.swap_injective h
      · intro q hq
        refine ⟨Prod.swap q, ?_, Prod.swap_swap q⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq
    exact (_root_.Matrix.rigidity_le hBTrk).trans (hdiff.trans hBcard).le
  have hge : ∀ (M : _root_.Matrix n m F), Mᵀ.rigidity r ≤ M.rigidity r := by
    intro M
    obtain ⟨B, hBrk, hBcard⟩ := _root_.Matrix.exists_rigidity_eq M r
    have hBTrk : Bᵀ.rank ≤ r := by
      simpa only [_root_.Matrix.rank_transpose] using hBrk
    have hdiff : _root_.Matrix.diffCount Mᵀ Bᵀ = _root_.Matrix.diffCount M B := by
      rw [_root_.Matrix.diffCount_eq_card_filter, _root_.Matrix.diffCount_eq_card_filter]
      refine Finset.card_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.swap_injective h
      · intro q hq
        refine ⟨Prod.swap q, ?_, Prod.swap_swap q⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq
    exact (_root_.Matrix.rigidity_le hBTrk).trans (hdiff.trans hBcard).le
  exact le_antisymm (hle A) (by simpa only [_root_.Matrix.transpose_transpose] using hge Aᵀ)

/-- Over a field, `PaperLib.Matrix.IsTotallyNonsingular` coincides with
`_root_.Matrix.IsTotallyRegular`. -/
theorem isTotallyNonsingular_iff_isTotallyRegular (M : _root_.Matrix m n F) :
    IsTotallyNonsingular M ↔ M.IsTotallyRegular := by
  rw [isTotallyNonsingular_iff]
  constructor
  · intro h k f g hf hg
    exact h k ⟨f, hf⟩ ⟨g, hg⟩
  · intro h k f g
    exact h k f g f.injective g.injective

/-- Shifting the second node vector by negation identifies the additive-kernel Cauchy matrix
`PaperLib.Matrix.cauchy a (-b)` with the difference-kernel Cauchy matrix `_root_.Matrix.cauchy a b`.
-/
theorem cauchy_neg_eq_sub (a : m → F) (b : n → F) :
    PaperLib.Matrix.cauchy a (-b) = _root_.Matrix.cauchy a b := by
  ext i j
  simp only [PaperLib.Matrix.cauchy_apply, _root_.Matrix.cauchy_apply, Pi.neg_apply,
    sub_eq_add_neg]

end Bridges

/-! ### 2. Base-`b` untouched rectangle lemma via Kővári–Sós–Turán -/

section Rectangle

/-- For `b ≥ 2` and `0 ≤ w ≤ 1 / 2`, convexity of `u ↦ 2 ^ (-u)` on `[0, 1]` yields
`b ^ (-(2 * w)) ≤ 1 - w`. -/
private theorem rpow_neg_two_mul_le_one_sub {b w : ℝ} (hb : 2 ≤ b) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1 / 2) :
    b ^ (-(2 * w)) ≤ 1 - w := by
  have hbpos : (0 : ℝ) < b := by linarith
  have htwo : (2 : ℝ) ^ (-(2 * w)) ≤ 1 - w := by
    have hbern := rpow_one_add_le_one_add_mul_self (s := -1 / 2) (by norm_num) (p := 2 * w)
      (by linarith) (by linarith)
    calc
      (2 : ℝ) ^ (-(2 * w)) = (1 + -1 / 2) ^ (2 * w) := by
        rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
        norm_num
      _ ≤ 1 + 2 * w * (-1 / 2) := hbern
      _ = 1 - w := by ring
  have hmono : b ^ (-(2 * w)) ≤ (2 : ℝ) ^ (-(2 * w)) := by
    rw [Real.rpow_neg hbpos.le, Real.rpow_neg two_pos.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos two_pos _) ?_
    exact Real.rpow_le_rpow two_pos.le hb (by linarith)
  exact hmono.trans htwo

/-- Numerical core of `PaperLib.Matrix.exists_disjoint_product_of_card_lt_logb`: if `2 ≤ b`,
`1 ≤ r`, `n ≤ r * b ^ (r + 1)`, and `s < N / (2 * (r + 1)) * Real.logb b (n / r)`, then `s < N`
and `r * N ^ (r + 1) < n * (N - s) ^ (r + 1)`. -/
private theorem lt_and_mul_pow_lt_logb {b : ℝ} {n r N s : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    (hn : (n : ℝ) ≤ (r : ℝ) * b ^ (r + 1))
    (hs : (s : ℝ) < (N : ℝ) / (2 * ((r : ℝ) + 1)) * Real.logb b ((n : ℝ) / (r : ℝ))) :
    s < N ∧ (r : ℝ) * (N : ℝ) ^ (r + 1) < (n : ℝ) * ((N : ℝ) - (s : ℝ)) ^ (r + 1) := by
  set L : ℝ := Real.logb b ((n : ℝ) / (r : ℝ)) with hLdef
  set w : ℝ := L / (2 * ((r : ℝ) + 1)) with hwdef
  have hb1 : (1 : ℝ) < b := by linarith
  have hbpos : (0 : ℝ) < b := by linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr1 : (0 : ℝ) < 2 * ((r : ℝ) + 1) := by positivity
  have hsw : (s : ℝ) < (N : ℝ) * w := hs.trans_eq (by rw [hwdef]; ring)
  have hw : 0 < w :=
    pos_of_mul_pos_right (lt_of_le_of_lt (Nat.cast_nonneg s) hsw) (Nat.cast_nonneg N)
  have hL : 0 < L := (div_pos_iff_of_pos_right hr1).mp hw
  have hNpos : (0 : ℝ) < (N : ℝ) :=
    pos_of_mul_pos_left (lt_of_le_of_lt (Nat.cast_nonneg s) hsw) hw.le
  have hnr : (0 : ℝ) < (n : ℝ) / (r : ℝ) := by
    refine lt_of_le_of_ne (by positivity) fun h ↦ ?_
    rw [hLdef, ← h, Real.logb_zero] at hL
    exact lt_irrefl _ hL
  have hnpos : (0 : ℝ) < (n : ℝ) := (div_pos_iff_of_pos_right hrpos).mp hnr
  have hLle : L ≤ (r : ℝ) + 1 := by
    rw [hLdef, Real.logb_le_iff_le_rpow hb1 hnr, div_le_iff₀ hrpos,
      show (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast, mul_comm]
    exact hn
  have hw1 : w ≤ 1 / 2 := (div_le_iff₀ hr1).mpr (by linarith)
  have hgap : (N : ℝ) * (1 - w) < (N : ℝ) - (s : ℝ) := by
    linarith [show (N : ℝ) * (1 - w) = (N : ℝ) - (N : ℝ) * w by ring]
  have hNw0 : 0 ≤ (N : ℝ) * (1 - w) := mul_nonneg hNpos.le (by linarith)
  have hrn : (r : ℝ) / (n : ℝ) ≤ (1 - w) ^ (r + 1) := by
    have hbL : b ^ (-L) = (r : ℝ) / (n : ℝ) := by
      rw [Real.rpow_neg hbpos.le, hLdef, Real.rpow_logb hbpos hb1.ne' hnr, inv_div]
    calc
      (r : ℝ) / (n : ℝ) = b ^ (-L) := hbL.symm
      _ = (b ^ (-(2 * w))) ^ (r + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbpos.le, hwdef]
        congr 1
        push_cast
        field_simp
      _ ≤ (1 - w) ^ (r + 1) :=
        pow_le_pow_left₀ (Real.rpow_nonneg hbpos.le _)
          (rpow_neg_two_mul_le_one_sub hb hw.le hw1) _
  have hsN : (s : ℝ) < (N : ℝ) := by linarith
  refine ⟨by exact_mod_cast hsN, ?_⟩
  calc
    (r : ℝ) * (N : ℝ) ^ (r + 1) = (n : ℝ) * ((r : ℝ) / (n : ℝ) * (N : ℝ) ^ (r + 1)) := by
      field_simp
    _ ≤ (n : ℝ) * ((1 - w) ^ (r + 1) * (N : ℝ) ^ (r + 1)) := by gcongr
    _ = (n : ℝ) * ((N : ℝ) * (1 - w)) ^ (r + 1) := by rw [mul_pow]; ring
    _ < (n : ℝ) * ((N : ℝ) - (s : ℝ)) ^ (r + 1) := by gcongr

/-- **Base-`b` untouched rectangle lemma** (generalizing `Cslib.exists_disjoint_product_of_card_lt`
from base `2` to any real base `b ≥ 2`): if `1 ≤ r`, `Fintype.card β ≤ r * b ^ (r + 1)`, and
`S : Finset (α × β)` satisfies
`#S < (Fintype.card β * (Fintype.card α - r)) / (2 * (r + 1)) * Real.logb b (Fintype.card β / r)`,
then there exist `I : Finset α` and `J : Finset β` with `#I = r + 1`, `#J = r + 1`, and
`Disjoint (I ×ˢ J) S`. -/
theorem exists_disjoint_product_of_card_lt_logb {α β : Type*} [Fintype α] [Fintype β]
    (S : Finset (α × β)) {b : ℝ} {r : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    (hn : (Fintype.card β : ℝ) ≤ (r : ℝ) * b ^ (r + 1))
    (hS : (#S : ℝ) <
      (Fintype.card β : ℝ) * ((Fintype.card α - r : ℕ) : ℝ) / (2 * ((r : ℝ) + 1)) *
        Real.logb b ((Fintype.card β : ℝ) / (r : ℝ))) :
    ∃ I : Finset α, ∃ J : Finset β, #I = r + 1 ∧ #J = r + 1 ∧ Disjoint (I ×ˢ J) S := by
  classical
  have hrm : r < Fintype.card α := by
    by_contra h
    have hsub : Fintype.card α - r = 0 := by omega
    rw [hsub, Nat.cast_zero, mul_zero, zero_div, zero_mul] at hS
    exact not_lt_of_ge (Nat.cast_nonneg #S) hS
  by_contra hne
  simp only [not_exists, not_and] at hne
  have hK := Cslib.kovari_sos_turan (Finset.univ \ S) (s := r + 1) fun I J hI hJ hsub ↦
    hne I J hI hJ (Finset.disjoint_left.mpr fun p hp hpS ↦ (Finset.mem_sdiff.mp (hsub hp)).2 hpS)
  rw [Finset.card_univ_sdiff, Fintype.card_prod, Nat.add_sub_cancel,
    show Fintype.card α + 1 - (r + 1) = Fintype.card α - r by omega] at hK
  generalize Fintype.card α = m at hrm hK hS
  generalize Fintype.card β = n at hn hK hS
  have hmn : m * n = (m - r) * n + r * n := by
    rw [← add_mul, Nat.sub_add_cancel hrm.le]
  rw [show m * n - #S - r * n = (m - r) * n - #S by omega, mul_comm n (m - r)] at hK
  rw [mul_comm (n : ℝ) ((m - r : ℕ) : ℝ)] at hS
  generalize hN : (m - r) * n = N at hK hS
  have hNcast : ((m - r : ℕ) : ℝ) * (n : ℝ) = (N : ℝ) := by exact_mod_cast hN
  rw [hNcast] at hS
  obtain ⟨hSN, hlt⟩ := lt_and_mul_pow_lt_logb hb hr hn hS
  have hK' : (n : ℝ) * ((N : ℝ) - (#S : ℝ)) ^ (r + 1) ≤ (r : ℝ) * (N : ℝ) ^ (r + 1) := by
    rw [← Nat.cast_sub hSN.le]
    exact_mod_cast hK
  linarith

end Rectangle

/-! ### 3. Shokrollahi–Spielman–Stemann rigidity lower bounds -/

section TotallyNonsingularRigidity

/-- From `2 ≤ b`, `1 ≤ r`, and `(Real.logb b n) ^ 2 ≤ r`, deduce `n ≤ r * b ^ (r + 1)`. -/
private theorem natCast_le_mul_pow_of_sq_logb_le {b : ℝ} {n r : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    (hsq : (Real.logb b (n : ℝ)) ^ 2 ≤ (r : ℝ)) :
    (n : ℝ) ≤ (r : ℝ) * b ^ (r + 1) := by
  have hb1 : (1 : ℝ) < b := by linarith
  have hbpos : (0 : ℝ) < b := by linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [Nat.cast_zero]
    positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hlog_le : Real.logb b (n : ℝ) ≤ (r : ℝ) + 1 := by
    by_cases hbn : (n : ℝ) ≤ b
    · have h1 : Real.logb b (n : ℝ) ≤ 1 := by
        rw [Real.logb_le_iff_le_rpow hb1 hnpos, Real.rpow_one]
        exact hbn
      linarith
    · push Not at hbn
      have hgt1 : 1 < Real.logb b (n : ℝ) := by
        rw [Real.lt_logb_iff_rpow_lt hb1 hnpos, Real.rpow_one]
        exact hbn
      nlinarith
  have hnr_le : (n : ℝ) / (r : ℝ) ≤ b ^ (r + 1) := by
    have hlog_div : Real.logb b ((n : ℝ) / (r : ℝ)) ≤ ((r + 1 : ℕ) : ℝ) := by
      rw [Real.logb_div hnpos.ne' hrpos.ne']
      have hlogr : 0 ≤ Real.logb b (r : ℝ) := Real.logb_nonneg hb1 hr1
      push_cast
      linarith
    have hdiv_pos : (0 : ℝ) < (n : ℝ) / (r : ℝ) := div_pos hnpos hrpos
    have hpow := (Real.logb_le_iff_le_rpow hb1 hdiv_pos).mp hlog_div
    simpa only [Real.rpow_natCast] using hpow
  have := (div_le_iff₀ hrpos).mp hnr_le
  linarith

/-- At target rank `0`, the rigidity of any totally nonsingular `m × n` matrix equals
`Fintype.card m * Fintype.card n` (every entry is a `1 × 1` minor and therefore nonzero). -/
theorem IsTotallyNonsingular.rigidity_zero {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    {M : _root_.Matrix m n F} (hM : IsTotallyNonsingular M) :
    M.rigidity 0 = Fintype.card m * Fintype.card n := by
  classical
  rw [_root_.Matrix.rigidity_zero, _root_.Matrix.diffCount_eq_card_filter]
  have hfilt :
      (Finset.univ.filter fun p : m × n ↦ M p.1 p.2 ≠ (0 : _root_.Matrix m n F) p.1 p.2) =
        Finset.univ := by
    rw [Finset.filter_eq_self]
    intro p _
    exact hM.entry_ne_zero p.1 p.2
  rw [hfilt, Finset.card_univ, Fintype.card_prod]

/-- **Shokrollahi–Spielman–Stemann general base-`b` rigidity lower bound**: for any field `F`,
finite index types `m, n`, totally nonsingular matrix `M : Matrix m n F`, real base `b ≥ 2`, and
`1 ≤ r` with `Fintype.card n ≤ r * b ^ (r + 1)`,
`(Fintype.card n * (Fintype.card m - r) / (2 * (r + 1))) * Real.logb b (Fintype.card n / r)` is
at most `M.rigidity r`. -/
theorem IsTotallyNonsingular.le_rigidity_logb {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    {M : _root_.Matrix m n F} (hM : IsTotallyNonsingular M) {b : ℝ} {r : ℕ} (hb : 2 ≤ b)
    (hr : 1 ≤ r) (hn : (Fintype.card n : ℝ) ≤ (r : ℝ) * b ^ (r + 1)) :
    (Fintype.card n : ℝ) * ((Fintype.card m - r : ℕ) : ℝ) / (2 * ((r : ℝ) + 1)) *
        Real.logb b ((Fintype.card n : ℝ) / (r : ℝ)) ≤
      (M.rigidity r : ℝ) := by
  classical
  by_contra hlt
  obtain ⟨B, hB, hMB⟩ := _root_.Matrix.exists_rigidity_eq M r
  set S : Finset (m × n) := Finset.univ.filter fun p : m × n ↦ M p.1 p.2 ≠ B p.1 p.2 with hSdef
  have hS : (#S : ℝ) <
      (Fintype.card n : ℝ) * ((Fintype.card m - r : ℕ) : ℝ) / (2 * ((r : ℝ) + 1)) *
        Real.logb b ((Fintype.card n : ℝ) / (r : ℝ)) := by
    rw [hSdef, ← _root_.Matrix.diffCount_eq_card_filter, hMB]
    exact not_le.mp hlt
  obtain ⟨I, J, hI, hJ, hdisj⟩ := exists_disjoint_product_of_card_lt_logb S hb hr hn hS
  have hagree : ∀ i ∈ I, ∀ j ∈ J, M i j = B i j := fun i hi j hj ↦
    by_contra fun hne ↦
      Finset.disjoint_left.mp hdisj
        (show (i, j) ∈ I ×ˢ J from Finset.mem_product.mpr ⟨hi, hj⟩)
        (by simp [hSdef, hne])
  let f : Fin (r + 1) ↪ m :=
    ⟨Subtype.val ∘ (I.equivFinOfCardEq hI).symm,
      Subtype.val_injective.comp (Equiv.injective _)⟩
  let g : Fin (r + 1) ↪ n :=
    ⟨Subtype.val ∘ (J.equivFinOfCardEq hJ).symm,
      Subtype.val_injective.comp (Equiv.injective _)⟩
  have hsub : M.submatrix f g = B.submatrix f g := by
    ext a b
    exact hagree _ (Subtype.prop _) _ (Subtype.prop _)
  have hdet : (B.submatrix f g).det ≠ 0 := hsub ▸ hM.det_submatrix_ne_zero f g
  have hrank : (B.submatrix f g).rank = r + 1 := by
    rw [_root_.Matrix.rank_of_isUnit _
      ((_root_.Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)),
      Fintype.card_fin]
  have hle : r + 1 ≤ r := hrank ▸ (_root_.Matrix.rank_submatrix_le B f g).trans hB
  omega

/-- **Square Shokrollahi–Spielman–Stemann rigidity lower bound**: for an `n × n` totally
nonsingular matrix `M` (`n = Fintype.card ι`) over any field `F`, any real base `b ≥ 2`, and
`1 ≤ r` with `(Real.logb b n) ^ 2 ≤ r` and `4 * r ≤ n`,
`(3 / 16 : ℝ) * ((n : ℝ) ^ 2 / r) * Real.logb b (n / r) ≤ (M.rigidity r : ℝ)`. -/
theorem IsTotallyNonsingular.le_rigidity_of_sq_logb_le {ι F : Type*} [Fintype ι] [Field F]
    {M : _root_.Matrix ι ι F} (hM : IsTotallyNonsingular M) {b : ℝ} {r : ℕ} (hb : 2 ≤ b)
    (hr : 1 ≤ r) (hsq : (Real.logb b (Fintype.card ι : ℝ)) ^ 2 ≤ (r : ℝ))
    (h4r : 4 * r ≤ Fintype.card ι) :
    (3 / 16 : ℝ) * (((Fintype.card ι : ℝ) ^ 2) / (r : ℝ)) *
        Real.logb b ((Fintype.card ι : ℝ) / (r : ℝ)) ≤
      (M.rigidity r : ℝ) := by
  set N : ℕ := Fintype.card ι with hNdef
  have hb1 : (1 : ℝ) < b := by linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrN : r ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNr_ge1 : (1 : ℝ) ≤ (N : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hrpos, one_mul]
    exact_mod_cast hrN
  have hlog_nonneg : 0 ≤ Real.logb b ((N : ℝ) / (r : ℝ)) := Real.logb_nonneg hb1 hNr_ge1
  have hsub_ge : (3 / 4 : ℝ) * (N : ℝ) ≤ ((N - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub hrN]
    have h4r' : 4 * (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4r
    linarith
  have hr_plus_le : 2 * ((r : ℝ) + 1) ≤ 4 * (r : ℝ) := by linarith
  have hfrac :
      (3 / 16 : ℝ) * (((N : ℝ) ^ 2) / (r : ℝ)) ≤
        (N : ℝ) * ((N - r : ℕ) : ℝ) / (2 * ((r : ℝ) + 1)) := by
    have hstep1 :
        (3 / 16 : ℝ) * (((N : ℝ) ^ 2) / (r : ℝ)) =
          (N : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) / (4 * (r : ℝ)) := by
      field_simp
      ring
    rw [hstep1]
    calc
      (N : ℝ) * ((3 / 4 : ℝ) * (N : ℝ)) / (4 * (r : ℝ))
          ≤ (N : ℝ) * ((N - r : ℕ) : ℝ) / (4 * (r : ℝ)) := by gcongr
      _ ≤ (N : ℝ) * ((N - r : ℕ) : ℝ) / (2 * ((r : ℝ) + 1)) := by gcongr
  have hbase := hM.le_rigidity_logb hb hr (natCast_le_mul_pow_of_sq_logb_le hb hr hsq)
  calc
    (3 / 16 : ℝ) * (((N : ℝ) ^ 2) / (r : ℝ)) * Real.logb b ((N : ℝ) / (r : ℝ))
        ≤ (N : ℝ) * ((N - r : ℕ) : ℝ) / (2 * ((r : ℝ) + 1)) *
            Real.logb b ((N : ℝ) / (r : ℝ)) := by gcongr
    _ ≤ (M.rigidity r : ℝ) := hbase

/-- Weaker `(n ^ 2 - n) / r` corollary of
`PaperLib.Matrix.IsTotallyNonsingular.le_rigidity_of_sq_logb_le`: for an `n × n` totally
nonsingular matrix `M` (`n = Fintype.card ι`) over any field `F`, any real base `b ≥ 2`, and
`1 ≤ r` with `(Real.logb b n) ^ 2 ≤ r` and `4 * r ≤ n`,
`(3 / 16 : ℝ) * (((n : ℝ) ^ 2 - (n : ℝ)) / r) * Real.logb b (n / r) ≤ (M.rigidity r : ℝ)`. -/
theorem IsTotallyNonsingular.le_rigidity_sub_of_sq_logb_le {ι F : Type*} [Fintype ι] [Field F]
    {M : _root_.Matrix ι ι F} (hM : IsTotallyNonsingular M) {b : ℝ} {r : ℕ} (hb : 2 ≤ b)
    (hr : 1 ≤ r) (hsq : (Real.logb b (Fintype.card ι : ℝ)) ^ 2 ≤ (r : ℝ))
    (h4r : 4 * r ≤ Fintype.card ι) :
    (3 / 16 : ℝ) * ((((Fintype.card ι : ℝ) ^ 2) - (Fintype.card ι : ℝ)) / (r : ℝ)) *
        Real.logb b ((Fintype.card ι : ℝ) / (r : ℝ)) ≤
      (M.rigidity r : ℝ) := by
  have hb1 : (1 : ℝ) < b := by linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hNr_ge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hrpos, one_mul]
    exact_mod_cast (show r ≤ Fintype.card ι by omega)
  have hlog_nonneg : 0 ≤ Real.logb b ((Fintype.card ι : ℝ) / (r : ℝ)) :=
    Real.logb_nonneg hb1 hNr_ge1
  have hsub_le : (Fintype.card ι : ℝ) ^ 2 - (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  exact (by gcongr : (3 / 16 : ℝ) *
      ((((Fintype.card ι : ℝ) ^ 2) - (Fintype.card ι : ℝ)) / (r : ℝ)) *
        Real.logb b ((Fintype.card ι : ℝ) / (r : ℝ)) ≤
      (3 / 16 : ℝ) * (((Fintype.card ι : ℝ) ^ 2) / (r : ℝ)) *
        Real.logb b ((Fintype.card ι : ℝ) / (r : ℝ))).trans
    (hM.le_rigidity_of_sq_logb_le hb hr hsq h4r)

end TotallyNonsingularRigidity

/-! ### 4. Cauchy matrix rigidity and explicit finite-field construction -/

section FiniteFieldCauchy

/-- Over any field `F`, the difference-kernel Cauchy matrix `_root_.Matrix.cauchy a b` is
totally nonsingular whenever `a` and `b` are injective with disjoint ranges (`a i ≠ b j`). -/
theorem isTotallyNonsingular_cauchy_sub {m n F : Type*} [Field F] {a : m → F} {b : n → F}
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j) :
    IsTotallyNonsingular (_root_.Matrix.cauchy a b) := by
  rw [isTotallyNonsingular_iff]
  intro k f g
  have htn : IsTotallyNonsingular (PaperLib.Matrix.cauchy (a ∘ f) (-(b ∘ g))) :=
    isTotallyNonsingular_cauchy (ha.comp f.injective)
      (neg_injective.comp (hb.comp g.injective)) fun i j h ↦
        hab (f i) (g j)
          (sub_eq_zero.mp (by simpa only [Function.comp_apply, Pi.neg_apply,
            sub_eq_add_neg] using h))
  rw [cauchy_neg_eq_sub, isTotallyNonsingular_iff] at htn
  exact htn k (Function.Embedding.refl (Fin k)) (Function.Embedding.refl (Fin k))

/-- **Cauchy matrix rigidity over an arbitrary field `F`**: for any field `F`, finite index type
`ι`, injective node vectors `x, y : ι → F` with `x i ≠ y j` for all `i, j`, real base `b ≥ 2`,
and `1 ≤ r` with `(Real.logb b (Fintype.card ι)) ^ 2 ≤ r` and `4 * r ≤ Fintype.card ι`,
the difference-kernel Cauchy matrix `_root_.Matrix.cauchy x y` satisfies
`(3 / 16) * ((Fintype.card ι) ^ 2 / r) * Real.logb b (Fintype.card ι / r) ≤
  (_root_.Matrix.cauchy x y).rigidity r`. -/
theorem le_rigidity_cauchy_of_sq_logb_le {ι F : Type*} [Fintype ι] [Field F] {b : ℝ} {r : ℕ}
    {x y : ι → F} (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) (hb : 2 ≤ b) (hr : 1 ≤ r)
    (hsq : (Real.logb b (Fintype.card ι : ℝ)) ^ 2 ≤ (r : ℝ)) (h4r : 4 * r ≤ Fintype.card ι) :
    (3 / 16 : ℝ) * (((Fintype.card ι : ℝ) ^ 2) / (r : ℝ)) *
        Real.logb b ((Fintype.card ι : ℝ) / (r : ℝ)) ≤
      ((_root_.Matrix.cauchy x y).rigidity r : ℝ) :=
  (isTotallyNonsingular_cauchy_sub hx hy hxy).le_rigidity_of_sq_logb_le hb hr hsq h4r

/-- **Base-`2` Cauchy matrix rigidity over an arbitrary field `F`**: specialization of
`PaperLib.Matrix.le_rigidity_cauchy_of_sq_logb_le` to base `b = 2`, preserving the asymptotic
`Real.logb 2 (Fintype.card ι / r)` factor in the regime
`(Real.logb 2 (Fintype.card ι)) ^ 2 ≤ r` and `4 * r ≤ Fintype.card ι`. -/
theorem le_rigidity_cauchy_of_sq_log2_le {ι F : Type*} [Fintype ι] [Field F] {r : ℕ}
    {x y : ι → F} (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i ≠ y j) (hr : 1 ≤ r)
    (hsq : (Real.logb 2 (Fintype.card ι : ℝ)) ^ 2 ≤ (r : ℝ)) (h4r : 4 * r ≤ Fintype.card ι) :
    (3 / 16 : ℝ) * (((Fintype.card ι : ℝ) ^ 2) / (r : ℝ)) *
        Real.logb 2 ((Fintype.card ι : ℝ) / (r : ℝ)) ≤
      ((_root_.Matrix.cauchy x y).rigidity r : ℝ) :=
  le_rigidity_cauchy_of_sq_logb_le hx hy hxy le_rfl hr hsq h4r

/-- Finite-field base-`q` (`q = Fintype.card F`) and `(n ^ 2 - n) / r` specialization of Cauchy
matrix rigidity. Prefer `PaperLib.Matrix.le_rigidity_cauchy_of_sq_logb_le` or
`PaperLib.Matrix.le_rigidity_cauchy_of_sq_log2_le` for the stronger `n ^ 2 / r` bound over
arbitrary fields and bases `b ≥ 2` (preserving the asymptotic `log (n / r)` factor). -/
theorem le_rigidity_cauchy_sub_of_sq_logb_le {F : Type*} [Field F] [Fintype F] {n r : ℕ}
    {a b : Fin n → F} (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (hr : 1 ≤ r)
    (hsq : (Real.logb (Fintype.card F : ℝ) (n : ℝ)) ^ 2 ≤ (r : ℝ)) (h4r : 4 * r ≤ n) :
    (3 / 16 : ℝ) * ((((n : ℝ) ^ 2) - (n : ℝ)) / (r : ℝ)) *
        Real.logb (Fintype.card F : ℝ) ((n : ℝ) / (r : ℝ)) ≤
      ((_root_.Matrix.cauchy a b).rigidity r : ℝ) := by
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card
  simpa only [Fintype.card_fin] using
    (isTotallyNonsingular_cauchy_sub ha hb hab).le_rigidity_sub_of_sq_logb_le hq hr
      (by simpa only [Fintype.card_fin] using hsq)
      (by simpa only [Fintype.card_fin] using h4r)

/-- Explicit `n × n` difference-kernel Cauchy matrix `(a_i - b_j)⁻¹` over any finite field `F`
with `hq : 2 * n ≤ Fintype.card F` (`n` implicit), using the first `n` and next `n` elements of
`F` under `Fintype.equivFin F`. -/
@[expose]
noncomputable def cauchyDisjoint (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (hq : 2 * n ≤ Fintype.card F) : _root_.Matrix (Fin n) (Fin n) F :=
  let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let a : Fin n → F := fun i ↦ e.symm ⟨i.val, by omega⟩
  let b : Fin n → F := fun j ↦ e.symm ⟨n + j.val, by omega⟩
  _root_.Matrix.cauchy a b

/-- Entrywise formula for `PaperLib.Matrix.cauchyDisjoint`. -/
theorem cauchyDisjoint_apply (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (hq : 2 * n ≤ Fintype.card F) (i j : Fin n) :
    cauchyDisjoint F hq i j =
      ((Fintype.equivFin F).symm ⟨i.val, by omega⟩ -
        (Fintype.equivFin F).symm ⟨n + j.val, by omega⟩)⁻¹ :=
  rfl

/-- For every finite field `F` with `2 * n ≤ Fintype.card F`, `PaperLib.Matrix.cauchyDisjoint F hq`
is totally nonsingular. -/
theorem isTotallyNonsingular_cauchyDisjoint (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (hq : 2 * n ≤ Fintype.card F) :
    IsTotallyNonsingular (cauchyDisjoint F hq) := by
  let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let a : Fin n → F := fun i ↦ e.symm ⟨i.val, by omega⟩
  let b : Fin n → F := fun j ↦ e.symm ⟨n + j.val, by omega⟩
  have ha : Function.Injective a := fun i₁ i₂ h ↦ by
    have hval : i₁.val = i₂.val :=
      congrArg (Fin.val : Fin (Fintype.card F) → ℕ) (e.symm.injective h)
    exact Fin.ext hval
  have hb : Function.Injective b := fun j₁ j₂ h ↦ by
    have hval : n + j₁.val = n + j₂.val :=
      congrArg (Fin.val : Fin (Fintype.card F) → ℕ) (e.symm.injective h)
    exact Fin.ext (by omega)
  have hab : ∀ i j, a i ≠ b j := fun i j h ↦ by
    have hval : i.val = n + j.val :=
      congrArg (Fin.val : Fin (Fintype.card F) → ℕ) (e.symm.injective h)
    have hi : i.val < n := i.isLt
    omega
  change IsTotallyNonsingular (_root_.Matrix.cauchy a b)
  exact isTotallyNonsingular_cauchy_sub ha hb hab

/-- **Explicit finite-field Cauchy rigidity theorem (general base `b ≥ 2`)**: over any finite
field `F` with `2 * n ≤ Fintype.card F`, the explicit `n × n` Cauchy matrix
`PaperLib.Matrix.cauchyDisjoint F hq` satisfies
`(3 / 16) * (n ^ 2 / r) * Real.logb b (n / r) ≤ (cauchyDisjoint F hq).rigidity r`
for every real base `b ≥ 2` and every `1 ≤ r` with `(Real.logb b n) ^ 2 ≤ r` and `4 * r ≤ n`. -/
theorem le_rigidity_cauchyDisjoint_of_sq_logb_le (F : Type*) [Field F] [Fintype F] {b : ℝ}
    {n r : ℕ} (hq : 2 * n ≤ Fintype.card F) (hb : 2 ≤ b) (hr : 1 ≤ r)
    (hsq : (Real.logb b (n : ℝ)) ^ 2 ≤ (r : ℝ)) (h4r : 4 * r ≤ n) :
    (3 / 16 : ℝ) * (((n : ℝ) ^ 2) / (r : ℝ)) * Real.logb b ((n : ℝ) / (r : ℝ)) ≤
      ((cauchyDisjoint F hq).rigidity r : ℝ) := by
  simpa only [Fintype.card_fin] using
    (isTotallyNonsingular_cauchyDisjoint F hq).le_rigidity_of_sq_logb_le hb hr
      (by simpa only [Fintype.card_fin] using hsq)
      (by simpa only [Fintype.card_fin] using h4r)

/-- **Explicit finite-field Cauchy rigidity theorem (base `2`)**: over any finite field `F` with
`2 * n ≤ Fintype.card F`, the explicit `n × n` Cauchy matrix `PaperLib.Matrix.cauchyDisjoint F hq`
satisfies
`(3 / 16) * (n ^ 2 / r) * Real.logb 2 (n / r) ≤ (cauchyDisjoint F hq).rigidity r`
for every `1 ≤ r` with `(Real.logb 2 n) ^ 2 ≤ r` and `4 * r ≤ n`. -/
theorem le_rigidity_cauchyDisjoint_of_sq_log2_le (F : Type*) [Field F] [Fintype F] {n r : ℕ}
    (hq : 2 * n ≤ Fintype.card F) (hr : 1 ≤ r)
    (hsq : (Real.logb 2 (n : ℝ)) ^ 2 ≤ (r : ℝ)) (h4r : 4 * r ≤ n) :
    (3 / 16 : ℝ) * (((n : ℝ) ^ 2) / (r : ℝ)) * Real.logb 2 ((n : ℝ) / (r : ℝ)) ≤
      ((cauchyDisjoint F hq).rigidity r : ℝ) :=
  le_rigidity_cauchyDisjoint_of_sq_logb_le F hq le_rfl hr hsq h4r

/-- **Explicit finite-field Cauchy rigidity theorem (base `q = Fintype.card F`)**: over any finite
field `F` with `2 * n ≤ Fintype.card F`, the explicit `n × n` Cauchy matrix
`PaperLib.Matrix.cauchyDisjoint F hq` satisfies
`(3 / 16) * (n ^ 2 / r) * Real.logb q (n / r) ≤ (cauchyDisjoint F hq).rigidity r`
for every `1 ≤ r` with `4 * r ≤ n`, where `q = Fintype.card F`. The condition
`(Real.logb q n) ^ 2 ≤ r` is automatic from `2 * n ≤ q` and `1 ≤ r`. -/
theorem le_rigidity_cauchyDisjoint_logb_card (F : Type*) [Field F] [Fintype F] {n r : ℕ}
    (hq : 2 * n ≤ Fintype.card F) (hr : 1 ≤ r) (h4r : 4 * r ≤ n) :
    (3 / 16 : ℝ) * (((n : ℝ) ^ 2) / (r : ℝ)) *
        Real.logb (Fintype.card F : ℝ) ((n : ℝ) / (r : ℝ)) ≤
      ((cauchyDisjoint F hq).rigidity r : ℝ) := by
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnq : (n : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast (show n ≤ Fintype.card F by omega)
  have hlog0 : 0 ≤ Real.logb (Fintype.card F : ℝ) (n : ℝ) := Real.logb_nonneg hq1 hn1
  have hlog1 : Real.logb (Fintype.card F : ℝ) (n : ℝ) ≤ 1 := by
    rw [Real.logb_le_iff_le_rpow hq1 hnpos, Real.rpow_one]
    exact hnq
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsq : (Real.logb (Fintype.card F : ℝ) (n : ℝ)) ^ 2 ≤ (r : ℝ) := by
    rw [sq]
    nlinarith
  exact le_rigidity_cauchyDisjoint_of_sq_logb_le F hq hq2 hr hsq h4r

/-- Finite-field base-`q` (`q = Fintype.card F`) and `(n ^ 2 - n) / r` corollary for
`PaperLib.Matrix.cauchyDisjoint F hq`. Prefer
`PaperLib.Matrix.le_rigidity_cauchyDisjoint_of_sq_logb_le` or
`PaperLib.Matrix.le_rigidity_cauchyDisjoint_of_sq_log2_le` for the stronger `n ^ 2 / r` bound
preserving the asymptotic `log (n / r)` factor, or
`PaperLib.Matrix.le_rigidity_cauchyDisjoint_logb_card` for the base-`q` bound without the
redundant `hsq` hypothesis. -/
theorem le_rigidity_cauchyDisjoint (F : Type*) [Field F] [Fintype F] {n r : ℕ}
    (hq : 2 * n ≤ Fintype.card F) (hr : 1 ≤ r)
    (hsq : (Real.logb (Fintype.card F : ℝ) (n : ℝ)) ^ 2 ≤ (r : ℝ)) (h4r : 4 * r ≤ n) :
    (3 / 16 : ℝ) * ((((n : ℝ) ^ 2) - (n : ℝ)) / (r : ℝ)) *
        Real.logb (Fintype.card F : ℝ) ((n : ℝ) / (r : ℝ)) ≤
      ((cauchyDisjoint F hq).rigidity r : ℝ) := by
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card
  simpa only [Fintype.card_fin] using
    (isTotallyNonsingular_cauchyDisjoint F hq).le_rigidity_sub_of_sq_logb_le hq2 hr
      (by simpa only [Fintype.card_fin] using hsq)
      (by simpa only [Fintype.card_fin] using h4r)

end FiniteFieldCauchy

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness over `ZMod 5` (`q = 5 ≥ 2 * 2`): `cauchyDisjoint (ZMod 5) hq` is
totally nonsingular, totally regular, and has rank-`0` rigidity `4`. -/
example :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hq : 2 * 2 ≤ Fintype.card (ZMod 5) := by norm_num
    let M := cauchyDisjoint (ZMod 5) hq
    IsTotallyNonsingular M ∧ M.IsTotallyRegular ∧ M.rigidity 0 = 4 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hq : 2 * 2 ≤ Fintype.card (ZMod 5) := by norm_num
  have htn : IsTotallyNonsingular (cauchyDisjoint (ZMod 5) hq) :=
    isTotallyNonsingular_cauchyDisjoint (ZMod 5) hq
  refine ⟨htn, (isTotallyNonsingular_iff_isTotallyRegular _).mp htn, ?_⟩
  simpa only [Fintype.card_fin] using htn.rigidity_zero

/-- Concrete sharpness witness: the all-ones `2 × 2` matrix over `ZMod 5` has every entry nonzero,
yet is singular (hence not totally nonsingular) and has rank-`1` rigidity `0`. -/
example :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let A : _root_.Matrix (Fin 2) (Fin 2) (ZMod 5) := _root_.Matrix.of fun _ _ ↦ 1
    (∀ i j, A i j ≠ 0) ∧ ¬ IsTotallyNonsingular A ∧ A.rigidity 1 = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let A : _root_.Matrix (Fin 2) (Fin 2) (ZMod 5) := _root_.Matrix.of fun _ _ ↦ 1
  have hnz : ∀ i j, A i j ≠ 0 := fun _ _ ↦ by
    simp only [A, _root_.Matrix.of_apply, ne_eq, one_ne_zero, not_false_eq_true]
  have hnot : ¬ IsTotallyNonsingular A := by
    intro hA
    have hdet := hA.det_submatrix_ne_zero (Function.Embedding.refl (Fin 2))
      (Function.Embedding.refl (Fin 2))
    have hzero : (A.submatrix (Function.Embedding.refl (Fin 2))
        (Function.Embedding.refl (Fin 2))).det = 0 := by
      simp [A, _root_.Matrix.det_fin_two]
    exact hdet hzero
  have hrk : A.rank ≤ 1 := by
    let u : _root_.Matrix (Fin 2) (Fin 1) (ZMod 5) := _root_.Matrix.of fun _ _ ↦ 1
    let v : _root_.Matrix (Fin 1) (Fin 2) (ZMod 5) := _root_.Matrix.of fun _ _ ↦ 1
    have hfac : A = u * v := by
      ext i j
      simp [A, u, v, _root_.Matrix.mul_apply]
    rw [hfac]
    exact (_root_.Matrix.rank_mul_le_left u v).trans
      (by simpa only [Fintype.card_fin] using _root_.Matrix.rank_le_card_width u)
  exact ⟨hnz, hnot, _root_.Matrix.rigidity_eq_zero_iff.mpr hrk⟩

end Witnesses

end PaperLib.Matrix
