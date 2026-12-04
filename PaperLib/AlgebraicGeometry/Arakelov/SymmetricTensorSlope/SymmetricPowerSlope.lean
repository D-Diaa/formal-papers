module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Power Combinatorics, Iterated Bost–Chen Defects, and Symmetrization Projectors

This module develops the combinatorial, multilinear, and archimedean norm foundations underlying
Arakelov slope bounds for symmetric powers and iterated tensor products of Hermitian and Euclidean
vector bundles:

1. **Symmetric power combinatorics**: `symRank`, `symDegreeCoeff`, `weakCompositionsEquivSym`,
   `card_weakCompositions_eq_symRank`, and slope proportionality `μ(Sym^k E) = k * μ(E)`.
2. **Bost–Chen defects**: `bostChenBinaryDefect`, `tensorPowerDefect`,
   `iterated_tensor_power_slope_le` (`((k - 1) / 2) * log r`, strictly sharper than
   `bostNaiveTensorDefect`), and `m`-fold `iteratedTensorDefect` omitting the largest rank factor.
3. **Symmetrization projector and norm comparison**: `TensorCoord`, `permTensor`, `symProjector`,
   `SymmetricTensorSubspace`, orthogonal projection / contractivity, and two-sided comparison
   between `tensorL2Norm` and `symMonomialNorm` bounded by `1` and `√(k!)`.
4. **Singular-value AM–GM entanglement inequality**: `singularValue_sq_am_gm`,
   `neg_half_log_sum_sq_le_entanglement_bound`, `I_s` sharpness, and semistable consequences.

## Main declarations

* `Arakelov.SymmetricTensorSlope.symRank`, `Arakelov.SymmetricTensorSlope.symDegreeCoeff`,
  `Arakelov.SymmetricTensorSlope.weakCompositionsEquivSym`,
  `Arakelov.SymmetricTensorSlope.card_weakCompositions_eq_symRank`,
  `Arakelov.SymmetricTensorSlope.symRank_cast_mul_eq_mul_symDegreeCoeff`,
  `Arakelov.SymmetricTensorSlope.symPowerSlope_eq_mul_slope`.
* `Arakelov.SymmetricTensorSlope.bostChenBinaryDefect`,
  `Arakelov.SymmetricTensorSlope.tensorPowerDefect`,
  `Arakelov.SymmetricTensorSlope.iterated_tensor_power_slope_le`,
  `Arakelov.SymmetricTensorSlope.iteratedTensorDefect`,
  `Arakelov.SymmetricTensorSlope.mfold_tensor_slope_le_iteratedTensorDefect`.
* `Arakelov.SymmetricTensorSlope.TensorCoord`, `Arakelov.SymmetricTensorSlope.permTensor`,
  `Arakelov.SymmetricTensorSlope.permTensorLin`, `Arakelov.SymmetricTensorSlope.symProjector`,
  `Arakelov.SymmetricTensorSlope.SymmetricTensorSubspace`,
  `Arakelov.SymmetricTensorSlope.symProjector_comp_symProjector`,
  `Arakelov.SymmetricTensorSlope.sum_symProjector_mul_eq`,
  `Arakelov.SymmetricTensorSlope.tensorL2Norm_symProjector_le`,
  `Arakelov.SymmetricTensorSlope.log_symMonomialNorm_sub_log_tensorL2Norm_bounds`.
* `Arakelov.SymmetricTensorSlope.singularValue_sq_am_gm`,
  `Arakelov.SymmetricTensorSlope.neg_half_log_sum_sq_le_entanglement_bound`,
  `Arakelov.SymmetricTensorSlope.neg_half_log_sum_sq_const_eq`,
  `Arakelov.SymmetricTensorSlope.symTwistedDefect`.

tex`,
following Jean-Benoît Bost (2001), *Publ. Math. IHÉS* **93**, 161–221 (§4.1.2), Huayi Chen (2010),
*J. Algebraic Geom.* **19**, 575–603 (Corollary 4.2), Jean-Benoît Bost (1996), *Duke Math. J.*
**82**, 21–70, and Enrico Bombieri and Walter Gubler (2006), *Heights in Diophantine Geometry*:

* Definition (`\label{def:sps-sym-rank-degree}`): `symRank`, `symDegreeCoeff`.
* Theorem (`\label{thm:sps-weak-compositions-card}`): `weakCompositionsEquivSym`,
  `card_weakCompositions_eq_symRank`, `fintypeCard_weakCompositions_eq_symRank`,
  `sum_range_symRank_eq`.
* Proposition (`\label{prop:sps-slope-proportionality}`): `symRank_zero`, `symRank_one`,
  `symRank_one_left`, `symRank_cast_mul_eq_mul_symDegreeCoeff`, `symPowerSlope_eq_mul_slope`.
* Definition (`\label{def:sps-bost-chen-defects}`): `bostChenBinaryDefect`, `tensorPowerDefect`,
  `bostNaiveTensorDefect`, `iteratedTensorDefect`.
* Proposition (`\label{prop:sps-binary-defect-basic}`): `bostChenBinaryDefect_comm`,
  `bostChenBinaryDefect_one_left`, `bostChenBinaryDefect_one_right`,
  `bostChenBinaryDefect_nonneg`, `bostChenBinaryDefect_mono`.
* Theorem (`\label{thm:sps-tensor-power-defect}`): `tensorPowerDefect_succ`,
  `iterated_tensor_power_slope_le`, `tensorPowerDefect_two_three`,
  `tensorPowerDefect_lt_bostNaiveTensorDefect`.
* Theorem (`\label{thm:sps-iterated-tensor-defect}`):
  `iteratedTensorDefect_eq_half_log_prod_div_max`,
  `mfold_tensor_slope_le_iteratedTensorDefect`, `exists_max_erase_defect_eq_iteratedTensorDefect`.
* Definition (`\label{def:sps-sym-projector}`): `TensorCoord`, `permTensor`, `permTensorLin`,
  `symProjector`, `SymmetricTensorSubspace`, `tensorL2NormSq`, `tensorL2Norm`.
* Theorem (`\label{thm:sps-sym-projector-orthogonal}`): `sum_permTensor_sq`,
  `symProjector_comp_symProjector`, `sum_symProjector_mul_eq`, `range_symProjector`,
  `tensorL2NormSq_eq_add_sub_symProjector`, `tensorL2Norm_symProjector_le`.
* Definition (`\label{def:sps-sym-norms}`): `tupleToSym`, `symQuotientCoord`,
  `symMonomialNormSq`, `symMonomialNorm`, `diagBasisTensor`, `orbitIndicatorTensor`.
* Theorem (`\label{thm:sps-subbundle-quotient-comparison}`): `tensorL2Norm_le_symMonomialNorm`,
  `symMonomialNorm_le_sqrt_factorial_mul_tensorL2Norm`,
  `log_symMonomialNorm_sub_log_tensorL2Norm_bounds`,
  `symMonomialNorm_diagBasisTensor_eq`, `symMonomialNorm_orbitIndicatorTensor_eq`.
* Theorem (`\label{thm:sps-singular-value-am-gm}`): `singularValue_sq_am_gm`,
  `neg_half_log_sum_sq_le_entanglement_bound`, `singularValue_sq_am_gm_const_eq`,
  `neg_half_log_sum_sq_const_eq`, `entanglement_term_le_bostChenBinaryDefect`.
* Corollary (`\label{cor:sps-semistable-slope-consequences}`): `symTwistedDefect`,
  `symTwistedDefect_le_linear_log`, `arakelovSlope_le_of_symPower_semistable`.
-/

@[expose] public section

namespace Arakelov.SymmetricTensorSlope

/-! ### 1. Symmetric Power Rank and Degree Combinatorics -/

/-- Rank `binom(r + k - 1, k)` of the `k`-th symmetric power `Sym^k E` of a rank-`r` bundle. -/
def symRank (r k : ℕ) : ℕ := Nat.choose (r + k - 1) k

/-- Degree multiplicity `binom(r + k - 1, k - 1)` (`0` when `k = 0`) for `deg(Sym^k E)`. -/
def symDegreeCoeff (r k : ℕ) : ℕ := if k = 0 then 0 else Nat.choose (r + k - 1) (k - 1)

@[simp] theorem symRank_zero (r : ℕ) : symRank r 0 = 1 := by simp [symRank]

/-- The `1`-st symmetric power of a rank-`r` bundle has rank `r`. -/
@[simp] theorem symRank_one (r : ℕ) : symRank r 1 = r := by
  cases r with
  | zero => simp [symRank]
  | succ _ => simp [symRank]

@[simp] theorem symRank_one_left (k : ℕ) : symRank 1 k = 1 := by simp [symRank]

@[simp] theorem symRank_zero_left_succ (k : ℕ) : symRank 0 (k + 1) = 0 := by simp [symRank]

/-- When `1 ≤ r`, every symmetric-power rank `symRank r k` is strictly positive. -/
theorem symRank_pos {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : 0 < symRank r k :=
  Nat.choose_pos (by omega)

private lemma symRank_ne_zero {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : symRank r k ≠ 0 :=
  (symRank_pos hr k).ne'

@[simp] theorem symDegreeCoeff_zero (r : ℕ) : symDegreeCoeff r 0 = 0 := rfl

@[simp] theorem symDegreeCoeff_succ (r k : ℕ) :
    symDegreeCoeff r (k + 1) = Nat.choose (r + k) k := by simp [symDegreeCoeff]

/-- At symmetric degree `k = 1`, `symDegreeCoeff r 1 = 1`. -/
theorem symDegreeCoeff_one (r : ℕ) : symDegreeCoeff r 1 = 1 := by simp

@[simp] theorem symDegreeCoeff_one_left (k : ℕ) : symDegreeCoeff 1 k = k := by
  cases k with
  | zero => rfl
  | succ m => rw [symDegreeCoeff_succ, Nat.add_comm 1 m, Nat.choose_succ_self_right]

/-- Shifting `k` by `1` in `symDegreeCoeff` yields `symRank (r + 1) k`. -/
theorem symDegreeCoeff_succ_eq_symRank (r k : ℕ) :
    symDegreeCoeff r (k + 1) = symRank (r + 1) k := by simp [symDegreeCoeff, symRank]

/-- Pascal's recurrence for symmetric-power ranks. -/
theorem symRank_succ_succ (r k : ℕ) :
    symRank (r + 2) (k + 1) = symRank (r + 1) (k + 1) + symRank (r + 2) k := by
  simp only [symRank]
  rw [show r + 2 + (k + 1) - 1 = (r + k + 1) + 1 by omega,
    show r + 1 + (k + 1) - 1 = r + k + 1 by omega,
    show r + 2 + k - 1 = r + k + 1 by omega, Nat.choose_succ_succ, Nat.add_comm]

/-- Hockey-stick identity: summing `symRank r j` for `0 ≤ j ≤ k` yields `symRank (r + 1) k`. -/
theorem sum_range_symRank_eq {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), symRank r j) = symRank (r + 1) k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := Nat.exists_eq_add_of_le' hr
    change symRank (n + 2) m + symRank (n + 1) (m + 1) = symRank (n + 2) (m + 1)
    rw [symRank_succ_succ n m, Nat.add_comm]

/-- Monotonicity of `symRank r k` in the bundle rank `r` for `1 ≤ r₁ ≤ r₂`. -/
theorem symRank_mono_left {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (h : r₁ ≤ r₂) (k : ℕ) :
    symRank r₁ k ≤ symRank r₂ k :=
  Nat.choose_le_choose k (by omega)

/-- Monotonicity of `symRank r k` in the symmetric power `k` for `1 ≤ r`. -/
theorem symRank_mono_right {r k₁ k₂ : ℕ} (hr : 1 ≤ r) (hk : k₁ ≤ k₂) :
    symRank r k₁ ≤ symRank r k₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ m ih =>
    refine le_trans (ih (Nat.le_add_right k₁ m)) ?_
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := Nat.exists_eq_add_of_le' hr
    cases n with
    | zero => simp
    | succ n' =>
      change symRank (n' + 2) (k₁ + m) ≤ symRank (n' + 2) (k₁ + m + 1)
      rw [symRank_succ_succ]
      exact Nat.le_add_left _ _

private lemma sum_multiset_count_univ {α : Type*} [Fintype α] [DecidableEq α] (m : Multiset α) :
    (∑ a : α, Multiset.count a m) = m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hstep : (∑ a : α, Multiset.count a (x ::ₘ s)) =
        (∑ a : α, if a = x then 1 else 0) + ∑ a : α, Multiset.count a s := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Multiset.count_cons]
      split_ifs
      · omega
      · omega
    rw [hstep, ih, Finset.sum_ite_eq' Finset.univ x]
    simp [Nat.add_comm]

private lemma count_sum_replicate_fin {r : ℕ} (α : Fin r → ℕ) (j : Fin r) :
    Multiset.count j (∑ i : Fin r, Multiset.replicate (α i) i) = α j := by
  rw [Multiset.count_sum']
  have hcongr : (∑ i : Fin r, Multiset.count j (Multiset.replicate (α i) i)) =
      ∑ i : Fin r, if i = j then α i else 0 :=
    Finset.sum_congr rfl fun i _ ↦ Multiset.count_replicate j i (α i)
  rw [hcongr, Finset.sum_ite_eq' Finset.univ j]
  simp

/-- Stars-and-bars bijection `{ α : Fin r → ℕ // ∑ i, α i = k } ≃ Sym (Fin r) k`. -/
def weakCompositionsEquivSym (r k : ℕ) :
    { α : Fin r → ℕ // ∑ i, α i = k } ≃ Sym (Fin r) k where
  toFun α := ⟨∑ i : Fin r, Multiset.replicate (α.1 i) i, by
    rw [Multiset.card_sum]
    simpa using α.2⟩
  invFun s := ⟨fun i : Fin r ↦ Multiset.count i s.val, by rw [sum_multiset_count_univ, s.prop]⟩
  left_inv α := by exact Subtype.ext (funext (count_sum_replicate_fin α.1))
  right_inv s := by
    exact Subtype.ext (Multiset.ext.mpr
      (count_sum_replicate_fin fun i : Fin r ↦ Multiset.count i s.val))

/-- Canonical `Fintype` structure on weak `r`-compositions of `k`. -/
@[instance_reducible]
def fintypeWeakCompositions (r k : ℕ) :
    Fintype { α : Fin r → ℕ // ∑ i, α i = k } :=
  Fintype.ofEquiv (Sym (Fin r) k) (weakCompositionsEquivSym r k).symm

/-- Stars-and-bars cardinality: `Nat.card { α : Fin r → ℕ // ∑ i, α i = k } = symRank r k`. -/
theorem card_weakCompositions_eq_symRank (r k : ℕ) :
    Nat.card { α : Fin r → ℕ // ∑ i, α i = k } = symRank r k := by
  rw [Nat.card_congr (weakCompositionsEquivSym r k), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Fintype.card_fin, symRank]

/-- `Fintype.card` form of `card_weakCompositions_eq_symRank`. -/
theorem fintypeCard_weakCompositions_eq_symRank (r k : ℕ) :
    @Fintype.card { α : Fin r → ℕ // ∑ i, α i = k } (fintypeWeakCompositions r k) =
      symRank r k := by
  rw [← @Nat.card_eq_fintype_card _ (fintypeWeakCompositions r k), card_weakCompositions_eq_symRank]

/-- Integer proportionality `symRank r k * k = r * symDegreeCoeff r k` for `1 ≤ r`. -/
theorem symRank_mul_eq_mul_symDegreeCoeff {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    symRank r k * k = r * symDegreeCoeff r k := by
  cases k with
  | zero => simp
  | succ m =>
    obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := Nat.exists_eq_add_of_le' hr
    rw [symRank, symDegreeCoeff_succ, show n + 1 + (m + 1) - 1 = n + 1 + m by omega,
      Nat.choose_succ_right_eq, show n + 1 + m - m = n + 1 by omega, Nat.mul_comm]

/-- Real-cast proportionality `(symRank r k : ℝ) * k = r * symDegreeCoeff r k` for `1 ≤ r`. -/
theorem symRank_cast_mul_eq_mul_symDegreeCoeff {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (symRank r k : ℝ) * (k : ℝ) = (r : ℝ) * (symDegreeCoeff r k : ℝ) := by
  exact_mod_cast symRank_mul_eq_mul_symDegreeCoeff hr k

/-- Arakelov slope scaling `μ(Sym^k E) = k * μ(E)` for `1 ≤ r`. -/
theorem symPowerSlope_eq_mul_slope {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (degE : ℝ) :
    ((symDegreeCoeff r k : ℝ) * degE) / (symRank r k : ℝ) = (k : ℝ) * (degE / (r : ℝ)) := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsym_ne : (symRank r k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (symRank_ne_zero hr k)
  rw [div_eq_iff hsym_ne]
  calc
    (symDegreeCoeff r k : ℝ) * degE
        = ((r : ℝ) * (symDegreeCoeff r k : ℝ)) * (degE / (r : ℝ)) := by field_simp [hr_ne]
    _ = ((symRank r k : ℝ) * (k : ℝ)) * (degE / (r : ℝ)) := by
          rw [symRank_cast_mul_eq_mul_symDegreeCoeff hr k]
    _ = (k : ℝ) * (degE / (r : ℝ)) * (symRank r k : ℝ) := by ring

/-! ### 2. Bost–Chen Defect Function and Iterated Tensor-Power Defects -/

/-- Huayi Chen's binary tensor-product maximal-slope defect `(1 / 2) * log (min r₁ r₂)`. -/
noncomputable def bostChenBinaryDefect (r₁ r₂ : ℕ) : ℝ := (1 / 2 : ℝ) * Real.log (min r₁ r₂ : ℝ)

/-- Symmetry of the binary Bost–Chen defect under swapping tensor factors. -/
theorem bostChenBinaryDefect_comm (r₁ r₂ : ℕ) :
    bostChenBinaryDefect r₁ r₂ = bostChenBinaryDefect r₂ r₁ := by
  rw [bostChenBinaryDefect, bostChenBinaryDefect, min_comm]

/-- Tensoring on the left with a line bundle (`r₁ = 1`) incurs zero Bost–Chen defect. -/
@[simp] theorem bostChenBinaryDefect_one_left (r : ℕ) : bostChenBinaryDefect 1 r = 0 := by
  cases r with
  | zero => simp [bostChenBinaryDefect]
  | succ n =>
    have hle : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    rw [bostChenBinaryDefect, Nat.cast_one, min_eq_left hle, Real.log_one, mul_zero]

/-- Tensoring on the right with a line bundle (`r₂ = 1`) incurs zero Bost–Chen defect. -/
@[simp] theorem bostChenBinaryDefect_one_right (r : ℕ) : bostChenBinaryDefect r 1 = 0 := by
  rw [bostChenBinaryDefect_comm, bostChenBinaryDefect_one_left]

@[simp] theorem bostChenBinaryDefect_self (r : ℕ) :
    bostChenBinaryDefect r r = (1 / 2 : ℝ) * Real.log (r : ℝ) := by simp [bostChenBinaryDefect]

/-- Reduction of `bostChenBinaryDefect r₁ r₂` when `r₁ ≤ r₂`. -/
theorem bostChenBinaryDefect_of_le {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    bostChenBinaryDefect r₁ r₂ = (1 / 2 : ℝ) * Real.log (r₁ : ℝ) := by
  rw [bostChenBinaryDefect, min_eq_left (by exact_mod_cast h)]

/-- Reduction of `bostChenBinaryDefect r₁ r₂` when `r₂ ≤ r₁`. -/
theorem bostChenBinaryDefect_of_ge {r₁ r₂ : ℕ} (h : r₂ ≤ r₁) :
    bostChenBinaryDefect r₁ r₂ = (1 / 2 : ℝ) * Real.log (r₂ : ℝ) := by
  rw [bostChenBinaryDefect, min_eq_right (by exact_mod_cast h)]

private lemma log_natCast_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  cases n with
  | zero => simp
  | succ m => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos m)

private lemma log_natCast_mono {a b : ℕ} (h : a ≤ b) : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := by
  cases a with
  | zero => simpa using log_natCast_nonneg b
  | succ m => exact Real.log_le_log (by exact_mod_cast Nat.succ_pos m) (by exact_mod_cast h)

/-- The binary Bost–Chen defect is nonnegative for all ranks `r₁, r₂ : ℕ`. -/
theorem bostChenBinaryDefect_nonneg (r₁ r₂ : ℕ) : 0 ≤ bostChenBinaryDefect r₁ r₂ := by
  rw [bostChenBinaryDefect, ← Nat.cast_min]
  exact mul_nonneg (by positivity) (log_natCast_nonneg (min r₁ r₂))

/-- Strict positivity of `bostChenBinaryDefect r₁ r₂` whenever `2 ≤ r₁` and `2 ≤ r₂`. -/
theorem bostChenBinaryDefect_pos {r₁ r₂ : ℕ} (h₁ : 2 ≤ r₁) (h₂ : 2 ≤ r₂) :
    0 < bostChenBinaryDefect r₁ r₂ := by
  rw [bostChenBinaryDefect, ← Nat.cast_min]
  exact mul_pos (by positivity) (Real.log_pos (by exact_mod_cast show 1 < min r₁ r₂ by omega))

/-- Monotonicity of `bostChenBinaryDefect` in its first rank argument. -/
theorem bostChenBinaryDefect_mono_left {r₁ r₁' : ℕ} (h : r₁ ≤ r₁') (r₂ : ℕ) :
    bostChenBinaryDefect r₁ r₂ ≤ bostChenBinaryDefect r₁' r₂ := by
  rw [bostChenBinaryDefect, bostChenBinaryDefect, ← Nat.cast_min, ← Nat.cast_min]
  exact mul_le_mul_of_nonneg_left (log_natCast_mono (min_le_min_right r₂ h)) (by positivity)

/-- Monotonicity of `bostChenBinaryDefect` in its second rank argument. -/
theorem bostChenBinaryDefect_mono_right (r₁ : ℕ) {r₂ r₂' : ℕ} (h : r₂ ≤ r₂') :
    bostChenBinaryDefect r₁ r₂ ≤ bostChenBinaryDefect r₁ r₂' := by
  rw [bostChenBinaryDefect_comm r₁ r₂, bostChenBinaryDefect_comm r₁ r₂']
  exact bostChenBinaryDefect_mono_left h r₁

/-- Joint monotonicity of `bostChenBinaryDefect` in both rank arguments. -/
theorem bostChenBinaryDefect_mono {r₁ r₁' r₂ r₂' : ℕ} (h₁ : r₁ ≤ r₁') (h₂ : r₂ ≤ r₂') :
    bostChenBinaryDefect r₁ r₂ ≤ bostChenBinaryDefect r₁' r₂' :=
  le_trans (bostChenBinaryDefect_mono_left h₁ r₂) (bostChenBinaryDefect_mono_right r₁' h₂)

/-- Sharp tensor-power maximal-slope defect `((k - 1) / 2) * log r` on `E^{⊗ k}` (Chen 2010). -/
noncomputable def tensorPowerDefect (r k : ℕ) : ℝ := ((k - 1 : ℝ) / 2) * Real.log (r : ℝ)

@[simp] theorem tensorPowerDefect_one_right (r : ℕ) : tensorPowerDefect r 1 = 0 := by
  simp [tensorPowerDefect]

@[simp] theorem tensorPowerDefect_one_left (k : ℕ) : tensorPowerDefect 1 k = 0 := by
  simp [tensorPowerDefect]

/-- Concrete sanity check (`r = 2`, `k = 3`): `tensorPowerDefect 2 3 = log 2`. -/
theorem tensorPowerDefect_two_three : tensorPowerDefect 2 3 = Real.log 2 := by
  rw [tensorPowerDefect]
  norm_num

/-- Nonnegativity of `tensorPowerDefect r k` for `1 ≤ k`. -/
theorem tensorPowerDefect_nonneg {k : ℕ} (hk : 1 ≤ k) (r : ℕ) : 0 ≤ tensorPowerDefect r k := by
  rw [tensorPowerDefect]
  have hk_cast : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact mul_nonneg (by linarith) (log_natCast_nonneg r)

/-- Rank-absorption step: `tensorPowerDefect r (k + 1) = tensorPowerDefect r k + (1/2) log r`. -/
theorem tensorPowerDefect_succ {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    tensorPowerDefect r (k + 1) = tensorPowerDefect r k + bostChenBinaryDefect r (r ^ k) := by
  have hrpow : r ≤ r ^ k := by simpa using Nat.pow_le_pow_right hr hk
  rw [bostChenBinaryDefect_of_le hrpow, tensorPowerDefect, tensorPowerDefect]
  push_cast
  ring

/-- Inductive tensor-power maximal slope bound (`μ k ≤ k * μ 1 + tensorPowerDefect r k`). -/
theorem iterated_tensor_power_slope_le {r : ℕ} (hr : 1 ≤ r) (μ : ℕ → ℝ)
    (hstep : ∀ j : ℕ, 1 ≤ j → μ (j + 1) ≤ μ 1 + μ j + bostChenBinaryDefect r (r ^ j))
    {k : ℕ} (hk : 1 ≤ k) : μ k ≤ (k : ℝ) * μ 1 + tensorPowerDefect r k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ n ih =>
    have hn1 : 1 ≤ 1 + n := by omega
    have hih := ih hn1
    have hrec := hstep (1 + n) hn1
    have hdef := tensorPowerDefect_succ hr hn1
    have hcast : (((1 + n) + 1 : ℕ) : ℝ) = ((1 + n : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [← Nat.add_assoc 1 n 1, hcast, hdef]
    linarith

/-- Bost's (2001) un-absorbed tensor-power defect formula `(k * (k - 1) / 4) * log r`. -/
noncomputable def bostNaiveTensorDefect (r k : ℕ) : ℝ :=
  ((k : ℝ) * ((k : ℝ) - 1) / 4) * Real.log (r : ℝ)

/-- For all `k ≥ 1`, `tensorPowerDefect r k ≤ bostNaiveTensorDefect r k`. -/
theorem tensorPowerDefect_le_bostNaiveTensorDefect {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    tensorPowerDefect r k ≤ bostNaiveTensorDefect r k := by
  rw [tensorPowerDefect, bostNaiveTensorDefect]
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg r)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · norm_num
  · have hk_cast : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    nlinarith

/-- Strict improvement: `tensorPowerDefect r k < bostNaiveTensorDefect r k` (`r ≥ 2`, `k ≥ 3`). -/
theorem tensorPowerDefect_lt_bostNaiveTensorDefect {r k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) :
    tensorPowerDefect r k < bostNaiveTensorDefect r k := by
  rw [tensorPowerDefect, bostNaiveTensorDefect]
  apply mul_lt_mul_of_pos_right _ (Real.log_pos (by exact_mod_cast show 1 < r by omega))
  have hk_cast : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-- General `m`-fold Bost–Chen defect omitting the largest rank factor `rs.foldr max 0`. -/
noncomputable def iteratedTensorDefect (rs : List ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((rs.map (fun r : ℕ ↦ Real.log (r : ℝ))).sum -
    Real.log ((rs.foldr max 0 : ℕ) : ℝ))

@[simp] theorem iteratedTensorDefect_nil : iteratedTensorDefect [] = 0 := by
  simp [iteratedTensorDefect]

@[simp] theorem iteratedTensorDefect_singleton (r : ℕ) : iteratedTensorDefect [r] = 0 := by
  simp [iteratedTensorDefect]

/-- On positive ranks `1 ≤ r₁, r₂`, `iteratedTensorDefect [r₁, r₂] = bostChenBinaryDefect r₁ r₂`. -/
theorem iteratedTensorDefect_pair {r₁ r₂ : ℕ} (h₁ : 1 ≤ r₁) (h₂ : 1 ≤ r₂) :
    iteratedTensorDefect [r₁, r₂] = bostChenBinaryDefect r₁ r₂ := by
  rw [iteratedTensorDefect, bostChenBinaryDefect]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.foldr_cons, List.foldr_nil, Nat.max_zero]
  have hprod : ((min r₁ r₂ : ℕ) : ℝ) * ((max r₁ r₂ : ℕ) : ℝ) = (r₁ : ℝ) * (r₂ : ℝ) := by
    exact_mod_cast min_mul_max r₁ r₂
  have hlog : Real.log ((min r₁ r₂ : ℕ) : ℝ) + Real.log ((max r₁ r₂ : ℕ) : ℝ) =
      Real.log (r₁ : ℝ) + Real.log (r₂ : ℝ) := by
    rw [← Real.log_mul (by exact_mod_cast show min r₁ r₂ ≠ 0 by omega)
        (by exact_mod_cast show max r₁ r₂ ≠ 0 by omega), hprod,
      Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
  rw [← Nat.cast_min]
  linarith

private lemma foldr_max_replicate :
    ∀ (r : ℕ) {k : ℕ}, 1 ≤ k → (List.replicate k r).foldr max 0 = r
  | r, 1, _ => by simp
  | r, k + 2, _ => by
    rw [List.replicate_succ, List.foldr_cons, foldr_max_replicate r (Nat.succ_pos k), max_self]

/-- On `k ≥ 1` copies of `r`, `iteratedTensorDefect` equals `tensorPowerDefect r k`. -/
theorem iteratedTensorDefect_replicate (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedTensorDefect (List.replicate k r) = tensorPowerDefect r k := by
  rw [iteratedTensorDefect, tensorPowerDefect, foldr_max_replicate r hk]
  simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  ring

private lemma foldr_max_mem_of_ne_nil : ∀ {rs : List ℕ}, rs ≠ [] → rs.foldr max 0 ∈ rs
  | [], h => absurd rfl h
  | [r], _ => by simp
  | r :: r' :: tl, _ => by
    rw [List.foldr_cons]
    rcases max_choice r ((r' :: tl).foldr max 0) with hmax | hmax
    · rw [hmax]
      exact List.mem_cons_self
    · rw [hmax]
      exact List.mem_cons_of_mem r (foldr_max_mem_of_ne_nil (List.cons_ne_nil r' tl))

private lemma le_foldr_max_of_mem : ∀ {rs : List ℕ} {x : ℕ}, x ∈ rs → x ≤ rs.foldr max 0
  | [], _, h => nomatch h
  | _ :: _, _, h => by
    rw [List.foldr_cons]
    exact (List.mem_cons.mp h).elim (fun h ↦ h ▸ le_max_left _ _)
      fun htl ↦ le_trans (le_foldr_max_of_mem htl) (le_max_right _ _)

private lemma log_list_prod_eq_sum_map_log :
    ∀ {rs : List ℕ}, (∀ r ∈ rs, 1 ≤ r) →
      Real.log (rs.prod : ℝ) = (rs.map (fun r : ℕ ↦ Real.log (r : ℝ))).sum
  | [], _ => by simp
  | r :: tl, hpos => by
    have hr1 : 1 ≤ r := hpos r List.mem_cons_self
    have htl_pos : ∀ x ∈ tl, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem r hx)
    have htl_prod : 1 ≤ tl.prod := List.one_le_prod_of_one_le htl_pos
    simp only [List.prod_cons, Nat.cast_mul, List.map_cons, List.sum_cons]
    rw [Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)),
      log_list_prod_eq_sum_map_log htl_pos]

/-- Product-over-maximum formula `iteratedTensorDefect rs = (1 / 2) * log (rs.prod / max(rs))`. -/
theorem iteratedTensorDefect_eq_half_log_prod_div_max {rs : List ℕ} (hne : rs ≠ [])
    (hpos : ∀ r ∈ rs, 1 ≤ r) :
    iteratedTensorDefect rs =
      (1 / 2 : ℝ) * Real.log ((rs.prod : ℝ) / ((rs.foldr max 0 : ℕ) : ℝ)) := by
  have hprod_pos : 1 ≤ rs.prod := List.one_le_prod_of_one_le hpos
  have hmax_pos : 1 ≤ rs.foldr max 0 := hpos _ (foldr_max_mem_of_ne_nil hne)
  rw [iteratedTensorDefect, Real.log_div (Nat.cast_ne_zero.mpr (by omega))
    (Nat.cast_ne_zero.mpr (by omega)), log_list_prod_eq_sum_map_log hpos]

/-- Permutation invariance of `iteratedTensorDefect`. -/
theorem iteratedTensorDefect_perm {rs₁ rs₂ : List ℕ} (h : rs₁.Perm rs₂) :
    iteratedTensorDefect rs₁ = iteratedTensorDefect rs₂ := by
  rw [iteratedTensorDefect, iteratedTensorDefect, (h.map _).sum_eq, h.foldr_eq 0]

/-- Nonnegativity of `iteratedTensorDefect` for every rank list `rs : List ℕ`. -/
theorem iteratedTensorDefect_nonneg (rs : List ℕ) : 0 ≤ iteratedTensorDefect rs := by
  by_cases hne : rs = []
  · simp [hne]
  · obtain ⟨as, bs, hsplit⟩ := List.append_of_mem (foldr_max_mem_of_ne_nil hne)
    rw [iteratedTensorDefect]
    apply mul_nonneg (by positivity)
    have hsum : (rs.map (fun r : ℕ ↦ Real.log (r : ℝ))).sum =
        (as.map (fun r : ℕ ↦ Real.log (r : ℝ))).sum + Real.log ((rs.foldr max 0 : ℕ) : ℝ) +
          (bs.map (fun r : ℕ ↦ Real.log (r : ℝ))).sum := by
      conv_lhs => rw [hsplit]
      simp [List.map_append, List.sum_append, add_assoc]
    have hnn : ∀ L : List ℕ, 0 ≤ (L.map (fun r : ℕ ↦ Real.log (r : ℝ))).sum := fun L ↦
      List.sum_nonneg fun _ hx ↦ by
        obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
        exact log_natCast_nonneg n
    linarith [hnn as, hnn bs]

private noncomputable def seqTensorDefect : ℕ → List ℕ → ℝ
  | _, [] => 0
  | r₀, r :: tl => bostChenBinaryDefect r₀ r + seqTensorDefect (r₀ * r) tl

private lemma seqTensorDefect_eq_half_sum_log_of_le :
    ∀ {r₀ : ℕ} {rs : List ℕ},
      1 ≤ r₀ → (∀ r ∈ rs, 1 ≤ r) → (∀ r ∈ rs, r ≤ r₀) →
        seqTensorDefect r₀ rs = (1 / 2 : ℝ) * (rs.map (fun r : ℕ ↦ Real.log (r : ℝ))).sum
  | _, [], _, _, _ => by simp [seqTensorDefect]
  | r₀, r :: tl, hr₀, hpos, hle => by
    have hr1 : 1 ≤ r := hpos r List.mem_cons_self
    have hrr₀ : r ≤ r₀ := hle r List.mem_cons_self
    have hr₀_mul : r₀ ≤ r₀ * r := Nat.le_mul_of_pos_right r₀ hr1
    have hpos_tl : ∀ x ∈ tl, 1 ≤ x := fun x hx ↦ hpos x (List.mem_cons_of_mem r hx)
    have hle_tl : ∀ x ∈ tl, x ≤ r₀ * r :=
      fun x hx ↦ le_trans (hle x (List.mem_cons_of_mem r hx)) hr₀_mul
    simp only [seqTensorDefect, List.map_cons, List.sum_cons]
    rw [bostChenBinaryDefect_of_ge hrr₀,
      seqTensorDefect_eq_half_sum_log_of_le (le_trans hr₀ hr₀_mul) hpos_tl hle_tl]
    ring

private lemma seqTensorDefect_eq_iteratedTensorDefect_cons {r₀ : ℕ} {rs : List ℕ} (hr₀ : 1 ≤ r₀)
    (hpos : ∀ r ∈ rs, 1 ≤ r) (hmax : ∀ r ∈ rs, r ≤ r₀) :
    seqTensorDefect r₀ rs = iteratedTensorDefect (r₀ :: rs) := by
  rw [seqTensorDefect_eq_half_sum_log_of_le hr₀ hpos hmax, iteratedTensorDefect]
  have hmax_tl : rs.foldr max 0 ≤ r₀ := by
    by_cases hnil : rs = []
    · subst hnil
      simp
    · exact hmax _ (foldr_max_mem_of_ne_nil hnil)
  simp only [List.map_cons, List.sum_cons, List.foldr_cons, max_eq_left hmax_tl]
  ring

private lemma foldl_slope_le_seqTensorDefect {B : Type*} (tensor : B → B → B) (rk : B → ℕ)
    (ms : B → ℝ) (hrk_mul : ∀ E F, rk (tensor E F) = rk E * rk F)
    (hbin : ∀ E F, ms (tensor E F) ≤ ms E + ms F + bostChenBinaryDefect (rk E) (rk F)) :
    ∀ (E₀ : B) (Es : List B),
      ms (Es.foldl tensor E₀) ≤ ms E₀ + (Es.map ms).sum + seqTensorDefect (rk E₀) (Es.map rk)
  | E₀, [] => by simp [seqTensorDefect]
  | E₀, E :: tl => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, seqTensorDefect]
    have hih := foldl_slope_le_seqTensorDefect tensor rk ms hrk_mul hbin (tensor E₀ E) tl
    rw [hrk_mul] at hih
    linarith [hbin E₀ E]

/-- Abstract `m`-fold Bost–Chen maximal-slope theorem (Chen 2010, Corollary 4.2): folding a family
`E₀ :: Es` initialized at a maximal-rank factor `E₀` (`∀ E ∈ Es, rk E ≤ rk E₀`) yields defect
`iteratedTensorDefect ((E₀ :: Es).map rk)`, omitting the largest rank factor `rk E₀`. -/
theorem mfold_tensor_slope_le_iteratedTensorDefect {B : Type*} (tensor : B → B → B) (rk : B → ℕ)
    (ms : B → ℝ) (hrk_pos : ∀ E, 1 ≤ rk E) (hrk_mul : ∀ E F, rk (tensor E F) = rk E * rk F)
    (hbin : ∀ E F, ms (tensor E F) ≤ ms E + ms F + bostChenBinaryDefect (rk E) (rk F))
    (E₀ : B) (Es : List B) (hmax : ∀ E ∈ Es, rk E ≤ rk E₀) :
    ms (Es.foldl tensor E₀) ≤
      ms E₀ + (Es.map ms).sum + iteratedTensorDefect ((E₀ :: Es).map rk) := by
  have hseq := foldl_slope_le_seqTensorDefect tensor rk ms hrk_mul hbin E₀ Es
  have heq : seqTensorDefect (rk E₀) (Es.map rk) = iteratedTensorDefect ((E₀ :: Es).map rk) := by
    simp only [List.map_cons]
    apply seqTensorDefect_eq_iteratedTensorDefect_cons (hrk_pos E₀)
    · intro r hr
      obtain ⟨E, _, rfl⟩ := List.mem_map.mp hr
      exact hrk_pos E
    · intro r hr
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hr
      exact hmax E hE
  linarith

/-- Indexed `m`-fold rank-erasure identity: for `1 ≤ m` and `r : Fin m → ℕ`, there exists a
maximal-rank index `i_max` such that `(1 / 2) * ∑_{i ≠ i_max} log (r i) = iteratedTensorDefect`. -/
theorem exists_max_erase_defect_eq_iteratedTensorDefect {m : ℕ} (hm : 1 ≤ m) (r : Fin m → ℕ) :
    ∃ i_max : Fin m,
      (∀ i : Fin m, r i ≤ r i_max) ∧
        (1 / 2 : ℝ) * (∑ i ∈ Finset.univ.erase i_max, Real.log (r i : ℝ)) =
          iteratedTensorDefect (List.ofFn r) := by
  obtain ⟨i_max, _, hmax_univ⟩ :=
    Finset.exists_max_image Finset.univ r ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hmax : ∀ i : Fin m, r i ≤ r i_max := fun i ↦ hmax_univ i (Finset.mem_univ i)
  refine ⟨i_max, hmax, ?_⟩
  have hne_list : List.ofFn r ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_ofFn, List.length_nil] at hlen
    omega
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp (foldr_max_mem_of_ne_nil hne_list)
  have hfold_eq : (List.ofFn r).foldr max 0 = r i_max :=
    le_antisymm (hj ▸ hmax j) (le_foldr_max_of_mem (List.mem_ofFn.mpr ⟨i_max, rfl⟩))
  have hsum_ofFn : ((List.ofFn r).map (fun n : ℕ ↦ Real.log (n : ℝ))).sum =
      ∑ i : Fin m, Real.log (r i : ℝ) := by
    rw [List.map_ofFn]
    exact List.sum_ofFn
  have hadd := Finset.add_sum_erase Finset.univ (fun i : Fin m ↦ Real.log (r i : ℝ))
    (Finset.mem_univ i_max)
  rw [iteratedTensorDefect, hfold_eq, hsum_ofFn]
  linarith

/-! ### 3. Characteristic-0 Symmetrization Projector and Subbundle-vs-Quotient Norm Comparison -/

/-- The coordinate space `(Fin k → ι) → ℝ` of `k`-tensors on `ℝ^ι`. -/
abbrev TensorCoord (ι : Type*) (k : ℕ) := (Fin k → ι) → ℝ

/-- Left permutation action `(permTensor σ T) f = T (f ∘ σ)` on `TensorCoord ι k`. -/
def permTensor {ι : Type*} {k : ℕ} (σ : Equiv.Perm (Fin k)) (T : TensorCoord ι k) :
    TensorCoord ι k := fun f ↦ T (f ∘ σ)

@[simp] theorem permTensor_apply {ι : Type*} {k : ℕ} (σ : Equiv.Perm (Fin k)) (T : TensorCoord ι k)
    (f : Fin k → ι) : permTensor σ T f = T (f ∘ σ) := rfl

/-- The identity permutation acts trivially on `TensorCoord ι k`. -/
@[simp] theorem permTensor_one {ι : Type*} {k : ℕ} (T : TensorCoord ι k) :
    permTensor (1 : Equiv.Perm (Fin k)) T = T := funext fun _ ↦ rfl

/-- Composition law `permTensor (σ * τ) T = permTensor σ (permTensor τ T)`. -/
theorem permTensor_mul {ι : Type*} {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (T : TensorCoord ι k) :
    permTensor (σ * τ) T = permTensor σ (permTensor τ T) := funext fun _ ↦ rfl

/-- Every coordinate permutation `permTensor σ` preserves the Euclidean inner product. -/
theorem sum_permTensor_mul {ι : Type*} [Fintype ι] {k : ℕ} (σ : Equiv.Perm (Fin k))
    (T S : TensorCoord ι k) :
    (∑ f : Fin k → ι, permTensor σ T f * permTensor σ S f) = ∑ f : Fin k → ι, T f * S f := by
  let e : (Fin k → ι) ≃ (Fin k → ι) :=
    { toFun := fun f ↦ f ∘ σ, invFun := fun g ↦ g ∘ σ.symm,
      left_inv := fun _ ↦ funext fun _ ↦ by simp, right_inv := fun _ ↦ funext fun _ ↦ by simp }
  exact Fintype.sum_equiv e (fun f ↦ permTensor σ T f * permTensor σ S f)
    (fun g ↦ T g * S g) (fun _ ↦ rfl)

/-- Every coordinate permutation `permTensor σ` is an `ℓ²` isometry on `TensorCoord ι k`. -/
theorem sum_permTensor_sq {ι : Type*} [Fintype ι] {k : ℕ} (σ : Equiv.Perm (Fin k))
    (T : TensorCoord ι k) :
    (∑ f : Fin k → ι, (permTensor σ T f) ^ 2) = ∑ f : Fin k → ι, (T f) ^ 2 := by
  simpa [sq] using sum_permTensor_mul σ T T

/-- Adjointness of `permTensor σ` with respect to `permTensor σ⁻¹`. -/
theorem sum_permTensor_mul_right {ι : Type*} [Fintype ι] {k : ℕ} (σ : Equiv.Perm (Fin k))
    (T S : TensorCoord ι k) :
    (∑ f : Fin k → ι, permTensor σ T f * S f) = ∑ f : Fin k → ι, T f * permTensor σ⁻¹ S f := by
  have h := sum_permTensor_mul σ⁻¹ (permTensor σ T) S
  have hinv : permTensor σ⁻¹ (permTensor σ T) = T := by
    rw [← permTensor_mul, inv_mul_cancel, permTensor_one]
  rw [hinv] at h
  exact h.symm

/-- `ℝ`-linear map `permTensorLin σ : TensorCoord ι k →ₗ[ℝ] TensorCoord ι k` induced by `σ`. -/
def permTensorLin {ι : Type*} {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    TensorCoord ι k →ₗ[ℝ] TensorCoord ι k where
  toFun := permTensor σ
  map_add' _ _ := funext fun _ ↦ rfl
  map_smul' _ _ := funext fun _ ↦ rfl

@[simp] theorem permTensorLin_apply {ι : Type*} {k : ℕ} (σ : Equiv.Perm (Fin k))
    (T : TensorCoord ι k) : permTensorLin σ T = permTensor σ T := rfl

/-- Characteristic-0 symmetrization projector `(1 / k!) • ∑_{σ ∈ S_k} permTensorLin σ`. -/
noncomputable def symProjector {ι : Type*} {k : ℕ} :
    TensorCoord ι k →ₗ[ℝ] TensorCoord ι k :=
  (1 / (k.factorial : ℝ)) • ∑ σ : Equiv.Perm (Fin k), permTensorLin σ

/-- Pointwise evaluation formula for `symProjector T f`. -/
theorem symProjector_apply {ι : Type*} {k : ℕ} (T : TensorCoord ι k) (f : Fin k → ι) :
    symProjector T f = (1 / (k.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin k), T (f ∘ σ) := by
  simp [symProjector, LinearMap.sum_apply, Finset.sum_apply]

/-- Submodule `SymmetricTensorSubspace ι k ≤ TensorCoord ι k` of fully symmetric `k`-tensors. -/
def SymmetricTensorSubspace (ι : Type*) (k : ℕ) : Submodule ℝ (TensorCoord ι k) where
  carrier := { T : TensorCoord ι k | ∀ σ : Equiv.Perm (Fin k), permTensor σ T = T }
  add_mem' {_ _} hT hS σ := funext fun f ↦
    congrArg₂ (· + ·) (congrFun (hT σ) f) (congrFun (hS σ) f)
  zero_mem' _ := rfl
  smul_mem' c {_} hT σ := funext fun f ↦ congrArg (c * ·) (congrFun (hT σ) f)

@[simp] theorem mem_symmetricTensorSubspace_iff {ι : Type*} {k : ℕ} {T : TensorCoord ι k} :
    T ∈ SymmetricTensorSubspace ι k ↔ ∀ σ : Equiv.Perm (Fin k), permTensor σ T = T := Iff.rfl

/-- Every `symProjector T` is invariant under all coordinate permutations `τ`. -/
theorem permTensor_symProjector {ι : Type*} {k : ℕ} (τ : Equiv.Perm (Fin k))
    (T : TensorCoord ι k) : permTensor τ (symProjector T) = symProjector T := by
  ext f
  rw [permTensor_apply, symProjector_apply, symProjector_apply]
  exact congrArg ((1 / (k.factorial : ℝ)) * ·)
    (Fintype.sum_equiv (Equiv.mulLeft τ) (fun σ ↦ T ((f ∘ τ) ∘ σ)) (fun π ↦ T (f ∘ π)) fun _ ↦ rfl)

/-- For every `k`-tensor `T`, `symProjector T` lies in `SymmetricTensorSubspace ι k`. -/
theorem symProjector_mem_symmetricTensorSubspace {ι : Type*} {k : ℕ} (T : TensorCoord ι k) :
    symProjector T ∈ SymmetricTensorSubspace ι k :=
  fun τ ↦ permTensor_symProjector τ T

/-- `symProjector` fixes every symmetric tensor `T ∈ SymmetricTensorSubspace ι k`. -/
theorem symProjector_eq_self_of_mem {ι : Type*} {k : ℕ} {T : TensorCoord ι k}
    (hT : T ∈ SymmetricTensorSubspace ι k) : symProjector T = T := by
  ext f
  rw [symProjector_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin k), T (f ∘ σ) = T f := fun σ ↦ congrFun (hT σ) f
  have hconst : (∑ σ : Equiv.Perm (Fin k), T (f ∘ σ)) = (k.factorial : ℝ) * T f := by
    simp [hterm, Fintype.card_perm]
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hconst]
  field_simp [hfac_ne]

/-- The linear range of `symProjector` is precisely `SymmetricTensorSubspace ι k`. -/
theorem range_symProjector (ι : Type*) (k : ℕ) :
    LinearMap.range (symProjector (ι := ι) (k := k)) = SymmetricTensorSubspace ι k := by
  ext T
  exact ⟨fun ⟨S, hS⟩ ↦ hS ▸ symProjector_mem_symmetricTensorSubspace S,
    fun hT ↦ ⟨T, symProjector_eq_self_of_mem hT⟩⟩

/-- Idempotence `symProjector ∘ₗ symProjector = symProjector`. -/
@[simp] theorem symProjector_comp_symProjector {ι : Type*} {k : ℕ} :
    (symProjector (ι := ι) (k := k)).comp symProjector = symProjector :=
  LinearMap.ext fun T ↦ symProjector_eq_self_of_mem (symProjector_mem_symmetricTensorSubspace T)

/-- Pointwise idempotence `symProjector (symProjector T) = symProjector T`. -/
@[simp] theorem symProjector_idem {ι : Type*} {k : ℕ} (T : TensorCoord ι k) :
    symProjector (symProjector T) = symProjector T :=
  symProjector_eq_self_of_mem (symProjector_mem_symmetricTensorSubspace T)

private lemma sum_symProjector_left_eq {ι : Type*} [Fintype ι] {k : ℕ} (T S : TensorCoord ι k) :
    (∑ f : Fin k → ι, symProjector T f * S f) =
      (1 / (k.factorial : ℝ)) *
        ∑ σ : Equiv.Perm (Fin k), ∑ f : Fin k → ι, permTensor σ T f * S f := by
  calc
    (∑ f : Fin k → ι, symProjector T f * S f)
        = ∑ f : Fin k → ι,
            (1 / (k.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin k), permTensor σ T f * S f := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [symProjector_apply, mul_assoc, Finset.sum_mul]
          rfl
    _ = (1 / (k.factorial : ℝ)) *
          ∑ σ : Equiv.Perm (Fin k), ∑ f : Fin k → ι, permTensor σ T f * S f := by
          rw [← Finset.mul_sum, Finset.sum_comm]

/-- Symmetry / self-adjointness of `symProjector` with respect to the Euclidean inner product on
`TensorCoord ι k`: `∑ f, symProjector T f * S f = ∑ f, T f * symProjector S f`. -/
theorem sum_symProjector_mul_eq {ι : Type*} [Fintype ι] {k : ℕ} (T S : TensorCoord ι k) :
    (∑ f : Fin k → ι, symProjector T f * S f) = ∑ f : Fin k → ι, T f * symProjector S f := by
  have hswap :
      (∑ f : Fin k → ι, T f * symProjector S f) = ∑ f : Fin k → ι, symProjector S f * T f :=
    Finset.sum_congr rfl fun f _ ↦ mul_comm _ _
  rw [sum_symProjector_left_eq T S, hswap, sum_symProjector_left_eq S T]
  congr 1
  calc
    (∑ σ : Equiv.Perm (Fin k), ∑ f : Fin k → ι, permTensor σ T f * S f)
        = ∑ σ : Equiv.Perm (Fin k), ∑ f : Fin k → ι, permTensor σ⁻¹ S f * T f := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [sum_permTensor_mul_right σ T S]
          exact Finset.sum_congr rfl fun f _ ↦ mul_comm _ _
    _ = ∑ τ : Equiv.Perm (Fin k), ∑ f : Fin k → ι, permTensor τ S f * T f :=
          Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k)))
            (fun σ ↦ ∑ f : Fin k → ι, permTensor σ⁻¹ S f * T f)
            (fun τ ↦ ∑ f : Fin k → ι, permTensor τ S f * T f) (fun _ ↦ rfl)

/-- Orthogonal projection property: for every `T : TensorCoord ι k` and every symmetric tensor
`S ∈ SymmetricTensorSubspace ι k`, `T - symProjector T` is `ℓ²`-orthogonal to `S`. -/
theorem sum_sub_symProjector_mul_eq_zero {ι : Type*} [Fintype ι] {k : ℕ} (T : TensorCoord ι k)
    {S : TensorCoord ι k} (hS : S ∈ SymmetricTensorSubspace ι k) :
    (∑ f : Fin k → ι, (T f - symProjector T f) * S f) = 0 := by
  have hexpand :
      (∑ f : Fin k → ι, (T f - symProjector T f) * S f) =
        (∑ f : Fin k → ι, T f * S f) - ∑ f : Fin k → ι, symProjector T f * S f := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    ring
  rw [hexpand, sum_symProjector_mul_eq, symProjector_eq_self_of_mem hS, sub_self]

/-- Squared Euclidean (`ℓ²`) tensor norm `∑ f, (T f)^2` on `TensorCoord ι k`. -/
def tensorL2NormSq {ι : Type*} [Fintype ι] {k : ℕ} (T : TensorCoord ι k) : ℝ :=
  ∑ f : Fin k → ι, (T f) ^ 2

/-- Euclidean (`ℓ²`) tensor norm `√(∑ f, (T f)^2)` on `TensorCoord ι k`. -/
noncomputable def tensorL2Norm {ι : Type*} [Fintype ι] {k : ℕ} (T : TensorCoord ι k) : ℝ :=
  Real.sqrt (tensorL2NormSq T)

private lemma tensorL2NormSq_nonneg {ι : Type*} [Fintype ι] {k : ℕ} (T : TensorCoord ι k) :
    0 ≤ tensorL2NormSq T := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma tensorL2Norm_pos_of_ne_zero {ι : Type*} [Fintype ι] {k : ℕ} {T : TensorCoord ι k}
    (hne : T ≠ 0) : 0 < tensorL2Norm T := by
  apply Real.sqrt_pos.mpr
  have hex : ∃ f : Fin k → ι, T f ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨f₀, hf₀⟩ := hex
  exact Finset.sum_pos' (fun f _ ↦ sq_nonneg (T f)) ⟨f₀, Finset.mem_univ f₀, sq_pos_of_ne_zero hf₀⟩

/-- Pythagorean decomposition `‖T‖₂² = ‖symProjector T‖₂² + ‖T - symProjector T‖₂²`. -/
theorem tensorL2NormSq_eq_add_sub_symProjector {ι : Type*} [Fintype ι] {k : ℕ}
    (T : TensorCoord ι k) :
    tensorL2NormSq T = tensorL2NormSq (symProjector T) + tensorL2NormSq (T - symProjector T) := by
  have horth : (∑ f : Fin k → ι, (T f - symProjector T f) * symProjector T f) = 0 :=
    sum_sub_symProjector_mul_eq_zero T (symProjector_mem_symmetricTensorSubspace T)
  calc
    tensorL2NormSq T
        = ∑ f : Fin k → ι, (symProjector T f + (T f - symProjector T f)) ^ 2 :=
          Finset.sum_congr rfl fun f _ ↦ by ring
    _ = (∑ f : Fin k → ι, (symProjector T f) ^ 2) +
          2 * (∑ f : Fin k → ι, (T f - symProjector T f) * symProjector T f) +
          ∑ f : Fin k → ι, (T f - symProjector T f) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun f _ ↦ by ring
    _ = tensorL2NormSq (symProjector T) + tensorL2NormSq (T - symProjector T) := by
          rw [horth, mul_zero, add_zero]
          rfl

/-- Squared-norm contractivity `tensorL2NormSq (symProjector T) ≤ tensorL2NormSq T`. -/
theorem tensorL2NormSq_symProjector_le {ι : Type*} [Fintype ι] {k : ℕ} (T : TensorCoord ι k) :
    tensorL2NormSq (symProjector T) ≤ tensorL2NormSq T := by
  rw [tensorL2NormSq_eq_add_sub_symProjector T]
  linarith [tensorL2NormSq_nonneg (T - symProjector T)]

/-- Operator `ℓ²` contractivity `‖symProjector T‖₂ ≤ ‖T‖₂` (`norm ≤ 1`). -/
theorem tensorL2Norm_symProjector_le {ι : Type*} [Fintype ι] {k : ℕ} (T : TensorCoord ι k) :
    tensorL2Norm (symProjector T) ≤ tensorL2Norm T :=
  Real.sqrt_le_sqrt (tensorL2NormSq_symProjector_le T)

/-- Symmetric-multiset projection `tupleToSym f : Sym ι k` sending `f` to its entry multiset. -/
def tupleToSym {ι : Type*} {k : ℕ} (f : Fin k → ι) : Sym ι k :=
  ⟨(Finset.univ : Finset (Fin k)).val.map f, by simp⟩

private lemma univ_val_map_perm {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    (Finset.univ : Finset α).val.map σ = (Finset.univ : Finset α).val := by
  classical
  have hval := congrArg Finset.val (Finset.image_univ_of_surjective σ.surjective)
  rwa [Finset.image_val_of_injOn σ.injective.injOn] at hval

@[simp] theorem tupleToSym_comp_perm {ι : Type*} {k : ℕ} (f : Fin k → ι) (σ : Equiv.Perm (Fin k)) :
    tupleToSym (f ∘ σ) = tupleToSym f := by
  apply Subtype.ext
  change (Finset.univ : Finset (Fin k)).val.map (f ∘ σ) = (Finset.univ : Finset (Fin k)).val.map f
  rw [← Multiset.map_map, univ_val_map_perm σ]

private def liftPermSucc {k : ℕ} (σ₀ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (σ₀ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (σ₀.symm i).succ)
  left_inv := Fin.cases rfl (fun _ ↦ by simp)
  right_inv := Fin.cases rfl (fun _ ↦ by simp)

private lemma exists_perm_of_univ_map_eq {ι : Type*} :
    ∀ {k : ℕ} (f g : Fin k → ι),
      (Finset.univ : Finset (Fin k)).val.map f = (Finset.univ : Finset (Fin k)).val.map g →
      ∃ σ : Equiv.Perm (Fin k), g = f ∘ σ
  | 0, f, g, _ => ⟨1, funext fun i ↦ Fin.elim0 i⟩
  | k + 1, f, g, h => by
    classical
    have h0mem : (0 : Fin (k + 1)) ∈ (Finset.univ : Finset (Fin (k + 1))).val :=
      Finset.mem_univ (0 : Fin (k + 1))
    have hg0 : g 0 ∈ (Finset.univ : Finset (Fin (k + 1))).val.map f := by
      rw [h]
      exact Multiset.mem_map_of_mem g h0mem
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hg0
    let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j
    have hfτ0 : (f ∘ τ) 0 = g 0 := by simp [τ, hj]
    have hmapτ :
        (Finset.univ : Finset (Fin (k + 1))).val.map (f ∘ τ) =
          (Finset.univ : Finset (Fin (k + 1))).val.map f := by
      rw [← Multiset.map_map, univ_val_map_perm τ]
    have hcons :
        ∀ u : Fin (k + 1) → ι,
          (Finset.univ : Finset (Fin (k + 1))).val.map u =
            u 0 ::ₘ (Finset.univ : Finset (Fin k)).val.map (u ∘ Fin.succ) := by
      intro u
      rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val,
        Function.Embedding.coeFn_mk, Multiset.map_map]
    have heq' := hmapτ.trans h
    rw [hcons (f ∘ τ), hcons g, hfτ0, Multiset.cons_inj_right] at heq'
    obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_univ_map_eq ((f ∘ τ) ∘ Fin.succ) (g ∘ Fin.succ) heq'
    refine ⟨τ * liftPermSucc σ₀, ?_⟩
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [Function.comp_apply, Equiv.Perm.coe_mul, liftPermSucc, Equiv.coe_fn_mk,
        Fin.cases_zero]
      exact hfτ0.symm
    · intro r
      simpa [liftPermSucc] using congrFun hσ₀ r

/-- Two `k`-tuples define the same symmetric multiset in `Sym ι k` if and only if they lie in the
same `Equiv.Perm (Fin k)` orbit. -/
theorem tupleToSym_eq_iff_exists_perm {ι : Type*} {k : ℕ} (f g : Fin k → ι) :
    tupleToSym f = tupleToSym g ↔ ∃ σ : Equiv.Perm (Fin k), g = f ∘ σ :=
  ⟨fun h ↦ exists_perm_of_univ_map_eq f g (congrArg Subtype.val h),
    fun ⟨σ, hσ⟩ ↦ hσ ▸ (tupleToSym_comp_perm f σ).symm⟩

/-- Symmetric quotient coordinate `(symQuotientCoord T) s = ∑_{tupleToSym f = s} T f` in the
monomial basis of `Sym^k (ℝ^ι)` under the canonical quotient `E^{⊗ k} ↠ Sym^k E`. -/
def symQuotientCoord {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (T : TensorCoord ι k)
    (s : Sym ι k) : ℝ :=
  ∑ f ∈ Finset.univ.filter (fun g : Fin k → ι ↦ tupleToSym g = s), T f

/-- Squared monomial `ℓ²` norm `∑_{s : Sym ι k} (symQuotientCoord T s)^2` on `Sym^k (ℝ^ι)`. -/
def symMonomialNormSq {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (T : TensorCoord ι k) : ℝ :=
  ∑ s : Sym ι k, (symQuotientCoord T s) ^ 2

/-- Monomial `ℓ²` norm `√(symMonomialNormSq T)` on `Sym^k (ℝ^ι)`. -/
noncomputable def symMonomialNorm {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (T : TensorCoord ι k) : ℝ :=
  Real.sqrt (symMonomialNormSq T)

/-- Symmetrizing via `symProjector` leaves every symmetric quotient coordinate unchanged. -/
@[simp] theorem symQuotientCoord_symProjector {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (T : TensorCoord ι k) (s : Sym ι k) :
    symQuotientCoord (symProjector T) s = symQuotientCoord T s := by
  let fib := Finset.univ.filter (fun g : Fin k → ι ↦ tupleToSym g = s)
  change (∑ f ∈ fib, symProjector T f) = ∑ f ∈ fib, T f
  have hexpand : (∑ f ∈ fib, symProjector T f) =
      (1 / (k.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin k), ∑ f ∈ fib, T (f ∘ σ) := by
    rw [Finset.sum_congr rfl fun f _ ↦ symProjector_apply T f, ← Finset.mul_sum, Finset.sum_comm]
  have hperm_fib : ∀ σ : Equiv.Perm (Fin k), (∑ f ∈ fib, T (f ∘ σ)) = ∑ f ∈ fib, T f := fun σ ↦
    Finset.sum_bij (fun f _ ↦ f ∘ σ)
      (fun f hf ↦ by
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        rw [tupleToSym_comp_perm, hf])
      (fun _ _ _ _ heq ↦ funext fun i ↦ by simpa using congrFun heq (σ.symm i))
      (fun g hg ↦ ⟨g ∘ σ.symm, by
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        rw [tupleToSym_comp_perm, hg], funext fun _ ↦ by simp⟩)
      (fun _ _ ↦ rfl)
  rw [hexpand]
  simp only [hperm_fib, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac_ne]

private lemma card_tupleToSym_fiber_le_factorial {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (s : Sym ι k) :
    (Finset.univ.filter (fun g : Fin k → ι ↦ tupleToSym g = s)).card ≤ k.factorial := by
  let fib := Finset.univ.filter (fun g : Fin k → ι ↦ tupleToSym g = s)
  change fib.card ≤ k.factorial
  by_cases hne : fib.Nonempty
  · obtain ⟨f₀, hf₀⟩ := hne
    have hf₀s : tupleToSym f₀ = s := (Finset.mem_filter.mp hf₀).2
    have hsub : fib ⊆ Finset.univ.image (fun σ : Equiv.Perm (Fin k) ↦ f₀ ∘ σ) := by
      intro g hg
      obtain ⟨σ, rfl⟩ :=
        (tupleToSym_eq_iff_exists_perm f₀ g).mp (hf₀s.trans (Finset.mem_filter.mp hg).2.symm)
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩
    calc
      fib.card ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin k) ↦ f₀ ∘ σ)).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin k))).card := Finset.card_image_le
      _ = k.factorial := by simp [Fintype.card_perm]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma sum_fiberwise_tupleToSym {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (h : (Fin k → ι) → ℝ) :
    (∑ s : Sym ι k, ∑ f ∈ Finset.univ.filter (fun g : Fin k → ι ↦ tupleToSym g = s), h f) =
      ∑ f : Fin k → ι, h f :=
  Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) h

private lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (u : α → ℝ) :
    (∑ x ∈ s, u x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (u x) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) u

/-- Lower subbundle-vs-quotient squared-norm bound: for every symmetric tensor
`T ∈ SymmetricTensorSubspace ι k`, `tensorL2NormSq T ≤ symMonomialNormSq T`. -/
theorem tensorL2NormSq_le_symMonomialNormSq {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {T : TensorCoord ι k} (hT : T ∈ SymmetricTensorSubspace ι k) :
    tensorL2NormSq T ≤ symMonomialNormSq T := by
  rw [tensorL2NormSq, ← sum_fiberwise_tupleToSym (fun f ↦ (T f) ^ 2), symMonomialNormSq]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  let fib := Finset.univ.filter (fun g : Fin k → ι ↦ tupleToSym g = s)
  change (∑ f ∈ fib, (T f) ^ 2) ≤ (∑ f ∈ fib, T f) ^ 2
  by_cases hne : fib.Nonempty
  · obtain ⟨f₀, hf₀⟩ := hne
    have hf₀s : tupleToSym f₀ = s := (Finset.mem_filter.mp hf₀).2
    have hconst : ∀ g ∈ fib, T g = T f₀ := by
      intro g hg
      obtain ⟨σ, rfl⟩ :=
        (tupleToSym_eq_iff_exists_perm f₀ g).mp (hf₀s.trans (Finset.mem_filter.mp hg).2.symm)
      exact congrFun (hT σ) f₀
    have hsum1 : (∑ f ∈ fib, T f) = (fib.card : ℝ) * T f₀ := by
      rw [Finset.sum_congr rfl fun g hg ↦ hconst g hg]
      simp
    have hsum2 : (∑ f ∈ fib, (T f) ^ 2) = (fib.card : ℝ) * (T f₀) ^ 2 := by
      rw [Finset.sum_congr rfl fun g hg ↦ congrArg (· ^ 2) (hconst g hg)]
      simp
    have hcard1 : (1 : ℝ) ≤ (fib.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨f₀, hf₀⟩
    rw [hsum1, hsum2, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg (T f₀))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Upper quotient-vs-subbundle squared-norm bound: for every `k`-tensor `T : TensorCoord ι k`,
`symMonomialNormSq T ≤ k! * tensorL2NormSq T`. -/
theorem symMonomialNormSq_le_factorial_mul_tensorL2NormSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (T : TensorCoord ι k) :
    symMonomialNormSq T ≤ (k.factorial : ℝ) * tensorL2NormSq T := by
  rw [tensorL2NormSq, ← sum_fiberwise_tupleToSym (fun f ↦ (T f) ^ 2), Finset.mul_sum,
    symMonomialNormSq]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  let fib := Finset.univ.filter (fun g : Fin k → ι ↦ tupleToSym g = s)
  change (∑ f ∈ fib, T f) ^ 2 ≤ (k.factorial : ℝ) * ∑ f ∈ fib, (T f) ^ 2
  have hcs := sq_sum_le_card_mul_sum_sq_real fib T
  have hcard : (fib.card : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast card_tupleToSym_fiber_le_factorial s
  exact le_trans hcs
    (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Lower norm comparison on `SymmetricTensorSubspace ι k`:
`tensorL2Norm T ≤ symMonomialNorm T`. -/
theorem tensorL2Norm_le_symMonomialNorm {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {T : TensorCoord ι k} (hT : T ∈ SymmetricTensorSubspace ι k) :
    tensorL2Norm T ≤ symMonomialNorm T :=
  Real.sqrt_le_sqrt (tensorL2NormSq_le_symMonomialNormSq hT)

/-- Upper norm comparison on `TensorCoord ι k`:
`symMonomialNorm T ≤ √(k!) * tensorL2Norm T`. -/
theorem symMonomialNorm_le_sqrt_factorial_mul_tensorL2Norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (T : TensorCoord ι k) :
    symMonomialNorm T ≤ Real.sqrt (k.factorial : ℝ) * tensorL2Norm T := by
  rw [symMonomialNorm, tensorL2Norm, ← Real.sqrt_mul (Nat.cast_nonneg k.factorial)]
  exact Real.sqrt_le_sqrt (symMonomialNormSq_le_factorial_mul_tensorL2NormSq T)

/-- Exact logarithmic metric comparison on `SymmetricTensorSubspace ι k` (Bost 2001, §4.1.2): for
every nonzero symmetric tensor `T ∈ SymmetricTensorSubspace ι k`,
`0 ≤ log (symMonomialNorm T) - log (tensorL2Norm T) ≤ (1 / 2) * log (k!)`. -/
theorem log_symMonomialNorm_sub_log_tensorL2Norm_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {T : TensorCoord ι k} (hT : T ∈ SymmetricTensorSubspace ι k) (hne : T ≠ 0) :
    0 ≤ Real.log (symMonomialNorm T) - Real.log (tensorL2Norm T) ∧
      Real.log (symMonomialNorm T) - Real.log (tensorL2Norm T) ≤
        (1 / 2 : ℝ) * Real.log (k.factorial : ℝ) := by
  have hpos_sub : 0 < tensorL2Norm T := tensorL2Norm_pos_of_ne_zero hne
  have hle_low : tensorL2Norm T ≤ symMonomialNorm T := tensorL2Norm_le_symMonomialNorm hT
  have hpos_mon : 0 < symMonomialNorm T := lt_of_lt_of_le hpos_sub hle_low
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hsqrt_pos : 0 < Real.sqrt (k.factorial : ℝ) := Real.sqrt_pos.mpr hfac_pos
  constructor
  · rw [sub_nonneg]
    exact Real.log_le_log hpos_sub hle_low
  · have hup := Real.log_le_log hpos_mon (symMonomialNorm_le_sqrt_factorial_mul_tensorL2Norm T)
    rw [Real.log_mul hsqrt_pos.ne' hpos_sub.ne', Real.log_sqrt hfac_pos.le] at hup
    linarith

/-- Orbit indicator symmetric tensor on the `Equiv.Perm (Fin k)`-orbit of `f₀ : Fin k → ι`. -/
def orbitIndicatorTensor {ι : Type*} [DecidableEq ι] {k : ℕ} (f₀ : Fin k → ι) : TensorCoord ι k :=
  fun f ↦ if tupleToSym f = tupleToSym f₀ then 1 else 0

/-- `orbitIndicatorTensor f₀` belongs to `SymmetricTensorSubspace ι k`. -/
theorem orbitIndicatorTensor_mem_symmetricTensorSubspace {ι : Type*} [DecidableEq ι] {k : ℕ}
    (f₀ : Fin k → ι) : orbitIndicatorTensor f₀ ∈ SymmetricTensorSubspace ι k := by
  intro σ
  ext f
  simp [orbitIndicatorTensor]

private lemma normSq_orbitIndicatorTensor_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (f₀ : Fin k → ι) :
    tensorL2NormSq (orbitIndicatorTensor f₀) =
        ((Finset.univ.filter (fun g : Fin k → ι ↦ tupleToSym g = tupleToSym f₀)).card : ℝ) ∧
      symMonomialNormSq (orbitIndicatorTensor f₀) =
        ((Finset.univ.filter (fun g : Fin k → ι ↦ tupleToSym g = tupleToSym f₀)).card : ℝ) ^ 2 := by
  let s₀ : Sym ι k := tupleToSym f₀
  let fib₀ := Finset.univ.filter (fun g : Fin k → ι ↦ tupleToSym g = s₀)
  have hsub_sq : tensorL2NormSq (orbitIndicatorTensor f₀) = (fib₀.card : ℝ) := by
    rw [tensorL2NormSq]
    have hsq : (∑ f : Fin k → ι, (orbitIndicatorTensor f₀ f) ^ 2) = ∑ _f ∈ fib₀, (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp only [orbitIndicatorTensor, s₀]
      split_ifs
      · norm_num
      · norm_num
    rw [hsq, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcoord : ∀ s : Sym ι k, symQuotientCoord (orbitIndicatorTensor f₀) s =
      if s = s₀ then (fib₀.card : ℝ) else 0 := by
    intro s
    rw [symQuotientCoord]
    split_ifs with hs
    · subst hs
      have h1 : (∑ f ∈ fib₀, orbitIndicatorTensor f₀ f) = ∑ _f ∈ fib₀, (1 : ℝ) :=
        Finset.sum_congr rfl fun f hf ↦ by
          simp [orbitIndicatorTensor, s₀, (Finset.mem_filter.mp hf).2]
      change (∑ f ∈ fib₀, orbitIndicatorTensor f₀ f) = (fib₀.card : ℝ)
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    · refine Finset.sum_eq_zero fun f hf ↦ ?_
      have hne : tupleToSym f ≠ s₀ := by
        rw [(Finset.mem_filter.mp hf).2]
        exact hs
      simp [orbitIndicatorTensor, s₀, hne]
  refine ⟨hsub_sq, ?_⟩
  rw [symMonomialNormSq]
  have hterm : (∑ s : Sym ι k, (symQuotientCoord (orbitIndicatorTensor f₀) s) ^ 2) =
      ∑ s : Sym ι k, if s = s₀ then (fib₀.card : ℝ) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hcoord s]
    split_ifs
    · rfl
    · norm_num
  rw [hterm, Finset.sum_ite_eq' Finset.univ s₀]
  simp [fib₀, s₀]

/-- Diagonal basis symmetric tensor `e_{i₀}^{⊗ k}`, attaining comparison constant `1`. -/
def diagBasisTensor {ι : Type*} [DecidableEq ι] (i₀ : ι) (k : ℕ) : TensorCoord ι k :=
  fun f ↦ if f = fun _ ↦ i₀ then 1 else 0

private lemma diagBasisTensor_eq_orbitIndicatorTensor {ι : Type*} [DecidableEq ι] (i₀ : ι)
    (k : ℕ) : diagBasisTensor i₀ k = orbitIndicatorTensor (fun _ : Fin k ↦ i₀) := by
  ext f
  simp only [diagBasisTensor, orbitIndicatorTensor]
  have heq : (f = fun _ ↦ i₀) ↔ tupleToSym f = tupleToSym (fun _ : Fin k ↦ i₀) :=
    ⟨fun h ↦ h ▸ rfl, fun h ↦ by
      obtain ⟨σ, rfl⟩ := (tupleToSym_eq_iff_exists_perm (fun _ : Fin k ↦ i₀) f).mp h.symm
      rfl⟩
  simp only [heq]

/-- `diagBasisTensor i₀ k` belongs to `SymmetricTensorSubspace ι k`. -/
theorem diagBasisTensor_mem_symmetricTensorSubspace {ι : Type*} [DecidableEq ι] (i₀ : ι) (k : ℕ) :
    diagBasisTensor i₀ k ∈ SymmetricTensorSubspace ι k := by
  rw [diagBasisTensor_eq_orbitIndicatorTensor]
  exact orbitIndicatorTensor_mem_symmetricTensorSubspace _

/-- Sharpness of the lower comparison constant `1` on `diagBasisTensor i₀ k`. -/
theorem symMonomialNorm_diagBasisTensor_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (k : ℕ) :
    symMonomialNorm (diagBasisTensor i₀ k) = 1 ∧ tensorL2Norm (diagBasisTensor i₀ k) = 1 := by
  let f₀ : Fin k → ι := fun _ ↦ i₀
  have hfib : Finset.univ.filter (fun g : Fin k → ι ↦ tupleToSym g = tupleToSym f₀) = {f₀} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hg ↦ by
      obtain ⟨σ, rfl⟩ := (tupleToSym_eq_iff_exists_perm f₀ g).mp hg.symm
      rfl, fun hg ↦ hg ▸ rfl⟩
  obtain ⟨hsub, hmon⟩ := normSq_orbitIndicatorTensor_eq_card f₀
  rw [hfib, Finset.card_singleton, Nat.cast_one] at hsub hmon
  rw [one_pow] at hmon
  rw [diagBasisTensor_eq_orbitIndicatorTensor]
  exact ⟨by simp [symMonomialNorm, f₀, hmon], by simp [tensorL2Norm, f₀, hsub]⟩

/-- Sharpness of the upper comparison constant `√(k!)`: whenever `f₀ : Fin k → ι` is injective,
`symMonomialNorm (orbitIndicatorTensor f₀) = √(k!) * tensorL2Norm (orbitIndicatorTensor f₀)`. -/
theorem symMonomialNorm_orbitIndicatorTensor_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {f₀ : Fin k → ι} (hf₀ : Function.Injective f₀) :
    tensorL2Norm (orbitIndicatorTensor f₀) = Real.sqrt (k.factorial : ℝ) ∧
      symMonomialNorm (orbitIndicatorTensor f₀) =
        Real.sqrt (k.factorial : ℝ) * tensorL2Norm (orbitIndicatorTensor f₀) := by
  let fib₀ := Finset.univ.filter (fun g : Fin k → ι ↦ tupleToSym g = tupleToSym f₀)
  have hfib_eq_img : fib₀ = Finset.univ.image (fun σ : Equiv.Perm (Fin k) ↦ f₀ ∘ σ) := by
    ext g
    simp only [fib₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hgs ↦ by
      obtain ⟨σ, rfl⟩ := (tupleToSym_eq_iff_exists_perm f₀ g).mp hgs.symm
      exact ⟨σ, rfl⟩, fun ⟨σ, hσ⟩ ↦ hσ ▸ tupleToSym_comp_perm f₀ σ⟩
  have hinj_act : Function.Injective (fun σ : Equiv.Perm (Fin k) ↦ f₀ ∘ σ) := fun σ₁ σ₂ hcomp ↦
    Equiv.ext fun j ↦ hf₀ (congrFun hcomp j)
  have hcard : fib₀.card = k.factorial := by
    rw [hfib_eq_img, Finset.card_image_of_injective _ hinj_act]
    simp [Fintype.card_perm]
  obtain ⟨hsub, hmon⟩ := normSq_orbitIndicatorTensor_eq_card f₀
  rw [show (Finset.univ.filter (fun g : Fin k → ι ↦ tupleToSym g = tupleToSym f₀)).card =
    k.factorial from hcard] at hsub hmon
  have hnorm_sub : tensorL2Norm (orbitIndicatorTensor f₀) = Real.sqrt (k.factorial : ℝ) := by
    rw [tensorL2Norm, hsub]
  have hfac_nn : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg k.factorial
  refine ⟨hnorm_sub, ?_⟩
  rw [symMonomialNorm, hmon, Real.sqrt_sq hfac_nn, hnorm_sub, Real.mul_self_sqrt hfac_nn]

/-! ### 4. Singular-Value AM–GM Rank-1 Tensor Entanglement Inequality -/

private lemma finset_prod_rpow_nonneg {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.prod_insert hat,
      Real.mul_rpow ha (Finset.prod_nonneg ht), ih ht]

/-- Arithmetic-mean–geometric-mean inequality for squared singular values (`1 ≤ s`):
`s * (∏ j, (σ j)^2) ^ (1 / s) ≤ ∑ j, (σ j)^2`. -/
theorem singularValue_sq_am_gm {s : ℕ} (hs : 1 ≤ s) (σ : Fin s → ℝ) :
    (s : ℝ) * (∏ j : Fin s, (σ j) ^ 2) ^ ((1 : ℝ) / (s : ℝ)) ≤ ∑ j : Fin s, (σ j) ^ 2 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  let w : Fin s → ℝ := fun _ ↦ (1 : ℝ) / (s : ℝ)
  let z : Fin s → ℝ := fun j ↦ (σ j) ^ 2
  have hw : ∀ j ∈ (Finset.univ : Finset (Fin s)), 0 ≤ w j := fun _ _ ↦
    div_nonneg zero_le_one hs_pos.le
  have hw_sum : ∑ j ∈ (Finset.univ : Finset (Fin s)), w j = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hs_ne]
  have hz : ∀ j ∈ (Finset.univ : Finset (Fin s)), 0 ≤ z j := fun j _ ↦ sq_nonneg (σ j)
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw hw_sum hz
  have hprod_eq :
      (∏ j : Fin s, (σ j) ^ 2) ^ ((1 : ℝ) / (s : ℝ)) =
        ∏ j ∈ (Finset.univ : Finset (Fin s)), z j ^ w j :=
    finset_prod_rpow_nonneg Finset.univ z hz ((1 : ℝ) / (s : ℝ))
  have hsum_eq : (∑ j ∈ (Finset.univ : Finset (Fin s)), w j * z j) =
      ((1 : ℝ) / (s : ℝ)) * ∑ j : Fin s, (σ j) ^ 2 := by simp only [w, z, ← Finset.mul_sum]
  rw [← hprod_eq, hsum_eq] at hamgm
  have hmul := mul_le_mul_of_nonneg_left hamgm hs_pos.le
  have hcancel : (s : ℝ) * (((1 : ℝ) / (s : ℝ)) * ∑ j : Fin s, (σ j) ^ 2) =
      ∑ j : Fin s, (σ j) ^ 2 := by field_simp [hs_ne]
  rwa [hcancel] at hmul

/-- Logarithmic rank-1 tensor entanglement inequality (`1 ≤ s`, `∀ j, 0 < σ j`). -/
theorem neg_half_log_sum_sq_le_entanglement_bound {s : ℕ} (hs : 1 ≤ s) (σ : Fin s → ℝ)
    (hσ : ∀ j, 0 < σ j) :
    - (1 / 2 : ℝ) * Real.log (∑ j : Fin s, (σ j) ^ 2) ≤
      - (1 / (s : ℝ)) * (∑ j : Fin s, Real.log (σ j)) - (1 / 2 : ℝ) * Real.log (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hprod_pos : 0 < ∏ j : Fin s, (σ j) ^ 2 := Finset.prod_pos fun j _ ↦ sq_pos_of_pos (hσ j)
  have hrpow_pos : 0 < (∏ j : Fin s, (σ j) ^ 2) ^ ((1 : ℝ) / (s : ℝ)) :=
    Real.rpow_pos_of_pos hprod_pos _
  have hlog_le := Real.log_le_log (mul_pos hs_pos hrpow_pos) (singularValue_sq_am_gm hs σ)
  have hlog_prod : Real.log (∏ j : Fin s, (σ j) ^ 2) = 2 * ∑ j : Fin s, Real.log (σ j) := by
    rw [Real.log_prod (fun j _ ↦ (sq_pos_of_pos (hσ j)).ne'), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.log_pow]
      ring
  rw [Real.log_mul hs_pos.ne' hrpow_pos.ne', Real.log_rpow hprod_pos, hlog_prod] at hlog_le
  linarith

/-- Sharpness of `singularValue_sq_am_gm` on constant singular values `σ j = c`. -/
theorem singularValue_sq_am_gm_const_eq {s : ℕ} (hs : 1 ≤ s) (c : ℝ) :
    (s : ℝ) * (∏ _j : Fin s, c ^ 2) ^ ((1 : ℝ) / (s : ℝ)) = ∑ _j : Fin s, c ^ 2 := by
  have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Real.rpow_natCast (c ^ 2) s, ← Real.rpow_mul (sq_nonneg c),
    show (s : ℝ) * ((1 : ℝ) / (s : ℝ)) = 1 by field_simp [hs_ne], Real.rpow_one]

/-- Sharpness of `neg_half_log_sum_sq_le_entanglement_bound` on `σ j = c > 0` (`I_s` witness). -/
theorem neg_half_log_sum_sq_const_eq {s : ℕ} (hs : 1 ≤ s) {c : ℝ} (hc : 0 < c) :
    - (1 / 2 : ℝ) * Real.log (∑ _j : Fin s, c ^ 2) =
      - (1 / (s : ℝ)) * (∑ _j : Fin s, Real.log c) - (1 / 2 : ℝ) * Real.log (s : ℝ) := by
  have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.log_mul hs_ne (sq_pos_of_pos hc).ne', Real.log_pow]
  have hcancel : (1 / (s : ℝ)) * ((s : ℝ) * Real.log c) = Real.log c := by field_simp [hs_ne]
  linarith

/-- For Schmidt rank `s ≤ r₁, r₂`, `(1 / 2) * log s ≤ bostChenBinaryDefect r₁ r₂`. -/
theorem entanglement_term_le_bostChenBinaryDefect {s r₁ r₂ : ℕ} (hr₁ : s ≤ r₁) (hr₂ : s ≤ r₂) :
    (1 / 2 : ℝ) * Real.log (s : ℝ) ≤ bostChenBinaryDefect r₁ r₂ := by
  rw [bostChenBinaryDefect, ← Nat.cast_min]
  exact mul_le_mul_of_nonneg_left (log_natCast_mono (le_min hr₁ hr₂)) (by positivity)

/-! ### 5. Arakelov Slope Stability Consequences for Symmetric and Twisted Tensor Powers -/

/-- Bost–Chen defect for `Sym^i(E₁) ⊗ E₂` with `rk(E₁) = r₁` and `rk(E₂) = r₂`. -/
noncomputable def symTwistedDefect (r₁ r₂ i : ℕ) : ℝ :=
  if i = 0 then 0 else tensorPowerDefect r₁ i + bostChenBinaryDefect (symRank r₁ i) r₂

@[simp] theorem symTwistedDefect_zero (r₁ r₂ : ℕ) : symTwistedDefect r₁ r₂ 0 = 0 := rfl

/-- Linear-in-`i` upper bound `symTwistedDefect r₁ r₂ i ≤ (i / 2) * log r₁ + (1 / 2) * log r₂`. -/
theorem symTwistedDefect_le_linear_log (r₁ r₂ i : ℕ) :
    symTwistedDefect r₁ r₂ i ≤
      ((i : ℝ) / 2) * Real.log (r₁ : ℝ) + (1 / 2 : ℝ) * Real.log (r₂ : ℝ) := by
  cases i with
  | zero =>
    simp only [symTwistedDefect_zero, Nat.cast_zero, zero_div, zero_mul, zero_add]
    exact mul_nonneg (by positivity) (log_natCast_nonneg r₂)
  | succ m =>
    rw [symTwistedDefect]
    simp only [Nat.succ_ne_zero, ↓reduceIte, tensorPowerDefect, bostChenBinaryDefect,
      ← Nat.cast_min]
    have h₁ : ((((m + 1 : ℕ) : ℝ) - 1) / 2) * Real.log (r₁ : ℝ) ≤
        (((m + 1 : ℕ) : ℝ) / 2) * Real.log (r₁ : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (log_natCast_nonneg r₁)
    have h₂ : (1 / 2 : ℝ) * Real.log ((min (symRank r₁ (m + 1)) r₂ : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (r₂ : ℝ) :=
      mul_le_mul_of_nonneg_left (log_natCast_mono (min_le_right _ _)) (by positivity)
    linarith

/-- Semistable Arakelov slope bound for symmetric powers under `tensorPowerDefect`. -/
theorem arakelovSlope_le_of_symPower_semistable {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {d : Submodule K V → ℝ} [Submodule.IsArakelovDegree d]
    {d_sym : Submodule K W → ℝ} [Submodule.IsArakelovDegree d_sym]
    {k : ℕ} (hss : Submodule.IsSlopeSemistable d ⊤)
    (hbound : Submodule.maximalArakelovSlope d_sym ⊤ ≤
      (k : ℝ) * Submodule.maximalArakelovSlope d ⊤ + tensorPowerDefect (Module.finrank K V) k)
    {U : Submodule K W} (hU : U ≠ ⊥) :
    Submodule.arakelovSlope d_sym U ≤
      (k : ℝ) * Submodule.arakelovSlope d ⊤ + tensorPowerDefect (Module.finrank K V) k := by
  have hmax_eq : Submodule.maximalArakelovSlope d ⊤ = Submodule.arakelovSlope d ⊤ :=
    (Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq
      (Submodule.isSlopeSemistable_iff.mp hss).1).mp hss
  rw [hmax_eq] at hbound
  exact le_trans (Submodule.arakelovSlope_le_maximalArakelovSlope hU le_top) hbound

end Arakelov.SymmetricTensorSlope
