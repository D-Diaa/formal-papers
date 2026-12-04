module

public import PaperLib.Algebra.MvPolynomial.ClosedTwoForm
public import PaperLib.RingTheory.UniqueFactorizationDomain.MatrixEndomorphism
public import PaperLib.RingTheory.WeylAlgebra.UniversalPBW

import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Polynomial Azumaya Splitting and Trace Formulas for the Weyl Algebra in Prime Characteristic

In prime characteristic `p`, the universal Weyl algebra `WeylAlgebra R σ` splits after polynomial
extension over its central `p`-th power variables into the endomorphism algebra of the
rank-`p ^ |σ|` free module `(σ → Fin p) → MvPolynomial (σ ⊕ σ) R` modeling
`S[T_i | i ∈ σ] / (T_i^p | i ∈ σ)` over `S = MvPolynomial (σ ⊕ σ) R`.

## Main declarations

- `WeylAlgebra.truncNuX`, `WeylAlgebra.truncNuD`, `WeylAlgebra.truncNu`, `WeylAlgebra.truncNuHat`,
  `WeylAlgebra.isWeylPair_truncNu`, `WeylAlgebra.truncNu_pow_char_eq_zero`,
  `WeylAlgebra.truncNuHat_pow_char_eq_zero`, `WeylAlgebra.lie_truncNu_truncNu`,
  `WeylAlgebra.lie_truncNuHat_truncNu`, `WeylAlgebra.lie_truncNuHat_truncNuHat`: truncated Weyl and
  symplectic dual operators with `p`-th power nilpotency and commutation laws.
- `WeylAlgebra.truncNuMonomial`, `WeylAlgebra.linearIndependent_truncNuMonomial`,
  `WeylAlgebra.span_range_truncNuMonomial_eq_top`, `WeylAlgebra.truncNuBasis`: restricted truncated
  monomial basis of `Module.End S ((σ → Fin p) → S)`.
- `WeylAlgebra.truncCoordDeriv`, `WeylAlgebra.azumayaSplitAlgHom`,
  `WeylAlgebra.azumayaSplitAlgHom_gen_pow_char`, `WeylAlgebra.truncCentralizerOp`,
  `WeylAlgebra.commute_truncCentralizerOp_azumayaSplitAlgHom`: polynomial Azumaya splitting
  homomorphism and commuting symplectic centralizer operators.
- `WeylAlgebra.azumayaSplitMonomial`, `WeylAlgebra.azumayaSplitMonomial_sub_truncNuBasis_mem_span`,
  `WeylAlgebra.azumayaSplitBasis`, `WeylAlgebra.azumayaSplitAlgHom_injective`: unitriangularity,
  Azumaya splitting basis, and injectivity for finite `σ`.
- `WeylAlgebra.trace_truncNuMonomial`, `WeylAlgebra.trace_azumayaSplitMonomial`,
  `WeylAlgebra.trace_eq_neg_one_pow_mul_repr_top`,
  `WeylAlgebra.trace_azumayaSplitMonomial_top_zmod_two`,
  `WeylAlgebra.azumayaSplitAlgHom_X_ne_zero_zmod_two`: trace extraction formulas via Wilson's
  theorem and `ZMod 2` witnesses on `Fin 1`.
-/

@[expose] public section

namespace WeylAlgebra

/-! ### 1. Truncated polynomial Weyl module and operators -/

section TruncNuSemiring
variable (R σ : Type*) (p : ℕ) [CommSemiring R] [DecidableEq σ]

/-- Truncated multiplication operator $\nu_{\iota_1(i)}$ on the free `MvPolynomial (σ ⊕ σ) R`-module
`(σ → Fin p) → MvPolynomial (σ ⊕ σ) R`, corresponding to multiplication by $T_i$ in
$S[T_r \mid r \in \sigma] / (T_r^p \mid r \in \sigma)$. -/
noncomputable def truncNuX (i : σ) :
    Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R) where
  toFun v β :=
    if (β i : ℕ) = 0 then 0
    else v (Function.update β i ⟨(β i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β i).isLt⟩)
  map_add' u v := by apply funext; intro β; by_cases h : (β i : ℕ) = 0 <;> simp [h]
  map_smul' c v := by apply funext; intro β; by_cases h : (β i : ℕ) = 0 <;> simp [h]

/-- Definitional formula for `WeylAlgebra.truncNuX`. -/
theorem truncNuX_def (i : σ) (v : (σ → Fin p) → MvPolynomial (σ ⊕ σ) R) (β : σ → Fin p) :
    truncNuX R σ p i v β = if (β i : ℕ) = 0 then 0
      else v (Function.update β i ⟨(β i : ℕ) - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β i).isLt⟩) := rfl

variable {σ} in
@[simp, grind =]
theorem truncNuX_apply (i : σ) (v : (σ → Fin p) → MvPolynomial (σ ⊕ σ) R) (β : σ → Fin p) :
    truncNuX R σ p i v β = if (β i : ℕ) = 0 then 0
      else v (Function.update β i ⟨(β i : ℕ) - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β i).isLt⟩) := rfl

/-- Truncated formal differentiation operator $\nu_{\iota_2(i)} = \partial / \partial T_i$ on
`(σ → Fin p) → MvPolynomial (σ ⊕ σ) R`. -/
noncomputable def truncNuD (i : σ) :
    Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R) where
  toFun v β :=
    if h : (β i : ℕ) + 1 < p then
      (((β i : ℕ) + 1 : ℕ) : MvPolynomial (σ ⊕ σ) R) * v (Function.update β i ⟨(β i : ℕ) + 1, h⟩)
    else 0
  map_add' u v := by apply funext; intro β; by_cases h : (β i : ℕ) + 1 < p <;> simp [h, mul_add]
  map_smul' c v := by
    apply funext; intro β; by_cases h : (β i : ℕ) + 1 < p <;> simp [h, mul_left_comm]

/-- Definitional formula for `WeylAlgebra.truncNuD`. -/
theorem truncNuD_def (i : σ) (v : (σ → Fin p) → MvPolynomial (σ ⊕ σ) R) (β : σ → Fin p) :
    truncNuD R σ p i v β = if h : (β i : ℕ) + 1 < p then
      (((β i : ℕ) + 1 : ℕ) : MvPolynomial (σ ⊕ σ) R) * v (Function.update β i ⟨(β i : ℕ) + 1, h⟩)
    else 0 := rfl

variable {σ} in
@[simp, grind =]
theorem truncNuD_apply (i : σ) (v : (σ → Fin p) → MvPolynomial (σ ⊕ σ) R) (β : σ → Fin p) :
    truncNuD R σ p i v β = if h : (β i : ℕ) + 1 < p then
      (((β i : ℕ) + 1 : ℕ) : MvPolynomial (σ ⊕ σ) R) * v (Function.update β i ⟨(β i : ℕ) + 1, h⟩)
    else 0 := rfl

/-- Unified truncated generator family `σ ⊕ σ → Module.End S M` sending `Sum.inl i` to
`truncNuX R σ p i` and `Sum.inr i` to `truncNuD R σ p i`. -/
noncomputable def truncNu :
    σ ⊕ σ → Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R) :=
  Sum.elim (truncNuX R σ p) (truncNuD R σ p)

/-- Definitional equality for `WeylAlgebra.truncNu`. -/
theorem truncNu_def : truncNu R σ p = Sum.elim (truncNuX R σ p) (truncNuD R σ p) := rfl

variable {σ} in @[simp, grind =]
theorem truncNu_inl (i : σ) : truncNu R σ p (Sum.inl i) = truncNuX R σ p i := rfl

variable {σ} in @[simp, grind =]
theorem truncNu_inr (i : σ) : truncNu R σ p (Sum.inr i) = truncNuD R σ p i := rfl

variable {σ} in
/-- Pointwise formula for powers `truncNuX R σ p i ^ m`. -/
@[grind =]
theorem truncNuX_pow_apply (i : σ) (m : ℕ)
    (v : (σ → Fin p) → MvPolynomial (σ ⊕ σ) R) (β : σ → Fin p) :
    (truncNuX R σ p i ^ m) v β = if m ≤ (β i : ℕ) then
      v (Function.update β i ⟨(β i : ℕ) - m, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β i).isLt⟩)
    else 0 := by
  induction m generalizing β with
  | zero => simp [Fin.eta]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, truncNuX_apply]
    by_cases h0 : (β i : ℕ) = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, ih, Function.update_self, Function.update_idem]
      by_cases hm : m ≤ (β i : ℕ) - 1
      · simp only [hm, show m + 1 ≤ (β i : ℕ) by omega, ↓reduceIte]
        congr 2; exact Fin.ext (by dsimp only; omega)
      · simp [hm, show ¬ (m + 1 ≤ (β i : ℕ)) by omega]

variable {σ} in
/-- Pointwise formula for powers `truncNuD R σ p i ^ m` via `Nat.descFactorial`. -/
@[grind =]
theorem truncNuD_pow_apply (i : σ) (m : ℕ)
    (v : (σ → Fin p) → MvPolynomial (σ ⊕ σ) R) (β : σ → Fin p) :
    (truncNuD R σ p i ^ m) v β = if hm : (β i : ℕ) + m < p then
      ((((β i : ℕ) + m).descFactorial m : ℕ) : MvPolynomial (σ ⊕ σ) R) *
        v (Function.update β i ⟨(β i : ℕ) + m, hm⟩)
    else 0 := by
  induction m generalizing β with
  | zero => simp [(β i).isLt, Fin.eta]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, truncNuD_apply]
    by_cases h1 : (β i : ℕ) + 1 < p
    · simp only [h1, ↓reduceDIte, ih, Function.update_self, Function.update_idem]
      by_cases hm : (β i : ℕ) + 1 + m < p
      · have hdesc : ((β i : ℕ) + 1) * ((β i : ℕ) + 1 + m).descFactorial m =
            ((β i : ℕ) + (m + 1)).descFactorial (m + 1) := by
          rw [Nat.descFactorial_succ, show (β i : ℕ) + (m + 1) - m = (β i : ℕ) + 1 by omega,
            show (β i : ℕ) + (m + 1) = (β i : ℕ) + 1 + m by omega]
        simp only [hm, show (β i : ℕ) + (m + 1) < p by omega, ↓reduceDIte, ← mul_assoc,
          ← Nat.cast_mul, hdesc]
        congr 3; exact Fin.ext (by dsimp only; omega)
      · simp [hm, show ¬ ((β i : ℕ) + (m + 1) < p) by omega]
    · simp [h1, show ¬ ((β i : ℕ) + (m + 1) < p) by omega]

variable {σ} in
/-- `truncNuX R σ p i ^ p = 0` over any commutative semiring `R` and modulus `p`. -/
@[simp, grind =] theorem truncNuX_pow_char_eq_zero (i : σ) : truncNuX R σ p i ^ p = 0 :=
  LinearMap.ext fun _ ↦ funext fun β ↦ by simp [truncNuX_pow_apply, Nat.not_le_of_lt (β i).isLt]

variable {σ} in
/-- `truncNuD R σ p i ^ p = 0` over any commutative semiring `R` and modulus `p`. -/
@[simp, grind =] theorem truncNuD_pow_char_eq_zero (i : σ) : truncNuD R σ p i ^ p = 0 :=
  LinearMap.ext fun _ ↦ funext fun β ↦ by
    simp [truncNuD_pow_apply, show ¬ ((β i : ℕ) + p < p) by omega]

variable {σ} in
/-- `truncNu R σ p s ^ p = 0` for all `s : σ ⊕ σ` over any commutative semiring `R`. -/
@[simp, grind =] theorem truncNu_pow_char_eq_zero (s : σ ⊕ σ) : truncNu R σ p s ^ p = 0 := by
  rcases s with i | i <;> simp

variable {σ} in
/-- Coordinate operators `truncNuX` pairwise commute over any commutative semiring `R`. -/
theorem truncNuX_mul_truncNuX (i j : σ) :
    truncNuX R σ p i * truncNuX R σ p j = truncNuX R σ p j * truncNuX R σ p i := by
  rcases eq_or_ne i j with rfl | hij; · rfl
  refine LinearMap.ext fun v ↦ funext fun β ↦ ?_
  simp only [mul_apply_eq_comp, truncNuX_apply]
  by_cases hi : (β i : ℕ) = 0 <;> by_cases hj : (β j : ℕ) = 0 <;>
    simp [hi, hj, Function.update_of_ne hij, Function.update_of_ne hij.symm,
      Function.update_comm hij]

variable {σ} in
/-- Differential operators `truncNuD` pairwise commute over any commutative semiring `R`. -/
theorem truncNuD_mul_truncNuD (i j : σ) :
    truncNuD R σ p i * truncNuD R σ p j = truncNuD R σ p j * truncNuD R σ p i := by
  rcases eq_or_ne i j with rfl | hij; · rfl
  refine LinearMap.ext fun v ↦ funext fun β ↦ ?_
  simp only [mul_apply_eq_comp, truncNuD_apply]
  by_cases hi : (β i : ℕ) + 1 < p <;> by_cases hj : (β j : ℕ) + 1 < p <;>
    simp [hi, hj, Function.update_of_ne hij, Function.update_of_ne hij.symm,
      Function.update_comm hij, mul_left_comm]

variable {σ} in
/-- Distinct-index `truncNuD i` and `truncNuX j` (`i ≠ j`) commute over any commutative semiring
`R`. -/
theorem truncNuD_mul_truncNuX_of_ne {i j : σ} (hij : i ≠ j) :
    truncNuD R σ p i * truncNuX R σ p j = truncNuX R σ p j * truncNuD R σ p i := by
  refine LinearMap.ext fun v ↦ funext fun β ↦ ?_
  simp only [mul_apply_eq_comp, truncNuD_apply, truncNuX_apply]
  by_cases hi : (β i : ℕ) + 1 < p <;> by_cases hj : (β j : ℕ) = 0 <;>
    simp [hi, hj, Function.update_of_ne hij, Function.update_of_ne hij.symm,
      Function.update_comm hij]

/-- Over a commutative semiring `R` of prime characteristic `p`, `truncNuX R σ p` and
`truncNuD R σ p` form a Weyl pair in `Module.End (MvPolynomial (σ ⊕ σ) R)
((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)`. -/
theorem isWeylPair_truncNu [Fact p.Prime] [CharP R p] :
    IsWeylPair (truncNuX R σ p) (truncNuD R σ p) := by
  have hp : p.Prime := Fact.out
  refine ⟨truncNuX_mul_truncNuX R p, truncNuD_mul_truncNuD R p,
    fun _ _ hij ↦ truncNuD_mul_truncNuX_of_ne R p hij, fun i ↦ ?_⟩
  refine LinearMap.ext fun v ↦ funext fun β ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, Pi.add_apply,
    truncNuD_apply, truncNuX_apply]
  by_cases h0 : (β i : ℕ) = 0
  · simp only [h0, zero_add, hp.one_lt, ↓reduceDIte, ↓reduceIte, Nat.cast_one, one_mul,
      Function.update_self, Nat.one_ne_zero, Nat.sub_self, Function.update_idem]
    congr 1; funext j; rcases eq_or_ne j i with rfl | hji
    · rw [Function.update_self]; exact Fin.ext h0.symm
    · exact Function.update_of_ne hji _ _
  · have hsub_eq : (β i : ℕ) - 1 + 1 = (β i : ℕ) := by omega
    by_cases h1 : (β i : ℕ) + 1 < p
    · simp [h0, h1, (β i).isLt, hsub_eq, add_one_mul]
    · have hβp : (β i : ℕ) + 1 = p := by have := (β i).isLt; omega
      have hp0 : ((p : ℕ) : MvPolynomial (σ ⊕ σ) R) = 0 := by
        rw [← map_natCast (algebraMap R (MvPolynomial (σ ⊕ σ) R)), CharP.cast_eq_zero, map_zero]
      simp only [h0, h1, (β i).isLt, ↓reduceDIte, ↓reduceIte, Function.update_self,
        Function.update_idem, hsub_eq, Fin.eta, Function.update_eq_self]
      rw [← add_one_mul, ← Nat.cast_add_one, hβp, hp0, zero_mul]

/-- Every matrix entry of `truncNu R σ p s` in `Pi.basisFun` lies in
`Set.range (algebraMap R (MvPolynomial (σ ⊕ σ) R))`. -/
theorem truncNu_toMatrix_mem_range_algebraMap [Fintype σ] (s : σ ⊕ σ) (α β : σ → Fin p) :
    LinearMap.toMatrix (Pi.basisFun (MvPolynomial (σ ⊕ σ) R) (σ → Fin p))
      (Pi.basisFun (MvPolynomial (σ ⊕ σ) R) (σ → Fin p)) (truncNu R σ p s) α β ∈
      Set.range (algebraMap R (MvPolynomial (σ ⊕ σ) R)) := by
  classical
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  rcases s with i | i
  · rw [truncNu_inl, truncNuX_apply]; split_ifs with h0
    · exact ⟨0, map_zero _⟩
    · rw [Pi.single_apply]; split_ifs
      · exact ⟨1, map_one _⟩
      · exact ⟨0, map_zero _⟩
  · rw [truncNu_inr, truncNuD_apply]; split_ifs with h1
    · rw [Pi.single_apply]; split_ifs
      · exact ⟨((α i : ℕ) + 1 : ℕ), by simp⟩
      · rw [mul_zero]; exact ⟨0, map_zero _⟩
    · exact ⟨0, map_zero _⟩

end TruncNuSemiring

section TruncNuRing
variable (R σ : Type*) (p : ℕ) [CommRing R] [DecidableEq σ]

/-- Symplectic dual truncated operator family $\widehat{\nu}$ on
`(σ → Fin p) → MvPolynomial (σ ⊕ σ) R`, sending `Sum.inl i` to `-truncNuD R σ p i` and
`Sum.inr i` to `truncNuX R σ p i`. -/
noncomputable def truncNuHat :
    σ ⊕ σ → Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R) :=
  Sum.elim (fun i ↦ -truncNuD R σ p i) (truncNuX R σ p)

/-- Definitional equality for `WeylAlgebra.truncNuHat`. -/
theorem truncNuHat_def :
    truncNuHat R σ p = Sum.elim (fun i ↦ -truncNuD R σ p i) (truncNuX R σ p) := rfl

variable {σ} in @[simp, grind =]
theorem truncNuHat_inl (i : σ) : truncNuHat R σ p (Sum.inl i) = -truncNuD R σ p i := rfl

variable {σ} in @[simp, grind =]
theorem truncNuHat_inr (i : σ) : truncNuHat R σ p (Sum.inr i) = truncNuX R σ p i := rfl

variable {σ} in
/-- `truncNuHat R σ p s ^ p = 0` for any `p : ℕ`. -/
@[simp, grind =] theorem truncNuHat_pow_char_eq_zero (s : σ ⊕ σ) :
    truncNuHat R σ p s ^ p = 0 := by
  rcases s with i | i
  · rw [truncNuHat_inl, neg_pow, truncNuD_pow_char_eq_zero, mul_zero]
  · simp

variable {σ} in
/-- Symplectic commutator relation `[truncNu R σ p i, truncNu R σ p j] = symplecticScalar R i j`. -/
@[simp, grind =] theorem lie_truncNu_truncNu [Fact p.Prime] [CharP R p] (i j : σ ⊕ σ) :
    ⁅truncNu R σ p i, truncNu R σ p j⁆ =
      algebraMap R (Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R))
        (symplecticScalar R i j) :=
  (isWeylPair_iff_lie_eq_symplecticScalar R (z := truncNu R σ p)).mp (isWeylPair_truncNu R σ p) i j

variable {σ} in
/-- Dual pairing commutator `[truncNuHat R σ p i, truncNu R σ p j] = -δ_{i,j}`. -/
@[simp, grind =] theorem lie_truncNuHat_truncNu [Fact p.Prime] [CharP R p] (i j : σ ⊕ σ) :
    ⁅truncNuHat R σ p i, truncNu R σ p j⁆ = if i = j then -1 else 0 := by
  have hw := isWeylPair_truncNu R σ p
  rcases i with a | a <;> rcases j with b | b
  · rcases eq_or_ne a b with rfl | hab <;> simp [Ring.lie_def, hw.d_mul_x_self, hw.d_mul_x_of_ne, *]
  · simp [Ring.lie_def, hw.d_mul_d a b]
  · simp [Ring.lie_def, hw.x_mul_x a b]
  · rcases eq_or_ne a b with rfl | hab
    · simp only [truncNuHat_inr, truncNu_inr, ↓reduceIte, Ring.lie_def, hw.d_mul_x_self a]; abel
    · simp [Ring.lie_def, (hw.d_mul_x_of_ne hab.symm).symm, hab]

variable {σ} in
/-- Symplectic commutator relation `[truncNuHat R σ p i, truncNuHat R σ p j] =
symplecticScalar R i j`. -/
@[simp, grind =]
theorem lie_truncNuHat_truncNuHat [Fact p.Prime] [CharP R p] (i j : σ ⊕ σ) :
    ⁅truncNuHat R σ p i, truncNuHat R σ p j⁆ =
      algebraMap R (Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R))
        (symplecticScalar R i j) := by
  have hw := isWeylPair_truncNu R σ p
  rcases i with a | a <;> rcases j with b | b
  · simp [Ring.lie_def, hw.d_mul_d a b]
  · rcases eq_or_ne a b with rfl | hab <;>
      simp [Ring.lie_def, hw.d_mul_x_self, symplecticScalar_inl_inr_of_ne, hw.d_mul_x_of_ne, *]
  · rcases eq_or_ne a b with rfl | hab
    · simp only [truncNuHat_inr, truncNuHat_inl, symplecticScalar_inr_inl_self, map_one,
        Ring.lie_def, mul_neg, neg_mul, sub_neg_eq_add, hw.d_mul_x_self a]; abel
    · simp [Ring.lie_def, symplecticScalar_inr_inl_of_ne R hab, (hw.d_mul_x_of_ne hab.symm).symm]
  · simp [Ring.lie_def, hw.x_mul_x a b]

end TruncNuRing

section TruncNuBasis
variable (R σ : Type*) (p : ℕ) [CommSemiring R] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] in
/-- Powers of `truncNuX R σ p i` pairwise commute on any `Finset σ`. -/
theorem truncNuX_pow_pairwise_commute (s : Finset σ) (a : σ → ℕ) :
    (s : Set σ).Pairwise (Function.onFun Commute fun i : σ ↦ truncNuX R σ p i ^ a i) :=
  fun i _ j _ _ ↦ Commute.pow_pow (truncNuX_mul_truncNuX R p i j) (a i) (a j)

omit [Fintype σ] in
/-- Powers of `truncNuD R σ p i` pairwise commute on any `Finset σ`. -/
theorem truncNuD_pow_pairwise_commute (s : Finset σ) (b : σ → ℕ) :
    (s : Set σ).Pairwise (Function.onFun Commute fun i : σ ↦ truncNuD R σ p i ^ b i) :=
  fun i _ j _ _ ↦ Commute.pow_pow (truncNuD_mul_truncNuD R p i j) (b i) (b j)

private lemma truncNuX_noncommProd_apply (s : Finset σ) (a : σ → ℕ)
    (v : (σ → Fin p) → MvPolynomial (σ ⊕ σ) R) (β : σ → Fin p) :
    (s.noncommProd (fun i ↦ truncNuX R σ p i ^ a i)
      (truncNuX_pow_pairwise_commute R σ p s a)) v β =
      if ∀ i ∈ s, a i ≤ (β i : ℕ) then
        v (fun i ↦ if i ∈ s then
          ⟨(β i : ℕ) - a i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (β i).isLt⟩ else β i)
      else 0 := by
  induction s using Finset.cons_induction generalizing β with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.noncommProd_cons, mul_apply_eq_comp, truncNuX_pow_apply]
    by_cases hai : a i ≤ (β i : ℕ)
    · simp only [hai, ↓reduceIte, ih]
      split_ifs with hs' hs hs
      · congr 1; apply funext; intro j
        rcases eq_or_ne j i with rfl | hji
        · simp [hi]
        · simp [hji]
      · exfalso; apply hs; rw [Finset.forall_mem_cons]
        refine ⟨hai, fun j hj ↦ ?_⟩
        simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using hs' j hj
      · exfalso; apply hs'; intro j hj
        simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using
          hs j (Finset.mem_cons_of_mem hj)
      · rfl
    · have hs : ¬ (∀ j ∈ Finset.cons i s hi, a j ≤ (β j : ℕ)) :=
        fun h ↦ hai (h i (Finset.mem_cons_self i s))
      simp only [hai, hs, ↓reduceIte]

private lemma truncNuD_noncommProd_apply (s : Finset σ) (b : σ → ℕ)
    (v : (σ → Fin p) → MvPolynomial (σ ⊕ σ) R) (β : σ → Fin p) :
    (s.noncommProd (fun i ↦ truncNuD R σ p i ^ b i)
      (truncNuD_pow_pairwise_commute R σ p s b)) v β =
      if h : ∀ i ∈ s, (β i : ℕ) + b i < p then
        (∏ i ∈ s, ((((β i : ℕ) + b i).descFactorial (b i) : ℕ) : MvPolynomial (σ ⊕ σ) R)) *
          v (fun i ↦ if hi : i ∈ s then ⟨(β i : ℕ) + b i, h i hi⟩ else β i)
      else 0 := by
  induction s using Finset.cons_induction generalizing β with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.noncommProd_cons, mul_apply_eq_comp, truncNuD_pow_apply]
    by_cases hbi : (β i : ℕ) + b i < p
    · simp only [hbi, ↓reduceDIte, ih]
      split_ifs with hs' hs hs
      · rw [Finset.prod_cons, ← mul_assoc]
        congr 2
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        · apply funext; intro j
          rcases eq_or_ne j i with rfl | hji
          · simp [hi]
          · simp [hji]
      · exfalso; apply hs; rw [Finset.forall_mem_cons]
        refine ⟨hbi, fun j hj ↦ ?_⟩
        simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using hs' j hj
      · exfalso; apply hs'; intro j hj
        simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using
          hs j (Finset.mem_cons_of_mem hj)
      · exact mul_zero _
    · have hs : ¬ (∀ j ∈ Finset.cons i s hi, (β j : ℕ) + b j < p) :=
        fun h ↦ hbi (h i (Finset.mem_cons_self i s))
      simp only [hbi, hs, ↓reduceDIte]

/-- Normally ordered truncated monomial
$\bigl(\prod_{i \in \sigma} \nu_{\iota_1(i)}^{e(\iota_1(i))}\bigr)
\bigl(\prod_{i \in \sigma} \nu_{\iota_2(i)}^{e(\iota_2(i))}\bigr)$ in
`Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)`. -/
noncomputable def truncNuMonomial (e : (σ ⊕ σ) → ℕ) :
    Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R) :=
  Finset.univ.noncommProd (fun i ↦ truncNuX R σ p i ^ e (Sum.inl i))
      (truncNuX_pow_pairwise_commute R σ p Finset.univ (fun i ↦ e (Sum.inl i))) *
    Finset.univ.noncommProd (fun i ↦ truncNuD R σ p i ^ e (Sum.inr i))
      (truncNuD_pow_pairwise_commute R σ p Finset.univ (fun i ↦ e (Sum.inr i)))

/-- Definitional equality for `WeylAlgebra.truncNuMonomial`. -/
theorem truncNuMonomial_def (e : (σ ⊕ σ) → ℕ) :
    truncNuMonomial R σ p e =
      Finset.univ.noncommProd (fun i ↦ truncNuX R σ p i ^ e (Sum.inl i))
          (truncNuX_pow_pairwise_commute R σ p Finset.univ (fun i ↦ e (Sum.inl i))) *
        Finset.univ.noncommProd (fun i ↦ truncNuD R σ p i ^ e (Sum.inr i))
          (truncNuD_pow_pairwise_commute R σ p Finset.univ (fun i ↦ e (Sum.inr i))) := rfl

variable {σ} in
/-- Explicit pointwise formula for `truncNuMonomial R σ p e` applied to `v` at `β`. -/
@[grind =]
theorem truncNuMonomial_apply (e : (σ ⊕ σ) → ℕ)
    (v : (σ → Fin p) → MvPolynomial (σ ⊕ σ) R) (β : σ → Fin p) :
    truncNuMonomial R σ p e v β =
      if ∀ i : σ, e (Sum.inl i) ≤ (β i : ℕ) then
        if h : ∀ i : σ, (β i : ℕ) - e (Sum.inl i) + e (Sum.inr i) < p then
          (∏ i : σ, ((((β i : ℕ) - e (Sum.inl i) + e (Sum.inr i)).descFactorial
            (e (Sum.inr i)) : ℕ) : MvPolynomial (σ ⊕ σ) R)) *
            v (fun i ↦ ⟨(β i : ℕ) - e (Sum.inl i) + e (Sum.inr i), h i⟩)
        else 0
      else 0 := by
  rw [truncNuMonomial_def, mul_apply_eq_comp, truncNuX_noncommProd_apply]
  by_cases ha : ∀ i : σ, e (Sum.inl i) ≤ (β i : ℕ)
  · simp only [Finset.mem_univ, forall_true_left, ha, ↓reduceIte, truncNuD_noncommProd_apply]
    by_cases hb : ∀ i : σ, (β i : ℕ) - e (Sum.inl i) + e (Sum.inr i) < p <;> simp [hb]
  · simp [ha]

@[simp, grind =]
theorem truncNuMonomial_zero : truncNuMonomial R σ p 0 = 1 := by
  apply LinearMap.ext; intro v; apply funext; intro β
  rw [truncNuMonomial_apply, one_apply_eq_self]
  simp [(β _).isLt]

end TruncNuBasis

section TruncNuBasisRing
variable (R σ : Type*) (p : ℕ) [CommRing R] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private lemma isUnit_natCast_mvPoly_of_not_dvd [Fact p.Prime] [CharP R p] {n : ℕ} (hn : ¬ p ∣ n) :
    IsUnit ((n : ℕ) : MvPolynomial (σ ⊕ σ) R) := by
  let f : ZMod p →+* MvPolynomial (σ ⊕ σ) R :=
    (algebraMap R (MvPolynomial (σ ⊕ σ) R)).comp (ZMod.castHom (dvd_refl p) R)
  have hne : ((n : ℕ) : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  simpa [f] using (isUnit_iff_ne_zero.mpr hne).map f

omit [DecidableEq σ] in
private lemma isUnit_prod_factorial_mvPoly [Fact p.Prime] [CharP R p] (γ : σ → Fin p) :
    IsUnit (∏ i : σ, (((γ i : ℕ).factorial : ℕ) : MvPolynomial (σ ⊕ σ) R)) := by
  have hp : p.Prime := Fact.out
  have hndvd : ∀ m < p, ¬ p ∣ m.factorial := by
    intro m; induction m with
    | zero => intro _; exact hp.not_dvd_one
    | succ m ih =>
      intro hm; rw [Nat.factorial_succ, hp.dvd_mul, not_or]
      exact ⟨Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hm, ih (by omega)⟩
  refine Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun i _ ↦ ?_
  exact isUnit_natCast_mvPoly_of_not_dvd R σ p (hndvd _ (γ i).isLt)

private lemma truncNuMonomial_single_eq_zero_of_not_le (e : (σ ⊕ σ) → Fin p)
    (γ α : σ → Fin p)
    (h : ¬ ((∀ i : σ, (e (Sum.inr i) : ℕ) ≤ (γ i : ℕ)) ∧
      ((fun i ↦ e (Sum.inr i)) = γ → (fun i ↦ e (Sum.inl i)) = α))) :
    truncNuMonomial R σ p (fun s ↦ (e s : ℕ)) (Pi.single γ 1) α = 0 := by
  rw [truncNuMonomial_apply]
  split_ifs with ha hb
  · rw [Pi.single_apply]
    split_ifs with hγ
    · exfalso; apply h
      have hval : ∀ i : σ, (α i : ℕ) - (e (Sum.inl i) : ℕ) + (e (Sum.inr i) : ℕ) = (γ i : ℕ) :=
        fun i ↦ congrArg (fun f : σ → Fin p ↦ (f i : ℕ)) hγ
      refine ⟨fun i ↦ ?_, fun hbg ↦ funext fun i ↦ Fin.ext ?_⟩
      · have := hval i; omega
      · have hbi : (e (Sum.inr i) : ℕ) = (γ i : ℕ) :=
          congrArg (fun f : σ → Fin p ↦ (f i : ℕ)) hbg
        have := hval i; have := ha i; omega
    · simp
  · rfl
  · rfl

private lemma truncNuMonomial_single_self (α γ : σ → Fin p) :
    truncNuMonomial R σ p (fun s ↦ ((Sum.elim α γ s : Fin p) : ℕ)) (Pi.single γ 1) α =
      ∏ i : σ, (((γ i : ℕ).factorial : ℕ) : MvPolynomial (σ ⊕ σ) R) := by
  rw [truncNuMonomial_apply]; simp [(γ _).isLt, Nat.descFactorial_self]

/-- Over any commutative ring `R` of prime characteristic `p`, the restricted truncated monomials
`truncNuMonomial R σ p (fun s ↦ (e s : ℕ))` (`e : (σ ⊕ σ) → Fin p`) are linearly independent over
`MvPolynomial (σ ⊕ σ) R`. -/
theorem linearIndependent_truncNuMonomial [Fact p.Prime] [CharP R p] :
    LinearIndependent (MvPolynomial (σ ⊕ σ) R)
      (fun e : (σ ⊕ σ) → Fin p ↦ truncNuMonomial R σ p (fun s ↦ (e s : ℕ))) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra! hne; obtain ⟨e₀, he₀⟩ := hne
  let S_ne := Finset.univ.filter (fun e : (σ ⊕ σ) → Fin p ↦ c e ≠ 0)
  obtain ⟨e₁, he₁_mem, he₁_min⟩ := S_ne.exists_min_image (fun e ↦ ∑ i : σ, (e (Sum.inr i) : ℕ))
    ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₀⟩⟩
  have hce₁ : c e₁ ≠ 0 := (Finset.mem_filter.mp he₁_mem).2
  let a₁ : σ → Fin p := fun i ↦ e₁ (Sum.inl i); let b₁ : σ → Fin p := fun i ↦ e₁ (Sum.inr i)
  have heval : (∑ e : (σ ⊕ σ) → Fin p,
      c e • truncNuMonomial R σ p (fun s ↦ (e s : ℕ))) (Pi.single b₁ 1) a₁ = 0 := by
    rw [hc, LinearMap.zero_apply, Pi.zero_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at heval
  rw [Finset.sum_eq_single e₁] at heval
  · have hdiag : truncNuMonomial R σ p (fun s ↦ (e₁ s : ℕ)) (Pi.single b₁ 1) a₁ =
        ∏ i : σ, (((b₁ i : ℕ).factorial : ℕ) : MvPolynomial (σ ⊕ σ) R) := by
      have he₁_eq : (fun s ↦ (e₁ s : ℕ)) = (fun s ↦ ((Sum.elim a₁ b₁ s : Fin p) : ℕ)) :=
        funext fun s ↦ Sum.casesOn s (fun _ ↦ rfl) (fun _ ↦ rfl)
      rw [he₁_eq, truncNuMonomial_single_self]
    rw [hdiag] at heval
    exact hce₁ ((isUnit_prod_factorial_mvPoly R σ p b₁).mul_left_eq_zero.mp heval)
  · intro e _ hee₁
    by_cases hce : c e = 0
    · simp [hce]
    · rw [truncNuMonomial_single_eq_zero_of_not_le R σ p e b₁ a₁]
      · simp
      · rintro ⟨hle, himp⟩
        have hmin : ∑ i : σ, (b₁ i : ℕ) ≤ ∑ i : σ, (e (Sum.inr i) : ℕ) :=
          he₁_min e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce⟩)
        have hsum_eq : ∑ i : σ, (e (Sum.inr i) : ℕ) = ∑ i : σ, (b₁ i : ℕ) :=
          le_antisymm (Finset.sum_le_sum fun i _ ↦ hle i) hmin
        have hbeq : (fun i ↦ e (Sum.inr i)) = b₁ := funext fun i ↦
          Fin.ext ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).mp hsum_eq i (Finset.mem_univ i))
        have haeq := himp hbeq
        apply hee₁; funext s; rcases s with i | i
        · exact congrFun haeq i
        · exact congrFun hbeq i
  · intro h; exact absurd (Finset.mem_univ e₁) h

private noncomputable def elemEnd (α γ : σ → Fin p) :
    Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R) where
  toFun v := Pi.single α (v γ)
  map_add' u v := by simp [Pi.single_add]
  map_smul' c v := by ext β; simp [Pi.single_apply]

private lemma end_eq_sum_elemEnd
    (F : Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)) :
    F = ∑ α : σ → Fin p, ∑ γ : σ → Fin p, F (Pi.single γ 1) α • elemEnd R σ p α γ := by
  refine LinearMap.ext fun v ↦ funext fun β ↦ ?_
  have hv : ∑ γ : σ → Fin p, v γ • Pi.single γ (1 : MvPolynomial (σ ⊕ σ) R) = v := by
    ext δ; simp [Pi.single_apply]
  have hrhs : (∑ α : σ → Fin p, ∑ γ : σ → Fin p,
      F (Pi.single γ 1) α • elemEnd R σ p α γ) v β =
      ∑ γ : σ → Fin p, v γ * F (Pi.single γ 1) β := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
      elemEnd, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    rw [Finset.sum_eq_single β]
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [Pi.single_eq_same, mul_comm]
    · intro α _ hαβ
      exact Finset.sum_eq_zero fun γ _ ↦ by rw [Pi.single_eq_of_ne hαβ.symm, mul_zero]
    · simp
  rw [hrhs]; conv_lhs => rw [← hv, map_sum]
  simp [Finset.sum_apply, smul_eq_mul]

/-- Over any commutative ring `R` of prime characteristic `p`, the restricted truncated monomials
span `Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)` over
`MvPolynomial (σ ⊕ σ) R`. -/
theorem span_range_truncNuMonomial_eq_top [Fact p.Prime] [CharP R p] :
    Submodule.span (MvPolynomial (σ ⊕ σ) R)
      (Set.range fun e : (σ ⊕ σ) → Fin p ↦ truncNuMonomial R σ p (fun s ↦ (e s : ℕ))) = ⊤ := by
  let W := Submodule.span (MvPolynomial (σ ⊕ σ) R)
    (Set.range fun e : (σ ⊕ σ) → Fin p ↦ truncNuMonomial R σ p (fun s ↦ (e s : ℕ)))
  suffices hE : ∀ k : ℕ, ∀ α b : σ → Fin p,
      ∑ i : σ, (p - 1 - (b i : ℕ)) = k → elemEnd R σ p α b ∈ W by
    rw [eq_top_iff]; intro F _; rw [end_eq_sum_elemEnd R σ p F]
    exact Submodule.sum_mem W fun α _ ↦ Submodule.sum_mem W fun γ _ ↦ W.smul_mem _ (hE _ α γ rfl)
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro α b hk
    let M_ab := truncNuMonomial R σ p (fun s ↦ ((Sum.elim α b s : Fin p) : ℕ))
    let R_ab := ∑ α' : σ → Fin p, ∑ γ : (Finset.univ.erase b),
      M_ab (Pi.single γ.1 1) α' • elemEnd R σ p α' γ.1
    have hM_mem : M_ab ∈ W := Submodule.subset_span ⟨Sum.elim α b, rfl⟩
    have hM_decomp : M_ab =
        (∏ i : σ, (((b i : ℕ).factorial : ℕ) : MvPolynomial (σ ⊕ σ) R)) • elemEnd R σ p α b +
        R_ab := by
      change M_ab = _ + ∑ α' : σ → Fin p, ∑ γ : (Finset.univ.erase b),
        M_ab (Pi.single γ.1 1) α' • elemEnd R σ p α' γ.1
      conv_lhs => rw [end_eq_sum_elemEnd R σ p M_ab]
      have hsplit : ∀ α' : σ → Fin p,
          (∑ γ : σ → Fin p, M_ab (Pi.single γ 1) α' • elemEnd R σ p α' γ) =
            M_ab (Pi.single b 1) α' • elemEnd R σ p α' b +
            ∑ γ : (Finset.univ.erase b), M_ab (Pi.single γ.1 1) α' • elemEnd R σ p α' γ.1 := by
        intro α'
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b), Finset.univ_eq_attach,
          ← Finset.sum_attach]
      simp_rw [hsplit, Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_eq_single α]
      · exact congrArg (· • elemEnd R σ p α b) (truncNuMonomial_single_self R σ p α b)
      · intro α' _ hα'
        rw [truncNuMonomial_single_eq_zero_of_not_le R σ p (Sum.elim α b) b α'
          (fun h ↦ hα' (h.2 rfl).symm), zero_smul]
      · intro h; exact absurd (Finset.mem_univ α) h
    have hrest_mem : R_ab ∈ W := by
      refine Submodule.sum_mem W fun α' _ ↦ Submodule.sum_mem W fun γ _ ↦ ?_
      have hγb : γ.1 ≠ b := (Finset.mem_erase.mp γ.2).1
      by_cases hle : ∀ i : σ, (b i : ℕ) ≤ (γ.1 i : ℕ)
      · obtain ⟨i₀, hi₀⟩ : ∃ i : σ, (b i : ℕ) < (γ.1 i : ℕ) := by
          by_contra! hall; exact hγb (funext fun i ↦ Fin.ext (le_antisymm (hall i) (hle i)))
        have hlt_k : ∑ i : σ, (p - 1 - (γ.1 i : ℕ)) < k := by
          rw [← hk]; refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
          · have := hle i; omega
          · have := (γ.1 i₀).isLt; omega
        exact W.smul_mem _ (ih _ hlt_k α' γ.1 rfl)
      · rw [truncNuMonomial_single_eq_zero_of_not_le R σ p (Sum.elim α b) γ.1 α'
          (fun h ↦ hle h.1), zero_smul]; exact W.zero_mem
    have hu_mem : (∏ i : σ, (((b i : ℕ).factorial : ℕ) : MvPolynomial (σ ⊕ σ) R)) •
        elemEnd R σ p α b ∈ W := by
      rw [eq_sub_of_add_eq hM_decomp.symm]; exact W.sub_mem hM_mem hrest_mem
    obtain ⟨u, hu⟩ := isUnit_prod_factorial_mvPoly R σ p b
    rw [← hu] at hu_mem
    simpa [← mul_smul] using W.smul_mem (↑u⁻¹ : MvPolynomial (σ ⊕ σ) R) hu_mem

/-- **Truncated monomial basis**: over any commutative ring `R` of prime characteristic `p`, the
restricted monomials `truncNuMonomial R σ p (fun s ↦ (e s : ℕ))` (`e : (σ ⊕ σ) → Fin p`) form an
`MvPolynomial (σ ⊕ σ) R`-basis of
`Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)`. -/
noncomputable def truncNuBasis [Fact p.Prime] [CharP R p] :
    Module.Basis ((σ ⊕ σ) → Fin p) (MvPolynomial (σ ⊕ σ) R)
      (Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)) :=
  Module.Basis.mk (linearIndependent_truncNuMonomial R σ p)
    (span_range_truncNuMonomial_eq_top R σ p).ge

/-- Definitional equality for `WeylAlgebra.truncNuBasis`. -/
theorem truncNuBasis_def [Fact p.Prime] [CharP R p] : truncNuBasis R σ p =
    Module.Basis.mk (linearIndependent_truncNuMonomial R σ p)
      (span_range_truncNuMonomial_eq_top R σ p).ge := rfl

variable {σ} in @[simp, grind =]
theorem truncNuBasis_apply [Fact p.Prime] [CharP R p] (e : (σ ⊕ σ) → Fin p) :
    truncNuBasis R σ p e = truncNuMonomial R σ p (fun s ↦ (e s : ℕ)) := Module.Basis.mk_apply _ _ e

end TruncNuBasisRing

section AzumayaSplit
variable (R σ : Type*) (p : ℕ) [CommRing R]

/-- Coordinatewise partial differentiation $\partial / \partial y_s$ on
`(σ → Fin p) → MvPolynomial (σ ⊕ σ) R` as an `R`-linear endomorphism. -/
noncomputable def truncCoordDeriv (s : σ ⊕ σ) :
    Module.End R ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R) where
  toFun v β := MvPolynomial.pderiv s (v β)
  map_add' u v := by ext β; simp
  map_smul' r v := by ext β; simp

/-- Definitional formula for `WeylAlgebra.truncCoordDeriv`. -/
theorem truncCoordDeriv_def (s : σ ⊕ σ) (v : (σ → Fin p) → MvPolynomial (σ ⊕ σ) R) (β : σ → Fin p) :
    truncCoordDeriv R σ p s v β = MvPolynomial.pderiv s (v β) := rfl

variable {σ} in @[simp, grind =]
theorem truncCoordDeriv_apply (s : σ ⊕ σ) (v : (σ → Fin p) → MvPolynomial (σ ⊕ σ) R)
    (β : σ → Fin p) : truncCoordDeriv R σ p s v β = MvPolynomial.pderiv s (v β) := rfl

variable [DecidableEq σ]

/-- The **polynomial Azumaya splitting homomorphism**
`WeylAlgebra R σ →ₐ[R] Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)`
sending `gen R s ↦ truncNu R σ p s + algebraMap _ _ (MvPolynomial.X s)`. -/
noncomputable def azumayaSplitAlgHom [Fact p.Prime] [CharP R p] :
    WeylAlgebra R σ →ₐ[R]
      Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R) :=
  algHomOfGen R
    (fun s ↦ truncNu R σ p s + algebraMap (MvPolynomial (σ ⊕ σ) R) _ (MvPolynomial.X s))
    (fun i j ↦ by
      have h := lie_truncNu_truncNu R p i j
      rw [Ring.lie_def] at h ⊢
      rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
        (Algebra.commute_algebraMap_left (MvPolynomial.X i) (truncNu R σ p j)).eq,
        (Algebra.commute_algebraMap_left (MvPolynomial.X j) (truncNu R σ p i)).eq,
        ← map_mul, ← map_mul, mul_comm (MvPolynomial.X i), ← h]
      abel)

/-- Definitional characterization of `azumayaSplitAlgHom` on `gen R s`. -/
@[simp, grind =] theorem azumayaSplitAlgHom_gen [Fact p.Prime] [CharP R p] (s : σ ⊕ σ) :
    azumayaSplitAlgHom R σ p (gen R s) =
      truncNu R σ p s + algebraMap (MvPolynomial (σ ⊕ σ) R) _ (MvPolynomial.X s) :=
  algHomOfGen_gen R _ _ s

variable {σ} in @[simp, grind =]
theorem azumayaSplitAlgHom_X [Fact p.Prime] [CharP R p] (i : σ) :
    azumayaSplitAlgHom R σ p (X R i) =
      truncNuX R σ p i + algebraMap (MvPolynomial (σ ⊕ σ) R) _ (MvPolynomial.X (Sum.inl i)) :=
  algHomOfGen_X R _ _ i

variable {σ} in @[simp, grind =]
theorem azumayaSplitAlgHom_D [Fact p.Prime] [CharP R p] (i : σ) :
    azumayaSplitAlgHom R σ p (D R i) =
      truncNuD R σ p i + algebraMap (MvPolynomial (σ ⊕ σ) R) _ (MvPolynomial.X (Sum.inr i)) :=
  algHomOfGen_D R _ _ i

variable {σ} in
/-- On `p`-th powers of generators, `azumayaSplitAlgHom` sends `gen R s ^ p` to
`algebraMap _ _ (MvPolynomial.X s ^ p)`. -/
@[grind =] theorem azumayaSplitAlgHom_gen_pow_char [Fact p.Prime] [CharP R p] (s : σ ⊕ σ) :
    azumayaSplitAlgHom R σ p (gen R s ^ p) =
      algebraMap (MvPolynomial (σ ⊕ σ) R) _ (MvPolynomial.X s ^ p) := by
  have hp : p.Prime := Fact.out
  have : CharP (Module.End (MvPolynomial (σ ⊕ σ) R)
      ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)) p :=
    ⟨fun n ↦ by
      rw [← map_natCast (algebraMap R _), ← CharP.cast_eq_zero_iff R p n]
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
      have hv := congrFun (LinearMap.congr_fun h (fun _ ↦ 1)) (fun _ ↦ ⟨0, hp.pos⟩)
      simpa [Module.algebraMap_end_apply, Algebra.smul_def] using
        congrArg (MvPolynomial.lcoeff R 0) hv⟩
  rw [map_pow, azumayaSplitAlgHom_gen,
    add_pow_char_of_commute _ (Algebra.commute_algebraMap_right _ _),
    truncNu_pow_char_eq_zero, zero_add, map_pow]

/-- The symplectic centralizer operator $L_s = \partial / \partial y_s + \widehat{\nu}_s$ in
`Module.End R ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)`. -/
noncomputable def truncCentralizerOp (s : σ ⊕ σ) :
    Module.End R ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R) :=
  truncCoordDeriv R σ p s + (truncNuHat R σ p s).restrictScalars R

/-- Definitional equality for `WeylAlgebra.truncCentralizerOp`. -/
theorem truncCentralizerOp_def (s : σ ⊕ σ) : truncCentralizerOp R σ p s =
    truncCoordDeriv R σ p s + (truncNuHat R σ p s).restrictScalars R := rfl

private lemma truncCoordDeriv_truncNu_apply (s t : σ ⊕ σ)
    (v : (σ → Fin p) → MvPolynomial (σ ⊕ σ) R) :
    truncCoordDeriv R σ p s (truncNu R σ p t v) =
      truncNu R σ p t (truncCoordDeriv R σ p s v) := by
  funext β; rcases t with i | i
  · simp only [truncCoordDeriv_apply, truncNu_inl, truncNuX_apply]
    by_cases h0 : (β i : ℕ) = 0 <;> simp [h0]
  · simp only [truncCoordDeriv_apply, truncNu_inr, truncNuD_apply]
    by_cases h1 : (β i : ℕ) + 1 < p
    · simp only [h1, ↓reduceDIte, Derivation.leibniz, smul_eq_mul]
      have h0 : MvPolynomial.pderiv s ((((β i : ℕ) + 1 : ℕ) : MvPolynomial (σ ⊕ σ) R)) = 0 := by
        rw [← map_natCast (algebraMap R (MvPolynomial (σ ⊕ σ) R)), Derivation.map_algebraMap]
      rw [h0, mul_zero, add_zero]
    · simp [h1]

private lemma truncCoordDeriv_truncNuHat_apply (s t : σ ⊕ σ)
    (v : (σ → Fin p) → MvPolynomial (σ ⊕ σ) R) :
    truncCoordDeriv R σ p s (truncNuHat R σ p t v) =
      truncNuHat R σ p t (truncCoordDeriv R σ p s v) := by
  rcases t with i | i
  · simp only [truncNuHat_inl, LinearMap.neg_apply, map_neg]
    exact congrArg Neg.neg (truncCoordDeriv_truncNu_apply R σ p s (Sum.inr i) v)
  · exact truncCoordDeriv_truncNu_apply R σ p s (Sum.inl i) v

/-- Every `truncCentralizerOp R σ p s` commutes with the image of `azumayaSplitAlgHom R σ p` inside
`Module.End R ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)`. -/
theorem commute_truncCentralizerOp_azumayaSplitAlgHom [Fact p.Prime] [CharP R p]
    (s : σ ⊕ σ) (w : WeylAlgebra R σ) :
    Commute (truncCentralizerOp R σ p s) ((azumayaSplitAlgHom R σ p w).restrictScalars R) := by
  suffices h : ∀ (u : WeylAlgebra R σ) (v : (σ → Fin p) → MvPolynomial (σ ⊕ σ) R),
      truncCentralizerOp R σ p s (azumayaSplitAlgHom R σ p u v) =
        azumayaSplitAlgHom R σ p u (truncCentralizerOp R σ p s v) from
    LinearMap.ext fun v ↦ h w v
  have hgen : ∀ (t : σ ⊕ σ) (v : (σ → Fin p) → MvPolynomial (σ ⊕ σ) R),
      truncCentralizerOp R σ p s (azumayaSplitAlgHom R σ p (gen R t) v) =
        azumayaSplitAlgHom R σ p (gen R t) (truncCentralizerOp R σ p s v) := by
    intro t v; funext β
    have hlie := congrFun (LinearMap.congr_fun (lie_truncNuHat_truncNu R p s t) v) β
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply] at hlie
    have hdnu := congrFun (truncCoordDeriv_truncNu_apply R σ p s t v) β
    simp only [truncCentralizerOp_def, azumayaSplitAlgHom_gen, LinearMap.add_apply,
      LinearMap.restrictScalars_apply, map_add, Module.algebraMap_end_apply, map_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdnu]
    simp only [truncCoordDeriv_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
      MvPolynomial.pderiv_X, Pi.single_apply]
    rw [sub_eq_iff_eq_add.mp hlie]
    rcases eq_or_ne s t with rfl | hst
    · simp only [↓reduceIte, LinearMap.neg_apply, one_apply_eq_self, Pi.neg_apply]; ring
    · simp only [hst, hst.symm, ↓reduceIte, LinearMap.zero_apply, Pi.zero_apply]; ring
  intro u; induction u using induction_on with
  | halg r => intro v; rw [AlgHom.commutes]; simp [Module.algebraMap_end_apply]
  | hX i => exact hgen (Sum.inl i)
  | hD i => exact hgen (Sum.inr i)
  | hadd a b ha hb => intro v; simp only [map_add, LinearMap.add_apply, ha v, hb v]
  | hmul a b ha hb => intro v; simp only [map_mul, mul_apply_eq_comp, hb v, ha]

variable {σ} in
/-- Symplectic commutator relation `[truncCentralizerOp R σ p s, truncCentralizerOp R σ p t] =
algebraMap R _ (symplecticScalar R s t)`. -/
@[simp, grind =] theorem lie_truncCentralizerOp_truncCentralizerOp [Fact p.Prime] [CharP R p]
    (s t : σ ⊕ σ) :
    ⁅truncCentralizerOp R σ p s, truncCentralizerOp R σ p t⁆ =
      algebraMap R (Module.End R ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R))
        (symplecticScalar R s t) := by
  refine LinearMap.ext fun v ↦ funext fun β ↦ ?_
  have hlie := congrFun (LinearMap.congr_fun (lie_truncNuHat_truncNuHat R p s t) v) β
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply] at hlie
  simp only [Ring.lie_def, truncCentralizerOp_def, LinearMap.sub_apply, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.restrictScalars_apply, map_add,
    truncCoordDeriv_truncNuHat_apply, Pi.sub_apply, Pi.add_apply, Module.algebraMap_end_apply]
  have hdd : truncCoordDeriv R σ p s (truncCoordDeriv R σ p t v) β =
      truncCoordDeriv R σ p t (truncCoordDeriv R σ p s v) β := MvPolynomial.pderiv_comm s t (v β)
  rw [hdd, sub_eq_iff_eq_add.mp hlie]; simp only [Module.algebraMap_end_apply]; abel_nf

end AzumayaSplit

section AzumayaSplitBasis
variable (R σ : Type*) (p : ℕ) [CommRing R] [Fintype σ] [DecidableEq σ]

/-- Image of the restricted PBW monomial `(e ∘ Sum.inl, e ∘ Sum.inr)` (`e : (σ ⊕ σ) → Fin p`)
under `azumayaSplitAlgHom R σ p`. -/
noncomputable def azumayaSplitMonomial [Fact p.Prime] [CharP R p] (e : (σ ⊕ σ) → Fin p) :
    Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R) :=
  azumayaSplitAlgHom R σ p
    (universalPbwBasis R σ
      (Finsupp.equivFunOnFinite.symm (fun i ↦ (e (Sum.inl i) : ℕ)),
       Finsupp.equivFunOnFinite.symm (fun i ↦ (e (Sum.inr i) : ℕ))))

/-- Definitional equality for `WeylAlgebra.azumayaSplitMonomial`. -/
theorem azumayaSplitMonomial_def [Fact p.Prime] [CharP R p] (e : (σ ⊕ σ) → Fin p) :
    azumayaSplitMonomial R σ p e = azumayaSplitAlgHom R σ p (universalPbwBasis R σ
      (Finsupp.equivFunOnFinite.symm (fun i ↦ (e (Sum.inl i) : ℕ)),
       Finsupp.equivFunOnFinite.symm (fun i ↦ (e (Sum.inr i) : ℕ)))) := rfl

omit [DecidableEq σ] in
private lemma map_XMonomial_eq_noncommProd {A : Type*} [Ring A] [Algebra R A]
    (f : WeylAlgebra R σ →ₐ[R] A) (a : σ → ℕ)
    (hc : ((Finset.univ : Finset σ) : Set σ).Pairwise
      (Function.onFun Commute fun i ↦ f (X R i) ^ a i)) :
    f (XMonomial R (Finsupp.equivFunOnFinite.symm a)) =
      Finset.univ.noncommProd (fun i ↦ f (X R i) ^ a i) hc := by
  classical
  have hsum : Finsupp.equivFunOnFinite.symm a = ∑ i : σ, Finsupp.single i (a i) := by
    ext j; simp [Finsupp.single_apply]
  rw [hsum]
  suffices ∀ (s : Finset σ)
      (hcs : (s : Set σ).Pairwise (Function.onFun Commute fun i ↦ f (X R i) ^ a i)),
      f (XMonomial R (∑ i ∈ s, Finsupp.single i (a i))) =
        s.noncommProd (fun i ↦ f (X R i) ^ a i) hcs from this Finset.univ hc
  intro s; induction s using Finset.cons_induction with
  | empty => intro _; simp
  | cons i s hi ih =>
    intro hcs; rw [Finset.sum_cons, XMonomial_add, map_mul, XMonomial_single, map_pow,
      Finset.noncommProd_cons, ih]

omit [DecidableEq σ] in
private lemma map_DMonomial_eq_noncommProd {A : Type*} [Ring A] [Algebra R A]
    (f : WeylAlgebra R σ →ₐ[R] A) (b : σ → ℕ)
    (hc : ((Finset.univ : Finset σ) : Set σ).Pairwise
      (Function.onFun Commute fun i ↦ f (D R i) ^ b i)) :
    f (DMonomial R (Finsupp.equivFunOnFinite.symm b)) =
      Finset.univ.noncommProd (fun i ↦ f (D R i) ^ b i) hc := by
  classical
  have hsum : Finsupp.equivFunOnFinite.symm b = ∑ i : σ, Finsupp.single i (b i) := by
    ext j; simp [Finsupp.single_apply]
  rw [hsum]
  suffices ∀ (s : Finset σ)
      (hcs : (s : Set σ).Pairwise (Function.onFun Commute fun i ↦ f (D R i) ^ b i)),
      f (DMonomial R (∑ i ∈ s, Finsupp.single i (b i))) =
        s.noncommProd (fun i ↦ f (D R i) ^ b i) hcs from this Finset.univ hc
  intro s; induction s using Finset.cons_induction with
  | empty => intro _; simp
  | cons i s hi ih =>
    intro hcs; rw [Finset.sum_cons, DMonomial_add, map_mul, DMonomial_single, map_pow,
      Finset.noncommProd_cons, ih]

omit [Fintype σ] [DecidableEq σ] in
private lemma noncommProd_add_algebraMap_sub_mem_span {S A : Type*} [CommRing S] [Ring A]
    [Algebra S A] (u : σ → A) (c : σ → S) (t : Finset σ) (a : σ → Fin p)
    (hca : (t : Set σ).Pairwise
      (Function.onFun Commute fun i ↦ (u i + algebraMap S A (c i)) ^ (a i : ℕ)))
    (hcu : ∀ k : σ → ℕ, (t : Set σ).Pairwise (Function.onFun Commute fun i ↦ u i ^ k i)) :
    t.noncommProd (fun i ↦ (u i + algebraMap S A (c i)) ^ (a i : ℕ)) hca -
      t.noncommProd (fun i ↦ u i ^ (a i : ℕ)) (hcu fun i ↦ (a i : ℕ)) ∈
      Submodule.span S
        ((fun k : σ → Fin p ↦ t.noncommProd (fun i ↦ u i ^ (k i : ℕ)) (hcu fun i ↦ (k i : ℕ))) ''
          {k : σ → Fin p | ∑ i ∈ t, (k i : ℕ) < ∑ i ∈ t, (a i : ℕ)}) := by
  classical
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t hi ih =>
    rw [Finset.noncommProd_cons, Finset.noncommProd_cons]
    have hpow : (u i + algebraMap S A (c i)) ^ (a i : ℕ) =
        u i ^ (a i : ℕ) + ∑ m ∈ Finset.range (a i : ℕ),
          (((a i : ℕ).choose m : S) * c i ^ ((a i : ℕ) - m)) • u i ^ m := by
      rw [(Algebra.commute_algebraMap_right (c i) (u i)).add_pow, Finset.sum_range_succ,
        Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, add_comm]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [ ← map_pow, ← map_natCast (algebraMap S A), mul_assoc, ← map_mul,
        mul_comm (c i ^ _), ← (Algebra.commute_algebraMap_left _ (u i ^ m)).eq, Algebra.smul_def]
    let L := Submodule.span S
      ((fun k : σ → Fin p ↦ (Finset.cons i t hi).noncommProd
        (fun j ↦ u j ^ (k j : ℕ)) (hcu fun j ↦ (k j : ℕ))) ''
        {k : σ → Fin p | ∑ j ∈ Finset.cons i t hi, (k j : ℕ) <
          ∑ j ∈ Finset.cons i t hi, (a j : ℕ)})
    change _ ∈ L
    let R_t := t.noncommProd (fun j ↦ (u j + algebraMap S A (c j)) ^ (a j : ℕ))
        (hca.mono (Finset.subset_cons hi)) -
      t.noncommProd (fun j ↦ u j ^ (a j : ℕ)) ((hcu fun j ↦ (a j : ℕ)).mono (Finset.subset_cons hi))
    have hR_mem : R_t ∈ Submodule.span S
        ((fun k : σ → Fin p ↦ t.noncommProd (fun j ↦ u j ^ (k j : ℕ))
          ((hcu fun j ↦ (k j : ℕ)).mono (Finset.subset_cons hi))) ''
          {k : σ → Fin p | ∑ j ∈ t, (k j : ℕ) < ∑ j ∈ t, (a j : ℕ)}) :=
      ih (hca.mono (Finset.subset_cons hi)) (fun k ↦ (hcu k).mono (Finset.subset_cons hi))
    have hmul_mem : ∀ (m : Fin p) (k' : σ → Fin p),
        (m : ℕ) + ∑ j ∈ t, (k' j : ℕ) < (a i : ℕ) + ∑ j ∈ t, (a j : ℕ) →
        u i ^ (m : ℕ) * t.noncommProd (fun j ↦ u j ^ (k' j : ℕ))
          ((hcu fun j ↦ (k' j : ℕ)).mono (Finset.subset_cons hi)) ∈ L := by
      intro m k' hlt
      let k := Function.update k' i m
      have hk_eq : u i ^ (m : ℕ) * t.noncommProd (fun j ↦ u j ^ (k' j : ℕ))
          ((hcu fun j ↦ (k' j : ℕ)).mono (Finset.subset_cons hi)) =
          (Finset.cons i t hi).noncommProd (fun j ↦ u j ^ (k j : ℕ)) (hcu fun j ↦ (k j : ℕ)) := by
        rw [Finset.noncommProd_cons]; simp only [k, Function.update_self]
        congr 1; refine Finset.noncommProd_congr rfl (fun j hj ↦ ?_) _
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      rw [hk_eq]; refine Submodule.subset_span ⟨k, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, Finset.sum_cons, k, Function.update_self]
      have hsum_t : ∑ j ∈ t, (Function.update k' i m j : ℕ) = ∑ j ∈ t, (k' j : ℕ) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      rw [hsum_t]; exact hlt
    have h1 : u i ^ (a i : ℕ) * R_t ∈ L := by
      refine Submodule.span_induction (p := fun x _ ↦ u i ^ (a i : ℕ) * x ∈ L)
        (fun x hx ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ by rw [mul_add]; exact L.add_mem hx hy)
        (fun s x _ hx ↦ by rw [mul_smul_comm]; exact L.smul_mem s hx) hR_mem
      rcases hx with ⟨k', hk', rfl⟩
      exact hmul_mem (a i) k' (Nat.add_lt_add_left hk' _)
    let L_le := Submodule.span S
      ((fun k : σ → Fin p ↦ t.noncommProd (fun j ↦ u j ^ (k j : ℕ))
        ((hcu fun j ↦ (k j : ℕ)).mono (Finset.subset_cons hi))) ''
        {k : σ → Fin p | ∑ j ∈ t, (k j : ℕ) ≤ ∑ j ∈ t, (a j : ℕ)})
    have hlow_mem : ∀ x ∈ L_le,
        (∑ m ∈ Finset.range (a i : ℕ),
          (((a i : ℕ).choose m : S) * c i ^ ((a i : ℕ) - m)) • u i ^ m) * x ∈ L := by
      intro x hx
      refine Submodule.span_induction
        (p := fun x _ ↦ (∑ m ∈ Finset.range (a i : ℕ),
          (((a i : ℕ).choose m : S) * c i ^ ((a i : ℕ) - m)) • u i ^ m) * x ∈ L)
        (fun y hy ↦ ?_) (by simp) (fun y z _ _ hy hz ↦ by rw [mul_add]; exact L.add_mem hy hz)
        (fun s y _ hy ↦ by rw [mul_smul_comm]; exact L.smul_mem s hy) hx
      rcases hy with ⟨k', hk', rfl⟩
      rw [Finset.sum_mul]
      refine Submodule.sum_mem L fun m hm ↦ ?_
      rw [smul_mul_assoc]
      exact L.smul_mem _ (hmul_mem ⟨m, lt_trans (Finset.mem_range.mp hm) (a i).isLt⟩ k'
        (Nat.add_lt_add_of_lt_of_le (Finset.mem_range.mp hm) hk'))
    have hQt_mem : t.noncommProd (fun j ↦ (u j + algebraMap S A (c j)) ^ (a j : ℕ))
        (hca.mono (Finset.subset_cons hi)) ∈ L_le := by
      have hPa : t.noncommProd (fun j ↦ u j ^ (a j : ℕ))
          ((hcu fun j ↦ (a j : ℕ)).mono (Finset.subset_cons hi)) ∈ L_le :=
        Submodule.subset_span ⟨a, Set.mem_ofPred_eq.mpr le_rfl, rfl⟩
      have hR_le : R_t ∈ L_le := Submodule.span_mono
        (Set.image_mono fun k hk ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hk)))
        hR_mem
      simpa [R_t] using L_le.add_mem hR_le hPa
    have hsplit_prod :
        ((u i + algebraMap S A (c i)) ^ (a i : ℕ)) *
          t.noncommProd (fun j ↦ (u j + algebraMap S A (c j)) ^ (a j : ℕ))
            (hca.mono (Finset.subset_cons hi)) -
        u i ^ (a i : ℕ) * t.noncommProd (fun j ↦ u j ^ (a j : ℕ))
          ((hcu fun j ↦ (a j : ℕ)).mono (Finset.subset_cons hi)) =
        u i ^ (a i : ℕ) * R_t +
          (∑ m ∈ Finset.range (a i : ℕ),
            (((a i : ℕ).choose m : S) * c i ^ ((a i : ℕ) - m)) • u i ^ m) *
          t.noncommProd (fun j ↦ (u j + algebraMap S A (c j)) ^ (a j : ℕ))
            (hca.mono (Finset.subset_cons hi)) := by
      rw [hpow, add_mul]; simp only [R_t, mul_sub]; abel
    rw [hsplit_prod]
    exact L.add_mem h1 (hlow_mem _ hQt_mem)

/-- Unitriangularity of `azumayaSplitMonomial` over `truncNuBasis`: their difference lies in the
`MvPolynomial (σ ⊕ σ) R`-span of strictly lower-degree `truncNuBasis` elements. -/
theorem azumayaSplitMonomial_sub_truncNuBasis_mem_span [Fact p.Prime] [CharP R p]
    (e : (σ ⊕ σ) → Fin p) :
    azumayaSplitMonomial R σ p e - truncNuBasis R σ p e ∈
      Submodule.span (MvPolynomial (σ ⊕ σ) R)
        (truncNuBasis R σ p '' {f : (σ ⊕ σ) → Fin p |
          ∑ s : σ ⊕ σ, (f s : ℕ) < ∑ s : σ ⊕ σ, (e s : ℕ)}) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let S := MvPolynomial (σ ⊕ σ) R
  let a : σ → Fin p := fun i ↦ e (Sum.inl i)
  let b : σ → Fin p := fun i ↦ e (Sum.inr i)
  have hcX : ((Finset.univ : Finset σ) : Set σ).Pairwise (Function.onFun Commute fun i ↦
      azumayaSplitAlgHom R σ p (X R i) ^ (a i : ℕ)) :=
    fun i _ j _ _ ↦ Commute.pow_pow
      ((show Commute (X R i) (X R j) from X_mul_X i j).map (azumayaSplitAlgHom R σ p)) _ _
  have hcD : ((Finset.univ : Finset σ) : Set σ).Pairwise (Function.onFun Commute fun i ↦
      azumayaSplitAlgHom R σ p (D R i) ^ (b i : ℕ)) :=
    fun i _ j _ _ ↦ Commute.pow_pow
      ((show Commute (D R i) (D R j) from D_mul_D i j).map (azumayaSplitAlgHom R σ p)) _ _
  have haz : azumayaSplitMonomial R σ p e =
      Finset.univ.noncommProd
        (fun i ↦ (truncNuX R σ p i + algebraMap S _ (MvPolynomial.X (Sum.inl i))) ^ (a i : ℕ))
        (by simpa only [azumayaSplitAlgHom_X] using hcX) *
      Finset.univ.noncommProd
        (fun i ↦ (truncNuD R σ p i + algebraMap S _ (MvPolynomial.X (Sum.inr i))) ^ (b i : ℕ))
        (by simpa only [azumayaSplitAlgHom_D] using hcD) := by
    rw [azumayaSplitMonomial_def, universalPbwBasis_apply, map_mul,
      map_XMonomial_eq_noncommProd R σ (azumayaSplitAlgHom R σ p) (fun i ↦ (a i : ℕ)) hcX,
      map_DMonomial_eq_noncommProd R σ (azumayaSplitAlgHom R σ p) (fun i ↦ (b i : ℕ)) hcD]
    congr 1
    · exact Finset.noncommProd_congr rfl (fun i _ ↦ by rw [azumayaSplitAlgHom_X]) _
    · exact Finset.noncommProd_congr rfl (fun i _ ↦ by rw [azumayaSplitAlgHom_D]) _
  let QX := Finset.univ.noncommProd
    (fun i ↦ (truncNuX R σ p i + algebraMap S _ (MvPolynomial.X (Sum.inl i))) ^ (a i : ℕ))
    (by simpa only [azumayaSplitAlgHom_X] using hcX)
  let PX (k : σ → Fin p) := Finset.univ.noncommProd (fun i ↦ truncNuX R σ p i ^ (k i : ℕ))
    (truncNuX_pow_pairwise_commute R σ p Finset.univ (fun i ↦ (k i : ℕ)))
  let QD := Finset.univ.noncommProd
    (fun i ↦ (truncNuD R σ p i + algebraMap S _ (MvPolynomial.X (Sum.inr i))) ^ (b i : ℕ))
    (by simpa only [azumayaSplitAlgHom_D] using hcD)
  let PD (l : σ → Fin p) := Finset.univ.noncommProd (fun i ↦ truncNuD R σ p i ^ (l i : ℕ))
    (truncNuD_pow_pairwise_commute R σ p Finset.univ (fun i ↦ (l i : ℕ)))
  have hX_mem : QX - PX a ∈ Submodule.span S
      (PX '' {k : σ → Fin p | ∑ i : σ, (k i : ℕ) < ∑ i : σ, (a i : ℕ)}) :=
    noncommProd_add_algebraMap_sub_mem_span σ p (truncNuX R σ p)
      (fun i ↦ MvPolynomial.X (Sum.inl i)) Finset.univ a _
      (fun k ↦ truncNuX_pow_pairwise_commute R σ p Finset.univ k)
  have hD_mem : QD - PD b ∈ Submodule.span S
      (PD '' {l : σ → Fin p | ∑ i : σ, (l i : ℕ) < ∑ i : σ, (b i : ℕ)}) :=
    noncommProd_add_algebraMap_sub_mem_span σ p (truncNuD R σ p)
      (fun i ↦ MvPolynomial.X (Sum.inr i)) Finset.univ b _
      (fun l ↦ truncNuD_pow_pairwise_commute R σ p Finset.univ l)
  let L := Submodule.span S
    (truncNuBasis R σ p '' {f : (σ ⊕ σ) → Fin p |
      ∑ s : σ ⊕ σ, (f s : ℕ) < ∑ s : σ ⊕ σ, (e s : ℕ)})
  have hprod_mem : ∀ (k l : σ → Fin p),
      ∑ i : σ, (k i : ℕ) + ∑ i : σ, (l i : ℕ) < ∑ i : σ, (a i : ℕ) + ∑ i : σ, (b i : ℕ) →
      PX k * PD l ∈ L := by
    intro k l hlt
    have heq : PX k * PD l = truncNuBasis R σ p (Sum.elim k l) := by
      rw [truncNuBasis_apply, truncNuMonomial_def]; rfl
    rw [heq]; refine Submodule.subset_span ⟨Sum.elim k l, ?_, rfl⟩
    simpa only [Set.mem_ofPred_eq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hlt
  have h1 : PX a * (QD - PD b) ∈ L := by
    refine Submodule.span_induction (p := fun y _ ↦ PX a * y ∈ L)
      (fun y hy ↦ ?_) (by simp) (fun y z _ _ hy hz ↦ by rw [mul_add]; exact L.add_mem hy hz)
      (fun s y _ hy ↦ by rw [mul_smul_comm]; exact L.smul_mem s hy) hD_mem
    rcases hy with ⟨l, hl, rfl⟩
    exact hprod_mem a l (Nat.add_lt_add_left hl _)
  let LD_le := Submodule.span S
    (PD '' {l : σ → Fin p | ∑ i : σ, (l i : ℕ) ≤ ∑ i : σ, (b i : ℕ)})
  have hQD_le : QD ∈ LD_le := by
    have hPDb : PD b ∈ LD_le := Submodule.subset_span ⟨b, Set.mem_ofPred_eq.mpr le_rfl, rfl⟩
    have hD_le : QD - PD b ∈ LD_le := Submodule.span_mono
      (Set.image_mono fun l hl ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hl))) hD_mem
    simpa using LD_le.add_mem hD_le hPDb
  have h2 : (QX - PX a) * QD ∈ L := by
    refine Submodule.span_induction (p := fun x _ ↦ x * QD ∈ L)
      (fun x hx ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ by rw [add_mul]; exact L.add_mem hx hy)
      (fun s x _ hx ↦ by rw [smul_mul_assoc]; exact L.smul_mem s hx) hX_mem
    rcases hx with ⟨k, hk, rfl⟩
    refine Submodule.span_induction (p := fun y _ ↦ PX k * y ∈ L)
      (fun y hy ↦ ?_) (by simp) (fun y z _ _ hy hz ↦ by rw [mul_add]; exact L.add_mem hy hz)
      (fun s y _ hy ↦ by rw [mul_smul_comm]; exact L.smul_mem s hy) hQD_le
    rcases hy with ⟨l, hl, rfl⟩
    exact hprod_mem k l (Nat.add_lt_add_of_lt_of_le hk hl)
  have hdecomp : azumayaSplitMonomial R σ p e - truncNuBasis R σ p e =
      PX a * (QD - PD b) + (QX - PX a) * QD := by
    rw [haz, truncNuBasis_apply, truncNuMonomial_def]
    change QX * QD - PX a * PD b = PX a * (QD - PD b) + (QX - PX a) * QD; noncomm_ring
  rw [hdecomp]; exact L.add_mem h1 h2

private lemma repr_truncNuBasis_eq_zero_of_mem_lower_span [Fact p.Prime] [CharP R p]
    {d : ℕ} {u : Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)}
    (hu : u ∈ Submodule.span (MvPolynomial (σ ⊕ σ) R)
      (truncNuBasis R σ p '' {f : (σ ⊕ σ) → Fin p | ∑ s : σ ⊕ σ, (f s : ℕ) < d}))
    {e₀ : (σ ⊕ σ) → Fin p} (hle : d ≤ ∑ s : σ ⊕ σ, (e₀ s : ℕ)) :
    (truncNuBasis R σ p).repr u e₀ = 0 := by
  refine Submodule.span_induction (p := fun x _ ↦ (truncNuBasis R σ p).repr x e₀ = 0)
    (fun x hx ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
    (fun s x _ hx ↦ by simp [hx]) hu
  rcases hx with ⟨f, hf, rfl⟩
  have hne : f ≠ e₀ := fun h ↦ (lt_of_lt_of_le hf hle).ne (h ▸ rfl)
  rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]

/-- Over any commutative ring `R` of prime characteristic `p`, `azumayaSplitMonomial R σ p` is
linearly independent over `MvPolynomial (σ ⊕ σ) R`. -/
theorem linearIndependent_azumayaSplitMonomial [Fact p.Prime] [CharP R p] :
    LinearIndependent (MvPolynomial (σ ⊕ σ) R) (azumayaSplitMonomial R σ p) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra! hne
  obtain ⟨e', he'⟩ := hne
  let S_ne := Finset.univ.filter (fun e : (σ ⊕ σ) → Fin p ↦ c e ≠ 0)
  obtain ⟨e₀, he₀_mem, he₀_max⟩ := S_ne.exists_max_image (fun e ↦ ∑ s : σ ⊕ σ, (e s : ℕ))
    ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩⟩
  have hce₀ : c e₀ ≠ 0 := (Finset.mem_filter.mp he₀_mem).2
  let eval_e₀ : (((σ ⊕ σ) → Fin p) →₀ MvPolynomial (σ ⊕ σ) R) →ₗ[MvPolynomial (σ ⊕ σ) R]
      MvPolynomial (σ ⊕ σ) R := Finsupp.lapply e₀
  have heval : eval_e₀ ((truncNuBasis R σ p).repr
      (∑ e : (σ ⊕ σ) → Fin p, c e • azumayaSplitMonomial R σ p e)) = 0 := by
    rw [hc, map_zero, map_zero]
  rw [map_sum, map_sum, Finset.sum_eq_single e₀] at heval
  · simp only [eval_e₀, map_smul, Finsupp.lapply_apply, smul_eq_mul] at heval
    have h1 : (truncNuBasis R σ p).repr (azumayaSplitMonomial R σ p e₀) e₀ = 1 := by
      have hsub := repr_truncNuBasis_eq_zero_of_mem_lower_span R σ p
        (azumayaSplitMonomial_sub_truncNuBasis_mem_span R σ p e₀) le_rfl
      rwa [map_sub, Finsupp.sub_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        sub_eq_zero] at hsub
    rw [h1, mul_one] at heval; exact hce₀ heval
  · intro e _ hee₀
    simp only [eval_e₀, map_smul, Finsupp.lapply_apply, smul_eq_mul]
    by_cases hce : c e = 0
    · simp [hce]
    · have hsub := repr_truncNuBasis_eq_zero_of_mem_lower_span R σ p
        (azumayaSplitMonomial_sub_truncNuBasis_mem_span R σ p e)
        (he₀_max e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce⟩))
      rw [map_sub, Finsupp.sub_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hee₀.symm, sub_zero] at hsub
      rw [hsub, mul_zero]
  · intro h; exact absurd (Finset.mem_univ e₀) h

/-- Over any commutative ring `R` of prime characteristic `p`, `azumayaSplitMonomial R σ p` spans
`Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)` over
`MvPolynomial (σ ⊕ σ) R`. -/
theorem span_range_azumayaSplitMonomial_eq_top [Fact p.Prime] [CharP R p] :
    Submodule.span (MvPolynomial (σ ⊕ σ) R) (Set.range (azumayaSplitMonomial R σ p)) = ⊤ := by
  let W := Submodule.span (MvPolynomial (σ ⊕ σ) R) (Set.range (azumayaSplitMonomial R σ p))
  suffices hall : ∀ d : ℕ, ∀ e : (σ ⊕ σ) → Fin p,
      ∑ s : σ ⊕ σ, (e s : ℕ) = d → truncNuBasis R σ p e ∈ W by
    rw [eq_top_iff, ← (truncNuBasis R σ p).span_eq, Submodule.span_le]
    rintro _ ⟨e, rfl⟩; exact hall _ e rfl
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro e hd
    have hlow : Submodule.span (MvPolynomial (σ ⊕ σ) R)
        (truncNuBasis R σ p '' {f : (σ ⊕ σ) → Fin p |
          ∑ s : σ ⊕ σ, (f s : ℕ) < ∑ s : σ ⊕ σ, (e s : ℕ)}) ≤ W := by
      rw [Submodule.span_le]; rintro _ ⟨f, hf, rfl⟩; rw [hd] at hf; exact ih _ hf f rfl
    simpa using W.sub_mem (Submodule.subset_span ⟨e, rfl⟩)
      (hlow (azumayaSplitMonomial_sub_truncNuBasis_mem_span R σ p e))

/-- **Azumaya splitting basis**: over any commutative ring `R` of prime characteristic `p`, the
images of the restricted PBW monomials under `azumayaSplitAlgHom R σ p` form an
`MvPolynomial (σ ⊕ σ) R`-basis of
`Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)`. -/
noncomputable def azumayaSplitBasis [Fact p.Prime] [CharP R p] :
    Module.Basis ((σ ⊕ σ) → Fin p) (MvPolynomial (σ ⊕ σ) R)
      (Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)) :=
  Module.Basis.mk (linearIndependent_azumayaSplitMonomial R σ p)
    (span_range_azumayaSplitMonomial_eq_top R σ p).ge

/-- Definitional equality for `WeylAlgebra.azumayaSplitBasis`. -/
theorem azumayaSplitBasis_def [Fact p.Prime] [CharP R p] : azumayaSplitBasis R σ p =
    Module.Basis.mk (linearIndependent_azumayaSplitMonomial R σ p)
      (span_range_azumayaSplitMonomial_eq_top R σ p).ge := rfl

variable {σ} in @[simp, grind =]
theorem azumayaSplitBasis_apply [Fact p.Prime] [CharP R p] (e : (σ ⊕ σ) → Fin p) :
    azumayaSplitBasis R σ p e = azumayaSplitMonomial R σ p e := Module.Basis.mk_apply _ _ e

omit [Fintype σ] [DecidableEq σ] in
private noncomputable def zPowCenterHom [CharP R p] :
    MvPolynomial (σ ⊕ σ) R →ₐ[R] Subalgebra.center R (WeylAlgebra R σ) :=
  MvPolynomial.aeval fun s ↦
    ⟨gen R s ^ p, Sum.casesOn s (X_pow_char_mem_center R p) (D_pow_char_mem_center R p)⟩

omit [Fintype σ] [DecidableEq σ] in
private lemma universalPbwBasis_eq_zPowCenterHom_mul [CharP R p] (α β : σ →₀ ℕ) :
    universalPbwBasis R σ (α, β) = (zPowCenterHom R σ p (MvPolynomial.monomial
      ((α.mapRange (· / p) (Nat.zero_div p)).mapDomain Sum.inl +
        (β.mapRange (· / p) (Nat.zero_div p)).mapDomain Sum.inr) 1) : WeylAlgebra R σ) *
      universalPbwBasis R σ
        (α.mapRange (· % p) (Nat.zero_mod p), β.mapRange (· % p) (Nat.zero_mod p)) := by
  have hX : ∀ q : σ →₀ ℕ, XMonomial R (p • q) =
      (zPowCenterHom R σ p (MvPolynomial.monomial (q.mapDomain Sum.inl) 1) : WeylAlgebra R σ) := by
    intro q; refine Finsupp.induction_linear q (by simp) (fun q₁ q₂ h₁ h₂ ↦ ?_) (fun i d ↦ ?_)
    · rw [smul_add, XMonomial_add, Finsupp.mapDomain_add, ← mul_one (1 : R),
        ← MvPolynomial.monomial_mul_monomial, map_mul, Subalgebra.coe_mul, h₁, h₂]
    · rw [Finsupp.smul_single, smul_eq_mul, XMonomial_single, pow_mul, Finsupp.mapDomain_single,
        ← MvPolynomial.X_pow_eq_monomial, map_pow, Subalgebra.coe_pow]; simp [zPowCenterHom]
  have hD : ∀ q : σ →₀ ℕ, DMonomial R (p • q) =
      (zPowCenterHom R σ p (MvPolynomial.monomial (q.mapDomain Sum.inr) 1) : WeylAlgebra R σ) := by
    intro q; refine Finsupp.induction_linear q (by simp) (fun q₁ q₂ h₁ h₂ ↦ ?_) (fun i d ↦ ?_)
    · rw [smul_add, DMonomial_add, Finsupp.mapDomain_add, ← mul_one (1 : R),
        ← MvPolynomial.monomial_mul_monomial, map_mul, Subalgebra.coe_mul, h₁, h₂]
    · rw [Finsupp.smul_single, smul_eq_mul, DMonomial_single, pow_mul, Finsupp.mapDomain_single,
        ← MvPolynomial.X_pow_eq_monomial, map_pow, Subalgebra.coe_pow]; simp [zPowCenterHom]
  let qα := α.mapRange (· / p) (Nat.zero_div p); let qβ := β.mapRange (· / p) (Nat.zero_div p)
  let rα := α.mapRange (· % p) (Nat.zero_mod p); let rβ := β.mapRange (· % p) (Nat.zero_mod p)
  have hα : α = p • qα + rα := by ext i; simp [qα, rα, Nat.div_add_mod]
  have hβ : β = p • qβ + rβ := by ext i; simp [qβ, rβ, Nat.div_add_mod]
  let zD := zPowCenterHom R σ p (MvPolynomial.monomial (qβ.mapDomain Sum.inr) 1)
  have hcomm : XMonomial R rα * (zD : WeylAlgebra R σ) =
      (zD : WeylAlgebra R σ) * XMonomial R rα := Subalgebra.mem_center_iff.mp zD.2 _
  rw [universalPbwBasis_apply, universalPbwBasis_apply]; dsimp only
  rw [← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial, map_mul, Subalgebra.coe_mul]
  conv_lhs => rw [hα, hβ]
  rw [XMonomial_add, DMonomial_add, hX, hD, mul_assoc, ← mul_assoc (XMonomial R rα), hcomm]
  simp only [mul_assoc]; rfl

omit [Fintype σ] in
private lemma azumayaSplitAlgHom_zPowCenterHom [Fact p.Prime] [CharP R p]
    (f : MvPolynomial (σ ⊕ σ) R) :
    azumayaSplitAlgHom R σ p (zPowCenterHom R σ p f : WeylAlgebra R σ) =
      algebraMap (MvPolynomial (σ ⊕ σ) R) _ (MvPolynomial.expand p f) := by
  let lhs : MvPolynomial (σ ⊕ σ) R →ₐ[R]
      Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R) :=
    (azumayaSplitAlgHom R σ p).comp ((Subalgebra.center R (WeylAlgebra R σ)).val.comp
      (zPowCenterHom R σ p))
  let rhs : MvPolynomial (σ ⊕ σ) R →ₐ[R]
      Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R) :=
    (IsScalarTower.toAlgHom R (MvPolynomial (σ ⊕ σ) R) _).comp (MvPolynomial.expand p)
  have heq : lhs = rhs := MvPolynomial.algHom_ext fun s ↦ by
    simp [lhs, rhs, zPowCenterHom, azumayaSplitAlgHom_gen_pow_char]
  exact AlgHom.congr_fun heq f

private lemma azumayaSplitAlgHom_universalPbwBasis [Fact p.Prime] [CharP R p] (α β : σ →₀ ℕ) :
    let hp : p.Prime := Fact.out
    azumayaSplitAlgHom R σ p (universalPbwBasis R σ (α, β)) =
      MvPolynomial.expand p (MvPolynomial.monomial
        ((α.mapRange (· / p) (Nat.zero_div p)).mapDomain Sum.inl +
          (β.mapRange (· / p) (Nat.zero_div p)).mapDomain Sum.inr) (1 : R)) •
      azumayaSplitBasis R σ p (Sum.elim (fun i ↦ ⟨α i % p, Nat.mod_lt _ hp.pos⟩)
        (fun i ↦ ⟨β i % p, Nat.mod_lt _ hp.pos⟩)) := by
  intro hp; conv_lhs => rw [universalPbwBasis_eq_zPowCenterHom_mul R σ p α β]
  rw [map_mul, azumayaSplitAlgHom_zPowCenterHom, ← Algebra.smul_def, azumayaSplitBasis_apply,
    azumayaSplitMonomial_def]; congr 3; ext i <;> simp

omit [Fintype σ] in
/-- Over any commutative ring `R` of prime characteristic `p` and finite index type `σ`,
`azumayaSplitAlgHom R σ p` is injective. -/
theorem azumayaSplitAlgHom_injective [Finite σ] [Fact p.Prime] [CharP R p] :
    Function.Injective (azumayaSplitAlgHom R σ p) := by
  cases nonempty_fintype σ; have hp : p.Prime := Fact.out
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]; intro w hw
  apply (universalPbwBasis R σ).repr.injective; rw [map_zero]; ext ⟨α₀, β₀⟩; rw [Finsupp.zero_apply]
  let e₀ : (σ ⊕ σ) → Fin p := Sum.elim (fun i ↦ ⟨α₀ i % p, Nat.mod_lt _ hp.pos⟩)
    (fun i ↦ ⟨β₀ i % p, Nat.mod_lt _ hp.pos⟩)
  let γ₀ : (σ ⊕ σ) →₀ ℕ := (α₀.mapRange (· / p) (Nat.zero_div p)).mapDomain Sum.inl +
    (β₀.mapRange (· / p) (Nat.zero_div p)).mapDomain Sum.inr
  let Φ : WeylAlgebra R σ →ₗ[R] R := (MvPolynomial.lcoeff R (p • γ₀)).comp
    (((Finsupp.lapply (R := MvPolynomial (σ ⊕ σ) R) e₀).restrictScalars R).comp
      (((azumayaSplitBasis R σ p).repr.toLinearMap.restrictScalars R).comp
        (azumayaSplitAlgHom R σ p).toLinearMap))
  have hzero : Φ w = 0 := by simp [Φ, hw]
  conv_lhs at hzero => rw [← (universalPbwBasis R σ).linearCombination_repr w]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_eq_single (α₀, β₀)] at hzero
  · rw [map_smul, smul_eq_mul] at hzero
    have hdiag : Φ (universalPbwBasis R σ (α₀, β₀)) = 1 := by
      simp only [Φ, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
        AlgHom.toLinearMap_apply, azumayaSplitAlgHom_universalPbwBasis R σ p α₀ β₀, map_smul,
        Module.Basis.repr_self, Finsupp.lapply_apply, smul_eq_mul, Finsupp.single_eq_same,
        mul_one, MvPolynomial.expand_monomial, MvPolynomial.lcoeff_apply, e₀, γ₀]; simp
    rwa [hdiag, mul_one] at hzero
  · rintro ⟨α, β⟩ _ hne; rw [map_smul, smul_eq_mul]
    suffices h0 : Φ (universalPbwBasis R σ (α, β)) = 0 by rw [h0, mul_zero]
    simp only [Φ, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
      AlgHom.toLinearMap_apply, azumayaSplitAlgHom_universalPbwBasis R σ p α β, map_smul,
      Finsupp.lapply_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
      MvPolynomial.expand_monomial]
    split_ifs with he
    · rw [mul_one, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
      split_ifs with hμ
      · exfalso; apply hne; ext i
        · have hmod : α i % p = α₀ i % p := congrArg Fin.val (congrFun he (Sum.inl i))
          have hdiv : p * (α i / p) = p * (α₀ i / p) := by
            simpa [γ₀, Finsupp.mapDomain_apply, Sum.inl_injective,
              Finsupp.mapDomain_of_notMem_range] using DFunLike.congr_fun hμ (Sum.inl i)
          rw [← Nat.div_add_mod (α i) p, ← Nat.div_add_mod (α₀ i) p, hdiv, hmod]
        · have hmod : β i % p = β₀ i % p := congrArg Fin.val (congrFun he (Sum.inr i))
          have hdiv : p * (β i / p) = p * (β₀ i / p) := by
            simpa [γ₀, Finsupp.mapDomain_apply, Sum.inr_injective,
              Finsupp.mapDomain_of_notMem_range] using DFunLike.congr_fun hμ (Sum.inr i)
          rw [← Nat.div_add_mod (β i) p, ← Nat.div_add_mod (β₀ i) p, hdiv, hmod]
      · rfl
    · simp
  · intro hnot; rw [Finsupp.notMem_support_iff.mp hnot, zero_smul, map_zero]

end AzumayaSplitBasis

section AzumayaSplitTrace
variable (R σ : Type*) (p : ℕ) [CommRing R] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private lemma sum_fin_descFactorial_eq [Fact p.Prime] [CharP R p] (a : Fin p) :
    (∑ k : Fin p, (((k : ℕ).descFactorial (a : ℕ) : ℕ) : MvPolynomial (σ ⊕ σ) R)) =
      if (a : ℕ) = p - 1 then -1 else 0 := by
  have hp : p.Prime := Fact.out
  let f : ZMod p →+* MvPolynomial (σ ⊕ σ) R :=
    (algebraMap R (MvPolynomial (σ ⊕ σ) R)).comp (ZMod.castHom (dvd_refl p) R)
  suffices hz : (∑ k : Fin p, ((k : ℕ).descFactorial (a : ℕ) : ZMod p)) =
      if (a : ℕ) = p - 1 then -1 else 0 by
    have hmap := congrArg f hz
    split_ifs at hmap ⊢ with ha <;> simpa [f] using hmap
  by_cases ha : (a : ℕ) = p - 1
  · split_ifs
    rw [Finset.sum_eq_single ⟨p - 1, Nat.sub_lt hp.pos one_pos⟩]
    · dsimp only; rw [ha, Nat.descFactorial_self, ZMod.wilsons_lemma]
    · intro k _ hk
      have hlt : (k : ℕ) < (a : ℕ) := by
        have := k.isLt; have : (k : ℕ) ≠ p - 1 := fun h ↦ hk (Fin.ext h); omega
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · intro h; exact absurd (Finset.mem_univ _) h
  · split_ifs
    have hstep : ∀ k : ℕ, (k + 1).descFactorial ((a : ℕ) + 1) =
        k.descFactorial ((a : ℕ) + 1) + ((a : ℕ) + 1) * k.descFactorial (a : ℕ) := fun k ↦ by
      rcases lt_or_ge k (a : ℕ) with hlt | hle
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k + 1 < (a : ℕ) + 1),
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k < (a : ℕ) + 1),
          Nat.descFactorial_eq_zero_iff_lt.mpr hlt, mul_zero]; simp
      · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, ← add_mul]; congr 1; omega
    have hsum : ∀ n : ℕ, ((a : ℕ) + 1) * ∑ k ∈ Finset.range n, k.descFactorial (a : ℕ) =
        n.descFactorial ((a : ℕ) + 1) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, ← hstep n]
    have hp_dvd : p ∣ p.descFactorial ((a : ℕ) + 1) := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      rw [Nat.succ_descFactorial_succ]; exact dvd_mul_right _ _
    have hmul0 : (((a : ℕ) + 1 : ℕ) : ZMod p) *
        (∑ k : Fin p, ((k : ℕ).descFactorial (a : ℕ) : ZMod p)) = 0 := by
      have hp0 := hsum p
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ k.descFactorial (a : ℕ))] at hp0
      have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) hp0
      push_cast at hcast ⊢; rw [hcast, ZMod.natCast_eq_zero_iff]; exact hp_dvd
    have ha_ne : (((a : ℕ) + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega)
    exact (mul_eq_zero.mp hmul0).resolve_left ha_ne

/-- Exact trace formula for `truncNuMonomial R σ p (fun s ↦ (e s : ℕ))` over
`MvPolynomial (σ ⊕ σ) R`: it equals `(-1) ^ Fintype.card σ` if `∀ s, (e s : ℕ) = p - 1` and `0`
otherwise. -/
theorem trace_truncNuMonomial [Fact p.Prime] [CharP R p] (e : (σ ⊕ σ) → Fin p) :
    LinearMap.trace (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)
        (truncNuMonomial R σ p (fun s ↦ (e s : ℕ))) =
      if ∀ s, (e s : ℕ) = p - 1 then (-1 : MvPolynomial (σ ⊕ σ) R) ^ Fintype.card σ else 0 := by
  let S := MvPolynomial (σ ⊕ σ) R
  rw [LinearMap.trace_eq_matrix_trace S (Pi.basisFun S (σ → Fin p))]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply]
  by_cases heq : ∀ i : σ, e (Sum.inl i) = e (Sum.inr i)
  · have hdiag : ∀ γ : σ → Fin p,
        truncNuMonomial R σ p (fun s ↦ (e s : ℕ)) (Pi.single γ 1) γ =
          ∏ i : σ, (((γ i : ℕ).descFactorial (e (Sum.inl i) : ℕ) : ℕ) : S) := fun γ ↦ by
      rw [truncNuMonomial_apply]
      by_cases ha : ∀ i : σ, (e (Sum.inl i) : ℕ) ≤ (γ i : ℕ)
      · have hb : ∀ i : σ, (γ i : ℕ) - (e (Sum.inl i) : ℕ) + (e (Sum.inr i) : ℕ) < p := fun i ↦ by
          have := heq i; have := (γ i).isLt; omega
        have hfn : (fun i ↦ (⟨(γ i : ℕ) - (e (Sum.inl i) : ℕ) + (e (Sum.inr i) : ℕ),
            hb i⟩ : Fin p)) = γ :=
          funext fun i ↦ Fin.ext (by have := heq i; have := ha i; dsimp only; omega)
        split_ifs
        rw [hfn, Pi.single_eq_same, mul_one]
        refine Finset.prod_congr (M := S) rfl fun i _ ↦ ?_
        have hi : (γ i : ℕ) - (e (Sum.inl i) : ℕ) + (e (Sum.inr i) : ℕ) = (γ i : ℕ) := by
          have := heq i; have := ha i; omega
        rw [hi, ← heq i]
      · simp only [ha, ↓reduceIte]; push Not at ha; obtain ⟨i₀, hi₀⟩ := ha
        symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi₀, Nat.cast_zero])
    simp_rw [hdiag]
    rw [← Fintype.prod_sum
      (fun (i : σ) (k : Fin p) ↦ (((k : ℕ).descFactorial (e (Sum.inl i) : ℕ) : ℕ) : S))]
    simp_rw [sum_fin_descFactorial_eq R σ p]
    split_ifs with htop
    · simp [htop]
    · have hex : ∃ i : σ, (e (Sum.inl i) : ℕ) ≠ p - 1 := by
        by_contra! hall; exact htop (fun s ↦ Sum.casesOn s hall fun i ↦ heq i ▸ hall i)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  · have hzero : ∀ γ : σ → Fin p,
        truncNuMonomial R σ p (fun s ↦ (e s : ℕ)) (Pi.single γ 1) γ = 0 := fun γ ↦ by
      rw [truncNuMonomial_apply]; split_ifs with ha hb
      · rw [Pi.single_apply]; split_ifs with hγ
        · exfalso; apply heq; intro i; apply Fin.ext
          have := congrArg (fun f : σ → Fin p ↦ (f i : ℕ)) hγ; have := ha i; dsimp only at *; omega
        · exact mul_zero _
      · rfl
      · rfl
    have hnot : ¬ ∀ s, (e s : ℕ) = p - 1 := fun h ↦
      heq fun i ↦ Fin.ext (by rw [h (Sum.inl i), h (Sum.inr i)])
    split_ifs; simp [hzero]

/-- Exact trace formula for `azumayaSplitMonomial R σ p e` over `MvPolynomial (σ ⊕ σ) R`:
it equals `(-1) ^ Fintype.card σ` if `∀ s, (e s : ℕ) = p - 1` and `0` otherwise. -/
theorem trace_azumayaSplitMonomial [Fact p.Prime] [CharP R p] (e : (σ ⊕ σ) → Fin p) :
    LinearMap.trace (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)
        (azumayaSplitMonomial R σ p e) =
      if ∀ s, (e s : ℕ) = p - 1 then (-1 : MvPolynomial (σ ⊕ σ) R) ^ Fintype.card σ else 0 := by
  let S := MvPolynomial (σ ⊕ σ) R
  have htr0 : LinearMap.trace S ((σ → Fin p) → S)
      (azumayaSplitMonomial R σ p e - truncNuBasis R σ p e) = 0 := by
    refine Submodule.span_induction (p := fun x _ ↦ LinearMap.trace S ((σ → Fin p) → S) x = 0)
      (fun x hx ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
      (fun c x _ hx ↦ by simp [hx]) (azumayaSplitMonomial_sub_truncNuBasis_mem_span R σ p e)
    rcases hx with ⟨f, hf, rfl⟩
    rw [truncNuBasis_apply, trace_truncNuMonomial]
    split_ifs with htop
    · exact absurd (Finset.sum_le_sum (f := fun s ↦ (e s : ℕ)) (g := fun s ↦ (f s : ℕ))
        fun s _ ↦ by rw [htop s]; exact Nat.le_pred_of_lt (e s).isLt) (not_le_of_gt hf)
    · rfl
  rw [map_sub, sub_eq_zero] at htr0
  rw [htr0, truncNuBasis_apply, trace_truncNuMonomial]

/-- Every endomorphism `T` of `(σ → Fin p) → MvPolynomial (σ ⊕ σ) R` satisfies
`LinearMap.trace _ _ T = (-1) ^ Fintype.card σ * (azumayaSplitBasis R σ p).repr T eTop`,
where `eTop _ = p - 1`. -/
theorem trace_eq_neg_one_pow_mul_repr_top [Fact p.Prime] [CharP R p]
    (T : Module.End (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R)) :
    LinearMap.trace (MvPolynomial (σ ⊕ σ) R) ((σ → Fin p) → MvPolynomial (σ ⊕ σ) R) T =
      (-1) ^ Fintype.card σ *
        (azumayaSplitBasis R σ p).repr T
          (fun _ ↦ ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩) := by
  let eTop : (σ ⊕ σ) → Fin p := fun _ ↦ ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩
  conv_lhs => rw [← (azumayaSplitBasis R σ p).sum_repr T]
  rw [map_sum, Finset.sum_eq_single eTop]
  · rw [map_smul, smul_eq_mul, azumayaSplitBasis_apply, trace_azumayaSplitMonomial]
    split_ifs with htop <;> [exact mul_comm _ _; exact absurd (fun _ ↦ rfl) htop]
  · intro e _ he
    rw [map_smul, smul_eq_mul, azumayaSplitBasis_apply, trace_azumayaSplitMonomial]
    split_ifs with htop <;> [exact absurd (funext fun s ↦ Fin.ext (htop s)) he; exact mul_zero _]
  · intro h; exact absurd (Finset.mem_univ eTop) h

end AzumayaSplitTrace

section Witnesses

/-- Over `ZMod 2` on `Fin 1`, the top `azumayaSplitMonomial` has trace `1 ≠ 0` (since `-1 = 1`
in characteristic `2`). -/
theorem trace_azumayaSplitMonomial_top_zmod_two :
    LinearMap.trace (MvPolynomial (Fin 1 ⊕ Fin 1) (ZMod 2))
        ((Fin 1 → Fin 2) → MvPolynomial (Fin 1 ⊕ Fin 1) (ZMod 2))
        (azumayaSplitMonomial (ZMod 2) (Fin 1) 2 (fun _ ↦ 1)) = 1 ∧
      LinearMap.trace (MvPolynomial (Fin 1 ⊕ Fin 1) (ZMod 2))
        ((Fin 1 → Fin 2) → MvPolynomial (Fin 1 ⊕ Fin 1) (ZMod 2))
        (azumayaSplitMonomial (ZMod 2) (Fin 1) 2 (fun _ ↦ 1)) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htr : LinearMap.trace (MvPolynomial (Fin 1 ⊕ Fin 1) (ZMod 2))
      ((Fin 1 → Fin 2) → MvPolynomial (Fin 1 ⊕ Fin 1) (ZMod 2))
      (azumayaSplitMonomial (ZMod 2) (Fin 1) 2 (fun _ ↦ 1)) = 1 := by
    rw [trace_azumayaSplitMonomial]; split_ifs with h
    · rw [Fintype.card_fin, pow_one,
        ← map_one (algebraMap (ZMod 2) (MvPolynomial (Fin 1 ⊕ Fin 1) (ZMod 2))), ← map_neg]
      exact congrArg (algebraMap (ZMod 2) _) (rfl : (-1 : ZMod 2) = 1)
    · exact absurd (fun _ ↦ rfl) h
  exact ⟨htr, by rw [htr]; exact one_ne_zero⟩

/-- Over `ZMod 2` on `Fin 1`, `azumayaSplitAlgHom` sends `X (ZMod 2) 0` to a nonzero
endomorphism. -/
theorem azumayaSplitAlgHom_X_ne_zero_zmod_two :
    azumayaSplitAlgHom (ZMod 2) (Fin 1) 2 (X (ZMod 2) 0) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro h0
  have hX : (X (ZMod 2) (0 : Fin 1) : WeylAlgebra (ZMod 2) (Fin 1)) =
      universalPbwBasis (ZMod 2) (Fin 1) (Finsupp.single 0 1, 0) := by simp
  have hX0 := azumayaSplitAlgHom_injective (ZMod 2) (Fin 1) 2 (h0.trans (map_zero _).symm)
  exact (universalPbwBasis (ZMod 2) (Fin 1)).ne_zero _ (hX.symm.trans hX0)

end Witnesses

end WeylAlgebra
