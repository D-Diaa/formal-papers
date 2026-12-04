module

public import PaperLib.KnotTheory.Slice.FoxMilnor
public import PaperLib.RingTheory.Derivation.LaurentDegree
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.KnotTheory.Slice.Metabolic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.KnotTheory.Alexander
import TauCeti.KnotTheory.SeifertMatrix.Alexander
import TauCeti.KnotTheory.SeifertMatrix.SEquivalence

/-!
# Canonical Seifert Genus, Alexander Breadth, Connected-Sum Additivity, and Stallings Fibering

This module develops the algebraic Seifert genus, Crowell's Laurent breadth bound for Alexander
polynomials, connected-sum genus additivity for matrices attaining the Alexander breadth bound,
Murasugi sum determinant/breadth preservation, and Stallings's unimodular monodromy criterion
over standard Lean axioms:

1. **Laurent breadth and Alexander breadth (`laurentBreadth`, `alexanderBreadth`)**: the
   nonnegative integer degree span `maxIntDegree - minIntDegree` on `R[T;T⁻¹]`, inversion and
   shift invariance, additivity on nonzero products over domains, and block-diagonal
   multiplicativity `alexanderBreadth (fromBlocks V 0 0 W) = alexanderBreadth V +
   alexanderBreadth W`.
2. **Crowell's Seifert degree bound and algebraic Seifert genus**: for every `2g × 2g` matrix `V`
   over a commutative ring, `(alexander V).coeff k = 0` outside `[-g, g]`, both extremal
   coefficients `(alexander V).coeff (±g)` equal `V.det`, `alexanderBreadth V ≤ 2 * g` with
   equality whenever `V.det ≠ 0`, and S-equivalence invariance yields
   `alexanderBreadth X.2 ≤ 2 * algSeifertGenus X` for knot Seifert matrices and even-sized matrices.
3. **Connected sum (`IntegralSquareMatrix.orthogonalSum`) and exact genus additivity**:
   unconditional subadditivity of `minSEquivSizeAlg`, subadditivity of `algSeifertGenus` under
   parity, and exact additivity `algSeifertGenus (IntegralSquareMatrix.orthogonalSum X Y) =
   algSeifertGenus X + algSeifertGenus Y` when `X` and `Y` attain the Alexander breadth bound.
4. **Murasugi sums and Stallings algebraic fibering**: determinant and breadth preservation under
   `seifertMurasugiSum V W C := fromBlocks V C 0 W`, unimodularity of the Stallings monodromy
   matrix `stallingsMonodromy V := V⁻¹ * Vᵀ`, the Laurent characteristic polynomial identity
   `(V⁻¹ * Vᵀ).charpoly.toLaurent = C V.det * T g * alexander V`, and the equivalence
   `monicSeifertMatrix_invertible_fiberedCriterion`.
5. **Concrete witnesses**: the trefoil (`det = 1`), figure-eight (`det = -1`), stevedore
   (`det = -2`, breadth `2`, non-fibered), zero `2 × 2` matrix (`alexander = 0`), connected-sum
   additivity, and nontrivial Murasugi sum.

## Main declarations

* `KnotTheory.CrowellBlochRossoJones.laurentBreadth`,
  `KnotTheory.CrowellBlochRossoJones.laurentBreadth_invert`,
  `KnotTheory.CrowellBlochRossoJones.laurentBreadth_mul`,
  `KnotTheory.CrowellBlochRossoJones.alexanderBreadth`,
  `KnotTheory.CrowellBlochRossoJones.alexanderBreadth_fromBlocks_zero`: Laurent and Alexander
  polynomial breadth.
* `KnotTheory.CrowellBlochRossoJones.coeff_alexander_genus`,
  `KnotTheory.CrowellBlochRossoJones.coeff_alexander_neg_genus`,
  `KnotTheory.CrowellBlochRossoJones.alexanderBreadth_le_twoMul`,
  `KnotTheory.CrowellBlochRossoJones.alexanderBreadth_eq_twoMul_of_det_ne_zero`,
  `KnotTheory.CrowellBlochRossoJones.IsKnotSeifert`,
  `KnotTheory.CrowellBlochRossoJones.minSEquivSizeAlg`,
  `KnotTheory.CrowellBlochRossoJones.algSeifertGenus`,
  `KnotTheory.CrowellBlochRossoJones.alexanderBreadth_le_twoMulSeifertGenus`: extremal
  coefficients, degree bounds, and algebraic Seifert genus.
* `KnotTheory.CrowellBlochRossoJones.seifertGenus_connectedSum_subadditivity_alg`,
  `KnotTheory.CrowellBlochRossoJones.seifertGenus_connectedSum_additivity_alg`: connected-sum
  subadditivity and exact additivity on `IntegralSquareMatrix.orthogonalSum`.
* `KnotTheory.CrowellBlochRossoJones.seifertMurasugiSum`,
  `KnotTheory.CrowellBlochRossoJones.stallingsMonodromy`,
  `KnotTheory.CrowellBlochRossoJones.monicSeifertMatrix_invertible_fiberedCriterion`: Murasugi
  sum preservation and Stallings's algebraic fibering criterion.

## Formalization notes

This module reuses `TauCeti.KnotTheory.IntegralSquareMatrix.orthogonalSum` from
`PaperLib.KnotTheory.Slice.Metabolic` directly. The companion modules
`PaperLib.KnotTheory.SeifertMatrix.{IntersectionForm,Nonsingular}` cannot be imported in an
add-only build because their transitive dependency `PaperLib.LinearAlgebra.Alternating.Wedge`
does not currently elaborate under Lean `v4.36.0`; accordingly `IsKnotSeifert`,
`minSEquivSizeAlg`, `algSeifertGenus`, and `stallingsMonodromy` are defined self-contained here
on `TauCeti.KnotTheory.IntegralSquareMatrix` and `Matrix`.
-/

public section

namespace KnotTheory.CrowellBlochRossoJones

open Matrix LaurentPolynomial TauCeti.KnotTheory

/-! ### Laurent Breadth and Alexander Breadth -/

section LaurentBreadth

section Semiring

variable {R : Type*} [Semiring R]

/-- The Laurent breadth (or span) of `f : R[T;T⁻¹]`, defined as `maxIntDegree f - minIntDegree f`
as a natural number (returning `0` at `0` and on monomials). -/
@[expose] def laurentBreadth (f : R[T;T⁻¹]) : ℕ :=
  (f.maxIntDegree - f.minIntDegree).toNat

/-- Definitional expansion of `laurentBreadth`. -/
theorem laurentBreadth_def (f : R[T;T⁻¹]) :
    laurentBreadth f = (f.maxIntDegree - f.minIntDegree).toNat := rfl

/-- Coercing `laurentBreadth f` to `ℤ` recovers `f.maxIntDegree - f.minIntDegree`. -/
theorem coe_laurentBreadth (f : R[T;T⁻¹]) :
    (laurentBreadth f : ℤ) = f.maxIntDegree - f.minIntDegree := by
  have hle := minIntDegree_le_maxIntDegree f
  rw [laurentBreadth_def, Int.toNat_of_nonneg (by omega)]

/-- The Laurent breadth of `0` is `0`. -/
@[simp, grind =]
theorem laurentBreadth_zero : laurentBreadth (0 : R[T;T⁻¹]) = 0 := by simp [laurentBreadth_def]

/-- The Laurent breadth of any constant `C a` is `0`. -/
@[simp, grind =]
theorem laurentBreadth_C (a : R) : laurentBreadth (C a : R[T;T⁻¹]) = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [laurentBreadth_def, maxIntDegree_C ha, minIntDegree_C ha]

/-- The Laurent breadth of `1` is `0`. -/
@[simp, grind =]
theorem laurentBreadth_one : laurentBreadth (1 : R[T;T⁻¹]) = 0 := by
  rw [← map_one C]; exact laurentBreadth_C 1

/-- The Laurent breadth of any monomial `T n` is `0`. -/
@[simp, grind =]
theorem laurentBreadth_T (n : ℤ) : laurentBreadth (T n : R[T;T⁻¹]) = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (T n : R[T;T⁻¹]) 0, laurentBreadth_zero]
  · simp [laurentBreadth_def, maxIntDegree_T n, minIntDegree_T n]

/-- The Laurent breadth of `C a * T n` is `0`. -/
@[grind =]
theorem laurentBreadth_C_mul_T (n : ℤ) (a : R) :
    laurentBreadth (C a * T n : R[T;T⁻¹]) = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [laurentBreadth_def, maxIntDegree_C_mul_T n a ha, minIntDegree_C_mul_T n a ha]

private lemma coeff_mul_T_eq (f : R[T;T⁻¹]) (n k : ℤ) : (f * T n).coeff k = f.coeff (k - n) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [add_mul, hp, hq]
  | C_mul_T m a =>
      rw [mul_assoc, ← T_add, ← single_eq_C_mul_T, ← single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        Finsupp.single_apply]
      by_cases h : m + n = k
      · have hm : m = k - n := by omega
        simp [hm]
      · have hm : m ≠ k - n := by omega
        simp [h, hm]

private lemma mul_T_ne_zero {f : R[T;T⁻¹]} (hf : f ≠ 0) (n : ℤ) : f * T n ≠ 0 := by
  intro h0; apply hf
  simpa [mul_T_assoc, T_zero] using congrArg (· * T (-n)) h0

/-- Multiplying a nonzero Laurent polynomial on the right by `T n` shifts `maxIntDegree` by `n`. -/
theorem maxIntDegree_mul_T {f : R[T;T⁻¹]} (hf : f ≠ 0) (n : ℤ) :
    (f * T n).maxIntDegree = f.maxIntDegree + n := by
  have hfn := mul_T_ne_zero hf n
  refine le_antisymm ?_ (le_maxIntDegree_of_ne_zero ?_)
  · by_contra hlt
    exact coeff_maxIntDegree_ne_zero hfn (by
      rw [coeff_mul_T_eq]; exact coeff_eq_zero_of_maxIntDegree_lt (by omega))
  · rw [coeff_mul_T_eq, add_sub_cancel_right]; exact coeff_maxIntDegree_ne_zero hf

/-- Multiplying a nonzero Laurent polynomial on the right by `T n` shifts `minIntDegree` by `n`. -/
theorem minIntDegree_mul_T {f : R[T;T⁻¹]} (hf : f ≠ 0) (n : ℤ) :
    (f * T n).minIntDegree = f.minIntDegree + n := by
  have hfn := mul_T_ne_zero hf n
  refine le_antisymm (minIntDegree_le_of_ne_zero ?_) ?_
  · rw [coeff_mul_T_eq, add_sub_cancel_right]; exact coeff_minIntDegree_ne_zero hf
  · by_contra hlt
    exact coeff_minIntDegree_ne_zero hfn (by
      rw [coeff_mul_T_eq]; exact coeff_eq_zero_of_lt_minIntDegree (by omega))

/-- Right multiplication by `T n` preserves `laurentBreadth`. -/
@[simp, grind =]
theorem laurentBreadth_mul_T (f : R[T;T⁻¹]) (n : ℤ) :
    laurentBreadth (f * T n) = laurentBreadth f := by
  by_cases hf : f = 0
  · subst hf; simp
  · apply Nat.cast_injective (R := ℤ)
    rw [coe_laurentBreadth, coe_laurentBreadth, maxIntDegree_mul_T hf n, minIntDegree_mul_T hf n]
    omega

/-- Left multiplication by `T n` preserves `laurentBreadth`. -/
@[grind =]
theorem laurentBreadth_T_mul (n : ℤ) (f : R[T;T⁻¹]) :
    laurentBreadth (T n * f) = laurentBreadth f := by
  have hcomm : T n * f = f * T n :=
    LaurentPolynomial.ext fun k ↦ by rw [coeff_T_mul, coeff_mul_T_eq]
  rw [hcomm, laurentBreadth_mul_T]

private lemma coeff_mul_maxIntDegree (f g : R[T;T⁻¹]) :
    (f * g).coeff (f.maxIntDegree + g.maxIntDegree) = f.leadingCoeff * g.leadingCoeff := by
  rw [leadingCoeff_def, leadingCoeff_def, AddMonoidAlgebra.coeff_mul,
    Finsupp.sum_eq_single f.maxIntDegree]
  · rw [Finsupp.sum_eq_single g.maxIntDegree]
    · simp
    · intro b _ hb
      by_cases hlt : g.maxIntDegree < b
      · simp [coeff_eq_zero_of_maxIntDegree_lt hlt]
      · simp [show f.maxIntDegree + b ≠ f.maxIntDegree + g.maxIntDegree by omega]
    · simp
  · intro a _ ha
    by_cases hlt : f.maxIntDegree < a
    · simp [coeff_eq_zero_of_maxIntDegree_lt hlt]
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hblt : g.maxIntDegree < b
      · simp [coeff_eq_zero_of_maxIntDegree_lt hblt]
      · simp [show a + b ≠ f.maxIntDegree + g.maxIntDegree by omega]
  · simp

private lemma coeff_mul_minIntDegree (f g : R[T;T⁻¹]) :
    (f * g).coeff (f.minIntDegree + g.minIntDegree) = f.trailingCoeff * g.trailingCoeff := by
  rw [trailingCoeff_def, trailingCoeff_def, AddMonoidAlgebra.coeff_mul,
    Finsupp.sum_eq_single f.minIntDegree]
  · rw [Finsupp.sum_eq_single g.minIntDegree]
    · simp
    · intro b _ hb
      by_cases hlt : b < g.minIntDegree
      · simp [coeff_eq_zero_of_lt_minIntDegree hlt]
      · simp [show f.minIntDegree + b ≠ f.minIntDegree + g.minIntDegree by omega]
    · simp
  · intro a _ ha
    by_cases hlt : a < f.minIntDegree
    · simp [coeff_eq_zero_of_lt_minIntDegree hlt]
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hblt : b < g.minIntDegree
      · simp [coeff_eq_zero_of_lt_minIntDegree hblt]
      · simp [show a + b ≠ f.minIntDegree + g.minIntDegree by omega]
  · simp

end Semiring

section NoZeroDivisors

variable {R : Type*} [Semiring R] [NoZeroDivisors R]

/-- Over a semiring without zero divisors, `maxIntDegree` is additive on nonzero products. -/
theorem maxIntDegree_mul {f g : R[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).maxIntDegree = f.maxIntDegree + g.maxIntDegree := by
  have hlead : (f * g).coeff (f.maxIntDegree + g.maxIntDegree) ≠ 0 := by
    rw [coeff_mul_maxIntDegree]
    exact mul_ne_zero (coeff_maxIntDegree_ne_zero hf) (coeff_maxIntDegree_ne_zero hg)
  have hfg : f * g ≠ 0 := fun h0 ↦ hlead (by simp [h0])
  refine le_antisymm ?_ (le_maxIntDegree_of_ne_zero hlead)
  by_contra hlt
  have hm : f.maxIntDegree + g.maxIntDegree < (f * g).maxIntDegree := not_le.mp hlt
  have hc : (f * g).coeff (f * g).maxIntDegree = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases heq : a + b = (f * g).maxIntDegree
    · rcases (show f.maxIntDegree < a ∨ g.maxIntDegree < b by omega) with ha | hb
      · simp [coeff_eq_zero_of_maxIntDegree_lt ha]
      · simp [coeff_eq_zero_of_maxIntDegree_lt hb]
    · simp [heq]
  exact coeff_maxIntDegree_ne_zero hfg hc

/-- Over a semiring without zero divisors, `minIntDegree` is additive on nonzero products. -/
theorem minIntDegree_mul {f g : R[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).minIntDegree = f.minIntDegree + g.minIntDegree := by
  have htrail : (f * g).coeff (f.minIntDegree + g.minIntDegree) ≠ 0 := by
    rw [coeff_mul_minIntDegree]
    exact mul_ne_zero (coeff_minIntDegree_ne_zero hf) (coeff_minIntDegree_ne_zero hg)
  have hfg : f * g ≠ 0 := fun h0 ↦ htrail (by simp [h0])
  refine le_antisymm (minIntDegree_le_of_ne_zero htrail) ?_
  by_contra hlt
  have hm : (f * g).minIntDegree < f.minIntDegree + g.minIntDegree := not_le.mp hlt
  have hc : (f * g).coeff (f * g).minIntDegree = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases heq : a + b = (f * g).minIntDegree
    · rcases (show a < f.minIntDegree ∨ b < g.minIntDegree by omega) with ha | hb
      · simp [coeff_eq_zero_of_lt_minIntDegree ha]
      · simp [coeff_eq_zero_of_lt_minIntDegree hb]
    · simp [heq]
  exact coeff_minIntDegree_ne_zero hfg hc

/-- Over a semiring without zero divisors, `laurentBreadth` is additive on nonzero products. -/
theorem laurentBreadth_mul {f g : R[T;T⁻¹]} (hf : f ≠ 0) (hg : g ≠ 0) :
    laurentBreadth (f * g) = laurentBreadth f + laurentBreadth g := by
  apply Nat.cast_injective (R := ℤ); push_cast
  rw [coe_laurentBreadth, coe_laurentBreadth, coe_laurentBreadth,
    maxIntDegree_mul hf hg, minIntDegree_mul hf hg]
  omega

end NoZeroDivisors

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Reciprocal inversion `T ↦ T⁻¹` sends `maxIntDegree` to `-minIntDegree`. -/
@[simp, grind =]
theorem maxIntDegree_invert (f : R[T;T⁻¹]) : (invert f).maxIntDegree = -f.minIntDegree := by
  by_cases hf : f = 0
  · subst hf; simp
  have hinv : invert f ≠ 0 := fun h ↦ hf (invert.injective (by simpa using h))
  refine le_antisymm ?_ (le_maxIntDegree_of_ne_zero ?_)
  · have hc : f.coeff (-(invert f).maxIntDegree) ≠ 0 := by
      rw [← invert_apply]; exact coeff_maxIntDegree_ne_zero hinv
    have hle := minIntDegree_le_of_ne_zero hc; omega
  · rw [invert_apply, neg_neg]; exact coeff_minIntDegree_ne_zero hf

/-- Reciprocal inversion `T ↦ T⁻¹` sends `minIntDegree` to `-maxIntDegree`. -/
@[simp, grind =]
theorem minIntDegree_invert (f : R[T;T⁻¹]) : (invert f).minIntDegree = -f.maxIntDegree := by
  have h := maxIntDegree_invert (invert f); rw [involutive_invert f] at h; omega

/-- Reciprocal inversion preserves `laurentBreadth`. -/
@[simp, grind =]
theorem laurentBreadth_invert (f : R[T;T⁻¹]) : laurentBreadth (invert f) = laurentBreadth f := by
  apply Nat.cast_injective (R := ℤ)
  rw [coe_laurentBreadth, coe_laurentBreadth, maxIntDegree_invert, minIntDegree_invert]; omega

end CommSemiring

section Ring

variable {R : Type*} [Ring R]

/-- Negation preserves `maxIntDegree`. -/
@[simp, grind =]
theorem maxIntDegree_neg (f : R[T;T⁻¹]) : (-f).maxIntDegree = f.maxIntDegree := by
  rw [maxIntDegree_def, maxIntDegree_def, degree_neg]

/-- Negation preserves `minIntDegree`. -/
@[simp, grind =]
theorem minIntDegree_neg (f : R[T;T⁻¹]) : (-f).minIntDegree = f.minIntDegree := by
  rw [minIntDegree_def, minIntDegree_def, minDegree_neg]

/-- Negation preserves `laurentBreadth`. -/
@[simp, grind =]
theorem laurentBreadth_neg (f : R[T;T⁻¹]) : laurentBreadth (-f) = laurentBreadth f := by
  simp [laurentBreadth_def]

end Ring

end LaurentBreadth

section AlexanderBreadth

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The Alexander breadth of a square matrix `V`, defined as the Laurent breadth of its
Conway-normalized Alexander polynomial `alexander V`. -/
@[expose] noncomputable def alexanderBreadth (V : Matrix ι ι R) : ℕ :=
  laurentBreadth (alexander V)

/-- Definitional expansion of `alexanderBreadth`. -/
theorem alexanderBreadth_def (V : Matrix ι ι R) :
    alexanderBreadth V = laurentBreadth (alexander V) := rfl

/-- The Alexander breadth of a matrix over an empty index type is `0`. -/
@[simp, grind =]
theorem alexanderBreadth_of_isEmpty [IsEmpty ι] (V : Matrix ι ι R) : alexanderBreadth V = 0 := by
  simp [alexanderBreadth_def, alexander_of_isEmpty]

/-- The Alexander breadth of a nonempty zero matrix is `0`. -/
@[simp, grind =]
theorem alexanderBreadth_zero [Nonempty ι] : alexanderBreadth (0 : Matrix ι ι R) = 0 := by
  have halex : alexander (0 : Matrix ι ι R) = 0 := by
    rw [alexander_def]
    have hmat : alexanderMatrix (0 : Matrix ι ι R) = 0 := by
      ext i j; simp [alexanderMatrix_apply]
    rw [hmat, Matrix.det_zero, mul_zero]
  simp [alexanderBreadth_def, halex]

/-- Transposition preserves `alexanderBreadth`. -/
@[simp, grind =]
theorem alexanderBreadth_transpose (V : Matrix ι ι R) :
    alexanderBreadth Vᵀ = alexanderBreadth V := by
  simp [alexanderBreadth_def, alexander_transpose]

/-- Conjugation by an index equivalence preserves `alexanderBreadth`. -/
@[simp, grind =]
theorem alexanderBreadth_submatrix_equiv_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι R) (e : κ ≃ ι) : alexanderBreadth (V.submatrix e e) = alexanderBreadth V := by
  simp [alexanderBreadth_def, Matrix.alexander_submatrix_equiv_self]

/-- Negating an even-sized matrix preserves `alexanderBreadth`. -/
theorem alexanderBreadth_neg {g : ℕ} (V : Matrix ι ι R) (h : Fintype.card ι = 2 * g) :
    alexanderBreadth (-V) = alexanderBreadth V := by
  simp [alexanderBreadth_def, alexander_neg V h]

/-- Multiplicativity of `alexander` on a block-diagonal matrix when at least one block has even
dimension. -/
theorem alexander_fromBlocks_zero_of_even {κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix ι ι R) (W : Matrix κ κ R)
    (hEven : Even (Fintype.card ι) ∨ Even (Fintype.card κ)) :
    alexander (Matrix.fromBlocks V 0 0 W) = alexander V * alexander W := by
  rcases hEven with ⟨g, hg⟩ | ⟨g, hg⟩
  · exact alexander_fromBlocks_zero V W (g := g) (by omega)
  · have he : (Matrix.fromBlocks W 0 0 V).submatrix (Equiv.sumComm ι κ) (Equiv.sumComm ι κ) =
        Matrix.fromBlocks V 0 0 W := by ext (i | i) (j | j) <;> rfl
    rw [← he, Matrix.alexander_submatrix_equiv_self,
      alexander_fromBlocks_zero W V (g := g) (by omega), mul_comm]

/-- Additivity of `alexanderBreadth` under block-diagonal sum over an integral domain when both
Alexander polynomials are nonzero and at least one block has even dimension. -/
theorem alexanderBreadth_fromBlocks_zero {κ : Type*} [Fintype κ] [DecidableEq κ] [IsDomain R]
    {V : Matrix ι ι R} {W : Matrix κ κ R}
    (hEven : Even (Fintype.card ι) ∨ Even (Fintype.card κ))
    (hV : alexander V ≠ 0) (hW : alexander W ≠ 0) :
    alexanderBreadth (Matrix.fromBlocks V 0 0 W) = alexanderBreadth V + alexanderBreadth W := by
  rw [alexanderBreadth_def, alexander_fromBlocks_zero_of_even V W hEven]
  exact laurentBreadth_mul hV hW

end AlexanderBreadth

/-! ### Crowell's Degree Bound, Extremal Coefficients, and Algebraic Seifert Genus -/

section DegreeBound

private lemma prod_linear_laurent_spec {R ι : Type*} [CommRing R] (s : Finset ι) (a b : ι → R) :
    let P : R[T;T⁻¹] := ∏ i ∈ s, (T 1 * C (a i) - C (b i))
    (∀ k : ℤ, (s.card : ℤ) < k → P.coeff k = 0) ∧
    (∀ k : ℤ, k < 0 → P.coeff k = 0) ∧
    P.coeff (s.card : ℤ) = ∏ i ∈ s, a i ∧
    P.coeff 0 = ∏ i ∈ s, (-b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_, ?_⟩
      · simp at hk; simp [coeff_one, show k ≠ 0 by omega]
      · simp [coeff_one, show k ≠ 0 by omega]
      · simp
      · simp
  | insert x s hx ih =>
      obtain ⟨ih_gt, ih_lt, ih_top, ih_bot⟩ := ih
      let P : R[T;T⁻¹] := ∏ i ∈ s, (T 1 * C (a i) - C (b i))
      have hP : (∏ i ∈ insert x s, (T 1 * C (a i) - C (b i))) =
          C (a x) * (T 1 * P) - C (b x) * P := by
        rw [Finset.prod_insert hx]
        change (T 1 * C (a x) - C (b x)) * P = C (a x) * (T 1 * P) - C (b x) * P; ring
      have hcoeff (k : ℤ) :
          (∏ i ∈ insert x s, (T 1 * C (a i) - C (b i))).coeff k =
            a x * P.coeff (k - 1) - b x * P.coeff k := by
        rw [hP, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_C_mul, coeff_C_mul,
          coeff_T_mul]
      have hcard : ((insert x s).card : ℤ) = (s.card : ℤ) + 1 := by
        rw [Finset.card_insert_of_notMem hx]; push_cast; rfl
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_, ?_⟩
      · rw [hcoeff, ih_gt (k - 1) (by omega), ih_gt k (by omega)]; ring
      · rw [hcoeff, ih_lt (k - 1) (by omega), ih_lt k hk]; ring
      · rw [hcard, hcoeff, add_sub_cancel_right, ih_top, ih_gt ((s.card : ℤ) + 1) (by omega),
          mul_zero, sub_zero, Finset.prod_insert hx]
      · rw [hcoeff, zero_sub, ih_lt (-1) (by omega), ih_bot, mul_zero, zero_sub,
          Finset.prod_insert hx, neg_mul]

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

private lemma coeff_det_alexanderMatrix_eq (V : Matrix ι ι R) (k : ℤ) :
    (alexanderMatrix V).det.coeff k =
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : R) *
        (∏ i : ι, (T 1 * C (V (σ i) i) - C (V i (σ i)))).coeff k := by
  rw [Matrix.det_apply, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsmul : Equiv.Perm.sign σ • ∏ i : ι, alexanderMatrix V (σ i) i =
      C (((Equiv.Perm.sign σ : ℤ) : R)) *
        ∏ i : ι, (T 1 * C (V (σ i) i) - C (V i (σ i))) := by
    simp only [alexanderMatrix_apply]
    rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : R →+* R[T;T⁻¹])]
  rw [hsmul, coeff_C_mul]

private lemma coeff_det_alexanderMatrix_gt (V : Matrix ι ι R) {k : ℤ}
    (hk : (Fintype.card ι : ℤ) < k) : (alexanderMatrix V).det.coeff k = 0 := by
  rw [coeff_det_alexanderMatrix_eq]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [(prod_linear_laurent_spec (Finset.univ : Finset ι)
    (fun i ↦ V (σ i) i) (fun i ↦ V i (σ i))).1 k (by simpa using hk), mul_zero]

private lemma coeff_det_alexanderMatrix_lt (V : Matrix ι ι R) {k : ℤ} (hk : k < 0) :
    (alexanderMatrix V).det.coeff k = 0 := by
  rw [coeff_det_alexanderMatrix_eq]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [(prod_linear_laurent_spec (Finset.univ : Finset ι)
    (fun i ↦ V (σ i) i) (fun i ↦ V i (σ i))).2.1 k hk, mul_zero]

private lemma coeff_det_alexanderMatrix_card (V : Matrix ι ι R) :
    (alexanderMatrix V).det.coeff (Fintype.card ι : ℤ) = V.det := by
  rw [coeff_det_alexanderMatrix_eq, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod := (prod_linear_laurent_spec (Finset.univ : Finset ι)
    (fun i ↦ V (σ i) i) (fun i ↦ V i (σ i))).2.2.1
  simp only [Finset.card_univ] at hprod
  rw [hprod]

private lemma coeff_det_alexanderMatrix_zero (V : Matrix ι ι R) :
    (alexanderMatrix V).det.coeff 0 = (-1 : R) ^ Fintype.card ι * V.det := by
  rw [coeff_det_alexanderMatrix_eq]
  have hsum :
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : R) *
          (∏ i : ι, (T 1 * C (V (σ i) i) - C (V i (σ i)))).coeff 0 = (-Vᵀ).det := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [(prod_linear_laurent_spec (Finset.univ : Finset ι)
      (fun i ↦ V (σ i) i) (fun i ↦ V i (σ i))).2.2.2]
    simp [Matrix.transpose_apply]
  rw [hsum, Matrix.det_neg, Matrix.det_transpose]

/-- For a `2g × 2g` matrix `V`, every coefficient of `alexander V` at degree `k > g` vanishes. -/
theorem coeff_alexander_eq_zero_of_gt {g : ℕ} (V : Matrix ι ι R) (h : Fintype.card ι = 2 * g)
    {k : ℤ} (hk : (g : ℤ) < k) : (alexander V).coeff k = 0 := by
  rw [alexander_eq_of_card V h, coeff_T_mul, sub_neg_eq_add]
  exact coeff_det_alexanderMatrix_gt V (by omega)

/-- For a `2g × 2g` matrix `V`, every coefficient of `alexander V` at degree `k < -g` vanishes. -/
theorem coeff_alexander_eq_zero_of_lt {g : ℕ} (V : Matrix ι ι R) (h : Fintype.card ι = 2 * g)
    {k : ℤ} (hk : k < -(g : ℤ)) : (alexander V).coeff k = 0 := by
  rw [alexander_eq_of_card V h, coeff_T_mul, sub_neg_eq_add]
  exact coeff_det_alexanderMatrix_lt V (by omega)

/-- The top coefficient `(alexander V).coeff g` of a `2g × 2g` matrix `V` equals `V.det`. -/
theorem coeff_alexander_genus {g : ℕ} (V : Matrix ι ι R) (h : Fintype.card ι = 2 * g) :
    (alexander V).coeff (g : ℤ) = V.det := by
  rw [alexander_eq_of_card V h, coeff_T_mul, sub_neg_eq_add]
  have htwo : (g : ℤ) + (g : ℤ) = (Fintype.card ι : ℤ) := by omega
  rw [htwo]; exact coeff_det_alexanderMatrix_card V

/-- The bottom coefficient `(alexander V).coeff (-g)` of a `2g × 2g` matrix `V` equals `V.det`. -/
theorem coeff_alexander_neg_genus {g : ℕ} (V : Matrix ι ι R) (h : Fintype.card ι = 2 * g) :
    (alexander V).coeff (-(g : ℤ)) = V.det := by
  rw [alexander_eq_of_card V h, coeff_T_mul, sub_neg_eq_add, neg_add_cancel,
    coeff_det_alexanderMatrix_zero, h, pow_mul, neg_one_sq, one_pow, one_mul]

/-- For a `2g × 2g` matrix `V`, `(alexander V).maxIntDegree ≤ g`. -/
theorem maxIntDegree_alexander_le {g : ℕ} (V : Matrix ι ι R) (h : Fintype.card ι = 2 * g) :
    (alexander V).maxIntDegree ≤ (g : ℤ) := by
  by_cases h0 : alexander V = 0
  · simp [h0]
  · by_contra hgt
    exact coeff_maxIntDegree_ne_zero h0 (coeff_alexander_eq_zero_of_gt V h (not_le.mp hgt))

/-- For a `2g × 2g` matrix `V`, `-(g : ℤ) ≤ (alexander V).minIntDegree`. -/
theorem neg_genus_le_minIntDegree_alexander {g : ℕ} (V : Matrix ι ι R)
    (h : Fintype.card ι = 2 * g) : -(g : ℤ) ≤ (alexander V).minIntDegree := by
  by_cases h0 : alexander V = 0
  · simp [h0]
  · by_contra hlt
    exact coeff_minIntDegree_ne_zero h0 (coeff_alexander_eq_zero_of_lt V h (not_le.mp hlt))

/-- **Crowell's degree bound**: for any `2g × 2g` matrix `V`, `alexanderBreadth V ≤ 2 * g`. -/
theorem alexanderBreadth_le_twoMul {g : ℕ} (V : Matrix ι ι R) (h : Fintype.card ι = 2 * g) :
    alexanderBreadth V ≤ 2 * g := by
  apply Int.ofNat_le.mp; rw [alexanderBreadth_def, coe_laurentBreadth]
  have hmax := maxIntDegree_alexander_le V h
  have hmin := neg_genus_le_minIntDegree_alexander V h; omega

/-- If `V` is `2g × 2g` and `V.det ≠ 0`, then `(alexander V).maxIntDegree = g`. -/
theorem maxIntDegree_alexander_eq_of_det_ne_zero {g : ℕ} {V : Matrix ι ι R}
    (h : Fintype.card ι = 2 * g) (hdet : V.det ≠ 0) :
    (alexander V).maxIntDegree = (g : ℤ) :=
  le_antisymm (maxIntDegree_alexander_le V h)
    (le_maxIntDegree_of_ne_zero (by rwa [coeff_alexander_genus V h]))

/-- If `V` is `2g × 2g` and `V.det ≠ 0`, then `(alexander V).minIntDegree = -g`. -/
theorem minIntDegree_alexander_eq_of_det_ne_zero {g : ℕ} {V : Matrix ι ι R}
    (h : Fintype.card ι = 2 * g) (hdet : V.det ≠ 0) :
    (alexander V).minIntDegree = -(g : ℤ) :=
  le_antisymm (minIntDegree_le_of_ne_zero (by rwa [coeff_alexander_neg_genus V h]))
    (neg_genus_le_minIntDegree_alexander V h)

/-- If `V` is `2g × 2g` and `V.det ≠ 0`, then `alexanderBreadth V = 2 * g`. -/
theorem alexanderBreadth_eq_twoMul_of_det_ne_zero {g : ℕ} {V : Matrix ι ι R}
    (h : Fintype.card ι = 2 * g) (hdet : V.det ≠ 0) : alexanderBreadth V = 2 * g := by
  apply Nat.cast_injective (R := ℤ)
  rw [alexanderBreadth_def, coe_laurentBreadth,
    maxIntDegree_alexander_eq_of_det_ne_zero h hdet,
    minIntDegree_alexander_eq_of_det_ne_zero h hdet]
  omega

end DegreeBound

/-! ### Knot Seifert Matrices and Algebraic Seifert Genus -/

section AlgebraicGenus

/-- A square matrix `V` is a knot Seifert matrix when its skew-symmetrization `V - Vᵀ` has
determinant `1`. -/
@[expose] def IsKnotSeifert {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι R) : Prop :=
  (V - Vᵀ).det = 1

/-- Definitional expansion of `IsKnotSeifert`. -/
theorem isKnotSeifert_def {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι R) : IsKnotSeifert V = ((V - Vᵀ).det = 1) := rfl

/-- Equational characterization of `IsKnotSeifert`. -/
theorem isKnotSeifert_iff {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι R) : IsKnotSeifert V ↔ (V - Vᵀ).det = 1 := Iff.rfl

/-- Every integral knot Seifert matrix has even dimension. -/
theorem IsKnotSeifert.even_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : IsKnotSeifert V) : Even (Fintype.card ι) := by
  have hskew : (V - Vᵀ)ᵀ = -(V - Vᵀ) := by ext i j; simp [Matrix.transpose_apply]
  have hdet : (V - Vᵀ).det = (-1 : ℤ) ^ Fintype.card ι * (V - Vᵀ).det := by
    conv_lhs => rw [← Matrix.det_transpose, hskew, Matrix.det_neg]
  rw [isKnotSeifert_iff] at hV; rw [hV, mul_one] at hdet
  rcases Nat.even_or_odd (Fintype.card ι) with hev | ⟨k, hk⟩
  · exact hev
  · rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at hdet; omega

/-- Every knot Seifert matrix over a nontrivial ring has nonzero Alexander polynomial. -/
theorem IsKnotSeifert.alexander_ne_zero {R ι : Type*} [CommRing R] [Nontrivial R] [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι R} (hV : IsKnotSeifert V) : alexander V ≠ 0 := by
  intro h0; have hev := eval₂_one_alexander V
  rw [isKnotSeifert_iff] at hV; rw [h0, map_zero, hV] at hev
  exact zero_ne_one hev

/-- Block-diagonal sum preserves `IsKnotSeifert`. -/
theorem IsKnotSeifert.fromBlocks_zero {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {V : Matrix ι ι R} {W : Matrix κ κ R}
    (hV : IsKnotSeifert V) (hW : IsKnotSeifert W) :
    IsKnotSeifert (Matrix.fromBlocks V 0 0 W) := by
  rw [isKnotSeifert_iff] at hV hW ⊢
  have hsub : Matrix.fromBlocks V 0 0 W - (Matrix.fromBlocks V 0 0 W)ᵀ =
      Matrix.fromBlocks (V - Vᵀ) 0 0 (W - Wᵀ) := by ext (i | i) (j | j) <;> simp
  rw [hsub, Matrix.det_fromBlocks_zero₂₁, hV, hW, mul_one]

/-- Permutation congruence preserves `IsKnotSeifert`. -/
theorem IsKnotSeifert.submatrix_equiv {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {V : Matrix ι ι R} (hV : IsKnotSeifert V) (e : κ ≃ ι) :
    IsKnotSeifert (V.submatrix e e) := by
  rw [isKnotSeifert_iff] at hV ⊢
  have hsub : V.submatrix e e - (V.submatrix e e)ᵀ = (V - Vᵀ).submatrix e e := rfl
  rw [hsub, Matrix.det_submatrix_equiv_self, hV]

/-- S-equivalence preserves `IsKnotSeifert`. -/
theorem SEquivalent.isKnotSeifert_iff {X Y : IntegralSquareMatrix} (h : X.SEquivalent Y) :
    IsKnotSeifert X.2 ↔ IsKnotSeifert Y.2 := by
  change (X.2 - X.2ᵀ).det = 1 ↔ (Y.2 - Y.2ᵀ).det = 1
  rw [← eval₂_one_alexander X.2, ← eval₂_one_alexander Y.2,
    IntegralSquareMatrix.SEquivalent.alexander_eq h]

/-- Elementary S-equivalence moves preserve `alexanderBreadth`. -/
theorem IsMove.alexanderBreadth_eq {X Y : IntegralSquareMatrix}
    (h : IntegralSquareMatrix.IsMove X Y) : alexanderBreadth X.2 = alexanderBreadth Y.2 := by
  simp only [alexanderBreadth_def, h.alexander_eq]

/-- S-equivalence preserves `alexanderBreadth`. -/
theorem SEquivalent.alexanderBreadth_eq {X Y : IntegralSquareMatrix} (h : X.SEquivalent Y) :
    alexanderBreadth X.2 = alexanderBreadth Y.2 := by
  simp only [alexanderBreadth_def, IntegralSquareMatrix.SEquivalent.alexander_eq h]

/-- The minimum matrix dimension in the S-equivalence class of `X : IntegralSquareMatrix`. -/
noncomputable def minSEquivSizeAlg (X : IntegralSquareMatrix) : ℕ :=
  sInf {n : ℕ | ∃ W : Matrix (Fin n) (Fin n) ℤ, X.SEquivalent ⟨n, W⟩}

/-- Definitional expansion of `minSEquivSizeAlg`. -/
theorem minSEquivSizeAlg_def (X : IntegralSquareMatrix) :
    minSEquivSizeAlg X =
      sInf {n : ℕ | ∃ W : Matrix (Fin n) (Fin n) ℤ, X.SEquivalent ⟨n, W⟩} := by
  rw [minSEquivSizeAlg]

/-- The algebraic Seifert genus of `X : IntegralSquareMatrix`, defined as
`minSEquivSizeAlg X / 2`. -/
noncomputable def algSeifertGenus (X : IntegralSquareMatrix) : ℕ :=
  minSEquivSizeAlg X / 2

/-- Definitional expansion of `algSeifertGenus`. -/
theorem algSeifertGenus_def (X : IntegralSquareMatrix) :
    algSeifertGenus X = minSEquivSizeAlg X / 2 := by
  rw [algSeifertGenus]

/-- There exists an integral square matrix of size `minSEquivSizeAlg X` S-equivalent to `X`. -/
theorem exists_sEquivalent_minSEquivSizeAlg (X : IntegralSquareMatrix) :
    ∃ W : Matrix (Fin (minSEquivSizeAlg X)) (Fin (minSEquivSizeAlg X)) ℤ,
      X.SEquivalent ⟨minSEquivSizeAlg X, W⟩ := by
  have hne : {n : ℕ | ∃ W : Matrix (Fin n) (Fin n) ℤ, X.SEquivalent ⟨n, W⟩}.Nonempty :=
    ⟨X.1, X.2, IntegralSquareMatrix.SEquivalent.refl X⟩
  exact Nat.sInf_mem hne

/-- Upper bound on `minSEquivSizeAlg X` from any S-equivalent representative `⟨n, W⟩`. -/
theorem minSEquivSizeAlg_le {X : IntegralSquareMatrix} {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℤ} (h : X.SEquivalent ⟨n, W⟩) : minSEquivSizeAlg X ≤ n :=
  Nat.sInf_le ⟨W, h⟩

/-- `minSEquivSizeAlg X` is at most the ambient dimension `X.1`. -/
theorem minSEquivSizeAlg_le_fst (X : IntegralSquareMatrix) : minSEquivSizeAlg X ≤ X.1 :=
  minSEquivSizeAlg_le (IntegralSquareMatrix.SEquivalent.refl X)

/-- `minSEquivSizeAlg X` has the same parity as `X.1`. -/
theorem minSEquivSizeAlg_mod_two (X : IntegralSquareMatrix) :
    minSEquivSizeAlg X % 2 = X.1 % 2 := by
  obtain ⟨W, hW⟩ := exists_sEquivalent_minSEquivSizeAlg X
  exact hW.size_mod_two_eq.symm

/-- `minSEquivSizeAlg X` is even if and only if `X.1` is even. -/
theorem even_minSEquivSizeAlg_iff (X : IntegralSquareMatrix) :
    Even (minSEquivSizeAlg X) ↔ Even X.1 := by
  rw [Nat.even_iff, Nat.even_iff, minSEquivSizeAlg_mod_two]

/-- When `X.1` is even, `2 * algSeifertGenus X = minSEquivSizeAlg X`. -/
theorem two_mul_algSeifertGenus_of_even {X : IntegralSquareMatrix} (hX : Even X.1) :
    2 * algSeifertGenus X = minSEquivSizeAlg X := by
  obtain ⟨k, hk⟩ := (even_minSEquivSizeAlg_iff X).mpr hX
  rw [algSeifertGenus_def, hk, show k + k = 2 * k by omega, Nat.mul_div_right _ (by decide)]

/-- S-equivalence preserves `minSEquivSizeAlg`. -/
theorem SEquivalent.minSEquivSizeAlg_eq {X Y : IntegralSquareMatrix} (h : X.SEquivalent Y) :
    minSEquivSizeAlg X = minSEquivSizeAlg Y := by
  have hset :
      {n : ℕ | ∃ W : Matrix (Fin n) (Fin n) ℤ, X.SEquivalent ⟨n, W⟩} =
        {n : ℕ | ∃ W : Matrix (Fin n) (Fin n) ℤ, Y.SEquivalent ⟨n, W⟩} := by
    ext n; exact ⟨fun ⟨W, hW⟩ ↦ ⟨W, h.symm.trans hW⟩, fun ⟨W, hW⟩ ↦ ⟨W, h.trans hW⟩⟩
  rw [minSEquivSizeAlg_def, minSEquivSizeAlg_def, hset]

/-- S-equivalence preserves `algSeifertGenus`. -/
theorem SEquivalent.algSeifertGenus_eq {X Y : IntegralSquareMatrix} (h : X.SEquivalent Y) :
    algSeifertGenus X = algSeifertGenus Y := by
  simp only [algSeifertGenus_def, SEquivalent.minSEquivSizeAlg_eq h]

/-- Upper bound `algSeifertGenus X ≤ g` from an S-equivalent `2g × 2g` representative. -/
theorem algSeifertGenus_le_of_sEquivalent {X : IntegralSquareMatrix} {g : ℕ}
    {W : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} (h : X.SEquivalent ⟨2 * g, W⟩) :
    algSeifertGenus X ≤ g := by
  have hle := minSEquivSizeAlg_le h; rw [algSeifertGenus_def]; omega

/-- If `X` is S-equivalent to a `2g × 2g` matrix `W`, then `alexanderBreadth X.2 ≤ 2 * g`. -/
theorem alexanderBreadth_le_twoMul_of_sEquivalent {X : IntegralSquareMatrix} {g : ℕ}
    {W : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} (h : X.SEquivalent ⟨2 * g, W⟩) :
    alexanderBreadth X.2 ≤ 2 * g := by
  rw [SEquivalent.alexanderBreadth_eq h]
  exact alexanderBreadth_le_twoMul W (Fintype.card_fin (2 * g))

/-- For any even-sized integral square matrix `X`, `alexanderBreadth X.2 ≤ 2 * algSeifertGenus X`.
-/
theorem alexanderBreadth_le_twoMulSeifertGenus {X : IntegralSquareMatrix} (hX : Even X.1) :
    alexanderBreadth X.2 ≤ 2 * algSeifertGenus X := by
  obtain ⟨W, hW⟩ := exists_sEquivalent_minSEquivSizeAlg X
  rw [SEquivalent.alexanderBreadth_eq hW]
  exact alexanderBreadth_le_twoMul W (by rw [Fintype.card_fin, two_mul_algSeifertGenus_of_even hX])

/-- For any knot Seifert matrix `X`, `alexanderBreadth X.2 ≤ 2 * algSeifertGenus X`. -/
theorem alexanderBreadth_le_twoMulSeifertGenus_of_isKnotSeifert {X : IntegralSquareMatrix}
    (hX : IsKnotSeifert X.2) : alexanderBreadth X.2 ≤ 2 * algSeifertGenus X :=
  alexanderBreadth_le_twoMulSeifertGenus (by simpa [Fintype.card_fin] using hX.even_card)

end AlgebraicGenus

/-! ### Connected Sum and Exact Genus Additivity -/

section ConnectedSum

/-- Connected sum (`IntegralSquareMatrix.orthogonalSum`) preserves `IsKnotSeifert`. -/
theorem IsKnotSeifert.orthogonalSum {X Y : IntegralSquareMatrix}
    (hX : IsKnotSeifert X.2) (hY : IsKnotSeifert Y.2) :
    IsKnotSeifert (IntegralSquareMatrix.orthogonalSum X Y).2 := by
  rw [IntegralSquareMatrix.orthogonalSum_snd]
  exact (hX.fromBlocks_zero hY).submatrix_equiv finSumFinEquiv.symm

/-- Multiplicativity of `alexander` under `IntegralSquareMatrix.orthogonalSum` when at least one
factor has even size. -/
theorem alexander_orthogonalSum {X Y : IntegralSquareMatrix} (hEven : Even X.1 ∨ Even Y.1) :
    alexander (IntegralSquareMatrix.orthogonalSum X Y).2 = alexander X.2 * alexander Y.2 := by
  change alexander ((Matrix.fromBlocks X.2 0 0 Y.2).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm) = _
  rw [Matrix.alexander_submatrix_equiv_self]
  exact alexander_fromBlocks_zero_of_even X.2 Y.2 (by simpa [Fintype.card_fin] using hEven)

/-- Additivity of `alexanderBreadth` under `IntegralSquareMatrix.orthogonalSum` for nonzero
Alexander polynomials when at least one factor has even size. -/
theorem alexanderBreadth_orthogonalSum {X Y : IntegralSquareMatrix}
    (hEven : Even X.1 ∨ Even Y.1) (hX : alexander X.2 ≠ 0) (hY : alexander Y.2 ≠ 0) :
    alexanderBreadth (IntegralSquareMatrix.orthogonalSum X Y).2 =
      alexanderBreadth X.2 + alexanderBreadth Y.2 := by
  rw [alexanderBreadth_def, alexander_orthogonalSum hEven]
  exact laurentBreadth_mul hX hY

/-- Unconditional subadditivity of minimal S-equivalence size under connected sum. -/
theorem minSEquivSizeAlg_orthogonalSum_le (X Y : IntegralSquareMatrix) :
    minSEquivSizeAlg (IntegralSquareMatrix.orthogonalSum X Y) ≤
      minSEquivSizeAlg X + minSEquivSizeAlg Y := by
  obtain ⟨W₁, hW₁⟩ := exists_sEquivalent_minSEquivSizeAlg X
  obtain ⟨W₂, hW₂⟩ := exists_sEquivalent_minSEquivSizeAlg Y
  exact minSEquivSizeAlg_le (IntegralSquareMatrix.SEquivalent.orthogonalSum hW₁ hW₂)

/-- Subadditivity of algebraic Seifert genus under connected sum when at least one summand has
even dimension. -/
theorem seifertGenus_connectedSum_subadditivity_alg {X Y : IntegralSquareMatrix}
    (hEven : Even X.1 ∨ Even Y.1) :
    algSeifertGenus (IntegralSquareMatrix.orthogonalSum X Y) ≤
      algSeifertGenus X + algSeifertGenus Y := by
  have hle := minSEquivSizeAlg_orthogonalSum_le X Y
  have hEvenMin : Even (minSEquivSizeAlg X) ∨ Even (minSEquivSizeAlg Y) := by
    rwa [even_minSEquivSizeAlg_iff, even_minSEquivSizeAlg_iff]
  simp only [algSeifertGenus_def]
  rcases hEvenMin with ⟨a, ha⟩ | ⟨b, hb⟩ <;> omega

/-- Subadditivity of algebraic Seifert genus under connected sum when at least one summand is a
knot Seifert matrix. -/
theorem seifertGenus_connectedSum_subadditivity_alg_of_isKnotSeifert {X Y : IntegralSquareMatrix}
    (hXY : IsKnotSeifert X.2 ∨ IsKnotSeifert Y.2) :
    algSeifertGenus (IntegralSquareMatrix.orthogonalSum X Y) ≤
      algSeifertGenus X + algSeifertGenus Y := by
  have hEven : Even X.1 ∨ Even Y.1 := by
    rcases hXY with hX | hY
    · exact Or.inl (by simpa [Fintype.card_fin] using hX.even_card)
    · exact Or.inr (by simpa [Fintype.card_fin] using hY.even_card)
  exact seifertGenus_connectedSum_subadditivity_alg hEven

private lemma alexander_ne_zero_of_alexanderBreadth_eq_twoMul {R ι : Type*} [CommRing R]
    [IsDomain R]
    [Fintype ι] [DecidableEq ι] {g : ℕ} {V : Matrix ι ι R}
    (hcard : Fintype.card ι = 2 * g) (hb : alexanderBreadth V = 2 * g) : alexander V ≠ 0 := by
  by_cases hg : g = 0
  · subst hg
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    rw [alexander_of_isEmpty]; exact one_ne_zero
  · intro h0; simp [alexanderBreadth_def, h0] at hb; omega

/-- If `V₁` (`2g₁ × 2g₁`) and `V₂` (`2g₂ × 2g₂`) over an integral domain attain their Crowell
Alexander breadth bounds `2g₁` and `2g₂`, then `fromBlocks V₁ 0 0 V₂` attains `2 * (g₁ + g₂)`. -/
theorem alexanderBreadth_fromBlocks_zero_eq_twoMul_add {R ι₁ ι₂ : Type*} [CommRing R] [IsDomain R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {g₁ g₂ : ℕ}
    {V₁ : Matrix ι₁ ι₁ R} {V₂ : Matrix ι₂ ι₂ R}
    (h₁ : Fintype.card ι₁ = 2 * g₁) (h₂ : Fintype.card ι₂ = 2 * g₂)
    (hb₁ : alexanderBreadth V₁ = 2 * g₁) (hb₂ : alexanderBreadth V₂ = 2 * g₂) :
    alexanderBreadth (Matrix.fromBlocks V₁ 0 0 V₂) = 2 * (g₁ + g₂) := by
  rw [alexanderBreadth_fromBlocks_zero (Or.inl ⟨g₁, by omega⟩)
    (alexander_ne_zero_of_alexanderBreadth_eq_twoMul h₁ hb₁)
    (alexander_ne_zero_of_alexanderBreadth_eq_twoMul h₂ hb₂), hb₁, hb₂]
  ring

/-- Any `2g × 2g` matrix `W` sharing the Alexander polynomial of `fromBlocks V₁ 0 0 V₂` (where
`V₁`, `V₂` attain their breadth bounds `2g₁`, `2g₂`) must satisfy `g₁ + g₂ ≤ g`. -/
theorem add_le_of_alexander_eq_fromBlocks {R ι₁ ι₂ κ : Type*} [CommRing R] [IsDomain R]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [DecidableEq κ]
    {g₁ g₂ g : ℕ} {V₁ : Matrix ι₁ ι₁ R} {V₂ : Matrix ι₂ ι₂ R} {W : Matrix κ κ R}
    (h₁ : Fintype.card ι₁ = 2 * g₁) (h₂ : Fintype.card ι₂ = 2 * g₂) (hW : Fintype.card κ = 2 * g)
    (hb₁ : alexanderBreadth V₁ = 2 * g₁) (hb₂ : alexanderBreadth V₂ = 2 * g₂)
    (halex : alexander W = alexander (Matrix.fromBlocks V₁ 0 0 V₂)) : g₁ + g₂ ≤ g := by
  have hB : alexanderBreadth W = 2 * (g₁ + g₂) := by
    rw [alexanderBreadth_def, halex, ← alexanderBreadth_def]
    exact alexanderBreadth_fromBlocks_zero_eq_twoMul_add h₁ h₂ hb₁ hb₂
  have hle := alexanderBreadth_le_twoMul W hW; omega

/-- **Exact algebraic Seifert genus additivity**: if `X` and `Y` are even-sized integral square
matrices attaining `alexanderBreadth X.2 = 2 * algSeifertGenus X` and
`alexanderBreadth Y.2 = 2 * algSeifertGenus Y`, then `algSeifertGenus` is additive under
`IntegralSquareMatrix.orthogonalSum`. -/
theorem seifertGenus_connectedSum_additivity_alg {X Y : IntegralSquareMatrix}
    (hX : Even X.1) (hY : Even Y.1)
    (hbX : alexanderBreadth X.2 = 2 * algSeifertGenus X)
    (hbY : alexanderBreadth Y.2 = 2 * algSeifertGenus Y) :
    algSeifertGenus (IntegralSquareMatrix.orthogonalSum X Y) =
      algSeifertGenus X + algSeifertGenus Y := by
  have hsub := seifertGenus_connectedSum_subadditivity_alg (X := X) (Y := Y) (Or.inl hX)
  obtain ⟨W₁, hW₁⟩ := exists_sEquivalent_minSEquivSizeAlg X
  obtain ⟨W₂, hW₂⟩ := exists_sEquivalent_minSEquivSizeAlg Y
  have hne₁ : alexander W₁ ≠ 0 :=
    alexander_ne_zero_of_alexanderBreadth_eq_twoMul
      (by rw [Fintype.card_fin, two_mul_algSeifertGenus_of_even hX])
      (by rw [← SEquivalent.alexanderBreadth_eq hW₁, hbX])
  have hne₂ : alexander W₂ ≠ 0 :=
    alexander_ne_zero_of_alexanderBreadth_eq_twoMul
      (by rw [Fintype.card_fin, two_mul_algSeifertGenus_of_even hY])
      (by rw [← SEquivalent.alexanderBreadth_eq hW₂, hbY])
  have hneX : alexander X.2 ≠ 0 := by
    rw [IntegralSquareMatrix.SEquivalent.alexander_eq hW₁]; exact hne₁
  have hneY : alexander Y.2 ≠ 0 := by
    rw [IntegralSquareMatrix.SEquivalent.alexander_eq hW₂]; exact hne₂
  have hBsum : alexanderBreadth (IntegralSquareMatrix.orthogonalSum X Y).2 =
      2 * (algSeifertGenus X + algSeifertGenus Y) := by
    rw [alexanderBreadth_orthogonalSum (Or.inl hX) hneX hneY, hbX, hbY]; ring
  have hle := alexanderBreadth_le_twoMulSeifertGenus (X := IntegralSquareMatrix.orthogonalSum X Y)
    (by rw [IntegralSquareMatrix.orthogonalSum_fst]; exact hX.add hY)
  omega

/-- Exact genus additivity for `2g₁ × 2g₁` and `2g₂ × 2g₂` integral matrices with nonzero
determinants. -/
theorem seifertGenus_connectedSum_additivity_of_det_ne_zero {g₁ g₂ : ℕ}
    {V₁ : Matrix (Fin (2 * g₁)) (Fin (2 * g₁)) ℤ}
    {V₂ : Matrix (Fin (2 * g₂)) (Fin (2 * g₂)) ℤ}
    (hV₁ : V₁.det ≠ 0) (hV₂ : V₂.det ≠ 0) :
    algSeifertGenus (IntegralSquareMatrix.orthogonalSum ⟨2 * g₁, V₁⟩ ⟨2 * g₂, V₂⟩) = g₁ + g₂ := by
  have hb₁ := alexanderBreadth_eq_twoMul_of_det_ne_zero (Fintype.card_fin (2 * g₁)) hV₁
  have hb₂ := alexanderBreadth_eq_twoMul_of_det_ne_zero (Fintype.card_fin (2 * g₂)) hV₂
  have hEven₁ : Even (⟨2 * g₁, V₁⟩ : IntegralSquareMatrix).1 := ⟨g₁, two_mul g₁⟩
  have hEven₂ : Even (⟨2 * g₂, V₂⟩ : IntegralSquareMatrix).1 := ⟨g₂, two_mul g₂⟩
  have hg₁ : algSeifertGenus ⟨2 * g₁, V₁⟩ = g₁ := by
    have h1 := algSeifertGenus_le_of_sEquivalent
      (IntegralSquareMatrix.SEquivalent.refl ⟨2 * g₁, V₁⟩)
    have h2 := alexanderBreadth_le_twoMulSeifertGenus hEven₁
    change alexanderBreadth V₁ ≤ _ at h2; rw [hb₁] at h2; omega
  have hg₂ : algSeifertGenus ⟨2 * g₂, V₂⟩ = g₂ := by
    have h1 := algSeifertGenus_le_of_sEquivalent
      (IntegralSquareMatrix.SEquivalent.refl ⟨2 * g₂, V₂⟩)
    have h2 := alexanderBreadth_le_twoMulSeifertGenus hEven₂
    change alexanderBreadth V₂ ≤ _ at h2; rw [hb₂] at h2; omega
  have hadd := seifertGenus_connectedSum_additivity_alg hEven₁ hEven₂
    (by change alexanderBreadth V₁ = _; rw [hb₁, hg₁])
    (by change alexanderBreadth V₂ = _; rw [hb₂, hg₂])
  rw [hadd, hg₁, hg₂]

end ConnectedSum

/-! ### Murasugi Sums and Stallings Algebraic Fibering -/

section MurasugiAndStallings

/-- The Murasugi sum (block upper-triangular Seifert matrix) of `V` and `W` coupled along `C`. -/
@[expose] def seifertMurasugiSum {R ι κ : Type*} [Zero R] (V : Matrix ι ι R) (W : Matrix κ κ R)
    (C : Matrix ι κ R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  Matrix.fromBlocks V C 0 W

/-- Definitional expansion of `seifertMurasugiSum`. -/
theorem seifertMurasugiSum_def {R ι κ : Type*} [Zero R] (V : Matrix ι ι R) (W : Matrix κ κ R)
    (C : Matrix ι κ R) : seifertMurasugiSum V W C = Matrix.fromBlocks V C 0 W := rfl

/-- The determinant of a Murasugi sum equals the product of the block determinants. -/
@[simp, grind =]
theorem det_seifertMurasugiSum {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (V : Matrix ι ι R) (W : Matrix κ κ R) (C : Matrix ι κ R) :
    (seifertMurasugiSum V W C).det = V.det * W.det := by
  rw [seifertMurasugiSum_def, Matrix.det_fromBlocks_zero₂₁]

/-- Murasugi sum preserves determinant nonvanishing over a ring without zero divisors. -/
theorem det_seifertMurasugiSum_ne_zero {R ι κ : Type*} [CommRing R] [NoZeroDivisors R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {V : Matrix ι ι R} {W : Matrix κ κ R} (hV : V.det ≠ 0) (hW : W.det ≠ 0)
    (C : Matrix ι κ R) : (seifertMurasugiSum V W C).det ≠ 0 := by
  rw [det_seifertMurasugiSum]; exact mul_ne_zero hV hW

/-- A Murasugi sum has unit determinant if and only if both summands have unit determinants. -/
theorem isUnit_det_seifertMurasugiSum_iff {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (V : Matrix ι ι R) (W : Matrix κ κ R) (C : Matrix ι κ R) :
    IsUnit (seifertMurasugiSum V W C).det ↔ IsUnit V.det ∧ IsUnit W.det := by
  rw [det_seifertMurasugiSum, IsUnit.mul_iff]

/-- A Murasugi sum is an invertible matrix if and only if both summands are invertible. -/
theorem isUnit_seifertMurasugiSum_iff {R ι κ : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (V : Matrix ι ι R) (W : Matrix κ κ R) (C : Matrix ι κ R) :
    IsUnit (seifertMurasugiSum V W C) ↔ IsUnit V ∧ IsUnit W := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_det_seifertMurasugiSum_iff,
    Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]

/-- For `2g₁ × 2g₁` and `2g₂ × 2g₂` matrices with nonzero determinants over a ring without zero
divisors, every Murasugi sum `seifertMurasugiSum V W C` has Alexander breadth `2 * (g₁ + g₂)`. -/
theorem alexanderBreadth_seifertMurasugiSum {R ι κ : Type*} [CommRing R] [NoZeroDivisors R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {g₁ g₂ : ℕ}
    {V : Matrix ι ι R} {W : Matrix κ κ R}
    (h₁ : Fintype.card ι = 2 * g₁) (h₂ : Fintype.card κ = 2 * g₂)
    (hV : V.det ≠ 0) (hW : W.det ≠ 0) (C : Matrix ι κ R) :
    alexanderBreadth (seifertMurasugiSum V W C) = 2 * (g₁ + g₂) :=
  alexanderBreadth_eq_twoMul_of_det_ne_zero (by rw [Fintype.card_sum, h₁, h₂]; ring)
    (det_seifertMurasugiSum_ne_zero hV hW C)

/-- The Stallings algebraic monodromy matrix `V⁻¹ * Vᵀ` associated to a square matrix `V`. -/
@[expose] noncomputable def stallingsMonodromy {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (V : Matrix ι ι R) : Matrix ι ι R :=
  V⁻¹ * Vᵀ

/-- Definitional expansion of `stallingsMonodromy`. -/
theorem stallingsMonodromy_def {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι R) : stallingsMonodromy V = V⁻¹ * Vᵀ := rfl

/-- When `IsUnit V.det`, `V * stallingsMonodromy V = Vᵀ`. -/
theorem mul_stallingsMonodromy {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι R} (hV : IsUnit V.det) : V * stallingsMonodromy V = Vᵀ := by
  rw [stallingsMonodromy_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv V hV, Matrix.one_mul]

/-- When `IsUnit V.det`, the Stallings monodromy matrix has determinant `1`. -/
theorem det_stallingsMonodromy {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι R} (hV : IsUnit V.det) : (stallingsMonodromy V).det = 1 := by
  have hmul : V.det * (stallingsMonodromy V).det = V.det := by
    rw [← Matrix.det_mul, mul_stallingsMonodromy hV, Matrix.det_transpose]
  exact hV.mul_left_cancel (by simpa using hmul)

/-- When `IsUnit V.det`, the Stallings monodromy matrix is a unit in `Matrix ι ι R`. -/
theorem isUnit_stallingsMonodromy {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι R} (hV : IsUnit V.det) : IsUnit (stallingsMonodromy V) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_stallingsMonodromy hV]; exact isUnit_one

/-- For any `2g × 2g` matrix `V` over a commutative ring with `IsUnit V.det`, the Laurent
characteristic polynomial of `stallingsMonodromy V` satisfies
`C V.det * (stallingsMonodromy V).charpoly.toLaurent = T g * alexander V`. -/
theorem toLaurent_charpoly_stallingsMonodromy_mul_det {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {g : ℕ} {V : Matrix ι ι R} (hcard : Fintype.card ι = 2 * g)
    (hV : IsUnit V.det) :
    C V.det * (stallingsMonodromy V).charpoly.toLaurent = T (g : ℤ) * alexander V := by
  let M := stallingsMonodromy V
  have hchar : M.charpoly.toLaurent = ((charmatrix M).map Polynomial.toLaurent).det := by
    rw [Matrix.charpoly, RingHom.map_det, RingHom.mapMatrix_apply]
  have hprod : V.map C * (charmatrix M).map Polynomial.toLaurent = alexanderMatrix V := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, alexanderMatrix_apply]
    have hent (x : ι) :
        Polynomial.toLaurent (M.charmatrix x j) =
          (if x = j then (T 1 : R[T;T⁻¹]) else 0) - C (M x j) := by
      simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, map_sub, Polynomial.toLaurent_C]
      split_ifs <;> simp [Polynomial.toLaurent_X]
    have hsplit : ∑ x : ι, (V.map C) i x * ((charmatrix M).map Polynomial.toLaurent) x j =
        (∑ x : ι, C (V i x) * (if x = j then (T 1 : R[T;T⁻¹]) else 0)) -
          ∑ x : ι, C (V i x) * C (M x j) := by
      simp only [Matrix.map_apply, hent, mul_sub, Finset.sum_sub_distrib]
    rw [hsplit]
    have h1 : ∑ x : ι, C (V i x) * (if x = j then (T 1 : R[T;T⁻¹]) else 0) =
        T 1 * C (V i j) := by
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_comm]
      · intro x _ hxj; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxj, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h2 : ∑ x : ι, C (V i x) * C (M x j) = C (V j i) := by
      have hvm := congrFun (congrFun (mul_stallingsMonodromy hV) i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at hvm
      rw [← hvm, map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [map_mul]
    rw [h1, h2]
  have hVdet : (V.map (C : R →+* R[T;T⁻¹])).det = C V.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hdet : C V.det * M.charpoly.toLaurent = (alexanderMatrix V).det := by
    rw [hchar, ← hprod, Matrix.det_mul, hVdet]
  rw [hdet, alexander_eq_of_card V hcard, ← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul]

/-- Over `ℤ`, when `IsUnit V.det` and `Fintype.card ι = 2 * g`, the Laurent characteristic
polynomial of `stallingsMonodromy V` equals `C V.det * T g * alexander V` (so it agrees with
`± T^g * alexander V`). -/
theorem toLaurent_charpoly_stallingsMonodromy_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℕ} {V : Matrix ι ι ℤ} (hcard : Fintype.card ι = 2 * g) (hV : IsUnit V.det) :
    (stallingsMonodromy V).charpoly.toLaurent = C V.det * T (g : ℤ) * alexander V := by
  have hdet_sq : V.det * V.det = 1 := by
    rcases Int.isUnit_iff.mp hV with h1 | h1 <;> simp [h1]
  have h := congrArg (C V.det * ·) (toLaurent_charpoly_stallingsMonodromy_mul_det hcard hV)
  rw [← mul_assoc, ← map_mul, hdet_sq, map_one, one_mul] at h
  simpa [mul_assoc] using h

/-- Over `ℤ`, a `2g × 2g` matrix `V` has unit determinant if and only if the `g`-th coefficient of
`alexander V` is a unit. -/
theorem isUnit_det_iff_isUnit_coeff_alexander {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (V : Matrix ι ι ℤ) (hcard : Fintype.card ι = 2 * g) :
    IsUnit V.det ↔ IsUnit ((alexander V).coeff (g : ℤ)) := by
  rw [coeff_alexander_genus V hcard]

/-- Over `ℤ`, a `2g × 2g` matrix `V` has unit determinant if and only if `alexander V` has
extremal degrees `g` and `-g` with unit leading and trailing coefficients. -/
theorem isUnit_det_iff_maxIntDegree_and_unit_coeffs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℕ} (V : Matrix ι ι ℤ) (hcard : Fintype.card ι = 2 * g) :
    IsUnit V.det ↔
      (alexander V).maxIntDegree = (g : ℤ) ∧
      (alexander V).minIntDegree = -(g : ℤ) ∧
      IsUnit (alexander V).leadingCoeff ∧
      IsUnit (alexander V).trailingCoeff := by
  constructor
  · intro hdet
    have hmax := maxIntDegree_alexander_eq_of_det_ne_zero hcard hdet.ne_zero
    have hmin := minIntDegree_alexander_eq_of_det_ne_zero hcard hdet.ne_zero
    refine ⟨hmax, hmin, ?_, ?_⟩
    · rw [leadingCoeff_def, hmax, coeff_alexander_genus V hcard]; exact hdet
    · rw [trailingCoeff_def, hmin, coeff_alexander_neg_genus V hcard]; exact hdet
  · rintro ⟨hmax, _, hlead, _⟩
    rw [leadingCoeff_def, hmax, coeff_alexander_genus V hcard] at hlead; exact hlead

/-- **Stallings algebraic fibering criterion**: for any `2g × 2g` integral matrix `V`,
unimodularity of `det V` (`V.det = ±1`), invertibility of `V`, unit top coefficient
`(alexander V).coeff g`, and full degree span `[-g, g]` with unit leading and trailing
coefficients are all equivalent. -/
theorem monicSeifertMatrix_invertible_fiberedCriterion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℕ} (V : Matrix ι ι ℤ) (hcard : Fintype.card ι = 2 * g) :
    List.TFAE [
      IsUnit V.det,
      V.det = 1 ∨ V.det = -1,
      IsUnit V,
      IsUnit ((alexander V).coeff (g : ℤ)),
      (alexander V).maxIntDegree = (g : ℤ) ∧
        (alexander V).minIntDegree = -(g : ℤ) ∧
        IsUnit (alexander V).leadingCoeff ∧
        IsUnit (alexander V).trailingCoeff
    ] := by
  tfae_have 1 ↔ 2 := Int.isUnit_iff
  tfae_have 1 ↔ 3 := (Matrix.isUnit_iff_isUnit_det (A := V)).symm
  tfae_have 1 ↔ 4 := isUnit_det_iff_isUnit_coeff_alexander V hcard
  tfae_have 1 ↔ 5 := isUnit_det_iff_maxIntDegree_and_unit_coeffs V hcard
  tfae_finish

/-- Summary of the Stallings monodromy matrix `V⁻¹ * Vᵀ` when `V` is unimodular. -/
theorem stallingsMonodromy_spec_of_isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ}
    {V : Matrix ι ι ℤ} (hcard : Fintype.card ι = 2 * g) (hV : IsUnit V.det) :
    (V.det = 1 ∨ V.det = -1) ∧
    (stallingsMonodromy V).det = 1 ∧
    IsUnit (stallingsMonodromy V) ∧
    (stallingsMonodromy V).charpoly.toLaurent = C V.det * T (g : ℤ) * alexander V :=
  ⟨Int.isUnit_iff.mp hV, det_stallingsMonodromy hV, isUnit_stallingsMonodromy hV,
    toLaurent_charpoly_stallingsMonodromy_int hcard hV⟩

end MurasugiAndStallings

/-! ### Concrete Non-Vacuous Witnesses -/

section Witnesses

/-- The trefoil Seifert matrix satisfies `IsKnotSeifert`. -/
theorem isKnotSeifert_trefoilSeifertMatrix : IsKnotSeifert trefoilSeifertMatrix :=
  det_sub_transpose_trefoilSeifertMatrix

/-- The trefoil Seifert matrix has determinant `1`. -/
theorem det_trefoilSeifertMatrix : trefoilSeifertMatrix.det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [trefoilSeifertMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- The trefoil Seifert matrix has unit determinant. -/
theorem isUnit_det_trefoilSeifertMatrix : IsUnit trefoilSeifertMatrix.det := by
  rw [det_trefoilSeifertMatrix]; exact isUnit_one

/-- The trefoil Seifert matrix has Alexander breadth `2`. -/
theorem alexanderBreadth_trefoilSeifertMatrix : alexanderBreadth trefoilSeifertMatrix = 2 :=
  alexanderBreadth_eq_twoMul_of_det_ne_zero (g := 1) (Fintype.card_fin 2)
    (by rw [det_trefoilSeifertMatrix]; decide)

/-- The trefoil Seifert matrix has algebraic Seifert genus `1`. -/
theorem algSeifertGenus_trefoilSeifertMatrix : algSeifertGenus ⟨2, trefoilSeifertMatrix⟩ = 1 := by
  have hle : algSeifertGenus ⟨2, trefoilSeifertMatrix⟩ ≤ 1 :=
    algSeifertGenus_le_of_sEquivalent (IntegralSquareMatrix.SEquivalent.refl _)
  have hge := alexanderBreadth_le_twoMulSeifertGenus_of_isKnotSeifert
    (X := ⟨2, trefoilSeifertMatrix⟩) isKnotSeifert_trefoilSeifertMatrix
  change alexanderBreadth trefoilSeifertMatrix ≤ _ at hge
  rw [alexanderBreadth_trefoilSeifertMatrix] at hge; omega

/-- The trefoil Stallings monodromy matrix has determinant `1` and characteristic Laurent
polynomial `T 2 - T 1 + 1`. -/
theorem stallingsMonodromy_trefoilSeifertMatrix :
    (stallingsMonodromy trefoilSeifertMatrix).det = 1 ∧
    (stallingsMonodromy trefoilSeifertMatrix).charpoly.toLaurent = T 2 - T 1 + 1 := by
  have h := stallingsMonodromy_spec_of_isUnit_det (g := 1) (Fintype.card_fin 2)
    isUnit_det_trefoilSeifertMatrix
  refine ⟨h.2.1, ?_⟩
  rw [h.2.2.2, det_trefoilSeifertMatrix, alexander_trefoilSeifertMatrix]
  have hC1 : (C (1 : ℤ) : ℤ[T;T⁻¹]) = 1 := map_one C
  have hTg : (T ((1 : ℕ) : ℤ) : ℤ[T;T⁻¹]) = T 1 := by simp
  have hT1 : (T 1 : ℤ[T;T⁻¹]) * T 1 = T 2 := by rw [← T_add]; norm_num
  have hT0 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  rw [hC1, hTg, one_mul]; linear_combination hT1 + hT0

/-- The figure-eight Seifert matrix satisfies `IsKnotSeifert`. -/
theorem isKnotSeifert_figureEightSeifertMatrix : IsKnotSeifert figureEightSeifertMatrix :=
  det_sub_transpose_figureEightSeifertMatrix

/-- The figure-eight Seifert matrix has determinant `-1`. -/
theorem det_figureEightSeifertMatrix : figureEightSeifertMatrix.det = -1 := by
  rw [Matrix.det_fin_two]
  simp only [figureEightSeifertMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- The figure-eight Seifert matrix has unit determinant. -/
theorem isUnit_det_figureEightSeifertMatrix : IsUnit figureEightSeifertMatrix.det := by
  rw [det_figureEightSeifertMatrix]; exact isUnit_one.neg

/-- The figure-eight Seifert matrix has Alexander breadth `2`. -/
theorem alexanderBreadth_figureEightSeifertMatrix :
    alexanderBreadth figureEightSeifertMatrix = 2 :=
  alexanderBreadth_eq_twoMul_of_det_ne_zero (g := 1) (Fintype.card_fin 2)
    (by rw [det_figureEightSeifertMatrix]; decide)

/-- The figure-eight Seifert matrix has algebraic Seifert genus `1`. -/
theorem algSeifertGenus_figureEightSeifertMatrix :
    algSeifertGenus ⟨2, figureEightSeifertMatrix⟩ = 1 := by
  have hle : algSeifertGenus ⟨2, figureEightSeifertMatrix⟩ ≤ 1 :=
    algSeifertGenus_le_of_sEquivalent (IntegralSquareMatrix.SEquivalent.refl _)
  have hge := alexanderBreadth_le_twoMulSeifertGenus_of_isKnotSeifert
    (X := ⟨2, figureEightSeifertMatrix⟩) isKnotSeifert_figureEightSeifertMatrix
  change alexanderBreadth figureEightSeifertMatrix ≤ _ at hge
  rw [alexanderBreadth_figureEightSeifertMatrix] at hge; omega

/-- The figure-eight Stallings monodromy matrix has determinant `1` and characteristic Laurent
polynomial `T 2 - 3 * T 1 + 1`. -/
theorem stallingsMonodromy_figureEightSeifertMatrix :
    (stallingsMonodromy figureEightSeifertMatrix).det = 1 ∧
    (stallingsMonodromy figureEightSeifertMatrix).charpoly.toLaurent = T 2 - 3 * T 1 + 1 := by
  have h := stallingsMonodromy_spec_of_isUnit_det (g := 1) (Fintype.card_fin 2)
    isUnit_det_figureEightSeifertMatrix
  refine ⟨h.2.1, ?_⟩
  rw [h.2.2.2, det_figureEightSeifertMatrix, alexander_figureEightSeifertMatrix]
  have hC1 : (C (-1 : ℤ) : ℤ[T;T⁻¹]) = -1 := by simp
  have hTg : (T ((1 : ℕ) : ℤ) : ℤ[T;T⁻¹]) = T 1 := by simp
  have hT1 : (T 1 : ℤ[T;T⁻¹]) * T 1 = T 2 := by rw [← T_add]; norm_num
  have hT0 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  rw [hC1, hTg]; linear_combination hT1 + hT0

/-- The stevedore Seifert matrix satisfies `IsKnotSeifert`. -/
theorem isKnotSeifert_stevedoreSeifertMatrix : IsKnotSeifert stevedoreSeifertMatrix :=
  det_sub_transpose_stevedoreSeifertMatrix

/-- The stevedore Seifert matrix has determinant `-2`. -/
theorem det_stevedoreSeifertMatrix : stevedoreSeifertMatrix.det = -2 := by
  rw [Matrix.det_fin_two]
  simp only [stevedoreSeifertMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- The stevedore Seifert matrix has Alexander breadth `2`. -/
theorem alexanderBreadth_stevedoreSeifertMatrix : alexanderBreadth stevedoreSeifertMatrix = 2 :=
  alexanderBreadth_eq_twoMul_of_det_ne_zero (g := 1) (Fintype.card_fin 2)
    (by rw [det_stevedoreSeifertMatrix]; decide)

/-- The stevedore Seifert matrix has algebraic Seifert genus `1`. -/
theorem algSeifertGenus_stevedoreSeifertMatrix :
    algSeifertGenus ⟨2, stevedoreSeifertMatrix⟩ = 1 := by
  have hle : algSeifertGenus ⟨2, stevedoreSeifertMatrix⟩ ≤ 1 :=
    algSeifertGenus_le_of_sEquivalent (IntegralSquareMatrix.SEquivalent.refl _)
  have hge := alexanderBreadth_le_twoMulSeifertGenus_of_isKnotSeifert
    (X := ⟨2, stevedoreSeifertMatrix⟩) isKnotSeifert_stevedoreSeifertMatrix
  change alexanderBreadth stevedoreSeifertMatrix ≤ _ at hge
  rw [alexanderBreadth_stevedoreSeifertMatrix] at hge; omega

/-- The stevedore Seifert matrix is not unimodular (`¬ IsUnit det`), hence fails Stallings's
algebraic fibering criterion. -/
theorem not_isUnit_det_stevedoreSeifertMatrix : ¬ IsUnit stevedoreSeifertMatrix.det := by
  rw [det_stevedoreSeifertMatrix, Int.isUnit_iff]; omega

/-- The stevedore Seifert matrix is not invertible over `ℤ`. -/
theorem not_isUnit_stevedoreSeifertMatrix : ¬ IsUnit stevedoreSeifertMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det]; exact not_isUnit_det_stevedoreSeifertMatrix

/-- The top coefficient `(alexander stevedoreSeifertMatrix).coeff 1` is `-2`, not a unit. -/
theorem not_isUnit_coeff_alexander_stevedoreSeifertMatrix :
    ¬ IsUnit ((alexander stevedoreSeifertMatrix).coeff 1) := by
  have h := coeff_alexander_genus stevedoreSeifertMatrix (g := 1) (Fintype.card_fin 2)
  simp only [Nat.cast_one] at h; rw [h]; exact not_isUnit_det_stevedoreSeifertMatrix

/-- The `2 × 2` zero matrix is not a knot Seifert matrix. -/
theorem not_isKnotSeifert_zero_fin_two : ¬ IsKnotSeifert (0 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [isKnotSeifert_iff]; simp

/-- The `2 × 2` zero matrix has `alexander = 0`. -/
theorem alexander_zero_fin_two : alexander (0 : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by
  rw [alexander_def]
  have hmat : alexanderMatrix (0 : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by
    ext i j; simp [alexanderMatrix_apply]
  rw [hmat, Matrix.det_zero, mul_zero]

/-- The `2 × 2` zero matrix has `alexanderBreadth = 0`. -/
theorem alexanderBreadth_zero_fin_two : alexanderBreadth (0 : Matrix (Fin 2) (Fin 2) ℤ) = 0 :=
  alexanderBreadth_zero

/-- The `2 × 2` zero matrix has algebraic Seifert genus `1` (strictly larger than
`alexanderBreadth / 2 = 0`). -/
theorem algSeifertGenus_zero_fin_two :
    algSeifertGenus ⟨2, (0 : Matrix (Fin 2) (Fin 2) ℤ)⟩ = 1 := by
  have hle : algSeifertGenus ⟨2, (0 : Matrix (Fin 2) (Fin 2) ℤ)⟩ ≤ 1 :=
    algSeifertGenus_le_of_sEquivalent (IntegralSquareMatrix.SEquivalent.refl _)
  have hne0 : minSEquivSizeAlg ⟨2, (0 : Matrix (Fin 2) (Fin 2) ℤ)⟩ ≠ 0 := by
    intro h0
    obtain ⟨W, hW⟩ := exists_sEquivalent_minSEquivSizeAlg ⟨2, (0 : Matrix (Fin 2) (Fin 2) ℤ)⟩
    have halex := IntegralSquareMatrix.SEquivalent.alexander_eq hW
    change alexander (0 : Matrix (Fin 2) (Fin 2) ℤ) = alexander W at halex
    have : IsEmpty (Fin (minSEquivSizeAlg ⟨2, (0 : Matrix (Fin 2) (Fin 2) ℤ)⟩)) :=
      Fintype.card_eq_zero_iff.mp (by simp [h0])
    rw [alexander_zero_fin_two, alexander_of_isEmpty W] at halex
    exact zero_ne_one halex
  obtain ⟨k, hk⟩ :=
    (even_minSEquivSizeAlg_iff ⟨2, (0 : Matrix (Fin 2) (Fin 2) ℤ)⟩).mpr ⟨1, by decide⟩
  rw [algSeifertGenus_def, hk, show k + k = 2 * k by omega,
    Nat.mul_div_right _ (by decide)] at hle ⊢
  omega

/-- Concrete connected-sum additivity: the connected sum of the trefoil and figure-eight Seifert
matrices has algebraic Seifert genus `2`. -/
theorem algSeifertGenus_orthogonalSum_trefoil_figureEight :
    algSeifertGenus
      (IntegralSquareMatrix.orthogonalSum ⟨2, trefoilSeifertMatrix⟩
        ⟨2, figureEightSeifertMatrix⟩) = 2 :=
  seifertGenus_connectedSum_additivity_of_det_ne_zero (g₁ := 1) (g₂ := 1)
    (by rw [det_trefoilSeifertMatrix]; decide)
    (by rw [det_figureEightSeifertMatrix]; decide)

/-- Concrete Murasugi-sum witness with nonzero coupling block `1`: determinant `-1` and Alexander
breadth `4`. -/
theorem murasugiSum_trefoil_figureEight_witness :
    (seifertMurasugiSum trefoilSeifertMatrix figureEightSeifertMatrix
      (1 : Matrix (Fin 2) (Fin 2) ℤ)).det = -1 ∧
    alexanderBreadth (seifertMurasugiSum trefoilSeifertMatrix figureEightSeifertMatrix
      (1 : Matrix (Fin 2) (Fin 2) ℤ)) = 4 := by
  refine ⟨?_, ?_⟩
  · rw [det_seifertMurasugiSum, det_trefoilSeifertMatrix, det_figureEightSeifertMatrix]; norm_num
  · exact alexanderBreadth_seifertMurasugiSum (g₁ := 1) (g₂ := 1)
      (Fintype.card_fin 2) (Fintype.card_fin 2)
      (by rw [det_trefoilSeifertMatrix]; decide)
      (by rw [det_figureEightSeifertMatrix]; decide) 1

end Witnesses

end KnotTheory.CrowellBlochRossoJones
