module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Monotone.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Spherical Whittaker Functions on Diagonal Tori and Laurent Schur Polynomials

This module develops the explicit evaluation of normalized unramified class-1 Whittaker functions
on diagonal torus matrices of the general linear group over a non-Archimedean local field via Weyl
bialternant determinants, Laurent Schur functions, and the Borel modulus half-character, following
T. Shintani (1976, *Proc. Japan Acad.* 52, 180-182, Theorem 1), D. Bump (1997, *Automorphic Forms
and Representations*, Cambridge Studies in Advanced Mathematics 55, Theorem 4.6.5), W. Casselman
and J. Shalika (1980, *Compositio Math.* 41), and I. G. Macdonald (1995, *Symmetric Functions and
Hall Polynomials*, 2nd ed., Chapter I, Section 3):

1. **Dominant coweights, contragredient duality, staircase shifts, and Satake Vandermonde**:
   Dominant coweights $f_0 \ge \dots \ge f_{n-1}$, contragredient involution $f^\vee$, fundamental
   exterior coweights $\omega_r$, Weyl staircase $\rho_n$, regular Satake tuples, and the Satake
   Vandermonde product $\Delta(\alpha) = \prod_{i < j} (\alpha_i - \alpha_j)$.
2. **Laurent monomials, Weyl bialternant determinants, and Laurent Schur functions**:
   Weyl's denominator identity $a_{\rho_n}(\alpha) = \Delta(\alpha)$, $S_n$-invariance of
   $s_f(\alpha)$, central-shift homogeneity, contragredient duality, staircase product
   factorization $s_{\rho_n}(\alpha) = \prod_{i < j} (\alpha_i + \alpha_j)$, fundamental exterior
   evaluation $s_{\omega_r}(\alpha) = e_r(\alpha)$, minuscule trace, and rank-$2$ geometric sums.
3. **Borel modulus half-character, diagonal torus matrices, and Shintani's Whittaker formula**:
   Positive-root pairing $\sum_{i < j} (f_i - f_j) = \sum_i (n - 1 - 2i) f_i$, Borel half-modulus,
   invertible diagonal torus matrices, Shintani's spherical Whittaker evaluation, conductor shifts,
   admissible specifications, closed rational values in ranks $2$ and $3$, and sharpness results.

## References

* T. Shintani, *Proc. Japan Acad.* **52** (1976), 180-182, Theorem 1.
* D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997, Theorem 4.6.5.
* W. Casselman and J. Shalika, *Compositio Math.* **41** (1980), 207-231.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford, 1995, Ch. I, Sec. 3.
-/

@[expose] public section

universe u

namespace RepresentationTheory.PAdicGroups.DiagonalSchurWhittaker

/-! ### 1. Dominant Coweights, Contragredient Involution, Staircase, and Satake Vandermonde -/

/-- Dominant integral coweight `f 0 ≥ f 1 ≥ ⋯ ≥ f (n - 1)` of the diagonal torus of `GL_n`. -/
def IsDominantCoweight {n : ℕ} (f : Fin n → ℤ) : Prop := Antitone f

/-- Strict-index characterization of dominant coweights: `f j ≤ f i` whenever `i < j`. -/
theorem isDominantCoweight_iff {n : ℕ} {f : Fin n → ℤ} :
    IsDominantCoweight f ↔ ∀ i j : Fin n, i < j → f j ≤ f i := by
  refine ⟨fun hf i j hij => hf (le_of_lt hij), fun h i j hij => ?_⟩
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact h i j hlt
  · exact le_rfl

private theorem isDominant_two {f : Fin 2 → ℤ} (hf : f 1 ≤ f 0) : IsDominantCoweight f := by
  rw [isDominantCoweight_iff]
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact False.elim (lt_irrefl 0 hij)
    · exact hf
  · fin_cases j
    · exact False.elim (not_lt_of_ge (by decide) hij)
    · exact False.elim (lt_irrefl 1 hij)

/-- The zero coweight of `GL_n` is dominant. -/
theorem isDominantCoweight_zero {n : ℕ} : IsDominantCoweight (0 : Fin n → ℤ) :=
  fun _ _ _ => le_rfl

/-- Dominant coweights are closed under pointwise addition. -/
theorem isDominantCoweight_add {n : ℕ} {f g : Fin n → ℤ}
    (hf : IsDominantCoweight f) (hg : IsDominantCoweight g) : IsDominantCoweight (f + g) :=
  Antitone.add hf hg

/-- Scaling a dominant coweight by a nonnegative integer preserves dominance. -/
theorem isDominantCoweight_zsmul_nonneg {n : ℕ} {f : Fin n → ℤ} {c : ℤ}
    (hc : 0 ≤ c) (hf : IsDominantCoweight f) : IsDominantCoweight (c • f) :=
  fun _ _ hij => mul_le_mul_of_nonneg_left (hf hij) hc

/-- Shifting all entries of a dominant coweight by a constant integer preserves dominance. -/
theorem isDominantCoweight_shift_const {n : ℕ} {f : Fin n → ℤ} (c : ℤ)
    (hf : IsDominantCoweight f) : IsDominantCoweight (fun i => f i + c) :=
  fun _ _ hij => add_le_add_left (hf hij) c

/-- Contragredient coweight `f^\vee`, defined by `i ↦ -f (n - 1 - i)`. -/
def dualCoweight {n : ℕ} (f : Fin n → ℤ) : Fin n → ℤ := fun i => -f (Fin.rev i)

/-- Contragredient coweight duality is an involution. -/
@[scoped simp]
theorem dualCoweight_involutive {n : ℕ} (f : Fin n → ℤ) :
    dualCoweight (dualCoweight f) = f := by
  ext i
  simp [dualCoweight, Fin.rev_rev]

/-- The contragredient of the zero coweight is zero. -/
@[scoped simp]
theorem dualCoweight_zero {n : ℕ} : dualCoweight (0 : Fin n → ℤ) = 0 := by
  ext i
  simp [dualCoweight]

/-- Contragredient involution preserves dominance of coweights. -/
theorem isDominantCoweight_dual {n : ℕ} {f : Fin n → ℤ} (hf : IsDominantCoweight f) :
    IsDominantCoweight (dualCoweight f) := by
  intro i j hij
  simp only [dualCoweight, neg_le_neg_iff]
  apply hf
  rw [Fin.le_iff_val_le_val] at hij ⊢
  dsimp [Fin.rev]
  omega

/-- The `r`-th fundamental exterior coweight `(1, ..., 1, 0, ..., 0)` of `GL_n`. -/
def fundamentalCoweight (n r : ℕ) : Fin n → ℤ := fun i => if (i : ℕ) < r then 1 else 0

/-- The first fundamental (minuscule) coweight `(1, 0, ..., 0)` of `GL_n`. -/
def minusculeCoweight (n : ℕ) : Fin n → ℤ := fun i => if (i : ℕ) = 0 then 1 else 0

/-- Every fundamental exterior coweight is dominant. -/
theorem isDominant_fundamentalCoweight (n r : ℕ) :
    IsDominantCoweight (fundamentalCoweight n r) := by
  intro i j hij
  rw [Fin.le_iff_val_le_val] at hij
  dsimp [fundamentalCoweight]
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · norm_num
  · exact le_rfl

/-- The minuscule coweight coincides with the first fundamental coweight `r = 1`. -/
theorem minuscule_eq_fundamental_one (n : ℕ) :
    minusculeCoweight n = fundamentalCoweight n 1 := by
  ext i
  dsimp [minusculeCoweight, fundamentalCoweight]
  have hiff : ((i : ℕ) = 0) ↔ ((i : ℕ) < 1) := by omega
  simp only [hiff]

/-- The minuscule coweight `(1, 0, ..., 0)` is dominant in every rank. -/
theorem isDominant_minusculeCoweight (n : ℕ) : IsDominantCoweight (minusculeCoweight n) :=
  minuscule_eq_fundamental_one n ▸ isDominant_fundamentalCoweight n 1

/-- The `0`-th fundamental coweight is the zero coweight. -/
@[scoped simp]
theorem fundamentalCoweight_zero (n : ℕ) : fundamentalCoweight n 0 = 0 := by
  ext i
  simp [fundamentalCoweight]

/-- The `n`-th fundamental coweight is the constant central coweight `(1, ..., 1)`. -/
theorem fundamentalCoweight_self (n : ℕ) : fundamentalCoweight n n = fun _ => 1 := by
  ext i
  simp [fundamentalCoweight, i.isLt]

/-- The Weyl staircase shift `ρ_n(i) = n - 1 - i` appearing in Weyl's bialternant numerator. -/
def rhoStaircase (n : ℕ) (i : Fin n) : ℤ := (n : ℤ) - 1 - (i : ℕ)

/-- Reversing the index in `rhoStaircase n` yields the raw coordinate `(i : ℕ)`. -/
theorem rhoStaircase_rev {n : ℕ} (i : Fin n) : rhoStaircase n (Fin.rev i) = (i : ℕ) := by
  dsimp [rhoStaircase, Fin.rev]
  have hi : (i : ℕ) < n := i.isLt
  omega

private theorem rhoStaircase_eq_natCast_rev {n : ℕ} (i : Fin n) :
    rhoStaircase n i = ((i.rev : ℕ) : ℤ) := by
  dsimp [rhoStaircase, Fin.rev]
  have hi : (i : ℕ) < n := i.isLt
  omega

/-- The Weyl staircase `rhoStaircase n` is strictly decreasing. -/
theorem strictAnti_rhoStaircase (n : ℕ) : StrictAnti (rhoStaircase n) := by
  intro i j hij
  rw [Fin.lt_def] at hij
  dsimp [rhoStaircase]
  omega

/-- The Weyl staircase `rhoStaircase n` is a dominant coweight. -/
theorem isDominant_rhoStaircase (n : ℕ) : IsDominantCoweight (rhoStaircase n) :=
  (strictAnti_rhoStaircase n).antitone

/-- Adding `rhoStaircase n` to any dominant coweight produces a strictly decreasing tuple. -/
theorem strictAnti_add_rhoStaircase {n : ℕ} {f : Fin n → ℤ} (hf : IsDominantCoweight f) :
    StrictAnti (f + rhoStaircase n) := by
  intro i j hij
  have h1 : f j ≤ f i := hf (le_of_lt hij)
  have h2 : rhoStaircase n j < rhoStaircase n i := strictAnti_rhoStaircase n hij
  dsimp
  omega

/-- Invertible Satake tuple `alpha : Fin n → Kˣ` is regular when its entries are distinct. -/
def IsRegularSatake {n : ℕ} {K : Type u} [Field K] (alpha : Fin n → Kˣ) : Prop :=
  ∀ i j : Fin n, i ≠ j → alpha i ≠ alpha j

/-- Regularity of a Satake tuple is equivalent to injectivity of `alpha : Fin n → Kˣ`. -/
theorem isRegularSatake_iff_injective {n : ℕ} {K : Type u} [Field K] {alpha : Fin n → Kˣ} :
    IsRegularSatake alpha ↔ Function.Injective alpha := by
  refine ⟨fun hreg i j heq => ?_, fun hinj _ _ hne heq => hne (hinj heq)⟩
  by_contra hne
  exact hreg i j hne heq

/-- Permuting a regular Satake tuple by `w ∈ S_n` preserves regularity. -/
theorem isRegularSatake_comp_perm {n : ℕ} {K : Type u} [Field K]
    {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha) (w : Equiv.Perm (Fin n)) :
    IsRegularSatake (alpha ∘ ⇑w) :=
  fun i j hij => hreg (w i) (w j) (w.injective.ne hij)

/-- Pointwise inversion preserves regularity of Satake parameter tuples. -/
theorem isRegularSatake_inv {n : ℕ} {K : Type u} [Field K]
    {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha) :
    IsRegularSatake (fun i => alpha i ^ (-1 : ℤ)) := by
  intro i j hij heq
  simp only [zpow_neg_one] at heq
  exact hreg i j hij (inv_injective heq)

/-- The Satake Vandermonde product `Δ(α) = ∏_{i < j} (α_i - α_j)`. -/
def satakeVandermonde {n : ℕ} {K : Type u} [Field K] (alpha : Fin n → Kˣ) : K :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((alpha i : K) - (alpha j : K))

private theorem satakeVandermonde_two {K : Type u} [Field K] (alpha : Fin 2 → Kˣ) :
    satakeVandermonde alpha = (alpha 0 : K) - (alpha 1 : K) := by
  unfold satakeVandermonde
  rw [Fin.prod_univ_two]
  have hI0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
  have hI1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
  rw [hI0, hI1, Finset.prod_singleton, Finset.prod_empty, mul_one]

private theorem prod_Ioi_three {R : Type*} [CommMonoid R] (g : Fin 3 → Fin 3 → R) :
    (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i, g i j) = g 0 1 * g 0 2 * g 1 2 := by
  rw [Fin.prod_univ_three]
  have hI0 : (Finset.Ioi (0 : Fin 3)) = {1, 2} := by decide
  have hI1 : (Finset.Ioi (1 : Fin 3)) = {2} := by decide
  have hI2 : (Finset.Ioi (2 : Fin 3)) = ∅ := by decide
  rw [hI0, hI1, hI2, Finset.prod_pair (by decide), Finset.prod_singleton, Finset.prod_empty,
    mul_one]

private theorem satakeVandermonde_eq_projDet {n : ℕ} {K : Type u} [Field K]
    (alpha : Fin n → Kˣ) :
    satakeVandermonde alpha =
      (Matrix.projVandermonde (fun _ : Fin n => (1 : K)) (fun k => (alpha k : K))).det := by
  rw [Matrix.det_projVandermonde]
  simp [satakeVandermonde]

/-- The Satake Vandermonde product `Δ(α)` is nonzero if and only if `α` is regular. -/
theorem satakeVandermonde_ne_zero_iff {n : ℕ} {K : Type u} [Field K] {alpha : Fin n → Kˣ} :
    satakeVandermonde alpha ≠ 0 ↔ IsRegularSatake alpha := by
  unfold satakeVandermonde IsRegularSatake
  simp_rw [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left, Finset.mem_Ioi,
    sub_ne_zero, ne_eq, Units.ext_iff]
  refine ⟨fun h i j hij => ?_, fun h i j hlt => h i j (ne_of_lt hlt)⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt
  · exact Ne.symm (h j i hgt)

/-- Nonvanishing of `satakeVandermonde alpha` for any regular Satake tuple. -/
theorem satakeVandermonde_ne_zero {n : ℕ} {K : Type u} [Field K]
    {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha) : satakeVandermonde alpha ≠ 0 :=
  satakeVandermonde_ne_zero_iff.mpr hreg

/-- Full Weyl-group skew-symmetry of `satakeVandermonde`: `Δ(α ∘ w) = sign(w) · Δ(α)`. -/
theorem satakeVandermonde_comp_perm {n : ℕ} {K : Type u} [Field K]
    (alpha : Fin n → Kˣ) (w : Equiv.Perm (Fin n)) :
    satakeVandermonde (alpha ∘ ⇑w) =
      ((Equiv.Perm.sign w : ℤ) : K) * satakeVandermonde alpha := by
  rw [satakeVandermonde_eq_projDet, satakeVandermonde_eq_projDet]
  have hcomp :
      Matrix.projVandermonde (fun _ : Fin n => (1 : K)) (fun k => ((alpha ∘ ⇑w) k : K)) =
        (Matrix.projVandermonde (fun _ : Fin n => (1 : K))
          (fun k => (alpha k : K))).submatrix w id := rfl
  rw [hcomp, Matrix.det_permute]

/-! ### 2. Laurent Monomials, Weyl Bialternant Determinant, and Laurent Schur Functions -/

/-- The Laurent monomial `α^m = ∏_i α_i^{m_i}` evaluated at invertible Satake parameters. -/
def laurentMonom {n : ℕ} {K : Type u} [Field K] (m : Fin n → ℤ) (alpha : Fin n → Kˣ) : K :=
  ∏ i : Fin n, ((alpha i ^ m i : Kˣ) : K)

/-- The zero-exponent Laurent monomial evaluates to `1`. -/
@[scoped simp]
theorem laurentMonom_zero {n : ℕ} {K : Type u} [Field K] (alpha : Fin n → Kˣ) :
    laurentMonom 0 alpha = 1 := by simp [laurentMonom]

/-- Multiplicativity of Laurent monomials in the exponent coweight. -/
theorem laurentMonom_add {n : ℕ} {K : Type u} [Field K]
    (m₁ m₂ : Fin n → ℤ) (alpha : Fin n → Kˣ) :
    laurentMonom (m₁ + m₂) alpha = laurentMonom m₁ alpha * laurentMonom m₂ alpha := by
  unfold laurentMonom
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp
  rw [zpow_add, Units.val_mul]

/-- Every Laurent monomial in invertible Satake parameters is nonzero. -/
theorem laurentMonom_ne_zero {n : ℕ} {K : Type u} [Field K]
    (m : Fin n → ℤ) (alpha : Fin n → Kˣ) : laurentMonom m alpha ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _

/-- Weyl-group equivariance of Laurent monomials under permutation of Satake parameters. -/
theorem laurentMonom_comp_perm {n : ℕ} {K : Type u} [Field K]
    (m : Fin n → ℤ) (alpha : Fin n → Kˣ) (w : Equiv.Perm (Fin n)) :
    laurentMonom m (alpha ∘ ⇑w) = laurentMonom (m ∘ ⇑w.symm) alpha := by
  unfold laurentMonom
  rw [← Equiv.prod_comp w (fun j => ((alpha j ^ (m ∘ ⇑w.symm) j : Kˣ) : K))]
  exact Finset.prod_congr rfl fun _ _ => by simp

/-- The `n × n` Weyl bialternant matrix with `(k, i)`-entry `α_k^{f_i + ρ_n(i)}`. -/
def bialternantMatrix {n : ℕ} {K : Type u} [Field K]
    (f : Fin n → ℤ) (alpha : Fin n → Kˣ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun k i => ((alpha k ^ (f i + rhoStaircase n i) : Kˣ) : K))

/-- Weyl's alternating sum `a_{f + ρ_n}(α) = ∑_{w ∈ S_n} sign(w) ∏_i α_{w(i)}^{f_i + ρ_n(i)}`. -/
def weylBialternant {n : ℕ} {K : Type u} [Field K]
    (f : Fin n → ℤ) (alpha : Fin n → Kˣ) : K :=
  ∑ w : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign w : ℤ) : K) * laurentMonom (fun i => f i + rhoStaircase n i) (alpha ∘ ⇑w)

/-- Equivalence between Weyl's alternating sum and the determinant of `bialternantMatrix`. -/
theorem weylBialternant_eq_det {n : ℕ} {K : Type u} [Field K]
    (f : Fin n → ℤ) (alpha : Fin n → Kˣ) :
    weylBialternant f alpha = (bialternantMatrix f alpha).det := by
  rw [Matrix.det_apply']
  rfl

/-- Full `S_n` skew-symmetry of `weylBialternant`: `a_{f + ρ_n}(α ∘ w) = sign(w) a_{f + ρ_n}(α)`. -/
theorem weylBialternant_comp_perm {n : ℕ} {K : Type u} [Field K]
    (f : Fin n → ℤ) (alpha : Fin n → Kˣ) (w : Equiv.Perm (Fin n)) :
    weylBialternant f (alpha ∘ ⇑w) =
      ((Equiv.Perm.sign w : ℤ) : K) * weylBialternant f alpha := by
  rw [weylBialternant_eq_det, weylBialternant_eq_det]
  have hsub : bialternantMatrix f (alpha ∘ ⇑w) = (bialternantMatrix f alpha).submatrix w id := rfl
  rw [hsub, Matrix.det_permute]

/-- Shifting `f` by a constant integer `c` factors `∏_i α_i^c` out of `weylBialternant`. -/
theorem weylBialternant_shift_const {n : ℕ} {K : Type u} [Field K]
    (f : Fin n → ℤ) (alpha : Fin n → Kˣ) (c : ℤ) :
    weylBialternant (fun i => f i + c) alpha =
      (∏ i : Fin n, ((alpha i ^ c : Kˣ) : K)) * weylBialternant f alpha := by
  rw [weylBialternant_eq_det, weylBialternant_eq_det]
  have hrow : bialternantMatrix (fun i => f i + c) alpha =
      Matrix.of (fun k i => ((alpha k ^ c : Kˣ) : K) * bialternantMatrix f alpha k i) := by
    ext k i
    simp only [bialternantMatrix, Matrix.of_apply, ← Units.val_mul, ← zpow_add]
    congr 2
    ring
  rw [hrow]
  exact Matrix.det_mul_column (fun k => ((alpha k ^ c : Kˣ) : K)) (bialternantMatrix f alpha)

/-- Weyl's denominator identity for `GL_n`: `weylBialternant 0 α = satakeVandermonde α`. -/
theorem weylBialternant_zero {n : ℕ} {K : Type u} [Field K] (alpha : Fin n → Kˣ) :
    weylBialternant 0 alpha = satakeVandermonde alpha := by
  rw [weylBialternant_eq_det, satakeVandermonde_eq_projDet]
  have hmat : bialternantMatrix 0 alpha =
      Matrix.projVandermonde (fun _ : Fin n => (1 : K)) (fun k => (alpha k : K)) := by
    ext k i
    simp only [bialternantMatrix, Matrix.of_apply, Pi.zero_apply, zero_add,
      Matrix.projVandermonde_apply, one_pow, one_mul, rhoStaircase_eq_natCast_rev]
    rw [Units.val_zpow_eq_zpow_val, zpow_natCast]
  rw [hmat]

/-- Transformation law of `weylBialternant` under `dualCoweight` and Satake inversion. -/
theorem weylBialternant_dual_inv {n : ℕ} {K : Type u} [Field K]
    (f : Fin n → ℤ) (alpha : Fin n → Kˣ) :
    weylBialternant (dualCoweight f) (fun k => alpha k ^ (-1 : ℤ)) =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : K) *
        (∏ k : Fin n, ((alpha k ^ (1 - (n : ℤ)) : Kˣ) : K)) * weylBialternant f alpha := by
  rw [weylBialternant_eq_det, weylBialternant_eq_det]
  let B := (bialternantMatrix f alpha).submatrix id Fin.revPerm
  have hmat : bialternantMatrix (dualCoweight f) (fun k => alpha k ^ (-1 : ℤ)) =
      Matrix.of (fun k i => ((alpha k ^ (1 - (n : ℤ)) : Kˣ) : K) * B k i) := by
    ext k i
    simp only [B, bialternantMatrix, dualCoweight, Matrix.of_apply, Matrix.submatrix_apply,
      id_eq, Fin.revPerm_apply, zpow_neg_one, inv_zpow', ← Units.val_mul, ← zpow_add]
    congr 2
    rw [rhoStaircase_rev]
    dsimp [rhoStaircase]
    ring
  rw [hmat, Matrix.det_mul_column (fun k => ((alpha k ^ (1 - (n : ℤ)) : Kˣ) : K)) B]
  dsimp [B]
  rw [Matrix.det_permute']
  ring

/-- Weyl staircase bialternant factorization: `a_{2 ρ_n}(α) = Δ(α) · ∏_{i < j} (α_i + α_j)`. -/
theorem weylBialternant_staircase {n : ℕ} {K : Type u} [Field K] (alpha : Fin n → Kˣ) :
    weylBialternant (rhoStaircase n) alpha =
      satakeVandermonde alpha *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((alpha i : K) + (alpha j : K)) := by
  rw [weylBialternant_eq_det]
  have hmat : bialternantMatrix (rhoStaircase n) alpha =
      Matrix.projVandermonde (fun _ : Fin n => (1 : K)) (fun k => (alpha k : K) ^ 2) := by
    ext k i
    simp only [bialternantMatrix, Matrix.of_apply, Matrix.projVandermonde_apply, one_pow, one_mul,
      rhoStaircase_eq_natCast_rev]
    have hexp : ((i.rev : ℕ) : ℤ) + ((i.rev : ℕ) : ℤ) = ((2 * (i.rev : ℕ) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp, Units.val_zpow_eq_zpow_val, zpow_natCast, pow_mul]
  rw [hmat, Matrix.det_projVandermonde]
  unfold satakeVandermonde
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => by ring

/-- The `r`-th elementary symmetric polynomial `e_r(α) = ∑_{|S| = r} ∏_{i ∈ S} α_i`. -/
def elemSymmSatake {n : ℕ} {K : Type u} [Field K] (r : ℕ) (alpha : Fin n → Kˣ) : K :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ s, (alpha i : K)

/-- The `0`-th elementary symmetric function of any Satake tuple is `1`. -/
@[scoped simp]
theorem elemSymmSatake_zero {n : ℕ} {K : Type u} [Field K] (alpha : Fin n → Kˣ) :
    elemSymmSatake 0 alpha = 1 := by simp [elemSymmSatake]

/-- The first elementary symmetric function `e_1(α)` equals the trace sum `∑_i α_i`. -/
theorem elemSymmSatake_one {n : ℕ} {K : Type u} [Field K] (alpha : Fin n → Kˣ) :
    elemSymmSatake 1 alpha = ∑ i : Fin n, (alpha i : K) := by
  unfold elemSymmSatake
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp

/-- The top elementary symmetric function `e_n(α)` equals the determinant product `∏_i α_i`. -/
theorem elemSymmSatake_top {n : ℕ} {K : Type u} [Field K] (alpha : Fin n → Kˣ) :
    elemSymmSatake n alpha = ∏ i : Fin n, (alpha i : K) := by
  unfold elemSymmSatake
  have hps : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    convert Finset.powersetCard_self (Finset.univ : Finset (Fin n))
    exact (Finset.card_fin n).symm
  rw [hps, Finset.sum_singleton]

/-- Invariance of `elemSymmSatake r` under the symmetric group `S_n`. -/
theorem elemSymmSatake_comp_perm {n : ℕ} {K : Type u} [Field K]
    (r : ℕ) (alpha : Fin n → Kˣ) (w : Equiv.Perm (Fin n)) :
    elemSymmSatake r (alpha ∘ ⇑w) = elemSymmSatake r alpha := by
  unfold elemSymmSatake
  have huniv : (Finset.univ : Finset (Fin n)).map w.toEmbedding = Finset.univ := by simp
  conv_rhs => rw [← huniv, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp
  rw [Finset.prod_map]
  rfl

private theorem prod_Ioi_castSucc_snoc {n : ℕ} {R : Type*} [CommRing R]
    (g : Fin (n + 1) → R) (i : Fin n) :
    ∏ j ∈ Finset.Ioi i.castSucc, g j = (∏ j ∈ Finset.Ioi i, g j.castSucc) * g (Fin.last n) := by
  have hset : Finset.Ioi i.castSucc =
      insert (Fin.last n) ((Finset.Ioi i).map Fin.castSuccEmb) := by
    ext j
    simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
    refine Fin.lastCases (by simp [Fin.castSucc_lt_last]) (fun k => ?_) j
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj, exists_eq_right]
    have hne : k.castSucc ≠ Fin.last n := ne_of_lt (Fin.castSucc_lt_last k)
    simp [hne]
  have hnotmem : Fin.last n ∉ (Finset.Ioi i).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    exact fun k _ => ne_of_lt (Fin.castSucc_lt_last k)
  rw [hset, Finset.prod_insert hnotmem, Finset.prod_map, mul_comm]
  rfl

private theorem det_projVandermonde_snoc_X {n : ℕ} {K : Type u} [Field K]
    (alpha : Fin n → Kˣ) :
    (Matrix.projVandermonde (fun _ : Fin (n + 1) => (1 : Polynomial K))
      (Fin.snoc (α := fun _ => Polynomial K)
        (fun k => Polynomial.C (alpha k : K)) Polynomial.X)).det =
      Polynomial.C ((-1 : K) ^ n * satakeVandermonde alpha) *
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (alpha i : K)) := by
  let v : Fin (n + 1) → Polynomial K :=
    Fin.snoc (fun k => Polynomial.C (alpha k : K)) Polynomial.X
  change (Matrix.projVandermonde (fun _ : Fin (n + 1) => (1 : Polynomial K)) v).det = _
  rw [Matrix.det_projVandermonde]
  simp only [one_mul]
  rw [Fin.prod_univ_castSucc]
  have hlast : (∏ j ∈ Finset.Ioi (Fin.last n), (v (Fin.last n) - v j)) = 1 := by
    have hempty : (Finset.Ioi (Fin.last n) : Finset (Fin (n + 1))) = ∅ := by
      ext j
      simp [Fin.le_last]
    rw [hempty, Finset.prod_empty]
  rw [hlast, mul_one]
  have hinner : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i.castSucc, (v i.castSucc - v j)) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
        (Polynomial.C (alpha i : K) - Polynomial.C (alpha j : K))) *
        ∏ i : Fin n, (Polynomial.C (alpha i : K) - Polynomial.X) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [prod_Ioi_castSucc_snoc]
    simp [v, Fin.snoc_castSucc, Fin.snoc_last]
  have hconst : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (Polynomial.C (alpha i : K) - Polynomial.C (alpha j : K))) =
      Polynomial.C (satakeVandermonde alpha) := by
    unfold satakeVandermonde
    simp [map_prod, map_sub]
  have hflip : (∏ i : Fin n, (Polynomial.C (alpha i : K) - Polynomial.X)) =
      Polynomial.C ((-1 : K) ^ n) *
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (alpha i : K)) := by
    have hterm : ∀ i : Fin n, Polynomial.C (alpha i : K) - Polynomial.X =
        Polynomial.C (-1 : K) * (Polynomial.X - Polynomial.C (alpha i : K)) := fun _ => by simp
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← map_pow]
  rw [hinner, hconst, hflip, ← mul_assoc, ← map_mul, mul_comm (satakeVandermonde alpha)]

private theorem submatrix_projVandermonde_fundamental {n r : ℕ} {K : Type u} [Field K]
    (hr : r ≤ n) (alpha : Fin n → Kˣ) :
    ((Matrix.projVandermonde (fun _ : Fin (n + 1) => (1 : Polynomial K))
      (Fin.snoc (α := fun _ => Polynomial K)
        (fun k => Polynomial.C (alpha k : K)) Polynomial.X)).submatrix
        (Fin.last n).succAbove (⟨r, Nat.lt_succ_of_le hr⟩ : Fin (n + 1)).succAbove) =
      Polynomial.C.mapMatrix (bialternantMatrix (fundamentalCoweight n r) alpha) := by
  ext k i
  simp only [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.projVandermonde_apply, one_pow,
    one_mul, Fin.snoc_castSucc, RingHom.mapMatrix_apply, Matrix.map_apply, bialternantMatrix,
    Matrix.of_apply, ← map_pow]
  congr 1
  let j0 : Fin (n + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  have hexp :
      fundamentalCoweight n r i + rhoStaircase n i = (((j0.succAbove i).rev : ℕ) : ℤ) := by
    dsimp [fundamentalCoweight, rhoStaircase, Fin.rev, j0]
    have hi : (i : ℕ) < n := i.isLt
    by_cases hlt : (i : ℕ) < r
    · have hsa : ((Fin.succAbove ⟨r, Nat.lt_succ_of_le hr⟩ i) : ℕ) = (i : ℕ) := by
        rw [Fin.succAbove_of_castSucc_lt]
        · rfl
        · exact Fin.lt_def.mpr hlt
      simp only [hlt, ↓reduceIte, hsa]
      omega
    · have hsa : ((Fin.succAbove ⟨r, Nat.lt_succ_of_le hr⟩ i) : ℕ) = (i : ℕ) + 1 := by
        rw [Fin.succAbove_of_le_castSucc]
        · rfl
        · rw [Fin.le_iff_val_le_val]
          dsimp
          omega
      simp only [hlt, ↓reduceIte, hsa]
      omega
  rw [hexp, Units.val_zpow_eq_zpow_val, zpow_natCast]

/-- Fundamental exterior coweight bialternant identity (I. G. Macdonald 1995, Chapter I,
Section 3): for every `0 ≤ r ≤ n`, `a_{ω_r + ρ_n}(α) = e_r(α) · Δ(α)`. -/
theorem weylBialternant_fundamental {n r : ℕ} {K : Type u} [Field K]
    (hr : r ≤ n) (alpha : Fin n → Kˣ) :
    weylBialternant (fundamentalCoweight n r) alpha =
      elemSymmSatake r alpha * satakeVandermonde alpha := by
  let v : Fin (n + 1) → Polynomial K :=
    Fin.snoc (fun k => Polynomial.C (alpha k : K)) Polynomial.X
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial K) := Matrix.projVandermonde (fun _ => 1) v
  let j0 : Fin (n + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  have hdet1 : V.det.coeff (n - r) =
      (-1 : K) ^ (n + r) * elemSymmSatake r alpha * satakeVandermonde alpha := by
    dsimp [V, v]
    rw [det_projVandermonde_snoc_X, Polynomial.coeff_C_mul]
    have hsub : (∏ i : Fin n, (Polynomial.X - Polynomial.C (alpha i : K))) =
        ∏ i ∈ (Finset.univ : Finset (Fin n)),
          (Polynomial.X + Polynomial.C (-(alpha i : K))) :=
      Finset.prod_congr rfl fun _ _ => by simp [sub_eq_add_neg]
    rw [hsub, Finset.prod_X_add_C_coeff Finset.univ (fun i => -(alpha i : K)) (by simp)]
    have hcard : (Finset.univ : Finset (Fin n)).card - (n - r) = r := by
      rw [Finset.card_fin]
      omega
    have hsum : (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ s, -(alpha i : K)) =
        (-1 : K) ^ r * elemSymmSatake r alpha := by
      unfold elemSymmSatake
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hscard : s.card = r := (Finset.mem_powersetCard.mp hs).2
      have hneg : (∏ i ∈ s, -(alpha i : K)) = (∏ _i ∈ s, (-1 : K)) * ∏ i ∈ s, (alpha i : K) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ => by ring
      rw [hneg, Finset.prod_const, hscard]
    rw [hcard, hsum, pow_add]
    ring
  have hdet2 : V.det.coeff (n - r) =
      (-1 : K) ^ (n + r) * weylBialternant (fundamentalCoweight n r) alpha := by
    rw [V.det_succ_row (Fin.last n), Polynomial.finsetSum_coeff, Finset.sum_eq_single j0]
    · have hVj : V (Fin.last n) j0 = Polynomial.X ^ (n - r) := by
        simp only [V, v, j0, Matrix.projVandermonde_apply, one_pow, one_mul, Fin.snoc_last, Fin.rev]
        congr 1
        omega
      have hmin : (V.submatrix (Fin.last n).succAbove j0.succAbove).det =
          Polynomial.C (weylBialternant (fundamentalCoweight n r) alpha) := by
        dsimp [V, v, j0]
        rw [submatrix_projVandermonde_fundamental hr alpha, ← RingHom.map_det,
          weylBialternant_eq_det]
      have hsign : (-1 : Polynomial K) ^ ((Fin.last n : ℕ) + (j0 : ℕ)) =
          Polynomial.C ((-1 : K) ^ (n + r)) := by simp [j0]
      rw [hsign, hVj, hmin, mul_right_comm, ← map_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_self, mul_one]
    · intro j _ hjne
      have hVj : V (Fin.last n) j = Polynomial.X ^ (n - (j : ℕ)) := by
        simp only [V, v, Matrix.projVandermonde_apply, one_pow, one_mul, Fin.snoc_last, Fin.rev]
        congr 1
        have hjlt : (j : ℕ) < n + 1 := j.isLt
        omega
      let Mj : Matrix (Fin n) (Fin n) K :=
        Matrix.of (fun k i => (alpha k : K) ^ ((j.succAbove i).rev : ℕ))
      have hc : (-1 : Polynomial K) ^ ((Fin.last n : ℕ) + (j : ℕ)) *
          (V.submatrix (Fin.last n).succAbove j.succAbove).det =
          Polynomial.C ((-1 : K) ^ (n + (j : ℕ)) * Mj.det) := by
        have hsub : V.submatrix (Fin.last n).succAbove j.succAbove = Polynomial.C.mapMatrix Mj := by
          ext k i
          simp [V, v, Mj, Fin.succAbove_last, Matrix.projVandermonde_apply]
        rw [hsub, ← RingHom.map_det, map_mul, map_pow, map_neg, map_one, Fin.val_last]
      have hrew : (-1 : Polynomial K) ^ ((Fin.last n : ℕ) + (j : ℕ)) * V (Fin.last n) j *
          (V.submatrix (Fin.last n).succAbove j.succAbove).det =
          Polynomial.C ((-1 : K) ^ (n + (j : ℕ)) * Mj.det) * Polynomial.X ^ (n - (j : ℕ)) := by
        rw [mul_right_comm, hc, hVj]
      rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hneq : n - r ≠ n - (j : ℕ) := by
        intro heq
        apply hjne
        ext
        have hjlt : (j : ℕ) < n + 1 := j.isLt
        dsimp [j0]
        omega
      simp only [hneq, ↓reduceIte, mul_zero]
    · exact fun hmem => False.elim (hmem (Finset.mem_univ j0))
  have heq : (-1 : K) ^ (n + r) * weylBialternant (fundamentalCoweight n r) alpha =
      (-1 : K) ^ (n + r) * (elemSymmSatake r alpha * satakeVandermonde alpha) := by
    rw [← mul_assoc, ← hdet1, hdet2]
  have hinv : (-1 : K) ^ (n + r) * (-1 : K) ^ (n + r) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    weylBialternant (fundamentalCoweight n r) alpha =
        (-1 : K) ^ (n + r) * ((-1 : K) ^ (n + r) *
          weylBialternant (fundamentalCoweight n r) alpha) := by rw [← mul_assoc, hinv, one_mul]
    _ = elemSymmSatake r alpha * satakeVandermonde alpha := by rw [heq, ← mul_assoc, hinv, one_mul]

/-- Minuscule coweight bialternant identity (`1 ≤ n`): `a_{ω_1 + ρ_n}(α) = (∑_i α_i) · Δ(α)`. -/
theorem weylBialternant_minuscule {n : ℕ} {K : Type u} [Field K]
    (hn : 1 ≤ n) (alpha : Fin n → Kˣ) :
    weylBialternant (minusculeCoweight n) alpha =
      (∑ i : Fin n, (alpha i : K)) * satakeVandermonde alpha := by
  rw [minuscule_eq_fundamental_one, weylBialternant_fundamental hn, elemSymmSatake_one]

/-- Weyl's Laurent Schur function `s_f(α) = a_{f + ρ_n}(α) / Δ(α)`. -/
def schurLaurent {n : ℕ} {K : Type u} [Field K] (f : Fin n → ℤ) (alpha : Fin n → Kˣ) : K :=
  weylBialternant f alpha / satakeVandermonde alpha

/-- Clearing the Vandermonde denominator in `schurLaurent` for a regular Satake tuple. -/
theorem schurLaurent_mul_vandermonde {n : ℕ} {K : Type u} [Field K]
    (f : Fin n → ℤ) {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha) :
    schurLaurent f alpha * satakeVandermonde alpha = weylBialternant f alpha :=
  div_mul_cancel₀ (weylBialternant f alpha) (satakeVandermonde_ne_zero hreg)

/-- Normalization of the Laurent Schur function at the zero coweight: `s_0(α) = 1`. -/
theorem schurLaurent_zero {n : ℕ} {K : Type u} [Field K]
    {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha) : schurLaurent 0 alpha = 1 := by
  rw [schurLaurent, weylBialternant_zero]
  exact div_self (satakeVandermonde_ne_zero hreg)

/-- Full `S_n`-symmetry of `s_f(α)` for regular `α`: `s_f(α ∘ w) = s_f(α)`. -/
theorem schurLaurent_comp_perm {n : ℕ} {K : Type u} [Field K]
    (f : Fin n → ℤ) {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha)
    (w : Equiv.Perm (Fin n)) :
    schurLaurent f (alpha ∘ ⇑w) = schurLaurent f alpha := by
  rw [schurLaurent, div_eq_iff (satakeVandermonde_ne_zero (isRegularSatake_comp_perm hreg w)),
    weylBialternant_comp_perm, satakeVandermonde_comp_perm, ← mul_assoc,
    mul_comm (schurLaurent f alpha), mul_assoc, schurLaurent_mul_vandermonde f hreg]

/-- Determinant-shift homogeneity: `s_{f + c}(α) = (∏_i α_i^c) · s_f(α)` for regular `α`. -/
theorem schurLaurent_shift_const {n : ℕ} {K : Type u} [Field K]
    (f : Fin n → ℤ) {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha) (c : ℤ) :
    schurLaurent (fun i => f i + c) alpha =
      (∏ i : Fin n, ((alpha i ^ c : Kˣ) : K)) * schurLaurent f alpha := by
  rw [schurLaurent, div_eq_iff (satakeVandermonde_ne_zero hreg), mul_assoc,
    schurLaurent_mul_vandermonde f hreg, weylBialternant_shift_const]

/-- Contragredient duality: `s_{f^\vee}(α^{-1}) = s_f(α)` for regular `α`. -/
theorem schurLaurent_dual_inv {n : ℕ} {K : Type u} [Field K]
    (f : Fin n → ℤ) {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha) :
    schurLaurent (dualCoweight f) (fun k => alpha k ^ (-1 : ℤ)) = schurLaurent f alpha := by
  rw [schurLaurent, div_eq_iff (satakeVandermonde_ne_zero (isRegularSatake_inv hreg))]
  have hden : satakeVandermonde (fun k => alpha k ^ (-1 : ℤ)) =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : K) *
        (∏ k : Fin n, ((alpha k ^ (1 - (n : ℤ)) : Kˣ) : K)) * satakeVandermonde alpha := by
    rw [← weylBialternant_zero (fun k => alpha k ^ (-1 : ℤ)), ← dualCoweight_zero,
      weylBialternant_dual_inv, weylBialternant_zero]
  rw [hden, weylBialternant_dual_inv]
  have hmul := schurLaurent_mul_vandermonde f hreg
  calc
    ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : K) *
        (∏ k : Fin n, ((alpha k ^ (1 - (n : ℤ)) : Kˣ) : K)) * weylBialternant f alpha =
        ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : K) *
          (∏ k : Fin n, ((alpha k ^ (1 - (n : ℤ)) : Kˣ) : K)) *
          (schurLaurent f alpha * satakeVandermonde alpha) := by rw [hmul]
    _ = schurLaurent f alpha *
        (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : K) *
          (∏ k : Fin n, ((alpha k ^ (1 - (n : ℤ)) : Kˣ) : K)) *
          satakeVandermonde alpha) := by ring

/-- Weyl staircase Schur factorization (I. G. Macdonald 1995, Chapter I, Section 3, Example 17):
`s_{ρ_n}(α) = ∏_{i < j} (α_i + α_j)` for regular `α`. -/
theorem schurLaurent_staircase {n : ℕ} {K : Type u} [Field K]
    {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha) :
    schurLaurent (rhoStaircase n) alpha =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((alpha i : K) + (alpha j : K)) := by
  rw [schurLaurent, weylBialternant_staircase]
  exact mul_div_cancel_left₀ _ (satakeVandermonde_ne_zero hreg)

/-- Fundamental exterior Schur evaluation (`0 ≤ r ≤ n`): `s_{ω_r}(α) = e_r(α)` for regular `α`. -/
theorem schurLaurent_fundamental {n r : ℕ} {K : Type u} [Field K]
    (hr : r ≤ n) {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha) :
    schurLaurent (fundamentalCoweight n r) alpha = elemSymmSatake r alpha := by
  rw [schurLaurent, weylBialternant_fundamental hr]
  exact mul_div_cancel_right₀ _ (satakeVandermonde_ne_zero hreg)

/-- Minuscule Schur trace formula (`1 ≤ n`): `s_{(1, 0, ..., 0)}(α) = ∑_i α_i` for regular `α`. -/
theorem schurLaurent_minuscule {n : ℕ} {K : Type u} [Field K]
    (hn : 1 ≤ n) {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha) :
    schurLaurent (minusculeCoweight n) alpha = ∑ i : Fin n, (alpha i : K) := by
  rw [minuscule_eq_fundamental_one, schurLaurent_fundamental hn hreg, elemSymmSatake_one]

/-- Dual minuscule Schur trace formula (`1 ≤ n`): `s_{ω_1^\vee}(α) = ∑_i α_i^{-1}`. -/
theorem schurLaurent_dual_minuscule {n : ℕ} {K : Type u} [Field K]
    (hn : 1 ≤ n) {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha) :
    schurLaurent (dualCoweight (minusculeCoweight n)) alpha =
      ∑ i : Fin n, ((alpha i ^ (-1 : ℤ) : Kˣ) : K) := by
  have hinv_reg : IsRegularSatake (fun i => alpha i ^ (-1 : ℤ)) := isRegularSatake_inv hreg
  have hkey := schurLaurent_dual_inv (minusculeCoweight n) hinv_reg
  have hinv_inv : (fun k => (alpha k ^ (-1 : ℤ)) ^ (-1 : ℤ)) = alpha := by
    ext k
    simp
  rw [hinv_inv] at hkey
  rw [hkey, schurLaurent_minuscule hn hinv_reg]

/-- Rank-`2` explicit geometric-sum formula for `s_{(f_0, f_1)}(α_0, α_1)` when `f_1 ≤ f_0`. -/
theorem schurLaurent_rank_two_geom {K : Type u} [Field K]
    (f : Fin 2 → ℤ) {alpha : Fin 2 → Kˣ} (hf : f 1 ≤ f 0) (hreg : IsRegularSatake alpha) :
    schurLaurent f alpha =
      ∑ k ∈ Finset.range (Int.toNat (f 0 - f 1) + 1),
        ((alpha 0 ^ (f 0 - (k : ℤ)) : Kˣ) : K) * ((alpha 1 ^ (f 1 + (k : ℤ)) : Kˣ) : K) := by
  have hdet_eq : weylBialternant f alpha =
      ((alpha 0 ^ (f 0 + 1) : Kˣ) : K) * ((alpha 1 ^ f 1 : Kˣ) : K) -
        ((alpha 0 ^ f 1 : Kˣ) : K) * ((alpha 1 ^ (f 0 + 1) : Kˣ) : K) := by
    rw [weylBialternant_eq_det, Matrix.det_fin_two]
    have hr0 : rhoStaircase 2 0 = 1 := by decide
    have hr1 : rhoStaircase 2 1 = 0 := by decide
    simp only [bialternantMatrix, Matrix.of_apply, hr0, hr1, add_zero]
  let g : ℕ → K := fun k =>
    ((alpha 0 ^ (f 0 + 1 - (k : ℤ)) : Kˣ) : K) * ((alpha 1 ^ (f 1 + (k : ℤ)) : Kˣ) : K)
  have hstep : ∀ k : ℕ,
      (((alpha 0 ^ (f 0 - (k : ℤ)) : Kˣ) : K) * ((alpha 1 ^ (f 1 + (k : ℤ)) : Kˣ) : K)) *
        ((alpha 0 : K) - (alpha 1 : K)) = g k - g (k + 1) := by
    intro k
    change _ =
      ((alpha 0 ^ (f 0 + 1 - (k : ℤ)) : Kˣ) : K) * ((alpha 1 ^ (f 1 + (k : ℤ)) : Kˣ) : K) -
        ((alpha 0 ^ (f 0 + 1 - ((k : ℤ) + 1)) : Kˣ) : K) *
          ((alpha 1 ^ (f 1 + ((k : ℤ) + 1)) : Kˣ) : K)
    have ha0 : ((alpha 0 ^ (f 0 + 1 - (k : ℤ)) : Kˣ) : K) =
        ((alpha 0 ^ (f 0 - (k : ℤ)) : Kˣ) : K) * (alpha 0 : K) := by
      have hexp : f 0 + 1 - (k : ℤ) = (f 0 - (k : ℤ)) + 1 := by ring
      rw [hexp, zpow_add_one, Units.val_mul]
    have ha0' : ((alpha 0 ^ (f 0 + 1 - ((k : ℤ) + 1)) : Kˣ) : K) =
        ((alpha 0 ^ (f 0 - (k : ℤ)) : Kˣ) : K) :=
      congrArg (fun e => ((alpha 0 ^ e : Kˣ) : K)) (by ring)
    have ha1' : ((alpha 1 ^ (f 1 + ((k : ℤ) + 1)) : Kˣ) : K) =
        ((alpha 1 ^ (f 1 + (k : ℤ)) : Kˣ) : K) * (alpha 1 : K) := by
      have hexp : f 1 + ((k : ℤ) + 1) = (f 1 + (k : ℤ)) + 1 := by ring
      rw [hexp, zpow_add_one, Units.val_mul]
    rw [ha0, ha0', ha1']
    ring
  have hm : ((Int.toNat (f 0 - f 1) : ℕ) : ℤ) = f 0 - f 1 := Int.toNat_of_nonneg (sub_nonneg.mpr hf)
  have htele : (∑ k ∈ Finset.range (Int.toNat (f 0 - f 1) + 1),
      ((alpha 0 ^ (f 0 - (k : ℤ)) : Kˣ) : K) * ((alpha 1 ^ (f 1 + (k : ℤ)) : Kˣ) : K)) *
      satakeVandermonde alpha = weylBialternant f alpha := by
    rw [satakeVandermonde_two, Finset.sum_mul]
    have hsum : (∑ k ∈ Finset.range (Int.toNat (f 0 - f 1) + 1),
        (((alpha 0 ^ (f 0 - (k : ℤ)) : Kˣ) : K) * ((alpha 1 ^ (f 1 + (k : ℤ)) : Kˣ) : K)) *
          ((alpha 0 : K) - (alpha 1 : K))) =
        ∑ k ∈ Finset.range (Int.toNat (f 0 - f 1) + 1), (g k - g (k + 1)) :=
      Finset.sum_congr rfl fun k _ => hstep k
    rw [hsum, Finset.sum_range_sub' g (Int.toNat (f 0 - f 1) + 1), hdet_eq]
    change
      ((alpha 0 ^ (f 0 + 1 - (0 : ℤ)) : Kˣ) : K) * ((alpha 1 ^ (f 1 + (0 : ℤ)) : Kˣ) : K) -
        ((alpha 0 ^ (f 0 + 1 - (((Int.toNat (f 0 - f 1) : ℕ) : ℤ) + 1)) : Kˣ) : K) *
          ((alpha 1 ^ (f 1 + (((Int.toNat (f 0 - f 1) : ℕ) : ℤ) + 1)) : Kˣ) : K) = _
    have hg0a : f 0 + 1 - (0 : ℤ) = f 0 + 1 := by ring
    have hg0b : f 1 + (0 : ℤ) = f 1 := by ring
    have hgma : f 0 + 1 - (((Int.toNat (f 0 - f 1) : ℕ) : ℤ) + 1) = f 1 := by omega
    have hgmb : f 1 + (((Int.toNat (f 0 - f 1) : ℕ) : ℤ) + 1) = f 0 + 1 := by omega
    rw [hg0a, hg0b, hgma, hgmb]
  exact ((eq_div_iff (satakeVandermonde_ne_zero hreg)).mpr htele).symm

/-! ### 3. Borel Modulus Half-Power and Concrete Diagonal Torus Matrices in `GL_n` -/

/-- Positive-root pairing `⟨ρ, f⟩ = ∑_{i < j} (f_i - f_j)` for the Borel modulus half-power. -/
def halfModulusExp {n : ℕ} (f : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (f i - f j)

/-- The positive-root modulus exponent vanishes at `0`. -/
@[scoped simp]
theorem halfModulusExp_zero {n : ℕ} : halfModulusExp (0 : Fin n → ℤ) = 0 := by
  simp [halfModulusExp]

/-- Additivity of `halfModulusExp` in the coweight `f`. -/
theorem halfModulusExp_add {n : ℕ} (f g : Fin n → ℤ) :
    halfModulusExp (f + g) = halfModulusExp f + halfModulusExp g := by
  unfold halfModulusExp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp
  ring

/-- Constant central shifts lie in the kernel of `halfModulusExp`. -/
theorem halfModulusExp_shift_const {n : ℕ} (f : Fin n → ℤ) (c : ℤ) :
    halfModulusExp (fun i => f i + c) = halfModulusExp f :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- On the dominant Weyl chamber, `halfModulusExp f` is nonnegative. -/
theorem halfModulusExp_nonneg {n : ℕ} {f : Fin n → ℤ} (hf : IsDominantCoweight f) :
    0 ≤ halfModulusExp f := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
  have hle : f j ≤ f i := hf (le_of_lt (Finset.mem_Ioi.mp hj))
  omega

/-- Single-sum Weyl weight formula: `halfModulusExp f = ∑_i (n - 1 - 2i) f_i`. -/
theorem halfModulusExp_eq_weighted_sum {n : ℕ} (f : Fin n → ℤ) :
    halfModulusExp f = ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℕ)) * f i := by
  unfold halfModulusExp
  have hsplit : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (f i - f j)) =
      (∑ i : Fin n, (((Finset.Ioi i).card : ℕ) : ℤ) * f i) -
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f j) =
      ∑ j : Fin n, ∑ i ∈ Finset.Iio j, f j := by
    have hIoi : ∀ i : Fin n, Finset.Ioi i = Finset.univ.filter (fun j => i < j) := fun i => by
      ext j
      simp
    have hIio : ∀ j : Fin n, Finset.Iio j = Finset.univ.filter (fun i => i < j) := fun j => by
      ext i
      simp
    simp_rw [hIoi, hIio, Finset.sum_filter]
    exact Finset.sum_comm
  have hright : (∑ j : Fin n, ∑ i ∈ Finset.Iio j, f j) =
      ∑ i : Fin n, ((i : ℕ) : ℤ) * f i := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  rw [hsplit, hswap, hright, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.card_Ioi]
  have hi : (i : ℕ) < n := i.isLt
  have hcard : ((n - 1 - (i : ℕ) : ℕ) : ℤ) = (n : ℤ) - 1 - (i : ℕ) := by omega
  rw [hcard]
  ring

/-- Contragredient invariance: `halfModulusExp (f^\vee) = halfModulusExp f`. -/
theorem halfModulusExp_dual {n : ℕ} (f : Fin n → ℤ) :
    halfModulusExp (dualCoweight f) = halfModulusExp f := by
  rw [halfModulusExp_eq_weighted_sum, halfModulusExp_eq_weighted_sum,
    ← Equiv.sum_comp Fin.revPerm (fun j => ((n : ℤ) - 1 - 2 * (j : ℕ)) * f j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dualCoweight, Fin.revPerm_apply, Fin.rev]
  have hi : (i : ℕ) < n := i.isLt
  have hrev : ((n - ((i : ℕ) + 1) : ℕ) : ℤ) = (n : ℤ) - 1 - (i : ℕ) := by omega
  rw [hrev]
  ring

/-- Grassmannian dimension evaluation on `ω_r`: `halfModulusExp (ω_r) = r (n - r)` (`r ≤ n`). -/
theorem halfModulusExp_fundamental {n r : ℕ} (hr : r ≤ n) :
    halfModulusExp (fundamentalCoweight n r) = (r : ℤ) * ((n : ℤ) - (r : ℤ)) := by
  rw [halfModulusExp_eq_weighted_sum]
  have hfilter : (∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℕ)) * fundamentalCoweight n r i) =
      ∑ k ∈ Finset.range r, ((n : ℤ) - 1 - 2 * (k : ℤ)) := by
    have hbij : ∑ k ∈ Finset.range r, ((n : ℤ) - 1 - 2 * (k : ℤ)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < r),
          ((n : ℤ) - 1 - 2 * (i : ℕ)) := by
      refine Finset.sum_bij (fun k hk => ⟨k, Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) hr⟩)
        (fun k hk => by simp [Finset.mem_range.mp hk])
        (fun _ _ _ _ heq => Fin.mk.inj_iff.mp heq) ?_ (fun _ _ => rfl)
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨(i : ℕ), Finset.mem_range.mpr hi, Fin.eta i i.isLt⟩
    rw [hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [fundamentalCoweight]
    split_ifs
    · ring
    · ring
  have harith : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, ((n : ℤ) - 1 - 2 * (k : ℤ)) = (m : ℤ) * ((n : ℤ) - (m : ℤ)) := by
    intro m
    induction m with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [hfilter, harith r]

/-- On the minuscule coweight `ω_1`, `halfModulusExp` equals `n - 1` whenever `1 ≤ n`. -/
theorem halfModulusExp_minuscule {n : ℕ} (hn : 1 ≤ n) :
    halfModulusExp (minusculeCoweight n) = (n : ℤ) - 1 := by
  rw [minuscule_eq_fundamental_one, halfModulusExp_fundamental hn]
  ring

/-- Borel modulus half-character `δ_B^{1/2}(diag(ϖ^f)) = (q_v^{1/2})^{-∑_{i < j} (f_i - f_j)}`. -/
def borelHalfModulus {n : ℕ} {K : Type u} [Field K] (qHalf : Kˣ) (f : Fin n → ℤ) : K :=
  ((qHalf ^ (-halfModulusExp f) : Kˣ) : K)

/-- At the zero coweight, the Borel half-modulus equals `1`. -/
@[scoped simp]
theorem borelHalfModulus_zero {n : ℕ} {K : Type u} [Field K] (qHalf : Kˣ) :
    borelHalfModulus qHalf (0 : Fin n → ℤ) = 1 := by simp [borelHalfModulus]

/-- Multiplicativity of the Borel half-modulus across coweight addition. -/
theorem borelHalfModulus_add {n : ℕ} {K : Type u} [Field K]
    (qHalf : Kˣ) (f g : Fin n → ℤ) :
    borelHalfModulus qHalf (f + g) = borelHalfModulus qHalf f * borelHalfModulus qHalf g := by
  unfold borelHalfModulus
  rw [halfModulusExp_add, neg_add, zpow_add, Units.val_mul]

/-- The Borel half-modulus is everywhere nonzero. -/
theorem borelHalfModulus_ne_zero {n : ℕ} {K : Type u} [Field K]
    (qHalf : Kˣ) (f : Fin n → ℤ) : borelHalfModulus qHalf f ≠ 0 :=
  Units.ne_zero _

/-- Triviality of the Borel half-modulus on central scalar coweight shifts. -/
theorem borelHalfModulus_shift_const {n : ℕ} {K : Type u} [Field K]
    (qHalf : Kˣ) (f : Fin n → ℤ) (c : ℤ) :
    borelHalfModulus qHalf (fun i => f i + c) = borelHalfModulus qHalf f := by
  rw [borelHalfModulus, halfModulusExp_shift_const, borelHalfModulus]

/-- Contragredient invariance of the Borel half-modulus: `δ_B^{1/2}(f^\vee) = δ_B^{1/2}(f)`. -/
theorem borelHalfModulus_dual {n : ℕ} {K : Type u} [Field K]
    (qHalf : Kˣ) (f : Fin n → ℤ) :
    borelHalfModulus qHalf (dualCoweight f) = borelHalfModulus qHalf f := by
  rw [borelHalfModulus, halfModulusExp_dual, borelHalfModulus]

/-- Squaring `borelHalfModulus` recovers `q^{-⟨ρ, f⟩}` whenever `qHalf ^ 2 = qUnit`. -/
theorem borelHalfModulus_sq {n : ℕ} {K : Type u} [Field K]
    {qHalf qUnit : Kˣ} (hq : qHalf ^ 2 = qUnit) (f : Fin n → ℤ) :
    borelHalfModulus qHalf f ^ 2 = ((qUnit ^ (-halfModulusExp f) : Kˣ) : K) := by
  unfold borelHalfModulus
  rw [← hq, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
  congr 2
  ring

/-- Concrete `n × n` diagonal torus matrix `diag(ϖ^{f_0}, ..., ϖ^{f_{n-1}})`. -/
def diagTorusMatrix {n : ℕ} {K : Type u} [Field K]
    (varpi : Kˣ) (f : Fin n → ℤ) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal (fun i => ((varpi ^ f i : Kˣ) : K))

/-- At the zero coweight, `diagTorusMatrix` is the identity matrix `1`. -/
@[scoped simp]
theorem diagTorusMatrix_zero {n : ℕ} {K : Type u} [Field K] (varpi : Kˣ) :
    diagTorusMatrix varpi (0 : Fin n → ℤ) = 1 := by simp [diagTorusMatrix]

/-- Coweight addition corresponds to matrix multiplication of diagonal torus matrices. -/
theorem diagTorusMatrix_add {n : ℕ} {K : Type u} [Field K]
    (varpi : Kˣ) (f g : Fin n → ℤ) :
    diagTorusMatrix varpi (f + g) = diagTorusMatrix varpi f * diagTorusMatrix varpi g := by
  unfold diagTorusMatrix
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  simp [zpow_add]

/-- Determinant of `diagTorusMatrix`: `det(diag(ϖ^f)) = ϖ^{∑_i f_i}`. -/
theorem det_diagTorusMatrix {n : ℕ} {K : Type u} [Field K]
    (varpi : Kˣ) (f : Fin n → ℤ) :
    (diagTorusMatrix varpi f).det = ((varpi ^ (∑ i : Fin n, f i) : Kˣ) : K) := by
  unfold diagTorusMatrix
  rw [Matrix.det_diagonal]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, Units.val_mul, ih]

/-- Every diagonal torus matrix `diagTorusMatrix varpi f` has invertible determinant in `K`. -/
theorem isUnit_det_diagTorusMatrix {n : ℕ} {K : Type u} [Field K]
    (varpi : Kˣ) (f : Fin n → ℤ) : IsUnit (diagTorusMatrix varpi f).det := by
  rw [det_diagTorusMatrix]
  exact Units.isUnit _

/-! ### 4. Shintani's Spherical Whittaker Formula and Admissible Parameter Specifications -/

/-- Shintani's normalized unramified class-1 Whittaker function `W_v^0` on diagonal torus
coweights `f : Fin n → ℤ` over a coefficient field `K` (T. Shintani 1976, Theorem 1 and
D. Bump 1997, Theorem 4.6.5): equals `δ_B^{1/2}(f) · s_f(α)` on dominant `f` and `0` outside. -/
noncomputable def shintaniWhittaker {n : ℕ} {K : Type u} [Field K]
    (qHalf : Kˣ) (alpha : Fin n → Kˣ) (f : Fin n → ℤ) : K := by
  classical
  exact if IsDominantCoweight f then borelHalfModulus qHalf f * schurLaurent f alpha else 0

/-- Conductor-shifted spherical Whittaker evaluation for conductor `cond : ℤ`. -/
noncomputable def conductorWhittaker {n : ℕ} {K : Type u} [Field K]
    (cond : ℤ) (qHalf : Kˣ) (alpha : Fin n → Kˣ) (f : Fin n → ℤ) : K := by
  classical
  exact if ∀ i j : Fin n, i < j → cond ≤ f i - f j then
    borelHalfModulus qHalf f * schurLaurent f alpha
  else 0

/-- At unramified conductor `cond = 0`, `conductorWhittaker` equals `shintaniWhittaker`. -/
theorem conductorWhittaker_zero_cond {n : ℕ} {K : Type u} [Field K]
    (qHalf : Kˣ) (alpha : Fin n → Kˣ) (f : Fin n → ℤ) :
    conductorWhittaker 0 qHalf alpha f = shintaniWhittaker qHalf alpha f := by
  unfold conductorWhittaker shintaniWhittaker
  have hcond : (∀ i j : Fin n, i < j → (0 : ℤ) ≤ f i - f j) ↔ IsDominantCoweight f := by
    rw [isDominantCoweight_iff]
    simp only [sub_nonneg]
  by_cases hf : IsDominantCoweight f
  · have hm : ∀ i j : Fin n, i < j → (0 : ℤ) ≤ f i - f j := hcond.mpr hf
    split_ifs
    rfl
  · have hm : ¬ ∀ i j : Fin n, i < j → (0 : ℤ) ≤ f i - f j := fun h => hf (hcond.mp h)
    split_ifs
    rfl

/-- Evaluation of `conductorWhittaker` inside the conductor-shifted cone. -/
theorem conductorWhittaker_of_margin {n : ℕ} {K : Type u} [Field K]
    (cond : ℤ) (qHalf : Kˣ) (alpha : Fin n → Kˣ) {f : Fin n → ℤ}
    (hf : ∀ i j : Fin n, i < j → cond ≤ f i - f j) :
    conductorWhittaker cond qHalf alpha f = borelHalfModulus qHalf f * schurLaurent f alpha := by
  unfold conductorWhittaker
  split_ifs
  rfl

/-- Vanishing of `conductorWhittaker` when a positive-root difference violates `cond`. -/
theorem conductorWhittaker_of_violation {n : ℕ} {K : Type u} [Field K]
    (cond : ℤ) (qHalf : Kˣ) (alpha : Fin n → Kˣ) {f : Fin n → ℤ}
    (hf : ¬ ∀ i j : Fin n, i < j → cond ≤ f i - f j) :
    conductorWhittaker cond qHalf alpha f = 0 := by
  unfold conductorWhittaker
  split_ifs
  rfl

/-- Dominant-chamber evaluation: `W_v^0(f) = δ_B^{1/2}(f) · s_f(α)` for dominant `f`. -/
theorem shintaniWhittaker_of_dominant {n : ℕ} {K : Type u} [Field K]
    (qHalf : Kˣ) (alpha : Fin n → Kˣ) {f : Fin n → ℤ} (hf : IsDominantCoweight f) :
    shintaniWhittaker qHalf alpha f = borelHalfModulus qHalf f * schurLaurent f alpha := by
  unfold shintaniWhittaker
  simp only [hf, ↓reduceIte]

/-- Exact vanishing of Shintani's spherical Whittaker function outside the dominant cone. -/
theorem shintaniWhittaker_of_not_dom {n : ℕ} {K : Type u} [Field K]
    (qHalf : Kˣ) (alpha : Fin n → Kˣ) {f : Fin n → ℤ} (hf : ¬ IsDominantCoweight f) :
    shintaniWhittaker qHalf alpha f = 0 := by
  unfold shintaniWhittaker
  simp only [hf, ↓reduceIte]

/-- Identity normalization `W_v^0(1) = 1` at the zero coweight for regular Satake parameters. -/
theorem shintaniWhittaker_zero {n : ℕ} {K : Type u} [Field K]
    (qHalf : Kˣ) {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha) :
    shintaniWhittaker qHalf alpha 0 = 1 := by
  rw [shintaniWhittaker_of_dominant qHalf alpha isDominantCoweight_zero,
    borelHalfModulus_zero, schurLaurent_zero hreg, one_mul]

/-- Full `S_n` Weyl-group invariance of Shintani's spherical Whittaker function in `α`. -/
theorem shintaniWhittaker_comp_perm {n : ℕ} {K : Type u} [Field K]
    (qHalf : Kˣ) {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha)
    (w : Equiv.Perm (Fin n)) (f : Fin n → ℤ) :
    shintaniWhittaker qHalf (alpha ∘ ⇑w) f = shintaniWhittaker qHalf alpha f := by
  by_cases hf : IsDominantCoweight f
  · rw [shintaniWhittaker_of_dominant _ _ hf, shintaniWhittaker_of_dominant _ _ hf,
      schurLaurent_comp_perm f hreg w]
  · rw [shintaniWhittaker_of_not_dom _ _ hf, shintaniWhittaker_of_not_dom _ _ hf]

/-- Central character equivariance of Shintani's Whittaker function across all coweights `f`. -/
theorem shintaniWhittaker_shift_const {n : ℕ} {K : Type u} [Field K]
    (qHalf : Kˣ) {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha)
    (f : Fin n → ℤ) (c : ℤ) :
    shintaniWhittaker qHalf alpha (fun i => f i + c) =
      (∏ i : Fin n, ((alpha i ^ c : Kˣ) : K)) * shintaniWhittaker qHalf alpha f := by
  have hdom_iff : IsDominantCoweight (fun i => f i + c) ↔ IsDominantCoweight f :=
    ⟨fun h => by simpa using isDominantCoweight_shift_const (-c) h,
      fun h => isDominantCoweight_shift_const c h⟩
  by_cases hf : IsDominantCoweight f
  · rw [shintaniWhittaker_of_dominant _ _ (hdom_iff.mpr hf),
      shintaniWhittaker_of_dominant _ _ hf, borelHalfModulus_shift_const,
      schurLaurent_shift_const f hreg c]
    ring
  · have hfc : ¬ IsDominantCoweight (fun i => f i + c) := fun h => hf (hdom_iff.mp h)
    rw [shintaniWhittaker_of_not_dom _ _ hfc, shintaniWhittaker_of_not_dom _ _ hf, mul_zero]

/-- Contragredient Whittaker duality: `W_v^0(q^{1/2}, α^{-1}, f^\vee) = W_v^0(q^{1/2}, α, f)`. -/
theorem shintaniWhittaker_dual_inv {n : ℕ} {K : Type u} [Field K]
    (qHalf : Kˣ) {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha) (f : Fin n → ℤ) :
    shintaniWhittaker qHalf (fun k => alpha k ^ (-1 : ℤ)) (dualCoweight f) =
      shintaniWhittaker qHalf alpha f := by
  have hdom_iff : IsDominantCoweight (dualCoweight f) ↔ IsDominantCoweight f := by
    refine ⟨fun h => ?_, fun h => isDominantCoweight_dual h⟩
    have hback := isDominantCoweight_dual h
    rwa [dualCoweight_involutive] at hback
  by_cases hf : IsDominantCoweight f
  · rw [shintaniWhittaker_of_dominant _ _ (hdom_iff.mpr hf),
      shintaniWhittaker_of_dominant _ _ hf, borelHalfModulus_dual, schurLaurent_dual_inv f hreg]
  · have hfd : ¬ IsDominantCoweight (dualCoweight f) := fun h => hf (hdom_iff.mp h)
    rw [shintaniWhittaker_of_not_dom _ _ hfd, shintaniWhittaker_of_not_dom _ _ hf]

/-- Fundamental Hecke eigenvalue evaluation (D. Bump 1997, Proposition 4.6.6): for `r ≤ n` and
regular `α`, `W_v^0(ω_r) = (q_v^{1/2})^{-r(n - r)} · e_r(α)`. -/
theorem shintaniWhittaker_fundamental {n r : ℕ} {K : Type u} [Field K]
    (hr : r ≤ n) (qHalf : Kˣ) {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha) :
    shintaniWhittaker qHalf alpha (fundamentalCoweight n r) =
      ((qHalf ^ (-((r : ℤ) * ((n : ℤ) - (r : ℤ)))) : Kˣ) : K) * elemSymmSatake r alpha := by
  rw [shintaniWhittaker_of_dominant qHalf alpha (isDominant_fundamentalCoweight n r),
    schurLaurent_fundamental hr hreg]
  unfold borelHalfModulus
  rw [halfModulusExp_fundamental hr]

/-- Minuscule Hecke eigenvalue evaluation (`1 ≤ n`): `W_v^0(ω_1) = (q_v^{1/2})^{1 - n} ∑_i α_i`. -/
theorem shintaniWhittaker_minuscule {n : ℕ} {K : Type u} [Field K]
    (hn : 1 ≤ n) (qHalf : Kˣ) {alpha : Fin n → Kˣ} (hreg : IsRegularSatake alpha) :
    shintaniWhittaker qHalf alpha (minusculeCoweight n) =
      ((qHalf ^ (1 - (n : ℤ)) : Kˣ) : K) * ∑ i : Fin n, (alpha i : K) := by
  rw [shintaniWhittaker_of_dominant qHalf alpha (isDominant_minusculeCoweight n),
    schurLaurent_minuscule hn hreg]
  unfold borelHalfModulus
  rw [halfModulusExp_minuscule hn]
  have hneg : -((n : ℤ) - 1) = 1 - (n : ℤ) := by ring
  rw [hneg]

/-- Rank-`2` explicit geometric-sum evaluation of `shintaniWhittaker` for dominant `f`. -/
theorem shintaniWhittaker_rank_two {K : Type u} [Field K]
    (qHalf : Kˣ) {alpha : Fin 2 → Kˣ} {f : Fin 2 → ℤ}
    (hf : f 1 ≤ f 0) (hreg : IsRegularSatake alpha) :
    shintaniWhittaker qHalf alpha f =
      ((qHalf ^ (f 1 - f 0) : Kˣ) : K) *
        ∑ k ∈ Finset.range (Int.toNat (f 0 - f 1) + 1),
          ((alpha 0 ^ (f 0 - (k : ℤ)) : Kˣ) : K) * ((alpha 1 ^ (f 1 + (k : ℤ)) : Kˣ) : K) := by
  rw [shintaniWhittaker_of_dominant qHalf alpha (isDominant_two hf),
    schurLaurent_rank_two_geom f hf hreg]
  congr 1
  unfold borelHalfModulus
  rw [halfModulusExp_eq_weighted_sum, Fin.sum_univ_two]
  congr 2
  norm_num
  ring

/-- Unramified local Whittaker parameter specification for `GL_n` over `K`. -/
structure UnramifiedWhittakerSpec (n : ℕ) (K : Type u) [Field K] where
  /-- Cardinality `q_v` of the local residue field. -/
  resCard : ℕ
  /-- Invertible square root `q_v^{1/2}` in `K`. -/
  qHalf : Kˣ
  /-- Invertible uniformizer scalar `ϖ_v` realizing diagonal torus matrices. -/
  varpi : Kˣ
  /-- `n`-tuple of invertible Satake parameters `α_0, ..., α_{n-1} ∈ K^\times`. -/
  satake : Fin n → Kˣ

/-- Admissibility predicate for `UnramifiedWhittakerSpec`: `2 ≤ resCard`, `qHalf^2 = resCard`,
and regular Satake parameters. -/
def IsAdmissibleWhittakerSpec {n : ℕ} {K : Type u} [Field K]
    (S : UnramifiedWhittakerSpec n K) : Prop :=
  2 ≤ S.resCard ∧ (S.qHalf : K) ^ 2 = (S.resCard : K) ∧ IsRegularSatake S.satake

/-- Every admissible unramified Whittaker specification has regular Satake parameters. -/
theorem isAdmissibleWhittakerSpec_regular {n : ℕ} {K : Type u} [Field K]
    {S : UnramifiedWhittakerSpec n K} (hS : IsAdmissibleWhittakerSpec S) :
    IsRegularSatake S.satake := hS.2.2

/-- Evaluates the normalized spherical Whittaker function of `S` at a coweight `f`. -/
noncomputable def evalWhittakerSpec {n : ℕ} {K : Type u} [Field K]
    (S : UnramifiedWhittakerSpec n K) (f : Fin n → ℤ) : K :=
  shintaniWhittaker S.qHalf S.satake f

/-- Concrete diagonal torus matrix `diag(ϖ_S^{f_0}, ..., ϖ_S^{f_{n-1}})` attached to `S`. -/
def specTorusMatrix {n : ℕ} {K : Type u} [Field K]
    (S : UnramifiedWhittakerSpec n K) (f : Fin n → ℤ) : Matrix (Fin n) (Fin n) K :=
  diagTorusMatrix S.varpi f

/-- Every diagonal torus matrix produced by an `UnramifiedWhittakerSpec` has unit determinant. -/
theorem isUnit_det_specTorusMatrix {n : ℕ} {K : Type u} [Field K]
    (S : UnramifiedWhittakerSpec n K) (f : Fin n → ℤ) : IsUnit (specTorusMatrix S f).det :=
  isUnit_det_diagTorusMatrix S.varpi f

/-- Identity normalization `W_v^0(1) = 1` for any admissible `UnramifiedWhittakerSpec`. -/
theorem evalWhittakerSpec_zero {n : ℕ} {K : Type u} [Field K]
    {S : UnramifiedWhittakerSpec n K} (hS : IsAdmissibleWhittakerSpec S) :
    evalWhittakerSpec S 0 = 1 :=
  shintaniWhittaker_zero S.qHalf (isAdmissibleWhittakerSpec_regular hS)

/-- Minuscule Hecke eigenvalue evaluation for an admissible `UnramifiedWhittakerSpec` (`1 ≤ n`). -/
theorem evalWhittakerSpec_minuscule {n : ℕ} {K : Type u} [Field K]
    (hn : 1 ≤ n) {S : UnramifiedWhittakerSpec n K} (hS : IsAdmissibleWhittakerSpec S) :
    evalWhittakerSpec S (minusculeCoweight n) =
      ((S.qHalf ^ (1 - (n : ℤ)) : Kˣ) : K) * ∑ i : Fin n, (S.satake i : K) :=
  shintaniWhittaker_minuscule hn S.qHalf (isAdmissibleWhittakerSpec_regular hS)

/-- Squaring `evalWhittakerSpec S f` on dominant `f` over characteristic zero yields
`q_v^{-⟨ρ, f⟩} · s_f(α)^2`. -/
theorem evalWhittakerSpec_sq_dom {n : ℕ} {K : Type u} [Field K] [CharZero K]
    {S : UnramifiedWhittakerSpec n K} (hS : IsAdmissibleWhittakerSpec S)
    {f : Fin n → ℤ} (hf : IsDominantCoweight f) :
    evalWhittakerSpec S f ^ 2 =
      (S.resCard : K) ^ (-halfModulusExp f) * schurLaurent f S.satake ^ 2 := by
  have hq0 : (S.resCard : K) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    have h2 := hS.1
    omega
  let qUnit : Kˣ := Units.mk0 (S.resCard : K) hq0
  have hsq : S.qHalf ^ 2 = qUnit := Units.ext hS.2.1
  rw [evalWhittakerSpec, shintaniWhittaker_of_dominant _ _ hf, mul_pow,
    borelHalfModulus_sq hsq f, Units.val_zpow_eq_zpow_val]
  rfl

/-! ### 5. Closed Rational Ground Certifications (`n = 2, 3`) and Sharpness Propositions -/

/-- Closed rational unramified Whittaker specification for `GL_2` (`q = 4`, `α = (3, 5)`). -/
def gl2WhittakerSpec : UnramifiedWhittakerSpec 2 ℚ where
  resCard := 4
  qHalf := Units.mk0 2 (by norm_num)
  varpi := Units.mk0 (1 / 4) (by norm_num)
  satake := ![Units.mk0 3 (by norm_num), Units.mk0 5 (by norm_num)]

/-- Closed rational unramified Whittaker specification for `GL_3` (`q = 4`, `α = (2, 3, 5)`). -/
def gl3WhittakerSpec : UnramifiedWhittakerSpec 3 ℚ where
  resCard := 4
  qHalf := Units.mk0 2 (by norm_num)
  varpi := Units.mk0 (1 / 4) (by norm_num)
  satake := ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num), Units.mk0 5 (by norm_num)]

/-- Closed dominant coweight `(2, 0)` for `GL_2`. -/
def gl2DomTwoZero : Fin 2 → ℤ := ![2, 0]

/-- Closed dominant staircase coweight `(2, 1, 0)` for `GL_3`. -/
def gl3DomStair : Fin 3 → ℤ := ![2, 1, 0]

/-- Closed non-dominant coweight `(0, 2)` for `GL_2`. -/
def gl2NonDomCoweight : Fin 2 → ℤ := ![0, 2]

/-- Closed coalescing (singular) Satake parameter tuple `(2, 2)` for `GL_2`. -/
def gl2SingularSatake : Fin 2 → ℚˣ := ![Units.mk0 2 (by norm_num), Units.mk0 2 (by norm_num)]

private theorem gl3DomStair_eq_rho : gl3DomStair = rhoStaircase 3 := by
  ext i
  fin_cases i
  · decide
  · decide
  · decide

/-- Closed field-by-field evaluation of `gl2WhittakerSpec`. -/
theorem gl2WhittakerSpec_fields_eval :
    (gl2WhittakerSpec.resCard : ℚ) = (gl2WhittakerSpec.qHalf : ℚ) ^ 2 ∧
      (specTorusMatrix gl2WhittakerSpec gl2DomTwoZero).det = 1 / 16 ∧
      satakeVandermonde gl2WhittakerSpec.satake = -2 := by
  refine ⟨by norm_num [gl2WhittakerSpec], ?_, ?_⟩
  · rw [specTorusMatrix, det_diagTorusMatrix, Fin.sum_univ_two]
    norm_num [gl2WhittakerSpec, gl2DomTwoZero]
  · rw [satakeVandermonde_two]
    norm_num [gl2WhittakerSpec]

/-- Closed field-by-field evaluation of `gl3WhittakerSpec`. -/
theorem gl3WhittakerSpec_fields_eval :
    (gl3WhittakerSpec.resCard : ℚ) = (gl3WhittakerSpec.qHalf : ℚ) ^ 2 ∧
      (specTorusMatrix gl3WhittakerSpec gl3DomStair).det = 1 / 64 ∧
      satakeVandermonde gl3WhittakerSpec.satake = -6 := by
  refine ⟨by norm_num [gl3WhittakerSpec], ?_, ?_⟩
  · rw [specTorusMatrix, det_diagTorusMatrix, Fin.sum_univ_three]
    norm_num [gl3WhittakerSpec, gl3DomStair]
  · rw [satakeVandermonde, prod_Ioi_three]
    norm_num [gl3WhittakerSpec]

/-- Pure-proposition admissibility and Satake regularity certification for `gl2WhittakerSpec`. -/
theorem gl2WhittakerSpec_admissible :
    IsAdmissibleWhittakerSpec gl2WhittakerSpec ∧ IsRegularSatake gl2WhittakerSpec.satake := by
  have hreg : IsRegularSatake gl2WhittakerSpec.satake := by
    apply satakeVandermonde_ne_zero_iff.mp
    rw [gl2WhittakerSpec_fields_eval.2.2]
    norm_num
  exact ⟨⟨by decide, gl2WhittakerSpec_fields_eval.1.symm, hreg⟩, hreg⟩

/-- Pure-proposition admissibility and Satake regularity certification for `gl3WhittakerSpec`. -/
theorem gl3WhittakerSpec_admissible :
    IsAdmissibleWhittakerSpec gl3WhittakerSpec ∧ IsRegularSatake gl3WhittakerSpec.satake := by
  have hreg : IsRegularSatake gl3WhittakerSpec.satake := by
    apply satakeVandermonde_ne_zero_iff.mp
    rw [gl3WhittakerSpec_fields_eval.2.2]
    norm_num
  exact ⟨⟨by decide, gl3WhittakerSpec_fields_eval.1.symm, hreg⟩, hreg⟩

/-- Pure-proposition dominance certification for `![2, 0]` and `![2, 1, 0]`. -/
theorem ground_coweights_dominant :
    IsDominantCoweight gl2DomTwoZero ∧ IsDominantCoweight gl3DomStair :=
  ⟨isDominant_two (by decide), gl3DomStair_eq_rho ▸ isDominant_rhoStaircase 3⟩

/-- Exact rational Whittaker values for `gl2WhittakerSpec` at `0`, `![1, 0]`, and `![2, 0]`. -/
theorem gl2WhittakerSpec_eval_values :
    evalWhittakerSpec gl2WhittakerSpec 0 = 1 ∧
      evalWhittakerSpec gl2WhittakerSpec (minusculeCoweight 2) = 4 ∧
      evalWhittakerSpec gl2WhittakerSpec gl2DomTwoZero = 49 / 4 := by
  have hS := gl2WhittakerSpec_admissible.1
  refine ⟨evalWhittakerSpec_zero hS, ?_, ?_⟩
  · rw [evalWhittakerSpec_minuscule (by decide) hS, Fin.sum_univ_two]
    norm_num [gl2WhittakerSpec]
  · unfold evalWhittakerSpec
    have hf : gl2DomTwoZero 1 ≤ gl2DomTwoZero 0 := by decide
    rw [shintaniWhittaker_rank_two gl2WhittakerSpec.qHalf hf
      (isAdmissibleWhittakerSpec_regular hS)]
    have hlen : Int.toNat (gl2DomTwoZero 0 - gl2DomTwoZero 1) + 1 = 3 := by decide
    rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [gl2WhittakerSpec, gl2DomTwoZero]

/-- Explicit rational Whittaker values for `gl3WhittakerSpec` in rank `3`. -/
theorem gl3WhittakerSpec_eval_values :
    evalWhittakerSpec gl3WhittakerSpec 0 = 1 ∧
      evalWhittakerSpec gl3WhittakerSpec (minusculeCoweight 3) = 5 / 2 ∧
      evalWhittakerSpec gl3WhittakerSpec (fundamentalCoweight 3 2) = 31 / 4 ∧
      evalWhittakerSpec gl3WhittakerSpec gl3DomStair = 35 / 2 := by
  have hS := gl3WhittakerSpec_admissible.1
  refine ⟨evalWhittakerSpec_zero hS, ?_, ?_, ?_⟩
  · rw [evalWhittakerSpec_minuscule (by decide) hS, Fin.sum_univ_three]
    norm_num [gl3WhittakerSpec]
  · unfold evalWhittakerSpec
    rw [shintaniWhittaker_fundamental (by decide) gl3WhittakerSpec.qHalf
      (isAdmissibleWhittakerSpec_regular hS)]
    have hp : ((Finset.univ : Finset (Fin 3)).powersetCard 2) = {{0, 1}, {0, 2}, {1, 2}} := by
      decide
    unfold elemSymmSatake
    rw [hp, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    norm_num [gl3WhittakerSpec]
  · unfold evalWhittakerSpec
    rw [gl3DomStair_eq_rho, shintaniWhittaker_of_dominant _ _ (isDominant_rhoStaircase 3),
      schurLaurent_staircase (isAdmissibleWhittakerSpec_regular hS)]
    have hexp : halfModulusExp (rhoStaircase 3) = 4 := by
      rw [halfModulusExp_eq_weighted_sum, Fin.sum_univ_three]
      decide
    unfold borelHalfModulus
    rw [hexp, prod_Ioi_three]
    norm_num [gl3WhittakerSpec]

/-- Bialternant and Vandermonde evaluations on `gl2NonDomCoweight` and `gl2SingularSatake`. -/
theorem gl2_auxiliary_evaluations :
    weylBialternant gl2NonDomCoweight gl2WhittakerSpec.satake = 30 ∧
      satakeVandermonde gl2SingularSatake = 0 := by
  constructor
  · rw [weylBialternant_eq_det, Matrix.det_fin_two]
    have hr0 : rhoStaircase 2 0 = 1 := by decide
    have hr1 : rhoStaircase 2 1 = 0 := by decide
    simp only [bialternantMatrix, Matrix.of_apply, hr0, hr1]
    norm_num [gl2WhittakerSpec, gl2NonDomCoweight]
  · rw [satakeVandermonde_two]
    norm_num [gl2SingularSatake]

/-- Sharpness (a): `shintaniWhittaker` vanishes on `![0, 2]` while `weylBialternant` equals `30`. -/
theorem sharp_non_dominant_vanishing :
    ¬ IsDominantCoweight gl2NonDomCoweight ∧
      shintaniWhittaker gl2WhittakerSpec.qHalf gl2WhittakerSpec.satake gl2NonDomCoweight = 0 ∧
      weylBialternant gl2NonDomCoweight gl2WhittakerSpec.satake = 30 := by
  have hndom : ¬ IsDominantCoweight gl2NonDomCoweight := by
    intro hdom
    have hle : gl2NonDomCoweight 1 ≤ gl2NonDomCoweight 0 := hdom (by decide)
    norm_num [gl2NonDomCoweight] at hle
  exact ⟨hndom, shintaniWhittaker_of_not_dom _ _ hndom, gl2_auxiliary_evaluations.1⟩

/-- Sharpness (b): ramified conductor `cond = 1` annihilates `conductorWhittaker` at `0`. -/
theorem sharp_ramified_conductor_zero :
    conductorWhittaker 1 gl2WhittakerSpec.qHalf gl2WhittakerSpec.satake 0 = 0 ∧
      shintaniWhittaker gl2WhittakerSpec.qHalf gl2WhittakerSpec.satake 0 = 1 := by
  refine ⟨?_, shintaniWhittaker_zero _ gl2WhittakerSpec_admissible.2⟩
  apply conductorWhittaker_of_violation
  intro h
  have h01 : (1 : ℤ) ≤ (0 : Fin 2 → ℤ) 0 - (0 : Fin 2 → ℤ) 1 := h 0 1 (by decide)
  norm_num at h01

/-- Pure-proposition singularity certification for the coalescing Satake tuple `![2, 2]`. -/
theorem gl2SingularSatake_not_regular : ¬ IsRegularSatake gl2SingularSatake :=
  fun hreg => hreg 0 1 (by decide) rfl

/-- Sharpness (c): coalescing Satake tuple `![2, 2]` fails `IsRegularSatake` with `Δ = 0`. -/
theorem sharp_singular_vandermonde :
    ¬ IsRegularSatake gl2SingularSatake ∧ satakeVandermonde gl2SingularSatake = 0 :=
  ⟨gl2SingularSatake_not_regular, gl2_auxiliary_evaluations.2⟩

end RepresentationTheory.PAdicGroups.DiagonalSchurWhittaker
