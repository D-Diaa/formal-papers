module

public import PaperLib.AlgebraicGeometry.Curves.Hyperelliptic.Basic
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Data.ZMod.QuotientRing
import TauCeti.Data.Nat.Choose.Lucas

/-!
# Cartier--Manin Matrices of Hyperelliptic Curves in Rosenhain Form

This module defines the universal and specialized Cartier--Manin matrices of hyperelliptic curves
$y^2 = f(x)$ in characteristic $p > 2$, proves affine transformation invariance of Cartier--Manin
vanishing and branch-point coincidence normalization, relates the genus-1 Cartier--Manin entry to
the Deuring--Igusa Hasse polynomial $H_p(t)$, and proves the unit-entry obstruction for
$g > (p - 1)/2$.

## Main definitions

- `PaperLib.AlgebraicGeometry.universalRosenhainPoly`: universal genus-$g$ Rosenhain polynomial
  over `MvPolynomial (Fin (2 * g - 1)) R`.
- `PaperLib.AlgebraicGeometry.cartierManinEntry`,
  `PaperLib.AlgebraicGeometry.cartierManinMatrix`,
  `PaperLib.AlgebraicGeometry.cartierManinMatrixOf`: universal and concrete $g \times g$
  Cartier--Manin matrices $((f^{(p-1)/2})_{(i+1)p - (j+1)})_{0 \le i,j < g}$.
- `PaperLib.AlgebraicGeometry.hassePoly`: genus-1 Deuring--Igusa Hasse polynomial
  $H_p(t) = \sum_{i=0}^{(p-1)/2} \binom{(p-1)/2}{i}^2 t^i$.

## Main results

- `PaperLib.AlgebraicGeometry.monic_universalRosenhainPoly`,
  `PaperLib.AlgebraicGeometry.natDegree_universalRosenhainPoly`,
  `PaperLib.AlgebraicGeometry.map_eval_universalRosenhainPoly`,
  `PaperLib.AlgebraicGeometry.mapMatrix_eval_cartierManinMatrix`: monicity, degree, and
  specialization of the universal Rosenhain polynomial and Cartier--Manin matrix.
- `PaperLib.AlgebraicGeometry.cartierManinMatrixOf_comp_linear_apply`,
  `PaperLib.AlgebraicGeometry.cartierManinMatrixOf_comp_linear_eq_zero`,
  `PaperLib.AlgebraicGeometry.exists_rosenhain_zero_last_cartierManinMatrixOf_eq_zero`:
  Lucas-theorem affine invariance of Cartier--Manin vanishing for $g \le (p - 1)/2$ and
  Rosenhain branch-point normalization forcing $\lambda_{2g-1} = 0$ when branch points collide.
- `PaperLib.AlgebraicGeometry.cartierManinEntry_one_sub_one`,
  `PaperLib.AlgebraicGeometry.eval_zero_hassePoly`,
  `PaperLib.AlgebraicGeometry.eval_one_hassePoly`,
  `PaperLib.AlgebraicGeometry.eval_one_hassePoly_ne_zero`,
  `PaperLib.AlgebraicGeometry.separable_rosenhainPoly_of_cartierManinMatrixOf_eq_zero_genus_one`:
  identification of the genus-1 Cartier--Manin entry with the Hasse polynomial and separability
  from Cartier--Manin vanishing in genus 1.
- `PaperLib.AlgebraicGeometry.exists_cartierManinMatrixOf_eq_one`,
  `PaperLib.AlgebraicGeometry.exists_cartierManinMatrix_eq_one`,
  `PaperLib.AlgebraicGeometry.cartierManinMatrix_ne_zero_of_lt`: unit-entry theorem when
  $g > (p - 1)/2$.
- `PaperLib.AlgebraicGeometry.nonregular_superspecial_check_p3_genus1_zero`,
  `PaperLib.AlgebraicGeometry.cartierManinMatrix_zmod3_genus2_ne_zero`: non-degeneracy and
  sharpness checks.

## References

- Noriko Yui, *On the Jacobian varieties of hyperelliptic curves over fields of characteristic
  $p > 2$*, J. Algebra 52 (1978), 378–410, DOI `10.1016/0021-8693(78)90247-8`.
- Yuri I. Manin, *The Theory of Commutative Formal Groups over Fields of Finite Characteristic*,
  Russian Math. Surveys 18 (1963), 1–83, DOI `10.1070/rm1963v018n06abeh001142`.
- Qing Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002,
  DOI `10.1093/oso/9780198502845.001.0001`.
-/

public section

namespace PaperLib.AlgebraicGeometry

open _root_.Polynomial _root_.AlgebraicGeometry PaperLib.Polynomial

section CartierManinDefs

/-- The universal genus-`g` Rosenhain polynomial
`X * (X - 1) * ∏ k, (X - C (X_k))` over `MvPolynomial (Fin (2 * g - 1)) R`. -/
noncomputable def universalRosenhainPoly (R : Type*) [CommRing R] (g : ℕ) :
    (MvPolynomial (Fin (2 * g - 1)) R)[X] :=
  PaperLib.Polynomial.rosenhainPoly
    (MvPolynomial.X : Fin (2 * g - 1) → MvPolynomial (Fin (2 * g - 1)) R)

/-- Definitional expansion of `PaperLib.AlgebraicGeometry.universalRosenhainPoly`. -/
theorem universalRosenhainPoly_def (R : Type*) [CommRing R] (g : ℕ) :
    universalRosenhainPoly R g =
      PaperLib.Polynomial.rosenhainPoly
        (MvPolynomial.X : Fin (2 * g - 1) → MvPolynomial (Fin (2 * g - 1)) R) := by
  rfl

/-- `PaperLib.AlgebraicGeometry.universalRosenhainPoly R g` is monic. -/
theorem monic_universalRosenhainPoly (R : Type*) [CommRing R] (g : ℕ) :
    (universalRosenhainPoly R g).Monic :=
  PaperLib.Polynomial.monic_rosenhainPoly _

/-- Upper bound on the degree of `PaperLib.AlgebraicGeometry.universalRosenhainPoly R g`. -/
theorem natDegree_universalRosenhainPoly_le (R : Type*) [CommRing R] (g : ℕ) :
    (universalRosenhainPoly R g).natDegree ≤ (2 * g - 1) + 2 := by
  rw [universalRosenhainPoly_def]
  simpa using PaperLib.Polynomial.natDegree_rosenhainPoly_le
    (MvPolynomial.X : Fin (2 * g - 1) → MvPolynomial (Fin (2 * g - 1)) R)

/-- Over a nontrivial commutative ring, `PaperLib.AlgebraicGeometry.universalRosenhainPoly R g`
has degree `(2 * g - 1) + 2`. -/
theorem natDegree_universalRosenhainPoly (R : Type*) [CommRing R] [Nontrivial R] (g : ℕ) :
    (universalRosenhainPoly R g).natDegree = (2 * g - 1) + 2 := by
  rw [universalRosenhainPoly_def, PaperLib.Polynomial.natDegree_rosenhainPoly, Fintype.card_fin]

/-- For `1 ≤ g` over a nontrivial commutative ring, `universalRosenhainPoly R g` has degree
`2 * g + 1`. -/
theorem natDegree_universalRosenhainPoly_of_pos (R : Type*) [CommRing R] [Nontrivial R]
    {g : ℕ} (hg : 1 ≤ g) :
    (universalRosenhainPoly R g).natDegree = 2 * g + 1 := by
  rw [natDegree_universalRosenhainPoly]
  omega

/-- Evaluating coefficients of `universalRosenhainPoly R g` at `a : Fin (2 * g - 1) → R` yields
`PaperLib.Polynomial.rosenhainPoly a`. -/
@[simp]
theorem map_eval_universalRosenhainPoly {R : Type*} [CommRing R] (g : ℕ)
    (a : Fin (2 * g - 1) → R) :
    (universalRosenhainPoly R g).map (MvPolynomial.eval a) =
      PaperLib.Polynomial.rosenhainPoly a := by
  rw [universalRosenhainPoly_def, PaperLib.Polynomial.map_rosenhainPoly]
  congr 1
  ext i
  simp

/-- The `k`-th coefficient of `(universalRosenhainPoly R g) ^ ((p - 1) / 2)` for `k ≥ 0`, and `0`
for `k < 0`. -/
noncomputable def cartierManinEntry (R : Type*) [CommRing R] (p g : ℕ) (k : ℤ) :
    MvPolynomial (Fin (2 * g - 1)) R :=
  if 0 ≤ k then ((universalRosenhainPoly R g) ^ ((p - 1) / 2)).coeff k.toNat else 0

/-- Definitional expansion of `PaperLib.AlgebraicGeometry.cartierManinEntry`. -/
theorem cartierManinEntry_def (R : Type*) [CommRing R] (p g : ℕ) (k : ℤ) :
    cartierManinEntry R p g k =
      if 0 ≤ k then ((universalRosenhainPoly R g) ^ ((p - 1) / 2)).coeff k.toNat else 0 := by
  rfl

/-- Evaluation of `cartierManinEntry R p g k` at `k = (n : ℤ)` for `n : ℕ`. -/
@[simp]
theorem cartierManinEntry_natCast (R : Type*) [CommRing R] (p g n : ℕ) :
    cartierManinEntry R p g (n : ℤ) = ((universalRosenhainPoly R g) ^ ((p - 1) / 2)).coeff n := by
  rw [cartierManinEntry_def, ite_eq_left_iff.mpr (fun h ↦ (h (Int.natCast_nonneg n)).elim),
    Int.toNat_natCast]

/-- `cartierManinEntry R p g k` vanishes when `k < 0`. -/
theorem cartierManinEntry_of_neg (R : Type*) [CommRing R] (p g : ℕ) {k : ℤ} (hk : k < 0) :
    cartierManinEntry R p g k = 0 := by
  rw [cartierManinEntry_def, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hk h).elim)]

/-- Evaluating `cartierManinEntry R p g k` at `a : Fin (2 * g - 1) → R` extracts the
corresponding coefficient of `(PaperLib.Polynomial.rosenhainPoly a) ^ ((p - 1) / 2)`. -/
@[simp, grind =]
theorem eval_cartierManinEntry {R : Type*} [CommRing R] (p g : ℕ) (k : ℤ)
    (a : Fin (2 * g - 1) → R) :
    MvPolynomial.eval a (cartierManinEntry R p g k) =
      if 0 ≤ k then ((PaperLib.Polynomial.rosenhainPoly a) ^ ((p - 1) / 2)).coeff k.toNat
      else 0 := by
  rw [cartierManinEntry_def]
  split_ifs with hk
  · rw [← Polynomial.coeff_map, Polynomial.map_pow, map_eval_universalRosenhainPoly]
  · simp

/-- The universal `g × g` Cartier--Manin matrix over `MvPolynomial (Fin (2 * g - 1)) R`, whose
`(i, j)`-entry is `cartierManinEntry R p g (((i.1 + 1 : ℤ) * p) - (j.1 + 1 : ℤ))`. -/
noncomputable def cartierManinMatrix (R : Type*) [CommRing R] (p g : ℕ) :
    Matrix (Fin g) (Fin g) (MvPolynomial (Fin (2 * g - 1)) R) :=
  Matrix.of fun i j ↦ cartierManinEntry R p g (((i.1 + 1 : ℤ) * p) - (j.1 + 1 : ℤ))

/-- Definitional expansion of `PaperLib.AlgebraicGeometry.cartierManinMatrix`. -/
theorem cartierManinMatrix_def (R : Type*) [CommRing R] (p g : ℕ) :
    cartierManinMatrix R p g =
      Matrix.of fun i j ↦ cartierManinEntry R p g (((i.1 + 1 : ℤ) * p) - (j.1 + 1 : ℤ)) := by
  rfl

/-- Entrywise formula for `PaperLib.AlgebraicGeometry.cartierManinMatrix`. -/
@[simp, grind =]
theorem cartierManinMatrix_apply (R : Type*) [CommRing R] (p g : ℕ) (i j : Fin g) :
    cartierManinMatrix R p g i j =
      cartierManinEntry R p g (((i.1 + 1 : ℤ) * p) - (j.1 + 1 : ℤ)) := by
  rfl

/-- The `g × g` Cartier--Manin matrix of a concrete polynomial `f : R[X]` at prime/parameter `p`,
with `(i, j)`-entry equal to the `((i + 1) * p - (j + 1))`-th coefficient of `f ^ ((p - 1) / 2)`
when `(i + 1) * p ≥ j + 1`, and `0` otherwise. -/
noncomputable def cartierManinMatrixOf {R : Type*} [CommRing R] (p g : ℕ) (f : R[X]) :
    Matrix (Fin g) (Fin g) R :=
  Matrix.of fun i j ↦
    if 0 ≤ (((i.1 + 1 : ℤ) * p) - (j.1 + 1 : ℤ)) then
      (f ^ ((p - 1) / 2)).coeff ((((i.1 + 1 : ℤ) * p) - (j.1 + 1 : ℤ)).toNat)
    else 0

/-- Definitional expansion of `PaperLib.AlgebraicGeometry.cartierManinMatrixOf`. -/
theorem cartierManinMatrixOf_def {R : Type*} [CommRing R] (p g : ℕ) (f : R[X]) :
    cartierManinMatrixOf p g f = Matrix.of fun i j ↦
      if 0 ≤ (((i.1 + 1 : ℤ) * p) - (j.1 + 1 : ℤ)) then
        (f ^ ((p - 1) / 2)).coeff ((((i.1 + 1 : ℤ) * p) - (j.1 + 1 : ℤ)).toNat)
      else 0 := by
  rfl

/-- Entrywise formula for `PaperLib.AlgebraicGeometry.cartierManinMatrixOf`. -/
@[simp, grind =]
theorem cartierManinMatrixOf_apply {R : Type*} [CommRing R] (p g : ℕ) (f : R[X])
    (i j : Fin g) :
    cartierManinMatrixOf p g f i j =
      if 0 ≤ (((i.1 + 1 : ℤ) * p) - (j.1 + 1 : ℤ)) then
        (f ^ ((p - 1) / 2)).coeff ((((i.1 + 1 : ℤ) * p) - (j.1 + 1 : ℤ)).toNat)
      else 0 := by
  rfl

/-- When `j.1 + 1 ≤ (i.1 + 1) * p`, the `(i, j)`-entry of `cartierManinMatrixOf p g f` is
`(f ^ ((p - 1) / 2)).coeff ((i.1 + 1) * p - (j.1 + 1))`. -/
theorem cartierManinMatrixOf_apply_of_le {R : Type*} [CommRing R] {p g : ℕ} (f : R[X])
    {i j : Fin g} (hij : j.1 + 1 ≤ (i.1 + 1) * p) :
    cartierManinMatrixOf p g f i j = (f ^ ((p - 1) / 2)).coeff ((i.1 + 1) * p - (j.1 + 1)) := by
  have hcast : ((i.1 + 1 : ℤ) * p) - (j.1 + 1 : ℤ) =
      (((i.1 + 1) * p - (j.1 + 1) : ℕ) : ℤ) := by
    rw [Int.ofNat_sub hij]
    push_cast
    rfl
  rw [cartierManinMatrixOf_apply, hcast,
    ite_eq_left_iff.mpr (fun h ↦ (h (Int.natCast_nonneg _)).elim), Int.toNat_natCast]

/-- Entrywise evaluation of the universal Cartier--Manin matrix `cartierManinMatrix R p g` at
`a : Fin (2 * g - 1) → R` equals `cartierManinMatrixOf p g (Polynomial.rosenhainPoly a)`. -/
theorem mapMatrix_eval_cartierManinMatrix {R : Type*} [CommRing R] (p g : ℕ)
    (a : Fin (2 * g - 1) → R) :
    (cartierManinMatrix R p g).map (MvPolynomial.eval a) =
      cartierManinMatrixOf p g (Polynomial.rosenhainPoly a) := by
  ext i j
  simp [cartierManinMatrix_apply, cartierManinMatrixOf_apply]

/-- Mapping entries along a ring homomorphism commutes with `cartierManinMatrixOf`. -/
theorem mapMatrix_cartierManinMatrixOf {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p g : ℕ) (f : R[X]) :
    (cartierManinMatrixOf p g f).map φ = cartierManinMatrixOf p g (f.map φ) := by
  ext i j
  simp only [Matrix.map_apply, cartierManinMatrixOf_apply]
  split_ifs with h
  · rw [← Polynomial.coeff_map, Polynomial.map_pow]
  · simp

/-- Scaling `f` by `C c` scales `cartierManinMatrixOf p g f` by `c ^ ((p - 1) / 2)`. -/
theorem cartierManinMatrixOf_C_mul {R : Type*} [CommRing R] (p g : ℕ) (c : R) (f : R[X]) :
    cartierManinMatrixOf p g (Polynomial.C c * f) =
      (c ^ ((p - 1) / 2)) • cartierManinMatrixOf p g f := by
  ext i j
  simp only [cartierManinMatrixOf_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [mul_pow, ← map_pow, Polynomial.coeff_C_mul]
  · simp

end CartierManinDefs

section AffineInvariance

private lemma cm_nat_le_mul {p g : ℕ} [Fact p.Prime] (hgp : g ≤ (p - 1) / 2)
    (j : Fin g) : j.1 + 1 ≤ p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

private lemma coeff_comp_linear_eq_sum_range {K : Type*} [CommRing K] {f : K[X]}
    {m N r : ℕ} (hdeg : (f ^ m).natDegree < N) (a b : K) :
    ((f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) ^ m).coeff r =
      ∑ k ∈ Finset.range N, (f ^ m).coeff k * ((k.choose r : K) * b ^ (k - r)) * a ^ r := by
  set P := f ^ m
  have hcomp_eq : (f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) ^ m =
      (P.taylor b).comp (Polynomial.C a * Polynomial.X) := by
    rw [← Polynomial.pow_comp, Polynomial.taylor_apply, Polynomial.comp_assoc]
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    rfl
  rw [hcomp_eq, Polynomial.comp_C_mul_X_coeff, ← Finset.sum_mul]
  congr 1
  have hP_sum : P =
      ∑ k ∈ Finset.range N, Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range' P N hdeg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial]
  conv_lhs => rw [hP_sum]
  rw [map_sum]
  change (Polynomial.lcoeff K r) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.taylor_X_pow]
  change P.coeff k * ((Polynomial.X + Polynomial.C b) ^ k).coeff r = _
  rw [add_pow]
  change P.coeff k * (Polynomial.lcoeff K r) _ = _
  rw [map_sum]
  have hterm : ∀ s ∈ Finset.range (k + 1),
      (Polynomial.lcoeff K r)
          (Polynomial.X ^ s * Polynomial.C b ^ (k - s) * (k.choose s : K[X])) =
        if r = s then (k.choose s : K) * b ^ (k - s) else 0 := fun s _ ↦ by
    simp only [Polynomial.lcoeff_apply, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
      mul_assoc, ← Polynomial.C_mul]
    rw [mul_comm (Polynomial.X ^ s), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hs
    · subst hs; simp [mul_comm]
    · simp
  simp only [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hrk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hrk), Nat.cast_zero, zero_mul, mul_zero]

private lemma mem_image_cartierIdx_of_choose_ne_zero {p g k : ℕ} [Fact p.Prime]
    (hgp : g ≤ (p - 1) / 2) (hk_lt : k < (g + 1) * p - g) {i j : Fin g}
    (hch : (k.choose ((i.1 + 1) * p - (j.1 + 1)) : ℕ) % p ≠ 0) :
    ∃ i' j' : Fin g, (i'.1 + 1) * p - (j'.1 + 1) = k := by
  have hp_prime : p.Prime := Fact.out
  have hp_ge : 2 * g + 1 ≤ p := by
    have hp2 := hp_prime.two_le
    omega
  set r := (i.1 + 1) * p - (j.1 + 1)
  have hj_le : j.1 + 1 ≤ p := cm_nat_le_mul hgp j
  have hr_decomp : r = i.1 * p + (p - 1 - j.1) := by
    dsimp only [r]
    have hmul : (i.1 + 1) * p = i.1 * p + p := by ring
    omega
  have hr_mod : r % p = p - 1 - j.1 := by
    rw [hr_decomp, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hmod : k.choose r ≡ (k % p).choose (r % p) * (k / p).choose (r / p) [MOD p] :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat
  have hprod_ne : (k % p).choose (r % p) * (k / p).choose (r / p) % p ≠ 0 := by
    rwa [← hmod]
  have hmod_ne : (k % p).choose (r % p) ≠ 0 := fun h0 ↦
    hprod_ne (by simp [h0])
  have hmod_le : r % p ≤ k % p := by
    by_contra hlt
    exact hmod_ne (Nat.choose_eq_zero_of_lt (not_le.mp hlt))
  have hk_mod_lt : k % p < p := Nat.mod_lt k hp_prime.pos
  rw [hr_mod] at hmod_le
  have hk_div_lt : k / p < g := by
    by_contra hge
    have hge' : g ≤ k / p := not_lt.mp hge
    have hdiv_add : k = (k / p) * p + k % p := by
      rw [mul_comm]; exact (Nat.div_add_mod k p).symm
    have h1 : g * p ≤ (k / p) * p := Nat.mul_le_mul_right p hge'
    have hgp_eq : (g + 1) * p = g * p + p := by ring
    omega
  refine ⟨⟨k / p, hk_div_lt⟩, ⟨p - 1 - k % p, by omega⟩, ?_⟩
  dsimp only
  have hdiv_add : k = (k / p) * p + k % p := by
    rw [mul_comm]; exact (Nat.div_add_mod k p).symm
  have hdiv_succ : (k / p + 1) * p = (k / p) * p + p := by ring
  omega

/-- **Affine invariance of Cartier--Manin entries**: for an odd prime `p`, `g ≤ (p - 1)/2`,
characteristic-`p` ring `K`, and `f : K[X]` of degree at most `2 * g + 1`, every entry of
`cartierManinMatrixOf p g (f.comp (C a * X + C b))` is an explicit `K`-linear combination of
entries of `cartierManinMatrixOf p g f` obtained via Lucas's theorem. -/
theorem cartierManinMatrixOf_comp_linear_apply {p g : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hgp : g ≤ (p - 1) / 2) {K : Type*} [CommRing K] [CharP K p]
    {f : K[X]} (hf : f.natDegree ≤ 2 * g + 1) (a b : K) (i j : Fin g) :
    cartierManinMatrixOf p g (f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) i j =
      ∑ i' : Fin g, ∑ j' : Fin g,
        (((i'.1.choose i.1 * (p - 1 - j'.1).choose (p - 1 - j.1) : ℕ) : K) *
          a ^ ((i.1 + 1) * p - (j.1 + 1)) *
          b ^ (((i'.1 + 1) * p - (j'.1 + 1)) - ((i.1 + 1) * p - (j.1 + 1)))) *
        cartierManinMatrixOf p g f i' j' := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by obtain ⟨t, ht⟩ := hp_odd; omega
  have hm_lt_p : m < p := by have := hp_prime.two_le; omega
  set r := (i.1 + 1) * p - (j.1 + 1)
  have hr_le : j.1 + 1 ≤ (i.1 + 1) * p :=
    (cm_nat_le_mul hgp j).trans (Nat.le_mul_of_pos_left p (Nat.succ_pos i.1))
  rw [cartierManinMatrixOf_apply_of_le _ hr_le]
  set P := f ^ m
  have hP_deg : P.natDegree < (g + 1) * p - g := by
    have h1 : P.natDegree ≤ m * f.natDegree := Polynomial.natDegree_pow_le
    have h2 : m * f.natDegree ≤ m * (2 * g + 1) := Nat.mul_le_mul_left m hf
    have h3 : m * (2 * g + 1) = (p - 1) * g + m := by
      calc
        m * (2 * g + 1) = (2 * m) * g + m := by ring
        _ = (p - 1) * g + m := by rw [h2m]
    have h4 : (p - 1) * g + m < (g + 1) * p - g := by
      have hmul : (p - 1) * g = g * p - g := by rw [Nat.sub_mul, one_mul, mul_comm p g]
      have hle : g ≤ g * p := Nat.le_mul_of_pos_right g hp_prime.pos
      have hgp_eq : (g + 1) * p = g * p + p := by ring
      omega
    exact lt_of_le_of_lt (h1.trans h2) (h3 ▸ h4)
  have hP_lt_gp : P.natDegree < (g + 1) * p := lt_of_lt_of_le hP_deg (Nat.sub_le _ _)
  rw [coeff_comp_linear_eq_sum_range hP_lt_gp a b]
  let idx : Fin g × Fin g → ℕ := fun x ↦ (x.1.1 + 1) * p - (x.2.1 + 1)
  have hidx_decomp : ∀ x : Fin g × Fin g, idx x = x.1.1 * p + (p - 1 - x.2.1) := fun x ↦ by
    dsimp only [idx]
    have hx2 : x.2.1 + 1 ≤ p := cm_nat_le_mul hgp x.2
    have hmul : (x.1.1 + 1) * p = x.1.1 * p + p := by ring
    omega
  have hidx_div : ∀ x : Fin g × Fin g, idx x / p = x.1.1 := fun x ↦ by
    rw [hidx_decomp x, add_comm, Nat.add_mul_div_right _ _ hp_prime.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have hidx_mod : ∀ x : Fin g × Fin g, idx x % p = p - 1 - x.2.1 := fun x ↦ by
    rw [hidx_decomp x, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hidx_inj : ∀ x y : Fin g × Fin g, idx x = idx y → x = y := fun x y hxy ↦ by
    have h1 : x.1.1 = y.1.1 := by rw [← hidx_div x, ← hidx_div y, hxy]
    have h2 : p - 1 - x.2.1 = p - 1 - y.2.1 := by rw [← hidx_mod x, ← hidx_mod y, hxy]
    have hx2 : x.2.1 + 1 ≤ p := cm_nat_le_mul hgp x.2
    have hy2 : y.2.1 + 1 ≤ p := cm_nat_le_mul hgp y.2
    exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
  have hidx_lt : ∀ x : Fin g × Fin g, idx x < (g + 1) * p := fun x ↦ by
    dsimp only [idx]
    have hx1 : x.1.1 + 1 ≤ g := x.1.2
    have hmul : (x.1.1 + 1) * p ≤ g * p := Nat.mul_le_mul_right p hx1
    have hgp_lt : g * p < (g + 1) * p := by nlinarith [hp_prime.pos]
    omega
  have hr_div : r / p = i.1 := hidx_div (i, j)
  have hr_mod : r % p = p - 1 - j.1 := hidx_mod (i, j)
  have hlucas_idx : ∀ x : Fin g × Fin g,
      ((idx x).choose r : K) =
        ((x.1.1.choose i.1 * (p - 1 - x.2.1).choose (p - 1 - j.1) : ℕ) : K) := fun x ↦ by
    have hmod : (idx x).choose r ≡
        ((idx x % p).choose (r % p) * (idx x / p).choose (r / p)) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have hcast := (CharP.natCast_eq_natCast K p).mpr hmod
    rw [hidx_mod, hidx_div, hr_mod, hr_div] at hcast
    rw [hcast, mul_comm]
  have hsub : (Finset.univ : Finset (Fin g × Fin g)).image idx ⊆
      Finset.range ((g + 1) * p) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨x, _, rfl⟩
    exact Finset.mem_range.mpr (hidx_lt x)
  have hzero_off : ∀ k ∈ Finset.range ((g + 1) * p),
      k ∉ (Finset.univ : Finset (Fin g × Fin g)).image idx →
      P.coeff k * ((k.choose r : K) * b ^ (k - r)) * a ^ r = 0 := by
    intro k _ hnot_mem
    by_cases hPk : P.coeff k = 0
    · simp [hPk]
    · have hk_lt : k < (g + 1) * p - g :=
        lt_of_le_of_lt (Polynomial.le_natDegree_of_ne_zero hPk) hP_deg
      by_cases hch : (k.choose r : K) = 0
      · simp [hch]
      · exfalso
        have hmod_ne : k.choose r % p ≠ 0 := fun h0 ↦ hch <| by
          rw [CharP.cast_eq_zero_iff K p, Nat.dvd_iff_mod_eq_zero]
          exact h0
        obtain ⟨i', j', hij'⟩ := mem_image_cartierIdx_of_choose_ne_zero hgp hk_lt hmod_ne
        exact hnot_mem (Finset.mem_image.mpr ⟨(i', j'), Finset.mem_univ _, hij'⟩)
  rw [← Finset.sum_subset hsub hzero_off,
    Finset.sum_image (fun x _ y _ hxy ↦ hidx_inj x y hxy), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  have hij' : j'.1 + 1 ≤ (i'.1 + 1) * p :=
    (cm_nat_le_mul hgp j').trans (Nat.le_mul_of_pos_left p (Nat.succ_pos i'.1))
  rw [cartierManinMatrixOf_apply_of_le _ hij', hlucas_idx (i', j')]
  dsimp only [idx, P, m, r]
  ring

/-- If `cartierManinMatrixOf p g f = 0`, then `cartierManinMatrixOf p g (f.comp (C a.1 * X + C b))
= 0` for any `a : Kˣ` and `b : K` when `g ≤ (p - 1) / 2` and `f.natDegree ≤ 2 * g + 1`. -/
theorem cartierManinMatrixOf_comp_linear_eq_zero {p g : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hgp : g ≤ (p - 1) / 2) {K : Type*} [CommRing K] [CharP K p]
    {f : K[X]} (hf : f.natDegree ≤ 2 * g + 1) (a : Kˣ) (b : K)
    (hcm : cartierManinMatrixOf p g f = 0) :
    cartierManinMatrixOf p g (f.comp (Polynomial.C a.1 * Polynomial.X + Polynomial.C b)) = 0 := by
  ext i j
  rw [cartierManinMatrixOf_comp_linear_apply hp2 hgp hf a.1 b i j, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
  have h0 : cartierManinMatrixOf p g f i' j' = 0 := by rw [hcm]; rfl
  rw [h0, mul_zero]

private lemma rosenhainPoly_comp_one_sub {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (a : ι → R) :
    (Polynomial.rosenhainPoly a).comp (-Polynomial.X + 1) =
      (-1 : R[X]) ^ (Fintype.card ι + 2) * Polynomial.rosenhainPoly (fun i ↦ 1 - a i) := by
  rw [Polynomial.rosenhainPoly_def, Polynomial.rosenhainPoly_def, Polynomial.mul_comp,
    Polynomial.mul_comp, Polynomial.X_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.one_comp, Polynomial.prod_comp]
  have hprod : (∏ i : ι, ((-Polynomial.X + 1 : R[X]) - Polynomial.C (a i))) =
      (-1 : R[X]) ^ Fintype.card ι * ∏ i : ι, (Polynomial.X - Polynomial.C (1 - a i)) := by
    have hterm : ∀ i : ι, ((-Polynomial.X + 1 : R[X]) - Polynomial.C (a i)) =
        (-1 : R[X]) * (Polynomial.X - Polynomial.C (1 - a i)) := fun i ↦ by
      rw [map_sub, map_one]; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  simp_rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  rw [hprod, pow_add, pow_two]
  ring

private lemma rosenhainPoly_comp_linear_coalesce {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : ι → K) {k l : ι} (hkl : k ≠ l) (hc : a k = a l) (hc0 : a k ≠ 0) :
    let c := a k
    let b : ι → K := fun i ↦
      if i = k then (c - 1) / c else if i = l then 0 else (c - a i) / c
    (Polynomial.rosenhainPoly a).comp (Polynomial.C (-c) * Polynomial.X + Polynomial.C c) =
      Polynomial.C ((-c) ^ (Fintype.card ι + 2)) * Polynomial.rosenhainPoly b := by
  intro c b
  have hlk : l ≠ k := hkl.symm
  rw [Polynomial.rosenhainPoly_def, Polynomial.rosenhainPoly_def, Polynomial.mul_comp,
    Polynomial.mul_comp, Polynomial.X_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.one_comp, Polynomial.prod_comp]
  have hfactor : ∀ r : K,
      ((Polynomial.C (-c) * Polynomial.X + Polynomial.C c) - Polynomial.C r) =
        Polynomial.C (-c) * (Polynomial.X - Polynomial.C ((c - r) / c)) := fun r ↦ by
    have hcr : (-c) * ((c - r) / c) = r - c := by
      rw [neg_mul, mul_div_cancel₀ _ hc0]
      ring
    rw [mul_sub, ← Polynomial.C_mul, hcr, map_sub]
    ring
  have hX : (Polynomial.C (-c) * Polynomial.X + Polynomial.C c) =
      Polynomial.C (-c) * (Polynomial.X - 1) := by
    rw [← Polynomial.C_1, ← sub_zero (Polynomial.C (-c) * Polynomial.X + Polynomial.C c),
      ← Polynomial.C_0, hfactor 0, sub_zero, div_self hc0, Polynomial.C_1]
  have hX1 : ((Polynomial.C (-c) * Polynomial.X + Polynomial.C c) - 1) =
      Polynomial.C (-c) * (Polynomial.X - Polynomial.C ((c - 1) / c)) := by
    rw [← Polynomial.C_1]; exact hfactor 1
  have hprod_left : (∏ i : ι, ((Polynomial.C (-c) * Polynomial.X + Polynomial.C c) -
        Polynomial.C (a i))) =
      Polynomial.C (-c) ^ Fintype.card ι *
        (Polynomial.X * Polynomial.X *
          ∏ i ∈ (Finset.univ.erase k).erase l,
            (Polynomial.X - Polynomial.C ((c - a i) / c))) := by
    have hfact_prod : (∏ i : ι, ((Polynomial.C (-c) * Polynomial.X + Polynomial.C c) -
        Polynomial.C (a i))) =
        Polynomial.C (-c) ^ Fintype.card ι *
          ∏ i : ι, (Polynomial.X - Polynomial.C ((c - a i) / c)) := by
      simp_rw [fun i ↦ hfactor (a i), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [hfact_prod]
    congr 1
    have hk_mem : k ∈ (Finset.univ : Finset ι) := Finset.mem_univ k
    have hl_mem : l ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩
    rw [← Finset.mul_prod_erase _ _ hk_mem, ← Finset.mul_prod_erase _ _ hl_mem]
    have hck : (c - a k) / c = 0 := by simp [c]
    have hcl : (c - a l) / c = 0 := by simp [c, hc]
    simp only [hck, hcl, Polynomial.C_0, sub_zero, mul_assoc]
  have hprod_right : (∏ i : ι, (Polynomial.X - Polynomial.C (b i))) =
      (Polynomial.X - Polynomial.C ((c - 1) / c)) * Polynomial.X *
        ∏ i ∈ (Finset.univ.erase k).erase l, (Polynomial.X - Polynomial.C ((c - a i) / c)) := by
    have hk_mem : k ∈ (Finset.univ : Finset ι) := Finset.mem_univ k
    have hl_mem : l ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩
    rw [← Finset.mul_prod_erase _ _ hk_mem, ← Finset.mul_prod_erase _ _ hl_mem]
    have hbk : b k = (c - 1) / c := by simp [b]
    have hbl : b l = 0 := by simp [b, hlk]
    rw [hbk, hbl, Polynomial.C_0, sub_zero, mul_assoc]
    congr 1
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi1 : i ≠ l := (Finset.mem_erase.mp hi).1
    have hi2 : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [b, hi1, hi2]
  simp_rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  rw [hprod_left, hX1, hX, hprod_right, map_pow, pow_add, pow_two]
  ring

private lemma rosenhainPoly_comp_equiv {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (a : ι → R) (σ : Equiv.Perm ι) :
    Polynomial.rosenhainPoly (a ∘ σ) = Polynomial.rosenhainPoly a := by
  rw [Polynomial.rosenhainPoly_def, Polynomial.rosenhainPoly_def]
  congr 1
  exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- **Rosenhain branch-point reduction**: if `2 ≤ g ≤ (p - 1) / 2` over a field `K` of
characteristic `p`, `cartierManinMatrixOf p g (Polynomial.rosenhainPoly a) = 0`, and the branch
points `{0, 1, a 0, ..., a (2g-2)}` are not distinct, then there exists `b : Fin (2 * g - 1) → K`
with last coordinate `b ⟨2 * g - 2, _⟩ = 0` and
`cartierManinMatrixOf p g (Polynomial.rosenhainPoly b) = 0`. -/
theorem exists_rosenhain_zero_last_cartierManinMatrixOf_eq_zero {p g : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hg2 : 2 ≤ g) (hgp : g ≤ (p - 1) / 2) {K : Type*} [Field K] [CharP K p]
    {a : Fin (2 * g - 1) → K}
    (hcm : cartierManinMatrixOf p g (Polynomial.rosenhainPoly a) = 0)
    (hnot : ¬ ((∀ k, a k ≠ 0 ∧ a k ≠ 1) ∧ Function.Injective a)) :
    ∃ b : Fin (2 * g - 1) → K, b ⟨2 * g - 2, by omega⟩ = 0 ∧
      cartierManinMatrixOf p g (Polynomial.rosenhainPoly b) = 0 := by
  classical
  have hf_deg : (Polynomial.rosenhainPoly a).natDegree ≤ 2 * g + 1 :=
    (Polynomial.natDegree_rosenhainPoly_le a).trans (by rw [Fintype.card_fin]; omega)
  let last : Fin (2 * g - 1) := ⟨2 * g - 2, by omega⟩
  by_cases h0 : ∃ k, a k = 0
  · obtain ⟨k, hk⟩ := h0
    refine ⟨a ∘ Equiv.swap k last, ?_, ?_⟩
    · change a (Equiv.swap k last last) = 0
      simpa using hk
    · rwa [rosenhainPoly_comp_equiv]
  · by_cases h1 : ∃ k, a k = 1
    · obtain ⟨k, hk⟩ := h1
      let a' : Fin (2 * g - 1) → K := fun i ↦ 1 - a i
      have ha'k : a' k = 0 := by simp [a', hk]
      have hcomp := cartierManinMatrixOf_comp_linear_eq_zero hp2 hgp hf_deg
        (-1 : Kˣ) 1 hcm
      have heq : (Polynomial.rosenhainPoly a).comp
          (Polynomial.C (-1 : Kˣ).1 * Polynomial.X + Polynomial.C 1) =
          Polynomial.C ((-1 : K) ^ (2 * g + 1)) * Polynomial.rosenhainPoly a' := by
        simpa [Fintype.card_fin, show 2 * g - 1 + 2 = 2 * g + 1 by omega, a',
          Units.val_neg, Units.val_one, map_neg, map_one, map_pow, neg_one_mul] using
          rosenhainPoly_comp_one_sub a
      rw [heq, cartierManinMatrixOf_C_mul] at hcomp
      have hunit : ((-1 : K) ^ (2 * g + 1)) ^ ((p - 1) / 2) ≠ 0 :=
        pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      have hcm' : cartierManinMatrixOf p g (Polynomial.rosenhainPoly a') = 0 := by
        ext i j
        have hij := congr_fun (congr_fun hcomp i) j
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero] at hij
        exact hij.resolve_left hunit
      refine ⟨a' ∘ Equiv.swap k last, ?_, ?_⟩
      · change a' (Equiv.swap k last last) = 0
        simpa using ha'k
      · rwa [rosenhainPoly_comp_equiv]
    · push Not at h0 h1
      have hnot_inj : ¬ Function.Injective a := fun hinj ↦
        hnot ⟨fun k ↦ ⟨h0 k, h1 k⟩, hinj⟩
      rw [Function.Injective] at hnot_inj
      push Not at hnot_inj
      obtain ⟨k, l, hkl_eq, hkl⟩ := hnot_inj
      let c := a k
      have hc0 : c ≠ 0 := h0 k
      let b' : Fin (2 * g - 1) → K := fun i ↦
        if i = k then (c - 1) / c else if i = l then 0 else (c - a i) / c
      have hb'l : b' l = 0 := by simp [b', hkl.symm]
      let u : Kˣ := Units.mk0 (-c) (neg_ne_zero.mpr hc0)
      have hcomp := cartierManinMatrixOf_comp_linear_eq_zero hp2 hgp hf_deg u c hcm
      have heq : (Polynomial.rosenhainPoly a).comp
          (Polynomial.C u.1 * Polynomial.X + Polynomial.C c) =
          Polynomial.C ((-c) ^ (2 * g + 1)) * Polynomial.rosenhainPoly b' := by
        simpa [u, c, b', Fintype.card_fin, show 2 * g - 1 + 2 = 2 * g + 1 by omega] using
          rosenhainPoly_comp_linear_coalesce a hkl hkl_eq hc0
      rw [heq, cartierManinMatrixOf_C_mul] at hcomp
      have hunit : ((-c) ^ (2 * g + 1)) ^ ((p - 1) / 2) ≠ 0 :=
        pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr hc0))
      have hcm' : cartierManinMatrixOf p g (Polynomial.rosenhainPoly b') = 0 := by
        ext i j
        have hij := congr_fun (congr_fun hcomp i) j
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_eq_zero] at hij
        exact hij.resolve_left hunit
      refine ⟨b' ∘ Equiv.swap l last, ?_, ?_⟩
      · change b' (Equiv.swap l last last) = 0
        simpa using hb'l
      · rwa [rosenhainPoly_comp_equiv]

end AffineInvariance

section HassePolynomial

/-- The Deuring--Igusa genus-1 Hasse polynomial
`H_p(X) = ∑ i ∈ Finset.range ((p - 1) / 2 + 1), C ((((p - 1) / 2).choose i : R) ^ 2) * X ^ i`.
-/
noncomputable def hassePoly (p : ℕ) {R : Type*} [CommRing R] : R[X] :=
  ∑ i ∈ Finset.range ((p - 1) / 2 + 1),
    Polynomial.C ((((p - 1) / 2).choose i : R) ^ 2) * Polynomial.X ^ i

/-- Definitional expansion of `PaperLib.AlgebraicGeometry.hassePoly`. -/
theorem hassePoly_def (p : ℕ) {R : Type*} [CommRing R] :
    hassePoly p (R := R) =
      ∑ i ∈ Finset.range ((p - 1) / 2 + 1),
        Polynomial.C ((((p - 1) / 2).choose i : R) ^ 2) * Polynomial.X ^ i := by
  rfl

/-- Coefficient formula for `PaperLib.AlgebraicGeometry.hassePoly`. -/
theorem hassePoly_coeff (p : ℕ) {R : Type*} [CommRing R] (k : ℕ) :
    (hassePoly p (R := R)).coeff k =
      if k ≤ (p - 1) / 2 then (((p - 1) / 2).choose k : R) ^ 2 else 0 := by
  rw [hassePoly_def]
  change (Polynomial.lcoeff R k) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

/-- Mapping coefficients along `φ : R →+* S` commutes with `hassePoly`. -/
@[simp]
theorem map_hassePoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p : ℕ) :
    (hassePoly p (R := R)).map φ = hassePoly p (R := S) := by
  ext k
  rw [Polynomial.coeff_map, hassePoly_coeff, hassePoly_coeff]
  split_ifs <;> simp

/-- `hassePoly p` evaluates to `1` at `0`. -/
@[simp]
theorem eval_zero_hassePoly (p : ℕ) {R : Type*} [CommRing R] :
    (hassePoly p (R := R)).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, hassePoly_coeff]
  simp

private lemma choose_pred_zmod {p k : ℕ} [Fact p.Prime] (hk : k < p) :
    ((p - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul := Nat.choose_succ_right_eq (p - 1) k
    have hmul_z : ((k + 1 : ℕ) : ZMod p) * ((p - 1).choose (k + 1) : ZMod p) =
        ((p - 1 - k : ℕ) : ZMod p) * ((p - 1).choose k : ZMod p) := by
      have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) hmul
      simpa [Nat.cast_mul, mul_comm] using hcast
    have hsub_z : ((p - 1 - k : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
      have hadd : (p - 1 - k) + (k + 1) = p := by omega
      have hcast := congrArg (fun n : ℕ ↦ (n : ZMod p)) hadd
      rw [Nat.cast_add, ZMod.natCast_self] at hcast
      linear_combination hcast
    have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ k + 1 := (ZMod.natCast_eq_zero_iff (k + 1) p).mp h0
      exact (Nat.le_of_dvd (Nat.succ_pos k) hdvd).not_gt hk
    rw [hsub_z, ih (by omega)] at hmul_z
    refine mul_left_cancel₀ hk1_ne ?_
    rw [hmul_z, pow_succ']
    ring

/-- Over `ZMod p` for a prime `p`, `(hassePoly p).eval 1 = (-1 : ZMod p) ^ ((p - 1) / 2)`. -/
theorem eval_one_hassePoly (p : ℕ) [Fact p.Prime] :
    (hassePoly p (R := ZMod p)).eval 1 = (-1 : ZMod p) ^ ((p - 1) / 2) := by
  have hp_prime : p.Prime := Fact.out
  rcases hp_prime.eq_two_or_odd with hp2 | hp_odd
  · subst hp2
    simp [hassePoly_def]
  · set m := (p - 1) / 2
    have h2m : 2 * m = p - 1 := by omega
    have hm_lt : m < p := by omega
    have hvand := Nat.sum_range_choose_sq m
    change (Polynomial.evalRingHom (1 : ZMod p)) (hassePoly p) = _
    rw [hassePoly_def, map_sum]
    simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X, one_pow, mul_one]
    simp_rw [← Nat.cast_pow, ← Nat.cast_sum]
    rw [hvand, h2m]
    exact choose_pred_zmod hm_lt

/-- Over any field `K` of prime characteristic `p`, `(hassePoly p).eval 1 ≠ 0`. -/
theorem eval_one_hassePoly_ne_zero {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    (hassePoly p (R := K)).eval 1 ≠ 0 := by
  let φ : ZMod p →+* K := ZMod.castHom dvd_rfl K
  have hev : (hassePoly p (R := K)).eval 1 = φ ((hassePoly p (R := ZMod p)).eval 1) := by
    rw [← map_one φ, ← Polynomial.eval_map_apply, map_hassePoly]
  rw [hev, eval_one_hassePoly, map_pow, map_neg, map_one]
  exact pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0))

private lemma coeff_X_sub_C_pow_of_le {A : Type*} [CommRing A] (r : A) {m i : ℕ}
    (hi : i ≤ m) :
    ((Polynomial.X - Polynomial.C r) ^ m).coeff i = (-r) ^ (m - i) * (m.choose i : A) := by
  rw [sub_eq_add_neg, add_pow]
  change (Polynomial.lcoeff A i) _ = _
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (Polynomial.lcoeff A i)
          (Polynomial.X ^ j * (-Polynomial.C r) ^ (m - j) * (m.choose j : A[X])) =
        if i = j then (-r) ^ (m - j) * (m.choose j : A) else 0 := fun j _ ↦ by
    simp only [Polynomial.lcoeff_apply, ← Polynomial.C_neg, ← Polynomial.C_pow,
      ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul]
    rw [mul_comm (Polynomial.X ^ j), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hj
    · subst hj; simp
    · simp
  simp only [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_succ_iff, hi, ↓reduceIte]

/-- For odd `p` over any commutative ring `R`, the `(p - 1)`-th universal Cartier--Manin entry
in genus `1` equals
`(-1 : R) ^ ((p - 1) / 2) • Polynomial.aeval (MvPolynomial.X 0) (hassePoly p (R := R))`. -/
theorem cartierManinEntry_one_sub_one (R : Type*) [CommRing R] {p : ℕ} (hp : Odd p) :
    cartierManinEntry R p 1 ((p - 1 : ℕ) : ℤ) =
      (-1 : R) ^ ((p - 1) / 2) •
        Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R)
          (hassePoly p (R := R)) := by
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by obtain ⟨t, ht⟩ := hp; omega
  let P₁ : (MvPolynomial (Fin 1) R)[X] := Polynomial.X - 1
  let P₂ : (MvPolynomial (Fin 1) R)[X] := Polynomial.X - Polynomial.C (MvPolynomial.X (0 : Fin 1))
  rw [cartierManinEntry_natCast, universalRosenhainPoly_def, Polynomial.rosenhainPoly_def,
    Fin.prod_univ_one, mul_pow, mul_pow, mul_assoc]
  change ((Polynomial.X ^ m * (P₁ ^ m * P₂ ^ m)).coeff (p - 1)) = _
  rw [← h2m, two_mul, Polynomial.coeff_X_pow_mul, Polynomial.coeff_mul]
  change ∑ a ∈ Finset.antidiagonal m, (P₁ ^ m).coeff a.1 * (P₂ ^ m).coeff a.2 = _
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (P₁ ^ m).coeff a * (P₂ ^ m).coeff b)]
  have haeval : Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R)
      (hassePoly p (R := R)) =
      ∑ i ∈ Finset.range (m + 1),
        (((m.choose i : R) ^ 2) • (MvPolynomial.X (0 : Fin 1)) ^ i) := by
    rw [hassePoly_def, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [m, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [haeval, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (P₁ ^ m).coeff i =
      (-1 : MvPolynomial (Fin 1) R) ^ (m - i) * (m.choose i : MvPolynomial (Fin 1) R) := by
    simpa [P₁] using coeff_X_sub_C_pow_of_le (1 : MvPolynomial (Fin 1) R) him
  have h2 : (P₂ ^ m).coeff (m - i) =
      (-MvPolynomial.X 0) ^ i * (m.choose (m - i) : MvPolynomial (Fin 1) R) := by
    simpa [P₂, show m - (m - i) = i by omega] using
      coeff_X_sub_C_pow_of_le (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R)
        (Nat.sub_le m i)
  have hneg : (-MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ i =
      (-1) ^ i * MvPolynomial.X 0 ^ i := neg_pow _ _
  rw [h1, h2, Nat.choose_symm him, hneg]
  have hpowm : (-1 : MvPolynomial (Fin 1) R) ^ (m - i) * (-1) ^ i = (-1) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel him]
  calc
    (-1 : MvPolynomial (Fin 1) R) ^ (m - i) * ↑(m.choose i) *
        ((-1) ^ i * MvPolynomial.X 0 ^ i * ↑(m.choose i))
        = ((-1 : MvPolynomial (Fin 1) R) ^ (m - i) * (-1) ^ i) *
            ((↑(m.choose i) : MvPolynomial (Fin 1) R) ^ 2 * MvPolynomial.X 0 ^ i) := by ring
    _ = (-1 : MvPolynomial (Fin 1) R) ^ m *
          ((↑(m.choose i) : MvPolynomial (Fin 1) R) ^ 2 * MvPolynomial.X 0 ^ i) := by rw [hpowm]
    _ = (-1 : R) ^ m • ((m.choose i : R) ^ 2 • MvPolynomial.X 0 ^ i) := by
          simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Specialization of `cartierManinEntry_one_sub_one` to `ZMod p` for an odd prime `p`. -/
theorem cartierManinEntry_zmod_one_sub_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    cartierManinEntry (ZMod p) p 1 ((p - 1 : ℕ) : ℤ) =
      (-1 : ZMod p) ^ ((p - 1) / 2) •
        Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod p))
          (hassePoly p (R := ZMod p)) :=
  cartierManinEntry_one_sub_one (ZMod p) ((Fact.out : p.Prime).odd_of_ne_two hp2)

/-- In genus `1` over a field `K` of odd prime characteristic `p`, vanishing of the Cartier--Manin
matrix of `Polynomial.rosenhainPoly a` forces `a 0 ≠ 0` and `a 0 ≠ 1`, hence separability. -/
theorem separable_rosenhainPoly_of_cartierManinMatrixOf_eq_zero_genus_one {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {K : Type*} [Field K] [CharP K p] {a : Fin 1 → K}
    (hcm : cartierManinMatrixOf p 1 (Polynomial.rosenhainPoly a) = 0) :
    (Polynomial.rosenhainPoly a).Separable := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hp1 : 1 ≤ p := hp_prime.pos
  have hentry : MvPolynomial.eval a (cartierManinEntry K p 1 ((p - 1 : ℕ) : ℤ)) =
      (-1 : K) ^ ((p - 1) / 2) * (hassePoly p (R := K)).eval (a 0) := by
    rw [cartierManinEntry_one_sub_one K hp_odd, Algebra.smul_def, map_mul,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
    congr 1
    change MvPolynomial.eval a _ = (Polynomial.evalRingHom (a 0)) (hassePoly p (R := K))
    rw [hassePoly_def, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  have hcm00 : MvPolynomial.eval a (cartierManinEntry K p 1 ((p - 1 : ℕ) : ℤ)) = 0 := by
    have hev : (cartierManinMatrix K p 1).map (MvPolynomial.eval a) 0 0 =
        cartierManinMatrixOf p 1 (Polynomial.rosenhainPoly a) 0 0 := by
      rw [mapMatrix_eval_cartierManinMatrix]
    rw [hcm, Matrix.zero_apply, Matrix.map_apply, cartierManinMatrix_apply] at hev
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul] at hev
    have hidx : (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) := (Int.ofNat_sub hp1).symm
    rw [hidx] at hev
    exact hev
  rw [hcm00] at hentry
  have heval0 : (hassePoly p (R := K)).eval (a 0) = 0 :=
    (mul_eq_zero.mp hentry.symm).resolve_left
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [Polynomial.separable_rosenhainPoly_iff]
  refine ⟨fun i ↦ ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩, Function.injective_of_subsingleton a⟩
  · have ha0 : a 0 = 0 := by rw [← Fin.eq_zero i]; exact h0
    rw [ha0, eval_zero_hassePoly] at heval0
    exact one_ne_zero heval0
  · have ha0 : a 0 = 1 := by rw [← Fin.eq_zero i]; exact h1
    rw [ha0] at heval0
    exact eval_one_hassePoly_ne_zero p heval0

end HassePolynomial

section UnitEntryTheorem

/-- **Unit-entry theorem for polynomials**: for odd `p` and `g > (p - 1) / 2`, any monic
polynomial `f : R[X]` of degree `2 * g + 1` has a `1` entry in `cartierManinMatrixOf p g f`. -/
theorem exists_cartierManinMatrixOf_eq_one {R : Type*} [CommRing R] {p g : ℕ} (hp : Odd p)
    (hpg : (p - 1) / 2 < g) {f : R[X]} (hf_monic : f.Monic) (hf_deg : f.natDegree = 2 * g + 1) :
    ∃ i j : Fin g, cartierManinMatrixOf p g f i j = 1 := by
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by obtain ⟨t, ht⟩ := hp; omega
  have hp1 : 1 ≤ p := by obtain ⟨t, ht⟩ := hp; omega
  let i : Fin g := ⟨g - 1, by omega⟩
  let j : Fin g := ⟨g - m - 1, by omega⟩
  refine ⟨i, j, ?_⟩
  have hij_le : j.1 + 1 ≤ (i.1 + 1) * p := by
    dsimp only [i, j]
    have h2 : g ≤ g * p := Nat.le_mul_of_pos_right g hp1
    have hgp_eq : (g - 1 + 1) * p = g * p := by rw [Nat.sub_add_cancel (by omega)]
    omega
  rw [cartierManinMatrixOf_apply_of_le f hij_le]
  have hidx : (i.1 + 1) * p - (j.1 + 1) = m * (2 * g + 1) := by
    dsimp only [i, j]
    have hsub : (g - m - 1) + 1 = g - m := by omega
    have hadd : (g - 1) + 1 = g := by omega
    rw [hadd, hsub]
    have hp_eq : p = 2 * m + 1 := by omega
    have hmul : g * (2 * m + 1) = m * (2 * g + 1) + (g - m) := by
      have hring : m * (2 * g + 1) = 2 * m * g + m := by ring
      calc
        g * (2 * m + 1) = 2 * m * g + g := by ring
        _ = m * (2 * g + 1) + (g - m) := by omega
    have hgp_eq : g * p = g * (2 * m + 1) := by rw [hp_eq]
    rw [hgp_eq, hmul]
    omega
  rw [hidx, ← hf_deg, ← hf_monic.natDegree_pow m]
  exact (hf_monic.pow m).leadingCoeff

/-- **Unit-entry theorem for the universal Cartier--Manin matrix**: for an odd prime `p`,
`(p - 1) / 2 < g`, and any nontrivial commutative ring `R`, there exist `i, j : Fin g` such that
`cartierManinMatrix R p g i j = 1`. -/
theorem exists_cartierManinMatrix_eq_one (R : Type*) [CommRing R] [Nontrivial R] {p g : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hpg : (p - 1) / 2 < g) :
    ∃ i j : Fin g, cartierManinMatrix R p g i j = 1 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hg1 : 1 ≤ g := by omega
  obtain ⟨i, j, hij⟩ := exists_cartierManinMatrixOf_eq_one hp_odd hpg
    (monic_universalRosenhainPoly R g) (natDegree_universalRosenhainPoly_of_pos R hg1)
  refine ⟨i, j, ?_⟩
  simpa [cartierManinMatrix_apply, cartierManinMatrixOf_apply, cartierManinEntry_def] using hij

/-- When `(p - 1) / 2 < g` for an odd prime `p` over a nontrivial commutative ring `R`, the
universal Cartier--Manin matrix `cartierManinMatrix R p g` is nonzero. -/
theorem cartierManinMatrix_ne_zero_of_lt (R : Type*) [CommRing R] [Nontrivial R] {p g : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hpg : (p - 1) / 2 < g) :
    cartierManinMatrix R p g ≠ 0 := by
  intro h0
  obtain ⟨i, j, hij⟩ := exists_cartierManinMatrix_eq_one R hp2 hpg
  have hzero : cartierManinMatrix R p g i j = 0 := by rw [h0]; rfl
  exact one_ne_zero (hij.symm.trans hzero)

end UnitEntryTheorem

section ConcreteWitnesses

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem superspecial_smooth_genus1_p3_witness :
    let a : Fin 1 → ZMod 3 := ![2]
    cartierManinMatrixOf 3 1 (Polynomial.rosenhainPoly a) = 0 ∧
      (cartierManinMatrix (ZMod 3) 3 1).map (MvPolynomial.eval a) = 0 ∧
      (Polynomial.rosenhainPoly a).Separable ∧
      SmoothOfRelativeDimension 1
        (hyperellipticAffineScheme (Polynomial.rosenhainPoly a) ↘ Spec (.of (ZMod 3))) ∧
      TauCeti.AlgebraicGeometry.IsRegular
        (hyperellipticAffineScheme (Polynomial.rosenhainPoly a)) := by
  intro a
  have hf_eq : Polynomial.rosenhainPoly a = Polynomial.X ^ 3 - Polynomial.X := by
    rw [Polynomial.rosenhainPoly_def, Fintype.prod_unique]
    have ha0 : a default = (-1 : ZMod 3) := by dsimp only [a]; decide
    rw [ha0, map_neg, map_one]
    ring
  have hcm : cartierManinMatrixOf 3 1 (Polynomial.rosenhainPoly a) = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    rw [cartierManinMatrixOf_apply_of_le _ (by decide), hf_eq]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hsep : (Polynomial.rosenhainPoly a).Separable := by
    rw [Polynomial.separable_rosenhainPoly_iff]
    refine ⟨fun i ↦ ?_, Function.injective_of_subsingleton a⟩
    rw [Fin.eq_zero i]
    dsimp only [a]
    decide
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  refine ⟨hcm, ?_, hsep,
    smoothOfRelativeDimension_hyperellipticAffineScheme hsep h2,
    isRegular_hyperellipticAffineScheme hsep h2⟩
  rw [mapMatrix_eval_cartierManinMatrix, hcm]

private theorem superspecial_smooth_genus2_p5_witness :
    let a : Fin 3 → ZMod 5 := ![2, 3, 4]
    cartierManinMatrixOf 5 2 (Polynomial.rosenhainPoly a) = 0 ∧
      (cartierManinMatrix (ZMod 5) 5 2).map (MvPolynomial.eval a) = 0 ∧
      (Polynomial.rosenhainPoly a).Separable ∧
      SmoothOfRelativeDimension 1
        (hyperellipticAffineScheme (Polynomial.rosenhainPoly a) ↘ Spec (.of (ZMod 5))) ∧
      TauCeti.AlgebraicGeometry.IsRegular
        (hyperellipticAffineScheme (Polynomial.rosenhainPoly a)) := by
  intro a
  have hf_eq : Polynomial.rosenhainPoly a = Polynomial.X ^ 5 - Polynomial.X := by
    rw [Polynomial.rosenhainPoly_def, Fin.prod_univ_three]
    have h2 : Polynomial.C (a 0) = (2 : (ZMod 5)[X]) := by
      change Polynomial.C (2 : ZMod 5) = 2; rw [map_ofNat]
    have h3 : Polynomial.C (a 1) = (-2 : (ZMod 5)[X]) := by
      have ha1 : a 1 = (-2 : ZMod 5) := by dsimp only [a]; decide
      rw [ha1, map_neg, map_ofNat]
    have h4 : Polynomial.C (a 2) = (-1 : (ZMod 5)[X]) := by
      have ha2 : a 2 = (-1 : ZMod 5) := by dsimp only [a]; decide
      rw [ha2, map_neg, map_one]
    have h4eq : (-4 : (ZMod 5)[X]) = 1 := by
      rw [← map_ofNat (Polynomial.C (R := ZMod 5)) 4, ← map_neg,
        show (-4 : ZMod 5) = 1 by decide, map_one]
    calc
      Polynomial.X * (Polynomial.X - 1) *
          ((Polynomial.X - Polynomial.C (a 0)) * (Polynomial.X - Polynomial.C (a 1)) *
            (Polynomial.X - Polynomial.C (a 2)))
          = Polynomial.X * ((Polynomial.X - 1) * (Polynomial.X + 1)) *
              ((Polynomial.X - 2) * (Polynomial.X + 2)) := by
            rw [h2, h3, h4]; ring
      _ = Polynomial.X * (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 + (-4)) := by ring
      _ = Polynomial.X * (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 + 1) := by rw [h4eq]
      _ = Polynomial.X ^ 5 - Polynomial.X := by ring
  have hpow : (Polynomial.rosenhainPoly a) ^ ((5 - 1) / 2) =
      Polynomial.X ^ 10 - Polynomial.C (2 : ZMod 5) * Polynomial.X ^ 6 + Polynomial.X ^ 2 := by
    rw [hf_eq, show (5 - 1) / 2 = 2 by decide]
    have h2eq : Polynomial.C (2 : ZMod 5) = 2 := by rw [map_ofNat]
    rw [h2eq]
    ring
  have hcm : cartierManinMatrixOf 5 2 (Polynomial.rosenhainPoly a) = 0 := by
    ext i j
    have hij : j.1 + 1 ≤ (i.1 + 1) * 5 := by omega
    rw [cartierManinMatrixOf_apply_of_le _ hij, hpow, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hsep : (Polynomial.rosenhainPoly a).Separable := by
    rw [Polynomial.separable_rosenhainPoly_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · dsimp only [a]; fin_cases i <;> decide
    · dsimp only [a] at hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have h2z : (2 : ZMod 5) ≠ 0 := by decide
  refine ⟨hcm, ?_, hsep,
    smoothOfRelativeDimension_hyperellipticAffineScheme hsep h2z,
    isRegular_hyperellipticAffineScheme hsep h2z⟩
  rw [mapMatrix_eval_cartierManinMatrix, hcm]

/-- Sharpness check for `g = 1, p = 3`: at the degenerate parameter `λ = 0`, the Cartier--Manin
matrix does not vanish and the curve scheme is not regular. -/
theorem nonregular_superspecial_check_p3_genus1_zero :
    let a : Fin 1 → ZMod 3 := ![0]
    cartierManinMatrixOf 3 1 (Polynomial.rosenhainPoly a) ≠ 0 ∧
      ¬ TauCeti.AlgebraicGeometry.IsRegular
        (hyperellipticAffineScheme (Polynomial.rosenhainPoly a)) := by
  intro a
  have hf_eq : Polynomial.rosenhainPoly a = Polynomial.X ^ 3 - Polynomial.X ^ 2 := by
    rw [Polynomial.rosenhainPoly_def, Fintype.prod_unique]
    have ha0 : a default = (0 : ZMod 3) := rfl
    rw [ha0, Polynomial.C_0, sub_zero]
    ring
  refine ⟨fun h0 ↦ ?_, fun hreg ↦ ?_⟩
  · have h00 : cartierManinMatrixOf 3 1 (Polynomial.rosenhainPoly a) 0 0 = 0 := by
      rw [h0]; rfl
    rw [cartierManinMatrixOf_apply_of_le _ (by decide), hf_eq] at h00
    simp at h00
  · rw [isRegular_hyperellipticAffineScheme_rosenhainPoly_iff (by decide : (2 : ZMod 3) ≠ 0)]
      at hreg
    exact (hreg.1 0).1 rfl

/-- Sharpness check for the unit-entry bound: in characteristic `3` and genus `2`
(`2 > (3 - 1) / 2`), the universal Cartier--Manin matrix `cartierManinMatrix (ZMod 3) 3 2` is
nonzero. -/
theorem cartierManinMatrix_zmod3_genus2_ne_zero :
    cartierManinMatrix (ZMod 3) 3 2 ≠ 0 :=
  cartierManinMatrix_ne_zero_of_lt (ZMod 3) (by decide) (by decide)

end ConcreteWitnesses

end PaperLib.AlgebraicGeometry
