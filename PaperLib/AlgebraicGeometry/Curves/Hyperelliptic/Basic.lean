module

public import PaperLib.AlgebraicGeometry.Singularity.JacobianCotangent

import PaperLib.AlgebraicGeometry.Singularity.JacobianRegularity
import TauCeti.RingTheory.Smooth.Hypersurface

/-!
# Hyperelliptic Curves in Rosenhain Form: Equations, Smoothness, and Regularity

This module develops the polynomial and scheme-theoretic foundations for affine hyperelliptic curves
$y^2 = f(x)$ and their Rosenhain normal forms
$f(x) = x(x - 1)\prod_i (x - a_i)$ over commutative rings and fields of characteristic $\neq 2$:

1. **Rosenhain polynomials (`PaperLib.Polynomial.rosenhainPoly`)**: definition, monicity, degree
   `Fintype.card ι + 2`, evaluation, roots, and the exact separability characterization
   `PaperLib.Polynomial.separable_rosenhainPoly_iff` over a field `K`:
   `(∀ i, a i ≠ 0 ∧ a i ≠ 1) ∧ Function.Injective a`.
2. **Affine hyperelliptic equations and schemes
   (`PaperLib.AlgebraicGeometry.hyperellipticAffinePoly`,
   `PaperLib.AlgebraicGeometry.hyperellipticAffineScheme`)**: the bivariate polynomial
   $Y^2 - f(X) \in R[X, Y]$, its partial derivatives and evaluations, and the closed subscheme
   $\mathrm{Spec}(K[X, Y] / (Y^2 - f(X))) \to \mathrm{Spec}\,K$.
3. **Smoothness, regularity, and Jacobian point criteria**:
   - When `2 ≠ 0` in `K` and `f` is separable, the Jacobian ideal of $Y^2 - f(X)$ equals `⊤`
     via an explicit Bezout identity, so `hyperellipticAffineScheme f` is smooth of relative
     dimension `1` over `Spec K`, globally regular (`TauCeti.AlgebraicGeometry.IsRegular`), and
     every point over any field extension `L / K` is `MvPolynomial.IsAffineSmoothPoint`.
   - Conversely, smoothness over `Spec K` or smoothness of all `(AlgebraicClosure K)`-points
     implies `f.Separable` unconditionally; over a perfect field (or unconditionally for
     `rosenhainPoly a`, which already splits over `K`), `IsRegular (hyperellipticAffineScheme f)`
     is equivalent to separability.

## Main definitions

- `PaperLib.Polynomial.rosenhainPoly`: the monic Rosenhain branch polynomial
  $X(X - 1)\prod_i (X - a_i) \in R[X]$.
- `PaperLib.AlgebraicGeometry.hyperellipticAffinePoly`: the affine equation
  $Y^2 - f(X) \in R[X, Y]$.
- `PaperLib.AlgebraicGeometry.hyperellipticAffineScheme`: the closed subscheme
  $\mathrm{Spec}(K[X, Y] / (Y^2 - f(X)))$ over $\mathrm{Spec}\,K$.

## Main results

- `PaperLib.Polynomial.monic_rosenhainPoly`, `PaperLib.Polynomial.natDegree_rosenhainPoly`,
  `PaperLib.Polynomial.eval_rosenhainPoly`, `PaperLib.Polynomial.isRoot_rosenhainPoly_iff`,
  `PaperLib.Polynomial.separable_rosenhainPoly_iff`: degree, evaluation, roots, and exact
  separability characterization for Rosenhain polynomials.
- `PaperLib.AlgebraicGeometry.span_insert_range_pderiv_hyperellipticAffinePoly_eq_top`,
  `PaperLib.AlgebraicGeometry.smoothOfRelativeDimension_hyperellipticAffineScheme`,
  `PaperLib.AlgebraicGeometry.isRegular_hyperellipticAffineScheme`,
  `PaperLib.AlgebraicGeometry.isAffineSmoothPoint_hyperellipticAffinePoly`: Jacobian unit-ideal,
  smoothness, regularity, and point-smoothness criteria for separable `f`.
- `PaperLib.AlgebraicGeometry.separable_of_forall_isAffineSmoothPoint`,
  `PaperLib.AlgebraicGeometry.forall_isAffineSmoothPoint_iff_separable`,
  `PaperLib.AlgebraicGeometry.separable_of_smooth_hyperellipticAffineScheme`,
  `PaperLib.AlgebraicGeometry.smooth_hyperellipticAffineScheme_iff_separable`,
  `PaperLib.AlgebraicGeometry.isRegular_hyperellipticAffineScheme_iff_separable`,
  `PaperLib.AlgebraicGeometry.isRegular_hyperellipticAffineScheme_rosenhainPoly_iff`: converse
  and exact equivalences for smoothness and regularity.

## References

- Qing Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002,
  DOI `10.1093/oso/9780198502845.001.0001`.
- J. W. S. Cassels and E. V. Flynn, *Prolegomena to a Middlebrow Arithmetic of Curves of Genus 2*,
  Cambridge University Press, 1996, DOI `10.1017/cbo9780511526084`.
- Paul Lockhart, *On the Discriminant of a Hyperelliptic Curve*, Trans. Amer. Math. Soc. 342
  (1994), 729–752, DOI `10.1090/s0002-9947-1994-1195511-x`.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section Rosenhain

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- The Rosenhain hyperelliptic branch polynomial
`X * (X - 1) * ∏ i, (X - C (a i)) : R[X]` determined by a finite tuple `a : ι → R`. -/
noncomputable def rosenhainPoly (a : ι → R) : R[X] :=
  X * (X - 1) * ∏ i, (X - C (a i))

/-- Definitional expansion of `PaperLib.Polynomial.rosenhainPoly`. -/
theorem rosenhainPoly_def (a : ι → R) :
    rosenhainPoly a = X * (X - 1) * ∏ i, (X - C (a i)) := by
  rfl

/-- Mapping coefficients along a ring homomorphism `φ : R →+* S` sends `rosenhainPoly a` to
`rosenhainPoly (φ ∘ a)`. -/
@[simp]
theorem map_rosenhainPoly {S : Type*} [CommRing S] (φ : R →+* S) (a : ι → R) :
    (rosenhainPoly a).map φ = rosenhainPoly (φ ∘ a) := by
  simp [rosenhainPoly_def, _root_.Polynomial.map_mul, _root_.Polynomial.map_prod,
    _root_.Polynomial.map_sub]

/-- Every Rosenhain polynomial `PaperLib.Polynomial.rosenhainPoly a` is monic. -/
theorem monic_rosenhainPoly (a : ι → R) : (rosenhainPoly a).Monic :=
  (monic_X.mul (monic_X_sub_C 1)).mul (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _)

/-- Over a nontrivial commutative ring, `PaperLib.Polynomial.rosenhainPoly a` is nonzero. -/
theorem rosenhainPoly_ne_zero [Nontrivial R] (a : ι → R) : rosenhainPoly a ≠ 0 :=
  (monic_rosenhainPoly a).ne_zero

/-- The degree of `PaperLib.Polynomial.rosenhainPoly a` is at most `Fintype.card ι + 2`. -/
theorem natDegree_rosenhainPoly_le (a : ι → R) :
    (rosenhainPoly a).natDegree ≤ Fintype.card ι + 2 := by
  rw [rosenhainPoly_def]
  refine natDegree_mul_le.trans ?_
  have h1 : (X * (X - 1) : R[X]).natDegree ≤ 2 := by compute_degree!
  have h2 : (∏ i, (X - C (a i))).natDegree ≤ Fintype.card ι := by
    refine (natDegree_prod_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ natDegree_X_sub_C_le (a i)
  omega

/-- Over a nontrivial commutative ring, `PaperLib.Polynomial.rosenhainPoly a` has degree
`Fintype.card ι + 2`. -/
theorem natDegree_rosenhainPoly [Nontrivial R] (a : ι → R) :
    (rosenhainPoly a).natDegree = Fintype.card ι + 2 := by
  rw [rosenhainPoly_def]
  have hm1 : (X - 1 : R[X]).Monic := monic_X_sub_C 1
  have hm2 : (∏ i, (X - C (a i))).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hmX : (X * (X - 1) : R[X]).Monic := monic_X.mul hm1
  have hdeg1 : (X - 1 : R[X]).natDegree = 1 := by
    rw [show (1 : R[X]) = C 1 from C_1.symm, natDegree_X_sub_C]
  rw [hmX.natDegree_mul' hm2.ne_zero, monic_X.natDegree_mul' hm1.ne_zero, natDegree_X, hdeg1,
    natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
  simp [add_comm]

/-- Evaluation of `PaperLib.Polynomial.rosenhainPoly a` at `x : R`. -/
@[simp, grind =]
theorem eval_rosenhainPoly (a : ι → R) (x : R) :
    (rosenhainPoly a).eval x = x * (x - 1) * ∏ i, (x - a i) := by
  simp [rosenhainPoly_def, eval_prod]

/-- Algebraic evaluation of `PaperLib.Polynomial.rosenhainPoly a` at `x : A` in an `R`-algebra
`A`. -/
@[simp, grind =]
theorem aeval_rosenhainPoly {A : Type*} [CommRing A] [Algebra R A] (a : ι → R) (x : A) :
    _root_.Polynomial.aeval x (rosenhainPoly a) =
      x * (x - 1) * ∏ i, (x - algebraMap R A (a i)) := by
  simp [rosenhainPoly_def, map_prod]

/-- Over an integral domain, the roots of `PaperLib.Polynomial.rosenhainPoly a` are precisely
`0`, `1`, and the coordinates `a i`. -/
theorem isRoot_rosenhainPoly_iff [IsDomain R] {a : ι → R} {x : R} :
    (rosenhainPoly a).IsRoot x ↔ x = 0 ∨ x = 1 ∨ ∃ i, x = a i := by
  simp [IsRoot, eval_rosenhainPoly, mul_eq_zero, Finset.prod_eq_zero_iff, sub_eq_zero, or_assoc]

private theorem rosenhainPoly_eq_prod_bool_sum (a : ι → R) :
    rosenhainPoly a = ∏ j : Bool ⊕ ι, (X - C (Sum.elim (fun b ↦ if b then 1 else 0) a j)) := by
  rw [rosenhainPoly_def, Fintype.prod_sum_type, Fintype.prod_bool]
  simp only [Sum.elim_inl, Bool.false_eq_true, ↓reduceIte, C_0, sub_zero, C_1, Sum.elim_inr]
  ring

/-- Over any field `K`, `PaperLib.Polynomial.rosenhainPoly a` splits completely. -/
theorem splits_rosenhainPoly {K : Type*} [Field K] (a : ι → K) :
    (rosenhainPoly a).Splits := by
  rw [rosenhainPoly_eq_prod_bool_sum]
  exact Splits.prod fun _ _ ↦ Splits.X_sub_C _

/-- **Rosenhain separability criterion**: over a field `K`, `PaperLib.Polynomial.rosenhainPoly a`
is separable if and only if every `a i` is distinct from `0` and `1` and `a` is injective. -/
theorem separable_rosenhainPoly_iff {K : Type*} [Field K] {a : ι → K} :
    (rosenhainPoly a).Separable ↔ (∀ i, a i ≠ 0 ∧ a i ≠ 1) ∧ Function.Injective a := by
  rw [rosenhainPoly_eq_prod_bool_sum, separable_prod_X_sub_C_iff]
  let b : Bool ⊕ ι → K := Sum.elim (fun t ↦ if t then 1 else 0) a
  change Function.Injective b ↔ _
  constructor
  · intro hinj
    refine ⟨fun i ↦ ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩, fun i j hij ↦ ?_⟩
    · have hb : b (.inr i) = b (.inl false) := by simpa [b] using h0
      exact Sum.inr_ne_inl (hinj hb)
    · have hb : b (.inr i) = b (.inl true) := by simpa [b] using h1
      exact Sum.inr_ne_inl (hinj hb)
    · have hb : b (.inr i) = b (.inr j) := by simpa [b] using hij
      exact Sum.inr.inj (hinj hb)
  · rintro ⟨h01, ha⟩ (t₁ | i₁) (t₂ | i₂) h
    · simp only [b, Sum.elim_inl] at h
      cases t₁ <;> cases t₂ <;> simp_all
    · simp only [b, Sum.elim_inl, Sum.elim_inr] at h
      cases t₁
      · exact False.elim ((h01 i₂).1 (by simpa using h.symm))
      · exact False.elim ((h01 i₂).2 (by simpa using h.symm))
    · simp only [b, Sum.elim_inr, Sum.elim_inl] at h
      cases t₂
      · exact False.elim ((h01 i₁).1 (by simpa using h))
      · exact False.elim ((h01 i₁).2 (by simpa using h))
    · exact congrArg Sum.inr (ha (by simpa [b] using h))

end Rosenhain

end PaperLib.Polynomial

namespace PaperLib.AlgebraicGeometry

open scoped TensorProduct
open CategoryTheory MvPolynomial _root_.Polynomial _root_.AlgebraicGeometry PaperLib.Polynomial

universe u

section HyperellipticAffine

/-- The affine hyperelliptic curve equation `Y ^ 2 - f(X) : MvPolynomial (Fin 2) R` associated to
a univariate polynomial `f : R[X]`. -/
noncomputable def hyperellipticAffinePoly {R : Type*} [CommRing R] (f : R[X]) :
    MvPolynomial (Fin 2) R :=
  MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0) f

/-- Definitional expansion of `PaperLib.AlgebraicGeometry.hyperellipticAffinePoly`. -/
theorem hyperellipticAffinePoly_def {R : Type*} [CommRing R] (f : R[X]) :
    hyperellipticAffinePoly f = MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0) f := by
  rfl

private theorem coeff_aeval_X_zero_single_one_two {R : Type*} [CommRing R] (f : R[X]) :
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) f).coeff
        (Finsupp.single 1 2) = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      hp, hq, add_zero]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    rw [ite_eq_right_iff]
    intro h
    exfalso
    have h1 := congrFun (congrArg DFunLike.coe h) 1
    simp at h1

/-- Over any nontrivial commutative ring, `hyperellipticAffinePoly f` is nonzero. -/
theorem hyperellipticAffinePoly_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (f : R[X]) :
    hyperellipticAffinePoly f ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 1 2)) h0
  rw [hyperellipticAffinePoly_def, MvPolynomial.coeff_sub, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_monomial, coeff_aeval_X_zero_single_one_two] at hc
  simp at hc

/-- Mapping coefficients along `φ : R →+* S` commutes with `hyperellipticAffinePoly`. -/
@[simp]
theorem map_hyperellipticAffinePoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : R[X]) :
    MvPolynomial.map φ (hyperellipticAffinePoly f) = hyperellipticAffinePoly (f.map φ) := by
  rw [hyperellipticAffinePoly_def, hyperellipticAffinePoly_def, map_sub, map_pow,
    MvPolynomial.map_X]
  congr 1
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n r =>
    simp [Polynomial.map_monomial, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      MvPolynomial.map_X]

private lemma pderiv_X_pow_self {R : Type*} [CommRing R] (i : Fin 2) (n : ℕ) :
    MvPolynomial.pderiv i (MvPolynomial.X i ^ n : MvPolynomial (Fin 2) R) =
      (n : MvPolynomial (Fin 2) R) * MvPolynomial.X i ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz, ih, pderiv_X_self]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      rw [pow_succ]
      ring

private theorem pderiv_zero_aeval_X_zero {R : Type*} [CommRing R]
    (f : R[X]) :
    MvPolynomial.pderiv 0
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) f) =
      Polynomial.aeval (MvPolynomial.X 0) f.derivative := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, pderiv_mul, pderiv_C,
      zero_mul, zero_add, pderiv_X_pow_self, derivative_monomial]
    cases n with
    | zero => simp
    | succ k => simp [mul_assoc, mul_left_comm]

private theorem pderiv_one_aeval_X_zero {R : Type*} [CommRing R] (f : R[X]) :
    MvPolynomial.pderiv 1
        (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | monomial n r =>
    simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, pderiv_X]

/-- The `x`-partial derivative of `hyperellipticAffinePoly f` is `-f'(x)`. -/
@[simp, grind =]
theorem pderiv_zero_hyperellipticAffinePoly {R : Type*} [CommRing R] (f : R[X]) :
    MvPolynomial.pderiv 0 (hyperellipticAffinePoly f) =
      -Polynomial.aeval (MvPolynomial.X 0) f.derivative := by
  rw [hyperellipticAffinePoly_def, map_sub, pderiv_zero_aeval_X_zero]
  simp [pderiv_X]

/-- The `y`-partial derivative of `hyperellipticAffinePoly f` is `2 * Y`. -/
@[simp, grind =]
theorem pderiv_one_hyperellipticAffinePoly {R : Type*} [CommRing R] (f : R[X]) :
    MvPolynomial.pderiv 1 (hyperellipticAffinePoly f) = 2 * MvPolynomial.X 1 := by
  rw [hyperellipticAffinePoly_def, map_sub, pderiv_one_aeval_X_zero, sub_zero]
  simp [sq, pderiv_X, two_mul]

private lemma eval_aeval_X_zero {R : Type*} [CommRing R] (f : R[X]) (x : Fin 2 → R) :
    MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) f) =
      f.eval (x 0) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n r =>
    simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.eval_X]

/-- Evaluation of `hyperellipticAffinePoly f` at `x : Fin 2 → R` equals `x 1 ^ 2 - f.eval (x 0)`.
-/
@[simp, grind =]
theorem eval_hyperellipticAffinePoly {R : Type*} [CommRing R] (f : R[X]) (x : Fin 2 → R) :
    MvPolynomial.eval x (hyperellipticAffinePoly f) = x 1 ^ 2 - f.eval (x 0) := by
  rw [hyperellipticAffinePoly_def, map_sub, map_pow, MvPolynomial.eval_X, eval_aeval_X_zero]

/-- Algebraic evaluation of `hyperellipticAffinePoly f` at `x : Fin 2 → A` in an `R`-algebra `A`
equals `x 1 ^ 2 - Polynomial.aeval (x 0) f`. -/
@[simp, grind =]
theorem aeval_hyperellipticAffinePoly {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f : R[X]) (x : Fin 2 → A) :
    MvPolynomial.aeval x (hyperellipticAffinePoly f) = x 1 ^ 2 - Polynomial.aeval (x 0) f := by
  rw [hyperellipticAffinePoly_def, map_sub, map_pow, MvPolynomial.aeval_X]
  congr 1
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n r =>
    simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]

/-- The affine hyperelliptic curve scheme
`Spec (K[X, Y] ⧸ (Y ^ 2 - f(X)))` associated to `f : K[X]`. -/
@[expose]
noncomputable def hyperellipticAffineScheme {K : Type u} [Field K] (f : K[X]) : Scheme.{u} :=
  MvPolynomial.affineZeroScheme (fun _ : Unit ↦ hyperellipticAffinePoly f)

/-- Definitional expansion of `PaperLib.AlgebraicGeometry.hyperellipticAffineScheme`. -/
theorem hyperellipticAffineScheme_def {K : Type u} [Field K] (f : K[X]) :
    hyperellipticAffineScheme f =
      MvPolynomial.affineZeroScheme (fun _ : Unit ↦ hyperellipticAffinePoly f) :=
  rfl

/-- Canonical `Spec K`-scheme structure on `hyperellipticAffineScheme f`. -/
noncomputable instance instOverSpecHyperellipticAffineScheme {K : Type u} [Field K] (f : K[X]) :
    (hyperellipticAffineScheme f).Over (Spec (.of K)) where
  hom := Spec.map (CommRingCat.ofHom (algebraMap K
    (MvPolynomial (Fin 2) K ⧸ Ideal.span (Set.range fun _ : Unit ↦ hyperellipticAffinePoly f))))

/-- Definitional expansion of the structure morphism `hyperellipticAffineScheme f ↘ Spec (.of K)`.
-/
theorem hyperellipticAffineScheme_over {K : Type u} [Field K] (f : K[X]) :
    hyperellipticAffineScheme f ↘ Spec (.of K) =
      Spec.map (CommRingCat.ofHom (algebraMap K
        (MvPolynomial (Fin 2) K ⧸
          Ideal.span (Set.range fun _ : Unit ↦ hyperellipticAffinePoly f)))) :=
  rfl

end HyperellipticAffine

section SmoothnessAndRegularity

open MvPolynomial

/-- **Jacobian unit-ideal criterion**: over a field `K` with `2 ≠ 0`, if `f : K[X]` is separable,
then `hyperellipticAffinePoly f` and its two partial derivatives generate the unit ideal `⊤`. -/
theorem span_insert_range_pderiv_hyperellipticAffinePoly_eq_top {K : Type*} [Field K]
    {f : K[X]} (hf : f.Separable) (h2 : (2 : K) ≠ 0) :
    Ideal.span (insert (hyperellipticAffinePoly f)
      (Set.range fun j ↦ pderiv j (hyperellipticAffinePoly f))) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  obtain ⟨a, b, hab⟩ := (Polynomial.separable_def' f).mp hf
  set g := hyperellipticAffinePoly f
  let I := Ideal.span (insert g (Set.range fun j ↦ pderiv j g))
  have hg : g ∈ I := Ideal.subset_span (Set.mem_insert g _)
  have hp0 : pderiv 0 g ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  have hp1 : pderiv 1 g ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
  have h1 : (1 : MvPolynomial (Fin 2) K) =
      (MvPolynomial.C (2⁻¹ : K) * Polynomial.aeval (MvPolynomial.X 0) a * MvPolynomial.X 1) *
        pderiv 1 g -
        Polynomial.aeval (MvPolynomial.X 0) a * g -
        Polynomial.aeval (MvPolynomial.X 0) b * pderiv 0 g := by
    have haeval : Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) a *
          Polynomial.aeval (MvPolynomial.X 0) f +
        Polynomial.aeval (MvPolynomial.X 0) b *
          Polynomial.aeval (MvPolynomial.X 0) f.derivative = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, hab, map_one]
    have hf_eq : Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) f =
        MvPolynomial.X 1 ^ 2 - g := by
      rw [show g = hyperellipticAffinePoly f from rfl, hyperellipticAffinePoly_def]
      ring
    have hp0_eq : pderiv 0 g = -Polynomial.aeval (MvPolynomial.X 0) f.derivative :=
      pderiv_zero_hyperellipticAffinePoly f
    have hp1_eq : pderiv 1 g = 2 * MvPolynomial.X 1 := pderiv_one_hyperellipticAffinePoly f
    have h2inv : (MvPolynomial.C (2⁻¹ : K) * (2 : MvPolynomial (Fin 2) K)) = 1 := by
      rw [← map_ofNat (MvPolynomial.C (R := K)) 2, ← map_mul, inv_mul_cancel₀ h2, map_one]
    calc
      (1 : MvPolynomial (Fin 2) K)
          = Polynomial.aeval (MvPolynomial.X 0) a * (MvPolynomial.X 1 ^ 2 - g) +
              Polynomial.aeval (MvPolynomial.X 0) b * (-pderiv 0 g) := by
            rw [← hf_eq, hp0_eq, neg_neg, haeval]
      _ = Polynomial.aeval (MvPolynomial.X 0) a *
            ((MvPolynomial.C (2⁻¹ : K) * 2) * MvPolynomial.X 1 ^ 2 - g) +
            Polynomial.aeval (MvPolynomial.X 0) b * (-pderiv 0 g) := by
          rw [h2inv, one_mul]
      _ = (MvPolynomial.C (2⁻¹ : K) * Polynomial.aeval (MvPolynomial.X 0) a * MvPolynomial.X 1) *
            (2 * MvPolynomial.X 1) -
            Polynomial.aeval (MvPolynomial.X 0) a * g -
            Polynomial.aeval (MvPolynomial.X 0) b * pderiv 0 g := by ring
      _ = _ := by rw [hp1_eq]
  change (1 : MvPolynomial (Fin 2) K) ∈ I
  rw [h1]
  exact I.sub_mem (I.sub_mem (I.mul_mem_left _ hp1) (I.mul_mem_left _ hg))
    (I.mul_mem_left _ hp0)

/-- If `f : K[X]` is separable and `2 ≠ 0` in `K`, then `hyperellipticAffineScheme f` is smooth
of relative dimension `1` over `Spec K`. -/
theorem smoothOfRelativeDimension_hyperellipticAffineScheme {K : Type u} [Field K]
    {f : K[X]} (hf : f.Separable) (h2 : (2 : K) ≠ 0) :
    SmoothOfRelativeDimension 1 (hyperellipticAffineScheme f ↘ Spec (.of K)) := by
  have hrange : (Set.range fun _ : Unit ↦ hyperellipticAffinePoly f) =
      {hyperellipticAffinePoly f} :=
    Set.range_const
  have hsm : SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap K
        (MvPolynomial (Fin 2) K ⧸ Ideal.span {hyperellipticAffinePoly f})))) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    simpa using MvPolynomial.locally_isStandardSmoothOfRelativeDimension_quotient
      (hyperellipticAffinePoly f) (span_insert_range_pderiv_hyperellipticAffinePoly_eq_top hf h2)
  rw [hyperellipticAffineScheme_over]
  change SmoothOfRelativeDimension 1
    (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 2) K ⧸
      Ideal.span (Set.range fun _ : Unit ↦ hyperellipticAffinePoly f)))))
  rwa [hrange]

/-- If `f : K[X]` is separable and `2 ≠ 0` in `K`, then `hyperellipticAffineScheme f` is a
regular scheme (`TauCeti.AlgebraicGeometry.IsRegular`). -/
theorem isRegular_hyperellipticAffineScheme {K : Type u} [Field K]
    {f : K[X]} (hf : f.Separable) (h2 : (2 : K) ≠ 0) :
    TauCeti.AlgebraicGeometry.IsRegular (hyperellipticAffineScheme f) := by
  have hsm := smoothOfRelativeDimension_hyperellipticAffineScheme hf h2
  have : Smooth (hyperellipticAffineScheme f ↘ Spec (.of K)) :=
    SmoothOfRelativeDimension.smooth 1 _
  exact TauCeti.AlgebraicGeometry.IsRegular.of_smooth (hyperellipticAffineScheme f ↘ Spec (.of K))

/-- If `f : K[X]` is separable and `2 ≠ 0` in `K`, then every `L`-point `x : Fin 2 → L` on
`y ^ 2 = f(x)` over any field extension `L / K` is `MvPolynomial.IsAffineSmoothPoint`. -/
theorem isAffineSmoothPoint_hyperellipticAffinePoly {K L : Type*} [Field K] [Field L]
    [Algebra K L] {f : K[X]} (hf : f.Separable) (h2 : (2 : K) ≠ 0) {x : Fin 2 → L}
    (hx : x 1 ^ 2 = Polynomial.aeval (x 0) f) :
    IsAffineSmoothPoint (hyperellipticAffinePoly (f.map (algebraMap K L))) x := by
  rw [isAffineSmoothPoint_iff]
  refine ⟨by simp [hx, Polynomial.eval_map_algebraMap], ?_⟩
  by_contra! hzero
  have h0 : (f.map (algebraMap K L)).derivative.eval (x 0) = 0 := by
    have hz := hzero 0
    rw [pderiv_zero_hyperellipticAffinePoly, map_neg, eval_aeval_X_zero, neg_eq_zero] at hz
    exact hz
  have h1 : x 1 = 0 := by
    have hz := hzero 1
    rw [pderiv_one_hyperellipticAffinePoly, map_mul, map_ofNat, MvPolynomial.eval_X,
      mul_eq_zero] at hz
    refine hz.resolve_left fun h2L ↦ h2 ?_
    exact (algebraMap K L).injective (by rw [map_ofNat, map_zero]; exact h2L)
  have hf0 : (f.map (algebraMap K L)).eval (x 0) = 0 := by
    rw [← Polynomial.eval_map_algebraMap] at hx
    simpa [h1] using hx.symm
  obtain ⟨a, b, hab⟩ := (Polynomial.separable_def' f).mp hf
  have hmap := congrArg (Polynomial.map (algebraMap K L)) hab
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
    ← Polynomial.derivative_map] at hmap
  have hev := congrArg (Polynomial.eval (x 0)) hmap
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hf0, h0, mul_zero,
    add_zero] at hev
  exact zero_ne_one hev

/-- If every `(AlgebraicClosure K)`-point on `y ^ 2 = f(x)` is `MvPolynomial.IsAffineSmoothPoint`,
then `f : K[X]` is separable. -/
theorem separable_of_forall_isAffineSmoothPoint {K : Type*} [Field K] {f : K[X]}
    (hpt : ∀ x : Fin 2 → AlgebraicClosure K, x 1 ^ 2 = Polynomial.aeval (x 0) f →
      IsAffineSmoothPoint (hyperellipticAffinePoly (f.map (algebraMap K (AlgebraicClosure K)))) x) :
    f.Separable := by
  classical
  rw [← Polynomial.separable_map (algebraMap K (AlgebraicClosure K))]
  by_contra hnot
  let F := f.map (algebraMap K (AlgebraicClosure K))
  have hroot : ∃ α : AlgebraicClosure K, F.eval α = 0 ∧ F.derivative.eval α = 0 := by
    by_cases hF0 : F = 0
    · exact ⟨0, by simp [hF0], by simp [hF0]⟩
    · have hnot_nodup : ¬ F.roots.Nodup := by
        rw [Polynomial.nodup_roots_iff_of_splits hF0 (IsAlgClosed.splits F)]
        exact hnot
      rw [Multiset.nodup_iff_count_le_one] at hnot_nodup
      push Not at hnot_nodup
      obtain ⟨α, hα⟩ := hnot_nodup
      rw [Polynomial.count_roots] at hα
      have hsq : (Polynomial.X - Polynomial.C α) ^ 2 ∣ F :=
        dvd_trans (pow_dvd_pow _ hα) (Polynomial.pow_rootMultiplicity_dvd F α)
      rcases hsq with ⟨q, hq⟩
      refine ⟨α, by simp [hq], ?_⟩
      have hd := congrArg Polynomial.derivative hq
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow] at hd
      simp [hd]
  obtain ⟨α, hα, hα'⟩ := hroot
  have hpt_α : (0 : AlgebraicClosure K) ^ 2 = Polynomial.aeval α f := by
    rw [← Polynomial.eval_map_algebraMap]
    simpa [F] using hα.symm
  have hsm := hpt ![α, 0] hpt_α
  obtain ⟨-, j, hj⟩ := isAffineSmoothPoint_iff.mp hsm
  match j with
  | 0 =>
    rw [pderiv_zero_hyperellipticAffinePoly, map_neg, eval_aeval_X_zero] at hj
    exact hj (by simpa [F] using hα')
  | 1 => simp at hj

/-- Over a field `K` with `2 ≠ 0`, `f : K[X]` is separable if and only if every
`(AlgebraicClosure K)`-point on `y ^ 2 = f(x)` is `MvPolynomial.IsAffineSmoothPoint`. -/
theorem forall_isAffineSmoothPoint_iff_separable {K : Type*} [Field K] {f : K[X]}
    (h2 : (2 : K) ≠ 0) :
    (∀ x : Fin 2 → AlgebraicClosure K, x 1 ^ 2 = Polynomial.aeval (x 0) f →
      IsAffineSmoothPoint (hyperellipticAffinePoly (f.map (algebraMap K (AlgebraicClosure K))))
        x) ↔ f.Separable :=
  ⟨separable_of_forall_isAffineSmoothPoint,
    fun hf _ hx ↦ isAffineSmoothPoint_hyperellipticAffinePoly hf h2 hx⟩

private lemma not_isRegularRing_quotient_of_sq_dvd {F : Type*} [Field F] {h : F[X]} {α : F}
    (hdvd : (Polynomial.X - Polynomial.C α) ^ 2 ∣ h) :
    ¬ IsRegularRing (MvPolynomial (Fin 2) F ⧸ Ideal.span {hyperellipticAffinePoly h}) := by
  intro hreg
  let g := hyperellipticAffinePoly h
  let m : Ideal (MvPolynomial (Fin 2) F) := pointVanishingIdeal ![α, 0]
  have hm_max : m.IsMaximal := isMaximal_pointVanishingIdeal ![α, 0]
  have hm_prime : m.IsPrime := hm_max.isPrime
  have hg_mem_sq : g ∈ m ^ 2 := by
    have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) ∈ m := by
      simp [m]
    have hX0 : (MvPolynomial.X 0 - MvPolynomial.C α : MvPolynomial (Fin 2) F) ∈ m := by
      simp [m]
    rcases hdvd with ⟨q, hq⟩
    have haeval_h : Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) h =
        (MvPolynomial.X 0 - MvPolynomial.C α) ^ 2 *
          Polynomial.aeval (MvPolynomial.X 0) q := by
      rw [hq, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
    rw [show g = MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0) h from
      hyperellipticAffinePoly_def h, haeval_h, pow_two m, pow_two (MvPolynomial.X 1)]
    refine (m * m).sub_mem (Ideal.mul_mem_mul hX1 hX1) ?_
    rw [pow_two (MvPolynomial.X 0 - MvPolynomial.C α)]
    exact (m * m).mul_mem_right _ (Ideal.mul_mem_mul hX0 hX0)
  have hg_mem : g ∈ m := Ideal.pow_le_self two_ne_zero hg_mem_sq
  have hle_m : Ideal.span {g} ≤ m := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg_mem)
  let A := Localization.AtPrime m
  have : IsRegularLocalRing A := IsRegularRing.isRegularLocalRing_localization m
  have hg_ne0 : g ≠ 0 := hyperellipticAffinePoly_ne_zero h
  have hgA_ne0 : algebraMap (MvPolynomial (Fin 2) F) A g ≠ 0 := fun hg0 ↦
    hg_ne0 (IsLocalization.injective A m.primeCompl_le_nonZeroDivisors
      (hg0.trans (map_zero _).symm))
  have hbot : ⊥ < (Ideal.span {g}).map (algebraMap (MvPolynomial (Fin 2) F) A) :=
    bot_lt_iff_ne_bot.mpr fun h0 ↦ hgA_ne0 <| Ideal.mem_bot.mp <|
      h0 ▸ Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self g)
  have hsq : (Ideal.span {g}).map (algebraMap (MvPolynomial (Fin 2) F) A) ≤
      IsLocalRing.maximalIdeal A ^ 2 := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.singleton_subset_iff]
    change algebraMap (MvPolynomial (Fin 2) F) A g ∈ IsLocalRing.maximalIdeal A ^ 2
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hg_mem_sq
  have hprime_q : (m.map (Ideal.Quotient.mk (Ideal.span {g}))).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hle_m
  have hloc_reg :
      IsRegularLocalRing (Localization.AtPrime (m.map (Ideal.Quotient.mk (Ideal.span {g})))) :=
    hreg.isRegularLocalRing_localization _
  exact IsRegularLocalRing.not_isRegularLocalRing_quotient_of_le_sq hbot hsq
    ((Ideal.isRegularLocalRing_localization_quotient_iff (Ideal.span {g}) m hle_m).mp hloc_reg)

private lemma exists_sq_dvd_of_isAlgClosed_not_separable {F : Type*} [Field F] [IsAlgClosed F]
    {h : F[X]} (hnot : ¬ h.Separable) : ∃ α : F, (Polynomial.X - Polynomial.C α) ^ 2 ∣ h := by
  classical
  by_cases h0 : h = 0
  · exact ⟨0, by simp [h0]⟩
  · have hnot_nodup : ¬ h.roots.Nodup := by
      rw [Polynomial.nodup_roots_iff_of_splits h0 (IsAlgClosed.splits h)]
      exact hnot
    rw [Multiset.nodup_iff_count_le_one] at hnot_nodup
    push Not at hnot_nodup
    obtain ⟨α, hα⟩ := hnot_nodup
    rw [Polynomial.count_roots] at hα
    exact ⟨α, dvd_trans (pow_dvd_pow _ hα) (Polynomial.pow_rootMultiplicity_dvd h α)⟩

/-- If `hyperellipticAffineScheme f ↘ Spec (.of K)` is smooth over `Spec K`, then `f` is
separable (over any field `K`, without perfection hypotheses). -/
theorem separable_of_smooth_hyperellipticAffineScheme {K : Type u} [Field K] {f : K[X]}
    (hsm : Smooth (hyperellipticAffineScheme f ↘ Spec (.of K))) : f.Separable := by
  by_contra hnot
  let Kbar := AlgebraicClosure K
  let I := Ideal.span (Set.range fun _ : Unit ↦ hyperellipticAffinePoly f)
  let S := MvPolynomial (Fin 2) K ⧸ I
  have hsm_hom : (algebraMap K S).Smooth := by
    rw [hyperellipticAffineScheme_over] at hsm
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mp hsm
  have : Algebra.Smooth K S := RingHom.smooth_algebraMap.mp hsm_hom
  have : Algebra.Smooth Kbar (Kbar ⊗[K] S) := inferInstance
  have : IsRegularRing (Kbar ⊗[K] S) := TauCeti.IsRegularRing.of_smooth (R := Kbar)
  let e₁ : Kbar ⊗[K] S ≃ₐ[Kbar]
      (Kbar ⊗[K] MvPolynomial (Fin 2) K) ⧸
        I.map (Algebra.TensorProduct.includeRight (R := K) (A := Kbar)).toRingHom :=
    Algebra.TensorProduct.tensorQuotientEquiv Kbar (MvPolynomial (Fin 2) K) Kbar I
  let e₂ : Kbar ⊗[K] MvPolynomial (Fin 2) K ≃ₐ[Kbar] MvPolynomial (Fin 2) Kbar :=
    MvPolynomial.algebraTensorAlgEquiv K Kbar
  have hid : Ideal.span {hyperellipticAffinePoly (f.map (algebraMap K Kbar))} =
      (I.map (Algebra.TensorProduct.includeRight (R := K) (A := Kbar)).toRingHom).map
        e₂.toRingEquiv := by
    symm
    change Ideal.map e₂.toRingEquiv.toRingHom
      (Ideal.map (Algebra.TensorProduct.includeRight (R := K) (A := Kbar)).toRingHom I) = _
    rw [Ideal.map_map, show I = Ideal.span {hyperellipticAffinePoly f} from
        congrArg Ideal.span Set.range_const,
      Ideal.map_span, Set.image_singleton]
    congr 1
    ext x
    simp only [Set.mem_singleton_iff, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.includeRight_apply]
    have he₂ : e₂.toRingEquiv.toRingHom (1 ⊗ₜ[K] hyperellipticAffinePoly f) =
        MvPolynomial.map (algebraMap K Kbar) (hyperellipticAffinePoly f) := by
      change e₂ (1 ⊗ₜ[K] hyperellipticAffinePoly f) = _
      simp [e₂, MvPolynomial.algebraTensorAlgEquiv_tmul]
    rw [he₂, map_hyperellipticAffinePoly]
  let equot : Kbar ⊗[K] S ≃+*
      MvPolynomial (Fin 2) Kbar ⧸
        Ideal.span {hyperellipticAffinePoly (f.map (algebraMap K Kbar))} :=
    e₁.toRingEquiv.trans (Ideal.quotientEquiv _ _ e₂.toRingEquiv hid)
  have hreg_Kbar : IsRegularRing
      (MvPolynomial (Fin 2) Kbar ⧸
        Ideal.span {hyperellipticAffinePoly (f.map (algebraMap K Kbar))}) :=
    IsRegularRing.of_ringEquiv (R := Kbar ⊗[K] S) equot
  have hnot_Kbar : ¬ (f.map (algebraMap K Kbar)).Separable := by
    rwa [Polynomial.separable_map]
  obtain ⟨α, hα⟩ := exists_sq_dvd_of_isAlgClosed_not_separable hnot_Kbar
  exact not_isRegularRing_quotient_of_sq_dvd hα hreg_Kbar

/-- Over any field `K` with `2 ≠ 0`, `hyperellipticAffineScheme f ↘ Spec (.of K)` is smooth if
and only if `f` is separable. -/
theorem smooth_hyperellipticAffineScheme_iff_separable {K : Type u} [Field K] {f : K[X]}
    (h2 : (2 : K) ≠ 0) :
    Smooth (hyperellipticAffineScheme f ↘ Spec (.of K)) ↔ f.Separable :=
  ⟨separable_of_smooth_hyperellipticAffineScheme, fun hf ↦ by
    have := smoothOfRelativeDimension_hyperellipticAffineScheme hf h2
    exact SmoothOfRelativeDimension.smooth 1 _⟩

/-- Over a perfect field `K` with `2 ≠ 0`, `hyperellipticAffineScheme f` is a regular scheme if
and only if `f` is separable. -/
theorem isRegular_hyperellipticAffineScheme_iff_separable {K : Type u} [Field K] [PerfectField K]
    {f : K[X]} (h2 : (2 : K) ≠ 0) :
    TauCeti.AlgebraicGeometry.IsRegular (hyperellipticAffineScheme f) ↔ f.Separable := by
  refine ⟨fun hreg ↦ ?_, fun hf ↦ isRegular_hyperellipticAffineScheme hf h2⟩
  have : LocallyOfFiniteType (hyperellipticAffineScheme f ↘ Spec (.of K)) := by
    rw [hyperellipticAffineScheme_over]
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K _)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    change (algebraMap K _).FiniteType
    rw [RingHom.finiteType_algebraMap]
    infer_instance
  have : ∀ x : hyperellipticAffineScheme f,
      IsRegularLocalRing ((hyperellipticAffineScheme f).presheaf.stalk x) :=
    hreg.isRegularLocalRing_stalk
  exact separable_of_smooth_hyperellipticAffineScheme
    (_root_.AlgebraicGeometry.Scheme.Hom.smooth_of_isRegularLocalRing_stalk
      (hyperellipticAffineScheme f ↘ Spec (.of K)))

/-- **Rosenhain regularity criterion**: over any field `K` with `2 ≠ 0` (no perfection hypothesis on
`K` is needed because `rosenhainPoly a` already splits over `K`),
`hyperellipticAffineScheme (rosenhainPoly a)` is regular if and only if every `a i` differs from
`0` and `1` and `a` is injective. -/
theorem isRegular_hyperellipticAffineScheme_rosenhainPoly_iff {K : Type u} [Field K]
    {ι : Type*} [Fintype ι] {a : ι → K} (h2 : (2 : K) ≠ 0) :
    TauCeti.AlgebraicGeometry.IsRegular (hyperellipticAffineScheme (rosenhainPoly a)) ↔
      (∀ i, a i ≠ 0 ∧ a i ≠ 1) ∧ Function.Injective a := by
  classical
  rw [← PaperLib.Polynomial.separable_rosenhainPoly_iff]
  refine ⟨fun hreg ↦ ?_, fun hsep ↦ isRegular_hyperellipticAffineScheme hsep h2⟩
  by_contra hnot
  have hnot_nodup : ¬ (rosenhainPoly a).roots.Nodup := by
    rw [Polynomial.nodup_roots_iff_of_splits (rosenhainPoly_ne_zero a) (splits_rosenhainPoly a)]
    exact hnot
  rw [Multiset.nodup_iff_count_le_one] at hnot_nodup
  push Not at hnot_nodup
  obtain ⟨α, hα⟩ := hnot_nodup
  rw [Polynomial.count_roots] at hα
  have hdvd : (Polynomial.X - Polynomial.C α) ^ 2 ∣ rosenhainPoly a :=
    dvd_trans (pow_dvd_pow _ hα) (Polynomial.pow_rootMultiplicity_dvd _ α)
  let S := MvPolynomial (Fin 2) K ⧸
    Ideal.span (Set.range fun _ : Unit ↦ hyperellipticAffinePoly (rosenhainPoly a))
  have hreg_spec : IsRegularRing S :=
    (TauCeti.AlgebraicGeometry.isRegular_Spec_iff (.of S)).mp
      (by simpa [hyperellipticAffineScheme_def, MvPolynomial.affineZeroScheme_def] using hreg)
  have hrange : (Set.range fun _ : Unit ↦ hyperellipticAffinePoly (rosenhainPoly a)) =
      {hyperellipticAffinePoly (rosenhainPoly a)} :=
    Set.range_const
  have hreg_ring : IsRegularRing
      (MvPolynomial (Fin 2) K ⧸ Ideal.span {hyperellipticAffinePoly (rosenhainPoly a)}) :=
    IsRegularRing.of_ringEquiv (Ideal.quotEquivOfEq (congrArg Ideal.span hrange))
  exact not_isRegularRing_quotient_of_sq_dvd hdvd hreg_ring

end SmoothnessAndRegularity

end PaperLib.AlgebraicGeometry
