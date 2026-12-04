module

public import PaperLib.NumberTheory.FunctionField.Cyclotomic.DirichletPoly
public import Mathlib.Algebra.Polynomial.Reverse

import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Artin $L$-Polynomials, Goss's Congruent-to-One Factor, and Characteristic-$p$ Reduction

Over a finite field $F$ of characteristic $p = \mathrm{char}(F)$ and cardinality
$q = \lvert F \rvert \ge 2$, let $P \in F[X]$ be a monic irreducible polynomial of degree
$d = \deg(P) \ge 1$ with finite residue field $k_P = F[X] / (P)$ of cardinality $q^d$. Building on
`PaperLib.NumberTheory.FunctionField.Cyclotomic.DirichletPoly`, in
`PaperLib.NumberTheory.FunctionField.Cyclotomic.LFunction` we construct the Artin $L$-polynomial
and Goss's congruent-to-one factor $g(X, \chi)$:

1. **Artin $L$-polynomial** $L(X, \chi)$ (`PaperLib.Carlitz.artinLPoly`): factoring out the
   trivial zero $(1 - X)$ from $D_\chi(X)$ when $\chi$ is even gives
   $D_\chi(X) = (1 - X) L(X, \chi)$ (for even $\chi$) and $D_\chi(X) = L(X, \chi)$ (for odd
   $\chi$), of exact degree $d - 2$ or $d - 1$.
2. **Reciprocal polynomial and reciprocal roots**: the monic reciprocal polynomial
   $R_\chi(Y) = L(X, \chi).\mathrm{reverse}$ (`PaperLib.Carlitz.reciprocalLPoly`) splits over
   $\Omega_P$ into a multiset $\mathcal{R}(\chi)$ of nonzero integral reciprocal roots
   (`PaperLib.Carlitz.reciprocalRoots`) with $L(X, \chi) = \prod_{\alpha \in \mathcal{R}(\chi)}
   (1 - \alpha X)$ in $\Omega_P[X]$ (`PaperLib.Carlitz.map_artinLPoly_eq_prod_one_sub_mul_X`).
3. **Goss's congruent-to-one factor $g(X, \chi)$, $q$-magic numbers, and Goss's conjecture**:
   `PaperLib.Carlitz.gossCongruentOnePoly`, `PaperLib.Nat.IsQMagic`,
   `PaperLib.Carlitz.GossConjectureFor`, and `PaperLib.Carlitz.GossConjecture` (Goss, 1996, §8.21;
   Anglès, 2006, §5).
4. **Characteristic-$p$ reduction formulas and $\mathbb{F}_2$ witness**: reduction of
   $\deg_X g(X, \chi)$ to $\mathrm{ord}_{X=1}(\overline{L}(X, \chi))$ in $(F[X] / (P))[X]$,
   power-sum reduction $\deg_X g(X, \omega_P^i) = \mathrm{ord}_{X=1}(\overline{D}_{\omega_P^i}(X))
   - 1$ for nontrivial even Teichmüller powers, and explicit verification at
   $(F, P, i) = (\mathbb{F}_2, X^2 + X + 1, 1)$.

## Main declarations

* `PaperLib.Carlitz.artinLPoly`, `PaperLib.Carlitz.dirichletPoly_eq_one_sub_X_mul_artinLPoly`,
  `PaperLib.Carlitz.natDegree_artinLPoly_of_isEvenDirichletChar`,
  `PaperLib.Carlitz.natDegree_artinLPoly_of_not_isEvenDirichletChar`,
  `PaperLib.Carlitz.eval_zero_artinLPoly`, `PaperLib.Carlitz.coeff_zero_artinLPoly`,
  `PaperLib.Carlitz.artinLPoly_ne_zero`.
* `PaperLib.Carlitz.reciprocalLPoly`, `PaperLib.Carlitz.monic_reciprocalLPoly`,
  `PaperLib.Carlitz.natDegree_reciprocalLPoly`.
* `PaperLib.Carlitz.reciprocalRoots`, `PaperLib.Carlitz.card_reciprocalRoots`,
  `PaperLib.Carlitz.mem_reciprocalRoots_ne_zero`,
  `PaperLib.Carlitz.nonneg_padicAlgClosureVal_of_mem_reciprocalRoots`,
  `PaperLib.Carlitz.map_artinLPoly_eq_prod_one_sub_mul_X`.
* `PaperLib.Carlitz.gossCongruentOnePoly`, `PaperLib.Carlitz.gossCongruentOnePoly_ne_zero`,
  `PaperLib.Carlitz.natDegree_gossCongruentOnePoly_eq_card_filter`.
* `PaperLib.Nat.IsQMagic`, `PaperLib.Nat.isQMagic_pow_sub_one`,
  `PaperLib.Carlitz.GossConjectureFor`, `PaperLib.Carlitz.GossConjecture`.
* `PaperLib.Carlitz.natDegree_gossCongruentOnePoly_eq_rootMultiplicity`,
  `PaperLib.Carlitz.map_constantCoeff_dirichletPoly_teichmuller_pow`,
  `PaperLib.Carlitz.one_le_rootMultiplicity_map_constantCoeff_dirichletPoly`,
  `PaperLib.Carlitz.natDegree_gossCongruentOnePoly_teichmuller_pow_eq`,
  `PaperLib.Carlitz.natDegree_gossCongruentOnePoly_zmodTwo_X_sq_add_X_add_one`,
  `PaperLib.Carlitz.gossConjectureFor_zmodTwo_X_sq_add_X_add_one`.

## References

* L. Carlitz, *On certain functions connected with polynomials in a Galois field*, Duke Math. J. 1
  (1935), 137–168. DOI: 10.1215/S0012-7094-35-00114-4.
* D. R. Hayes, *Explicit class field theory for rational function fields*, Trans. Amer. Math. Soc.
  189 (1974), 77–91. DOI: 10.1090/S0002-9947-1974-0330106-6.
* D. Goss, *Basic Structures of Function Field Arithmetic*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), Vol. 35, Springer, Berlin, 1996. DOI: 10.1007/978-3-642-61480-4.
* M. Rosen, *Number Theory in Function Fields*, Graduate Texts in Mathematics, Vol. 210, Springer,
  New York, 2002. DOI: 10.1007/978-1-4757-6046-0.
* D. S. Thakur, *Function Field Arithmetic*, World Scientific, River Edge, NJ, 2004.
  DOI: 10.1142/5535.
* B. Anglès, *On $L$-functions of cyclotomic function fields*, J. Number Theory 116 (2006),
  247–269.
-/

public section

open Polynomial

namespace PaperLib.Nat

/-- **Goss $q$-magic number** (Goss 1996, §8.21): $i \in \mathbb{N}$ is $q$-magic if
$i = c \, q^n + q^n - 1$ for some $c, n \in \mathbb{N}$ with $c \le q - 2$. -/
def IsQMagic (q i : ℕ) : Prop :=
  ∃ c n : ℕ, c ≤ q - 2 ∧ i = c * q ^ n + q ^ n - 1

/-- Definitional unfolding of `PaperLib.Nat.IsQMagic`. -/
theorem isQMagic_def (q i : ℕ) :
    IsQMagic q i = ∃ c n : ℕ, c ≤ q - 2 ∧ i = c * q ^ n + q ^ n - 1 := by rfl

@[grind =]
theorem isQMagic_iff {q i : ℕ} :
    IsQMagic q i ↔ ∃ c n : ℕ, c ≤ q - 2 ∧ i = c * q ^ n + q ^ n - 1 := by rfl

/-- For every $q \ge 2$ and $n \in \mathbb{N}$, $q^n - 1$ is $q$-magic ($c = 0$). -/
theorem isQMagic_pow_sub_one {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    IsQMagic q (q ^ n - 1) := by
  exact ⟨0, n, Nat.le_sub_of_add_le hq, by simp⟩

end PaperLib.Nat

namespace PaperLib.Carlitz

open scoped PaperLib.Carlitz

/-! ### 1. Artin $L$-Polynomials, Reciprocal Polynomials, and Reciprocal Roots -/

section ArtinLPoly

private theorem one_sub_X_ne_zero {R : Type*} [Ring R] [Nontrivial R] :
    (1 - X : R[X]) ≠ 0 := by
  intro h0
  have := congrArg (fun p : R[X] ↦ p.coeff 0) h0
  simp at this

/-- **Artin $L$-polynomial** $L(X, \chi) \in R[X]$: equals $D_\chi(X) / (1 - X) =
-(D_\chi(X) /_{\mathrm{m}} (X - 1))$ when $\chi$ is even, and $D_\chi(X)$ when $\chi$ is odd. -/
noncomputable def artinLPoly (F : Type*) [Field F] [Finite F] (P : F[X])
    {R : Type*} [CommRing R] (χ : MulChar (F[X] ⧸ Ideal.span {P}) R) : R[X] := by
  classical exact
    if IsEvenDirichletChar χ then -(dirichletPoly F P χ /ₘ (X - 1)) else dirichletPoly F P χ

/-- Definitional unfolding of `PaperLib.Carlitz.artinLPoly`. -/
theorem artinLPoly_def (F : Type*) [Field F] [Finite F] (P : F[X])
    {R : Type*} [CommRing R] (χ : MulChar (F[X] ⧸ Ideal.span {P}) R)
    [Decidable (IsEvenDirichletChar χ)] :
    artinLPoly F P χ =
      if IsEvenDirichletChar χ then -(dirichletPoly F P χ /ₘ (X - 1)) else dirichletPoly F P χ := by
  unfold artinLPoly; split_ifs <;> rfl

/-- Evaluation of `PaperLib.Carlitz.artinLPoly` when $\chi$ is even. -/
theorem artinLPoly_of_isEvenDirichletChar (F : Type*) [Field F] [Finite F] (P : F[X])
    {R : Type*} [CommRing R] {χ : MulChar (F[X] ⧸ Ideal.span {P}) R}
    (heven : IsEvenDirichletChar χ) :
    artinLPoly F P χ = -(dirichletPoly F P χ /ₘ (X - 1)) := by
  classical rw [artinLPoly_def, ite_eq_left heven]

/-- Evaluation of `PaperLib.Carlitz.artinLPoly` when $\chi$ is odd. -/
theorem artinLPoly_of_not_isEvenDirichletChar (F : Type*) [Field F] [Finite F] (P : F[X])
    {R : Type*} [CommRing R] {χ : MulChar (F[X] ⧸ Ideal.span {P}) R}
    (hodd : ¬ IsEvenDirichletChar χ) :
    artinLPoly F P χ = dirichletPoly F P χ := by
  classical rw [artinLPoly_def, ite_eq_right hodd]

/-- **Euler-factor relation** at $\infty$: for monic irreducible $P \in F[X]$, nontrivial even
character $\chi$ into a characteristic-zero domain $R$, $D_\chi(X) = (1 - X) L(X, \chi)$. -/
theorem dirichletPoly_eq_one_sub_X_mul_artinLPoly {F : Type*} [Field F] [Finite F] {P : F[X]}
    (hP : P.Monic) [Fact (Irreducible P)] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) R} (hχ : χ ≠ 1) (heven : IsEvenDirichletChar χ) :
    dirichletPoly F P χ = (1 - X) * artinLPoly F P χ := by
  have hmod : dirichletPoly F P χ %ₘ (X - 1 : R[X]) = 0 := by
    rw [← C_1, modByMonic_X_sub_C_eq_C_eval, eval_one_dirichletPoly_eq_zero hP hχ heven, C_0]
  have hdiv := modByMonic_add_div (dirichletPoly F P χ) (X - 1 : R[X])
  rw [hmod, zero_add] at hdiv
  rw [artinLPoly_of_isEvenDirichletChar F P heven]
  calc dirichletPoly F P χ = (X - 1) * (dirichletPoly F P χ /ₘ (X - 1)) := hdiv.symm
    _ = (1 - X) * -(dirichletPoly F P χ /ₘ (X - 1)) := by ring

/-- Exact degree of `PaperLib.Carlitz.artinLPoly` when $\chi$ is nontrivial and even:
$\deg(P) - 2$. -/
theorem natDegree_artinLPoly_of_isEvenDirichletChar {F : Type*} [Field F] [Finite F] {P : F[X]}
    (hP : P.Monic) [Fact (Irreducible P)]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P)} (hχ : χ ≠ 1)
    (heven : IsEvenDirichletChar χ) :
    (artinLPoly F P χ).natDegree = P.natDegree - 2 := by
  have hd2 : 2 ≤ P.natDegree := two_le_natDegree_of_isEvenDirichletChar hP hχ heven
  have hmul := dirichletPoly_eq_one_sub_X_mul_artinLPoly hP hχ heven
  have hL0 : artinLPoly F P χ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hmul; exact dirichletPoly_ne_zero hP hχ hmul
  have h1X_deg : (1 - X : (TeichmullerRing F P)[X]).natDegree = 1 := by
    rw [show (1 - X : (TeichmullerRing F P)[X]) = C (-1) * X + C 1 by
        simp only [C_neg, C_1]; ring,
      natDegree_add_C, natDegree_C_mul_X _ (neg_ne_zero.mpr one_ne_zero)]
  have hdeg := congrArg natDegree hmul
  rw [natDegree_dirichletPoly hP hχ, natDegree_mul one_sub_X_ne_zero hL0, h1X_deg] at hdeg
  omega

/-- Exact degree of `PaperLib.Carlitz.artinLPoly` when $\chi$ is odd: $\deg(P) - 1$. -/
theorem natDegree_artinLPoly_of_not_isEvenDirichletChar {F : Type*} [Field F] [Finite F]
    {P : F[X]} (hP : P.Monic) [Fact (Irreducible P)]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P)} (hχ : χ ≠ 1)
    (hodd : ¬ IsEvenDirichletChar χ) :
    (artinLPoly F P χ).natDegree = P.natDegree - 1 := by
  rw [artinLPoly_of_not_isEvenDirichletChar F P hodd, natDegree_dirichletPoly hP hχ]

/-- Constant term $[X^0] L(X, \chi) = 1$ for monic irreducible $P$ and nontrivial $\chi$. -/
@[simp, grind =]
theorem coeff_zero_artinLPoly {F : Type*} [Field F] [Finite F] {P : F[X]} (hP : P.Monic)
    [Fact (Irreducible P)] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) R} (hχ : χ ≠ 1) :
    (artinLPoly F P χ).coeff 0 = 1 := by
  have hd : 0 < P.natDegree := (Fact.out : Irreducible P).natDegree_pos
  by_cases heven : IsEvenDirichletChar χ
  · have hmul := congrArg (fun p : R[X] ↦ p.coeff 0)
      (dirichletPoly_eq_one_sub_X_mul_artinLPoly hP hχ heven)
    rw [coeff_zero_dirichletPoly hd, mul_coeff_zero, coeff_sub, coeff_one, ite_eq_left rfl,
      coeff_X_zero, sub_zero, one_mul] at hmul
    exact hmul.symm
  · rw [artinLPoly_of_not_isEvenDirichletChar F P heven, coeff_zero_dirichletPoly hd]

/-- Value at zero $L(0, \chi) = 1$ for monic irreducible $P$ and nontrivial $\chi$. -/
@[simp, grind =]
theorem eval_zero_artinLPoly {F : Type*} [Field F] [Finite F] {P : F[X]} (hP : P.Monic)
    [Fact (Irreducible P)] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) R} (hχ : χ ≠ 1) :
    (artinLPoly F P χ).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_artinLPoly hP hχ]

/-- For monic irreducible $P$ and nontrivial $\chi$ into a characteristic-zero domain,
$L(X, \chi) \ne 0$. -/
theorem artinLPoly_ne_zero {F : Type*} [Field F] [Finite F] {P : F[X]} (hP : P.Monic)
    [Fact (Irreducible P)] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) R} (hχ : χ ≠ 1) :
    artinLPoly F P χ ≠ 0 := by
  intro h0
  have h1 := congrArg (fun p : R[X] ↦ p.coeff 0) h0
  rw [coeff_zero_artinLPoly hP hχ, coeff_zero] at h1
  exact one_ne_zero h1

/-- Functoriality of `PaperLib.Carlitz.artinLPoly` along injective ring homomorphisms between
characteristic-zero domains when `χ ≠ 1`. -/
theorem map_artinLPoly_of_injective {F : Type*} [Field F] [Finite F] {P : F[X]} (hP : P.Monic)
    [Fact (Irreducible P)] {R R' : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing R'] [IsDomain R'] [CharZero R'] {f : R →+* R'} (hf : Function.Injective f)
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) R} (hχ : χ ≠ 1) :
    (artinLPoly F P χ).map f = artinLPoly F P (χ.ringHomComp f) := by
  have hχ' : χ.ringHomComp f ≠ 1 := (MulChar.ringHomComp_ne_one_iff hf).mpr hχ
  by_cases heven : IsEvenDirichletChar χ
  · have heven' : IsEvenDirichletChar (χ.ringHomComp f) :=
      (isEvenDirichletChar_ringHomComp_iff hf).mpr heven
    have hD1 := congrArg (Polynomial.map f)
      (dirichletPoly_eq_one_sub_X_mul_artinLPoly hP hχ heven)
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
      map_dirichletPoly, dirichletPoly_eq_one_sub_X_mul_artinLPoly hP hχ' heven'] at hD1
    exact (mul_left_cancel₀ one_sub_X_ne_zero hD1).symm
  · have hodd' : ¬ IsEvenDirichletChar (χ.ringHomComp f) := by
      rwa [isEvenDirichletChar_ringHomComp_iff hf]
    rw [artinLPoly_of_not_isEvenDirichletChar F P heven,
      artinLPoly_of_not_isEvenDirichletChar F P hodd', map_dirichletPoly]

/-- **Reciprocal Artin polynomial** $R_\chi(Y) := L(X, \chi).\mathrm{reverse} \in R[Y]$. -/
noncomputable def reciprocalLPoly (F : Type*) [Field F] [Finite F] (P : F[X])
    {R : Type*} [CommRing R] (χ : MulChar (F[X] ⧸ Ideal.span {P}) R) : R[X] :=
  (artinLPoly F P χ).reverse

/-- Definitional unfolding of `PaperLib.Carlitz.reciprocalLPoly`. -/
theorem reciprocalLPoly_def (F : Type*) [Field F] [Finite F] (P : F[X])
    {R : Type*} [CommRing R] (χ : MulChar (F[X] ⧸ Ideal.span {P}) R) :
    reciprocalLPoly F P χ = (artinLPoly F P χ).reverse := by rfl

private theorem natTrailingDegree_artinLPoly_eq_zero {F : Type*} [Field F] [Finite F] {P : F[X]}
    (hP : P.Monic) [Fact (Irreducible P)] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) R} (hχ : χ ≠ 1) :
    (artinLPoly F P χ).natTrailingDegree = 0 :=
  natTrailingDegree_eq_zero.mpr <| Or.inr <| by
    rw [coeff_zero_artinLPoly hP hχ]; exact one_ne_zero

/-- When $L(X, \chi)$ has constant term $1$ (e.g. monic irreducible $P$ and nontrivial $\chi$),
$R_\chi(Y)$ is monic of the same degree as $L(X, \chi)$. -/
theorem monic_reciprocalLPoly {F : Type*} [Field F] [Finite F] {P : F[X]} (hP : P.Monic)
    [Fact (Irreducible P)] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) R} (hχ : χ ≠ 1) :
    (reciprocalLPoly F P χ).Monic := by
  rw [reciprocalLPoly_def, Monic.def, reverse_leadingCoeff, trailingCoeff,
    natTrailingDegree_artinLPoly_eq_zero hP hχ, coeff_zero_artinLPoly hP hχ]

/-- Exact degree of `PaperLib.Carlitz.reciprocalLPoly`. -/
@[simp, grind =]
theorem natDegree_reciprocalLPoly {F : Type*} [Field F] [Finite F] {P : F[X]} (hP : P.Monic)
    [Fact (Irreducible P)] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) R} (hχ : χ ≠ 1) :
    (reciprocalLPoly F P χ).natDegree = (artinLPoly F P χ).natDegree := by
  rw [reciprocalLPoly_def, reverse_natDegree, natTrailingDegree_artinLPoly_eq_zero hP hχ, tsub_zero]

private theorem algebraMap_teichmullerRing_algClosure_injective (F : Type*) [Field F] [Finite F]
    (P : F[X]) [Fact (Irreducible P)] :
    Function.Injective (algebraMap (TeichmullerRing F P) (AlgClosureField F P)) :=
  (algebraMap (TeichmullerField F P) (AlgClosureField F P)).injective.comp
    (IsFractionRing.injective (TeichmullerRing F P) (TeichmullerField F P))

/-- **Reciprocal root multiset** $\mathcal{R}(\chi) \subset \Omega_P$: the multiset of roots of
$R_\chi(Y)$ in the algebraic closure $\Omega_P = \overline{\mathrm{Frac}(W_P)}$. -/
noncomputable def reciprocalRoots (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] (χ : MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P)) :
    Multiset (AlgClosureField F P) :=
  ((reciprocalLPoly F P χ).map (algebraMap (TeichmullerRing F P) (AlgClosureField F P))).roots

/-- Definitional unfolding of `PaperLib.Carlitz.reciprocalRoots`. -/
theorem reciprocalRoots_def (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] (χ : MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P)) :
    reciprocalRoots F P χ =
      ((reciprocalLPoly F P χ).map
        (algebraMap (TeichmullerRing F P) (AlgClosureField F P))).roots := by rfl

/-- Cardinality of the reciprocal root multiset equals $\deg_X L(X, \chi)$. -/
theorem card_reciprocalRoots {F : Type*} [Field F] [Finite F] {P : F[X]} (hP : P.Monic)
    [Fact (Irreducible P)] {χ : MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P)}
    (hχ : χ ≠ 1) :
    (reciprocalRoots F P χ).card = (artinLPoly F P χ).natDegree := by
  let ι := algebraMap (TeichmullerRing F P) (AlgClosureField F P)
  have hsplits : ((reciprocalLPoly F P χ).map ι).Splits := IsAlgClosed.splits _
  rw [reciprocalRoots_def, ← hsplits.natDegree_eq_card_roots,
    natDegree_map_eq_of_injective (algebraMap_teichmullerRing_algClosure_injective F P)]
  exact natDegree_reciprocalLPoly hP hχ

/-- Every reciprocal root $\alpha \in \mathcal{R}(\chi)$ is integral over $W_P$ and hence
satisfies $v_p(\alpha) \ge 0$ in $\Omega_P$. -/
theorem nonneg_padicAlgClosureVal_of_mem_reciprocalRoots {F : Type*} [Field F] [Finite F]
    {P : F[X]} (hP : P.Monic) [Fact (Irreducible P)]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P)} (hχ : χ ≠ 1)
    {α : AlgClosureField F P} (hα : α ∈ reciprocalRoots F P χ) :
    (0 : WithTop ℝ) ≤ padicAlgClosureVal F P α := by
  refine nonneg_padicAlgClosureVal_of_isIntegral ⟨reciprocalLPoly F P χ,
    monic_reciprocalLPoly hP hχ, ?_⟩
  rw [← eval_map]
  exact isRoot_of_mem_roots hα

private theorem reverse_reverse_of_natTrailingDegree_eq_zero {R : Type*} [Semiring R] {f : R[X]}
    (hf : f.natTrailingDegree = 0) : f.reverse.reverse = f := by
  calc f.reverse.reverse = reflect f.reverse.natDegree f.reverse := rfl
    _ = reflect f.natDegree (reflect f.natDegree f) := by
      rw [reverse_natDegree, hf, tsub_zero, reverse]
    _ = f := reflect_reflect

private theorem reverse_X_sub_C {R : Type*} [Ring R] [Nontrivial R] (α : R) :
    (X - C α).reverse = 1 - C α * X := by
  ext n
  rw [coeff_reverse, natDegree_X_sub_C, coeff_sub, coeff_X, coeff_C, coeff_sub, coeff_one,
    coeff_C_mul_X]
  rcases n with _ | _ | n
  · rw [revAt_le (by omega)]; simp
  · rw [revAt_le (by omega)]; simp
  · rw [revAt_eq_self_of_lt (by omega : 1 < n + 2)]; simp

/-- Every reciprocal root $\alpha \in \mathcal{R}(\chi)$ is nonzero. -/
theorem mem_reciprocalRoots_ne_zero {F : Type*} [Field F] [Finite F] {P : F[X]} (hP : P.Monic)
    [Fact (Irreducible P)] {χ : MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P)}
    (hχ : χ ≠ 1) {α : AlgClosureField F P} (hα : α ∈ reciprocalRoots F P χ) :
    α ≠ 0 := by
  intro h0
  rw [h0] at hα
  have hroot : ((reciprocalLPoly F P χ).map
      (algebraMap (TeichmullerRing F P) (AlgClosureField F P))).eval 0 = 0 :=
    isRoot_of_mem_roots hα
  rw [← coeff_zero_eq_eval_zero, coeff_map, reciprocalLPoly_def, coeff_zero_reverse] at hroot
  have hlc0 : (artinLPoly F P χ).leadingCoeff = 0 :=
    (algebraMap_teichmullerRing_algClosure_injective F P).eq_iff.mp
      (hroot.trans (map_zero _).symm)
  exact artinLPoly_ne_zero hP hχ (leadingCoeff_eq_zero.mp hlc0)

/-- **Linear factorization of $L(X, \chi)$ over $\Omega_P$**:
$L(X, \chi) = \prod_{\alpha \in \mathcal{R}(\chi)} (1 - \alpha X)$ in $\Omega_P[X]$. -/
theorem map_artinLPoly_eq_prod_one_sub_mul_X {F : Type*} [Field F] [Finite F] {P : F[X]}
    (hP : P.Monic) [Fact (Irreducible P)]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P)} (hχ : χ ≠ 1) :
    (artinLPoly F P χ).map (algebraMap (TeichmullerRing F P) (AlgClosureField F P)) =
      ((reciprocalRoots F P χ).map (fun α ↦ 1 - C α * X)).prod := by
  let ι := algebraMap (TeichmullerRing F P) (AlgClosureField F P)
  have hm : ((reciprocalLPoly F P χ).map ι).Monic := (monic_reciprocalLPoly hP hχ).map ι
  have hsplits : ((reciprocalLPoly F P χ).map ι).Splits := IsAlgClosed.splits _
  have hrev_map : (reciprocalLPoly F P χ).map ι = ((artinLPoly F P χ).map ι).reverse := by
    rw [reciprocalLPoly_def, reverse, reverse,
      natDegree_map_eq_of_injective (algebraMap_teichmullerRing_algClosure_injective F P),
      reflect_map]
  have htrail : ((artinLPoly F P χ).map ι).natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr <| Or.inr <| by
      rw [coeff_map, coeff_zero_artinLPoly hP hχ, map_one]; exact one_ne_zero
  have hL_eq : (artinLPoly F P χ).map ι =
      (((reciprocalRoots F P χ).map (fun α ↦ X - C α)).prod).reverse := by
    rw [← reverse_reverse_of_natTrailingDegree_eq_zero htrail, ← hrev_map]
    exact congrArg reverse (hsplits.eq_prod_roots_of_monic hm)
  rw [hL_eq]
  induction reciprocalRoots F P χ using Multiset.induction_on with
  | empty => simp [reverse]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, reverse_X_sub_C,
      Multiset.map_cons, Multiset.prod_cons, ih]

end ArtinLPoly

/-! ### 2. Goss's Congruent-to-One Polynomial and Goss's Conjecture -/

section GossFactor

/-- **Goss's congruent-to-one factor** $g(X, \chi) \in \Omega_P[X]$: the product of $(1 - \alpha X)$
over all reciprocal roots $\alpha \in \mathcal{R}(\chi)$ satisfying $v_p(\alpha - 1) > 0$. -/
noncomputable def gossCongruentOnePoly (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] (χ : MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P)) :
    Polynomial (AlgClosureField F P) := by
  classical exact
    (((reciprocalRoots F P χ).filter
      (fun α ↦ (0 : WithTop ℝ) < padicAlgClosureVal F P (α - 1))).map
        (fun α ↦ 1 - C α * X)).prod

/-- Definitional unfolding of `PaperLib.Carlitz.gossCongruentOnePoly`. -/
theorem gossCongruentOnePoly_def (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] (χ : MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P))
    [DecidablePred
      (fun α : AlgClosureField F P ↦ (0 : WithTop ℝ) < padicAlgClosureVal F P (α - 1))] :
    gossCongruentOnePoly F P χ =
      (((reciprocalRoots F P χ).filter
        (fun α ↦ (0 : WithTop ℝ) < padicAlgClosureVal F P (α - 1))).map
          (fun α ↦ 1 - C α * X)).prod := by
  unfold gossCongruentOnePoly
  congr 1; congr 1; congr 1

private theorem one_sub_C_mul_X_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (α : R) :
    (1 - C α * X : R[X]) ≠ 0 := by
  intro h0; have := congrArg (fun p : R[X] ↦ p.coeff 0) h0; simp at this

private theorem natDegree_one_sub_C_mul_X {R : Type*} [CommRing R] {α : R}
    (hα : α ≠ 0) : (1 - C α * X : R[X]).natDegree = 1 := by
  rw [show (1 - C α * X : R[X]) = C (-α) * X + C 1 by simp only [C_neg, C_1]; ring,
    natDegree_add_C, natDegree_C_mul_X _ (neg_ne_zero.mpr hα)]

/-- Every factor `1 - C α * X` is nonzero, hence `gossCongruentOnePoly F P χ ≠ 0`. -/
theorem gossCongruentOnePoly_ne_zero (F : Type*) [Field F] [Finite F] (P : F[X])
    [Fact (Irreducible P)] (χ : MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P)) :
    gossCongruentOnePoly F P χ ≠ 0 := by
  classical
  rw [gossCongruentOnePoly_def]
  exact Multiset.prod_ne_zero fun hmem ↦ by
    obtain ⟨α, _, hα⟩ := Multiset.mem_map.mp hmem
    exact one_sub_C_mul_X_ne_zero α hα

/-- **Degree of Goss's factor**: $\deg_X g(X, \chi)$ equals the number of reciprocal roots
$\alpha \in \mathcal{R}(\chi)$ (counted with multiplicity) with $v_p(\alpha - 1) > 0$. -/
theorem natDegree_gossCongruentOnePoly_eq_card_filter {F : Type*} [Field F] [Finite F] {P : F[X]}
    (hP : P.Monic) [Fact (Irreducible P)]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P)} (hχ : χ ≠ 1)
    [DecidablePred
      (fun α : AlgClosureField F P ↦ (0 : WithTop ℝ) < padicAlgClosureVal F P (α - 1))] :
    (gossCongruentOnePoly F P χ).natDegree =
      ((reciprocalRoots F P χ).filter
        (fun α ↦ (0 : WithTop ℝ) < padicAlgClosureVal F P (α - 1))).card := by
  rw [gossCongruentOnePoly_def]
  let S := (reciprocalRoots F P χ).filter
    (fun α ↦ (0 : WithTop ℝ) < padicAlgClosureVal F P (α - 1))
  have hmem0 : (0 : Polynomial (AlgClosureField F P)) ∉ S.map (fun α ↦ 1 - C α * X) := by
    intro h0; obtain ⟨α, _, hα⟩ := Multiset.mem_map.mp h0; exact one_sub_C_mul_X_ne_zero α hα
  rw [natDegree_multiset_prod _ hmem0, Multiset.map_map]
  have hmap1 : (S.map (natDegree ∘ fun α ↦ 1 - C α * X)) = S.map (fun _ ↦ 1) :=
    Multiset.map_congr rfl fun α hα ↦ natDegree_one_sub_C_mul_X
      (mem_reciprocalRoots_ne_zero hP hχ (Multiset.mem_filter.mp hα).1)
  rw [hmap1, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]

/-- **Goss's conjecture for a fixed $(F, P, i)$** (Goss 1996, §8.21; Anglès 2006, §5):
$\deg_X g(X, \omega_P^i) \le 1$. -/
def GossConjectureFor (F : Type*) [Field F] [Finite F] (P : F[X]) [Fact (Irreducible P)]
    (i : ℕ) : Prop :=
  (gossCongruentOnePoly F P (teichmullerMulChar F P ^ i)).natDegree ≤ 1

/-- Definitional unfolding of `PaperLib.Carlitz.GossConjectureFor`. -/
theorem gossConjectureFor_def (F : Type*) [Field F] [Finite F] (P : F[X]) [Fact (Irreducible P)]
    (i : ℕ) :
    GossConjectureFor F P i =
      ((gossCongruentOnePoly F P (teichmullerMulChar F P ^ i)).natDegree ≤ 1) := by rfl

@[simp, grind =]
theorem gossConjectureFor_iff {F : Type*} [Field F] [Finite F] {P : F[X]} [Fact (Irreducible P)]
    {i : ℕ} :
    GossConjectureFor F P i ↔
      (gossCongruentOnePoly F P (teichmullerMulChar F P ^ i)).natDegree ≤ 1 := by rfl

/-- **Goss's conjecture on $\deg_X g(X, \omega_P^i)$** (Goss 1996, §8.21; Anglès 2006, §5):
for every finite field $F$ ($\lvert F \rvert = q$), every monic irreducible $P \in F[X]$, and every
$q$-magic exponent $i$ with $1 \le i \le q^{\deg(P)} - 2$, one has
$\deg_X g(X, \omega_P^i) \le 1$. -/
def GossConjecture : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (P : F[X]), P.Monic → ∀ [Fact (Irreducible P)] (i : ℕ),
    1 ≤ i → i ≤ Nat.card F ^ P.natDegree - 2 → PaperLib.Nat.IsQMagic (Nat.card F) i →
      GossConjectureFor F P i

/-- Definitional unfolding of `PaperLib.Carlitz.GossConjecture`. -/
theorem gossConjecture_def :
    GossConjecture =
      ∀ (F : Type) [Field F] [Finite F] (P : F[X]), P.Monic → ∀ [Fact (Irreducible P)] (i : ℕ),
        1 ≤ i → i ≤ Nat.card F ^ P.natDegree - 2 → PaperLib.Nat.IsQMagic (Nat.card F) i →
          GossConjectureFor F P i := by rfl

@[grind =]
theorem gossConjecture_iff :
    GossConjecture ↔
      ∀ (F : Type) [Field F] [Finite F] (P : F[X]), P.Monic → ∀ [Fact (Irreducible P)] (i : ℕ),
        1 ≤ i → i ≤ Nat.card F ^ P.natDegree - 2 → PaperLib.Nat.IsQMagic (Nat.card F) i →
          GossConjectureFor F P i := by rfl

end GossFactor

/-! ### 3. Characteristic-$p$ Reduction Formulas -/

section ReductionFormulas

private theorem rootMultiplicity_multiset_prod_linear {E : Type*} [Field E]
    (s : Multiset E[X]) (hs : ∀ f ∈ s, f ≠ 0) (x : E) :
    Polynomial.rootMultiplicity x s.prod = (s.map (Polynomial.rootMultiplicity x)).sum := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons f s ih =>
    have hf0 : f ≠ 0 := hs f (Multiset.mem_cons_self f s)
    have hs0 : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦
      hs 0 (Multiset.mem_cons_of_mem h0) rfl
    rw [Multiset.prod_cons, Polynomial.rootMultiplicity_mul (mul_ne_zero hf0 hs0),
      ih fun g hg ↦ hs g (Multiset.mem_cons_of_mem hg), Multiset.map_cons, Multiset.sum_cons]

/-- **Characteristic-$p$ root-multiplicity reduction**: for monic irreducible $P \in F[X]$ and any
nontrivial character $\chi : (F[X] / (P))^\times \to W_P^\times$,
$\deg_X g(X, \chi) = \mathrm{ord}_{X = 1}(\overline{L}(X, \chi))$ in $(F[X] / (P))[X]$. -/
theorem natDegree_gossCongruentOnePoly_eq_rootMultiplicity {F : Type*} [Field F] [Finite F]
    {P : F[X]} (hP : P.Monic) [Fact (Irreducible P)]
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) (TeichmullerRing F P)} (hχ : χ ≠ 1) :
    (gossCongruentOnePoly F P χ).natDegree =
      Polynomial.rootMultiplicity 1 ((artinLPoly F P χ).map WittVector.constantCoeff) := by
  classical
  let W := TeichmullerRing F P
  let Ω := AlgClosureField F P
  let OΩ := algClosureIntegers F P
  let κ := IsLocalRing.ResidueField OΩ
  let redW : W →+* CyclotomicResidue F P := WittVector.constantCoeff
  let redO : OΩ →+* κ := IsLocalRing.residue OΩ
  let ιW : W →+* OΩ := teichmullerRingToAlgClosureIntegers F P
  let ιk : CyclotomicResidue F P →+* κ := residueFieldEmbedding F P
  have hcomp : redO.comp ιW = ιk.comp redW := by
    ext w
    change redO (ιW w) = ιk (redW w)
    exact (residueFieldEmbedding_constantCoeff w).symm
  have hL_bar_eq : ((artinLPoly F P χ).map redW).map ιk =
      ((artinLPoly F P χ).map ιW).map redO := by
    rw [Polynomial.map_map, Polynomial.map_map, hcomp]
  have hord_eq : Polynomial.rootMultiplicity 1 ((artinLPoly F P χ).map redW) =
      Polynomial.rootMultiplicity 1 (((artinLPoly F P χ).map redW).map ιk) := by
    have heq := Polynomial.eq_rootMultiplicity_map (residueFieldEmbedding_injective F P)
      (p := (artinLPoly F P χ).map redW) (1 : CyclotomicResidue F P)
    simpa only [map_one] using heq
  rw [natDegree_gossCongruentOnePoly_eq_card_filter hP hχ, hord_eq, hL_bar_eq]
  have hroots_int : ∀ α ∈ reciprocalRoots F P χ, α ∈ OΩ := fun α hα ↦
    mem_algClosureIntegers_iff.mpr (nonneg_padicAlgClosureVal_of_mem_reciprocalRoots hP hχ hα)
  have hprod_OΩ : (artinLPoly F P χ).map ιW =
      ((reciprocalRoots F P χ).attach.map
        (fun α ↦ (1 - C ⟨α.1, hroots_int α.1 α.2⟩ * X : OΩ[X]))).prod := by
    apply Polynomial.map_injective (algebraMap OΩ Ω) Subtype.coe_injective
    rw [Polynomial.map_map]
    have hcoe : (algebraMap OΩ Ω).comp ιW = algebraMap W Ω :=
      RingHom.ext fun w ↦ coe_teichmullerRingToAlgClosureIntegers w
    rw [hcoe, map_artinLPoly_eq_prod_one_sub_mul_X hP hχ]
    have hmap_prod : (((reciprocalRoots F P χ).attach.map
        (fun α ↦ (1 - C ⟨α.1, hroots_int α.1 α.2⟩ * X : OΩ[X]))).prod).map (algebraMap OΩ Ω) =
        (((reciprocalRoots F P χ).attach.map
          (fun α ↦ (1 - C α.1 * X : Ω[X]))).prod) := by
      rw [Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun α _ ↦ ?_
      change (1 - C ⟨α.1, hroots_int α.1 α.2⟩ * X : OΩ[X]).map (algebraMap OΩ Ω) =
        1 - C α.1 * X
      rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X]
      rfl
    rw [hmap_prod]
    congr 1
    exact (Multiset.attach_map_val' (reciprocalRoots F P χ) (fun α ↦ (1 - C α * X : Ω[X]))).symm
  rw [hprod_OΩ, Polynomial.map_multiset_prod]
  have hne0 : ∀ f ∈ ((reciprocalRoots F P χ).attach.map
      (fun α ↦ (1 - C ⟨α.1, hroots_int α.1 α.2⟩ * X : OΩ[X]))).map (Polynomial.map redO),
      f ≠ 0 := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hf
    obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hg
    have hmapf : ((1 - C ⟨α.1, hroots_int α.1 α.2⟩ * X : OΩ[X])).map redO =
        1 - C (redO ⟨α.1, hroots_int α.1 α.2⟩) * X := by
      simp [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X]
    rw [hmapf]
    exact one_sub_C_mul_X_ne_zero _
  rw [rootMultiplicity_multiset_prod_linear _ hne0, Multiset.map_map, Multiset.map_map]
  have hterm : ∀ α : {a // a ∈ reciprocalRoots F P χ},
      Polynomial.rootMultiplicity (1 : κ)
          (((1 - C ⟨α.1, hroots_int α.1 α.2⟩ * X : OΩ[X])).map redO) =
        if (0 : WithTop ℝ) < padicAlgClosureVal F P (α.1 - 1) then 1 else 0 := by
    intro ⟨α, hα⟩
    have hmapf : ((1 - C ⟨α, hroots_int α hα⟩ * X : OΩ[X])).map redO =
        1 - C (redO ⟨α, hroots_int α hα⟩) * X := by
      simp [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X]
    rw [hmapf]
    have hiff : redO ⟨α, hroots_int α hα⟩ = 1 ↔
        (0 : WithTop ℝ) < padicAlgClosureVal F P (α - 1) := by
      rw [← sub_eq_zero, ← map_one redO, ← map_sub]
      change redO (⟨α, hroots_int α hα⟩ - 1) = 0 ↔ _
      rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_algClosureIntegers_iff]
      rfl
    split_ifs with hlt
    · have h1 : redO ⟨α, hroots_int α hα⟩ = 1 := hiff.mpr hlt
      rw [h1, C_1, one_mul, show (1 - X : κ[X]) = C (-1 : κ) * (X - C (1 : κ)) by
          simp only [C_neg, C_1]; ring,
        Polynomial.rootMultiplicity_C_mul (neg_ne_zero.mpr one_ne_zero),
        Polynomial.rootMultiplicity_X_sub_C_self]
    · have hne1 : redO ⟨α, hroots_int α hα⟩ ≠ 1 := fun h1 ↦ hlt (hiff.mp h1)
      apply Polynomial.rootMultiplicity_eq_zero
      rw [IsRoot.def, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_one]
      exact sub_ne_zero.mpr hne1.symm
  let f₁ : {a // a ∈ reciprocalRoots F P χ} → ℕ := fun α ↦
    Polynomial.rootMultiplicity (1 : κ) (((1 - C ⟨α.1, hroots_int α.1 α.2⟩ * X : OΩ[X])).map redO)
  let f₂ : {a // a ∈ reciprocalRoots F P χ} → ℕ := fun α ↦
    if (0 : WithTop ℝ) < padicAlgClosureVal F P (α.1 - 1) then 1 else 0
  have hsum_eq : ((reciprocalRoots F P χ).attach.map f₁).sum =
      ((reciprocalRoots F P χ).attach.map f₂).sum := by
    congr 1; exact Multiset.map_congr rfl fun α _ ↦ hterm α
  change _ = ((reciprocalRoots F P χ).attach.map f₁).sum
  rw [hsum_eq]
  change _ = ((reciprocalRoots F P χ).attach.map
      (fun α ↦ if (0 : WithTop ℝ) < padicAlgClosureVal F P (α.1 - 1) then 1 else 0)).sum
  have hattach : ((reciprocalRoots F P χ).attach.map
      (fun α ↦ if (0 : WithTop ℝ) < padicAlgClosureVal F P (α.1 - 1) then 1 else 0)) =
      (reciprocalRoots F P χ).map
        (fun α ↦ if (0 : WithTop ℝ) < padicAlgClosureVal F P (α - 1) then 1 else 0) :=
    Multiset.attach_map_val' (reciprocalRoots F P χ)
      (fun α ↦ if (0 : WithTop ℝ) < padicAlgClosureVal F P (α - 1) then 1 else 0)
  rw [hattach]
  clear hterm hsum_eq hattach hne0 hprod_OΩ f₁ f₂
  suffices h : ∀ s : Multiset Ω,
      (s.filter (fun α ↦ (0 : WithTop ℝ) < padicAlgClosureVal F P (α - 1))).card =
      (s.map (fun α ↦ if (0 : WithTop ℝ) < padicAlgClosureVal F P (α - 1) then 1 else 0)).sum from
    h (reciprocalRoots F P χ)
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : (0 : WithTop ℝ) < padicAlgClosureVal F P (a - 1)
    · have h1 :
          ((a ::ₘ s).filter (fun α ↦ (0 : WithTop ℝ) < padicAlgClosureVal F P (α - 1))).card =
          (s.filter (fun α ↦ (0 : WithTop ℝ) < padicAlgClosureVal F P (α - 1))).card + 1 := by
        simp [ha, add_comm]
      rw [h1, Multiset.map_cons, Multiset.sum_cons, ite_eq_left ha, ih, add_comm]
    · have h1 :
          ((a ::ₘ s).filter (fun α ↦ (0 : WithTop ℝ) < padicAlgClosureVal F P (α - 1))).card =
          (s.filter (fun α ↦ (0 : WithTop ℝ) < padicAlgClosureVal F P (α - 1))).card := by
        simp [ha]
      rw [h1, Multiset.map_cons, Multiset.sum_cons, ite_eq_right ha, zero_add, ih]

/-- **Modulo-$p$ power-sum expansion of $D_{\omega_P^i}(X)$**: for $1 \le i$, reducing
`dirichletPoly F P (teichmullerMulChar F P ^ i)` modulo $p W_P$ replaces each Teichmüller value
with its $i$-th modular power $(a' \bmod P)^i \in F[X] / (P)$. -/
theorem map_constantCoeff_dirichletPoly_teichmuller_pow {F : Type*} [Field F] [Finite F]
    (P : F[X]) [Fact (Irreducible P)] {i : ℕ} (hi : 1 ≤ i) :
    (dirichletPoly F P (teichmullerMulChar F P ^ i)).map WittVector.constantCoeff =
      ∑ m ∈ Finset.range P.natDegree,
        C (∑ a' ∈ monicPolysOfNatDegree F m,
          (Ideal.Quotient.mk (Ideal.span {P}) a') ^ i) * X ^ m := by
  rw [dirichletPoly_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  exact constantCoeff_teichmullerMulChar_pow hi _

/-- For monic irreducible $P \in F[X]$, $1 \le i \le \lvert F \rvert^{\deg(P)} - 2$, and
$(\lvert F \rvert - 1) \mid i$, the reduced Dirichlet polynomial $\overline{D}_{\omega_P^i}(X)$
vanishes at $X = 1$ with multiplicity at least $1$. -/
theorem one_le_rootMultiplicity_map_constantCoeff_dirichletPoly {F : Type*} [Field F] [Finite F]
    {P : F[X]} (hP : P.Monic) [Fact (Irreducible P)] {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ Nat.card F ^ P.natDegree - 2) (heven : (Nat.card F - 1) ∣ i) :
    1 ≤ Polynomial.rootMultiplicity 1
      ((dirichletPoly F P (teichmullerMulChar F P ^ i)).map WittVector.constantCoeff) := by
  have hχ : teichmullerMulChar F P ^ i ≠ 1 := teichmullerMulChar_pow_ne_one_of_bounds hP hi1 hi2
  have hevenχ : IsEvenDirichletChar (teichmullerMulChar F P ^ i) :=
    (isEvenDirichletChar_teichmullerMulChar_pow_iff i).mpr heven
  have hd : 0 < P.natDegree := (Fact.out : Irreducible P).natDegree_pos
  have hne0 : (dirichletPoly F P (teichmullerMulChar F P ^ i)).map
      (WittVector.constantCoeff : TeichmullerRing F P →+* CyclotomicResidue F P) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : (CyclotomicResidue F P)[X] ↦ p.coeff 0) h0
    rw [coeff_map, coeff_zero_dirichletPoly hd, map_one, coeff_zero] at hc
    exact one_ne_zero hc
  refine (Polynomial.rootMultiplicity_pos hne0).mpr ?_
  rw [IsRoot.def, eval_map]
  have hev := congrArg (WittVector.constantCoeff : TeichmullerRing F P →+* CyclotomicResidue F P)
    (eval_one_dirichletPoly_eq_zero hP hχ hevenχ)
  change (WittVector.constantCoeff : TeichmullerRing F P →+* CyclotomicResidue F P)
    ((dirichletPoly F P (teichmullerMulChar F P ^ i)).eval₂
      (RingHom.id (TeichmullerRing F P)) 1) = _ at hev
  rw [hom_eval₂, RingHom.comp_id, map_one] at hev
  simpa only [map_zero] using hev

/-- **Power-sum reduction for nontrivial even characters**: for monic irreducible $P \in F[X]$,
$1 \le i \le \lvert F \rvert^{\deg(P)} - 2$, and $(\lvert F \rvert - 1) \mid i$,
$\deg_X g(X, \omega_P^i) = \mathrm{ord}_{X=1}(\overline{D}_{\omega_P^i}(X)) - 1$. -/
theorem natDegree_gossCongruentOnePoly_teichmuller_pow_eq {F : Type*} [Field F] [Finite F]
    {P : F[X]} (hP : P.Monic) [Fact (Irreducible P)] {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ Nat.card F ^ P.natDegree - 2) (heven : (Nat.card F - 1) ∣ i) :
    (gossCongruentOnePoly F P (teichmullerMulChar F P ^ i)).natDegree =
      Polynomial.rootMultiplicity 1
        ((dirichletPoly F P (teichmullerMulChar F P ^ i)).map WittVector.constantCoeff) - 1 := by
  have hχ : teichmullerMulChar F P ^ i ≠ 1 := teichmullerMulChar_pow_ne_one_of_bounds hP hi1 hi2
  have hevenχ : IsEvenDirichletChar (teichmullerMulChar F P ^ i) :=
    (isEvenDirichletChar_teichmullerMulChar_pow_iff i).mpr heven
  have hmul := congrArg (Polynomial.map (WittVector.constantCoeff :
      TeichmullerRing F P →+* CyclotomicResidue F P))
    (dirichletPoly_eq_one_sub_X_mul_artinLPoly hP hχ hevenχ)
  rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X] at hmul
  have hL0 : (artinLPoly F P (teichmullerMulChar F P ^ i)).map WittVector.constantCoeff ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : (CyclotomicResidue F P)[X] ↦ p.coeff 0) h0
    rw [coeff_map, coeff_zero_artinLPoly hP hχ, map_one, coeff_zero] at hc
    exact one_ne_zero hc
  have h1X0 : (1 - X : (CyclotomicResidue F P)[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun p : (CyclotomicResidue F P)[X] ↦ p.coeff 0) h0
    simp at this
  have hord := congrArg (Polynomial.rootMultiplicity (1 : CyclotomicResidue F P)) hmul
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero h1X0 hL0),
    show (1 - X : (CyclotomicResidue F P)[X]) = C (-1) * (X - C 1) by
      simp only [C_neg, C_1]; ring,
    Polynomial.rootMultiplicity_C_mul (neg_ne_zero.mpr one_ne_zero),
    Polynomial.rootMultiplicity_X_sub_C_self,
    ← natDegree_gossCongruentOnePoly_eq_rootMultiplicity hP hχ] at hord
  omega

end ReductionFormulas

/-! ### 4. Concrete Benchmark Witness over $\mathbb{F}_2$ -/

section ZModTwoWitness

open PaperLib.Polynomial

private lemma card_zmod_two_pow_two :
    Nat.card (ZMod 2) ^ (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 4 := by
  rw [Nat.card_zmod 2, natDegree_zmodTwo_X_sq_add_X_add_one]
  norm_num

private lemma teichmuller_zmodTwo_X_sq_add_X_add_one_props
    (hF : Fact (Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]))) :
    teichmullerMulChar (ZMod 2) (X ^ 2 + X + 1) ^ 1 ≠ 1 ∧
      IsEvenDirichletChar (teichmullerMulChar (ZMod 2) (X ^ 2 + X + 1) ^ 1) :=
  ⟨teichmullerMulChar_pow_ne_one_of_bounds monic_zmodTwo_X_sq_add_X_add_one le_rfl
      (by rw [card_zmod_two_pow_two]; norm_num),
    (isEvenDirichletChar_teichmullerMulChar_pow_iff 1).mpr (by rw [Nat.card_zmod])⟩

/-- Over $\mathbb{F}_2$ with $P = T^2 + T + 1$ and $i = 1$,
$\deg_X L(X, \omega_P) = 0$ and hence $L(X, \omega_P) = 1 \in W_P[X]$. -/
theorem artinLPoly_zmodTwo_X_sq_add_X_add_one :
    let _ : Fact (Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
      ⟨irreducible_zmodTwo_X_sq_add_X_add_one⟩
    artinLPoly (ZMod 2) (X ^ 2 + X + 1)
      (teichmullerMulChar (ZMod 2) (X ^ 2 + X + 1) ^ 1) = 1 := by
  let _ : Fact (Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
    ⟨irreducible_zmodTwo_X_sq_add_X_add_one⟩
  obtain ⟨hχ, heven⟩ :=
    teichmuller_zmodTwo_X_sq_add_X_add_one_props ⟨irreducible_zmodTwo_X_sq_add_X_add_one⟩
  have hdeg0 : (artinLPoly (ZMod 2) (X ^ 2 + X + 1)
      (teichmullerMulChar (ZMod 2) (X ^ 2 + X + 1) ^ 1)).natDegree = 0 := by
    rw [natDegree_artinLPoly_of_isEvenDirichletChar monic_zmodTwo_X_sq_add_X_add_one hχ heven,
      natDegree_zmodTwo_X_sq_add_X_add_one]
  change artinLPoly (ZMod 2) (X ^ 2 + X + 1)
    (teichmullerMulChar (ZMod 2) (X ^ 2 + X + 1) ^ 1) = 1
  rw [eq_C_of_natDegree_eq_zero hdeg0,
    coeff_zero_artinLPoly monic_zmodTwo_X_sq_add_X_add_one hχ, C_1]

/-- Over $\mathbb{F}_2$ with $P = T^2 + T + 1$ and $i = 1$, $D_{\omega_P}(X) = 1 - X \in W_P[X]$. -/
theorem dirichletPoly_zmodTwo_X_sq_add_X_add_one :
    let _ : Fact (Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
      ⟨irreducible_zmodTwo_X_sq_add_X_add_one⟩
    dirichletPoly (ZMod 2) (X ^ 2 + X + 1)
      (teichmullerMulChar (ZMod 2) (X ^ 2 + X + 1) ^ 1) = 1 - X := by
  let _ : Fact (Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
    ⟨irreducible_zmodTwo_X_sq_add_X_add_one⟩
  obtain ⟨hχ, heven⟩ :=
    teichmuller_zmodTwo_X_sq_add_X_add_one_props ⟨irreducible_zmodTwo_X_sq_add_X_add_one⟩
  change dirichletPoly (ZMod 2) (X ^ 2 + X + 1)
    (teichmullerMulChar (ZMod 2) (X ^ 2 + X + 1) ^ 1) = 1 - X
  rw [dirichletPoly_eq_one_sub_X_mul_artinLPoly monic_zmodTwo_X_sq_add_X_add_one hχ heven,
    artinLPoly_zmodTwo_X_sq_add_X_add_one, mul_one]

/-- Over $\mathbb{F}_2$ with $P = T^2 + T + 1$ and $i = 1$, $g(X, \omega_P) = 1 \in \Omega_P[X]$. -/
theorem gossCongruentOnePoly_zmodTwo_X_sq_add_X_add_one :
    let _ : Fact (Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
      ⟨irreducible_zmodTwo_X_sq_add_X_add_one⟩
    gossCongruentOnePoly (ZMod 2) (X ^ 2 + X + 1)
      (teichmullerMulChar (ZMod 2) (X ^ 2 + X + 1) ^ 1) = 1 := by
  classical
  let _ : Fact (Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
    ⟨irreducible_zmodTwo_X_sq_add_X_add_one⟩
  obtain ⟨hχ, _⟩ :=
    teichmuller_zmodTwo_X_sq_add_X_add_one_props ⟨irreducible_zmodTwo_X_sq_add_X_add_one⟩
  have hcard : (reciprocalRoots (ZMod 2) (X ^ 2 + X + 1)
      (teichmullerMulChar (ZMod 2) (X ^ 2 + X + 1) ^ 1)).card = 0 := by
    rw [card_reciprocalRoots monic_zmodTwo_X_sq_add_X_add_one hχ,
      artinLPoly_zmodTwo_X_sq_add_X_add_one, natDegree_one]
  change gossCongruentOnePoly (ZMod 2) (X ^ 2 + X + 1)
    (teichmullerMulChar (ZMod 2) (X ^ 2 + X + 1) ^ 1) = 1
  rw [gossCongruentOnePoly_def]
  have hempty : reciprocalRoots (ZMod 2) (X ^ 2 + X + 1)
      (teichmullerMulChar (ZMod 2) (X ^ 2 + X + 1) ^ 1) = 0 :=
    Multiset.card_eq_zero.mp hcard
  rw [hempty]
  simp

/-- Explicit Goss invariant witness over $\mathbb{F}_2$:
$\deg_X g(X, \omega_{T^2 + T + 1}^1) = 0$. -/
theorem natDegree_gossCongruentOnePoly_zmodTwo_X_sq_add_X_add_one :
    let _ : Fact (Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
      ⟨irreducible_zmodTwo_X_sq_add_X_add_one⟩
    (gossCongruentOnePoly (ZMod 2) (X ^ 2 + X + 1)
      (teichmullerMulChar (ZMod 2) (X ^ 2 + X + 1) ^ 1)).natDegree = 0 := by
  let _ : Fact (Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
    ⟨irreducible_zmodTwo_X_sq_add_X_add_one⟩
  change (gossCongruentOnePoly (ZMod 2) (X ^ 2 + X + 1)
    (teichmullerMulChar (ZMod 2) (X ^ 2 + X + 1) ^ 1)).natDegree = 0
  rw [gossCongruentOnePoly_zmodTwo_X_sq_add_X_add_one, natDegree_one]

/-- Goss's conjecture holds for $(F, P, i) = (\mathbb{F}_2, T^2 + T + 1, 1)$. -/
theorem gossConjectureFor_zmodTwo_X_sq_add_X_add_one :
    let _ : Fact (Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
      ⟨irreducible_zmodTwo_X_sq_add_X_add_one⟩
    GossConjectureFor (ZMod 2) (X ^ 2 + X + 1) 1 := by
  let _ : Fact (Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
    ⟨irreducible_zmodTwo_X_sq_add_X_add_one⟩
  change GossConjectureFor (ZMod 2) (X ^ 2 + X + 1) 1
  rw [gossConjectureFor_iff, natDegree_gossCongruentOnePoly_zmodTwo_X_sq_add_X_add_one]
  exact zero_le_one

end ZModTwoWitness

end PaperLib.Carlitz
