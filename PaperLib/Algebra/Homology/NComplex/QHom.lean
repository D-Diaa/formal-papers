module

public import PaperLib.Algebra.Homology.NComplex.Basic
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.Algebra.Homology.NComplex.SimplicialQBoundary

/-!
# Kapranov's $q$-Hom Complex and Bivariant Homology

Given a commutative ring `R`, a unit `q : Rˣ`, and two $N$-complexes
`K L : PaperLib.CategoryTheory.NComplex (ModuleCat R) N`, this module develops Kapranov's $q$-Hom
complex `qHomComplex K L q hq` with degree-$n$ component
$\underline{\mathrm{Hom}}(K, L)_n = \prod_{i \in \mathbb{Z}} \mathrm{Hom}_R(K_i, L_{i + n})$ and
differential $({}_q\partial_n f)_i = d^L_{i + n} \circ f_i - q^n f_{i - 1} \circ d^K_i$, proves
Kapranov's $q$-binomial expansion and ${}_q\partial^N = 0$ theorem, defines bivariant homology,
establishes Banerjee's graded $q$-commutator identity for degree-$m$ operators, and constructs the
adjoint action of $N$-complex endomorphisms as a Lie homomorphism into
$\mathrm{End}(\underline{\mathrm{Hom}}(K, K))$ and its lift to the universal enveloping algebra on
bivariant homology.

## Main definitions

- `PaperLib.CategoryTheory.NComplex.qHomObj`, `PaperLib.CategoryTheory.NComplex.qHomDiff`,
  `PaperLib.CategoryTheory.NComplex.qHomTerm`, `PaperLib.CategoryTheory.NComplex.qHomCoeff`:
  degree-$n$ graded Hom module, Kapranov's $q$-differential ${}_q\partial_n$, iterated composition
  terms, and $q$-binomial coefficients.
- `PaperLib.CategoryTheory.NComplex.qHomComplex`,
  `PaperLib.CategoryTheory.NComplex.qHomComplexOfPrimitiveRoot`,
  `PaperLib.CategoryTheory.NComplex.bivariantHomology`,
  `PaperLib.CategoryTheory.NComplex.qHomComplexNegOne`: construction of the $q$-Hom $N$-complex and
  bivariant homology $H_{\{-n\}}$.
- `PaperLib.CategoryTheory.NComplex.qGradedCommutator`,
  `PaperLib.CategoryTheory.NComplex.qHomAdj`, `PaperLib.CategoryTheory.NComplex.qCommDiffLeft`,
  `PaperLib.CategoryTheory.NComplex.qCommDiffRight`: graded $q$-commutator, graded adjoint operator
  $\underline{L}^m$, and graded $q$-commutators with the complex differentials.
- `PaperLib.CategoryTheory.NComplex.qHomAdjHom`, `PaperLib.CategoryTheory.NComplex.qHomAdjEnd`,
  `PaperLib.CategoryTheory.NComplex.qHomAdjEndLieHom`,
  `PaperLib.CategoryTheory.NComplex.bivariantHomologyAdjLieLift`,
  `PaperLib.CategoryTheory.NComplex.bivariantHomologyAdjUEALift`: degree-$0$ $N$-complex morphism
  induced by endomorphisms, Lie algebra homomorphism `End K →ₗ⁅R⁆ End (qHomComplex K K q hq)`, and
  induced universal enveloping algebra representation on `bivariantHomology K K q hq n`.

## Main results

- `PaperLib.CategoryTheory.NComplex.iterMap_qHomDiff_apply`,
  `PaperLib.CategoryTheory.NComplex.qBinom_eq_zero_of_isPrimitiveRoot`,
  `PaperLib.CategoryTheory.NComplex.iterMap_qHomDiff_eq_zero`: Kapranov's $q$-binomial expansion of
  $({}_q\partial)^m$, vanishing of Gaussian $q$-binomials at primitive $N$-th roots of unity, and
  ${}_q\partial^N = 0$.
- `PaperLib.CategoryTheory.NComplex.qHomDiff_qHomAdj_commutator`: Banerjee's graded $q$-commutator
  identity for $q^{2m} = 1$.
- `PaperLib.CategoryTheory.NComplex.bivariantHomologyAdjLieLift_ι`,
  `PaperLib.CategoryTheory.NComplex.bivariantHomologyAdjUEALift_ι`: evaluation of the Lie and
  universal enveloping algebra lifts on generators.

## References

- M. M. Kapranov, *On the $q$-analog of homological algebra*, `doi:10.48550/ARXIV.Q-ALG/9611005`.
- M. Dubois-Violette, *$d^N = 0$: Generalized Homology*, K-Theory **14** (1998), no. 4, 371–404,
  `doi:10.1023/a:1007786403736`.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  ISBN `0-521-43500-5`, `doi:10.1017/cbo9781139644136`.
- C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics **155**, Springer-Verlag, New York,
  1995, ISBN `0-387-94370-6`, `doi:10.1007/978-1-4612-0783-2`.

## Tags

homological algebra, N-complex, q-Hom complex, bivariant homology, graded q-commutator
-/

public section

open CategoryTheory

universe u v

namespace PaperLib.CategoryTheory.NComplex

section Helpers

variable {R : Type u} [CommRing R] {N : ℕ}

private lemma eqToHom_hom_refl {X : ModuleCat.{v} R} (x : X) :
    (eqToHom (rfl : X = X)).hom x = x := rfl

private lemma eqToHom_hom_trans {X Y Z : ModuleCat.{v} R} (h₁ : X = Y) (h₂ : Y = Z) (x : X) :
    (eqToHom h₂).hom ((eqToHom h₁).hom x) = (eqToHom (h₁.trans h₂)).hom x := by
  subst h₁ h₂; rfl

private lemma d_eqToHom_X (K : NComplex (ModuleCat.{v} R) N) {a b : ℤ} (h : a = b) (x : K.X a) :
    (K.d b).hom ((eqToHom (congrArg K.X h)).hom x) =
      (eqToHom (congrArg K.X (congrArg (· - 1) h))).hom ((K.d a).hom x) := by
  subst h; rfl

private lemma iterDiffTo_eqToHom_X (K : NComplex (ModuleCat.{v} R) N) (k : ℕ)
    {a b c : ℤ} (h₁ : a = b) (h₂ : b - (k : ℤ) = c) (x : K.X a) :
    (K.iterDiffTo k h₂).hom ((eqToHom (congrArg K.X h₁)).hom x) =
      (K.iterDiffTo k (h₁ ▸ h₂)).hom x := by
  subst h₁; rfl

private lemma eqToHom_X_iterDiffTo (K : NComplex (ModuleCat.{v} R) N) (k : ℕ)
    {a b c : ℤ} (h₁ : a - (k : ℤ) = b) (h₂ : b = c) (x : K.X a) :
    (eqToHom (congrArg K.X h₂)).hom ((K.iterDiffTo k h₁).hom x) =
      (K.iterDiffTo k (h₁.trans h₂)).hom x := by
  subst h₂; rfl

private lemma iterDiffTo_congr_step (K : NComplex (ModuleCat.{v} R) N) {k₁ k₂ : ℕ}
    (hk : k₁ = k₂) {i j : ℤ} (h₁ : i - (k₁ : ℤ) = j) (h₂ : i - (k₂ : ℤ) = j) :
    K.iterDiffTo k₁ h₁ = K.iterDiffTo k₂ h₂ := by
  subst hk; rfl

private lemma apply_family_eqToHom_X {K L : NComplex (ModuleCat.{v} R) N} {m : ℤ}
    (f : ∀ i : ℤ, K.X i →ₗ[R] L.X (i + m)) {a b : ℤ} (h : a = b) (x : K.X a) :
    f b ((eqToHom (congrArg K.X h)).hom x) =
      (eqToHom (congrArg L.X (congrArg (· + m) h))).hom (f a x) := by
  subst h; rfl

private lemma iterDiffTo_succ_apply (K : NComplex (ModuleCat.{v} R) N) (k : ℕ)
    {i j : ℤ} (h : i - ((k + 1 : ℕ) : ℤ) = j) (x : K.X i) :
    (K.iterDiffTo (k + 1) h).hom x =
      (K.iterDiffTo k (by push_cast at h ⊢; omega : (i - 1) - (k : ℤ) = j)).hom
        ((K.d i).hom x) := by
  rw [K.iterDiffTo_succ k h]; rfl

private lemma iterDiffTo_succ_right_apply (K : NComplex (ModuleCat.{v} R) N) (k : ℕ)
    {i j : ℤ} (h : i - ((k + 1 : ℕ) : ℤ) = j) (x : K.X i) :
    (K.iterDiffTo (k + 1) h).hom x =
      (eqToHom (congrArg K.X (by push_cast at h ⊢; omega : (i - k) - 1 = j))).hom
        ((K.d (i - k)).hom ((K.iterDiffTo k (rfl : i - (k : ℤ) = i - k)).hom x)) := by
  have h1 : K.iterDiffTo 1 (by push_cast at h ⊢; omega : (i - k) - ((1 : ℕ) : ℤ) = j) =
      K.d (i - k) ≫ eqToHom (congrArg K.X (by push_cast at h ⊢; omega : (i - k) - 1 = j)) := by
    rw [iterDiffTo_def, iterDiff_one, Category.assoc, eqToHom_trans]
  have hstep : K.iterDiffTo (k + 1) h =
      K.iterDiffTo k (rfl : i - (k : ℤ) = i - k) ≫
        K.d (i - k) ≫ eqToHom (congrArg K.X (by push_cast at h ⊢; omega : (i - k) - 1 = j)) := by
    rw [← h1, K.iterDiffTo_add k 1 rfl (by push_cast at h ⊢; omega)]
  rw [hstep]; rfl

end Helpers

section QHomDiff

variable {R : Type u} [CommRing R] {N : ℕ}

/-- The degree-$n$ graded Hom module
$\underline{\mathrm{Hom}}(K, L)_n = \prod_{i \in \mathbb{Z}} \mathrm{Hom}_R(K_i, L_{i + n})$
in `ModuleCat R` for two $N$-complexes `K` and `L`. -/
@[expose] def qHomObj (K L : NComplex (ModuleCat.{v} R) N) (n : ℤ) : ModuleCat.{v} R :=
  ModuleCat.of R (∀ i : ℤ, K.X i →ₗ[R] L.X (i + n))

/-- Explicit carrier unfolding of `PaperLib.CategoryTheory.NComplex.qHomObj`. -/
theorem qHomObj_def (K L : NComplex (ModuleCat.{v} R) N) (n : ℤ) :
    qHomObj K L n = ModuleCat.of R (∀ i : ℤ, K.X i →ₗ[R] L.X (i + n)) := rfl

/-- Extensionality for elements of `qHomObj K L n`. -/
@[ext]
theorem qHomObj_ext {K L : NComplex (ModuleCat.{v} R) N} {n : ℤ}
    {f g : qHomObj K L n} (h : ∀ (i : ℤ) (x : K.X i), f i x = g i x) : f = g :=
  funext fun i ↦ LinearMap.ext (h i)

/-- Kapranov's $q$-differential
${}_q\partial_n : \underline{\mathrm{Hom}}(K, L)_n \to \underline{\mathrm{Hom}}(K, L)_{n - 1}$,
defined in component $i \in \mathbb{Z}$ by
$({}_q\partial_n f)_i = d^L_{i + n} \circ f_i - q^n f_{i - 1} \circ d^K_i$. -/
@[expose] def qHomDiff (K L : NComplex (ModuleCat.{v} R) N) (q : Rˣ) (n : ℤ) :
    qHomObj K L n ⟶ qHomObj K L (n - 1) :=
  ModuleCat.ofHom
    { toFun := fun f i ↦
        (eqToHom (congrArg L.X (by omega : i + n - 1 = i + (n - 1)))).hom.comp
            ((L.d (i + n)).hom.comp (f i)) -
          ((q ^ n : Rˣ) : R) •
            ((eqToHom (congrArg L.X (by omega : i - 1 + n = i + (n - 1)))).hom.comp
              ((f (i - 1)).comp (K.d i).hom))
      map_add' := fun f g ↦ by
        funext i; ext x
        simp only [Pi.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          LinearMap.add_apply, map_add, smul_add]; abel
      map_smul' := fun r f ↦ by
        funext i; ext x
        simp only [Pi.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          RingHom.id_apply, map_smul, smul_sub, smul_comm r] }

/-- Explicit component formula for `PaperLib.CategoryTheory.NComplex.qHomDiff`. -/
theorem qHomDiff_def (K L : NComplex (ModuleCat.{v} R) N) (q : Rˣ) (n : ℤ)
    (f : qHomObj K L n) (i : ℤ) :
    (qHomDiff K L q n).hom f i =
      (eqToHom (congrArg L.X (by omega : i + n - 1 = i + (n - 1)))).hom.comp
          ((L.d (i + n)).hom.comp (f i)) -
        ((q ^ n : Rˣ) : R) •
          ((eqToHom (congrArg L.X (by omega : i - 1 + n = i + (n - 1)))).hom.comp
            ((f (i - 1)).comp (K.d i).hom)) := rfl

@[simp]
theorem qHomDiff_apply (K L : NComplex (ModuleCat.{v} R) N) (q : Rˣ) (n : ℤ)
    (f : qHomObj K L n) (i : ℤ) (x : K.X i) :
    (qHomDiff K L q n).hom f i x =
      (eqToHom (congrArg L.X (by omega : i + n - 1 = i + (n - 1)))).hom
          ((L.d (i + n)).hom (f i x)) -
        ((q ^ n : Rˣ) : R) •
          (eqToHom (congrArg L.X (by omega : i - 1 + n = i + (n - 1)))).hom
            (f (i - 1) ((K.d i).hom x)) := rfl

/-- Transport of an element of `qHomObj K L a` along an index equality `a = b` acts componentwise
by transport on `L.X`. -/
theorem eqToHom_qHomObj_apply (K L : NComplex (ModuleCat.{v} R) N) {a b : ℤ} (h : a = b)
    (f : qHomObj K L a) (i : ℤ) (x : K.X i) :
    (eqToHom (congrArg (qHomObj K L) h)).hom f i x =
      (eqToHom (congrArg L.X (congrArg (i + ·) h))).hom (f i x) := by
  subst h; rfl

/-- Iterated composition term
$d_L^{m - k} \circ f_{i - k} \circ d_K^k : K_i \to_R L_{i + (n - m)}$ appearing in the expansion
of $({}_q\partial)^m$. -/
@[expose] def qHomTerm {K L : NComplex (ModuleCat.{v} R) N} {n : ℤ} (f : qHomObj K L n)
    (m k : ℕ) (hk : k ≤ m) (i : ℤ) : K.X i →ₗ[R] L.X (i + (n - m)) :=
  (L.iterDiffTo (m - k) (i := (i - k) + n) (j := i + (n - m)) (by omega)).hom.comp
    ((f (i - k)).comp (K.iterDiffTo k (i := i) (j := i - k) rfl).hom)

/-- Explicit composition unfolding of `PaperLib.CategoryTheory.NComplex.qHomTerm`. -/
theorem qHomTerm_def {K L : NComplex (ModuleCat.{v} R) N} {n : ℤ} (f : qHomObj K L n)
    (m k : ℕ) (hk : k ≤ m) (i : ℤ) :
    qHomTerm f m k hk i =
      (L.iterDiffTo (m - k) (i := (i - k) + n) (j := i + (n - m)) (by omega)).hom.comp
        ((f (i - k)).comp (K.iterDiffTo k (i := i) (j := i - k) rfl).hom) := rfl

@[simp]
theorem qHomTerm_apply {K L : NComplex (ModuleCat.{v} R) N} {n : ℤ} (f : qHomObj K L n)
    (m k : ℕ) (hk : k ≤ m) (i : ℤ) (x : K.X i) :
    qHomTerm f m k hk i x =
      (L.iterDiffTo (m - k) (i := (i - k) + n) (j := i + (n - m)) (by omega)).hom
        (f (i - k) ((K.iterDiffTo k (i := i) (j := i - k) rfl).hom x)) := rfl

/-- Scalar coefficient
$(-1)^k q^{k (n - m) + \binom{k + 1}{2}} \binom{m}{k}_q$ in Kapranov's $q$-binomial expansion of
$({}_q\partial)^m$ on degree-$n$ graded maps. -/
@[expose] def qHomCoeff (q : Rˣ) (n : ℤ) (m k : ℕ) : R :=
  (-1 : R) ^ k * ((q ^ ((k : ℤ) * (n - m) + (((k + 1).choose 2 : ℕ) : ℤ)) : Rˣ) : R) *
    QAnalogue.qBinom (q : R) m k

/-- Explicit formula unfolding of `PaperLib.CategoryTheory.NComplex.qHomCoeff`. -/
theorem qHomCoeff_def (q : Rˣ) (n : ℤ) (m k : ℕ) :
    qHomCoeff q n m k =
      (-1 : R) ^ k * ((q ^ ((k : ℤ) * (n - m) + (((k + 1).choose 2 : ℕ) : ℤ)) : Rˣ) : R) *
        QAnalogue.qBinom (q : R) m k := rfl

@[simp]
theorem qHomCoeff_zero_right (q : Rˣ) (n : ℤ) (m : ℕ) : qHomCoeff q n m 0 = 1 := by
  simp [qHomCoeff_def]

@[simp]
theorem qHomCoeff_self (q : Rˣ) (n : ℤ) (m : ℕ) :
    qHomCoeff q n m m =
      (-1 : R) ^ m * ((q ^ ((m : ℤ) * (n - m) + (((m + 1).choose 2 : ℕ) : ℤ)) : Rˣ) : R) := by
  simp [qHomCoeff_def]

private lemma choose_two_succ (k : ℕ) : (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma qHomCoeff_recurrence (q : Rˣ) (n : ℤ) (m k : ℕ) (hkm : k ≤ m) :
    qHomCoeff q n (m + 1) (k + 1) =
      qHomCoeff q (n - 1) m (k + 1) - ((q ^ n : Rˣ) : R) * qHomCoeff q (n - 1) m k := by
  have h1 :
      ((q ^ (((k + 1 : ℕ) : ℤ) * (n - ((m + 1 : ℕ) : ℤ)) +
          (((k + 2).choose 2 : ℕ) : ℤ)) : Rˣ) : R) =
        ((q ^ (((k + 1 : ℕ) : ℤ) * ((n - 1) - (m : ℤ)) +
          (((k + 2).choose 2 : ℕ) : ℤ)) : Rˣ) : R) := by
    congr 2; push_cast; ring
  have h2 :
      ((q ^ (((k + 1 : ℕ) : ℤ) * (n - ((m + 1 : ℕ) : ℤ)) +
          (((k + 2).choose 2 : ℕ) : ℤ)) : Rˣ) : R) * ((q : R) ^ (m - k)) =
        ((q ^ n : Rˣ) : R) *
          ((q ^ ((k : ℤ) * ((n - 1) - (m : ℤ)) + (((k + 1).choose 2 : ℕ) : ℤ)) : Rˣ) : R) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← Units.val_mul,
      ← zpow_add, ← zpow_add]
    congr 2; rw [choose_two_succ, Nat.cast_sub hkm]; push_cast; ring
  have hneg : (-1 : R) ^ (k + 1) = -((-1 : R) ^ k) := by rw [pow_succ]; ring
  simp only [qHomCoeff_def, QAnalogue.qBinom_succ_succ']
  rw [mul_add, h1]
  calc
    (-1 : R) ^ (k + 1) * _ * QAnalogue.qBinom (q : R) m (k + 1) +
      (-1 : R) ^ (k + 1) * _ * ((q : R) ^ (m - k) * QAnalogue.qBinom (q : R) m k)
      = (-1 : R) ^ (k + 1) *
          ((q ^ (((k + 1 : ℕ) : ℤ) * ((n - 1) - (m : ℤ)) +
            (((k + 2).choose 2 : ℕ) : ℤ)) : Rˣ) : R) * QAnalogue.qBinom (q : R) m (k + 1) +
        (-1 : R) ^ (k + 1) *
          (((q ^ (((k + 1 : ℕ) : ℤ) * (n - ((m + 1 : ℕ) : ℤ)) +
            (((k + 2).choose 2 : ℕ) : ℤ)) : Rˣ) : R) * (q : R) ^ (m - k)) *
          QAnalogue.qBinom (q : R) m k := by rw [h1]; ring
    _ = _ := by rw [h2, hneg]; ring

private lemma qHomCoeff_succ_self (q : Rˣ) (n : ℤ) (m : ℕ) :
    qHomCoeff q n (m + 1) (m + 1) = -((q ^ n : Rˣ) : R) * qHomCoeff q (n - 1) m m := by
  have h := qHomCoeff_recurrence q n m m (le_refl m)
  have hzero : qHomCoeff q (n - 1) m (m + 1) = 0 := by simp [qHomCoeff_def]
  rw [hzero, zero_sub] at h; simpa using h

private lemma qHomTerm_left_step {K L : NComplex (ModuleCat.{v} R) N} {n : ℤ}
    (f : qHomObj K L n) (m k : ℕ) (hk : k ≤ m) (i : ℤ) (x : K.X i) :
    (eqToHom (congrArg L.X (by push_cast; omega :
        i + ((n - 1) - (m : ℤ)) = i + (n - ((m + 1 : ℕ) : ℤ))))).hom
      ((L.iterDiffTo (m - k) (i := (i - k) + (n - 1)) (j := i + ((n - 1) - m)) (by omega)).hom
        ((eqToHom (congrArg L.X (by omega : (i - k) + n - 1 = (i - k) + (n - 1)))).hom
          ((L.d ((i - k) + n)).hom
            (f (i - k) ((K.iterDiffTo k (i := i) (j := i - k) rfl).hom x))))) =
      qHomTerm f (m + 1) k (Nat.le_succ_of_le hk) i x := by
  rw [iterDiffTo_eqToHom_X L (m - k) (by omega : (i - k) + n - 1 = (i - k) + (n - 1)),
    eqToHom_X_iterDiffTo L (m - k) _ (by push_cast; omega :
      i + ((n - 1) - (m : ℤ)) = i + (n - ((m + 1 : ℕ) : ℤ))), qHomTerm_apply,
    ← iterDiffTo_succ_apply L (m - k)
      (by omega : ((i - k) + n) - (((m - k + 1 : ℕ) : ℤ)) = i + (n - ((m + 1 : ℕ) : ℤ))),
    iterDiffTo_congr_step L (by omega : m - k + 1 = m + 1 - k)]

private lemma qHomTerm_right_step {K L : NComplex (ModuleCat.{v} R) N} {n : ℤ}
    (f : qHomObj K L n) (m k : ℕ) (hk : k ≤ m) (i : ℤ) (x : K.X i) :
    (eqToHom (congrArg L.X (by push_cast; omega :
        i + ((n - 1) - (m : ℤ)) = i + (n - ((m + 1 : ℕ) : ℤ))))).hom
      ((L.iterDiffTo (m - k) (i := (i - k) + (n - 1)) (j := i + ((n - 1) - m)) (by omega)).hom
        ((eqToHom (congrArg L.X (by omega : (i - k) - 1 + n = (i - k) + (n - 1)))).hom
          (f ((i - k) - 1)
            ((K.d (i - k)).hom ((K.iterDiffTo k (i := i) (j := i - k) rfl).hom x))))) =
      qHomTerm f (m + 1) (k + 1) (Nat.succ_le_succ hk) i x := by
  rw [iterDiffTo_eqToHom_X L (m - k) (by omega : (i - k) - 1 + n = (i - k) + (n - 1)),
    eqToHom_X_iterDiffTo L (m - k) _ (by push_cast; omega :
      i + ((n - 1) - (m : ℤ)) = i + (n - ((m + 1 : ℕ) : ℤ))), qHomTerm_apply,
    iterDiffTo_succ_right_apply K k (i := i) (j := i - ((k + 1 : ℕ) : ℤ)) rfl x,
    apply_family_eqToHom_X f (by push_cast; omega : (i - k) - 1 = i - ((k + 1 : ℕ) : ℤ)),
    iterDiffTo_eqToHom_X L (m + 1 - (k + 1)) (by push_cast; omega :
      (i - k) - 1 + n = (i - ((k + 1 : ℕ) : ℤ)) + n),
    iterDiffTo_congr_step L (by omega : m - k = m + 1 - (k + 1))]

/-- Kapranov's $q$-binomial expansion of the $m$-fold iterated $q$-differential
$({}_q\partial)^m$ on $\underline{\mathrm{Hom}}(K, L)_n$:
$$( ({}_q\partial)^m f )_i = \sum_{k = 0}^m (-1)^k q^{k(n - m) + \binom{k + 1}{2}} \binom{m}{k}_q
  (d_L^{m - k} \circ f_{i - k} \circ d_K^k).$$ -/
theorem iterMap_qHomDiff_apply (K L : NComplex (ModuleCat.{v} R) N) (q : Rˣ)
    (m : ℕ) (n : ℤ) (f : qHomObj K L n) (i : ℤ) (x : K.X i) :
    (iterMap (qHomObj K L) (qHomDiff K L q) m n).hom f i x =
      ∑ k ∈ Finset.range (m + 1),
        if hk : k ≤ m then qHomCoeff q n m k • qHomTerm f m k hk i x else 0 := by
  induction m generalizing n f with
  | zero =>
    rw [iterMap_zero, eqToHom_qHomObj_apply K L (by simp : n = n - (0 : ℕ)), Finset.sum_range_one]
    simp only [le_refl, ↓reduceDIte, qHomCoeff_zero_right, one_smul, qHomTerm_apply, Nat.sub_zero]
    have hK0 : (K.iterDiffTo 0 (rfl : i - ((0 : ℕ) : ℤ) = i - (0 : ℕ))).hom x =
        (eqToHom (congrArg K.X (by simp : i = i - (0 : ℕ)))).hom x := by
      rw [iterDiffTo_def, iterDiff_zero, eqToHom_trans]
    have hL0 : ∀ y : L.X ((i - (0 : ℕ)) + n),
        (L.iterDiffTo 0 (by simp : (i - (0 : ℕ)) + n - (0 : ℕ) = i + (n - (0 : ℕ)))).hom y =
          (eqToHom (congrArg L.X (by simp : (i - (0 : ℕ)) + n = i + (n - (0 : ℕ))))).hom y := by
      intro y; rw [iterDiffTo_def, iterDiff_zero, eqToHom_trans]
    rw [hK0, hL0, apply_family_eqToHom_X f (by simp : i = i - (0 : ℕ)), eqToHom_hom_trans]
  | succ m ih =>
    rw [iterMap_succ]
    change (eqToHom (congrArg (qHomObj K L)
        (by push_cast; omega : (n - 1) - (m : ℤ) = n - ((m + 1 : ℕ) : ℤ)))).hom
      ((iterMap (qHomObj K L) (qHomDiff K L q) m (n - 1)).hom
        ((qHomDiff K L q n).hom f)) i x = _
    rw [eqToHom_qHomObj_apply K L (by push_cast; omega : (n - 1) - (m : ℤ) = n - ((m + 1 : ℕ) : ℤ)),
      ih (n - 1) ((qHomDiff K L q n).hom f), map_sum]
    have hsplit : ∀ k ∈ Finset.range (m + 1),
        (eqToHom (congrArg L.X (by push_cast; omega :
            i + ((n - 1) - (m : ℤ)) = i + (n - ((m + 1 : ℕ) : ℤ))))).hom
          (if hk : k ≤ m then
            qHomCoeff q (n - 1) m k • qHomTerm ((qHomDiff K L q n).hom f) m k hk i x
          else 0) =
        (if hk : k ≤ m + 1 then qHomCoeff q (n - 1) m k • qHomTerm f (m + 1) k hk i x else 0) -
        (if hk : k + 1 ≤ m + 1 then
          (((q ^ n : Rˣ) : R) * qHomCoeff q (n - 1) m k) • qHomTerm f (m + 1) (k + 1) hk i x
        else 0) := by
      intro k hkmem
      have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hkmem)
      simp only [hkm, Nat.le_succ_of_le hkm, Nat.succ_le_succ hkm, ↓reduceDIte, map_smul,
        qHomTerm_apply, qHomDiff_apply, map_sub, smul_sub, smul_smul]
      rw [mul_comm (qHomCoeff q (n - 1) m k)]
      congr 1
      · congr 1; exact qHomTerm_left_step f m k hkm i x
      · congr 1; exact qHomTerm_right_step f m k hkm i x
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib,
      Finset.sum_range_succ' (f := fun k ↦ if hk : k ≤ m + 1 then
        qHomCoeff q (n - 1) m k • qHomTerm f (m + 1) k hk i x else 0),
      Finset.sum_range_succ (f := fun k ↦ if hk : k + 1 ≤ m + 1 then
        (((q ^ n : Rˣ) : R) * qHomCoeff q (n - 1) m k) • qHomTerm f (m + 1) (k + 1) hk i x else 0),
      Finset.sum_range_succ (f := fun k ↦ if hk : k ≤ m + 1 then
        qHomCoeff q n (m + 1) k • qHomTerm f (m + 1) k hk i x else 0),
      Finset.sum_range_succ' (f := fun k ↦ if hk : k ≤ m + 1 then
        qHomCoeff q n (m + 1) k • qHomTerm f (m + 1) k hk i x else 0)]
    have hmid :
        (∑ k ∈ Finset.range m, if hk : k + 1 ≤ m + 1 then
          qHomCoeff q (n - 1) m (k + 1) • qHomTerm f (m + 1) (k + 1) hk i x else 0) -
        (∑ k ∈ Finset.range m, if hk : k + 1 ≤ m + 1 then
          (((q ^ n : Rˣ) : R) * qHomCoeff q (n - 1) m k) •
            qHomTerm f (m + 1) (k + 1) hk i x else 0) =
        ∑ k ∈ Finset.range m, if hk : k + 1 ≤ m + 1 then
          qHomCoeff q n (m + 1) (k + 1) • qHomTerm f (m + 1) (k + 1) hk i x else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.le_of_lt (Finset.mem_range.mp hk)
      simp only [Nat.succ_le_succ hkm, ↓reduceDIte]
      rw [← sub_smul, ← qHomCoeff_recurrence q n m k hkm]
    simp only [Nat.zero_le, le_refl, ↓reduceDIte, qHomCoeff_zero_right, qHomCoeff_succ_self,
      neg_mul, neg_smul]
    rw [← hmid]; abel

end QHomDiff

section PrimitiveRootQBinom

variable {R : Type u} [CommRing R]

/-- At a primitive $N$-th root of unity $q$ in a commutative ring $R$, every proper $q$-integer
$[j]_q$ with $0 < j < N$ is nonzero. -/
theorem qInt_ne_zero_of_isPrimitiveRoot {q : R} {N j : ℕ}
    (hq : IsPrimitiveRoot q N) (hj0 : 0 < j) (hjN : j < N) : QAnalogue.qInt q j ≠ 0 := by
  intro hzero
  have hpow : q ^ j - 1 = 0 := by rw [← QAnalogue.qInt_mul_sub_one, hzero, zero_mul]
  exact hq.pow_ne_one_of_pos_of_lt hj0.ne' hjN (sub_eq_zero.mp hpow)

/-- At a primitive $N$-th root of unity $q$ in an integral domain $R$, every proper $q$-factorial
$[k]_q!$ with $k < N$ is nonzero. -/
theorem qFactorial_ne_zero_of_isPrimitiveRoot [IsDomain R] {q : R} {N k : ℕ}
    (hq : IsPrimitiveRoot q N) (hkN : k < N) : QAnalogue.qFactorial q k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [QAnalogue.qFactorial_succ]
    exact mul_ne_zero (ih (Nat.lt_of_succ_lt hkN))
      (qInt_ne_zero_of_isPrimitiveRoot hq (Nat.succ_pos k) hkN)

/-- At a primitive $N$-th root of unity $q$ in an integral domain $R$ with $N \ge 2$, every
intermediate Gaussian $q$-binomial coefficient $\binom{N}{k}_q$ ($0 < k < N$) vanishes. -/
theorem qBinom_eq_zero_of_isPrimitiveRoot [IsDomain R] {q : R} {N k : ℕ}
    (hq : IsPrimitiveRoot q N) (hN : 2 ≤ N) (hk0 : 0 < k) (hkN : k < N) :
    QAnalogue.qBinom q N k = 0 := by
  have hfac : QAnalogue.qBinom q N k *
      (QAnalogue.qFactorial q k * QAnalogue.qFactorial q (N - k)) = 0 := by
    rw [QAnalogue.qBinom_mul_qFactorial q (Nat.le_of_lt hkN)]
    exact CategoryTheory.NComplex.qFactorial_eq_zero_of_isPrimitiveRoot hN hq
  have hne : QAnalogue.qFactorial q k * QAnalogue.qFactorial q (N - k) ≠ 0 :=
    mul_ne_zero (qFactorial_ne_zero_of_isPrimitiveRoot hq hkN)
      (qFactorial_ne_zero_of_isPrimitiveRoot hq (by omega))
  exact (mul_eq_zero.mp hfac).resolve_right hne

end PrimitiveRootQBinom

section QHomComplex

variable {R : Type u} [CommRing R] {N : ℕ}

/-- Whenever $\binom{N}{k}_q = 0$ for all $0 < k < N$, the $N$-fold iterate of ${}_q\partial$ on
$\underline{\mathrm{Hom}}(K, L)$ vanishes in every degree $n$. -/
theorem iterMap_qHomDiff_eq_zero (K L : NComplex (ModuleCat.{v} R) N) (q : Rˣ)
    (hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0) (n : ℤ) :
    iterMap (qHomObj K L) (qHomDiff K L q) N n = 0 := by
  apply ModuleCat.hom_ext
  ext f i x
  rw [iterMap_qHomDiff_apply]
  change (∑ k ∈ Finset.range (N + 1), _) = 0
  refine Finset.sum_eq_zero fun k hkmem ↦ ?_
  have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hkmem)
  simp only [hkN, ↓reduceDIte]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [qHomTerm_apply]
  · rcases eq_or_lt_of_le hkN with rfl | hklt
    · simp [qHomTerm_apply]
    · simp [qHomCoeff_def, hq k (Nat.pos_of_ne_zero hk0) hklt]

/-- Kapranov's $q$-Hom $N$-complex $(\underline{\mathrm{Hom}}(K, L), {}_q\partial)$ of two
$N$-complexes `K` and `L` over a commutative ring `R`, given a unit `q : Rˣ` whose intermediate
Gaussian $q$-binomial coefficients $\binom{N}{k}_q$ ($0 < k < N$) vanish. -/
@[expose] def qHomComplex (K L : NComplex (ModuleCat.{v} R) N) (q : Rˣ)
    (hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0) :
    NComplex (ModuleCat.{v} R) N where
  X := qHomObj K L
  d := qHomDiff K L q
  d_iter_eq_zero := iterMap_qHomDiff_eq_zero K L q hq

@[simp]
theorem qHomComplex_X (K L : NComplex (ModuleCat.{v} R) N) (q : Rˣ)
    (hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0) (n : ℤ) :
    (qHomComplex K L q hq).X n = qHomObj K L n := rfl

@[simp]
theorem qHomComplex_d (K L : NComplex (ModuleCat.{v} R) N) (q : Rˣ)
    (hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0) (n : ℤ) :
    (qHomComplex K L q hq).d n = qHomDiff K L q n := rfl

/-- Convenience constructor for Kapranov's $q$-Hom $N$-complex when `q` is a primitive $N$-th root
of unity in an integral domain `R` with $N \ge 2$. -/
@[expose] noncomputable def qHomComplexOfPrimitiveRoot [IsDomain R]
    (K L : NComplex (ModuleCat.{v} R) N)
    {q : R} (hq : IsPrimitiveRoot q N) (hN : 2 ≤ N) : NComplex (ModuleCat.{v} R) N :=
  qHomComplex K L (hq.isUnit (by omega)).unit fun k hk0 hkN ↦ by
    simpa using qBinom_eq_zero_of_isPrimitiveRoot hq hN hk0 hkN

@[simp]
theorem qHomComplexOfPrimitiveRoot_X [IsDomain R] (K L : NComplex (ModuleCat.{v} R) N)
    {q : R} (hq : IsPrimitiveRoot q N) (hN : 2 ≤ N) (n : ℤ) :
    (qHomComplexOfPrimitiveRoot K L hq hN).X n = qHomObj K L n := rfl

@[simp]
theorem qHomComplexOfPrimitiveRoot_d [IsDomain R] (K L : NComplex (ModuleCat.{v} R) N)
    {q : R} (hq : IsPrimitiveRoot q N) (hN : 2 ≤ N) (n : ℤ) :
    (qHomComplexOfPrimitiveRoot K L hq hN).d n =
      qHomDiff K L (hq.isUnit (by omega)).unit n := rfl

/-- Bivariant cohomology $H^n_q(K, L) := H_{\{-n\}}(\underline{\mathrm{Hom}}(K, L), {}_q\partial)$
of two $N$-complexes `K` and `L`. -/
@[expose] noncomputable def bivariantHomology (K L : NComplex (ModuleCat.{v} R) N) (q : Rˣ)
    (hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0) (n : ℤ) :
    ModuleCat.{v} R :=
  (qHomComplex K L q hq).totalHomology (-n)

/-- Explicit unfolding of `PaperLib.CategoryTheory.NComplex.bivariantHomology` as total homology in
degree
`-n`. -/
theorem bivariantHomology_def (K L : NComplex (ModuleCat.{v} R) N) (q : Rˣ)
    (hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0) (n : ℤ) :
    bivariantHomology K L q hq n = (qHomComplex K L q hq).totalHomology (-n) := rfl

end QHomComplex

section GradedAdjointAndCommutator

variable {R : Type u} [CommRing R] {N : ℕ}

/-- The graded $q$-commutator $[f, g]_q = f \circ g - q^{m n} g \circ f$ of a degree-$m$ family
`f` and a degree-$n$ family `g` of endomorphisms on an $N$-complex `K`. -/
@[expose] def qGradedCommutator {K : NComplex (ModuleCat.{v} R) N} (q : Rˣ) (m n : ℤ)
    (f : ∀ i : ℤ, K.X i →ₗ[R] K.X (i + m)) (g : ∀ i : ℤ, K.X i →ₗ[R] K.X (i + n)) (i : ℤ) :
    K.X i →ₗ[R] K.X (i + (m + n)) :=
  (eqToHom (congrArg K.X (by omega : i + n + m = i + (m + n)))).hom.comp
      ((f (i + n)).comp (g i)) -
    ((q ^ (m * n) : Rˣ) : R) •
      ((eqToHom (congrArg K.X (by omega : i + m + n = i + (m + n)))).hom.comp
        ((g (i + m)).comp (f i)))

/-- Explicit unfolding of `PaperLib.CategoryTheory.NComplex.qGradedCommutator`. -/
theorem qGradedCommutator_def {K : NComplex (ModuleCat.{v} R) N} (q : Rˣ) (m n : ℤ)
    (f : ∀ i : ℤ, K.X i →ₗ[R] K.X (i + m)) (g : ∀ i : ℤ, K.X i →ₗ[R] K.X (i + n)) (i : ℤ) :
    qGradedCommutator q m n f g i =
      (eqToHom (congrArg K.X (by omega : i + n + m = i + (m + n)))).hom.comp
          ((f (i + n)).comp (g i)) -
        ((q ^ (m * n) : Rˣ) : R) •
          ((eqToHom (congrArg K.X (by omega : i + m + n = i + (m + n)))).hom.comp
            ((g (i + m)).comp (f i))) := rfl

@[simp]
theorem qGradedCommutator_apply {K : NComplex (ModuleCat.{v} R) N} (q : Rˣ) (m n : ℤ)
    (f : ∀ i : ℤ, K.X i →ₗ[R] K.X (i + m)) (g : ∀ i : ℤ, K.X i →ₗ[R] K.X (i + n))
    (i : ℤ) (x : K.X i) :
    qGradedCommutator q m n f g i x =
      (eqToHom (congrArg K.X (by omega : i + n + m = i + (m + n)))).hom (f (i + n) (g i x)) -
        ((q ^ (m * n) : Rˣ) : R) •
          (eqToHom (congrArg K.X (by omega : i + m + n = i + (m + n)))).hom
            (g (i + m) (f i x)) := rfl

/-- The degree-$m$ graded adjoint operator
$\underline{L}^m : \underline{\mathrm{Hom}}(K, L)_n \to_R \underline{\mathrm{Hom}}(K, L)_{n + m}$
associated to degree-$m$ map families `L_K` on `K` and `L_L` on `L`, given in component $i$ by
$\underline{L}^m(f)_i = L^L_{i + n} \circ f_i - q^{m n} f_{i + m} \circ L^K_i$. -/
@[expose] def qHomAdj {K L : NComplex (ModuleCat.{v} R) N} (q : Rˣ) (m : ℤ)
    (L_K : ∀ i : ℤ, K.X i →ₗ[R] K.X (i + m))
    (L_L : ∀ i : ℤ, L.X i →ₗ[R] L.X (i + m)) (n : ℤ) :
    qHomObj K L n →ₗ[R] qHomObj K L (n + m) :=
  (ModuleCat.ofHom (X := ModuleCat.of R (∀ i : ℤ, K.X i →ₗ[R] L.X (i + n)))
    (Y := ModuleCat.of R (∀ i : ℤ, K.X i →ₗ[R] L.X (i + (n + m))))
    { toFun := fun f i ↦
        (eqToHom (congrArg L.X (by omega : i + n + m = i + (n + m)))).hom.comp
            ((L_L (i + n)).comp (f i)) -
          ((q ^ (m * n) : Rˣ) : R) •
            ((eqToHom (congrArg L.X (by omega : i + m + n = i + (n + m)))).hom.comp
              ((f (i + m)).comp (L_K i)))
      map_add' := fun f g ↦ by
        funext i; ext x
        simp only [Pi.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          LinearMap.add_apply, map_add, smul_add]; abel
      map_smul' := fun r f ↦ by
        funext i; ext x
        simp only [Pi.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          RingHom.id_apply, map_smul, smul_sub, smul_comm r] }).hom

/-- Explicit component formula for `PaperLib.CategoryTheory.NComplex.qHomAdj`. -/
theorem qHomAdj_def {K L : NComplex (ModuleCat.{v} R) N} (q : Rˣ) (m : ℤ)
    (L_K : ∀ i : ℤ, K.X i →ₗ[R] K.X (i + m)) (L_L : ∀ i : ℤ, L.X i →ₗ[R] L.X (i + m))
    (n : ℤ) (f : qHomObj K L n) (i : ℤ) :
    qHomAdj q m L_K L_L n f i =
      (eqToHom (congrArg L.X (by omega : i + n + m = i + (n + m)))).hom.comp
          ((L_L (i + n)).comp (f i)) -
        ((q ^ (m * n) : Rˣ) : R) •
          ((eqToHom (congrArg L.X (by omega : i + m + n = i + (n + m)))).hom.comp
            ((f (i + m)).comp (L_K i))) := rfl

@[simp]
theorem qHomAdj_apply {K L : NComplex (ModuleCat.{v} R) N} (q : Rˣ) (m : ℤ)
    (L_K : ∀ i : ℤ, K.X i →ₗ[R] K.X (i + m)) (L_L : ∀ i : ℤ, L.X i →ₗ[R] L.X (i + m))
    (n : ℤ) (f : qHomObj K L n) (i : ℤ) (x : K.X i) :
    qHomAdj q m L_K L_L n f i x =
      (eqToHom (congrArg L.X (by omega : i + n + m = i + (n + m)))).hom (L_L (i + n) (f i x)) -
        ((q ^ (m * n) : Rˣ) : R) •
          (eqToHom (congrArg L.X (by omega : i + m + n = i + (n + m)))).hom
            (f (i + m) (L_K i x)) := rfl

/-- The left graded $q$-commutator $[d^L, L_L]_j = d^L_{j + m} \circ L_{L, j} -
q^{-m} L_{L, j - 1} \circ d^L_j$ of a degree-$(-1)$ differential $d^L$ with a degree-$m$ family
$L_L$. -/
@[expose] def qCommDiffLeft {L : NComplex (ModuleCat.{v} R) N} (q : Rˣ) (m : ℤ)
    (L_L : ∀ i : ℤ, L.X i →ₗ[R] L.X (i + m)) (j : ℤ) : L.X j →ₗ[R] L.X (j + (m - 1)) :=
  (eqToHom (congrArg L.X (by omega : j + m - 1 = j + (m - 1)))).hom.comp
      ((L.d (j + m)).hom.comp (L_L j)) -
    ((q ^ (-m) : Rˣ) : R) •
      ((eqToHom (congrArg L.X (by omega : j - 1 + m = j + (m - 1)))).hom.comp
        ((L_L (j - 1)).comp (L.d j).hom))

/-- Explicit unfolding of `PaperLib.CategoryTheory.NComplex.qCommDiffLeft`. -/
theorem qCommDiffLeft_def {L : NComplex (ModuleCat.{v} R) N} (q : Rˣ) (m : ℤ)
    (L_L : ∀ i : ℤ, L.X i →ₗ[R] L.X (i + m)) (j : ℤ) :
    qCommDiffLeft q m L_L j =
      (eqToHom (congrArg L.X (by omega : j + m - 1 = j + (m - 1)))).hom.comp
          ((L.d (j + m)).hom.comp (L_L j)) -
        ((q ^ (-m) : Rˣ) : R) •
          ((eqToHom (congrArg L.X (by omega : j - 1 + m = j + (m - 1)))).hom.comp
            ((L_L (j - 1)).comp (L.d j).hom)) := rfl

@[simp]
theorem qCommDiffLeft_apply {L : NComplex (ModuleCat.{v} R) N} (q : Rˣ) (m : ℤ)
    (L_L : ∀ i : ℤ, L.X i →ₗ[R] L.X (i + m)) (j : ℤ) (y : L.X j) :
    qCommDiffLeft q m L_L j y =
      (eqToHom (congrArg L.X (by omega : j + m - 1 = j + (m - 1)))).hom
          ((L.d (j + m)).hom (L_L j y)) -
        ((q ^ (-m) : Rˣ) : R) •
          (eqToHom (congrArg L.X (by omega : j - 1 + m = j + (m - 1)))).hom
            (L_L (j - 1) ((L.d j).hom y)) := rfl

/-- The right graded $q$-commutator $[L_K, d^K]_i = L_{K, i - 1} \circ d^K_i -
q^{-m} d^K_{i + m} \circ L_{K, i}$ of a degree-$m$ family $L_K$ with the degree-$(-1)$
differential $d^K$. -/
@[expose] def qCommDiffRight {K : NComplex (ModuleCat.{v} R) N} (q : Rˣ) (m : ℤ)
    (L_K : ∀ i : ℤ, K.X i →ₗ[R] K.X (i + m)) (i : ℤ) : K.X i →ₗ[R] K.X (i + (m - 1)) :=
  (eqToHom (congrArg K.X (by omega : i - 1 + m = i + (m - 1)))).hom.comp
      ((L_K (i - 1)).comp (K.d i).hom) -
    ((q ^ (-m) : Rˣ) : R) •
      ((eqToHom (congrArg K.X (by omega : i + m - 1 = i + (m - 1)))).hom.comp
        ((K.d (i + m)).hom.comp (L_K i)))

/-- Explicit unfolding of `PaperLib.CategoryTheory.NComplex.qCommDiffRight`. -/
theorem qCommDiffRight_def {K : NComplex (ModuleCat.{v} R) N} (q : Rˣ) (m : ℤ)
    (L_K : ∀ i : ℤ, K.X i →ₗ[R] K.X (i + m)) (i : ℤ) :
    qCommDiffRight q m L_K i =
      (eqToHom (congrArg K.X (by omega : i - 1 + m = i + (m - 1)))).hom.comp
          ((L_K (i - 1)).comp (K.d i).hom) -
        ((q ^ (-m) : Rˣ) : R) •
          ((eqToHom (congrArg K.X (by omega : i + m - 1 = i + (m - 1)))).hom.comp
            ((K.d (i + m)).hom.comp (L_K i))) := rfl

@[simp]
theorem qCommDiffRight_apply {K : NComplex (ModuleCat.{v} R) N} (q : Rˣ) (m : ℤ)
    (L_K : ∀ i : ℤ, K.X i →ₗ[R] K.X (i + m)) (i : ℤ) (x : K.X i) :
    qCommDiffRight q m L_K i x =
      (eqToHom (congrArg K.X (by omega : i - 1 + m = i + (m - 1)))).hom
          (L_K (i - 1) ((K.d i).hom x)) -
        ((q ^ (-m) : Rˣ) : R) •
          (eqToHom (congrArg K.X (by omega : i + m - 1 = i + (m - 1)))).hom
            ((K.d (i + m)).hom (L_K i x)) := rfl

/-- Explicit 4-term expansion of $(({}_q\partial \circ \underline{L}^m)(f))_i(x)$. -/
theorem qHomDiff_qHomAdj_apply {K L : NComplex (ModuleCat.{v} R) N} (q : Rˣ) (m : ℤ)
    (L_K : ∀ i : ℤ, K.X i →ₗ[R] K.X (i + m)) (L_L : ∀ i : ℤ, L.X i →ₗ[R] L.X (i + m))
    (n : ℤ) (f : qHomObj K L n) (i : ℤ) (x : K.X i) :
    (qHomDiff K L q (n + m)).hom (qHomAdj q m L_K L_L n f) i x =
      (eqToHom (congrArg L.X (by omega : i + n + m - 1 = i + (n + m - 1)))).hom
          ((L.d (i + n + m)).hom (L_L (i + n) (f i x))) -
        ((q ^ (m * n) : Rˣ) : R) •
          (eqToHom (congrArg L.X (by omega : i + m + n - 1 = i + (n + m - 1)))).hom
            ((L.d (i + m + n)).hom (f (i + m) (L_K i x))) -
        ((q ^ (m + n) : Rˣ) : R) •
          (eqToHom (congrArg L.X (by omega : i - 1 + n + m = i + (n + m - 1)))).hom
            (L_L (i - 1 + n) (f (i - 1) ((K.d i).hom x))) +
        ((q ^ (m * n + m + n) : Rˣ) : R) •
          (eqToHom (congrArg L.X (by omega : i - 1 + m + n = i + (n + m - 1)))).hom
            (f (i - 1 + m) (L_K (i - 1) ((K.d i).hom x))) := by
  simp only [qHomDiff_apply, qHomAdj_apply, map_sub, map_smul, smul_sub, smul_smul]
  rw [d_eqToHom_X L (by omega : i + n + m = i + (n + m)),
    d_eqToHom_X L (by omega : i + m + n = i + (n + m))]
  simp only [eqToHom_hom_trans]
  have h1 : ((q ^ (n + m) : Rˣ) : R) = ((q ^ (m + n) : Rˣ) : R) := by congr 2; ring
  have h2 : ((q ^ (m + n) : Rˣ) : R) * ((q ^ (m * n) : Rˣ) : R) =
      ((q ^ (m * n + m + n) : Rˣ) : R) := by rw [← Units.val_mul, ← zpow_add]; congr 2; ring
  rw [h1, h2]; abel

/-- Explicit 4-term expansion of $((\underline{L}^m \circ {}_q\partial)(f))_i(x)$ transported to
`L.X (i + (n + m - 1))`. -/
theorem qHomAdj_qHomDiff_apply {K L : NComplex (ModuleCat.{v} R) N} (q : Rˣ) (m : ℤ)
    (L_K : ∀ i : ℤ, K.X i →ₗ[R] K.X (i + m)) (L_L : ∀ i : ℤ, L.X i →ₗ[R] L.X (i + m))
    (n : ℤ) (f : qHomObj K L n) (i : ℤ) (x : K.X i) :
    (eqToHom (congrArg L.X (by omega : i + (n - 1 + m) = i + (n + m - 1)))).hom
        (qHomAdj q m L_K L_L (n - 1) ((qHomDiff K L q n).hom f) i x) =
      (eqToHom (congrArg L.X (by omega : i + n - 1 + m = i + (n + m - 1)))).hom
          (L_L (i + n - 1) ((L.d (i + n)).hom (f i x))) -
        ((q ^ n : Rˣ) : R) •
          (eqToHom (congrArg L.X (by omega : i - 1 + n + m = i + (n + m - 1)))).hom
            (L_L (i - 1 + n) (f (i - 1) ((K.d i).hom x))) -
        ((q ^ (m * (n - 1)) : Rˣ) : R) •
          (eqToHom (congrArg L.X (by omega : i + m + n - 1 = i + (n + m - 1)))).hom
            ((L.d (i + m + n)).hom (f (i + m) (L_K i x))) +
        ((q ^ (m * n - m + n) : Rˣ) : R) •
          (eqToHom (congrArg L.X (by omega : i + m - 1 + n = i + (n + m - 1)))).hom
            (f (i + m - 1) ((K.d (i + m)).hom (L_K i x))) := by
  simp only [qHomAdj_apply, qHomDiff_apply, map_sub, map_smul, smul_sub, smul_smul]
  rw [apply_family_eqToHom_X L_L (by omega : i + n - 1 = i + (n - 1)),
    apply_family_eqToHom_X L_L (by omega : i - 1 + n = i + (n - 1))]
  simp only [eqToHom_hom_trans]
  have hpow : ((q ^ (m * (n - 1)) : Rˣ) : R) * ((q ^ n : Rˣ) : R) =
      ((q ^ (m * n - m + n) : Rˣ) : R) := by rw [← Units.val_mul, ← zpow_add]; congr 2; ring
  rw [hpow]; abel

/-- Graded $q$-commutator identity for degree-$m$ operators: whenever $q^{2 m} = 1$, for every
degree-$n$ element `f : qHomObj K L n`,
$$( ({}_q\partial \circ \underline{L}^m - q^{-m} \underline{L}^m \circ {}_q\partial)(f) )_i =
  [d^L, L_L]_{i + n} \circ f_i + q^{m n + m + n} f_{i + m - 1} \circ [L_K, d^K]_i.$$ -/
theorem qHomDiff_qHomAdj_commutator {K L : NComplex (ModuleCat.{v} R) N} (q : Rˣ) (m : ℤ)
    (hq : q ^ (2 * m) = 1)
    (L_K : ∀ i : ℤ, K.X i →ₗ[R] K.X (i + m)) (L_L : ∀ i : ℤ, L.X i →ₗ[R] L.X (i + m))
    (n : ℤ) (f : qHomObj K L n) (i : ℤ) (x : K.X i) :
    (qHomDiff K L q (n + m)).hom (qHomAdj q m L_K L_L n f) i x -
      ((q ^ (-m) : Rˣ) : R) •
        (eqToHom (congrArg L.X (by omega : i + (n - 1 + m) = i + (n + m - 1)))).hom
          (qHomAdj q m L_K L_L (n - 1) ((qHomDiff K L q n).hom f) i x) =
      (eqToHom (congrArg L.X (by omega : i + n + (m - 1) = i + (n + m - 1)))).hom
          (qCommDiffLeft q m L_L (i + n) (f i x)) +
        ((q ^ (m * n + m + n) : Rˣ) : R) •
          (eqToHom (congrArg L.X (by omega : i + (m - 1) + n = i + (n + m - 1)))).hom
            (f (i + (m - 1)) (qCommDiffRight q m L_K i x)) := by
  have hshift (a : ℤ) : q ^ (a + 2 * m) = q ^ a := by rw [zpow_add, hq, mul_one]
  have h1 : ((q ^ (-m) : Rˣ) : R) * ((q ^ n : Rˣ) : R) = ((q ^ (m + n) : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_add, ← hshift (-m + n)]; congr 2; ring
  have h2 : ((q ^ (-m) : Rˣ) : R) * ((q ^ (m * (n - 1)) : Rˣ) : R) = ((q ^ (m * n) : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_add, ← hshift (-m + m * (n - 1))]; congr 2; ring
  have h3 : ((q ^ (-m) : Rˣ) : R) * ((q ^ (m * n - m + n) : Rˣ) : R) =
      ((q ^ (m * n + m + n) : Rˣ) : R) * ((q ^ (-m) : Rˣ) : R) := by
    rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, ← hshift (-m + (m * n - m + n))]
    congr 2; ring
  rw [qHomDiff_qHomAdj_apply, qHomAdj_qHomDiff_apply]
  simp only [qCommDiffLeft_apply, qCommDiffRight_apply, map_sub, map_smul, smul_sub, smul_add,
    smul_smul]
  rw [apply_family_eqToHom_X f (by omega : i - 1 + m = i + (m - 1)),
    apply_family_eqToHom_X f (by omega : i + m - 1 = i + (m - 1))]
  simp only [eqToHom_hom_trans]
  rw [h1, h2, h3]; abel

end GradedAdjointAndCommutator

section AdjointActionAndLieLift

variable {R : Type u} [CommRing R] {N : ℕ}

private lemma qHomAdjHom_comm_aux {K L : NComplex (ModuleCat.{v} R) N} (q : Rˣ)
    (φ : K ⟶ K) (ψ : L ⟶ L) (n : ℤ) (f : qHomObj K L n) (i : ℤ) (x : K.X i) :
    (ψ.f (i + (n - 1))).hom ((qHomDiff K L q n).hom f i x) -
        (qHomDiff K L q n).hom f i ((φ.f i).hom x) =
      (qHomDiff K L q n).hom
        (fun j ↦ (ψ.f (j + n)).hom.comp (f j) - (f j).comp (φ.f j).hom) i x := by
  let L_K : ∀ j : ℤ, K.X j →ₗ[R] K.X (j + 0) :=
    fun j ↦ (eqToHom (congrArg K.X (by omega : j = j + 0))).hom.comp (φ.f j).hom
  let L_L : ∀ j : ℤ, L.X j →ₗ[R] L.X (j + 0) :=
    fun j ↦ (eqToHom (congrArg L.X (by omega : j = j + 0))).hom.comp (ψ.f j).hom
  have hcomm := qHomDiff_qHomAdj_commutator (K := K) (L := L) q 0 (by simp) L_K L_L n f i x
  have hleft : qCommDiffLeft q 0 L_L (i + n) (f i x) = 0 := by
    simp only [L_L, qCommDiffLeft_apply, neg_zero, zpow_zero, Units.val_one, one_smul,
      LinearMap.comp_apply]
    rw [d_eqToHom_X L (by omega : i + n = i + n + 0)]
    simp only [eqToHom_hom_trans]
    have hψ := congrArg (fun g : L.X (i + n) ⟶ L.X (i + n - 1) ↦ g.hom (f i x)) (ψ.comm (i + n))
    change (ψ.f (i + n - 1)).hom ((L.d (i + n)).hom (f i x)) =
      (L.d (i + n)).hom ((ψ.f (i + n)).hom (f i x)) at hψ
    rw [hψ, sub_self]
  have hright : qCommDiffRight q 0 L_K i x = 0 := by
    simp only [L_K, qCommDiffRight_apply, neg_zero, zpow_zero, Units.val_one, one_smul,
      LinearMap.comp_apply]
    rw [d_eqToHom_X K (by omega : i = i + 0)]
    simp only [eqToHom_hom_trans]
    have hφ := congrArg (fun g : K.X i ⟶ K.X (i - 1) ↦ g.hom x) (φ.comm i)
    change (φ.f (i - 1)).hom ((K.d i).hom x) = (K.d i).hom ((φ.f i).hom x) at hφ
    rw [hφ, sub_self]
  rw [hleft, hright, map_zero, map_zero, map_zero, smul_zero, zero_add] at hcomm
  have hcomm_eq := sub_eq_zero.mp hcomm
  simp only [neg_zero, zpow_zero, Units.val_one, one_smul] at hcomm_eq
  let adjf : qHomObj K L n := fun j ↦ (ψ.f (j + n)).hom.comp (f j) - (f j).comp (φ.f j).hom
  have h0 : qHomAdj q 0 L_K L_L n f =
      (eqToHom (congrArg (qHomObj K L) (by omega : n = n + 0))).hom adjf := by
    refine qHomObj_ext fun j y ↦ ?_
    rw [eqToHom_qHomObj_apply K L (by omega : n = n + 0)]
    simp only [L_K, L_L, adjf, qHomAdj_apply, zero_mul, zpow_zero, Units.val_one, one_smul,
      LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
    rw [apply_family_eqToHom_X f (by omega : j = j + 0)]
    simp only [eqToHom_hom_trans]
  have h1 :
      (eqToHom (congrArg L.X (by omega : i + (n - 1 + 0) = i + (n + 0 - 1)))).hom
        (qHomAdj q 0 L_K L_L (n - 1) ((qHomDiff K L q n).hom f) i x) =
      (eqToHom (congrArg L.X (by omega : i + (n - 1) = i + (n + 0 - 1)))).hom
        ((ψ.f (i + (n - 1))).hom ((qHomDiff K L q n).hom f i x) -
          (qHomDiff K L q n).hom f i ((φ.f i).hom x)) := by
    simp only [L_K, L_L, qHomAdj_apply, zero_mul, zpow_zero, Units.val_one, one_smul,
      LinearMap.comp_apply, map_sub]
    rw [apply_family_eqToHom_X ((qHomDiff K L q n).hom f) (by omega : i = i + 0)]
    simp only [eqToHom_hom_trans]
  have h2 :
      (qHomDiff K L q (n + 0)).hom
        ((eqToHom (congrArg (qHomObj K L) (by omega : n = n + 0))).hom adjf) i x =
      (eqToHom (congrArg L.X (by omega : i + (n - 1) = i + (n + 0 - 1)))).hom
        ((qHomDiff K L q n).hom adjf i x) := by
    simp only [qHomDiff_apply, map_sub, map_smul]
    rw [eqToHom_qHomObj_apply K L (by omega : n = n + 0),
      eqToHom_qHomObj_apply K L (by omega : n = n + 0),
      d_eqToHom_X L (by omega : i + n = i + (n + 0))]
    simp only [eqToHom_hom_trans, add_zero]
  rw [h0, h1, h2] at hcomm_eq
  have hinj := congrArg (eqToHom (congrArg L.X (by omega : i + (n + 0 - 1) = i + (n - 1)))).hom
    hcomm_eq
  rw [eqToHom_hom_trans, eqToHom_hom_trans, eqToHom_hom_refl, eqToHom_hom_refl] at hinj
  exact hinj.symm

/-- Degree-$0$ $N$-complex endomorphism of `qHomComplex K L q hq` induced by endomorphisms
`φ : K ⟶ K` and `ψ : L ⟶ L`, acting in degree $n$ by
`f ↦ fun i ↦ ψ_{i + n} ∘ f_i - f_i ∘ φ_i`. -/
@[expose] def qHomAdjHom {K L : NComplex (ModuleCat.{v} R) N} {q : Rˣ}
    {hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0}
    (φ : K ⟶ K) (ψ : L ⟶ L) : qHomComplex K L q hq ⟶ qHomComplex K L q hq where
  f n := ModuleCat.ofHom
    { toFun := fun f i ↦ (ψ.f (i + n)).hom.comp (f i) - (f i).comp (φ.f i).hom
      map_add' := fun f g ↦ by
        funext i; ext x
        simp only [Pi.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
          map_add]; abel
      map_smul' := fun r f ↦ by
        funext i; ext x
        simp only [Pi.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          RingHom.id_apply, map_smul, smul_sub] }
  comm' n := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (f : qHomObj K L n) ↦ qHomObj_ext fun i x ↦ ?_
    exact qHomAdjHom_comm_aux q φ ψ n f i x

/-- Pointwise evaluation of `PaperLib.CategoryTheory.NComplex.qHomAdjHom`. -/
theorem qHomAdjHom_f_apply {K L : NComplex (ModuleCat.{v} R) N} {q : Rˣ}
    {hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0}
    (φ : K ⟶ K) (ψ : L ⟶ L) (n : ℤ) (f : (qHomComplex K L q hq).X n) (i : ℤ) (x : K.X i) :
    ((qHomAdjHom (hq := hq) φ ψ).f n).hom f i x =
      (ψ.f (i + n)).hom (f i x) - f i ((φ.f i).hom x) := rfl

/-- The adjoint $N$-complex endomorphism `f ↦ φ ∘ f - f ∘ φ` on `qHomComplex K K q hq` induced by
an endomorphism `φ : K ⟶ K`. -/
@[expose] def qHomAdjEnd {K : NComplex (ModuleCat.{v} R) N} {q : Rˣ}
    {hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0}
    (φ : K ⟶ K) : qHomComplex K K q hq ⟶ qHomComplex K K q hq :=
  qHomAdjHom φ φ

/-- Definitional unfolding of `PaperLib.CategoryTheory.NComplex.qHomAdjEnd`. -/
theorem qHomAdjEnd_def {K : NComplex (ModuleCat.{v} R) N} {q : Rˣ}
    {hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0}
    (φ : K ⟶ K) : qHomAdjEnd (hq := hq) φ = qHomAdjHom φ φ := rfl

/-- Pointwise evaluation of `PaperLib.CategoryTheory.NComplex.qHomAdjEnd`. -/
theorem qHomAdjEnd_f_apply {K : NComplex (ModuleCat.{v} R) N} {q : Rˣ}
    {hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0}
    (φ : K ⟶ K) (n : ℤ) (f : (qHomComplex K K q hq).X n) (i : ℤ) (x : K.X i) :
    ((qHomAdjEnd (hq := hq) φ).f n).hom f i x =
      (φ.f (i + n)).hom (f i x) - f i ((φ.f i).hom x) := rfl

@[simp]
theorem qHomAdjEnd_zero {K : NComplex (ModuleCat.{v} R) N} {q : Rˣ}
    {hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0} :
    qHomAdjEnd (K := K) (q := q) (hq := hq) 0 = 0 := by
  ext n : 1; apply ModuleCat.hom_ext
  refine LinearMap.ext fun (f : (qHomComplex K K q hq).X n) ↦ qHomObj_ext fun i x ↦ ?_
  change ((qHomAdjEnd (hq := hq) (0 : K ⟶ K)).f n).hom f i x = 0
  rw [qHomAdjEnd_f_apply]; simp

/-- Additivity of `qHomAdjEnd`. -/
theorem qHomAdjEnd_add {K : NComplex (ModuleCat.{v} R) N} {q : Rˣ}
    {hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0} (φ ψ : K ⟶ K) :
    qHomAdjEnd (hq := hq) (φ + ψ) = qHomAdjEnd (hq := hq) φ + qHomAdjEnd (hq := hq) ψ := by
  ext n : 1; apply ModuleCat.hom_ext
  refine LinearMap.ext fun (f : (qHomComplex K K q hq).X n) ↦ qHomObj_ext fun i x ↦ ?_
  change ((qHomAdjEnd (hq := hq) (φ + ψ)).f n).hom f i x =
    ((qHomAdjEnd (hq := hq) φ).f n).hom f i x + ((qHomAdjEnd (hq := hq) ψ).f n).hom f i x
  simp only [qHomAdjEnd_f_apply, add_f, ModuleCat.hom_add, LinearMap.add_apply, map_add]; abel

/-- Scalar linearity of `qHomAdjEnd`. -/
theorem qHomAdjEnd_smul {K : NComplex (ModuleCat.{v} R) N} {q : Rˣ}
    {hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0} (r : R) (φ : K ⟶ K) :
    qHomAdjEnd (hq := hq) (r • φ) = r • qHomAdjEnd (hq := hq) φ := by
  ext n : 1; apply ModuleCat.hom_ext
  refine LinearMap.ext fun (f : (qHomComplex K K q hq).X n) ↦ qHomObj_ext fun i x ↦ ?_
  change ((qHomAdjEnd (hq := hq) (r • φ)).f n).hom f i x =
    r • ((qHomAdjEnd (hq := hq) φ).f n).hom f i x
  simp only [qHomAdjEnd_f_apply, smul_f, ModuleCat.hom_smul, LinearMap.smul_apply, map_smul,
    smul_sub]

/-- `qHomAdjEnd` preserves the commutator bracket:
`qHomAdjEnd (φ ≫ ψ - ψ ≫ φ) = qHomAdjEnd φ ≫ qHomAdjEnd ψ - qHomAdjEnd ψ ≫ qHomAdjEnd φ`. -/
theorem qHomAdjEnd_commutator {K : NComplex (ModuleCat.{v} R) N} {q : Rˣ}
    {hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0} (φ ψ : K ⟶ K) :
    qHomAdjEnd (hq := hq) (φ ≫ ψ - ψ ≫ φ) =
      qHomAdjEnd (hq := hq) φ ≫ qHomAdjEnd (hq := hq) ψ -
        qHomAdjEnd (hq := hq) ψ ≫ qHomAdjEnd (hq := hq) φ := by
  ext n : 1; apply ModuleCat.hom_ext
  refine LinearMap.ext fun (f : (qHomComplex K K q hq).X n) ↦ qHomObj_ext fun i x ↦ ?_
  change ((qHomAdjEnd (hq := hq) (φ ≫ ψ - ψ ≫ φ)).f n).hom f i x =
    ((qHomAdjEnd (hq := hq) ψ).f n).hom (((qHomAdjEnd (hq := hq) φ).f n).hom f) i x -
      ((qHomAdjEnd (hq := hq) φ).f n).hom (((qHomAdjEnd (hq := hq) ψ).f n).hom f) i x
  simp only [qHomAdjEnd_f_apply, sub_f, comp_f, ModuleCat.hom_sub, ModuleCat.hom_comp,
    LinearMap.sub_apply, LinearMap.comp_apply, map_sub]; abel

section LieAndUEALifts

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The adjoint action of $N$-complex endomorphisms on `qHomComplex K K q hq`, packaged as an
$R$-Lie algebra homomorphism `End K →ₗ⁅R⁆ End (qHomComplex K K q hq)`. -/
@[expose] def qHomAdjEndLieHom (K : NComplex (ModuleCat.{v} R) N) (q : Rˣ)
    (hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0) :
    End K →ₗ⁅R⁆ End (qHomComplex K K q hq) where
  toFun φ := End.of (qHomAdjEnd (hq := hq) φ.asHom)
  map_add' φ ψ := End.ext (qHomAdjEnd_add (hq := hq) φ.asHom ψ.asHom)
  map_smul' r φ := End.ext (qHomAdjEnd_smul (hq := hq) r φ.asHom)
  map_lie' {φ ψ} := End.ext (qHomAdjEnd_commutator (hq := hq) ψ.asHom φ.asHom)

@[simp]
theorem qHomAdjEndLieHom_asHom (K : NComplex (ModuleCat.{v} R) N) (q : Rˣ)
    (hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0) (φ : End K) :
    (qHomAdjEndLieHom K q hq φ).asHom = qHomAdjEnd (hq := hq) φ.asHom := rfl

/-- Lift of a Lie algebra action `ρ : L →ₗ⁅R⁆ End K` to a universal enveloping algebra action on
bivariant homology `bivariantHomology K K q hq n` (in `End`). -/
@[expose] noncomputable def bivariantHomologyAdjLieLift {L : Type*} [LieRing L] [LieAlgebra R L]
    (K : NComplex (ModuleCat.{v} R) N) (q : Rˣ)
    (hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0) (n : ℤ)
    (ρ : L →ₗ⁅R⁆ End K) :
    UniversalEnvelopingAlgebra R L →ₐ[R] End (bivariantHomology K K q hq n) :=
  (qHomComplex K K q hq).totalHomologyLieLift (-n) ((qHomAdjEndLieHom K q hq).comp ρ)

/-- Evaluation of `bivariantHomologyAdjLieLift` on generators `UniversalEnvelopingAlgebra.ι R x`. -/
theorem bivariantHomologyAdjLieLift_ι {L : Type*} [LieRing L] [LieAlgebra R L]
    (K : NComplex (ModuleCat.{v} R) N) (q : Rˣ)
    (hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0) (n : ℤ)
    (ρ : L →ₗ⁅R⁆ End K) (x : L) :
    (bivariantHomologyAdjLieLift K q hq n ρ (UniversalEnvelopingAlgebra.ι R x)).asHom =
      totalHomologyMap (qHomAdjEnd (hq := hq) (ρ x).asHom) (-n) :=
  (qHomComplex K K q hq).totalHomologyLieLift_ι (-n) ((qHomAdjEndLieHom K q hq).comp ρ) x

/-- Lift of a Lie algebra action `ρ : L →ₗ⁅R⁆ End K` to a universal enveloping algebra
representation `UniversalEnvelopingAlgebra R L →ₐ[R] Module.End R (bivariantHomology K K q hq n)`.
-/
@[expose] noncomputable def bivariantHomologyAdjUEALift {L : Type*} [LieRing L] [LieAlgebra R L]
    (K : NComplex (ModuleCat.{v} R) N) (q : Rˣ)
    (hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0) (n : ℤ)
    (ρ : L →ₗ⁅R⁆ End K) :
    UniversalEnvelopingAlgebra R L →ₐ[R] Module.End R (bivariantHomology K K q hq n) :=
  (qHomComplex K K q hq).totalHomologyUEALift (-n) ((qHomAdjEndLieHom K q hq).comp ρ)

/-- Evaluation of `bivariantHomologyAdjUEALift` on generators `UniversalEnvelopingAlgebra.ι R x`. -/
theorem bivariantHomologyAdjUEALift_ι {L : Type*} [LieRing L] [LieAlgebra R L]
    (K : NComplex (ModuleCat.{v} R) N) (q : Rˣ)
    (hq : ∀ k : ℕ, 0 < k → k < N → QAnalogue.qBinom (q : R) N k = 0) (n : ℤ)
    (ρ : L →ₗ⁅R⁆ End K) (x : L) :
    bivariantHomologyAdjUEALift K q hq n ρ (UniversalEnvelopingAlgebra.ι R x) =
      (totalHomologyMap (qHomAdjEnd (hq := hq) (ρ x).asHom) (-n)).hom :=
  (qHomComplex K K q hq).totalHomologyUEALift_ι (-n) ((qHomAdjEndLieHom K q hq).comp ρ) x

end LieAndUEALifts

end AdjointActionAndLieLift

section Witnesses

variable (R : Type u) [CommRing R]

/-- At $N = 2$ and $q = -1$, the intermediate Gaussian $q$-binomial $\binom{2}{1}_{-1} = 1 + (-1)$
vanishes over any commutative ring `R`, yielding the classical Hom chain complex. -/
@[expose] def qHomComplexNegOne (K L : NComplex (ModuleCat.{v} R) 2) :
    NComplex (ModuleCat.{v} R) 2 :=
  qHomComplex K L (-1 : Rˣ) fun k hk0 hk2 ↦ by
    obtain rfl : k = 1 := by omega
    simp [QAnalogue.qInt_def, Finset.sum_range_succ]

/-- Positive non-vacuity witness: over any nontrivial commutative ring `R`, the degree-$0$
component of `qHomComplexNegOne` on the constant zero-differential $2$-complex `R` is nontrivial
and admits a nonzero identity element. -/
private theorem qHomObj_nontrivial_witness [Nontrivial R] :
    let K : NComplex (ModuleCat.{u} R) 2 :=
      { X := fun _ ↦ ModuleCat.of R R
        d := fun _ ↦ 0
        d_iter_eq_zero := fun n ↦ by simp [iterMap_succ] }
    ∃ f : (qHomComplexNegOne R K K).X 0, f ≠ 0 := by
  intro K
  refine ⟨fun _ ↦ LinearMap.id, fun h ↦ one_ne_zero (congrArg (fun g : qHomObj K K 0 ↦ g 0 1) h)⟩

/-- Non-vacuity witness for `qHomAdjHom`: on the constant zero-differential $2$-complex `R` over
any nontrivial commutative ring `R`, `qHomAdjHom 0 (𝟙 K)` is a nonzero endomorphism of
`qHomComplexNegOne R K K`. -/
private theorem qHomAdjHom_ne_zero_witness [Nontrivial R] :
    let K : NComplex (ModuleCat.{u} R) 2 :=
      { X := fun _ ↦ ModuleCat.of R R
        d := fun _ ↦ 0
        d_iter_eq_zero := fun n ↦ by simp [iterMap_succ] }
    qHomAdjHom (q := (-1 : Rˣ))
      (hq := fun k hk0 hk2 ↦ by
        obtain rfl : k = 1 := by omega
        simp [QAnalogue.qInt_def, Finset.sum_range_succ])
      (0 : K ⟶ K) (𝟙 K) ≠ 0 := by
  intro K h
  have hq : ∀ k : ℕ, 0 < k → k < 2 → QAnalogue.qBinom ((-1 : Rˣ) : R) 2 k = 0 := fun k hk0 hk2 ↦ by
    obtain rfl : k = 1 := by omega
    simp [QAnalogue.qInt_def, Finset.sum_range_succ]
  let f₀ : (qHomComplex K K (-1 : Rˣ) hq).X 0 := fun _ ↦ LinearMap.id
  have hf := congrArg
    (fun φ : qHomComplex K K (-1 : Rˣ) hq ⟶ qHomComplex K K (-1 : Rˣ) hq ↦
      (φ.f 0).hom f₀ 0 (1 : R)) h
  change ((qHomAdjHom (q := (-1 : Rˣ)) (hq := hq) (0 : K ⟶ K) (𝟙 K)).f 0).hom f₀ 0 (1 : R) = 0
    at hf
  rw [qHomAdjHom_f_apply] at hf
  simp [f₀] at hf

end Witnesses

end PaperLib.CategoryTheory.NComplex
