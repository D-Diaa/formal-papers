module

public import PaperLib.AlgebraicGeometry.SingularityTheory.HasseSchmidt
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Smooth.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Normalized Hasse–Schmidt Derivation Groups and $m$-Integrable Derivations

This module develops the group of normalized finite-length Hasse–Schmidt derivations
$\mathrm{HS}_k^m(R)$ on a commutative $k$-algebra $R$ and the descending filtration of
$R$-submodules $\mathrm{Der}_k^m(R) \subseteq \mathrm{Der}_k(R, R)$ of $m$-integrable derivations
(following Hasse–Schmidt, Matsumura *Commutative Ring Theory* §27, and Narváez Macarro,
*Advances in Mathematics* 229 (2012), 2712–2740):

1. **Normalized Hasse–Schmidt derivations (`Algebra.HasseSchmidtGroup`)**: builds
   `HasseSchmidtGroup k m R` directly on top of `Algebra.HasseSchmidtDeriv k m R R` by imposing
   the degree-$0$ normalization $D_0 = \mathrm{id}_R$, and establishes the bijection with
   augmented $k$-algebra homomorphisms $R \to R[\varepsilon]/(\varepsilon^{m+1})$ as well as the
   faithful representation by $k$-algebra automorphisms of $R[\varepsilon]/(\varepsilon^{m+1})$
   fixing $\varepsilon$ and inducing the identity modulo $(\varepsilon)$.
2. **Group law, scalar bullet action, Verschiebung shift, and truncation**: constructs the
   composition group structure on `HasseSchmidtGroup k m R` via nilpotent geometric-series
   inversion on $R[\varepsilon]/(\varepsilon^{m+1})$, the scalar dilation `bullet x D`
   ($(x \bullet D)_i = x^i D_i$), the shift monoid homomorphism `verschiebungHom n` ($D[n]$),
   and the truncation group homomorphisms `truncHom h` ($\tau : \mathrm{HS}_k^m(R) \to
   \mathrm{HS}_k^l(R)$).
3. **First-order component and $m$-integrable derivations (`Algebra.integrableDerivSubmodule`)**:
   extracts the first-order derivation homomorphism $D \mapsto D_1$, establishes the group
   isomorphism $\mathrm{HS}_k^1(R) \simeq \mathrm{Der}_k(R, R)$, proves that the image
   $\mathrm{Der}_k^m(R)$ of $\mathrm{HS}_k^m(R) \to \mathrm{Der}_k(R, R)$ is an $R$-submodule
   forming an antitone filtration, constructs localization homomorphisms on
   `HasseSchmidtGroup` and `integrableDerivSubmodule`, proves formally smooth lifting across
   truncations and quotients, and exhibits the characteristic-$2$ strict inclusion
   $\mathrm{Der}_{\mathbb{F}_2}^2(\mathbb{F}_2[X]/(X^2)) \subsetneq
   \mathrm{Der}_{\mathbb{F}_2}^1(\mathbb{F}_2[X]/(X^2))$.

## Main declarations

- `Algebra.HasseSchmidtGroup`: normalized length-$m$ Hasse–Schmidt derivations on $R$ over $k$.
- `Algebra.HasseSchmidtGroup.instGroupHasseSchmidtGroup`: group structure under Cauchy composition.
- `Algebra.HasseSchmidtGroup.toTruncEnd`, `Algebra.HasseSchmidtGroup.toTruncAlgEquiv`: induced
  $k$-algebra endomorphism and automorphism of $R[\varepsilon]/(\varepsilon^{m+1})$.
- `Algebra.HasseSchmidtGroup.bullet`: scalar dilation $(x \bullet D)_i = x^i D_i$.
- `Algebra.HasseSchmidtGroup.verschiebungHom`: degree-$n$ shift homomorphism
  $\mathrm{HS}_k^m(R) \to* \mathrm{HS}_k^{mn}(R)$.
- `Algebra.HasseSchmidtGroup.truncHom`: truncation homomorphism
  $\mathrm{HS}_k^m(R) \to* \mathrm{HS}_k^l(R)$ for $l \le m$.
- `Algebra.HasseSchmidtGroup.firstDeriv`,
  `Algebra.HasseSchmidtGroup.equivDerivation`: first-order derivation projection and isomorphism
  $\mathrm{Additive}(\mathrm{HS}_k^1(R)) \simeq+ \mathrm{Der}_k(R, R)$.
- `Algebra.integrableDerivSubmodule`: $R$-submodule $\mathrm{Der}_k^m(R)$ of $m$-integrable
  derivations inside `Derivation k R R`.
- `Algebra.HasseSchmidtGroup.localizationHom`: canonical group homomorphism
  $\mathrm{HS}_k^m(R) \to* \mathrm{HS}_k^m(S^{-1}R)$.
- `Algebra.HasseSchmidtGroup.exists_lift_of_formallySmooth`,
  `Algebra.HasseSchmidtGroup.exists_quotient_lift_of_formallySmooth`: lifting of Hasse–Schmidt
  derivations on formally smooth $k$-algebras and across quotients of formally smooth $k$-algebras.
- `Algebra.integrableDerivSubmodule_two_lt_one_zmodTwo_sq`: concrete positive-characteristic
  strict-inclusion witness $\mathrm{Der}_{\mathbb{F}_2}^2(R) < \mathrm{Der}_{\mathbb{F}_2}^1(R)$
  on $R = \mathbb{F}_2[X]/(X^2)$.
-/

public section

open Polynomial

namespace Algebra

/-- A normalized length-`m` Hasse–Schmidt derivation on a commutative `k`-algebra `R` is an
order-`m` Hasse–Schmidt derivation `D : HasseSchmidtDeriv k m R R` with `D 0 = id`. -/
@[ext]
structure HasseSchmidtGroup (k : Type*) [CommRing k] (m : ℕ) (R : Type*)
    [CommRing R] [Algebra k R] extends HasseSchmidtDeriv k m R R where
  /-- Normalization of the zeroth component `D_0(r) = r`. -/
  apply_zero_eq : ∀ r : R, toHasseSchmidtDeriv 0 r = r

namespace HasseSchmidtGroup

section GroupStructure

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {m : ℕ}

/-- Coercion of `HasseSchmidtGroup k m R` to its family `Fin (m + 1) → R →ₗ[k] R`. -/
instance instCoeFunHasseSchmidtGroup :
    CoeFun (HasseSchmidtGroup k m R) (fun _ ↦ Fin (m + 1) → R →ₗ[k] R) :=
  ⟨fun D ↦ D.toHasseSchmidtDeriv.toFun⟩

/-- Pointwise extensionality for `HasseSchmidtGroup`. -/
@[ext]
theorem ext_apply {D₁ D₂ : HasseSchmidtGroup k m R}
    (h : ∀ (i : Fin (m + 1)) (r : R), D₁ i r = D₂ i r) : D₁ = D₂ :=
  HasseSchmidtGroup.ext (funext fun i ↦ LinearMap.ext (h i))

/-- Evaluation at degree `0` is the identity on `R`. -/
@[grind =]
theorem apply_zero (D : HasseSchmidtGroup k m R) (r : R) : D 0 r = r :=
  D.apply_zero_eq r

/-- The degree-`0` `k`-linear component of `D` is `LinearMap.id`. -/
@[simp, grind =]
theorem zero_linearMap (D : HasseSchmidtGroup k m R) : D 0 = LinearMap.id :=
  LinearMap.ext D.apply_zero

/-- Higher components vanish at `1`. -/
@[grind =]
theorem apply_one_succ (D : HasseSchmidtGroup k m R) (j : Fin m) : D j.succ 1 = 0 :=
  D.toHasseSchmidtDeriv.apply_one_succ j

/-- Higher components annihilate `k`-scalars. -/
@[grind =]
theorem apply_algebraMap_succ (D : HasseSchmidtGroup k m R) (j : Fin m) (c : k) :
    D j.succ (algebraMap k R c) = 0 :=
  D.toHasseSchmidtDeriv.apply_algebraMap_succ j c

/-- Higher-order Leibniz identity `D i (a * b) = ∑_{p+q=i} D p a * D q b`. -/
@[grind =]
theorem apply_mul (D : HasseSchmidtGroup k m R) (i : Fin (m + 1)) (a b : R) :
    D i (a * b) = ∑ pq ∈ finAntidiag m i, D pq.1 a * D pq.2 b :=
  D.toHasseSchmidtDeriv.apply_mul i a b

/-- Associated `k`-algebra homomorphism `R →ₐ[k] R[X]/(X^(m+1))` sending
`r ↦ ∑_{i=0}^m D_i(r) X̄^i`. -/
noncomputable def toTruncAlgHom (D : HasseSchmidtGroup k m R) :
    R →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) :=
  D.toHasseSchmidtDeriv.toTruncAlgHom

/-- Definitional unfolding of `toTruncAlgHom`. -/
theorem toTruncAlgHom_def (D : HasseSchmidtGroup k m R) :
    D.toTruncAlgHom = D.toHasseSchmidtDeriv.toTruncAlgHom := by rfl

/-- Coefficient extraction from `D.toTruncAlgHom`. -/
@[simp, grind =]
theorem truncCoeff_toTruncAlgHom (D : HasseSchmidtGroup k m R) (i : Fin (m + 1)) (r : R) :
    AdjoinRoot.truncCoeff (m + 1) i (D.toTruncAlgHom r) = D i r :=
  D.toHasseSchmidtDeriv.truncCoeff_toTruncAlgHom i r

/-- Evaluating `D.toTruncAlgHom r` modulo `(X)` recovers `r`. -/
@[grind =]
theorem truncEvalZero_toTruncAlgHom (D : HasseSchmidtGroup k m R) (r : R) :
    AdjoinRoot.truncEvalZero (m + 1) (D.toTruncAlgHom r) = r := by
  rw [AdjoinRoot.truncEvalZero_apply]
  exact (D.truncCoeff_toTruncAlgHom 0 r).trans (D.apply_zero r)

/-- Normalized Hasse–Schmidt derivation constructed from a `k`-algebra homomorphism
`ψ : R →ₐ[k] R[X]/(X^(m+1))` lifting `id_R` modulo `(X)`. -/
noncomputable def ofTruncAlgHom (ψ : R →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)))
    (hψ : ∀ r : R, AdjoinRoot.truncCoeff (m + 1) 0 (ψ r) = r) :
    HasseSchmidtGroup k m R where
  toHasseSchmidtDeriv := HasseSchmidtDeriv.ofTruncAlgHom ψ
  apply_zero_eq := hψ

/-- Componentwise evaluation of `ofTruncAlgHom`. -/
@[simp, grind =]
theorem ofTruncAlgHom_apply (ψ : R →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)))
    (hψ : ∀ r : R, AdjoinRoot.truncCoeff (m + 1) 0 (ψ r) = r) (i : Fin (m + 1)) (r : R) :
    ofTruncAlgHom ψ hψ i r = AdjoinRoot.truncCoeff (m + 1) i (ψ r) := by rfl

/-- Round-trip `toTruncAlgHom (ofTruncAlgHom ψ hψ) = ψ`. -/
@[simp]
theorem toTruncAlgHom_ofTruncAlgHom (ψ : R →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)))
    (hψ : ∀ r : R, AdjoinRoot.truncCoeff (m + 1) 0 (ψ r) = r) :
    (ofTruncAlgHom ψ hψ).toTruncAlgHom = ψ := by
  ext r
  refine AdjoinRoot.trunc_ext fun i hi ↦ ?_
  exact truncCoeff_toTruncAlgHom (ofTruncAlgHom ψ hψ) ⟨i, hi⟩ r

/-- Round-trip `ofTruncAlgHom D.toTruncAlgHom _ = D`. -/
@[simp]
theorem ofTruncAlgHom_toTruncAlgHom (D : HasseSchmidtGroup k m R) :
    ofTruncAlgHom D.toTruncAlgHom
      (fun r ↦ (D.truncCoeff_toTruncAlgHom 0 r).trans (D.apply_zero r)) = D := by
  ext i r
  exact D.truncCoeff_toTruncAlgHom i r

/-- Injectivity of `toTruncAlgHom`. -/
theorem toTruncAlgHom_injective :
    Function.Injective (toTruncAlgHom : HasseSchmidtGroup k m R → _) := fun D₁ D₂ h ↦ by
  rw [← ofTruncAlgHom_toTruncAlgHom D₁, ← ofTruncAlgHom_toTruncAlgHom D₂]
  congr 1

private theorem adjoinRoot_algHom_ext {A : Type*} [CommRing A] [Algebra k A] {n : ℕ}
    {f g : AdjoinRoot ((X : R[X]) ^ n) →ₐ[k] A}
    (hof : ∀ r : R, f (AdjoinRoot.of ((X : R[X]) ^ n) r) = g (AdjoinRoot.of ((X : R[X]) ^ n) r))
    (hroot : f (AdjoinRoot.root ((X : R[X]) ^ n)) = g (AdjoinRoot.root ((X : R[X]) ^ n))) :
    f = g := by
  apply AlgHom.ext
  intro u
  induction u using AdjoinRoot.induction_on with | ih p =>
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | monomial d r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
        AdjoinRoot.mk_X, map_mul, map_pow, map_mul, map_pow, hof r, hroot]

private def polyEvalAlgHom {A : Type*} [CommRing A] [Algebra k A] (ψ : R →ₐ[k] A) (x : A) :
    R[X] →ₐ[k] A where
  __ := Polynomial.eval₂RingHom ψ.toRingHom x
  commutes' c := by
    change Polynomial.eval₂ ψ.toRingHom x (algebraMap k R[X] c) = algebraMap k A c
    rw [IsScalarTower.algebraMap_apply k R R[X], Polynomial.algebraMap_eq, Polynomial.eval₂_C]
    exact ψ.commutes c

/-- The `k`-algebra endomorphism of `R[X]/(X^(m+1))` induced by `D`, sending
`of r ↦ D.toTruncAlgHom r` and fixing the indeterminate `root`. -/
noncomputable def toTruncEnd (D : HasseSchmidtGroup k m R) :
    AdjoinRoot ((X : R[X]) ^ (m + 1)) →ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) :=
  Ideal.Quotient.liftₐ (Ideal.span {(X : R[X]) ^ (m + 1)})
    (polyEvalAlgHom D.toTruncAlgHom (AdjoinRoot.root ((X : R[X]) ^ (m + 1))))
    fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      change Polynomial.eval₂ D.toTruncAlgHom.toRingHom
        (AdjoinRoot.root ((X : R[X]) ^ (m + 1))) ((X : R[X]) ^ (m + 1) * q) = 0
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        AdjoinRoot.root_pow_eq_zero_of_le (le_refl (m + 1)), zero_mul]

/-- `toTruncEnd D` sends `AdjoinRoot.of _ r` to `D.toTruncAlgHom r`. -/
@[simp, grind =]
theorem toTruncEnd_of (D : HasseSchmidtGroup k m R) (r : R) :
    D.toTruncEnd (AdjoinRoot.of ((X : R[X]) ^ (m + 1)) r) = D.toTruncAlgHom r := by
  rw [← AdjoinRoot.mk_C]
  change polyEvalAlgHom D.toTruncAlgHom (AdjoinRoot.root ((X : R[X]) ^ (m + 1))) (C r) = _
  exact Polynomial.eval₂_C _ _

/-- `toTruncEnd D` sends `algebraMap R _ r` to `D.toTruncAlgHom r`. -/
theorem toTruncEnd_algebraMap (D : HasseSchmidtGroup k m R) (r : R) :
    D.toTruncEnd (algebraMap R (AdjoinRoot ((X : R[X]) ^ (m + 1))) r) = D.toTruncAlgHom r :=
  D.toTruncEnd_of r

/-- `toTruncEnd D` fixes the truncated indeterminate `AdjoinRoot.root`. -/
@[simp, grind =]
theorem toTruncEnd_root (D : HasseSchmidtGroup k m R) :
    D.toTruncEnd (AdjoinRoot.root ((X : R[X]) ^ (m + 1))) =
      AdjoinRoot.root ((X : R[X]) ^ (m + 1)) := by
  rw [← AdjoinRoot.mk_X]
  change polyEvalAlgHom D.toTruncAlgHom (AdjoinRoot.root ((X : R[X]) ^ (m + 1))) X = _
  exact Polynomial.eval₂_X _ _

private theorem truncCoeff_algebraMap_mul_root_pow_any (n i d : ℕ) (r : R) :
    AdjoinRoot.truncCoeff n i (algebraMap R (AdjoinRoot ((X : R[X]) ^ n)) r *
      AdjoinRoot.root ((X : R[X]) ^ n) ^ d) = if i = d ∧ i < n then r else 0 := by
  rw [← Algebra.smul_def, map_smul, AdjoinRoot.truncCoeff_root_pow]
  split_ifs <;> simp

/-- Truncated coefficient expansion of `D.toTruncEnd u`. -/
theorem truncCoeff_toTruncEnd (D : HasseSchmidtGroup k m R) (i : Fin (m + 1))
    (u : AdjoinRoot ((X : R[X]) ^ (m + 1))) :
    AdjoinRoot.truncCoeff (m + 1) i (D.toTruncEnd u) =
      ∑ pq ∈ finAntidiag m i, D pq.1 (AdjoinRoot.truncCoeff (m + 1) pq.2 u) := by
  conv_lhs => rw [AdjoinRoot.eq_sum_truncCoeff m u]
  simp only [map_sum, map_mul, map_pow, toTruncEnd_algebraMap, toTruncEnd_root]
  have hterm : ∀ q : Fin (m + 1),
      AdjoinRoot.truncCoeff (m + 1) i
        (D.toTruncAlgHom (AdjoinRoot.truncCoeff (m + 1) q u) *
          AdjoinRoot.root ((X : R[X]) ^ (m + 1)) ^ (q : ℕ)) =
        ∑ p : Fin (m + 1),
          if (p : ℕ) + (q : ℕ) = (i : ℕ) then D p (AdjoinRoot.truncCoeff (m + 1) q u) else 0 := by
    intro q
    rw [D.toTruncAlgHom_def, HasseSchmidtDeriv.toTruncAlgHom_apply, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_assoc, ← pow_add, truncCoeff_algebraMap_mul_root_pow_any]
    have hi := i.isLt
    split_ifs with h₁ h₂ <;> first | rfl | omega
  simp_rw [hterm]
  have hfilt : finAntidiag m i =
      Finset.univ.filter
        (fun pq : Fin (m + 1) × Fin (m + 1) ↦ (pq.1 : ℕ) + (pq.2 : ℕ) = (i : ℕ)) := by
    ext pq
    simp [mem_finAntidiag]
  rw [Finset.sum_comm, ← Finset.sum_product', hfilt, Finset.sum_filter, Finset.univ_product_univ]

/-- Degree-`0` coefficient of `D.toTruncEnd u` equals the degree-`0` coefficient of `u`. -/
@[simp]
theorem truncCoeff_zero_toTruncEnd (D : HasseSchmidtGroup k m R)
    (u : AdjoinRoot ((X : R[X]) ^ (m + 1))) :
    AdjoinRoot.truncCoeff (m + 1) 0 (D.toTruncEnd u) = AdjoinRoot.truncCoeff (m + 1) 0 u := by
  simpa [finAntidiag_zero] using D.truncCoeff_toTruncEnd 0 u

/-- Identity normalized Hasse–Schmidt derivation `(id, 0, …, 0)`. -/
noncomputable def idDeriv : HasseSchmidtGroup k m R :=
  ofTruncAlgHom (IsScalarTower.toAlgHom k R (AdjoinRoot ((X : R[X]) ^ (m + 1))))
    fun r ↦ by
      change AdjoinRoot.truncCoeff (m + 1) 0 (algebraMap R _ r) = r
      rw [AdjoinRoot.truncCoeff_algebraMap]
      simp

noncomputable instance instOneHasseSchmidtGroup : One (HasseSchmidtGroup k m R) := ⟨idDeriv⟩

/-- Definitional unfolding of `1 : HasseSchmidtGroup k m R`. -/
theorem one_def : (1 : HasseSchmidtGroup k m R) = idDeriv := by rfl

/-- Evaluation of `1 : HasseSchmidtGroup k m R` at index `i`. -/
theorem one_apply (i : Fin (m + 1)) (r : R) :
    (1 : HasseSchmidtGroup k m R) i r = if (i : ℕ) = 0 then r else 0 := by
  change AdjoinRoot.truncCoeff (m + 1) i (algebraMap R _ r) = _
  rw [AdjoinRoot.truncCoeff_algebraMap]
  split_ifs <;> first | rfl | omega

/-- Higher components of `1 : HasseSchmidtGroup k m R` vanish. -/
@[simp, grind =]
theorem one_apply_succ (j : Fin m) (r : R) : (1 : HasseSchmidtGroup k m R) j.succ r = 0 := by
  rw [one_apply]
  simp

/-- `toTruncAlgHom` of `1` is the canonical scalar inclusion `R →ₐ[k] R[X]/(X^(m+1))`. -/
@[simp, grind =]
theorem toTruncAlgHom_one :
    (1 : HasseSchmidtGroup k m R).toTruncAlgHom =
      IsScalarTower.toAlgHom k R (AdjoinRoot ((X : R[X]) ^ (m + 1))) :=
  toTruncAlgHom_ofTruncAlgHom _ _

/-- `toTruncEnd` of `1` is the identity `k`-algebra endomorphism. -/
@[simp, grind =]
theorem toTruncEnd_one :
    (1 : HasseSchmidtGroup k m R).toTruncEnd =
      AlgHom.id k (AdjoinRoot ((X : R[X]) ^ (m + 1))) :=
  adjoinRoot_algHom_ext (fun _ ↦ by simp) (by simp)

/-- Composition `(D * E)_i = ∑_{p+q=i} D_p ∘ E_q` of normalized Hasse–Schmidt derivations. -/
noncomputable def comp (D E : HasseSchmidtGroup k m R) : HasseSchmidtGroup k m R :=
  ofTruncAlgHom (D.toTruncEnd.comp E.toTruncAlgHom) fun r ↦ by
    rw [AlgHom.comp_apply, D.truncCoeff_zero_toTruncEnd]
    exact (E.truncCoeff_toTruncAlgHom 0 r).trans (E.apply_zero r)

noncomputable instance instMulHasseSchmidtGroup : Mul (HasseSchmidtGroup k m R) := ⟨comp⟩

/-- Multiplication in `HasseSchmidtGroup k m R` is `comp`. -/
theorem mul_def (D E : HasseSchmidtGroup k m R) : D * E = D.comp E := by rfl

/-- Cauchy convolution formula `(D * E) i r = ∑_{p+q=i} D p (E q r)`. -/
@[simp, grind =]
theorem mul_apply (D E : HasseSchmidtGroup k m R) (i : Fin (m + 1)) (r : R) :
    (D * E) i r = ∑ pq ∈ finAntidiag m i, D pq.1 (E pq.2 r) := by
  change AdjoinRoot.truncCoeff (m + 1) i (D.toTruncEnd (E.toTruncAlgHom r)) = _
  rw [D.truncCoeff_toTruncEnd]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [E.truncCoeff_toTruncAlgHom]

/-- `toTruncAlgHom` of `D * E` equals `D.toTruncEnd.comp E.toTruncAlgHom`. -/
@[simp]
theorem toTruncAlgHom_mul (D E : HasseSchmidtGroup k m R) :
    (D * E).toTruncAlgHom = D.toTruncEnd.comp E.toTruncAlgHom :=
  toTruncAlgHom_ofTruncAlgHom _ _

/-- `toTruncEnd` respects multiplication: `(D * E).toTruncEnd = D.toTruncEnd.comp E.toTruncEnd`. -/
@[simp, grind =]
theorem toTruncEnd_mul (D E : HasseSchmidtGroup k m R) :
    (D * E).toTruncEnd = D.toTruncEnd.comp E.toTruncEnd :=
  adjoinRoot_algHom_ext (fun _ ↦ by simp) (by simp)

private theorem toTruncEnd_sub_id_nilpotent (D : HasseSchmidtGroup k m R) :
    ((LinearMap.id : Module.End k (AdjoinRoot ((X : R[X]) ^ (m + 1)))) -
      D.toTruncEnd.toLinearMap) ^ (m + 1) = 0 := by
  set u : Module.End k (AdjoinRoot ((X : R[X]) ^ (m + 1))) :=
    LinearMap.id - D.toTruncEnd.toLinearMap
  have hstep : ∀ (d : ℕ) (z : AdjoinRoot ((X : R[X]) ^ (m + 1))),
      ∀ i < d, i < m + 1 → AdjoinRoot.truncCoeff (m + 1) i ((u ^ d) z) = 0 := by
    intro d
    induction d with
    | zero => intro _ _ hi; exact absurd hi (Nat.not_lt_zero _)
    | succ d ih =>
      intro z i hi hlt
      have hpow : (u ^ (d + 1)) z = u ((u ^ d) z) :=
        DFunLike.congr_fun (pow_succ' u d) z
      rw [hpow]
      have hu : u ((u ^ d) z) = (u ^ d) z - D.toTruncEnd ((u ^ d) z) := rfl
      rw [hu, map_sub, D.truncCoeff_toTruncEnd ⟨i, hlt⟩]
      by_cases hid : i < d
      · rw [ih z i hid hlt, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun pq hpq ↦ ?_
        have hsum : (pq.1 : ℕ) + (pq.2 : ℕ) = i := mem_finAntidiag.mp hpq
        rw [ih z pq.2 (by omega) pq.2.isLt, map_zero]
      · have heq : i = d := by omega
        subst heq
        have hsum_eq :
            (∑ pq ∈ finAntidiag m ⟨i, hlt⟩,
              D pq.1 (AdjoinRoot.truncCoeff (m + 1) pq.2 ((u ^ i) z))) =
            AdjoinRoot.truncCoeff (m + 1) i ((u ^ i) z) := by
          rw [Finset.sum_eq_single (0, ⟨i, hlt⟩)]
          · exact D.apply_zero _
          · intro pq hpq hne
            have hsum : (pq.1 : ℕ) + (pq.2 : ℕ) = i := mem_finAntidiag.mp hpq
            have hqlt : (pq.2 : ℕ) < i := by
              by_contra hge
              have hqeq : (pq.2 : ℕ) = i := by omega
              have hp0 : (pq.1 : ℕ) = 0 := by omega
              exact hne (Prod.ext (Fin.ext hp0) (Fin.ext hqeq))
            rw [ih z pq.2 hqlt pq.2.isLt, map_zero]
          · intro hmem
            exact absurd (mem_finAntidiag.mpr (Nat.zero_add i)) hmem
        rw [hsum_eq, sub_self]
  ext z
  refine AdjoinRoot.trunc_ext fun i hi ↦ ?_
  simpa using hstep (m + 1) z i hi hi

/-- Every `D : HasseSchmidtGroup k m R` induces a `k`-algebra automorphism of `R[X]/(X^(m+1))`. -/
noncomputable def toTruncAlgEquiv (D : HasseSchmidtGroup k m R) :
    AdjoinRoot ((X : R[X]) ^ (m + 1)) ≃ₐ[k] AdjoinRoot ((X : R[X]) ^ (m + 1)) := by
  refine AlgEquiv.ofBijective D.toTruncEnd ?_
  set u : Module.End k (AdjoinRoot ((X : R[X]) ^ (m + 1))) :=
    LinearMap.id - D.toTruncEnd.toLinearMap
  let g : Module.End k (AdjoinRoot ((X : R[X]) ^ (m + 1))) :=
    ∑ d ∈ Finset.range (m + 1), u ^ d
  have hnil : u ^ (m + 1) = 0 := toTruncEnd_sub_id_nilpotent D
  have h2 : g * (1 - u) = 1 := by
    have hgeom := geom_sum_mul_neg u (m + 1)
    rw [hnil, sub_zero] at hgeom
    exact hgeom
  have hcomm : Commute g (1 - u) :=
    Commute.sum_left (Finset.range (m + 1)) _ _ fun d _ ↦
      ((Commute.one_right u).sub_right (Commute.refl u)).pow_left d
  have h1 : (1 - u) * g = 1 := hcomm.eq.symm.trans h2
  have hD : D.toTruncEnd.toLinearMap = 1 - u := by
    ext x; simp [u]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨g y, ?_⟩⟩
  · have hgx : (g * D.toTruncEnd.toLinearMap) x = (g * D.toTruncEnd.toLinearMap) y :=
      congrArg g hxy
    rwa [hD, h2, one_apply_eq_self, one_apply_eq_self] at hgx
  · change (D.toTruncEnd.toLinearMap * g) y = y
    rw [hD, h1, one_apply_eq_self]

/-- Coercion of `D.toTruncAlgEquiv` to `AlgHom` is `D.toTruncEnd`. -/
@[simp, grind =]
theorem toTruncAlgEquiv_toAlgHom (D : HasseSchmidtGroup k m R) :
    D.toTruncAlgEquiv.toAlgHom = D.toTruncEnd := by rfl

/-- Evaluation of `D.toTruncAlgEquiv` agrees with `D.toTruncEnd`. -/
@[simp, grind =]
theorem toTruncAlgEquiv_apply (D : HasseSchmidtGroup k m R)
    (u : AdjoinRoot ((X : R[X]) ^ (m + 1))) :
    D.toTruncAlgEquiv u = D.toTruncEnd u := by rfl

/-- The inverse of `D.toTruncAlgEquiv` fixes `AdjoinRoot.root`. -/
@[simp, grind =]
theorem toTruncAlgEquiv_symm_root (D : HasseSchmidtGroup k m R) :
    D.toTruncAlgEquiv.symm (AdjoinRoot.root ((X : R[X]) ^ (m + 1))) =
      AdjoinRoot.root ((X : R[X]) ^ (m + 1)) := by
  apply D.toTruncAlgEquiv.injective
  simp

/-- Inverse of a normalized length-`m` Hasse–Schmidt derivation. -/
noncomputable def invDeriv (D : HasseSchmidtGroup k m R) : HasseSchmidtGroup k m R :=
  ofTruncAlgHom
    (D.toTruncAlgEquiv.symm.toAlgHom.comp
      (IsScalarTower.toAlgHom k R (AdjoinRoot ((X : R[X]) ^ (m + 1)))))
    fun r ↦ by
      have h := D.truncCoeff_zero_toTruncEnd
        (D.toTruncAlgEquiv.symm (algebraMap R (AdjoinRoot ((X : R[X]) ^ (m + 1))) r))
      rw [← toTruncAlgEquiv_apply, AlgEquiv.apply_symm_apply,
        AdjoinRoot.truncCoeff_algebraMap] at h
      simpa using h.symm

noncomputable instance instInvHasseSchmidtGroup : Inv (HasseSchmidtGroup k m R) := ⟨invDeriv⟩

/-- `toTruncEnd` of `D⁻¹` is `D.toTruncAlgEquiv.symm.toAlgHom`. -/
@[simp, grind =]
theorem toTruncEnd_inv (D : HasseSchmidtGroup k m R) :
    D⁻¹.toTruncEnd = D.toTruncAlgEquiv.symm.toAlgHom := by
  refine adjoinRoot_algHom_ext (fun r ↦ ?_) (by simp)
  rw [toTruncEnd_of]
  change (invDeriv D).toTruncAlgHom r = _
  rw [invDeriv, toTruncAlgHom_ofTruncAlgHom]
  rfl

/-- Group structure on `HasseSchmidtGroup k m R` under composition. -/
noncomputable instance instGroupHasseSchmidtGroup : Group (HasseSchmidtGroup k m R) where
  mul_assoc D E F := toTruncAlgHom_injective <| by
    ext r
    simp [toTruncAlgHom_mul, AlgHom.comp_apply]
  one_mul D := toTruncAlgHom_injective <| by
    ext r
    simp [toTruncAlgHom_mul]
  mul_one D := toTruncAlgHom_injective <| by
    ext r
    simp [toTruncAlgHom_mul]
  inv_mul_cancel D := toTruncAlgHom_injective <| by
    ext r
    rw [toTruncAlgHom_mul, AlgHom.comp_apply, toTruncEnd_inv, ← D.toTruncEnd_algebraMap,
      ← toTruncAlgEquiv_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
      toTruncAlgHom_one, IsScalarTower.toAlgHom_apply]

/-- Length-`0` normalized Hasse–Schmidt derivations form a singleton group. -/
noncomputable instance instUniqueHasseSchmidtGroupZero : Unique (HasseSchmidtGroup k 0 R) where
  default := 1
  uniq D := by
    ext i r
    rw [Fin.eq_zero i, D.apply_zero, one_apply]
    simp

end GroupStructure

section Operations

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {l m : ℕ}

/-- Scalar dilation `(bullet x D) i r = x^i * D i r` on `HasseSchmidtGroup k m R`. -/
noncomputable def bullet (x : R) (D : HasseSchmidtGroup k m R) : HasseSchmidtGroup k m R :=
  let scaleHom : AdjoinRoot ((X : R[X]) ^ (m + 1)) →ₐ[R] AdjoinRoot ((X : R[X]) ^ (m + 1)) :=
    AdjoinRoot.liftAlgHom ((X : R[X]) ^ (m + 1))
      (Algebra.ofId R (AdjoinRoot ((X : R[X]) ^ (m + 1))))
      (AdjoinRoot.of ((X : R[X]) ^ (m + 1)) x * AdjoinRoot.root ((X : R[X]) ^ (m + 1)))
      (by
        rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_pow,
          AdjoinRoot.root_pow_eq_zero_of_le (le_refl (m + 1)), mul_zero])
  ofTruncAlgHom ((scaleHom.restrictScalars k).comp D.toTruncAlgHom) fun r ↦ by
    change AdjoinRoot.truncCoeff (m + 1) 0 (scaleHom (D.toTruncAlgHom r)) = r
    rw [D.toTruncAlgHom_def, HasseSchmidtDeriv.toTruncAlgHom_apply, map_sum, map_sum]
    rw [Finset.sum_eq_single 0]
    · simp [scaleHom, AdjoinRoot.truncCoeff_of]
    · intro i _ hi0
      have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hi0)
      rw [map_mul, map_pow]
      have halg : scaleHom (algebraMap R (AdjoinRoot ((X : R[X]) ^ (m + 1))) (D i r)) =
          algebraMap R (AdjoinRoot ((X : R[X]) ^ (m + 1))) (D i r) :=
        scaleHom.commutes (D i r)
      have hrt : scaleHom (AdjoinRoot.root ((X : R[X]) ^ (m + 1))) =
          AdjoinRoot.of ((X : R[X]) ^ (m + 1)) x * AdjoinRoot.root ((X : R[X]) ^ (m + 1)) :=
        AdjoinRoot.liftAlgHom_root _ _ _ _
      rw [halg, hrt, mul_pow, ← mul_assoc, ← AdjoinRoot.algebraMap_eq, ← map_pow, ← map_mul,
        truncCoeff_algebraMap_mul_root_pow_any]
      have hne : (0 : ℕ) ≠ (i : ℕ) := ne_of_lt hpos
      simp [hne]
    · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Componentwise formula `(bullet x D) i r = x^(i : ℕ) * D i r`. -/
@[simp, grind =]
theorem bullet_apply (x : R) (D : HasseSchmidtGroup k m R) (i : Fin (m + 1)) (r : R) :
    bullet x D i r = x ^ (i : ℕ) * D i r := by
  let scaleHom : AdjoinRoot ((X : R[X]) ^ (m + 1)) →ₐ[R] AdjoinRoot ((X : R[X]) ^ (m + 1)) :=
    AdjoinRoot.liftAlgHom ((X : R[X]) ^ (m + 1))
      (Algebra.ofId R (AdjoinRoot ((X : R[X]) ^ (m + 1))))
      (AdjoinRoot.of ((X : R[X]) ^ (m + 1)) x * AdjoinRoot.root ((X : R[X]) ^ (m + 1)))
      (by
        rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_pow,
          AdjoinRoot.root_pow_eq_zero_of_le (le_refl (m + 1)), mul_zero])
  change AdjoinRoot.truncCoeff (m + 1) i (scaleHom (D.toTruncAlgHom r)) = _
  rw [D.toTruncAlgHom_def, HasseSchmidtDeriv.toTruncAlgHom_apply, map_sum, map_sum]
  rw [Finset.sum_eq_single i]
  · rw [map_mul, map_pow]
    have halg : scaleHom (algebraMap R (AdjoinRoot ((X : R[X]) ^ (m + 1))) (D i r)) =
        algebraMap R (AdjoinRoot ((X : R[X]) ^ (m + 1))) (D i r) :=
      scaleHom.commutes (D i r)
    have hrt : scaleHom (AdjoinRoot.root ((X : R[X]) ^ (m + 1))) =
        AdjoinRoot.of ((X : R[X]) ^ (m + 1)) x * AdjoinRoot.root ((X : R[X]) ^ (m + 1)) :=
      AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [halg, hrt, mul_pow, ← mul_assoc, ← AdjoinRoot.algebraMap_eq, ← map_pow, ← map_mul,
      truncCoeff_algebraMap_mul_root_pow_any]
    simp [i.isLt, mul_comm]
  · intro j _ hji
    rw [map_mul, map_pow]
    have halg : scaleHom (algebraMap R (AdjoinRoot ((X : R[X]) ^ (m + 1))) (D j r)) =
        algebraMap R (AdjoinRoot ((X : R[X]) ^ (m + 1))) (D j r) :=
      scaleHom.commutes (D j r)
    have hrt : scaleHom (AdjoinRoot.root ((X : R[X]) ^ (m + 1))) =
        AdjoinRoot.of ((X : R[X]) ^ (m + 1)) x * AdjoinRoot.root ((X : R[X]) ^ (m + 1)) :=
      AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [halg, hrt, mul_pow, ← mul_assoc, ← AdjoinRoot.algebraMap_eq, ← map_pow, ← map_mul,
      truncCoeff_algebraMap_mul_root_pow_any]
    have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hji (Fin.ext h.symm)
    simp [hval]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Dilation by `1` is the identity on `HasseSchmidtGroup k m R`. -/
@[simp, grind =]
theorem bullet_one (D : HasseSchmidtGroup k m R) : bullet 1 D = D := by
  ext i r; simp

/-- Multiplicativity `bullet (x * y) D = bullet x (bullet y D)`. -/
theorem bullet_mul_left (x y : R) (D : HasseSchmidtGroup k m R) :
    bullet (x * y) D = bullet x (bullet y D) := by
  ext i r; simp [mul_pow, mul_assoc]

/-- Dilation of `1` by any `x : R` is `1`. -/
@[simp, grind =]
theorem bullet_one_right (x : R) : bullet x (1 : HasseSchmidtGroup k m R) = 1 := by
  ext i r
  cases i using Fin.cases <;> simp

/-- Dilation by a central `k`-scalar `algebraMap k R c` is a group endomorphism:
`bullet (algebraMap k R c) (D * E) = bullet (algebraMap k R c) D * bullet (algebraMap k R c) E`. -/
theorem bullet_algebraMap_mul (c : k) (D E : HasseSchmidtGroup k m R) :
    bullet (algebraMap k R c) (D * E) =
      bullet (algebraMap k R c) D * bullet (algebraMap k R c) E := by
  ext i r
  rw [bullet_apply, mul_apply, mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  have hsum : (pq.1 : ℕ) + (pq.2 : ℕ) = (i : ℕ) := mem_finAntidiag.mp hpq
  rw [bullet_apply, bullet_apply]
  have hlin : D pq.1 (algebraMap k R c ^ (pq.2 : ℕ) * E pq.2 r) =
      algebraMap k R c ^ (pq.2 : ℕ) * D pq.1 (E pq.2 r) := by
    rw [← map_pow, ← Algebra.smul_def, map_smul, Algebra.smul_def, map_pow]
  rw [hlin, ← mul_assoc, ← pow_add, hsum]

/-- Truncation `HasseSchmidtGroup k m R → HasseSchmidtGroup k l R` for `l ≤ m`. -/
def truncLE (h : l ≤ m) (D : HasseSchmidtGroup k m R) : HasseSchmidtGroup k l R where
  toHasseSchmidtDeriv := D.toHasseSchmidtDeriv.truncLE h
  apply_zero_eq := D.apply_zero

/-- Componentwise evaluation of `truncLE h D`. -/
@[simp, grind =]
theorem truncLE_apply (h : l ≤ m) (D : HasseSchmidtGroup k m R) (i : Fin (l + 1)) (r : R) :
    D.truncLE h i r = D (Fin.castLE (Nat.succ_le_succ h) i) r := by rfl

/-- Compatibility of `truncLE` with `AdjoinRoot.truncQuot`. -/
theorem toTruncAlgHom_truncLE (h : l ≤ m) (D : HasseSchmidtGroup k m R) :
    (D.truncLE h).toTruncAlgHom =
      ((AdjoinRoot.truncQuot (Nat.succ_le_succ h)).restrictScalars k).comp D.toTruncAlgHom := by
  ext r
  refine AdjoinRoot.trunc_ext fun i hi ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    AdjoinRoot.truncCoeff_truncQuot_of_lt (Nat.succ_le_succ h) hi]
  exact ((D.truncLE h).truncCoeff_toTruncAlgHom ⟨i, hi⟩ r).trans
    (D.truncCoeff_toTruncAlgHom ⟨i, Nat.lt_of_lt_of_le hi (Nat.succ_le_succ h)⟩ r).symm

/-- Truncation group homomorphism `τ : HasseSchmidtGroup k m R →* HasseSchmidtGroup k l R`. -/
noncomputable def truncHom (h : l ≤ m) :
    HasseSchmidtGroup k m R →* HasseSchmidtGroup k l R where
  toFun := truncLE h
  map_one' := by
    ext i r
    rw [truncLE_apply, one_apply, one_apply]
    rfl
  map_mul' D E := by
    ext i r
    rw [truncLE_apply, mul_apply, mul_apply, ← sum_finAntidiag_castLE h i (fun p q ↦ D p (E q r))]
    rfl

/-- Evaluation of `truncHom h D` agrees with `D.truncLE h`. -/
@[simp, grind =]
theorem truncHom_apply (h : l ≤ m) (D : HasseSchmidtGroup k m R) (i : Fin (l + 1)) (r : R) :
    truncHom h D i r = D (Fin.castLE (Nat.succ_le_succ h) i) r := by rfl

/-- Truncation commutes with scalar `bullet` dilation. -/
@[simp, grind =]
theorem truncHom_bullet (h : l ≤ m) (x : R) (D : HasseSchmidtGroup k m R) :
    truncHom h (bullet x D) = bullet x (truncHom h D) := by
  ext i r; simp

/-- Reflexivity of `truncHom`. -/
@[simp]
theorem truncHom_refl (m : ℕ) :
    truncHom (le_refl m) = MonoidHom.id (HasseSchmidtGroup k m R) := by
  ext D i r; simp

/-- Transitivity of `truncHom`. -/
theorem truncHom_comp {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) :
    (truncHom (R := R) h₁₂).comp (truncHom (k := k) h₂₃) = truncHom (h₁₂.trans h₂₃) := by
  ext D i r; simp

private noncomputable def shiftRootAlgHom (m n : ℕ) (hn : 1 ≤ n) :
    AdjoinRoot ((X : R[X]) ^ (m + 1)) →ₐ[R] AdjoinRoot ((X : R[X]) ^ (m * n + 1)) :=
  AdjoinRoot.liftAlgHom ((X : R[X]) ^ (m + 1))
    (Algebra.ofId R (AdjoinRoot ((X : R[X]) ^ (m * n + 1))))
    (AdjoinRoot.root ((X : R[X]) ^ (m * n + 1)) ^ n)
    (by
      rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, ← pow_mul]
      exact AdjoinRoot.root_pow_eq_zero_of_le (by nlinarith))

/-- Verschiebung / degree-`n` shift `D[n] : HasseSchmidtGroup k (m * n) R` for `1 ≤ n`. -/
noncomputable def verschiebung (n : ℕ) (hn : 1 ≤ n) (D : HasseSchmidtGroup k m R) :
    HasseSchmidtGroup k (m * n) R :=
  ofTruncAlgHom (((shiftRootAlgHom (R := R) m n hn).restrictScalars k).comp D.toTruncAlgHom)
    fun r ↦ by
      let shiftHom := shiftRootAlgHom (R := R) m n hn
      change AdjoinRoot.truncCoeff (m * n + 1) 0 (shiftHom (D.toTruncAlgHom r)) = r
      rw [D.toTruncAlgHom_def, HasseSchmidtDeriv.toTruncAlgHom_apply, map_sum, map_sum]
      rw [Finset.sum_eq_single 0]
      · simp [shiftHom, shiftRootAlgHom, AdjoinRoot.truncCoeff_of]
      · intro j _ hj0
        have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hj0)
        rw [map_mul, map_pow]
        have halg : shiftHom (algebraMap R _ (D j r)) = algebraMap R _ (D j r) :=
          shiftHom.commutes (D j r)
        have hrt : shiftHom (AdjoinRoot.root ((X : R[X]) ^ (m + 1))) =
            AdjoinRoot.root ((X : R[X]) ^ (m * n + 1)) ^ n :=
          AdjoinRoot.liftAlgHom_root _ _ _ _
        rw [halg, hrt, ← pow_mul, truncCoeff_algebraMap_mul_root_pow_any]
        have hprod : (0 : ℕ) ≠ n * (j : ℕ) := (Nat.mul_ne_zero (by omega) (by omega)).symm
        simp [hprod]
      · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Componentwise formula for `verschiebung n hn D`: equals `D (i / n)` when `n ∣ i`, else `0`. -/
theorem verschiebung_apply (n : ℕ) (hn : 1 ≤ n) (D : HasseSchmidtGroup k m R)
    (i : Fin (m * n + 1)) (r : R) :
    verschiebung n hn D i r =
      if h : n ∣ (i : ℕ) then
        D ⟨(i : ℕ) / n, by
          have hi := i.isLt
          have hmul : ((i : ℕ) / n) * n = (i : ℕ) := Nat.div_mul_cancel h
          nlinarith⟩ r
      else 0 := by
  let shiftHom := shiftRootAlgHom (R := R) m n hn
  change AdjoinRoot.truncCoeff (m * n + 1) i (shiftHom (D.toTruncAlgHom r)) = _
  rw [D.toTruncAlgHom_def, HasseSchmidtDeriv.toTruncAlgHom_apply, map_sum, map_sum]
  split_ifs with hdvd
  · have hlt : (i : ℕ) / n < m + 1 := by
      have hi := i.isLt
      have hmul : ((i : ℕ) / n) * n = (i : ℕ) := Nat.div_mul_cancel hdvd
      nlinarith
    let q : Fin (m + 1) := ⟨(i : ℕ) / n, hlt⟩
    rw [Finset.sum_eq_single q]
    · rw [map_mul, map_pow]
      have halg : shiftHom (algebraMap R _ (D q r)) = algebraMap R _ (D q r) :=
        shiftHom.commutes (D q r)
      have hrt : shiftHom (AdjoinRoot.root ((X : R[X]) ^ (m + 1))) =
          AdjoinRoot.root ((X : R[X]) ^ (m * n + 1)) ^ n :=
        AdjoinRoot.liftAlgHom_root _ _ _ _
      rw [halg, hrt, ← pow_mul, truncCoeff_algebraMap_mul_root_pow_any]
      have hni : n * (q : ℕ) = (i : ℕ) := Nat.mul_div_cancel' hdvd
      simp [hni, i.isLt]
      rfl
    · intro j _ hjq
      rw [map_mul, map_pow]
      have halg : shiftHom (algebraMap R _ (D j r)) = algebraMap R _ (D j r) :=
        shiftHom.commutes (D j r)
      have hrt : shiftHom (AdjoinRoot.root ((X : R[X]) ^ (m + 1))) =
          AdjoinRoot.root ((X : R[X]) ^ (m * n + 1)) ^ n :=
        AdjoinRoot.liftAlgHom_root _ _ _ _
      rw [halg, hrt, ← pow_mul, truncCoeff_algebraMap_mul_root_pow_any]
      have hne : (i : ℕ) ≠ n * (j : ℕ) := by
        intro heq
        apply hjq
        ext
        change (j : ℕ) = (i : ℕ) / n
        rw [heq, Nat.mul_div_right _ (by omega)]
      simp [hne]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_mul, map_pow]
    have halg : shiftHom (algebraMap R _ (D j r)) = algebraMap R _ (D j r) :=
      shiftHom.commutes (D j r)
    have hrt : shiftHom (AdjoinRoot.root ((X : R[X]) ^ (m + 1))) =
        AdjoinRoot.root ((X : R[X]) ^ (m * n + 1)) ^ n :=
      AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [halg, hrt, ← pow_mul, truncCoeff_algebraMap_mul_root_pow_any]
    have hne : (i : ℕ) ≠ n * (j : ℕ) := fun heq ↦ hdvd ⟨j, heq⟩
    simp [hne]

/-- Evaluating `verschiebung n hn D` at `j * n` recovers `D j`. -/
@[simp, grind =]
theorem verschiebung_apply_mul (n : ℕ) (hn : 1 ≤ n) (D : HasseSchmidtGroup k m R)
    (j : Fin (m + 1)) (r : R) :
    verschiebung n hn D ⟨(j : ℕ) * n, by have := j.isLt; nlinarith⟩ r = D j r := by
  rw [verschiebung_apply]
  have hdvd : n ∣ (j : ℕ) * n := ⟨j, mul_comm _ _⟩
  simp only [hdvd, ↓reduceDIte]
  congr 2
  ext
  exact Nat.mul_div_left (j : ℕ) (by omega)

/-- Evaluating `verschiebung n hn D` at an index not divisible by `n` gives `0`. -/
theorem verschiebung_apply_of_not_dvd (n : ℕ) (hn : 1 ≤ n) (D : HasseSchmidtGroup k m R)
    (i : Fin (m * n + 1)) (hndvd : ¬ n ∣ (i : ℕ)) (r : R) :
    verschiebung n hn D i r = 0 := by
  rw [verschiebung_apply]
  simp only [hndvd, ↓reduceDIte]

/-- Verschiebung `D ↦ D[n]` as an injective group homomorphism
`HasseSchmidtGroup k m R →* HasseSchmidtGroup k (m * n) R`. -/
noncomputable def verschiebungHom (n : ℕ) (hn : 1 ≤ n) :
    HasseSchmidtGroup k m R →* HasseSchmidtGroup k (m * n) R where
  toFun := verschiebung n hn
  map_one' := by
    ext i r
    rw [verschiebung_apply, one_apply]
    split_ifs with hdvd h0 h0'
    · rw [one_apply]
      have hq0 : (i : ℕ) / n = 0 := by rw [h0, Nat.zero_div]
      simp [hq0]
    · rw [one_apply]
      have hqne : (i : ℕ) / n ≠ 0 := by
        intro hq0
        have hmul : ((i : ℕ) / n) * n = (i : ℕ) := Nat.div_mul_cancel hdvd
        rw [hq0, zero_mul] at hmul
        exact h0 hmul.symm
      simp [hqne]
    · exact absurd (h0' ▸ dvd_zero n) hdvd
    · rfl
  map_mul' D E := by
    let shiftHom := shiftRootAlgHom (R := R) m n hn
    apply toTruncAlgHom_injective
    have hV : ∀ F : HasseSchmidtGroup k m R,
        (verschiebung n hn F).toTruncAlgHom =
          (shiftHom.restrictScalars k).comp F.toTruncAlgHom := fun F ↦
      toTruncAlgHom_ofTruncAlgHom _ _
    have hintertwine :
        (verschiebung n hn D).toTruncEnd.comp (shiftHom.restrictScalars k) =
          (shiftHom.restrictScalars k).comp D.toTruncEnd := by
      refine adjoinRoot_algHom_ext (fun r ↦ ?_) ?_
      · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
        have hof : shiftHom (AdjoinRoot.of ((X : R[X]) ^ (m + 1)) r) =
            AdjoinRoot.of ((X : R[X]) ^ (m * n + 1)) r :=
          AdjoinRoot.liftAlgHom_of _ _ _ _ r
        rw [hof, toTruncEnd_of, toTruncEnd_of, hV D]
        rfl
      · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, toTruncEnd_root]
        have hrt : shiftHom (AdjoinRoot.root ((X : R[X]) ^ (m + 1))) =
            AdjoinRoot.root ((X : R[X]) ^ (m * n + 1)) ^ n :=
          AdjoinRoot.liftAlgHom_root _ _ _ _
        rw [hrt, map_pow, toTruncEnd_root]
    rw [hV (D * E), toTruncAlgHom_mul, toTruncAlgHom_mul, hV E, ← AlgHom.comp_assoc,
      ← hintertwine, AlgHom.comp_assoc]

/-- Evaluation of `verschiebungHom n hn` is `verschiebung n hn`. -/
@[simp, grind =]
theorem verschiebungHom_apply (n : ℕ) (hn : 1 ≤ n) (D : HasseSchmidtGroup k m R) :
    verschiebungHom n hn D = verschiebung n hn D := by rfl

/-- Injectivity of `verschiebungHom n hn`. -/
theorem verschiebungHom_injective (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (verschiebungHom n hn : HasseSchmidtGroup k m R →* _) := by
  intro D₁ D₂ h
  ext j r
  let idx : Fin (m * n + 1) := ⟨(j : ℕ) * n, by have := j.isLt; nlinarith⟩
  have hj : verschiebung n hn D₁ idx r = verschiebung n hn D₂ idx r := by
    change verschiebungHom n hn D₁ idx r = verschiebungHom n hn D₂ idx r
    rw [h]
  simpa [idx, verschiebung_apply_mul] using hj

end Operations

section FirstOrderAndIntegrable

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {l m : ℕ}

/-- First-order component `D_1 : Derivation k R R` of `D : HasseSchmidtGroup k m R` for `1 ≤ m`. -/
def firstDeriv (hm : 1 ≤ m) (D : HasseSchmidtGroup k m R) : Derivation k R R where
  toLinearMap := D ⟨1, Nat.lt_succ_of_le hm⟩
  map_one_eq_zero' := D.apply_one_succ ⟨0, hm⟩
  leibniz' a b := by
    have hmul := D.apply_mul ⟨1, Nat.lt_succ_of_le hm⟩ a b
    have hset : finAntidiag m ⟨1, Nat.lt_succ_of_le hm⟩ =
        {(0, ⟨1, Nat.lt_succ_of_le hm⟩), (⟨1, Nat.lt_succ_of_le hm⟩, 0)} := by
      ext ⟨p, q⟩
      simp only [mem_finAntidiag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        Fin.ext_iff, Fin.val_zero]
      omega
    have hne : ((0 : Fin (m + 1)), (⟨1, Nat.lt_succ_of_le hm⟩ : Fin (m + 1))) ≠
        (⟨1, Nat.lt_succ_of_le hm⟩, 0) := by simp [Fin.ext_iff]
    rw [hset, Finset.sum_pair hne, D.apply_zero, D.apply_zero] at hmul
    simpa [smul_eq_mul, mul_comm (D ⟨1, Nat.lt_succ_of_le hm⟩ a) b] using hmul

/-- Pointwise evaluation of `D.firstDeriv hm`. -/
@[simp, grind =]
theorem firstDeriv_apply (hm : 1 ≤ m) (D : HasseSchmidtGroup k m R) (r : R) :
    D.firstDeriv hm r = D ⟨1, Nat.lt_succ_of_le hm⟩ r := by rfl

/-- `firstDeriv` sends `1` to `0`. -/
@[simp, grind =]
theorem firstDeriv_one (hm : 1 ≤ m) :
    (1 : HasseSchmidtGroup k m R).firstDeriv hm = (0 : Derivation k R R) := by
  ext r
  simpa [firstDeriv_apply] using one_apply_succ (k := k) (R := R) (⟨0, hm⟩ : Fin m) r

/-- `firstDeriv` converts group multiplication into addition of derivations. -/
@[simp, grind =]
theorem firstDeriv_mul (hm : 1 ≤ m) (D E : HasseSchmidtGroup k m R) :
    (D * E).firstDeriv hm = D.firstDeriv hm + E.firstDeriv hm := by
  ext r
  simp only [firstDeriv_apply, add_apply, mul_apply]
  have hset : finAntidiag m ⟨1, Nat.lt_succ_of_le hm⟩ =
      {(0, ⟨1, Nat.lt_succ_of_le hm⟩), (⟨1, Nat.lt_succ_of_le hm⟩, 0)} := by
    ext ⟨p, q⟩
    simp only [mem_finAntidiag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Fin.ext_iff, Fin.val_zero]
    omega
  have hne : ((0 : Fin (m + 1)), (⟨1, Nat.lt_succ_of_le hm⟩ : Fin (m + 1))) ≠
      (⟨1, Nat.lt_succ_of_le hm⟩, 0) := by simp [Fin.ext_iff]
  rw [hset, Finset.sum_pair hne, D.apply_zero, E.apply_zero, add_comm]

/-- `firstDeriv` converts group inversion into negation of derivations. -/
@[simp, grind =]
theorem firstDeriv_inv (hm : 1 ≤ m) (D : HasseSchmidtGroup k m R) :
    D⁻¹.firstDeriv hm = -D.firstDeriv hm := by
  apply eq_neg_of_add_eq_zero_left
  rw [← firstDeriv_mul hm, inv_mul_cancel, firstDeriv_one]

/-- `firstDeriv` intertwines `bullet x` with `R`-scalar multiplication `x • -`. -/
@[simp, grind =]
theorem firstDeriv_bullet (hm : 1 ≤ m) (x : R) (D : HasseSchmidtGroup k m R) :
    (bullet x D).firstDeriv hm = x • D.firstDeriv hm := by
  ext r
  simp [firstDeriv_apply, bullet_apply, smul_eq_mul]

/-- `firstDeriv` is invariant under truncation `truncHom h` for `1 ≤ l ≤ m`. -/
@[simp, grind =]
theorem firstDeriv_truncHom (hl : 1 ≤ l) (h : l ≤ m) (D : HasseSchmidtGroup k m R) :
    (truncHom h D).firstDeriv hl = D.firstDeriv (hl.trans h) := by
  ext r; rfl

/-- Length-`1` normalized Hasse–Schmidt derivation `(id, d)` associated to a derivation `d`. -/
def ofDerivation (d : Derivation k R R) : HasseSchmidtGroup k 1 R where
  toHasseSchmidtDeriv :=
    { toFun := Fin.cases LinearMap.id (fun _ ↦ d.toLinearMap)
      map_one_zero' := rfl
      map_one_succ' := fun j ↦ by
        rw [Fin.eq_zero j]
        exact d.map_one_eq_zero
      map_mul' := fun i a b ↦ by
        cases i using Fin.cases with
        | zero => simp [finAntidiag_zero]
        | succ j =>
          rw [Fin.eq_zero j]
          have h1 : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
          rw [h1]
          have hset : finAntidiag 1 1 = {(0, 1), (1, 0)} := by decide
          have hne : ((0 : Fin 2), (1 : Fin 2)) ≠ (1, 0) := by decide
          rw [hset, Finset.sum_pair hne]
          simp only [show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_zero, Fin.cases_succ,
            LinearMap.id_apply]
          simp [smul_eq_mul, mul_comm (d a) b] }
  apply_zero_eq _ := rfl

/-- Degree-`1` evaluation of `ofDerivation d` equals `d`. -/
@[simp, grind =]
theorem ofDerivation_one (d : Derivation k R R) (r : R) :
    ofDerivation d 1 r = d r := by rfl

/-- Canonical additive isomorphism `Additive (HasseSchmidtGroup k 1 R) ≃+ Derivation k R R`. -/
noncomputable def equivDerivation : Additive (HasseSchmidtGroup k 1 R) ≃+ Derivation k R R where
  toFun D := (Additive.toMul D).firstDeriv le_rfl
  invFun d := Additive.ofMul (ofDerivation d)
  left_inv D := by
    change Additive.ofMul (ofDerivation ((Additive.toMul D).firstDeriv le_rfl)) = D
    apply Additive.toMul.injective
    ext i r
    cases i using Fin.cases with
    | zero => simp
    | succ j => rw [Fin.eq_zero j]; rfl
  right_inv d := by ext r; rfl
  map_add' D E := firstDeriv_mul le_rfl (Additive.toMul D) (Additive.toMul E)

/-- Evaluation of `equivDerivation` on `Additive.ofMul D`. -/
@[simp, grind =]
theorem equivDerivation_ofMul (D : HasseSchmidtGroup k 1 R) :
    equivDerivation (Additive.ofMul D) = D.firstDeriv le_rfl := by rfl

/-- Evaluation of `equivDerivation.symm` on a derivation `d`. -/
@[simp, grind =]
theorem equivDerivation_symm_apply (d : Derivation k R R) :
    equivDerivation.symm d = Additive.ofMul (ofDerivation d) := by rfl

end FirstOrderAndIntegrable

end HasseSchmidtGroup

/-- The `R`-submodule $\mathrm{Der}_k^m(R) \subseteq \mathrm{Der}_k(R, R)$ of `m`-integrable
derivations: derivations occurring as `D_1` of some `D : HasseSchmidtGroup k m R` (with convention
$\mathrm{Der}_k^0(R) = \mathrm{Der}_k(R, R)$). -/
noncomputable def integrableDerivSubmodule (k : Type*) [CommRing k] (m : ℕ) (R : Type*)
    [CommRing R] [Algebra k R] : Submodule R (Derivation k R R) where
  carrier := { d | ∀ hm : 1 ≤ m, ∃ D : HasseSchmidtGroup k m R, D.firstDeriv hm = d }
  zero_mem' hm := ⟨1, HasseSchmidtGroup.firstDeriv_one hm⟩
  add_mem' {d₁ d₂} h₁ h₂ hm := by
    obtain ⟨D₁, rfl⟩ := h₁ hm
    obtain ⟨D₂, rfl⟩ := h₂ hm
    exact ⟨D₁ * D₂, HasseSchmidtGroup.firstDeriv_mul hm D₁ D₂⟩
  smul_mem' x {d} hd hm := by
    obtain ⟨D, rfl⟩ := hd hm
    exact ⟨HasseSchmidtGroup.bullet x D, HasseSchmidtGroup.firstDeriv_bullet hm x D⟩

/-- Membership criterion for `integrableDerivSubmodule k m R` when `1 ≤ m`. -/
@[simp, grind =]
theorem mem_integrableDerivSubmodule_iff {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {m : ℕ} (hm : 1 ≤ m) {d : Derivation k R R} :
    d ∈ integrableDerivSubmodule k m R ↔
      ∃ D : HasseSchmidtGroup k m R, D.firstDeriv hm = d :=
  ⟨fun h ↦ h hm, fun h _ ↦ h⟩

/-- Every derivation is `0`-integrable under the convention $\mathrm{Der}_k^0(R) = \top$. -/
@[simp]
theorem integrableDerivSubmodule_zero (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] :
    integrableDerivSubmodule k 0 R = ⊤ := by
  ext d
  simp only [Submodule.mem_top, iff_true]
  intro hm
  exact absurd hm (by decide)

/-- Every derivation is `1`-integrable: $\mathrm{Der}_k^1(R) = \mathrm{Der}_k(R, R)$. -/
@[simp]
theorem integrableDerivSubmodule_one (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] :
    integrableDerivSubmodule k 1 R = ⊤ := by
  ext d
  simp only [mem_integrableDerivSubmodule_iff le_rfl, Submodule.mem_top, iff_true]
  exact ⟨HasseSchmidtGroup.ofDerivation d, by ext r; rfl⟩

/-- The modules of `m`-integrable derivations form a descending filtration: for `l ≤ m`,
`integrableDerivSubmodule k m R ≤ integrableDerivSubmodule k l R`. -/
theorem integrableDerivSubmodule_antitone {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {l m : ℕ} (h : l ≤ m) :
    integrableDerivSubmodule k m R ≤ integrableDerivSubmodule k l R := by
  intro d hd hl
  obtain ⟨D, rfl⟩ := hd (hl.trans h)
  exact ⟨HasseSchmidtGroup.truncHom h D, HasseSchmidtGroup.firstDeriv_truncHom hl h D⟩

namespace HasseSchmidtGroup

section Localization

variable {k R R_S : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [CommRing R_S] [Algebra k R_S] [Algebra R R_S] [IsScalarTower k R R_S] {m : ℕ}

private noncomputable def liftLocalizationAlgHom {P : Type*} [CommRing P] [Algebra k P]
    (S : Submonoid R) [IsLocalization S R_S] (g : R →ₐ[k] P)
    (hgS : ∀ s : S, IsUnit (g.toRingHom s)) : R_S →ₐ[k] P where
  __ := IsLocalization.lift (M := S) (g := g.toRingHom) hgS
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply k R R_S]
    exact (IsLocalization.lift_eq (M := S) hgS (algebraMap k R c)).trans (g.commutes c)

private theorem liftLocalizationAlgHom_algebraMap {P : Type*} [CommRing P] [Algebra k P]
    (S : Submonoid R) [IsLocalization S R_S] (g : R →ₐ[k] P)
    (hgS : ∀ s : S, IsUnit (g.toRingHom s)) (r : R) :
    liftLocalizationAlgHom (R_S := R_S) S g hgS (algebraMap R R_S r) = g r :=
  IsLocalization.lift_eq (M := S) hgS r

omit [Algebra k R] [IsScalarTower k R R_S] in
private theorem localization_algHom_ext {P : Type*} [CommRing P] [Algebra k P]
    (S : Submonoid R) [IsLocalization S R_S] {f₁ f₂ : R_S →ₐ[k] P}
    (h : ∀ r : R, f₁ (algebraMap R R_S r) = f₂ (algebraMap R R_S r)) : f₁ = f₂ := by
  apply AlgHom.toRingHom_injective
  refine IsLocalization.ringHom_ext S ?_
  ext r
  exact h r

private noncomputable def localizeTruncAlgHom (S : Submonoid R) [IsLocalization S R_S]
    (D : HasseSchmidtGroup k m R) :
    R_S →ₐ[k] AdjoinRoot ((X : R_S[X]) ^ (m + 1)) :=
  let g : R →ₐ[k] AdjoinRoot ((X : R_S[X]) ^ (m + 1)) :=
    (AdjoinRoot.truncMapAlgHom (m + 1) (IsScalarTower.toAlgHom k R R_S)).comp D.toTruncAlgHom
  liftLocalizationAlgHom (R_S := R_S) S g fun s ↦ by
    change IsUnit (g s.1)
    rw [AdjoinRoot.isUnit_iff_truncCoeff_zero]
    simp only [g, AlgHom.comp_apply, AdjoinRoot.truncCoeff_truncMapAlgHom]
    have h0 : AdjoinRoot.truncCoeff (m + 1) 0 (D.toTruncAlgHom s.1) = s.1 :=
      (D.truncCoeff_toTruncAlgHom 0 s.1).trans (D.apply_zero s.1)
    rw [h0, IsScalarTower.toAlgHom_apply]
    exact IsLocalization.map_units R_S s

private theorem localizeTruncAlgHom_algebraMap (S : Submonoid R) [IsLocalization S R_S]
    (D : HasseSchmidtGroup k m R) (r : R) :
    localizeTruncAlgHom (R_S := R_S) S D (algebraMap R R_S r) =
      AdjoinRoot.truncMapAlgHom (m + 1) (IsScalarTower.toAlgHom k R R_S) (D.toTruncAlgHom r) :=
  liftLocalizationAlgHom_algebraMap S _ _ r

private theorem truncCoeff_zero_localizeTruncAlgHom (S : Submonoid R) [IsLocalization S R_S]
    (D : HasseSchmidtGroup k m R) (z : R_S) :
    AdjoinRoot.truncCoeff (m + 1) 0 (localizeTruncAlgHom (R_S := R_S) S D z) = z := by
  have hzero : ((AdjoinRoot.truncEvalZero (m + 1)).restrictScalars k).comp
      (localizeTruncAlgHom (R_S := R_S) S D) = AlgHom.id k R_S :=
    localization_algHom_ext S fun r ↦ by
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.id_apply,
        localizeTruncAlgHom_algebraMap, AdjoinRoot.truncEvalZero_apply,
        AdjoinRoot.truncCoeff_truncMapAlgHom]
      have h0 : AdjoinRoot.truncCoeff (m + 1) 0 (D.toTruncAlgHom r) = r :=
        (D.truncCoeff_toTruncAlgHom 0 r).trans (D.apply_zero r)
      rw [h0, IsScalarTower.toAlgHom_apply]
  simpa [AdjoinRoot.truncEvalZero_apply] using DFunLike.congr_fun hzero z

/-- Canonical localization group homomorphism `HasseSchmidtGroup k m R →* HasseSchmidtGroup k m R_S`
for any multiplicative submonoid `S : Submonoid R` with `[IsLocalization S R_S]`. -/
noncomputable def localizationHom (S : Submonoid R) [IsLocalization S R_S] :
    HasseSchmidtGroup k m R →* HasseSchmidtGroup k m R_S where
  toFun D := ofTruncAlgHom (localizeTruncAlgHom (R_S := R_S) S D)
    (truncCoeff_zero_localizeTruncAlgHom S D)
  map_one' := by
    apply toTruncAlgHom_injective
    rw [toTruncAlgHom_ofTruncAlgHom, toTruncAlgHom_one]
    refine localization_algHom_ext S fun r ↦ ?_
    rw [localizeTruncAlgHom_algebraMap]
    simp only [toTruncAlgHom_one, IsScalarTower.toAlgHom_apply,
      AdjoinRoot.algebraMap_eq, AdjoinRoot.truncMapAlgHom_of]
  map_mul' D E := by
    apply toTruncAlgHom_injective
    set locD : HasseSchmidtGroup k m R_S :=
      ofTruncAlgHom (localizeTruncAlgHom (R_S := R_S) S D)
        (truncCoeff_zero_localizeTruncAlgHom S D)
    set locE : HasseSchmidtGroup k m R_S :=
      ofTruncAlgHom (localizeTruncAlgHom (R_S := R_S) S E)
        (truncCoeff_zero_localizeTruncAlgHom S E)
    rw [toTruncAlgHom_ofTruncAlgHom, toTruncAlgHom_mul]
    set ι : R →ₐ[k] R_S := IsScalarTower.toAlgHom k R R_S
    have hintertwine :
        locD.toTruncEnd.comp (AdjoinRoot.truncMapAlgHom (m + 1) ι) =
          (AdjoinRoot.truncMapAlgHom (m + 1) ι).comp D.toTruncEnd := by
      refine adjoinRoot_algHom_ext (fun a ↦ ?_) ?_
      · simp only [AlgHom.comp_apply, AdjoinRoot.truncMapAlgHom_of, toTruncEnd_of, locD, ι,
          toTruncAlgHom_ofTruncAlgHom, IsScalarTower.toAlgHom_apply, localizeTruncAlgHom_algebraMap]
      · simp only [AlgHom.comp_apply, AdjoinRoot.truncMapAlgHom_root, toTruncEnd_root]
    refine localization_algHom_ext S fun r ↦ ?_
    rw [localizeTruncAlgHom_algebraMap, toTruncAlgHom_mul, AlgHom.comp_apply, AlgHom.comp_apply]
    have hE : locE.toTruncAlgHom (algebraMap R R_S r) =
        AdjoinRoot.truncMapAlgHom (m + 1) ι (E.toTruncAlgHom r) := by
      simp only [locE, ι, toTruncAlgHom_ofTruncAlgHom, localizeTruncAlgHom_algebraMap]
    rw [hE, ← AlgHom.comp_apply locD.toTruncEnd, hintertwine, AlgHom.comp_apply]

/-- Compatibility of `localizationHom S D` with `algebraMap R R_S`. -/
@[simp, grind =]
theorem localizationHom_algebraMap (S : Submonoid R) [IsLocalization S R_S]
    (D : HasseSchmidtGroup k m R) (i : Fin (m + 1)) (r : R) :
    localizationHom (R_S := R_S) S D i (algebraMap R R_S r) = algebraMap R R_S (D i r) := by
  change AdjoinRoot.truncCoeff (m + 1) i
      (localizeTruncAlgHom (R_S := R_S) S D (algebraMap R R_S r)) = _
  rw [localizeTruncAlgHom_algebraMap, AdjoinRoot.truncCoeff_truncMapAlgHom,
    truncCoeff_toTruncAlgHom, IsScalarTower.toAlgHom_apply]

end Localization

section SmoothLifting

variable {k T : Type*} [CommRing k] [CommRing T] [Algebra k T] {m n : ℕ}

private theorem root_pow_succ_mem_span {A : Type*} [CommRing A] (m : ℕ) (r : A) (j : ℕ) :
    algebraMap A (AdjoinRoot ((X : A[X]) ^ (m + 1))) r *
      AdjoinRoot.root ((X : A[X]) ^ (m + 1)) ^ (j + 1) ∈
      Ideal.span {AdjoinRoot.root ((X : A[X]) ^ (m + 1))} := by
  set rt : AdjoinRoot ((X : A[X]) ^ (m + 1)) := AdjoinRoot.root ((X : A[X]) ^ (m + 1))
  have hpow : rt ^ (j + 1) = rt * rt ^ j := pow_succ' rt j
  rw [hpow, ← mul_assoc, mul_comm _ rt, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self rt)

/-- On a formally smooth `k`-algebra `T`, every length-`n` normalized Hasse–Schmidt derivation
lifts to length `m` for `n ≤ m`. -/
theorem exists_lift_of_formallySmooth [FormallySmooth k T] (h : n ≤ m)
    (D : HasseSchmidtGroup k n T) :
    ∃ E : HasseSchmidtGroup k m T, truncHom h E = D := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, Subsingleton.elim _ _⟩
  · let S := AdjoinRoot ((X : T[X]) ^ (m + 1))
    let B₀ := AdjoinRoot ((X : T[X]) ^ (n + 1))
    let q : S →ₐ[k] B₀ := (AdjoinRoot.truncQuot (Nat.succ_le_succ h)).restrictScalars k
    have hq_surj : Function.Surjective q := AdjoinRoot.truncQuot_surjective (Nat.succ_le_succ h)
    have hq_nil : IsNilpotent (RingHom.ker (q : S →+* B₀)) := by
      refine ⟨m + 1, ?_⟩
      rw [Ideal.zero_eq_bot, eq_bot_iff]
      have hle : RingHom.ker (q : S →+* B₀) ≤
          Ideal.span {AdjoinRoot.root ((X : T[X]) ^ (m + 1))} := by
        intro u hu
        have h0 : AdjoinRoot.truncCoeff (m + 1) 0 u = 0 := by
          rw [← AdjoinRoot.truncCoeff_truncQuot_of_lt (Nat.succ_le_succ h) (by omega)]
          have hu' : AdjoinRoot.truncQuot (Nat.succ_le_succ h) u = 0 := hu
          rw [hu', map_zero]
        rw [AdjoinRoot.eq_sum_truncCoeff m u]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        cases j using Fin.cases with
        | zero => simp [h0]
        | succ j' => exact root_pow_succ_mem_span m _ j'
      refine (Ideal.pow_right_mono hle (m + 1)).trans ?_
      rw [Ideal.span_singleton_pow, AdjoinRoot.root_pow_eq_zero_of_le (le_refl (m + 1)),
        Ideal.span_singleton_eq_bot.mpr rfl]
    let ψ : T →ₐ[k] S := FormallySmooth.liftOfSurjective D.toTruncAlgHom q hq_surj hq_nil
    have hcomp : q.comp ψ = D.toTruncAlgHom :=
      FormallySmooth.comp_liftOfSurjective D.toTruncAlgHom q hq_surj hq_nil
    have hψ0 : ∀ t : T, AdjoinRoot.truncCoeff (m + 1) 0 (ψ t) = t := fun t ↦ by
      rw [← AdjoinRoot.truncCoeff_truncQuot_of_lt (Nat.succ_le_succ h) (by omega)]
      have ht : q (ψ t) = D.toTruncAlgHom t := DFunLike.congr_fun hcomp t
      change AdjoinRoot.truncCoeff (n + 1) 0 (q (ψ t)) = t
      rw [ht]
      exact (D.truncCoeff_toTruncAlgHom 0 t).trans (D.apply_zero t)
    refine ⟨ofTruncAlgHom ψ hψ0, ?_⟩
    ext i t
    rw [truncHom_apply, ofTruncAlgHom_apply]
    have hi : (i : ℕ) < n + 1 := i.isLt
    have hcoeff := congrArg (AdjoinRoot.truncCoeff (n + 1) i) (DFunLike.congr_fun hcomp t)
    change AdjoinRoot.truncCoeff (n + 1) i (AdjoinRoot.truncQuot (Nat.succ_le_succ h) (ψ t)) =
      AdjoinRoot.truncCoeff (n + 1) i (D.toTruncAlgHom t) at hcoeff
    rw [AdjoinRoot.truncCoeff_truncQuot_of_lt (Nat.succ_le_succ h) hi,
      D.truncCoeff_toTruncAlgHom i t] at hcoeff
    exact hcoeff

/-- Let `T` be a formally smooth `k`-algebra and `I : Ideal T`. Every normalized length-`m`
Hasse–Schmidt derivation `D` on `T ⧸ I` lifts to `E : HasseSchmidtGroup k m T` commuting with the
quotient map `Ideal.Quotient.mk I`. -/
theorem exists_quotient_lift_of_formallySmooth [FormallySmooth k T] (I : Ideal T)
    (D : HasseSchmidtGroup k m (T ⧸ I)) :
    ∃ E : HasseSchmidtGroup k m T,
      ∀ (i : Fin (m + 1)) (t : T),
        Ideal.Quotient.mk I (E i t) = D i (Ideal.Quotient.mk I t) := by
  let π : T →ₐ[k] T ⧸ I := Ideal.Quotient.mkₐ k I
  let S := AdjoinRoot ((X : T[X]) ^ (m + 1))
  let B₀ := AdjoinRoot ((X : (T ⧸ I)[X]) ^ (m + 1))
  let ε₀ : B₀ →ₐ[k] T ⧸ I := (AdjoinRoot.truncEvalZero (m + 1)).restrictScalars k
  let P : Subalgebra k (T × B₀) :=
    { carrier := { p | π p.1 = ε₀ p.2 }
      mul_mem' {a b} ha hb := by
        change π (a.1 * b.1) = ε₀ (a.2 * b.2)
        rw [map_mul, map_mul, ha, hb]
      one_mem' := by
        change π 1 = ε₀ 1
        rw [map_one, map_one]
      add_mem' {a b} ha hb := by
        change π (a.1 + b.1) = ε₀ (a.2 + b.2)
        rw [map_add, map_add, ha, hb]
      zero_mem' := by
        change π 0 = ε₀ 0
        rw [map_zero, map_zero]
      algebraMap_mem' c := by
        change π (algebraMap k T c) = ε₀ (algebraMap k B₀ c)
        rw [π.commutes c, ε₀.commutes c] }
  let q : S →ₐ[k] P :=
    AlgHom.codRestrict
      (((AdjoinRoot.truncEvalZero (m + 1)).restrictScalars k).prod
        (AdjoinRoot.truncMapAlgHom (m + 1) π))
      P fun u ↦ by
        change π (AdjoinRoot.truncEvalZero (m + 1) u) =
          AdjoinRoot.truncEvalZero (m + 1) (AdjoinRoot.truncMapAlgHom (m + 1) π u)
        rw [AdjoinRoot.truncEvalZero_apply, AdjoinRoot.truncEvalZero_apply,
          AdjoinRoot.truncCoeff_truncMapAlgHom]
  have hq_surj : Function.Surjective q := by
    rintro ⟨⟨t, w⟩, htw⟩
    have htw' : π t = AdjoinRoot.truncCoeff (m + 1) 0 w := by
      change π t = AdjoinRoot.truncEvalZero (m + 1) w at htw
      rwa [AdjoinRoot.truncEvalZero_apply] at htw
    choose lift_fn hlift_fn using Ideal.Quotient.mk_surjective (I := I)
    let coeff_fn : Fin (m + 1) → T :=
      Fin.cases t (fun j ↦ lift_fn (AdjoinRoot.truncCoeff (m + 1) j.succ w))
    let u : S := (AdjoinRoot.truncEquivPi m).symm coeff_fn
    refine ⟨u, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change AdjoinRoot.truncEvalZero (m + 1) u = t
      rw [AdjoinRoot.truncEvalZero_apply]
      have hu0 := AdjoinRoot.truncEquivPi_apply m u 0
      rw [LinearEquiv.apply_symm_apply] at hu0
      exact hu0.symm
    · change AdjoinRoot.truncMapAlgHom (m + 1) π u = w
      refine AdjoinRoot.trunc_ext fun i hi ↦ ?_
      rw [AdjoinRoot.truncCoeff_truncMapAlgHom, ← AdjoinRoot.truncEquivPi_apply m u ⟨i, hi⟩,
        LinearEquiv.apply_symm_apply]
      cases hfin : (⟨i, hi⟩ : Fin (m + 1)) using Fin.cases with
      | zero =>
        have hi0 : i = 0 := congrArg Fin.val hfin
        subst hi0
        exact htw'
      | succ j =>
        have hij : i = j + 1 := congrArg Fin.val hfin
        subst hij
        exact hlift_fn _
  have hq_nil : IsNilpotent (RingHom.ker (q : S →+* P)) := by
    refine ⟨m + 1, ?_⟩
    rw [Ideal.zero_eq_bot, eq_bot_iff]
    have hle : RingHom.ker (q : S →+* P) ≤ Ideal.span {AdjoinRoot.root ((X : T[X]) ^ (m + 1))} := by
      intro u hu
      have h0 : AdjoinRoot.truncCoeff (m + 1) 0 u = 0 := by
        have hu1 : (q u).1.1 = 0 := congrArg (Prod.fst ∘ Subtype.val) hu
        change AdjoinRoot.truncEvalZero (m + 1) u = 0 at hu1
        rwa [AdjoinRoot.truncEvalZero_apply] at hu1
      rw [AdjoinRoot.eq_sum_truncCoeff m u]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      cases j using Fin.cases with
      | zero => simp [h0]
      | succ j' => exact root_pow_succ_mem_span m _ j'
    refine (Ideal.pow_right_mono hle (m + 1)).trans ?_
    rw [Ideal.span_singleton_pow, AdjoinRoot.root_pow_eq_zero_of_le (le_refl (m + 1)),
      Ideal.span_singleton_eq_bot.mpr rfl]
  let f : T →ₐ[k] P :=
    AlgHom.codRestrict ((AlgHom.id k T).prod (D.toTruncAlgHom.comp π)) P fun t ↦ by
      change π t = AdjoinRoot.truncEvalZero (m + 1) (D.toTruncAlgHom (π t))
      exact (D.truncEvalZero_toTruncAlgHom (π t)).symm
  let ψ : T →ₐ[k] S := FormallySmooth.liftOfSurjective f q hq_surj hq_nil
  have hcomp : q.comp ψ = f := FormallySmooth.comp_liftOfSurjective f q hq_surj hq_nil
  have hψ0 : ∀ t : T, AdjoinRoot.truncCoeff (m + 1) 0 (ψ t) = t := fun t ↦ by
    have ht : (q (ψ t)).1.1 = (f t).1.1 := congrArg (Prod.fst ∘ Subtype.val)
      (DFunLike.congr_fun hcomp t)
    change AdjoinRoot.truncEvalZero (m + 1) (ψ t) = t at ht
    rwa [AdjoinRoot.truncEvalZero_apply] at ht
  refine ⟨ofTruncAlgHom ψ hψ0, fun i t ↦ ?_⟩
  have ht : (q (ψ t)).1.2 = (f t).1.2 := congrArg (Prod.snd ∘ Subtype.val)
    (DFunLike.congr_fun hcomp t)
  change AdjoinRoot.truncMapAlgHom (m + 1) π (ψ t) = D.toTruncAlgHom (π t) at ht
  have hcoeff := congrArg (AdjoinRoot.truncCoeff (m + 1) i) ht
  rw [AdjoinRoot.truncCoeff_truncMapAlgHom, D.truncCoeff_toTruncAlgHom] at hcoeff
  exact hcoeff

end SmoothLifting

end HasseSchmidtGroup

/-- Positive-characteristic strict-inclusion witness: on
$R = \mathbb{F}_2[X]/(X^2)$, $\mathrm{Der}_{\mathbb{F}_2}^2(R) < \mathrm{Der}_{\mathbb{F}_2}^1(R)$
because $\partial/\partial X \in \mathrm{Der}_{\mathbb{F}_2}^1(R)$ cannot extend to length $2$. -/
theorem integrableDerivSubmodule_two_lt_one_zmodTwo_sq :
    integrableDerivSubmodule (ZMod 2) 2 (AdjoinRoot ((X : (ZMod 2)[X]) ^ 2)) <
      integrableDerivSubmodule (ZMod 2) 1 (AdjoinRoot ((X : (ZMod 2)[X]) ^ 2)) := by
  let R := AdjoinRoot ((X : (ZMod 2)[X]) ^ 2)
  let ε : R := AdjoinRoot.root ((X : (ZMod 2)[X]) ^ 2)
  have hε_sq : ε * ε = 0 := by
    simpa [pow_two] using (AdjoinRoot.root_pow_eq_zero_of_le (R := ZMod 2) (le_refl 2))
  have htwo_R : ∀ x : R, x + x = 0 := fun x ↦ by
    have h2 : ((2 : ZMod 2) : R) = 0 := by
      have : (2 : ZMod 2) = 0 := by decide
      simp [this]
    calc
      x + x = ((2 : ℕ) : R) * x := (two_mul x).symm
      _ = ((2 : ZMod 2) : R) * x := by norm_cast
      _ = 0 := by rw [h2, zero_mul]
  let δ : AdjoinRoot ((X : R[X]) ^ 2) := AdjoinRoot.root ((X : R[X]) ^ 2)
  have hδ_sq : δ * δ = 0 := by
    simpa [pow_two] using (AdjoinRoot.root_pow_eq_zero_of_le (R := R) (le_refl 2))
  set u₀ : AdjoinRoot ((X : R[X]) ^ 2) := AdjoinRoot.of ((X : R[X]) ^ 2) ε + δ
  have hu₀_sq : u₀ ^ 2 = 0 := by
    have hε0 : AdjoinRoot.of ((X : R[X]) ^ 2) ε * AdjoinRoot.of ((X : R[X]) ^ 2) ε = 0 := by
      rw [← map_mul, hε_sq, map_zero]
    have h2ε : AdjoinRoot.of ((X : R[X]) ^ 2) ε + AdjoinRoot.of ((X : R[X]) ^ 2) ε = 0 := by
      rw [← map_add, htwo_R, map_zero]
    calc
      u₀ ^ 2 = (AdjoinRoot.of ((X : R[X]) ^ 2) ε + δ) *
          (AdjoinRoot.of ((X : R[X]) ^ 2) ε + δ) := pow_two u₀
      _ = AdjoinRoot.of ((X : R[X]) ^ 2) ε * AdjoinRoot.of ((X : R[X]) ^ 2) ε +
          (AdjoinRoot.of ((X : R[X]) ^ 2) ε + AdjoinRoot.of ((X : R[X]) ^ 2) ε) * δ +
          δ * δ := by ring
      _ = 0 := by rw [hε0, h2ε, hδ_sq, zero_mul, add_zero, add_zero]
  let ψ : R →ₐ[ZMod 2] AdjoinRoot ((X : R[X]) ^ 2) :=
    AdjoinRoot.liftAlgHom ((X : (ZMod 2)[X]) ^ 2)
      (Algebra.ofId (ZMod 2) (AdjoinRoot ((X : R[X]) ^ 2))) u₀
      (by
        rw [Polynomial.eval₂_pow, Polynomial.eval₂_X]
        exact hu₀_sq)
  have hψ0 : ∀ r : R, AdjoinRoot.truncCoeff 2 0 (ψ r) = r := by
    have hhom : ((AdjoinRoot.truncEvalZero 2).restrictScalars (ZMod 2)).comp ψ =
        AlgHom.id (ZMod 2) R := by
      refine HasseSchmidtGroup.adjoinRoot_algHom_ext (fun c ↦ ?_) ?_
      · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, ψ,
          AdjoinRoot.liftAlgHom_of, Algebra.ofId_apply,
          IsScalarTower.algebraMap_apply (ZMod 2) R (AdjoinRoot ((X : R[X]) ^ 2)),
          AdjoinRoot.truncEvalZero_apply, AdjoinRoot.truncCoeff_algebraMap]
        rfl
      · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, ψ, u₀, ε, δ,
          AdjoinRoot.liftAlgHom_root, AdjoinRoot.truncEvalZero_apply, map_add,
          AdjoinRoot.truncCoeff_of, AdjoinRoot.truncCoeff_root]
        change AdjoinRoot.root ((X : (ZMod 2)[X]) ^ 2) + 0 =
          AdjoinRoot.root ((X : (ZMod 2)[X]) ^ 2)
        exact add_zero _
    intro r
    simpa [AdjoinRoot.truncEvalZero_apply] using DFunLike.congr_fun hhom r
  let D₁ : HasseSchmidtGroup (ZMod 2) 1 R := HasseSchmidtGroup.ofTruncAlgHom ψ hψ0
  let dX : Derivation (ZMod 2) R R := D₁.firstDeriv le_rfl
  have hdX_eps : dX ε = 1 := by
    change AdjoinRoot.truncCoeff 2 1 (ψ ε) = 1
    have hψε : ψ ε = u₀ := AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [hψε]
    simp [u₀, δ, AdjoinRoot.truncCoeff_of, AdjoinRoot.truncCoeff_root]
  refine lt_of_le_of_ne (integrableDerivSubmodule_antitone (by decide : 1 ≤ 2)) ?_
  intro heq
  have hd_mem : dX ∈ integrableDerivSubmodule (ZMod 2) 2 R := by
    rw [heq, integrableDerivSubmodule_one]
    trivial
  obtain ⟨E, hE⟩ := (mem_integrableDerivSubmodule_iff (by decide : 1 ≤ 2)).mp hd_mem
  have hE1 : E ⟨1, by decide⟩ ε = 1 := by
    simpa [HasseSchmidtGroup.firstDeriv_apply, hdX_eps] using DFunLike.congr_fun hE ε
  have hmul := E.apply_mul ⟨2, by decide⟩ ε ε
  rw [hε_sq, map_zero] at hmul
  have hset : finAntidiag 2 ⟨2, by decide⟩ =
      {(0, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, 0)} := by decide
  rw [hset] at hmul
  have hsum3 :
      (∑ pq ∈ ({(0, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, 0)} :
          Finset (Fin 3 × Fin 3)), E pq.1 ε * E pq.2 ε) =
        E 0 ε * E ⟨2, by decide⟩ ε +
          (E ⟨1, by decide⟩ ε * E ⟨1, by decide⟩ ε + E ⟨2, by decide⟩ ε * E 0 ε) := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [hsum3, E.apply_zero, hE1, one_mul, mul_comm (E ⟨2, by decide⟩ ε) ε, ← add_assoc,
    add_comm (ε * E ⟨2, by decide⟩ ε) 1, add_assoc, htwo_R, add_zero] at hmul
  have h01 : (0 : ZMod 2) = 1 := by
    simpa [AdjoinRoot.truncCoeff_one] using congrArg (AdjoinRoot.truncCoeff 2 0) hmul
  exact zero_ne_one h01

end Algebra
