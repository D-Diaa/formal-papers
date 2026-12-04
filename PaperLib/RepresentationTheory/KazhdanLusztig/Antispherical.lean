module

public import PaperLib.RepresentationTheory.KazhdanLusztig.Defs.HeckeGenerator
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.GroupTheory.Coxeter.Bruhat
public import TauCeti.GroupTheory.Perm.Coxeter

import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Deodhar Parabolic Iwahori--Hecke Modules and $p$-Canonical Basis Transitions

This module develops Deodhar's parabolic, antispherical, and spherical left Iwahori--Hecke
representations on minimal coset representatives of standard parabolic subgroups of an arbitrary
Coxeter system, proves Deodhar's action formulas, empty-parabolic conjugation to
`CoxeterSystem.heckeLeftMul`, and Deodhar's quadratic Hecke relation, and establishes the algebraic
and Bruhat-order theory of antispherical $p$-canonical transition matrices over
`LaurentPolynomial ℤ`:

1. **Minimal coset representatives and Bruhat order (`CoxeterSystem.MinCosetRep`)**: the subtype
   $W^J = \{u \in W \mid u \text{ is minimal in } u W_J\}$ equipped with its identity representative
   `CoxeterSystem.minCosetRepOne`, empty-parabolic equivalence `CoxeterSystem.minCosetRepEmptyEquiv`
   with $W$, and induced Bruhat partial order `CoxeterSystem.instPartialOrderMinCosetRep`.
2. **Deodhar parabolic, antispherical, and spherical Hecke operators
   (`CoxeterSystem.parabolicHeckeLeftMul`, `CoxeterSystem.antisphericalLeftMul`,
   `CoxeterSystem.sphericalLeftMul`)**: unified `R`-linear endomorphisms on
   `cs.MinCosetRep J →₀ R` parameterized by quadratic scalar `c` and parabolic eigenvalue `e`,
   explicit evaluations in all three Deodhar cases (left ascent in $W^J$, left descent in
   $W^J$, and non-minimal product), action on the identity coset vector for $i \in J$, canonical
   conjugation to `CoxeterSystem.heckeLeftMul` when $J = \emptyset$, and Deodhar's quadratic
   relation $T_i^2 = c T_i + 1$ when $e^2 = c e + 1$ (for $e = -v^{-1}$ and $e = v$).
3. **Antispherical Kazhdan--Lusztig vs $p$-canonical transition matrices
   (`IsPCanonicalTransition`)**: Bruhat-unitriangular, Laurent bar-invariant, coefficientwise
   non-negative matrices over `LaurentPolynomial ℤ`, closure under identity and matrix
   multiplication, diagonal coefficient rigidity, characterization $M = 1 \iff \forall y < u,\;
   M_{y, u} = 0$, and nontrivial positive and negative witnesses.

## Main declarations

* `CoxeterSystem.MinCosetRep`, `CoxeterSystem.minCosetRepOne`,
  `CoxeterSystem.isMinimalCosetRep_empty`, `CoxeterSystem.minCosetRepEmptyEquiv`,
  `CoxeterSystem.instPartialOrderMinCosetRep`: minimal left-coset representatives $W^J$ and their
  induced Bruhat partial order.
* `CoxeterSystem.parabolicHeckeLeftMul`, `CoxeterSystem.antisphericalLeftMul`,
  `CoxeterSystem.sphericalLeftMul`: Deodhar's parabolic, antispherical ($e = -v^{-1}$), and
  spherical ($e = v$) Iwahori--Hecke operators on `cs.MinCosetRep J →₀ R`.
* `CoxeterSystem.parabolicHeckeLeftMul_single_of_ascent`,
  `CoxeterSystem.parabolicHeckeLeftMul_single_of_descent`,
  `CoxeterSystem.parabolicHeckeLeftMul_single_of_not_minimal`: evaluations in Deodhar's
  three cases, together with specializations to `antisphericalLeftMul` and `sphericalLeftMul`.
* `CoxeterSystem.not_isMinimalCosetRep_simple_mul_one_of_mem`,
  `CoxeterSystem.antisphericalLeftMul_minCosetRepOne_of_mem`,
  `CoxeterSystem.sphericalLeftMul_minCosetRepOne_of_mem`: parabolic eigen-action on the identity
  coset vector for $i \in J$.
* `CoxeterSystem.minCosetRepEmptyLinearEquiv`, `CoxeterSystem.parabolicHeckeLeftMul_empty_conj`:
  canonical linear conjugation of `parabolicHeckeLeftMul ∅ c e i` to `heckeLeftMul c i`.
* `CoxeterSystem.parabolicHeckeLeftMul_mul_self`, `CoxeterSystem.antisphericalLeftMul_mul_self`,
  `CoxeterSystem.sphericalLeftMul_mul_self`,
  `CoxeterSystem.isHeckeQuadraticGen_antisphericalLeftMul`,
  `CoxeterSystem.isHeckeQuadraticGen_sphericalLeftMul`: Deodhar's quadratic Hecke relation and
  `IsHeckeQuadraticGen` bridges.
* `IsPCanonicalTransition`, `IsPCanonicalTransition.one`, `IsPCanonicalTransition.mul`,
  `IsPCanonicalTransition.coeff_diag_zero`, `IsPCanonicalTransition.eq_one_iff_forall_lt_eq_zero`:
  antispherical $p$-canonical transition matrices and Bruhat unitriangularity rigidity.
-/

@[expose] public section

namespace CoxeterSystem

section MinCosetRepAndBruhat

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The type $W^J$ of minimal-length left-coset representatives of the standard parabolic subgroup
`cs.parabolic J` in $W$. -/
abbrev MinCosetRep (J : Set B) : Type _ :=
  {u : W // cs.IsMinimalCosetRep J u}

/-- The identity element $1 \in W$ packaged as a minimal coset representative in $W^J$. -/
def minCosetRepOne (J : Set B) : cs.MinCosetRep J :=
  ⟨1, cs.isMinimalCosetRep_one J⟩

/-- The underlying Coxeter group element of `cs.minCosetRepOne J` is `1`. -/
@[simp, grind =]
theorem coe_minCosetRepOne (J : Set B) : ((cs.minCosetRepOne J : cs.MinCosetRep J) : W) = 1 := rfl

/-- Every element of $W$ is a minimal coset representative with respect to the empty parabolic set
$\emptyset \subseteq B$. -/
theorem isMinimalCosetRep_empty (w : W) : cs.IsMinimalCosetRep (∅ : Set B) w := by simp

/-- Canonical bijection between $W^\emptyset$ (`cs.MinCosetRep ∅`) and $W$. -/
def minCosetRepEmptyEquiv : cs.MinCosetRep (∅ : Set B) ≃ W where
  toFun u := u.1
  invFun w := ⟨w, cs.isMinimalCosetRep_empty w⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `cs.minCosetRepEmptyEquiv` projects to the underlying element of `W`. -/
@[simp, grind =]
theorem minCosetRepEmptyEquiv_apply (u : cs.MinCosetRep (∅ : Set B)) :
    cs.minCosetRepEmptyEquiv u = u.1 := rfl

/-- Inverse evaluation of `cs.minCosetRepEmptyEquiv` wraps `w : W` into `cs.MinCosetRep ∅`. -/
@[simp, grind =]
theorem minCosetRepEmptyEquiv_symm_apply (w : W) :
    cs.minCosetRepEmptyEquiv.symm w = ⟨w, cs.isMinimalCosetRep_empty w⟩ := rfl

/-- Induced Bruhat partial order on `cs.MinCosetRep J`, defined by $u \le w \iff
\mathrm{BruhatLE}(u, w)$ in $W$. -/
instance instPartialOrderMinCosetRep (J : Set B) : PartialOrder (cs.MinCosetRep J) :=
  @Subtype.partialOrder W cs.bruhatPartialOrder (cs.IsMinimalCosetRep J)

/-- Characterization of the Bruhat order `u ≤ w` on `cs.MinCosetRep J` via `cs.BruhatLE`. -/
@[simp, grind =]
theorem minCosetRep_le_iff {J : Set B} {u w : cs.MinCosetRep J} :
    u ≤ w ↔ cs.BruhatLE u.1 w.1 := by
  rw [← cs.bruhatPartialOrder_le]
  rfl

/-- Characterization of the strict Bruhat order `u < w` on `cs.MinCosetRep J`. -/
@[simp, grind =]
theorem minCosetRep_lt_iff {J : Set B} {u w : cs.MinCosetRep J} :
    u < w ↔ cs.BruhatLE u.1 w.1 ∧ u.1 ≠ w.1 := by
  rw [lt_iff_le_and_ne, minCosetRep_le_iff, ne_eq, Subtype.ext_iff]

/-- The identity representative `cs.minCosetRepOne J` is the least element of `cs.MinCosetRep J`
under the Bruhat partial order. -/
theorem minCosetRepOne_le {J : Set B} (u : cs.MinCosetRep J) : cs.minCosetRepOne J ≤ u :=
  cs.minCosetRep_le_iff.mpr (cs.one_bruhatLE u.1)

/-- An element of `cs.MinCosetRep J` lies below `cs.minCosetRepOne J` iff it equals
`cs.minCosetRepOne J`. -/
theorem le_minCosetRepOne_iff {J : Set B} {u : cs.MinCosetRep J} :
    u ≤ cs.minCosetRepOne J ↔ u = cs.minCosetRepOne J := by
  rw [minCosetRep_le_iff, coe_minCosetRepOne, cs.bruhatLE_one_iff, Subtype.ext_iff,
    coe_minCosetRepOne]

/-- Left multiplication by $s_i$ along a left ascent in $W^J$ strictly increases in the induced
Bruhat partial order on `cs.MinCosetRep J`. -/
theorem lt_simple_mul_of_not_isLeftDescent {J : Set B} {u : cs.MinCosetRep J} {i : B}
    (hi : ¬ cs.IsLeftDescent u.1 i) (hmin : cs.IsMinimalCosetRep J (cs.simple i * u.1)) :
    u < ⟨cs.simple i * u.1, hmin⟩ := by
  rw [minCosetRep_lt_iff]
  have hlen : cs.length u.1 < cs.length (cs.simple i * u.1) := by
    rw [cs.not_isLeftDescent_iff.mp hi]
    exact Nat.lt_succ_self _
  exact ⟨(cs.bruhatStep_simple_mul i hlen).bruhatLE, fun heq ↦ hlen.ne (congrArg cs.length heq)⟩

/-- For every $i \in J$, multiplying the identity coset representative on the left by $s_i$ leaves
$W^J$: $\neg \mathrm{IsMinimalCosetRep}_J(s_i \cdot 1)$. -/
theorem not_isMinimalCosetRep_simple_mul_one_of_mem {J : Set B} {i : B} (hi : i ∈ J) :
    ¬ cs.IsMinimalCosetRep J (cs.simple i * (cs.minCosetRepOne J).1) := by
  rw [coe_minCosetRepOne, mul_one, cs.isMinimalCosetRep_iff]
  intro h
  refine h i hi ?_
  rw [cs.isRightDescent_iff, cs.simple_mul_simple_self, cs.length_one, cs.length_simple]

end MinCosetRepAndBruhat

section ParabolicHeckeOperators

open Finsupp

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Deodhar's parabolic left Hecke operator $T_i$ on the free $R$-module `cs.MinCosetRep J →₀ R`
with quadratic coefficient $c \in R$ and parabolic eigenvalue $e \in R$: on the basis vector
$N_u = \mathrm{single}(u, 1)$ ($u \in W^J$), it sends $N_u \mapsto N_{s_i u}$ when $s_i u \in W^J$
and $\ell(s_i u) > \ell(u)$, $N_u \mapsto c N_u + N_{s_i u}$ when $s_i u \in W^J$ and
$\ell(s_i u) < \ell(u)$, and $N_u \mapsto e N_u$ when $s_i u \notin W^J$. -/
noncomputable def parabolicHeckeLeftMul (J : Set B) (c e : R) (i : B) :
    Module.End R (cs.MinCosetRep J →₀ R) := by
  classical
  exact linearCombination R fun u ↦
    if hmin : cs.IsMinimalCosetRep J (cs.simple i * u.1) then
      (if cs.IsLeftDescent u.1 i then single u c else 0) +
        single ⟨cs.simple i * u.1, hmin⟩ 1
    else
      single u e

/-- Definitional expansion of `cs.parabolicHeckeLeftMul J c e i` for arbitrary decidability
instances on `cs.IsMinimalCosetRep J` and `cs.IsLeftDescent · i`. -/
theorem parabolicHeckeLeftMul_def (J : Set B) (c e : R) (i : B)
    [DecidablePred (cs.IsMinimalCosetRep J)] [∀ w, Decidable (cs.IsLeftDescent w i)] :
    cs.parabolicHeckeLeftMul J c e i =
      linearCombination R fun u ↦
        if hmin : cs.IsMinimalCosetRep J (cs.simple i * u.1) then
          (if cs.IsLeftDescent u.1 i then single u c else 0) +
            single ⟨cs.simple i * u.1, hmin⟩ 1
        else
          single u e := by
  dsimp only [parabolicHeckeLeftMul]
  congr!

variable {cs}

/-- **Deodhar's parabolic action, left ascent in $W^J$.** When $i$ is not a left descent of $u$ and
$s_i u \in W^J$, `parabolicHeckeLeftMul` maps $\mathrm{single}(u, r)$ to
$\mathrm{single}(\langle s_i u, h_{\min}\rangle, r)$. -/
@[grind =]
theorem parabolicHeckeLeftMul_single_of_ascent {J : Set B} {c e : R} {i : B}
    {u : cs.MinCosetRep J} (hasc : ¬ cs.IsLeftDescent u.1 i)
    (hmin : cs.IsMinimalCosetRep J (cs.simple i * u.1)) (r : R) :
    cs.parabolicHeckeLeftMul J c e i (single u r) = single ⟨cs.simple i * u.1, hmin⟩ r := by
  classical
  have hdite :
      (if h : cs.IsMinimalCosetRep J (cs.simple i * u.1) then
          (if cs.IsLeftDescent u.1 i then single u c else 0) + single ⟨cs.simple i * u.1, h⟩ 1
        else single u e) =
        single ⟨cs.simple i * u.1, hmin⟩ 1 := by
    rw [dite_eq_left_of_eq_true (eq_true hmin)]
    simp [hasc]
  rw [parabolicHeckeLeftMul_def, linearCombination_single, hdite, smul_single, smul_eq_mul,
    mul_one]

/-- **Deodhar's parabolic action, left descent in $W^J$.** When $i$ is a left descent of $u$,
$s_i u$ automatically lies in $W^J$ by `IsMinimalCosetRep.simple_mul_of_isLeftDescent`, and
`parabolicHeckeLeftMul` maps $\mathrm{single}(u, r)$ to
$c \cdot \mathrm{single}(u, r) + \mathrm{single}(\langle s_i u, \dots\rangle, r)$. -/
@[simp, grind =]
theorem parabolicHeckeLeftMul_single_of_descent {J : Set B} {c e : R} {i : B}
    {u : cs.MinCosetRep J} (hi : cs.IsLeftDescent u.1 i) (r : R) :
    cs.parabolicHeckeLeftMul J c e i (single u r) =
      c • single u r +
        single ⟨cs.simple i * u.1, u.2.simple_mul_of_isLeftDescent cs hi⟩ r := by
  classical
  have hmin : cs.IsMinimalCosetRep J (cs.simple i * u.1) :=
    u.2.simple_mul_of_isLeftDescent cs hi
  have hdite :
      (if h : cs.IsMinimalCosetRep J (cs.simple i * u.1) then
          (if cs.IsLeftDescent u.1 i then single u c else 0) + single ⟨cs.simple i * u.1, h⟩ 1
        else single u e) =
        single u c + single ⟨cs.simple i * u.1, hmin⟩ 1 := by
    rw [dite_eq_left_of_eq_true (eq_true hmin)]
    simp [hi]
  rw [parabolicHeckeLeftMul_def, linearCombination_single, hdite, smul_add, smul_single,
    smul_single, smul_single, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm r c]

/-- **Deodhar's parabolic action, non-minimal product.** When $s_i u \notin W^J$,
`parabolicHeckeLeftMul` acts on $\mathrm{single}(u, r)$ by the parabolic scalar $e$. -/
@[grind =]
theorem parabolicHeckeLeftMul_single_of_not_minimal {J : Set B} {c e : R} {i : B}
    {u : cs.MinCosetRep J} (hnot : ¬ cs.IsMinimalCosetRep J (cs.simple i * u.1)) (r : R) :
    cs.parabolicHeckeLeftMul J c e i (single u r) = e • single u r := by
  classical
  have hdite :
      (if h : cs.IsMinimalCosetRep J (cs.simple i * u.1) then
          (if cs.IsLeftDescent u.1 i then single u c else 0) + single ⟨cs.simple i * u.1, h⟩ 1
        else single u e) =
        single u e :=
    dite_eq_right_of_eq_false (eq_false hnot)
  rw [parabolicHeckeLeftMul_def, linearCombination_single, hdite, smul_single, smul_single,
    smul_eq_mul, smul_eq_mul, mul_comm r e]

variable (cs)

/-- For $i \in J$, `parabolicHeckeLeftMul` acts on the identity coset vector
$\mathrm{single}(1_J, r)$ by multiplication by $e$. -/
theorem parabolicHeckeLeftMul_minCosetRepOne_of_mem {J : Set B} (c e : R) {i : B} (hi : i ∈ J)
    (r : R) :
    cs.parabolicHeckeLeftMul J c e i (single (cs.minCosetRepOne J) r) =
      e • single (cs.minCosetRepOne J) r :=
  parabolicHeckeLeftMul_single_of_not_minimal (cs.not_isMinimalCosetRep_simple_mul_one_of_mem hi) r

/-- Canonical $R$-linear isomorphism `(cs.MinCosetRep ∅ →₀ R) ≃ₗ[R] (W →₀ R)` induced by
`CoxeterSystem.minCosetRepEmptyEquiv`. -/
noncomputable def minCosetRepEmptyLinearEquiv :
    (cs.MinCosetRep (∅ : Set B) →₀ R) ≃ₗ[R] (W →₀ R) :=
  Finsupp.domLCongr cs.minCosetRepEmptyEquiv

/-- Forward evaluation of `cs.minCosetRepEmptyLinearEquiv` on a single basis vector. -/
@[simp, grind =]
theorem minCosetRepEmptyLinearEquiv_single (u : cs.MinCosetRep (∅ : Set B)) (r : R) :
    cs.minCosetRepEmptyLinearEquiv (single u r) = single u.1 r := by
  simp [minCosetRepEmptyLinearEquiv]

/-- Inverse evaluation of `cs.minCosetRepEmptyLinearEquiv` on a single basis vector. -/
@[simp, grind =]
theorem minCosetRepEmptyLinearEquiv_symm_single (w : W) (r : R) :
    cs.minCosetRepEmptyLinearEquiv.symm (single w r) =
      single ⟨w, cs.isMinimalCosetRep_empty w⟩ r := by
  simp [minCosetRepEmptyLinearEquiv]

/-- When $J = \emptyset$, Deodhar's parabolic operator `parabolicHeckeLeftMul ∅ c e i` is
canonically conjugate via `minCosetRepEmptyLinearEquiv` to the regular left Hecke operator
`heckeLeftMul c i` (independently of $e$). -/
theorem parabolicHeckeLeftMul_empty_conj (c e : R) (i : B) :
    (cs.minCosetRepEmptyLinearEquiv : (cs.MinCosetRep (∅ : Set B) →₀ R) ≃ₗ[R] (W →₀ R)).conj
        (cs.parabolicHeckeLeftMul (∅ : Set B) c e i) =
      cs.heckeLeftMul c i := by
  refine Finsupp.lhom_ext fun w r ↦ ?_
  rw [LinearEquiv.conj_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, minCosetRepEmptyLinearEquiv_symm_single]
  by_cases hi : cs.IsLeftDescent w i
  · rw [parabolicHeckeLeftMul_single_of_descent hi, map_add, map_smul,
      minCosetRepEmptyLinearEquiv_single, minCosetRepEmptyLinearEquiv_single,
      cs.heckeLeftMul_single_of_isLeftDescent hi]
  · rw [parabolicHeckeLeftMul_single_of_ascent hi (cs.isMinimalCosetRep_empty _),
      minCosetRepEmptyLinearEquiv_single, cs.heckeLeftMul_single_of_not_isLeftDescent hi]

/-- **Deodhar's Quadratic Relation Theorem.** Whenever the parabolic scalar $e \in R$ satisfies the
quadratic relation $e^2 = c e + 1$, the Deodhar parabolic operator $T_i =
\mathrm{parabolicHeckeLeftMul}(J, c, e, i)$ satisfies $T_i^2 = c \cdot T_i + 1$ in
`Module.End R (cs.MinCosetRep J →₀ R)`. -/
theorem parabolicHeckeLeftMul_mul_self (J : Set B) {c e : R} (he : e * e = c * e + 1) (i : B) :
    cs.parabolicHeckeLeftMul J c e i * cs.parabolicHeckeLeftMul J c e i =
      c • cs.parabolicHeckeLeftMul J c e i + 1 := by
  refine Finsupp.lhom_ext fun u r ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
  by_cases hmin : cs.IsMinimalCosetRep J (cs.simple i * u.1)
  · by_cases hi : cs.IsLeftDescent u.1 i
    · have hnot : ¬ cs.IsLeftDescent (cs.simple i * u.1) i :=
        cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hi
      have hmin' : cs.IsMinimalCosetRep J (cs.simple i * (cs.simple i * u.1)) := by
        simpa [cs.simple_mul_simple_cancel_left] using u.2
      have hsub : (⟨cs.simple i * (cs.simple i * u.1), hmin'⟩ : cs.MinCosetRep J) = u :=
        Subtype.ext (cs.simple_mul_simple_cancel_left (w := u.1) i)
      rw [parabolicHeckeLeftMul_single_of_descent hi, map_add, map_smul,
        parabolicHeckeLeftMul_single_of_descent hi,
        parabolicHeckeLeftMul_single_of_ascent hnot hmin', hsub]
    · have hi' : cs.IsLeftDescent (cs.simple i * u.1) i := by
        rwa [cs.isLeftDescent_iff_not_isLeftDescent_mul, cs.simple_mul_simple_cancel_left]
      have hsub : (⟨cs.simple i * (cs.simple i * u.1),
          hmin.simple_mul_of_isLeftDescent cs hi'⟩ : cs.MinCosetRep J) = u :=
        Subtype.ext (cs.simple_mul_simple_cancel_left (w := u.1) i)
      rw [parabolicHeckeLeftMul_single_of_ascent hi hmin,
        parabolicHeckeLeftMul_single_of_descent hi', hsub]
  · rw [parabolicHeckeLeftMul_single_of_not_minimal hmin, map_smul,
      parabolicHeckeLeftMul_single_of_not_minimal hmin, smul_smul, he, add_smul, one_smul,
      mul_smul]

end CommSemiring

section CommRingUnits

variable {R : Type*} [CommRing R] (J : Set B) (v : Rˣ)

/-- Deodhar's **antispherical left Hecke operator** on `cs.MinCosetRep J →₀ R` at invertible
parameter $v \in R^\times$, defined by specializing `parabolicHeckeLeftMul` to $c = v - v^{-1}$ and
parabolic eigenvalue $e = -v^{-1}$. -/
noncomputable def antisphericalLeftMul (i : B) : Module.End R (cs.MinCosetRep J →₀ R) :=
  cs.parabolicHeckeLeftMul J ((v : R) - ↑v⁻¹) (-(↑v⁻¹ : R)) i

/-- Definitional expansion of `cs.antisphericalLeftMul J v i`. -/
theorem antisphericalLeftMul_def (i : B) :
    cs.antisphericalLeftMul J v i =
      cs.parabolicHeckeLeftMul J ((v : R) - ↑v⁻¹) (-(↑v⁻¹ : R)) i := rfl

/-- Deodhar's **spherical left Hecke operator** on `cs.MinCosetRep J →₀ R` at invertible parameter
$v \in R^\times$, defined by specializing `parabolicHeckeLeftMul` to $c = v - v^{-1}$ and parabolic
eigenvalue $e = v$. -/
noncomputable def sphericalLeftMul (i : B) : Module.End R (cs.MinCosetRep J →₀ R) :=
  cs.parabolicHeckeLeftMul J ((v : R) - ↑v⁻¹) (v : R) i

/-- Definitional expansion of `cs.sphericalLeftMul J v i`. -/
theorem sphericalLeftMul_def (i : B) :
    cs.sphericalLeftMul J v i =
      cs.parabolicHeckeLeftMul J ((v : R) - ↑v⁻¹) (v : R) i := rfl

variable {cs J v}

/-- **Antispherical action, left ascent in $W^J$.** -/
@[grind =]
theorem antisphericalLeftMul_single_of_ascent {i : B} {u : cs.MinCosetRep J}
    (hasc : ¬ cs.IsLeftDescent u.1 i) (hmin : cs.IsMinimalCosetRep J (cs.simple i * u.1))
    (r : R) :
    cs.antisphericalLeftMul J v i (single u r) = single ⟨cs.simple i * u.1, hmin⟩ r := by
  rw [antisphericalLeftMul_def, parabolicHeckeLeftMul_single_of_ascent hasc hmin]

/-- **Antispherical action, left descent in $W^J$.** -/
@[simp, grind =]
theorem antisphericalLeftMul_single_of_descent {i : B} {u : cs.MinCosetRep J}
    (hi : cs.IsLeftDescent u.1 i) (r : R) :
    cs.antisphericalLeftMul J v i (single u r) =
      ((v : R) - ↑v⁻¹) • single u r +
        single ⟨cs.simple i * u.1, u.2.simple_mul_of_isLeftDescent cs hi⟩ r := by
  rw [antisphericalLeftMul_def, parabolicHeckeLeftMul_single_of_descent hi]

/-- **Antispherical action, non-minimal product ($s_i u \notin W^J$).** -/
@[grind =]
theorem antisphericalLeftMul_single_of_not_minimal {i : B} {u : cs.MinCosetRep J}
    (hnot : ¬ cs.IsMinimalCosetRep J (cs.simple i * u.1)) (r : R) :
    cs.antisphericalLeftMul J v i (single u r) = (-(↑v⁻¹ : R)) • single u r := by
  rw [antisphericalLeftMul_def, parabolicHeckeLeftMul_single_of_not_minimal hnot]

/-- **Spherical action, left ascent in $W^J$.** -/
@[grind =]
theorem sphericalLeftMul_single_of_ascent {i : B} {u : cs.MinCosetRep J}
    (hasc : ¬ cs.IsLeftDescent u.1 i) (hmin : cs.IsMinimalCosetRep J (cs.simple i * u.1))
    (r : R) :
    cs.sphericalLeftMul J v i (single u r) = single ⟨cs.simple i * u.1, hmin⟩ r := by
  rw [sphericalLeftMul_def, parabolicHeckeLeftMul_single_of_ascent hasc hmin]

/-- **Spherical action, left descent in $W^J$.** -/
@[simp, grind =]
theorem sphericalLeftMul_single_of_descent {i : B} {u : cs.MinCosetRep J}
    (hi : cs.IsLeftDescent u.1 i) (r : R) :
    cs.sphericalLeftMul J v i (single u r) =
      ((v : R) - ↑v⁻¹) • single u r +
        single ⟨cs.simple i * u.1, u.2.simple_mul_of_isLeftDescent cs hi⟩ r := by
  rw [sphericalLeftMul_def, parabolicHeckeLeftMul_single_of_descent hi]

/-- **Spherical action, non-minimal product ($s_i u \notin W^J$).** -/
@[grind =]
theorem sphericalLeftMul_single_of_not_minimal {i : B} {u : cs.MinCosetRep J}
    (hnot : ¬ cs.IsMinimalCosetRep J (cs.simple i * u.1)) (r : R) :
    cs.sphericalLeftMul J v i (single u r) = (v : R) • single u r := by
  rw [sphericalLeftMul_def, parabolicHeckeLeftMul_single_of_not_minimal hnot]

variable (cs J v)

/-- For $i \in J$, `antisphericalLeftMul` acts on the identity coset vector
$\mathrm{single}(1_J, r)$ by multiplication by $-v^{-1}$. -/
@[simp]
theorem antisphericalLeftMul_minCosetRepOne_of_mem {i : B} (hi : i ∈ J) (r : R) :
    cs.antisphericalLeftMul J v i (single (cs.minCosetRepOne J) r) =
      (-(↑v⁻¹ : R)) • single (cs.minCosetRepOne J) r := by
  rw [antisphericalLeftMul_def, cs.parabolicHeckeLeftMul_minCosetRepOne_of_mem _ _ hi]

/-- For $i \in J$, `sphericalLeftMul` acts on the identity coset vector $\mathrm{single}(1_J, r)$
by multiplication by $v$. -/
@[simp]
theorem sphericalLeftMul_minCosetRepOne_of_mem {i : B} (hi : i ∈ J) (r : R) :
    cs.sphericalLeftMul J v i (single (cs.minCosetRepOne J) r) =
      (v : R) • single (cs.minCosetRepOne J) r := by
  rw [sphericalLeftMul_def, cs.parabolicHeckeLeftMul_minCosetRepOne_of_mem _ _ hi]

/-- **Quadratic relation for Deodhar's antispherical operators:**
$T_i^2 = (v - v^{-1}) T_i + 1$ in `Module.End R (cs.MinCosetRep J →₀ R)`. -/
theorem antisphericalLeftMul_mul_self (i : B) :
    cs.antisphericalLeftMul J v i * cs.antisphericalLeftMul J v i =
      ((v : R) - ↑v⁻¹) • cs.antisphericalLeftMul J v i + 1 :=
  cs.parabolicHeckeLeftMul_mul_self J
    (by simpa using isHeckeQuadraticGen_neg_inv_smul_one (A := R) v) i

/-- **Quadratic relation for Deodhar's spherical operators:**
$T_i^2 = (v - v^{-1}) T_i + 1$ in `Module.End R (cs.MinCosetRep J →₀ R)`. -/
theorem sphericalLeftMul_mul_self (i : B) :
    cs.sphericalLeftMul J v i * cs.sphericalLeftMul J v i =
      ((v : R) - ↑v⁻¹) • cs.sphericalLeftMul J v i + 1 :=
  cs.parabolicHeckeLeftMul_mul_self J (by simpa using isHeckeQuadraticGen_smul_one (A := R) v) i

/-- Deodhar's antispherical operator `cs.antisphericalLeftMul J v i` satisfies
`IsHeckeQuadraticGen v`. -/
theorem isHeckeQuadraticGen_antisphericalLeftMul (i : B) :
    IsHeckeQuadraticGen v (cs.antisphericalLeftMul J v i) :=
  (isHeckeQuadraticGen_iff v _).mpr (cs.antisphericalLeftMul_mul_self J v i)

/-- Deodhar's spherical operator `cs.sphericalLeftMul J v i` satisfies `IsHeckeQuadraticGen v`. -/
theorem isHeckeQuadraticGen_sphericalLeftMul (i : B) :
    IsHeckeQuadraticGen v (cs.sphericalLeftMul J v i) :=
  (isHeckeQuadraticGen_iff v _).mpr (cs.sphericalLeftMul_mul_self J v i)

end CommRingUnits

end ParabolicHeckeOperators

end CoxeterSystem

section PCanonicalTransitions

/-- Predicate asserting that a square matrix $M \in M_P(\mathbb{Z}[v, v^{-1}])$ indexed by a
partially ordered type $P$ (such as a finite Bruhat interval or parabolic quotient
`cs.MinCosetRep J`) is an **antispherical $p$-canonical transition matrix**, satisfying:
1. diagonal unity $M_{u, u} = 1$,
2. Bruhat upper-triangularity $M_{y, u} = 0$ whenever $y \not\le u$,
3. Laurent bar-invariance $\overline{M_{y, u}} = M_{y, u}$ under $v \mapsto v^{-1}$, and
4. coefficientwise non-negativity $[v^d] M_{y, u} \ge 0$ for all $d \in \mathbb{Z}$. -/
structure IsPCanonicalTransition {P : Type*} [PartialOrder P]
    (M : Matrix P P (LaurentPolynomial ℤ)) : Prop where
  /-- Diagonal entries equal $1$. -/
  diag_eq_one : ∀ u : P, M u u = 1
  /-- Entries vanish outside the partial order relation $y \le u$. -/
  eq_zero_of_not_le : ∀ {y u : P}, ¬ (y ≤ u) → M y u = 0
  /-- Every entry is invariant under the Laurent bar involution `LaurentPolynomial.invert`. -/
  invert_eq_self : ∀ y u : P, LaurentPolynomial.invert (M y u) = M y u
  /-- Every Laurent coefficient of every entry is non-negative. -/
  coeff_nonneg : ∀ (y u : P) (d : ℤ), 0 ≤ (M y u).coeff d

/-- Componentwise characterization of `IsPCanonicalTransition M`. -/
@[simp, grind =]
theorem isPCanonicalTransition_iff {P : Type*} [PartialOrder P]
    (M : Matrix P P (LaurentPolynomial ℤ)) :
    IsPCanonicalTransition M ↔
      (∀ u : P, M u u = 1) ∧
        (∀ y u : P, ¬ (y ≤ u) → M y u = 0) ∧
        (∀ y u : P, LaurentPolynomial.invert (M y u) = M y u) ∧
        (∀ (y u : P) (d : ℤ), 0 ≤ (M y u).coeff d) :=
  ⟨fun h ↦ ⟨h.diag_eq_one, fun _ _ hle ↦ h.eq_zero_of_not_le hle, h.invert_eq_self, h.coeff_nonneg⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, fun hle ↦ h2 _ _ hle, h3, h4⟩⟩

namespace IsPCanonicalTransition

section AnyPartialOrder

variable {P : Type*} [PartialOrder P]

/-- For any antispherical $p$-canonical transition matrix $M$, the constant term of every diagonal
entry equals $1$: $(M_{u, u}).\mathrm{coeff}(0) = 1$. -/
theorem coeff_diag_zero {M : Matrix P P (LaurentPolynomial ℤ)} (hM : IsPCanonicalTransition M)
    (u : P) : (M u u).coeff 0 = 1 := by
  simp [hM.diag_eq_one u]

/-- Symmetry of Laurent coefficients $[v^{-d}] M_{y, u} = [v^d] M_{y, u}$ for any antispherical
$p$-canonical transition matrix $M$. -/
theorem coeff_neg {M : Matrix P P (LaurentPolynomial ℤ)} (hM : IsPCanonicalTransition M)
    (y u : P) (d : ℤ) : (M y u).coeff (-d) = (M y u).coeff d := by
  rw [← LaurentPolynomial.invert_apply, hM.invert_eq_self y u]

/-- The identity matrix $1 \in M_P(\mathbb{Z}[v, v^{-1}])$ satisfies `IsPCanonicalTransition`. -/
theorem one [DecidableEq P] :
    IsPCanonicalTransition (1 : Matrix P P (LaurentPolynomial ℤ)) where
  diag_eq_one u := Matrix.one_apply_eq u
  eq_zero_of_not_le {y u} hle := Matrix.one_apply_ne fun h ↦ hle (h ▸ le_rfl)
  invert_eq_self y u := by
    by_cases h : y = u
    · subst h; rw [Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne h, map_zero]
  coeff_nonneg y u d := by
    by_cases h : y = u
    · subst h
      simp only [Matrix.one_apply_eq, LaurentPolynomial.coeff_one]
      split_ifs <;> decide
    · rw [Matrix.one_apply_ne h]; exact le_rfl

/-- **Rigidity of $p$-canonical vs Kazhdan--Lusztig transition:** an antispherical $p$-canonical
transition matrix $M$ equals the identity matrix $1$ if and only if all strict off-diagonal entries
$M_{y, u}$ ($y < u$) vanish. -/
theorem eq_one_iff_forall_lt_eq_zero [DecidableEq P] {M : Matrix P P (LaurentPolynomial ℤ)}
    (hM : IsPCanonicalTransition M) :
    M = 1 ↔ ∀ y u : P, y < u → M y u = 0 := by
  refine ⟨fun h y u hyu ↦ by rw [h, Matrix.one_apply_ne hyu.ne], fun hlt ↦ Matrix.ext fun y u ↦ ?_⟩
  by_cases hyu : y = u
  · subst hyu; rw [hM.diag_eq_one, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hyu]
    by_cases hle : y ≤ u
    · exact hlt y u (lt_of_le_of_ne hle hyu)
    · exact hM.eq_zero_of_not_le hle

/-- Reindexing along an order isomorphism $e : Q \simeq_o P$ preserves `IsPCanonicalTransition`. -/
theorem submatrix_orderIso {Q : Type*} [PartialOrder Q] (e : Q ≃o P)
    {M : Matrix P P (LaurentPolynomial ℤ)} (hM : IsPCanonicalTransition M) :
    IsPCanonicalTransition (M.submatrix e e) where
  diag_eq_one u := hM.diag_eq_one (e u)
  eq_zero_of_not_le hle := hM.eq_zero_of_not_le (mt (e.le_iff_le).mp hle)
  invert_eq_self y u := hM.invert_eq_self (e y) (e u)
  coeff_nonneg y u d := hM.coeff_nonneg (e y) (e u) d

end AnyPartialOrder

section FiniteIndex

variable {P : Type*} [PartialOrder P] [Fintype P]

private lemma coeff_mul_nonneg {f g : LaurentPolynomial ℤ}
    (hf : ∀ d : ℤ, 0 ≤ f.coeff d) (hg : ∀ d : ℤ, 0 ≤ g.coeff d) (d : ℤ) :
    0 ≤ (f * g).coeff d := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finsupp.sum_nonneg fun a _ ↦ Finsupp.sum_nonneg fun b _ ↦ ?_
  split_ifs
  · exact mul_nonneg (hf a) (hg b)
  · exact le_rfl

private lemma coeff_finset_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℤ)
    (hf : ∀ i ∈ s, ∀ d : ℤ, 0 ≤ (f i).coeff d) (d : ℤ) :
    0 ≤ (∑ i ∈ s, f i).coeff d := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun i hi ↦ hf i hi d

/-- **Multiplicative closure of antispherical $p$-canonical transition matrices:** if $M_1$ and
$M_2$ satisfy `IsPCanonicalTransition`, then so does their matrix product $M_1 M_2$. -/
theorem mul {M₁ M₂ : Matrix P P (LaurentPolynomial ℤ)} (h₁ : IsPCanonicalTransition M₁)
    (h₂ : IsPCanonicalTransition M₂) : IsPCanonicalTransition (M₁ * M₂) where
  diag_eq_one u := by
    classical
    rw [Matrix.mul_apply, Finset.sum_eq_single u]
    · rw [h₁.diag_eq_one u, h₂.diag_eq_one u, one_mul]
    · intro z _ hzu
      by_cases hle : u ≤ z
      · rw [h₂.eq_zero_of_not_le (fun hzu' ↦ hzu (le_antisymm hzu' hle)), mul_zero]
      · rw [h₁.eq_zero_of_not_le hle, zero_mul]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  eq_zero_of_not_le {y u} hle := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hyz : y ≤ z
    · rw [h₂.eq_zero_of_not_le (fun hzu ↦ hle (hyz.trans hzu)), mul_zero]
    · rw [h₁.eq_zero_of_not_le hyz, zero_mul]
  invert_eq_self y u := by
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_mul, h₁.invert_eq_self y z, h₂.invert_eq_self z u]
  coeff_nonneg y u d := by
    rw [Matrix.mul_apply]
    exact coeff_finset_sum_nonneg Finset.univ (fun z ↦ M₁ y z * M₂ z u)
      (fun z _ e ↦ coeff_mul_nonneg (h₁.coeff_nonneg y z) (h₂.coeff_nonneg z u) e) d

/-- Entrywise coefficient monotonicity under left multiplication by an antispherical $p$-canonical
transition matrix: for all $y, u \in P$ and $d \in \mathbb{Z}$,
$[v^d] (M_2)_{y, u} \le [v^d] (M_1 M_2)_{y, u}$. -/
theorem coeff_le_coeff_mul_left {M₁ M₂ : Matrix P P (LaurentPolynomial ℤ)}
    (h₁ : IsPCanonicalTransition M₁) (h₂ : IsPCanonicalTransition M₂) (y u : P) (d : ℤ) :
    (M₂ y u).coeff d ≤ ((M₁ * M₂) y u).coeff d := by
  classical
  rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y),
    AddMonoidAlgebra.coeff_add, h₁.diag_eq_one y, one_mul]
  exact le_add_of_nonneg_right <|
    coeff_finset_sum_nonneg _ _
      (fun z _ e ↦ coeff_mul_nonneg (h₁.coeff_nonneg y z) (h₂.coeff_nonneg z u) e) d

end FiniteIndex

end IsPCanonicalTransition

section NonVacuityWitnesses

/-- The bar-invariant non-negative quantum-two Laurent polynomial $[2]_v = v + v^{-1} \in
\mathbb{Z}[v, v^{-1}]$. -/
noncomputable def quantumTwoLaurent : LaurentPolynomial ℤ :=
  LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)

/-- Definitional expansion of `quantumTwoLaurent`. -/
theorem quantumTwoLaurent_def :
    quantumTwoLaurent = LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) := rfl

/-- `quantumTwoLaurent` is invariant under the Laurent bar involution. -/
@[simp]
theorem invert_quantumTwoLaurent :
    LaurentPolynomial.invert quantumTwoLaurent = quantumTwoLaurent := by
  rw [quantumTwoLaurent_def, map_add, LaurentPolynomial.invert_T, LaurentPolynomial.invert_T,
    neg_neg, add_comm]

/-- Every Laurent coefficient of `quantumTwoLaurent` is non-negative. -/
theorem coeff_quantumTwoLaurent_nonneg (d : ℤ) : 0 ≤ quantumTwoLaurent.coeff d := by
  rw [quantumTwoLaurent_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
  split_ifs <;> decide

/-- `quantumTwoLaurent` is non-zero in `LaurentPolynomial ℤ`. -/
theorem quantumTwoLaurent_ne_zero : quantumTwoLaurent ≠ 0 := by
  intro h
  have h1 : quantumTwoLaurent.coeff 1 = 0 := by rw [h]; rfl
  rw [quantumTwoLaurent_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    LaurentPolynomial.T_apply, LaurentPolynomial.T_apply] at h1
  norm_num at h1

/-- Concrete nontrivial $2 \times 2$ antispherical $p$-canonical transition matrix on `Fin 2`
($0 < 1$) with strict off-diagonal adjustment entry $[2]_v = v + v^{-1}$. -/
noncomputable def finTwoQuantumTransition : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  Matrix.of fun y u ↦
    if y = u then 1
    else if y = 0 ∧ u = 1 then quantumTwoLaurent
    else 0

/-- Entrywise evaluation of `finTwoQuantumTransition`. -/
@[simp, grind =]
theorem finTwoQuantumTransition_apply (y u : Fin 2) :
    finTwoQuantumTransition y u =
      if y = u then 1
      else if y = 0 ∧ u = 1 then quantumTwoLaurent
      else 0 := rfl

/-- Positive non-identity witness: `finTwoQuantumTransition` on `Fin 2` satisfies
`IsPCanonicalTransition` and is distinct from the identity matrix $1$. -/
theorem isPCanonicalTransition_finTwoQuantumTransition :
    IsPCanonicalTransition finTwoQuantumTransition ∧ finTwoQuantumTransition ≠ 1 := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun u ↦ by simp, fun {y u} hle ↦ ?_, fun y u ↦ ?_, fun y u d ↦ ?_⟩
    · fin_cases y <;> fin_cases u <;> simp at hle ⊢
    · fin_cases y <;> fin_cases u <;> simp
    · fin_cases y <;> fin_cases u
      · simp only [finTwoQuantumTransition_apply, ↓reduceIte, LaurentPolynomial.coeff_one]
        split_ifs <;> decide
      · rw [finTwoQuantumTransition_apply]; exact coeff_quantumTwoLaurent_nonneg d
      · simp
      · simp only [finTwoQuantumTransition_apply, ↓reduceIte, LaurentPolynomial.coeff_one]
        split_ifs <;> decide
  · intro h
    have h01 : finTwoQuantumTransition 0 1 =
        (1 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) 0 1 :=
      congrFun (congrFun h 0) 1
    simp [quantumTwoLaurent_ne_zero] at h01

/-- Negative witness (violating bar-invariance): replacing the upper-right entry on `Fin 2` by $v$
(`LaurentPolynomial.T 1`) violates `IsPCanonicalTransition`. -/
theorem not_isPCanonicalTransition_upperT :
    ¬ IsPCanonicalTransition
      (Matrix.of fun y u : Fin 2 ↦
        if y = u then 1 else if y = 0 ∧ u = 1 then LaurentPolynomial.T 1 else 0) := by
  intro h
  have hbar := h.invert_eq_self 0 1
  simp only [Matrix.of_apply, Fin.zero_eq_one_iff, Nat.reduceEqDiff, ↓reduceIte, and_self,
    LaurentPolynomial.invert_T] at hbar
  have hc := congrArg (fun f : LaurentPolynomial ℤ ↦ f.coeff 1) hbar
  simp [LaurentPolynomial.T_apply] at hc

/-- Active non-vacuity witness on $\mathfrak{S}_3$ (`TauCeti.permCoxeterSystem 3`) with parabolic
subset $J = \{0\} \subset \mathrm{Fin}\,2$: there exists $u > 1_J$ in $W^J$ such that on
$\mathbb{Z}[v, v^{-1}]$ at $v = \mathrm{T}(1)$, $T_0^{\mathrm{asph}}$ acts on $N_{1_J}$ by
$-v^{-1}$ while $T_1^{\mathrm{asph}}$ sends $N_{1_J}$ to $N_u$. -/
theorem exists_nontrivial_antispherical_permThree :
    let cs := TauCeti.permCoxeterSystem 3
    let J : Set (Fin 2) := {0}
    let v := unitOfInvertible (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
    ∃ u : cs.MinCosetRep J, cs.minCosetRepOne J < u ∧
      cs.antisphericalLeftMul J v (0 : Fin 2)
          (Finsupp.single (cs.minCosetRepOne J) (1 : LaurentPolynomial ℤ)) =
        (-(↑v⁻¹ : LaurentPolynomial ℤ)) •
          Finsupp.single (cs.minCosetRepOne J) (1 : LaurentPolynomial ℤ) ∧
      cs.antisphericalLeftMul J v (1 : Fin 2)
          (Finsupp.single (cs.minCosetRepOne J) (1 : LaurentPolynomial ℤ)) =
        Finsupp.single u (1 : LaurentPolynomial ℤ) := by
  let cs := TauCeti.permCoxeterSystem 3
  let J : Set (Fin 2) := {0}
  let v := unitOfInvertible (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
  have hne10 : cs.simple (1 : Fin 2) ≠ cs.simple (0 : Fin 2) := by
    intro h
    rw [TauCeti.permCoxeterSystem_simple, TauCeti.permCoxeterSystem_simple] at h
    exact (by decide : (1 : Fin 2) ≠ 0) (TauCeti.BraidGroup.transposition_injective h)
  have hnotpar : cs.simple (1 : Fin 2) ∉ cs.parabolic J := by
    intro hmem
    obtain ⟨j, hj, hdesc⟩ :=
      cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one hmem (cs.simple_ne_one 1)
    have hj0 : j = 0 := Set.mem_singleton_iff.mp hj
    subst hj0
    have hlen := cs.isRightDescent_iff.mp hdesc
    rw [cs.length_simple] at hlen
    have h1 : cs.simple (1 : Fin 2) * cs.simple (0 : Fin 2) = 1 :=
      cs.length_eq_zero_iff.mp (by omega)
    rw [mul_eq_one_iff_eq_inv, cs.inv_simple] at h1
    exact hne10 h1
  have hcov := cs.minimalCosetRepCovBy_one_simple hnotpar
  let u : cs.MinCosetRep J := ⟨cs.simple 1, hcov.isMinimalCosetRep_right⟩
  have hlt : cs.minCosetRepOne J < u :=
    (CoxeterSystem.minCosetRep_lt_iff cs).mpr ⟨hcov.bruhatLE, hcov.ne⟩
  have hasc : ¬ cs.IsLeftDescent (cs.minCosetRepOne J).1 (1 : Fin 2) :=
    cs.not_isLeftDescent_one 1
  have hmin : cs.IsMinimalCosetRep J (cs.simple 1 * (cs.minCosetRepOne J).1) := by
    simpa [CoxeterSystem.coe_minCosetRepOne] using hcov.isMinimalCosetRep_right
  refine ⟨u, hlt, cs.antisphericalLeftMul_minCosetRepOne_of_mem J v (Set.mem_singleton 0) 1, ?_⟩
  rw [CoxeterSystem.antisphericalLeftMul_single_of_ascent hasc hmin]
  exact congrArg (fun x ↦ Finsupp.single x (1 : LaurentPolynomial ℤ))
    (Subtype.ext (mul_one (cs.simple 1)))

end NonVacuityWitnesses

end PCanonicalTransitions
