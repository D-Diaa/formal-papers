/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.AdelicSatake
public import PaperLib.NumberTheory.GaloisRepresentation.CompatibleSystem
public import PaperLib.NumberTheory.GaloisRepresentation.TateTwist
public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.NumberTheory.Padics.AlgebraicClosure

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rationality of Frobenius Characteristic Polynomials and Traces over $\overline{\mathbb{Q}}$

Under standard Lean axioms, this module develops the textbook rationality bridge from complex
unramified Satake polynomials whose coefficients lie in the image of an embedding
$i_\infty : \overline{\mathbb{Q}} \hookrightarrow \mathbb{C}$ to $\ell$-adic Frobenius reversed
characteristic polynomials and traces across arbitrary rational primes $\ell$ and embeddings
$j : \overline{\mathbb{Q}} \hookrightarrow \overline{\mathbb{Q}}_\ell$:

1. **Matrix-to-module representation invariants**:
   `PaperLib.GaloisRep.glRepresentation` attaches the canonical $k$-linear representation on $k^n$
   to $\rho : G \to \mathrm{GL}_n(k)$ and identifies its module trace, character, characteristic
   polynomial, reversed characteristic polynomial, and conjugacy-class Euler invariants with the
   corresponding matrix invariants.
2. **Canonical $\overline{\mathbb{Q}}$-pullback of $i_\infty$-rational polynomials and Satake
   parameters**:
   `PaperLib.GaloisRep.rangeRingEquiv`, `PaperLib.GaloisRep.algebraicClosurePullback`,
   `PaperLib.GaloisRep.algebraicClosurePolyPullback`, `PaperLib.GaloisRep.satakeRationalPoly`, and
   `PaperLib.GaloisRep.satakeRationalTrace` construct total, proof-independent pullbacks depending
   solely on $(i_\infty, \beta)$ and prove equivalence between lifting along `i_inf`,
   coefficientwise membership in `i_inf.range`, and lifting to `i_inf.range[X]`.
3. **$(\ell, j)$-independence of $\ell$-adic Frobenius traces and non-vacuity witnesses**:
   `PaperLib.GaloisRep.padic_frobenius_trace_eq_map_satakeRationalTrace`,
   `PaperLib.GaloisRep.padic_frobenius_trace_eq_of_subringPoly`,
   `PaperLib.GaloisRep.existsUnique_rationalFrobeniusTrace_of_satake`, and
   `PaperLib.GaloisRep.arithFrob_trace_eq_map_satakeRationalTrace` prove that whenever the
   reversed characteristic polynomial of
   $\rho(\mathrm{Frob}_v) \in \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ matches the
   $j$-pushforward of the $\overline{\mathbb{Q}}$-pullback of
   `AutomorphicForm.unramifiedSatakeInvPoly β`, the matrix trace
   `Matrix.trace (ρ frob_v : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))` equals
   `j (satakeRationalTrace i_inf β)` for `satakeRationalTrace i_inf β ∈ AlgebraicClosure ℚ`
   depending only on $(i_\infty, \beta)$ and completely independent of $(\ell, j)$, accompanied by
   diagonal non-vacuity and rank-one necessity witnesses.

## Main declarations

- `PaperLib.GaloisRep.glRepresentation`,
  `PaperLib.GaloisRep.projectiveCharpolyRev_glRepresentation`,
  `PaperLib.GaloisRep.charpoly_glRepresentation`, `PaperLib.GaloisRep.trace_glRepresentation`,
  `PaperLib.GaloisRep.character_glRepresentation`.
- `PaperLib.GaloisRep.rangeRingEquiv`, `PaperLib.GaloisRep.algebraicClosurePullback`,
  `PaperLib.GaloisRep.algebraicClosurePolyPullback`, `PaperLib.GaloisRep.satakeRationalPoly`,
  `PaperLib.GaloisRep.satakeRationalTrace`,
  `PaperLib.GaloisRep.exists_subringPoly_iff_exists_map_eq`,
  `PaperLib.GaloisRep.map_symm_subringPoly_eq_algebraicClosurePolyPullback`.
- `PaperLib.GaloisRep.trace_eq_map_satakeRationalTrace_of_charpolyRev`,
  `PaperLib.GaloisRep.padic_frobenius_trace_eq_map_satakeRationalTrace`,
  `PaperLib.GaloisRep.padic_frobenius_trace_eq_of_subringPoly`,
  `PaperLib.GaloisRep.existsUnique_rationalFrobeniusTrace_of_satake`,
  `PaperLib.GaloisRep.arithFrob_trace_eq_map_satakeRationalTrace`,
  `PaperLib.GaloisRep.exists_diagonal_padic_frobenius_trace`,
  `PaperLib.GaloisRep.unramifiedSatakeInvPoly_singleton_lifts_iff`.
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField Polynomial
open scoped BigOperators MatrixGroups NumberField

namespace PaperLib

namespace GaloisRep

/-! ### 1. Matrix-to-Module Representation Invariants -/

section MatrixRepresentation

/-- Canonical $k$-linear representation on $k^n$ (`Fin n → k`) attached to a matrix group
homomorphism $\rho : G \to \mathrm{GL}_n(k)$. -/
def glRepresentation {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) : Representation k G (Fin n → k) where
  toFun g := Matrix.toLin' (ρ g : Matrix (Fin n) (Fin n) k)
  map_one' := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp [Matrix.toLin'_mul]

/-- Pointwise evaluation of `glRepresentation ρ` via matrix-vector multiplication. -/
@[simp, grind =]
theorem glRepresentation_apply {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) (g : G) (v : Fin n → k) :
    glRepresentation ρ g v = (ρ g : Matrix (Fin n) (Fin n) k).mulVec v := by
  rfl

/-- Relative to the standard coordinate basis `Pi.basisFun k (Fin n)`, the operator
`glRepresentation ρ g` has matrix `(ρ g : Matrix (Fin n) (Fin n) k)`. -/
@[grind =]
theorem toMatrix_glRepresentation {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) (g : G) :
    LinearMap.toMatrix (Pi.basisFun k (Fin n)) (Pi.basisFun k (Fin n))
        (glRepresentation ρ g) =
      (ρ g : Matrix (Fin n) (Fin n) k) := by
  ext i j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, glRepresentation_apply,
    Matrix.mulVec, dotProduct_single, mul_one]

/-- The reversed characteristic polynomial of `glRepresentation ρ g` equals the matrix reversed
characteristic polynomial `(ρ g : Matrix (Fin n) (Fin n) k).charpolyRev`. -/
@[simp, grind =]
theorem projectiveCharpolyRev_glRepresentation {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) (g : G) :
    (glRepresentation ρ g).projectiveCharpolyRev =
      (ρ g : Matrix (Fin n) (Fin n) k).charpolyRev := by
  rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev (Pi.basisFun k (Fin n)),
    toMatrix_glRepresentation]

/-- The monic characteristic polynomial of `glRepresentation ρ g` equals the matrix characteristic
polynomial `(ρ g : Matrix (Fin n) (Fin n) k).charpoly`. -/
@[simp, grind =]
theorem charpoly_glRepresentation {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) (g : G) :
    (glRepresentation ρ g).charpoly = (ρ g : Matrix (Fin n) (Fin n) k).charpoly := by
  rw [← LinearMap.charpoly_toMatrix (glRepresentation ρ g) (Pi.basisFun k (Fin n)),
    toMatrix_glRepresentation]

/-- The module trace of `glRepresentation ρ g` equals `Matrix.trace (ρ g)`. -/
@[simp, grind =]
theorem trace_glRepresentation {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) (g : G) :
    LinearMap.trace k (Fin n → k) (glRepresentation ρ g) =
      Matrix.trace (ρ g : Matrix (Fin n) (Fin n) k) := by
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin n)) (glRepresentation ρ g),
    toMatrix_glRepresentation]

/-- Over a field `k`, the character of `glRepresentation ρ` at `g` is `Matrix.trace (ρ g)`. -/
@[simp, grind =]
theorem character_glRepresentation {G k : Type*} [Group G] [Field k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) (g : G) :
    (glRepresentation ρ).character g = Matrix.trace (ρ g : Matrix (Fin n) (Fin n) k) := by
  rw [Representation.character, trace_glRepresentation]

/-- The conjugacy-class Euler polynomial of `glRepresentation ρ` on `[g]` is
`(ρ g : Matrix (Fin n) (Fin n) k).charpolyRev`. -/
@[grind =]
theorem conjEulerPoly_glRepresentation_mk {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) (g : G) :
    (glRepresentation ρ).conjEulerPoly (ConjClasses.mk g) =
      (ρ g : Matrix (Fin n) (Fin n) k).charpolyRev := by
  rw [Representation.conjEulerPoly_mk, projectiveCharpolyRev_glRepresentation]

/-- The conjugacy-class trace of `glRepresentation ρ` on `[g]` is `Matrix.trace (ρ g)`. -/
@[grind =]
theorem conjTrace_glRepresentation_mk {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) (g : G) :
    (glRepresentation ρ).conjTrace (ConjClasses.mk g) =
      Matrix.trace (ρ g : Matrix (Fin n) (Fin n) k) := by
  rw [Representation.conjTrace_mk, trace_glRepresentation]

/-- The trace of any $n \times n$ matrix $M$ is minus the linear coefficient of `M.charpolyRev`. -/
theorem trace_eq_neg_coeff_one_charpolyRev {k : Type*} [CommRing k] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) k) :
    M.trace = -M.charpolyRev.coeff 1 := by
  rw [Matrix.coeff_charpolyRev_eq_neg_trace, neg_neg]

end MatrixRepresentation

/-! ### 2. Canonical $\overline{\mathbb{Q}}$-Pullback of $i_\infty$-Rational Polynomials -/

section RationalPullback

/-- Canonical ring isomorphism $\overline{\mathbb{Q}} \simeq+* i_\infty(\overline{\mathbb{Q}})$
onto the image subring of an embedding $i_\infty : \overline{\mathbb{Q}} \to+* \mathbb{C}$. -/
def rangeRingEquiv (i_inf : AlgebraicClosure ℚ →+* ℂ) :
    AlgebraicClosure ℚ ≃+* i_inf.range :=
  RingEquiv.ofBijective i_inf.rangeRestrict
    ⟨fun _ _ h ↦ i_inf.injective (Subtype.ext_iff.mp h), i_inf.rangeRestrict_surjective⟩

/-- Total scalar pullback $\mathbb{C} \to \overline{\mathbb{Q}}$ along an embedding
$i_\infty : \overline{\mathbb{Q}} \to+* \mathbb{C}$, returning the unique preimage when
$z \in i_\infty(\overline{\mathbb{Q}})$ and $0$ otherwise. -/
def algebraicClosurePullback (i_inf : AlgebraicClosure ℚ →+* ℂ) (z : ℂ) :
    AlgebraicClosure ℚ := by
  classical
  exact if hz : z ∈ i_inf.range then hz.choose else 0

/-- `algebraicClosurePullback i_inf` is a left inverse to `i_inf`. -/
@[simp, grind =]
theorem algebraicClosurePullback_apply (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (q : AlgebraicClosure ℚ) :
    algebraicClosurePullback i_inf (i_inf q) = q := by
  classical
  unfold algebraicClosurePullback
  split_ifs with hz
  · exact i_inf.injective hz.choose_spec
  · exact absurd ⟨q, rfl⟩ hz

/-- `algebraicClosurePullback i_inf` sends `0` to `0`. -/
@[simp, grind =]
theorem algebraicClosurePullback_zero (i_inf : AlgebraicClosure ℚ →+* ℂ) :
    algebraicClosurePullback i_inf 0 = 0 := by
  simpa using algebraicClosurePullback_apply i_inf 0

/-- Applying `i_inf` recovers any $z \in i_\infty(\overline{\mathbb{Q}})$ from its pullback. -/
@[simp, grind =]
theorem apply_algebraicClosurePullback_of_mem_range {i_inf : AlgebraicClosure ℚ →+* ℂ}
    {z : ℂ} (hz : z ∈ i_inf.range) :
    i_inf (algebraicClosurePullback i_inf z) = z := by
  classical
  unfold algebraicClosurePullback
  split_ifs
  exact hz.choose_spec

/-- Uniqueness characterization of `algebraicClosurePullback i_inf z` when
$z \in i_\infty(\overline{\mathbb{Q}})$. -/
theorem eq_algebraicClosurePullback_iff_of_mem_range {i_inf : AlgebraicClosure ℚ →+* ℂ}
    {z : ℂ} (hz : z ∈ i_inf.range) (q : AlgebraicClosure ℚ) :
    q = algebraicClosurePullback i_inf z ↔ i_inf q = z :=
  ⟨fun h ↦ h ▸ apply_algebraicClosurePullback_of_mem_range hz,
    fun h ↦ h ▸ (algebraicClosurePullback_apply i_inf q).symm⟩

/-- Coefficientwise pullback $\mathbb{C}[X] \to \overline{\mathbb{Q}}[X]$ along
$i_\infty : \overline{\mathbb{Q}} \to+* \mathbb{C}$. -/
def algebraicClosurePolyPullback (i_inf : AlgebraicClosure ℚ →+* ℂ) (F : ℂ[X]) :
    (AlgebraicClosure ℚ)[X] :=
  ∑ m ∈ Finset.range (F.natDegree + 1),
    C (algebraicClosurePullback i_inf (F.coeff m)) * X ^ m

/-- Every coefficient of `algebraicClosurePolyPullback i_inf F` is the scalar pullback of the
corresponding coefficient of `F`. -/
@[simp, grind =]
theorem coeff_algebraicClosurePolyPullback (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (F : ℂ[X]) (m : ℕ) :
    (algebraicClosurePolyPullback i_inf F).coeff m =
      algebraicClosurePullback i_inf (F.coeff m) := by
  rw [algebraicClosurePolyPullback, Polynomial.finsetSum_coeff]
  have hterm : ∀ k : ℕ,
      (C (algebraicClosurePullback i_inf (F.coeff k)) * X ^ k).coeff m =
        if m = k then algebraicClosurePullback i_inf (F.coeff k) else 0 := by
    intro k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases hm : m < F.natDegree + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      simp [hkm.symm]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hm) hmem
  · rw [Finset.sum_eq_zero]
    · have hgt : F.natDegree < m := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, algebraicClosurePullback_zero]
    · intro k hk
      have hkm : m ≠ k := by
        have hklt := Finset.mem_range.mp hk
        omega
      simp [hkm]

/-- `algebraicClosurePolyPullback i_inf` is a left inverse to `Polynomial.map i_inf`. -/
@[simp, grind =]
theorem algebraicClosurePolyPullback_map (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (P : (AlgebraicClosure ℚ)[X]) :
    algebraicClosurePolyPullback i_inf (P.map i_inf) = P := by
  ext m
  rw [coeff_algebraicClosurePolyPullback, Polynomial.coeff_map, algebraicClosurePullback_apply]

/-- Mapping `algebraicClosurePolyPullback i_inf F` along `i_inf` recovers `F` whenever all
coefficients of `F` lie in `i_inf.range`. -/
theorem map_algebraicClosurePolyPullback_of_forall_coeff_mem_range
    {i_inf : AlgebraicClosure ℚ →+* ℂ} {F : ℂ[X]}
    (hF : ∀ m : ℕ, F.coeff m ∈ i_inf.range) :
    (algebraicClosurePolyPullback i_inf F).map i_inf = F := by
  ext m
  rw [Polynomial.coeff_map, coeff_algebraicClosurePolyPullback,
    apply_algebraicClosurePullback_of_mem_range (hF m)]

/-- Any polynomial $P \in \overline{\mathbb{Q}}[X]$ satisfying $P.\mathrm{map}\,i_\infty = F$
coincides with `algebraicClosurePolyPullback i_inf F`. -/
theorem eq_algebraicClosurePolyPullback_of_map_eq {i_inf : AlgebraicClosure ℚ →+* ℂ}
    {P : (AlgebraicClosure ℚ)[X]} {F : ℂ[X]} (hP : P.map i_inf = F) :
    P = algebraicClosurePolyPullback i_inf F := by
  rw [← hP, algebraicClosurePolyPullback_map]

/-- $F \in \mathbb{C}[X]$ lifts to $\overline{\mathbb{Q}}[X]$ along $i_\infty$ if and only if all
of its coefficients belong to `i_inf.range`. -/
theorem exists_map_eq_iff_forall_coeff_mem_range (i_inf : AlgebraicClosure ℚ →+* ℂ) (F : ℂ[X]) :
    (∃ P : (AlgebraicClosure ℚ)[X], P.map i_inf = F) ↔
      ∀ m : ℕ, F.coeff m ∈ i_inf.range := by
  refine ⟨?_, fun hF ↦
    ⟨algebraicClosurePolyPullback i_inf F,
      map_algebraicClosurePolyPullback_of_forall_coeff_mem_range hF⟩⟩
  rintro ⟨P, rfl⟩ m
  exact ⟨P.coeff m, (Polynomial.coeff_map i_inf m).symm⟩

/-- $F \in \mathbb{C}[X]$ lies in the subring polynomial image `i_inf.range[X]` if and only if $F$
lifts to $\overline{\mathbb{Q}}[X]$ along $i_\infty$. -/
theorem exists_subringPoly_iff_exists_map_eq (i_inf : AlgebraicClosure ℚ →+* ℂ) (F : ℂ[X]) :
    (∃ P_sub : (i_inf.range)[X], P_sub.map i_inf.range.subtype = F) ↔
      ∃ P : (AlgebraicClosure ℚ)[X], P.map i_inf = F := by
  refine ⟨?_, ?_⟩
  · rintro ⟨P_sub, rfl⟩
    refine (exists_map_eq_iff_forall_coeff_mem_range i_inf _).mpr fun m ↦ ?_
    rw [Polynomial.coeff_map]
    exact (P_sub.coeff m).2
  · rintro ⟨P, rfl⟩
    refine ⟨P.map i_inf.rangeRestrict, ?_⟩
    rw [Polynomial.map_map]
    rfl

/-- Pulling back a subring polynomial $P_{\mathrm{sub}} \in i_\infty.\mathrm{range}[X]$ with
$P_{\mathrm{sub}}.\mathrm{map}\,\mathrm{subtype} = F$ via `(rangeRingEquiv i_inf).symm` produces
`algebraicClosurePolyPullback i_inf F`. -/
theorem map_symm_subringPoly_eq_algebraicClosurePolyPullback
    (i_inf : AlgebraicClosure ℚ →+* ℂ) {F : ℂ[X]} {P_sub : (i_inf.range)[X]}
    (hP : P_sub.map i_inf.range.subtype = F) :
    P_sub.map (rangeRingEquiv i_inf).symm.toRingHom =
      algebraicClosurePolyPullback i_inf F := by
  apply eq_algebraicClosurePolyPullback_of_map_eq
  rw [Polynomial.map_map]
  have hcomp : i_inf.comp (rangeRingEquiv i_inf).symm.toRingHom =
      i_inf.range.subtype := by
    ext x
    have happ := (rangeRingEquiv i_inf).apply_symm_apply x
    exact congrArg Subtype.val happ
  rw [hcomp, hP]

private lemma coeff_zero_prod_one_sub_C_mul_X {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → R) :
    (∏ k ∈ s, (1 - C (f k) * X)).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp

private lemma coeff_one_prod_one_sub_C_mul_X {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → R) :
    (∏ k ∈ s, (1 - C (f k) * X)).coeff 1 = -∑ k ∈ s, f k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    set Pt : R[X] := ∏ k ∈ t, (1 - C (f k) * X)
    have hexp : (1 - C (f a) * X) * Pt = Pt - C (f a) * (X * Pt) := by ring
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      coeff_zero_prod_one_sub_C_mul_X, mul_one, ih]
    ring

/-- The linear coefficient of `AutomorphicForm.unramifiedSatakeInvPoly β` is $-\sum_k \beta_k$. -/
@[simp, grind =]
theorem coeff_one_unramifiedSatakeInvPoly {n : ℕ} (β : Fin n → ℂ) :
    (AutomorphicForm.unramifiedSatakeInvPoly β).coeff 1 = -∑ k : Fin n, β k := by
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def]
  exact coeff_one_prod_one_sub_C_mul_X Finset.univ β

/-- Canonical $\overline{\mathbb{Q}}[X]$ pullback of the inverse Satake polynomial
`AutomorphicForm.unramifiedSatakeInvPoly β`, depending solely on $(i_\infty, \beta)$. -/
def satakeRationalPoly (i_inf : AlgebraicClosure ℚ →+* ℂ) {n : ℕ} (β : Fin n → ℂ) :
    (AlgebraicClosure ℚ)[X] :=
  algebraicClosurePolyPullback i_inf (AutomorphicForm.unramifiedSatakeInvPoly β)

/-- Canonical $\overline{\mathbb{Q}}$-rational Frobenius trace scalar attached to
$(i_\infty, \beta)$, pulling back $\sum_{k : \mathrm{Fin}\,n} \beta_k \in \mathbb{C}$ along
$i_\infty$ independently of any prime $\ell$ or $\ell$-adic embedding
$j : \overline{\mathbb{Q}} \to+* \overline{\mathbb{Q}}_\ell$. -/
def satakeRationalTrace (i_inf : AlgebraicClosure ℚ →+* ℂ) {n : ℕ} (β : Fin n → ℂ) :
    AlgebraicClosure ℚ :=
  algebraicClosurePullback i_inf (∑ k : Fin n, β k)

/-- Uniqueness of the rational Satake polynomial: any $P \in \overline{\mathbb{Q}}[X]$ with
$P.\mathrm{map}\,i_\infty = \mathrm{unramifiedSatakeInvPoly}\,\beta$ equals
`satakeRationalPoly i_inf β`. -/
theorem satakeRationalPoly_eq_of_map_eq {i_inf : AlgebraicClosure ℚ →+* ℂ} {n : ℕ}
    {β : Fin n → ℂ} {P : (AlgebraicClosure ℚ)[X]}
    (hP : P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β) :
    P = satakeRationalPoly i_inf β :=
  eq_algebraicClosurePolyPullback_of_map_eq hP

/-- Pushforward identity `(satakeRationalPoly i_inf β).map i_inf = unramifiedSatakeInvPoly β`
whenever `unramifiedSatakeInvPoly β` lifts along `i_inf`. -/
theorem map_satakeRationalPoly_of_exists_map_eq {i_inf : AlgebraicClosure ℚ →+* ℂ} {n : ℕ}
    {β : Fin n → ℂ}
    (hβ : ∃ P : (AlgebraicClosure ℚ)[X],
      P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β) :
    (satakeRationalPoly i_inf β).map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β :=
  map_algebraicClosurePolyPullback_of_forall_coeff_mem_range
    ((exists_map_eq_iff_forall_coeff_mem_range i_inf _).mp hβ)

/-- Whenever `unramifiedSatakeInvPoly β` lifts along `i_inf`, `i_inf (satakeRationalTrace i_inf β)`
equals $\sum_k \beta_k$. -/
theorem apply_satakeRationalTrace_of_exists_map_eq {i_inf : AlgebraicClosure ℚ →+* ℂ} {n : ℕ}
    {β : Fin n → ℂ}
    (hβ : ∃ P : (AlgebraicClosure ℚ)[X],
      P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β) :
    i_inf (satakeRationalTrace i_inf β) = ∑ k : Fin n, β k := by
  obtain ⟨P, hP⟩ := hβ
  have hsum : ∑ k : Fin n, β k ∈ i_inf.range := by
    refine ⟨-P.coeff 1, ?_⟩
    have hc := congrArg (fun Q : ℂ[X] ↦ Q.coeff 1) hP
    rw [Polynomial.coeff_map, coeff_one_unramifiedSatakeInvPoly] at hc
    rw [map_neg, hc, neg_neg]
  exact apply_algebraicClosurePullback_of_mem_range hsum

/-- Whenever `unramifiedSatakeInvPoly β` lifts along `i_inf`, `satakeRationalTrace i_inf β` equals
`-(satakeRationalPoly i_inf β).coeff 1`. -/
theorem satakeRationalTrace_eq_neg_coeff_one {i_inf : AlgebraicClosure ℚ →+* ℂ} {n : ℕ}
    {β : Fin n → ℂ}
    (hβ : ∃ P : (AlgebraicClosure ℚ)[X],
      P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β) :
    satakeRationalTrace i_inf β = -(satakeRationalPoly i_inf β).coeff 1 := by
  apply i_inf.injective
  rw [apply_satakeRationalTrace_of_exists_map_eq hβ, map_neg, ← Polynomial.coeff_map,
    map_satakeRationalPoly_of_exists_map_eq hβ, coeff_one_unramifiedSatakeInvPoly, neg_neg]

/-- Explicit formula for `satakeRationalPoly` on $\overline{\mathbb{Q}}$-valued tuples
$\beta_k = i_\infty(\gamma_k)$. -/
@[simp]
theorem satakeRationalPoly_comp_apply (i_inf : AlgebraicClosure ℚ →+* ℂ) {n : ℕ}
    (γ : Fin n → AlgebraicClosure ℚ) :
    satakeRationalPoly i_inf (fun k ↦ i_inf (γ k)) =
      ∏ k : Fin n, (1 - C (γ k) * X) := by
  symm
  apply satakeRationalPoly_eq_of_map_eq
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp

/-- Explicit formula for `satakeRationalTrace` on $\overline{\mathbb{Q}}$-valued tuples
$\beta_k = i_\infty(\gamma_k)$. -/
@[simp]
theorem satakeRationalTrace_comp_apply (i_inf : AlgebraicClosure ℚ →+* ℂ) {n : ℕ}
    (γ : Fin n → AlgebraicClosure ℚ) :
    satakeRationalTrace i_inf (fun k ↦ i_inf (γ k)) = ∑ k : Fin n, γ k := by
  rw [satakeRationalTrace, ← map_sum, algebraicClosurePullback_apply]

end RationalPullback

/-! ### 3. $(\ell, j)$-Independence of Frobenius Traces and Non-Vacuity Witnesses -/

section FrobeniusTraceRationality

/-- **General Matrix Trace Rationality from Reversed Characteristic Polynomial Matching**: over any
commutative ring $k$ and ring homomorphism $j : \overline{\mathbb{Q}} \to+* k$, if
$M \in M_n(k)$ has reversed characteristic polynomial $P.\mathrm{map}\,j$ for some
$P \in \overline{\mathbb{Q}}[X]$ with $P.\mathrm{map}\,i_\infty =
\mathrm{unramifiedSatakeInvPoly}\,\beta$, then $P = \mathrm{satakeRationalPoly}\,i_\infty\,\beta$
and $\mathrm{tr}(M) = j(\mathrm{satakeRationalTrace}\,i_\infty\,\beta)$. -/
theorem trace_eq_map_satakeRationalTrace_of_charpolyRev {k : Type*} [CommRing k] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (j : AlgebraicClosure ℚ →+* k)
    {β : Fin n → ℂ} {P : (AlgebraicClosure ℚ)[X]}
    (hP : P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β)
    {M : Matrix (Fin n) (Fin n) k} (hchar : M.charpolyRev = P.map j) :
    P = satakeRationalPoly i_inf β ∧ M.trace = j (satakeRationalTrace i_inf β) := by
  have hP_eq : P = satakeRationalPoly i_inf β := satakeRationalPoly_eq_of_map_eq hP
  refine ⟨hP_eq, ?_⟩
  rw [trace_eq_neg_coeff_one_charpolyRev, hchar, hP_eq, Polynomial.coeff_map, ← map_neg,
    ← satakeRationalTrace_eq_neg_coeff_one ⟨P, hP⟩]

/-- **$\ell$-Adic Frobenius Trace Rationality for $\mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$**:
whenever $\rho : G \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ has reversed characteristic
polynomial at `frob_v` equal to `P.map j` for $j : \overline{\mathbb{Q}} \to+*
\overline{\mathbb{Q}}_\ell$ and $P \in \overline{\mathbb{Q}}[X]$ satisfying
$P.\mathrm{map}\,i_\infty = \mathrm{unramifiedSatakeInvPoly}\,\beta$, the polynomial $P$ equals
`satakeRationalPoly i_inf β` and `Matrix.trace (ρ frob_v)` equals
`j (satakeRationalTrace i_inf β)`, where `satakeRationalTrace i_inf β ∈ AlgebraicClosure ℚ` depends
only on $(i_\infty, \beta)$ and is completely independent of $(\ell, j)$. -/
theorem padic_frobenius_trace_eq_map_satakeRationalTrace (ℓ : ℕ) [Fact ℓ.Prime]
    {G : Type*} [Group G] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (j : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    {β : Fin n → ℂ} {P : (AlgebraicClosure ℚ)[X]}
    (hP : P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β)
    (ρ : G →* GL (Fin n) (PadicAlgCl ℓ)) (frob_v : G)
    (hchar : (glRepresentation ρ frob_v).projectiveCharpolyRev = P.map j) :
    P = satakeRationalPoly i_inf β ∧
      Matrix.trace (ρ frob_v : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        j (satakeRationalTrace i_inf β) := by
  rw [projectiveCharpolyRev_glRepresentation] at hchar
  exact trace_eq_map_satakeRationalTrace_of_charpolyRev i_inf j hP hchar

/-- **Subring `i_inf.range[X]` Formulation of $\ell$-Adic Frobenius Trace Rationality**: if
`AutomorphicForm.unramifiedSatakeInvPoly β` lifts to
$P_{\mathrm{sub}} \in i_\infty.\mathrm{range}[X]$ and
$\rho(\mathrm{frob}_v) \in \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ has reversed characteristic
polynomial equal to the $j$-pushforward of $P_{\mathrm{sub}}$ pulled back to
$\overline{\mathbb{Q}}[X]$ via `(rangeRingEquiv i_inf).symm`, then
`Matrix.trace (ρ frob_v) = j (satakeRationalTrace i_inf β)`. -/
theorem padic_frobenius_trace_eq_of_subringPoly (ℓ : ℕ) [Fact ℓ.Prime]
    {G : Type*} [Group G] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (j : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    {β : Fin n → ℂ} {P_sub : (i_inf.range)[X]}
    (hP_sub : P_sub.map i_inf.range.subtype = AutomorphicForm.unramifiedSatakeInvPoly β)
    (ρ : G →* GL (Fin n) (PadicAlgCl ℓ)) (frob_v : G)
    (hchar : (ρ frob_v : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpolyRev =
      (P_sub.map (rangeRingEquiv i_inf).symm.toRingHom).map j) :
    Matrix.trace (ρ frob_v : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      j (satakeRationalTrace i_inf β) := by
  have hpull := map_symm_subringPoly_eq_algebraicClosurePolyPullback i_inf hP_sub
  have hex : ∃ P : (AlgebraicClosure ℚ)[X],
      P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β :=
    (exists_subringPoly_iff_exists_map_eq i_inf _).mp ⟨P_sub, hP_sub⟩
  rw [hpull] at hchar
  exact (trace_eq_map_satakeRationalTrace_of_charpolyRev i_inf j
    (map_satakeRationalPoly_of_exists_map_eq hex) hchar).2

/-- **Universal $(\ell, j)$-Independent Uniqueness of the Rational Frobenius Trace**: whenever
`unramifiedSatakeInvPoly β` lifts along $i_\infty$, `satakeRationalTrace i_inf β` is the unique
$q_v \in \overline{\mathbb{Q}}$ satisfying $i_\infty(q_v) = \sum_k \beta_k$, and simultaneously
governs `Matrix.trace (ρ frob_v) = j q_v` across *all* primes $\ell$, embeddings $j$, groups $G$,
and representations $\rho$ matching `(satakeRationalPoly i_inf β).map j`. -/
theorem existsUnique_rationalFrobeniusTrace_of_satake {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) {β : Fin n → ℂ}
    (hβ : ∃ P : (AlgebraicClosure ℚ)[X],
      P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β) :
    ∃! q_v : AlgebraicClosure ℚ,
      i_inf q_v = ∑ k : Fin n, β k ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
        {G : Type} [Group G] (ρ : G →* GL (Fin n) (PadicAlgCl ℓ)) (frob_v : G),
        (ρ frob_v : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).charpolyRev =
          (satakeRationalPoly i_inf β).map j →
        Matrix.trace (ρ frob_v : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = j q_v := by
  refine ⟨satakeRationalTrace i_inf β, ⟨apply_satakeRationalTrace_of_exists_map_eq hβ, ?_⟩, ?_⟩
  · intro ℓ _ j G _ ρ frob_v hchar
    exact (trace_eq_map_satakeRationalTrace_of_charpolyRev i_inf j
      (map_satakeRationalPoly_of_exists_map_eq hβ) hchar).2
  · rintro q' ⟨hq', _⟩
    exact i_inf.injective (hq'.trans (apply_satakeRationalTrace_of_exists_map_eq hβ).symm)

/-- **Number-Field Arithmetic Frobenius Specialization**: for any field $F$, ideal $Q$ of
$\mathcal{O}_{\overline{F}}$, and arithmetic Frobenius $\sigma \in \mathrm{Gal}(\overline{F} / F)$
at $Q$, matching `(glRepresentation ρ σ).projectiveCharpolyRev` with `P.map j` forces
`Matrix.trace (ρ σ) = j (satakeRationalTrace i_inf β)` independently of $(\ell, j, Q, \sigma)$. -/
theorem arithFrob_trace_eq_map_satakeRationalTrace {F : Type*} [Field F]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (j : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    {β : Fin n → ℂ} {P : (AlgebraicClosure ℚ)[X]}
    (hP : P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly β)
    (ρ : Field.absoluteGaloisGroup F →* GL (Fin n) (PadicAlgCl ℓ))
    (Q : Ideal (𝓞 (AlgebraicClosure F)))
    (σ : Field.absoluteGaloisGroup F)
    (_hσ : IsArithFrobAt (M := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F) σ Q)
    (hchar : (glRepresentation ρ σ).projectiveCharpolyRev = P.map j) :
    Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      j (satakeRationalTrace i_inf β) :=
  (padic_frobenius_trace_eq_map_satakeRationalTrace ℓ i_inf j hP ρ σ hchar).2

/-- **Diagonal $\mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ Realization**:
for any prime $\ell$, embeddings $i_\infty$ and $j$, and tuple
$\gamma : \mathrm{Fin}\,n \to (\overline{\mathbb{Q}})^\times$, the diagonal representation of
$\mathrm{Multiplicative}\,\mathbb{Z}$ sending $m$ to $\mathrm{diag}(j(\gamma_k)^m)$ has reversed
characteristic polynomial `(satakeRationalPoly i_inf (fun k ↦ i_inf (γ k))).map j` and trace
`j (satakeRationalTrace i_inf (fun k ↦ i_inf (γ k))) = ∑ k, j (γ k)` at the generator `ofAdd 1`. -/
theorem exists_diagonal_padic_frobenius_trace (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (j : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (γ : Fin n → (AlgebraicClosure ℚ)ˣ) :
    ∃ ρ : Multiplicative ℤ →* GL (Fin n) (PadicAlgCl ℓ),
      (glRepresentation ρ (Multiplicative.ofAdd 1)).projectiveCharpolyRev =
        (satakeRationalPoly i_inf (fun k ↦ i_inf (γ k : AlgebraicClosure ℚ))).map j ∧
      Matrix.trace (ρ (Multiplicative.ofAdd 1) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        j (satakeRationalTrace i_inf (fun k ↦ i_inf (γ k : AlgebraicClosure ℚ))) := by
  let ρ : Multiplicative ℤ →* GL (Fin n) (PadicAlgCl ℓ) :=
    { toFun := fun g ↦
        AutomorphicForm.diagonalGL (fun k ↦ (Units.map j.toMonoidHom (γ k)) ^
          Multiplicative.toAdd g)
      map_one' := by
        apply Units.ext
        refine Matrix.ext fun a b ↦ ?_
        simp [AutomorphicForm.coe_diagonalGL]
      map_mul' := fun g₁ g₂ ↦ by
        apply Units.ext
        rw [Units.val_mul, AutomorphicForm.coe_diagonalGL, AutomorphicForm.coe_diagonalGL,
          AutomorphicForm.coe_diagonalGL, Matrix.diagonal_mul_diagonal]
        refine Matrix.ext fun a b ↦ ?_
        by_cases hab : a = b
        · subst hab
          simp only [Matrix.diagonal_apply_eq, toAdd_mul]
          rw [_root_.zpow_add, Units.val_mul]
        · simp [hab] }
  have hdiag : (ρ (Multiplicative.ofAdd 1) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      Matrix.diagonal (fun k ↦ j (γ k : AlgebraicClosure ℚ)) := by
    refine Matrix.ext fun a b ↦ ?_
    by_cases hab : a = b
    · subst hab
      simp [ρ, AutomorphicForm.coe_diagonalGL]
    · simp [ρ, AutomorphicForm.coe_diagonalGL, hab]
  have hchar : (glRepresentation ρ (Multiplicative.ofAdd 1)).projectiveCharpolyRev =
      (satakeRationalPoly i_inf (fun k ↦ i_inf (γ k : AlgebraicClosure ℚ))).map j := by
    rw [projectiveCharpolyRev_glRepresentation, hdiag, Matrix.charpolyRev_diagonal,
      satakeRationalPoly_comp_apply, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp
  refine ⟨ρ, hchar, ?_⟩
  exact (padic_frobenius_trace_eq_map_satakeRationalTrace ℓ i_inf j
    (map_satakeRationalPoly_of_exists_map_eq
      ⟨∏ k : Fin n, (1 - C (γ k : AlgebraicClosure ℚ) * X), by
        simp [AutomorphicForm.unramifiedSatakeInvPoly_def, Polynomial.map_prod]⟩)
    ρ (Multiplicative.ofAdd 1) hchar).2

/-- **Rank-One Rationality Necessity and Sufficiency**: for $z \in \mathbb{C}$, the singleton
Satake polynomial `unramifiedSatakeInvPoly (fun _ : Fin 1 ↦ z)` lifts along $i_\infty$ if and only
if $z \in i_\infty(\overline{\mathbb{Q}})$. -/
theorem unramifiedSatakeInvPoly_singleton_lifts_iff
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (z : ℂ) :
    (∃ P : (AlgebraicClosure ℚ)[X],
      P.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly (fun _ : Fin 1 ↦ z)) ↔
      z ∈ i_inf.range := by
  refine ⟨?_, fun ⟨q, hq⟩ ↦ ⟨1 - C q * X, ?_⟩⟩
  · rintro ⟨P, hP⟩
    refine ⟨-P.coeff 1, ?_⟩
    have hc := congrArg (fun Q : ℂ[X] ↦ Q.coeff 1) hP
    rw [Polynomial.coeff_map, coeff_one_unramifiedSatakeInvPoly, Fin.sum_univ_one] at hc
    rw [map_neg, hc, neg_neg]
  · subst hq
    simp [AutomorphicForm.unramifiedSatakeInvPoly_def]

end FrobeniusTraceRationality

end GaloisRep

end PaperLib
