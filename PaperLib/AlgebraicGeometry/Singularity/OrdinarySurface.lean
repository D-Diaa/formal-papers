module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordinary Surface Singularities, First Polars, and Whitney Pinch Points

Polynomial, Jacobian-ideal, primary-decomposition, and first-polar theory for canonical local
ordinary surface singularities and double-cover surface singularities in `MvPolynomial (Fin 3) R`
and `MvPolynomial (Fin (n + 1)) R` over arbitrary commutative rings and fields.

## Main declarations

- Canonical surface polynomials (`eval`/`aeval`/`pderiv`): `MvPolynomial.nodalSurfacePoly`,
  `MvPolynomial.nodalSurfacePoly_eq_mul`, `MvPolynomial.whitneyPinchPoly`,
  `MvPolynomial.ordinaryTriplePoly`, `MvPolynomial.doubleCoverSurfacePoly`.
- Singular Jacobian ideals and primary decompositions: `MvPolynomial.singularJacobianIdeal`,
  `MvPolynomial.singularJacobianIdeal_nodalSurfacePoly`,
  `MvPolynomial.singularJacobianIdeal_ordinaryTriplePoly`,
  `MvPolynomial.singularJacobianIdeal_ordinaryTriplePoly_eq_inf`,
  `MvPolynomial.singularJacobianIdeal_whitneyPinchPoly`,
  `MvPolynomial.singularJacobianIdeal_whitneyPinchPoly_eq_inf`,
  `MvPolynomial.X_one_notMem_singularJacobianIdeal_whitneyPinchPoly`,
  `MvPolynomial.singularJacobianIdeal_whitneyPinchPoly_ne_radical`,
  `MvPolynomial.whitneyEmbeddedQuotEquiv`, `MvPolynomial.finrank_whitneyEmbeddedQuot`,
  `MvPolynomial.singularJacobianIdeal_doubleCoverSurfacePoly`,
  `MvPolynomial.forall_mem_singularJacobianIdeal_doubleCoverSurfacePoly_eval_eq_zero_iff`.
- First polars and Whitney pinch tangency: `MvPolynomial.firstPolar`,
  `MvPolynomial.isHomogeneous_firstPolar`, `MvPolynomial.eval_firstPolar_self`,
  `MvPolynomial.ideal_span_range_firstPolar_eq`, `MvPolynomial.forall_eval_firstPolar_eq_zero_iff`,
  `MvPolynomial.firstPolar_whitneyPinchPoly`,
  `MvPolynomial.eval_zero_pderiv_firstPolar_whitneyPinchPoly`,
  `MvPolynomial.exists_eval_zero_pderiv_firstPolar_whitneyPinchPoly_ne_zero_iff`,
  `MvPolynomial.sum_mul_eval_zero_pderiv_firstPolar_whitneyPinchPoly_eq_zero_iff`.
- Rational `[Nontrivial]` witnesses: `MvPolynomial.witness_nodal_vs_whitneyPinch_rat`,
  `MvPolynomial.witness_finrank_whitneyEmbeddedQuot_rat`,
  `MvPolynomial.witness_firstPolar_whitneyPinch_smooth_and_singular_rat`.
-/

public section

namespace MvPolynomial

section PrivateHelpers

private lemma span_mem₀ {α : Type*} [CommRing α] {a : α} {s : Set α} :
    a ∈ Ideal.span (insert a s) := Ideal.subset_span (Set.mem_insert a s)

private lemma span_mem₁ {α : Type*} [CommRing α] {a b : α} {s : Set α} :
    b ∈ Ideal.span (insert a (insert b s)) :=
  Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_insert b s))

private lemma span_mem₁_last {α : Type*} [CommRing α] {a b : α} :
    b ∈ Ideal.span ({a, b} : Set α) :=
  Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b))

private lemma span_mem₂ {α : Type*} [CommRing α] {a b c : α} {s : Set α} :
    c ∈ Ideal.span (insert a (insert b (insert c s))) :=
  Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_insert c s)))

private lemma span_mem₂_last {α : Type*} [CommRing α] {a b c : α} :
    c ∈ Ideal.span ({a, b, c} : Set α) :=
  Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c)))

private lemma span_mem₃_last {α : Type*} [CommRing α] {a b c d : α} :
    d ∈ Ideal.span ({a, b, c, d} : Set α) :=
  Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b
    (Set.mem_insert_of_mem c (Set.mem_singleton d))))

private lemma sq_mem {α : Type*} [CommRing α] {I : Ideal α} {a : α} (h : a ∈ I) :
    a ^ 2 ∈ I := by rw [sq]; exact Ideal.mul_mem_left I a h

private lemma pderiv_rename_eq_zero_of_notMem_range {R σ τ : Type*} [CommSemiring R]
    {f : σ → τ} {t : τ} (ht : t ∉ Set.range f) (h : MvPolynomial σ R) :
    pderiv t (rename f h) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hmem ↦ ?_
  rcases Finset.mem_image.mp (vars_rename f h hmem) with ⟨s, _, rfl⟩
  exact ht ⟨s, rfl⟩

private lemma mem_of_two_mul_mem {R σ : Type*} [CommRing R] {I : Ideal (MvPolynomial σ R)}
    (h2 : IsUnit (2 : R)) {p : MvPolynomial σ R} (hp : 2 * p ∈ I) : p ∈ I := by
  obtain ⟨u, hu⟩ := h2
  have h : p = C (↑u⁻¹ : R) * (2 * p) := by
    rw [← map_ofNat C 2, ← mul_assoc, ← map_mul, ← hu, Units.inv_mul, map_one, one_mul]
  exact h ▸ Ideal.mul_mem_left I _ hp

private def vanishingCoeffIdeal {R σ : Type*} [CommRing R] (S : Set (σ →₀ ℕ))
    (hS : ∀ a b, a + b ∈ S → b ∈ S) : Ideal (MvPolynomial σ R) where
  carrier := {P | ∀ m ∈ S, P.coeff m = 0}
  zero_mem' _ _ := by simp
  add_mem' {P Q} hP hQ m hm := by simp [hP m hm, hQ m hm]
  smul_mem' _ {P} hP m hm := by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx; rw [hP x.2 (hS x.1 x.2 (hx.symm ▸ hm)), mul_zero]

private lemma coeff_X_pow_eq_zero_of_lt {R σ : Type*} [CommRing R] {i : σ} {k : ℕ}
    {d : σ →₀ ℕ} (hd : d i < k) : (X i ^ k : MvPolynomial σ R).coeff d = 0 := by
  classical
  rw [X_pow_eq_monomial, coeff_monomial]
  split_ifs with h
  · have hk : k = d i := by simpa using congrArg (fun f : σ →₀ ℕ ↦ f i) h
    omega
  · rfl

private lemma coeff_eq_zero_of_mem_span_X_pair {R : Type*} [CommRing R] {i j : Fin 3}
    {P : MvPolynomial (Fin 3) R} (hP : P ∈ Ideal.span ({X i, X j} : Set (MvPolynomial (Fin 3) R)))
    {m : Fin 3 →₀ ℕ} (hi : m i = 0) (hj : m j = 0) : P.coeff m = 0 := by
  let I : Ideal (MvPolynomial (Fin 3) R) :=
    vanishingCoeffIdeal {d | d i = 0 ∧ d j = 0} fun _ _ ⟨h1, h2⟩ ↦
      ⟨Nat.eq_zero_of_add_eq_zero_left h1, Nat.eq_zero_of_add_eq_zero_left h2⟩
  have hle : Ideal.span ({X i, X j} : Set (MvPolynomial (Fin 3) R)) ≤ I := by
    rw [Ideal.span_le]; rintro _ (rfl | rfl) d ⟨hd1, hd2⟩
    · simpa using coeff_X_pow_eq_zero_of_lt (R := R) (i := i) (k := 1) (d := d) (by omega)
    · simpa using coeff_X_pow_eq_zero_of_lt (R := R) (i := j) (k := 1) (d := d) (by omega)
  exact hle hP m ⟨hi, hj⟩

private lemma coeff_eq_zero_of_mem_whitneyEmbeddedIdeal {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin 3) R}
    (hP : P ∈ Ideal.span ({X 0, X 1 ^ 2, X 2} : Set (MvPolynomial (Fin 3) R)))
    {m : Fin 3 →₀ ℕ} (h0 : m 0 = 0) (h1 : m 1 ≤ 1) (h2 : m 2 = 0) : P.coeff m = 0 := by
  let I : Ideal (MvPolynomial (Fin 3) R) :=
    vanishingCoeffIdeal {d | d 0 = 0 ∧ d 1 ≤ 1 ∧ d 2 = 0} fun a b ⟨h0', h1', h2'⟩ ↦
      ⟨Nat.eq_zero_of_add_eq_zero_left h0',
        le_trans (Nat.le_add_left (b 1) (a 1)) h1', Nat.eq_zero_of_add_eq_zero_left h2'⟩
  have hle : Ideal.span ({X 0, X 1 ^ 2, X 2} : Set (MvPolynomial (Fin 3) R)) ≤ I := by
    rw [Ideal.span_le]; rintro _ (rfl | rfl | rfl) d ⟨hd0, hd1, hd2⟩
    · simpa using coeff_X_pow_eq_zero_of_lt (R := R) (i := (0 : Fin 3)) (k := 1) (by omega)
    · exact coeff_X_pow_eq_zero_of_lt (R := R) (i := (1 : Fin 3)) (k := 2) (by omega)
    · simpa using coeff_X_pow_eq_zero_of_lt (R := R) (i := (2 : Fin 3)) (k := 1) (by omega)
  exact hle hP m ⟨h0, h1, h2⟩

private lemma monomial_mem_of_monomial_one_mem {R σ : Type*} [CommRing R]
    {I : Ideal (MvPolynomial σ R)} {d m : σ →₀ ℕ} (hdm : d ≤ m)
    (hd : monomial d (1 : R) ∈ I) (r : R) : monomial m r ∈ I := by
  have hmul : monomial (m - d) r * monomial d 1 = monomial m r := by
    rw [monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hdm]
  exact hmul ▸ Ideal.mul_mem_left I _ hd

private lemma monomial_mem_of_X_pow_mem {R : Type*} [CommRing R]
    {I : Ideal (MvPolynomial (Fin 3) R)} {i : Fin 3} {k : ℕ} {m : Fin 3 →₀ ℕ}
    (hi : k ≤ m i) (hmem : X i ^ k ∈ I) (r : R) : monomial m r ∈ I :=
  monomial_mem_of_monomial_one_mem (Finsupp.single_le_iff.mpr hi)
    (by rwa [← X_pow_eq_monomial]) r

private lemma monomial_mem_of_X_mul_X_mem {R : Type*} [CommRing R]
    {I : Ideal (MvPolynomial (Fin 3) R)} {i j : Fin 3} (hij : i ≠ j) {m : Fin 3 →₀ ℕ}
    (hi : 1 ≤ m i) (hj : 1 ≤ m j) (hmem : X i * X j ∈ I) (r : R) : monomial m r ∈ I := by
  refine monomial_mem_of_monomial_one_mem (d := Finsupp.single i 1 + Finsupp.single j 1)
    (fun t ↦ ?_) (by rwa [← mul_one (1 : R), ← monomial_mul_monomial, ← X, ← X]) r
  by_cases hti : t = i
  · subst hti; simp [hij.symm, hi]
  · by_cases htj : t = j
    · subst htj; simp [hij, hj]
    · simp [Ne.symm hti, Ne.symm htj]

end PrivateHelpers

/-! ### Canonical local surface singularity polynomials -/

section CanonicalSurfacePolys

variable {R : Type*} [CommRing R]

/-- The normal-crossing double line (nodal surface) polynomial $x^2 - y^2 \in R[x, y, z]$. -/
noncomputable def nodalSurfacePoly : MvPolynomial (Fin 3) R := X 0 ^ 2 - X 1 ^ 2

theorem nodalSurfacePoly_def :
    (nodalSurfacePoly : MvPolynomial (Fin 3) R) = X 0 ^ 2 - X 1 ^ 2 := by rfl

/-- Factorization of the nodal surface polynomial as $(x - y)(x + y)$. -/
theorem nodalSurfacePoly_eq_mul :
    (nodalSurfacePoly : MvPolynomial (Fin 3) R) = (X 0 - X 1) * (X 0 + X 1) := by
  rw [nodalSurfacePoly_def]; ring

@[simp, grind =] theorem eval_nodalSurfacePoly (x : Fin 3 → R) :
    eval x nodalSurfacePoly = x 0 ^ 2 - x 1 ^ 2 := by simp [nodalSurfacePoly_def]

@[simp, grind =] theorem aeval_nodalSurfacePoly {S : Type*} [CommRing S] [Algebra R S]
    (x : Fin 3 → S) : aeval x (nodalSurfacePoly (R := R)) = x 0 ^ 2 - x 1 ^ 2 := by
  simp [nodalSurfacePoly_def]

@[simp, grind =] theorem pderiv_nodalSurfacePoly_zero :
    pderiv 0 (nodalSurfacePoly (R := R)) = 2 * X 0 := by simp [nodalSurfacePoly_def]

@[simp, grind =] theorem pderiv_nodalSurfacePoly_one :
    pderiv 1 (nodalSurfacePoly (R := R)) = -(2 * X 1) := by simp [nodalSurfacePoly_def]

@[simp, grind =] theorem pderiv_nodalSurfacePoly_two :
    pderiv 2 (nodalSurfacePoly (R := R)) = 0 := by simp [nodalSurfacePoly_def]

/-- The Whitney umbrella (pinch point) surface polynomial $x^2 - z y^2 \in R[x, y, z]$. -/
noncomputable def whitneyPinchPoly : MvPolynomial (Fin 3) R := X 0 ^ 2 - X 2 * X 1 ^ 2

theorem whitneyPinchPoly_def :
    (whitneyPinchPoly : MvPolynomial (Fin 3) R) = X 0 ^ 2 - X 2 * X 1 ^ 2 := by rfl

@[simp, grind =] theorem eval_whitneyPinchPoly (x : Fin 3 → R) :
    eval x whitneyPinchPoly = x 0 ^ 2 - x 2 * x 1 ^ 2 := by simp [whitneyPinchPoly_def]

@[simp, grind =] theorem aeval_whitneyPinchPoly {S : Type*} [CommRing S] [Algebra R S]
    (x : Fin 3 → S) : aeval x (whitneyPinchPoly (R := R)) = x 0 ^ 2 - x 2 * x 1 ^ 2 := by
  simp [whitneyPinchPoly_def]

@[simp, grind =] theorem pderiv_whitneyPinchPoly_zero :
    pderiv 0 (whitneyPinchPoly (R := R)) = 2 * X 0 := by simp [whitneyPinchPoly_def]

@[simp, grind =] theorem pderiv_whitneyPinchPoly_one :
    pderiv 1 (whitneyPinchPoly (R := R)) = -(2 * X 1 * X 2) := by
  simp only [whitneyPinchPoly_def, map_sub, pderiv_pow, pderiv_mul, pderiv_X_self,
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  ring

@[simp, grind =] theorem pderiv_whitneyPinchPoly_two :
    pderiv 2 (whitneyPinchPoly (R := R)) = -(X 1 ^ 2) := by simp [whitneyPinchPoly_def]

/-- The ordinary triple point surface polynomial $x y z \in R[x, y, z]$. -/
noncomputable def ordinaryTriplePoly : MvPolynomial (Fin 3) R := X 0 * X 1 * X 2

theorem ordinaryTriplePoly_def :
    (ordinaryTriplePoly : MvPolynomial (Fin 3) R) = X 0 * X 1 * X 2 := by rfl

@[simp, grind =] theorem eval_ordinaryTriplePoly (x : Fin 3 → R) :
    eval x ordinaryTriplePoly = x 0 * x 1 * x 2 := by simp [ordinaryTriplePoly_def]

@[simp, grind =] theorem aeval_ordinaryTriplePoly {S : Type*} [CommRing S] [Algebra R S]
    (x : Fin 3 → S) : aeval x (ordinaryTriplePoly (R := R)) = x 0 * x 1 * x 2 := by
  simp [ordinaryTriplePoly_def]

@[simp, grind =] theorem pderiv_ordinaryTriplePoly_zero :
    pderiv 0 (ordinaryTriplePoly (R := R)) = X 1 * X 2 := by
  simp only [ordinaryTriplePoly_def, pderiv_mul, pderiv_X_self,
    pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  ring

@[simp, grind =] theorem pderiv_ordinaryTriplePoly_one :
    pderiv 1 (ordinaryTriplePoly (R := R)) = X 0 * X 2 := by
  simp only [ordinaryTriplePoly_def, pderiv_mul, pderiv_X_self,
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  ring

@[simp, grind =] theorem pderiv_ordinaryTriplePoly_two :
    pderiv 2 (ordinaryTriplePoly (R := R)) = X 0 * X 1 := by simp [ordinaryTriplePoly_def]

/-- The local double-cover surface polynomial $z^2 - h(x, y) \in R[x, y, z]$ attached to a branch
curve polynomial $h \in R[x, y]$. -/
noncomputable def doubleCoverSurfacePoly (h : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 3) R :=
  X 2 ^ 2 - rename Fin.castSucc h

theorem doubleCoverSurfacePoly_def (h : MvPolynomial (Fin 2) R) :
    doubleCoverSurfacePoly h = X 2 ^ 2 - rename Fin.castSucc h := by rfl

@[simp, grind =] theorem eval_doubleCoverSurfacePoly
    (h : MvPolynomial (Fin 2) R) (x : Fin 3 → R) :
    eval x (doubleCoverSurfacePoly h) = x 2 ^ 2 - eval (x ∘ Fin.castSucc) h := by
  simp [doubleCoverSurfacePoly_def, eval_rename]

@[simp, grind =] theorem aeval_doubleCoverSurfacePoly {S : Type*} [CommRing S] [Algebra R S]
    (h : MvPolynomial (Fin 2) R) (x : Fin 3 → S) :
    aeval x (doubleCoverSurfacePoly h) = x 2 ^ 2 - aeval (x ∘ Fin.castSucc) h := by
  simp [doubleCoverSurfacePoly_def, aeval_rename]

theorem pderiv_doubleCoverSurfacePoly_castSucc (h : MvPolynomial (Fin 2) R) (i : Fin 2) :
    pderiv i.castSucc (doubleCoverSurfacePoly h) = -rename Fin.castSucc (pderiv i h) := by
  have hne : (2 : Fin 3) ≠ i.castSucc := by fin_cases i <;> decide
  rw [doubleCoverSurfacePoly_def, map_sub, pderiv_pow, pderiv_X_of_ne hne, mul_zero, zero_sub,
    pderiv_rename (Fin.castSucc_injective 2)]

@[simp, grind =] theorem pderiv_doubleCoverSurfacePoly_zero (h : MvPolynomial (Fin 2) R) :
    pderiv 0 (doubleCoverSurfacePoly h) = -rename Fin.castSucc (pderiv 0 h) :=
  pderiv_doubleCoverSurfacePoly_castSucc h 0

@[simp, grind =] theorem pderiv_doubleCoverSurfacePoly_one (h : MvPolynomial (Fin 2) R) :
    pderiv 1 (doubleCoverSurfacePoly h) = -rename Fin.castSucc (pderiv 1 h) :=
  pderiv_doubleCoverSurfacePoly_castSucc h 1

@[simp, grind =] theorem pderiv_doubleCoverSurfacePoly_two (h : MvPolynomial (Fin 2) R) :
    pderiv 2 (doubleCoverSurfacePoly h) = 2 * X 2 := by
  have hnot : (2 : Fin 3) ∉ Set.range (Fin.castSucc : Fin 2 → Fin 3) := by
    rintro ⟨i, hi⟩; fin_cases i <;> simp at hi
  rw [doubleCoverSurfacePoly_def, map_sub, pderiv_pow, pderiv_X_self,
    pderiv_rename_eq_zero_of_notMem_range hnot]; ring

end CanonicalSurfacePolys

/-! ### Singular Jacobian ideals, primary decompositions, and embedded length-2 pinch point -/

section SingularJacobianIdeals

variable {R : Type*} [CommRing R]

/-- The singular Jacobian ideal $(F, \partial_i F : i \in \sigma)$ cutting out the singular
subscheme of the hypersurface $F = 0$. -/
noncomputable def singularJacobianIdeal {σ : Type*} (F : MvPolynomial σ R) :
    Ideal (MvPolynomial σ R) :=
  Ideal.span ({F} ∪ Set.range (fun i ↦ pderiv i F))

theorem singularJacobianIdeal_def {σ : Type*} (F : MvPolynomial σ R) :
    singularJacobianIdeal F = Ideal.span ({F} ∪ Set.range (fun i ↦ pderiv i F)) := by rfl

@[simp] theorem self_mem_singularJacobianIdeal {σ : Type*} (F : MvPolynomial σ R) :
    F ∈ singularJacobianIdeal F := Ideal.subset_span (Set.mem_union_left _ rfl)

@[simp] theorem pderiv_mem_singularJacobianIdeal {σ : Type*} (F : MvPolynomial σ R) (i : σ) :
    pderiv i F ∈ singularJacobianIdeal F := Ideal.subset_span (Set.mem_union_right _ ⟨i, rfl⟩)

@[simp, grind =] theorem singularJacobianIdeal_le_iff {σ : Type*} {F : MvPolynomial σ R}
    {I : Ideal (MvPolynomial σ R)} :
    singularJacobianIdeal F ≤ I ↔ F ∈ I ∧ ∀ i, pderiv i F ∈ I := by
  rw [singularJacobianIdeal_def, Ideal.span_le, Set.union_subset_iff, Set.singleton_subset_iff,
    Set.range_subset_iff]; rfl

theorem singularJacobianIdeal_eq_sup {σ : Type*} (F : MvPolynomial σ R) :
    singularJacobianIdeal F = Ideal.span {F} ⊔ Ideal.span (Set.range (fun i ↦ pderiv i F)) := by
  rw [singularJacobianIdeal_def, Ideal.span_union]

/-- A point $x \in R^\sigma$ annihilates the singular Jacobian ideal of $F$ if and only if $F$ and
all partial derivatives $\partial_i F$ vanish at $x$. -/
theorem forall_mem_singularJacobianIdeal_eval_eq_zero_iff {σ : Type*} (F : MvPolynomial σ R)
    (x : σ → R) :
    (∀ P ∈ singularJacobianIdeal F, eval x P = 0) ↔
      eval x F = 0 ∧ ∀ i, eval x (pderiv i F) = 0 := by
  change singularJacobianIdeal F ≤ RingHom.ker (eval x) ↔ _
  rw [singularJacobianIdeal_le_iff]; rfl

/-- Over any commutative ring with $2 \in R^\times$, the singular Jacobian ideal of the nodal
surface $x^2 - y^2 = 0$ is the reduced double-line ideal $(x, y)$. -/
theorem singularJacobianIdeal_nodalSurfacePoly (h2 : IsUnit (2 : R)) :
    singularJacobianIdeal (nodalSurfacePoly (R := R)) = Ideal.span {X 0, X 1} := by
  apply le_antisymm
  · rw [singularJacobianIdeal_le_iff]
    refine ⟨(nodalSurfacePoly_def (R := R)).symm ▸
      Ideal.sub_mem _ (sq_mem span_mem₀) (sq_mem span_mem₁_last), fun i ↦ ?_⟩
    fin_cases i
    · exact (pderiv_nodalSurfacePoly_zero (R := R)).symm ▸ Ideal.mul_mem_left _ 2 span_mem₀
    · exact (pderiv_nodalSurfacePoly_one (R := R)).symm ▸
        Submodule.neg_mem _ (Ideal.mul_mem_left _ 2 span_mem₁_last)
    · exact (pderiv_nodalSurfacePoly_two (R := R)).symm ▸ Ideal.zero_mem _
  · rw [Ideal.span_le]; rintro _ (rfl | rfl)
    · exact mem_of_two_mul_mem h2
        (by simpa using pderiv_mem_singularJacobianIdeal (nodalSurfacePoly (R := R)) 0)
    · refine mem_of_two_mul_mem h2 ?_
      simpa using Submodule.neg_mem _
        (pderiv_mem_singularJacobianIdeal (nodalSurfacePoly (R := R)) 1)

/-- The singular Jacobian ideal of the ordinary triple point $x y z = 0$ is generated by the three
pairwise coordinate products $(y z, x z, x y)$. -/
theorem singularJacobianIdeal_ordinaryTriplePoly :
    singularJacobianIdeal (ordinaryTriplePoly (R := R)) =
      Ideal.span {X 1 * X 2, X 0 * X 2, X 0 * X 1} := by
  apply le_antisymm
  · rw [singularJacobianIdeal_le_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [ordinaryTriplePoly_def, mul_assoc]; exact Ideal.mul_mem_left _ (X 0) span_mem₀
    · fin_cases i
      · exact (pderiv_ordinaryTriplePoly_zero (R := R)).symm ▸ span_mem₀
      · exact (pderiv_ordinaryTriplePoly_one (R := R)).symm ▸ span_mem₁
      · exact (pderiv_ordinaryTriplePoly_two (R := R)).symm ▸ span_mem₂_last
  · rw [Ideal.span_le]; rintro _ (rfl | rfl | rfl)
    · simpa using pderiv_mem_singularJacobianIdeal (ordinaryTriplePoly (R := R)) 0
    · simpa using pderiv_mem_singularJacobianIdeal (ordinaryTriplePoly (R := R)) 1
    · simpa using pderiv_mem_singularJacobianIdeal (ordinaryTriplePoly (R := R)) 2

/-- Primary decomposition of the singular Jacobian ideal of the ordinary triple point $x y z = 0$
into the intersection of the three coordinate-axis prime ideals $(x, y) \cap (x, z) \cap (y, z)$. -/
theorem singularJacobianIdeal_ordinaryTriplePoly_eq_inf :
    singularJacobianIdeal (ordinaryTriplePoly (R := R)) =
      Ideal.span {X 0, X 1} ⊓ Ideal.span {X 0, X 2} ⊓ Ideal.span {X 1, X 2} := by
  rw [singularJacobianIdeal_ordinaryTriplePoly]
  apply le_antisymm
  · refine le_inf (le_inf ?_ ?_) ?_
    · rw [Ideal.span_le]; rintro _ (rfl | rfl | rfl)
      · exact Ideal.mul_mem_right _ _ span_mem₁_last
      · exact Ideal.mul_mem_right _ _ span_mem₀
      · exact Ideal.mul_mem_right _ _ span_mem₀
    · rw [Ideal.span_le]; rintro _ (rfl | rfl | rfl)
      · exact Ideal.mul_mem_left _ _ span_mem₁_last
      · exact Ideal.mul_mem_right _ _ span_mem₀
      · exact Ideal.mul_mem_right _ _ span_mem₀
    · rw [Ideal.span_le]; rintro _ (rfl | rfl | rfl)
      · exact Ideal.mul_mem_right _ _ span_mem₀
      · exact Ideal.mul_mem_left _ _ span_mem₁_last
      · exact Ideal.mul_mem_left _ _ span_mem₀
  · intro P ⟨⟨h01, h02⟩, h12⟩
    rw [P.as_sum]; refine Ideal.sum_mem _ fun m hm ↦ ?_
    have hne : P.coeff m ≠ 0 := mem_support_iff.mp hm
    by_cases h0 : m 0 = 0
    · exact monomial_mem_of_X_mul_X_mem (by decide)
        (Nat.one_le_iff_ne_zero.mpr fun h ↦ hne (coeff_eq_zero_of_mem_span_X_pair h01 h0 h))
        (Nat.one_le_iff_ne_zero.mpr fun h ↦ hne (coeff_eq_zero_of_mem_span_X_pair h02 h0 h))
        span_mem₀ _
    · by_cases h1 : m 1 = 0
      · exact monomial_mem_of_X_mul_X_mem (by decide) (Nat.one_le_iff_ne_zero.mpr h0)
          (Nat.one_le_iff_ne_zero.mpr fun h ↦ hne (coeff_eq_zero_of_mem_span_X_pair h12 h1 h))
          span_mem₁ _
      · exact monomial_mem_of_X_mul_X_mem (by decide) (Nat.one_le_iff_ne_zero.mpr h0)
          (Nat.one_le_iff_ne_zero.mpr h1) span_mem₂_last _

private lemma singularJacobianIdeal_whitneyPinchPoly_le :
    singularJacobianIdeal (whitneyPinchPoly (R := R)) ≤ Ideal.span {X 0, X 1 ^ 2, X 1 * X 2} := by
  rw [singularJacobianIdeal_le_iff]
  refine ⟨(whitneyPinchPoly_def (R := R)).symm ▸
    Ideal.sub_mem _ (sq_mem span_mem₀) (Ideal.mul_mem_left _ (X 2) span_mem₁), fun i ↦ ?_⟩
  fin_cases i
  · exact (pderiv_whitneyPinchPoly_zero (R := R)).symm ▸ Ideal.mul_mem_left _ 2 span_mem₀
  · have h : pderiv 1 (whitneyPinchPoly (R := R)) = -(2 * (X 1 * X 2)) := by
      rw [pderiv_whitneyPinchPoly_one]; ring
    exact h ▸ Submodule.neg_mem _ (Ideal.mul_mem_left _ 2 span_mem₂_last)
  · exact (pderiv_whitneyPinchPoly_two (R := R)).symm ▸ Submodule.neg_mem _ span_mem₁

/-- Over any commutative ring with $2 \in R^\times$, the singular Jacobian ideal of the Whitney
pinch point $x^2 - z y^2 = 0$ is $(x, y^2, y z)$. -/
theorem singularJacobianIdeal_whitneyPinchPoly (h2 : IsUnit (2 : R)) :
    singularJacobianIdeal (whitneyPinchPoly (R := R)) = Ideal.span {X 0, X 1 ^ 2, X 1 * X 2} := by
  refine le_antisymm singularJacobianIdeal_whitneyPinchPoly_le ?_
  rw [Ideal.span_le]; rintro _ (rfl | rfl | rfl)
  · exact mem_of_two_mul_mem h2
      (by simpa using pderiv_mem_singularJacobianIdeal (whitneyPinchPoly (R := R)) 0)
  · simpa using Submodule.neg_mem _
      (pderiv_mem_singularJacobianIdeal (whitneyPinchPoly (R := R)) 2)
  · exact mem_of_two_mul_mem h2 (by
      have h : 2 * (X 1 * X 2 : MvPolynomial (Fin 3) R) = -pderiv 1 whitneyPinchPoly := by
        simp; ring
      exact h ▸ Submodule.neg_mem _ (pderiv_mem_singularJacobianIdeal _ 1))

/-- Primary decomposition of the Whitney pinch Jacobian ideal $(x, y^2, y z) = (x, y) \cap
(x, y^2, z)$ over any commutative ring, exhibiting the length-$2$ embedded component at the
origin. -/
theorem singularJacobianIdeal_whitneyPinchPoly_eq_inf :
    Ideal.span ({X 0, X 1 ^ 2, X 1 * X 2} : Set (MvPolynomial (Fin 3) R)) =
      Ideal.span {X 0, X 1} ⊓ Ideal.span {X 0, X 1 ^ 2, X 2} := by
  apply le_antisymm
  · refine le_inf ?_ ?_
    · rw [Ideal.span_le]; rintro _ (rfl | rfl | rfl)
      · exact span_mem₀
      · exact sq_mem span_mem₁_last
      · exact Ideal.mul_mem_right _ _ span_mem₁_last
    · rw [Ideal.span_le]; rintro _ (rfl | rfl | rfl)
      · exact span_mem₀
      · exact span_mem₁
      · exact Ideal.mul_mem_left _ (X 1) span_mem₂_last
  · intro P ⟨h01, hemb⟩
    rw [P.as_sum]; refine Ideal.sum_mem _ fun m hm ↦ ?_
    have hne : P.coeff m ≠ 0 := mem_support_iff.mp hm
    by_cases h0 : m 0 = 0
    · by_cases h1ge2 : 2 ≤ m 1
      · exact monomial_mem_of_X_pow_mem h1ge2 span_mem₁ _
      · exact monomial_mem_of_X_mul_X_mem (by decide)
          (Nat.one_le_iff_ne_zero.mpr fun h ↦ hne (coeff_eq_zero_of_mem_span_X_pair h01 h0 h))
          (Nat.one_le_iff_ne_zero.mpr fun h ↦
            hne (coeff_eq_zero_of_mem_whitneyEmbeddedIdeal hemb h0 (by omega) h))
          span_mem₂_last _
    · exact monomial_mem_of_X_pow_mem (k := 1) (Nat.one_le_iff_ne_zero.mpr h0)
        (by rw [pow_one]; exact span_mem₀) _

/-- Over any nontrivial commutative ring, $y \notin (x^2 - z y^2, 2 x, -2 y z, -y^2)$, showing that
the singular Jacobian ideal of the Whitney pinch point is not radical (even though $y^2$ lies in
it). -/
theorem X_one_notMem_singularJacobianIdeal_whitneyPinchPoly [Nontrivial R] :
    (X 1 : MvPolynomial (Fin 3) R) ∉ singularJacobianIdeal (whitneyPinchPoly (R := R)) := by
  intro hmem
  have hle : singularJacobianIdeal (whitneyPinchPoly (R := R)) ≤
      Ideal.span {X 0, X 1 ^ 2, X 2} :=
    singularJacobianIdeal_whitneyPinchPoly_le.trans
      (singularJacobianIdeal_whitneyPinchPoly_eq_inf.le.trans inf_le_right)
  have hzero := coeff_eq_zero_of_mem_whitneyEmbeddedIdeal (hle hmem)
    (m := Finsupp.single 1 1) (by simp) (by simp) (by simp)
  simp [coeff_X] at hzero

/-- Over any nontrivial commutative ring, the singular Jacobian ideal of the Whitney pinch point is
strictly contained in its radical. -/
theorem singularJacobianIdeal_whitneyPinchPoly_ne_radical [Nontrivial R] :
    (singularJacobianIdeal (whitneyPinchPoly (R := R))).radical ≠
      singularJacobianIdeal (whitneyPinchPoly (R := R)) := by
  intro heq; apply X_one_notMem_singularJacobianIdeal_whitneyPinchPoly (R := R)
  rw [← heq]; refine ⟨2, ?_⟩
  simpa using Submodule.neg_mem _ (pderiv_mem_singularJacobianIdeal (whitneyPinchPoly (R := R)) 2)

private noncomputable def whitneyEmbeddedEvalLin : MvPolynomial (Fin 3) R →ₗ[R] R × R :=
  LinearMap.prod (aeval (0 : Fin 3 → R)).toLinearMap
    ((aeval (0 : Fin 3 → R)).toLinearMap.comp (pderiv (R := R) 1).toLinearMap)

private lemma whitneyEmbeddedEvalLin_apply (P : MvPolynomial (Fin 3) R) :
    whitneyEmbeddedEvalLin P = (eval 0 P, eval 0 (pderiv 1 P)) := by
  change (aeval (0 : Fin 3 → R) P, aeval (0 : Fin 3 → R) (pderiv 1 P)) = _; simp

private lemma eval_zero_pderiv_one_eq_coeff (P : MvPolynomial (Fin 3) R) :
    eval 0 (pderiv 1 P) = P.coeff (Finsupp.single 1 1) := by
  rw [eval_zero, constantCoeff_eq, coeff_pderiv]; simp

private lemma whitneyEmbeddedEvalLin_eq_zero_of_mem {P : MvPolynomial (Fin 3) R}
    (hP : P ∈ Ideal.span ({X 0, X 1 ^ 2, X 2} : Set (MvPolynomial (Fin 3) R))) :
    whitneyEmbeddedEvalLin P = 0 := by
  rw [whitneyEmbeddedEvalLin_apply, eval_zero_pderiv_one_eq_coeff, eval_zero, constantCoeff_eq]
  exact Prod.ext
    (coeff_eq_zero_of_mem_whitneyEmbeddedIdeal hP (by simp) (by simp) (by simp))
    (coeff_eq_zero_of_mem_whitneyEmbeddedIdeal hP (by simp) (by simp) (by simp))

private lemma mem_whitneyEmbeddedIdeal_of_eval_eq_zero {P : MvPolynomial (Fin 3) R}
    (h0 : eval 0 P = 0) (h1 : eval 0 (pderiv 1 P) = 0) :
    P ∈ Ideal.span ({X 0, X 1 ^ 2, X 2} : Set (MvPolynomial (Fin 3) R)) := by
  rw [eval_zero, constantCoeff_eq] at h0; rw [eval_zero_pderiv_one_eq_coeff] at h1
  rw [P.as_sum]; refine Ideal.sum_mem _ fun m hm ↦ ?_
  have hne : P.coeff m ≠ 0 := mem_support_iff.mp hm
  by_cases hm0 : m 0 = 0
  · by_cases hm2 : m 2 = 0
    · by_cases hm1 : 2 ≤ m 1
      · exact monomial_mem_of_X_pow_mem hm1 span_mem₁ _
      · rcases (by omega : m 1 = 0 ∨ m 1 = 1) with hm10 | hm11
        · exact absurd ((by ext k; fin_cases k <;> simp [hm0, hm10, hm2] : m = 0) ▸ h0) hne
        · exact absurd
            ((by ext k; fin_cases k <;> simp [hm0, hm11, hm2] : m = Finsupp.single 1 1) ▸ h1) hne
    · exact monomial_mem_of_X_pow_mem (k := 1) (Nat.one_le_iff_ne_zero.mpr hm2)
        (by rw [pow_one]; exact span_mem₂_last) _
  · exact monomial_mem_of_X_pow_mem (k := 1) (Nat.one_le_iff_ne_zero.mpr hm0)
      (by rw [pow_one]; exact span_mem₀) _

/-- Explicit $R$-linear isomorphism identifying the embedded pinch-point quotient
$R[x, y, z] / (x, y^2, z)$ with $R \times R$ via $P \mapsto (P(0), \partial_y P(0))$. -/
noncomputable def whitneyEmbeddedQuotEquiv :
    (MvPolynomial (Fin 3) R ⧸
      Ideal.span ({X 0, X 1 ^ 2, X 2} : Set (MvPolynomial (Fin 3) R))) ≃ₗ[R] R × R :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ
      ((Ideal.span ({X 0, X 1 ^ 2, X 2} : Set (MvPolynomial (Fin 3) R))).restrictScalars R)
      (whitneyEmbeddedEvalLin (R := R)) fun _ hP ↦ whitneyEmbeddedEvalLin_eq_zero_of_mem hP)
    { toFun := fun ab ↦ Ideal.Quotient.mkₐ R _ (C ab.1 + C ab.2 * X 1)
      map_add' := fun ab cd ↦ by
        rw [← map_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun r ab ↦ by
        rw [RingHom.id_apply, ← map_smul, smul_eq_C_mul]; congr 1
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]; ring }
    (LinearMap.ext fun ab ↦ by
      change whitneyEmbeddedEvalLin (C ab.1 + C ab.2 * X 1) = ab
      rw [whitneyEmbeddedEvalLin_apply]; simp)
    (LinearMap.ext fun q ↦ by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk _ (C (whitneyEmbeddedEvalLin P).1 +
        C (whitneyEmbeddedEvalLin P).2 * X 1) = Ideal.Quotient.mk _ P
      rw [whitneyEmbeddedEvalLin_apply, Ideal.Quotient.eq]
      exact mem_whitneyEmbeddedIdeal_of_eval_eq_zero (by simp) (by simp))

@[simp, grind =] theorem whitneyEmbeddedQuotEquiv_mk (P : MvPolynomial (Fin 3) R) :
    whitneyEmbeddedQuotEquiv (Ideal.Quotient.mk _ P) = (eval 0 P, eval 0 (pderiv 1 P)) := by
  change whitneyEmbeddedEvalLin P = _; exact whitneyEmbeddedEvalLin_apply P

@[simp, grind =] theorem whitneyEmbeddedQuotEquiv_symm_apply (ab : R × R) :
    (whitneyEmbeddedQuotEquiv (R := R)).symm ab = Ideal.Quotient.mk _ (C ab.1 + C ab.2 * X 1) := by
  rfl

/-- Over any field $K$, the embedded component $K[x, y, z] / (x, y^2, z)$ at the Whitney pinch
point has $K$-vector space dimension $2$. -/
theorem finrank_whitneyEmbeddedQuot {K : Type*} [Field K] :
    Module.finrank K (MvPolynomial (Fin 3) K ⧸
      Ideal.span ({X 0, X 1 ^ 2, X 2} : Set (MvPolynomial (Fin 3) K))) = 2 := by
  rw [(whitneyEmbeddedQuotEquiv (R := K)).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Over any commutative ring with $2 \in R^\times$, the singular Jacobian ideal of the local
double-cover surface $z^2 - h(x, y) = 0$ is generated by $z$, $h(x, y)$, and the partial
derivatives $\partial_x h(x, y)$, $\partial_y h(x, y)$. -/
theorem singularJacobianIdeal_doubleCoverSurfacePoly (h2 : IsUnit (2 : R))
    (h : MvPolynomial (Fin 2) R) :
    singularJacobianIdeal (doubleCoverSurfacePoly h) =
      Ideal.span {X 2, rename Fin.castSucc h,
        rename Fin.castSucc (pderiv 0 h), rename Fin.castSucc (pderiv 1 h)} := by
  apply le_antisymm
  · rw [singularJacobianIdeal_le_iff]
    refine ⟨(doubleCoverSurfacePoly_def h).symm ▸
      Ideal.sub_mem _ (sq_mem span_mem₀) span_mem₁, fun i ↦ ?_⟩
    fin_cases i
    · exact (pderiv_doubleCoverSurfacePoly_zero h).symm ▸ Submodule.neg_mem _ span_mem₂
    · exact (pderiv_doubleCoverSurfacePoly_one h).symm ▸ Submodule.neg_mem _ span_mem₃_last
    · exact (pderiv_doubleCoverSurfacePoly_two h).symm ▸ Ideal.mul_mem_left _ 2 span_mem₀
  · rw [Ideal.span_le]
    let J := singularJacobianIdeal (doubleCoverSurfacePoly h)
    have hX2 : (X 2 : MvPolynomial (Fin 3) R) ∈ J := mem_of_two_mul_mem h2
      (by simpa using pderiv_mem_singularJacobianIdeal (doubleCoverSurfacePoly h) 2)
    rintro _ (rfl | rfl | rfl | rfl)
    · exact hX2
    · have hh : rename Fin.castSucc h = X 2 * X 2 - doubleCoverSurfacePoly h := by
        rw [doubleCoverSurfacePoly_def]; ring
      exact hh ▸ Ideal.sub_mem _ (Ideal.mul_mem_left _ (X 2) hX2)
        (self_mem_singularJacobianIdeal _)
    · simpa using Submodule.neg_mem _
        (pderiv_mem_singularJacobianIdeal (doubleCoverSurfacePoly h) 0)
    · simpa using Submodule.neg_mem _
        (pderiv_mem_singularJacobianIdeal (doubleCoverSurfacePoly h) 1)

/-- Over any commutative ring with $2 \in R^\times$, a point $(x, y, z) \in R^3$ lies in the
singular locus of the double-cover surface $z^2 = h(x, y)$ if and only if $z = 0$ and $(x, y)$
lies in the singular locus of the branch curve $h(x, y) = 0$. -/
theorem forall_mem_singularJacobianIdeal_doubleCoverSurfacePoly_eval_eq_zero_iff
    (h2 : IsUnit (2 : R)) (h : MvPolynomial (Fin 2) R) (x : Fin 3 → R) :
    (∀ P ∈ singularJacobianIdeal (doubleCoverSurfacePoly h), eval x P = 0) ↔
      x 2 = 0 ∧ ∀ Q ∈ singularJacobianIdeal h, eval (x ∘ Fin.castSucc) Q = 0 := by
  rw [forall_mem_singularJacobianIdeal_eval_eq_zero_iff,
    forall_mem_singularJacobianIdeal_eval_eq_zero_iff]
  obtain ⟨u, hu⟩ := h2
  constructor
  · rintro ⟨hF, hD⟩
    have hz : x 2 = 0 := by
      have h2x := hD 2
      rw [pderiv_doubleCoverSurfacePoly_two, map_mul, map_ofNat, eval_X] at h2x
      simpa [← mul_assoc, ← hu] using congrArg (fun r ↦ (↑u⁻¹ : R) * r) h2x
    refine ⟨hz, by simpa [hz] using hF, fun i ↦ ?_⟩
    fin_cases i <;> [simpa [eval_rename] using hD 0; simpa [eval_rename] using hD 1]
  · rintro ⟨hz, hh, hDh⟩
    refine ⟨by simp [hz, hh], fun i ↦ ?_⟩
    fin_cases i
    · simpa [eval_rename] using hDh 0
    · simpa [eval_rename] using hDh 1
    · simp [hz]

end SingularJacobianIdeals

/-! ### First polar hypersurfaces -/

section FirstPolarSemiring

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The first polar hypersurface $\sum_{i=0}^n p_i \frac{\partial F}{\partial X_i}$ of a polynomial
$F \in R[X_0, \dots, X_n]$ with respect to a pole $p \in R^{n+1}$. -/
noncomputable def firstPolar (p : Fin (n + 1) → R) (F : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial (Fin (n + 1)) R :=
  ∑ i, C (p i) * pderiv i F

theorem firstPolar_def (p : Fin (n + 1) → R) (F : MvPolynomial (Fin (n + 1)) R) :
    firstPolar p F = ∑ i, C (p i) * pderiv i F := by rfl

@[simp, grind =] theorem eval_firstPolar (p x : Fin (n + 1) → R)
    (F : MvPolynomial (Fin (n + 1)) R) :
    eval x (firstPolar p F) = ∑ i, p i * eval x (pderiv i F) := by simp [firstPolar_def]

@[simp, grind =] theorem aeval_firstPolar {S : Type*} [CommSemiring S] [Algebra R S]
    (p : Fin (n + 1) → R) (x : Fin (n + 1) → S) (F : MvPolynomial (Fin (n + 1)) R) :
    aeval x (firstPolar p F) = ∑ i, algebraMap R S (p i) * aeval x (pderiv i F) := by
  simp [firstPolar_def]

@[simp] theorem firstPolar_zero (F : MvPolynomial (Fin (n + 1)) R) :
    firstPolar (0 : Fin (n + 1) → R) F = 0 := by simp [firstPolar_def]

theorem firstPolar_add (p q : Fin (n + 1) → R) (F : MvPolynomial (Fin (n + 1)) R) :
    firstPolar (p + q) F = firstPolar p F + firstPolar q F := by
  simp [firstPolar_def, add_mul, Finset.sum_add_distrib]

theorem firstPolar_smul (c : R) (p : Fin (n + 1) → R) (F : MvPolynomial (Fin (n + 1)) R) :
    firstPolar (c • p) F = C c * firstPolar p F := by
  simp [firstPolar_def, Finset.mul_sum, mul_assoc]

@[simp] theorem firstPolar_single (i : Fin (n + 1)) (c : R) (F : MvPolynomial (Fin (n + 1)) R) :
    firstPolar (Pi.single i c) F = C c * pderiv i F := by
  rw [firstPolar_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- If $F \in R[X_0, \dots, X_n]$ is homogeneous of degree $d + 1$, then every first polar of $F$
is homogeneous of degree $d$. -/
theorem isHomogeneous_firstPolar {d : ℕ} {F : MvPolynomial (Fin (n + 1)) R}
    (hF : F.IsHomogeneous (d + 1)) (p : Fin (n + 1) → R) :
    (firstPolar p F).IsHomogeneous d := by
  rw [firstPolar_def]
  exact IsHomogeneous.sum _ _ _ fun i _ ↦ by simpa using (hF.pderiv (i := i)).C_mul (p i)

/-- **Euler's polar identity**: if $F$ is homogeneous of degree $d$, then evaluating the first
polar at its own pole $x$ gives $d \cdot F(x)$. -/
theorem eval_firstPolar_self {d : ℕ} {F : MvPolynomial (Fin (n + 1)) R}
    (hF : F.IsHomogeneous d) (x : Fin (n + 1) → R) :
    eval x (firstPolar x F) = (d : R) * eval x F := by
  simpa [eval_firstPolar, nsmul_eq_mul] using congrArg (eval x) hF.sum_X_mul_pderiv

/-- The ideal generated by all first polars of $F$ equals the Jacobian ideal generated by all
partial derivatives $\partial_i F$. -/
theorem ideal_span_range_firstPolar_eq (F : MvPolynomial (Fin (n + 1)) R) :
    Ideal.span (Set.range (fun p : Fin (n + 1) → R ↦ firstPolar p F)) =
      Ideal.span (Set.range (fun i : Fin (n + 1) ↦ pderiv i F)) := by
  apply le_antisymm
  · rw [Ideal.span_le]; rintro _ ⟨p, rfl⟩; dsimp only; rw [firstPolar_def]
    exact Ideal.sum_mem _ fun i _ ↦
      Ideal.mul_mem_left _ (C (p i)) (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; dsimp only
    have hi : pderiv i F = firstPolar (Pi.single i (1 : R)) F := by simp
    exact hi ▸ Ideal.subset_span ⟨Pi.single i 1, rfl⟩

/-- A point $x \in R^{n+1}$ lies in the base locus of all first polars of $F$ if and only if every
partial derivative $\partial_i F$ vanishes at $x$. -/
theorem forall_eval_firstPolar_eq_zero_iff (F : MvPolynomial (Fin (n + 1)) R)
    (x : Fin (n + 1) → R) :
    (∀ p : Fin (n + 1) → R, eval x (firstPolar p F) = 0) ↔
      ∀ i : Fin (n + 1), eval x (pderiv i F) = 0 :=
  ⟨fun h i ↦ by simpa using h (Pi.single i 1), fun h p ↦ by simp [eval_firstPolar, h]⟩

end FirstPolarSemiring

section FirstPolarWhitney

variable {R : Type*} [CommRing R]

/-- Explicit expansion of the first polar of the Whitney pinch polynomial $x^2 - z y^2$ with
respect to a pole $p = (p_0, p_1, p_2)$. -/
theorem firstPolar_whitneyPinchPoly (p : Fin 3 → R) :
    firstPolar p (whitneyPinchPoly (R := R)) =
      C (2 * p 0) * X 0 - C (2 * p 1) * (X 1 * X 2) - C (p 2) * X 1 ^ 2 := by
  rw [firstPolar_def, Fin.sum_univ_three, pderiv_whitneyPinchPoly_zero,
    pderiv_whitneyPinchPoly_one, pderiv_whitneyPinchPoly_two]
  simp only [map_mul, map_ofNat]; ring

theorem eval_zero_firstPolar_whitneyPinchPoly (p : Fin 3 → R) :
    eval 0 (firstPolar p whitneyPinchPoly) = 0 := by simp [firstPolar_whitneyPinchPoly]

theorem eval_zero_pderiv_firstPolar_whitneyPinchPoly_zero (p : Fin 3 → R) :
    eval 0 (pderiv 0 (firstPolar p whitneyPinchPoly)) = 2 * p 0 := by
  rw [firstPolar_whitneyPinchPoly]; simp

theorem eval_zero_pderiv_firstPolar_whitneyPinchPoly_one (p : Fin 3 → R) :
    eval 0 (pderiv 1 (firstPolar p whitneyPinchPoly)) = 0 := by
  rw [firstPolar_whitneyPinchPoly]; simp

theorem eval_zero_pderiv_firstPolar_whitneyPinchPoly_two (p : Fin 3 → R) :
    eval 0 (pderiv 2 (firstPolar p whitneyPinchPoly)) = 0 := by
  rw [firstPolar_whitneyPinchPoly]; simp

/-- At the origin, the gradient of the first polar of the Whitney pinch surface $x^2 - z y^2 = 0$
with pole $p$ equals $(2 p_0, 0, 0)$. -/
theorem eval_zero_pderiv_firstPolar_whitneyPinchPoly (p : Fin 3 → R) :
    (fun i : Fin 3 ↦ eval 0 (pderiv i (firstPolar p whitneyPinchPoly))) = ![2 * p 0, 0, 0] := by
  ext i; fin_cases i
  · exact eval_zero_pderiv_firstPolar_whitneyPinchPoly_zero p
  · exact eval_zero_pderiv_firstPolar_whitneyPinchPoly_one p
  · exact eval_zero_pderiv_firstPolar_whitneyPinchPoly_two p

/-- Over any commutative ring with $2 \in R^\times$, the first polar of the Whitney pinch surface
with pole $p$ is smooth at the origin (has nonvanishing gradient at $0$) if and only if
$p_0 \neq 0$. -/
theorem exists_eval_zero_pderiv_firstPolar_whitneyPinchPoly_ne_zero_iff (h2 : IsUnit (2 : R))
    (p : Fin 3 → R) :
    (∃ i : Fin 3, eval 0 (pderiv i (firstPolar p whitneyPinchPoly)) ≠ 0) ↔ p 0 ≠ 0 := by
  obtain ⟨u, hu⟩ := h2
  constructor
  · rintro ⟨i, hi⟩ hp0; fin_cases i
    · exact hi (by simpa [hp0] using eval_zero_pderiv_firstPolar_whitneyPinchPoly_zero p)
    · exact hi (eval_zero_pderiv_firstPolar_whitneyPinchPoly_one p)
    · exact hi (eval_zero_pderiv_firstPolar_whitneyPinchPoly_two p)
  · intro hp0; refine ⟨0, ?_⟩
    rw [eval_zero_pderiv_firstPolar_whitneyPinchPoly_zero]
    intro hmul
    exact hp0 (by simpa [← mul_assoc, ← hu] using congrArg (fun r ↦ (↑u⁻¹ : R) * r) hmul)

/-- Directional derivative of the first polar of the Whitney pinch surface at the origin along any
vector $v \in R^3$. -/
theorem sum_mul_eval_zero_pderiv_firstPolar_whitneyPinchPoly (p v : Fin 3 → R) :
    ∑ i : Fin 3, v i * eval 0 (pderiv i (firstPolar p whitneyPinchPoly)) = v 0 * (2 * p 0) := by
  rw [Fin.sum_univ_three, eval_zero_pderiv_firstPolar_whitneyPinchPoly_zero,
    eval_zero_pderiv_firstPolar_whitneyPinchPoly_one,
    eval_zero_pderiv_firstPolar_whitneyPinchPoly_two]
  ring

/-- Over any commutative ring with no zero divisors in which $2 \neq 0$, every smooth first polar
of the Whitney pinch surface (pole $p$ with $p_0 \neq 0$) has tangent plane $v_0 = 0$ ($x = 0$) at
the origin. -/
theorem sum_mul_eval_zero_pderiv_firstPolar_whitneyPinchPoly_eq_zero_iff [NoZeroDivisors R]
    (h2 : (2 : R) ≠ 0) {p : Fin 3 → R} (hp0 : p 0 ≠ 0) (v : Fin 3 → R) :
    (∑ i : Fin 3, v i * eval 0 (pderiv i (firstPolar p whitneyPinchPoly)) = 0) ↔ v 0 = 0 := by
  rw [sum_mul_eval_zero_pderiv_firstPolar_whitneyPinchPoly, mul_eq_zero]
  simp [mul_ne_zero h2 hp0]

end FirstPolarWhitney

/-! ### Rational `[Nontrivial]` witnesses -/

section RationalWitnesses

/-- Positive and negative membership witnesses over $\mathbb{Q}$ distinguishing the reduced nodal
surface Jacobian ideal from the non-radical Whitney pinch Jacobian ideal. -/
theorem witness_nodal_vs_whitneyPinch_rat :
    (X 1 : MvPolynomial (Fin 3) ℚ) ∈ singularJacobianIdeal (nodalSurfacePoly (R := ℚ)) ∧
      (X 1 : MvPolynomial (Fin 3) ℚ) ∉ singularJacobianIdeal (whitneyPinchPoly (R := ℚ)) := by
  refine ⟨?_, X_one_notMem_singularJacobianIdeal_whitneyPinchPoly⟩
  rw [singularJacobianIdeal_nodalSurfacePoly (by norm_num : IsUnit (2 : ℚ))]
  exact span_mem₁_last

/-- Witness over $\mathbb{Q}$ that the embedded component at the Whitney pinch point has
$\mathbb{Q}$-dimension $2$. -/
theorem witness_finrank_whitneyEmbeddedQuot_rat :
    Module.finrank ℚ (MvPolynomial (Fin 3) ℚ ⧸
      Ideal.span ({X 0, X 1 ^ 2, X 2} : Set (MvPolynomial (Fin 3) ℚ))) = 2 :=
  finrank_whitneyEmbeddedQuot

/-- Positive and negative smoothness witnesses over $\mathbb{Q}$ for first polars of the Whitney
pinch surface at the origin: pole $(1, 0, 0)$ yields a smooth polar whereas pole $(0, 1, 1)$ yields
a polar singular at the origin. -/
theorem witness_firstPolar_whitneyPinch_smooth_and_singular_rat :
    (∃ i : Fin 3,
      eval 0 (pderiv i (firstPolar ![1, 0, 0] (whitneyPinchPoly (R := ℚ)))) ≠ 0) ∧
      (∀ i : Fin 3,
        eval 0 (pderiv i (firstPolar ![0, 1, 1] (whitneyPinchPoly (R := ℚ)))) = 0) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [exists_eval_zero_pderiv_firstPolar_whitneyPinchPoly_ne_zero_iff
      (by norm_num : IsUnit (2 : ℚ))]
    norm_num
  · fin_cases i
    · simpa using eval_zero_pderiv_firstPolar_whitneyPinchPoly_zero (![0, 1, 1] : Fin 3 → ℚ)
    · exact eval_zero_pderiv_firstPolar_whitneyPinchPoly_one (![0, 1, 1] : Fin 3 → ℚ)
    · exact eval_zero_pderiv_firstPolar_whitneyPinchPoly_two (![0, 1, 1] : Fin 3 → ℚ)

end RationalWitnesses

end MvPolynomial
