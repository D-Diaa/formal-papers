/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Expand

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Ring.Finset

/-!
# Even-Exponent Multivariate Polynomials and Sign-Hypercube Radical Norms

For a commutative semiring (or ring) $R$ and variable set $\sigma$,
`MvPolynomial.HasEvenExponents p` holds when every coordinate of every exponent in
$\mathrm{supp}(p)$ is even. Over a commutative ring without $2$-torsion,
`MvPolynomial.HasEvenExponents` is characterized by invariance under the sign-flip involutions
`MvPolynomial.flipVar R i` ($X_i \mapsto -X_i$, $X_j \mapsto X_j$ for $j \neq i$). The operator
`MvPolynomial.halfExponents` pulls back coefficients along $d \mapsto 2 d$, inverting
`MvPolynomial.expand 2` (`bind₁ (fun i ↦ X i ^ 2)`) on even-exponent polynomials, preserving
products thereon, transporting squared evaluations, halving total degree, and satisfying weighted
degree bounds over $R[X_\tau][X_\sigma]$.

For a commutative ring $A$, finite index set $\iota$, and $c \colon \iota \to A$,
`MvPolynomial.fullSignProd c` and `MvPolynomial.relSignProd i₀ c` multiply $\sum_j \pm c_j X_j$ over
the full and half sign hypercubes. By universal base change from $\mathbb{Z}[(Y_j)_{j \in \iota}]$,
both have even exponents over *every* commutative ring $A$ (for `relSignProd`, when
$|\iota| \ge 2$). Their halved images `MvPolynomial.fullRadicalNorm c` and
`MvPolynomial.relRadicalNorm i₀ c` satisfy squared evaluation identities,
`fullRadicalNorm c = (relRadicalNorm i₀ c) ^ 2` ($|\iota| \ge 2$), and weighted total-degree
bounds.

All results are proved under standard Lean axioms.

## Main definitions

- `MvPolynomial.HasEvenExponents`: predicate that every exponent in `p.support` is coordinatewise
  even.
- `MvPolynomial.flipVar`: the `R`-algebra involution sending `X i ↦ -X i` and fixing `X j`
  (`j ≠ i`).
- `MvPolynomial.halfExponents`: coefficient pullback along `d ↦ 2 • d`.
- `MvPolynomial.signVal`: map `Bool → A` sending `true ↦ 1` and `false ↦ -1`.
- `MvPolynomial.fullSignProd`, `MvPolynomial.relSignProd`: full and half sign-hypercube products of
  linear forms `∑ j, ± c j * X j`.
- `MvPolynomial.fullRadicalNorm`, `MvPolynomial.relRadicalNorm`: exponent-halved full and reduced
  sign-hypercube radical norms.

## Main results

- `MvPolynomial.hasEvenExponents_iff_forall_flipVar`: sign-flip invariance characterization of even
  exponents over commutative rings without `2`-torsion (with specializations for `[NoZeroDivisors]`,
  `[CharZero]`, and `[Invertible (2 : R)]`).
- `MvPolynomial.expand_two_halfExponents`, `MvPolynomial.halfExponents_expand_two`,
  `MvPolynomial.halfExponents_mul`, `MvPolynomial.eval₂_sq_halfExponents`,
  `MvPolynomial.two_mul_totalDegree_halfExponents`,
  `MvPolynomial.totalDegree_eval₂_halfExponents_le`: inversion of `expand 2`, multiplicativity,
  squared evaluation, and weighted degree bounds.
- `MvPolynomial.hasEvenExponents_fullSignProd`, `MvPolynomial.hasEvenExponents_relSignProd`,
  `MvPolynomial.fullRadicalNorm_eq_relRadicalNorm_sq`, `MvPolynomial.eval₂_sq_fullRadicalNorm`,
  `MvPolynomial.eval₂_sq_relRadicalNorm`, `MvPolynomial.totalDegree_eval₂_relRadicalNorm_le`,
  `MvPolynomial.totalDegree_eval₂_fullRadicalNorm_le`: characteristic-free universal even-exponent
  descent, squaring relation, squared evaluation, and weighted total-degree bounds.

## References

- [S. Lang, *Algebra*][lang_2002] (2002), Graduate Texts in Mathematics 211, Springer,
  doi:10.1007/978-1-4613-0041-0.
- [N. Bourbaki, *Algebra I. Chapters 1–3*][bourbaki1989] (1998), Springer, ISBN 3-540-64243-9.
- [D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*][cox_little_oshea_iva]
  (2007), Undergraduate Texts in Mathematics, Springer, doi:10.1007/978-0-387-35651-8.
-/

public section

namespace MvPolynomial

/-! ### Even-exponent multivariate polynomials -/

section EvenExponentsSemiring

variable {σ R : Type*} [CommSemiring R]

/-- A polynomial `p` has *even exponents* if every `d ∈ p.support` has all coordinates even. -/
@[expose] def HasEvenExponents (p : MvPolynomial σ R) : Prop :=
  ∀ d ∈ p.support, ∀ i : σ, Even (d i)

/-- Definitional characterization of `HasEvenExponents` in terms of `p.support`. -/
theorem hasEvenExponents_def (p : MvPolynomial σ R) :
    p.HasEvenExponents ↔ ∀ d ∈ p.support, ∀ i : σ, Even (d i) := Iff.rfl

/-- Coefficient characterization of `HasEvenExponents`. -/
theorem hasEvenExponents_iff {p : MvPolynomial σ R} :
    p.HasEvenExponents ↔ ∀ d, p.coeff d ≠ 0 → ∀ i : σ, Even (d i) := by
  simp only [HasEvenExponents, mem_support_iff]

/-- The zero polynomial has even exponents. -/
theorem hasEvenExponents_zero : (0 : MvPolynomial σ R).HasEvenExponents := by
  simp [hasEvenExponents_iff]

/-- A monomial whose exponent vector is coordinatewise even has even exponents. -/
theorem hasEvenExponents_monomial {d : σ →₀ ℕ} (hd : ∀ i : σ, Even (d i)) (r : R) :
    (monomial d r : MvPolynomial σ R).HasEvenExponents := by
  classical
  intro e he i
  rw [mem_support_iff, coeff_monomial] at he
  split_ifs at he with h
  · exact h ▸ hd i
  · exact absurd rfl he

/-- A nonzero monomial has even exponents iff its exponent vector is coordinatewise even. -/
theorem hasEvenExponents_monomial_iff {d : σ →₀ ℕ} {r : R} (hr : r ≠ 0) :
    (monomial d r : MvPolynomial σ R).HasEvenExponents ↔ ∀ i : σ, Even (d i) := by
  classical
  exact ⟨fun h i ↦ h d (mem_support_iff.mpr (by simpa [coeff_monomial] using hr)) i,
    fun h ↦ hasEvenExponents_monomial h r⟩

/-- Every constant polynomial has even exponents. -/
theorem hasEvenExponents_C (r : R) : (C r : MvPolynomial σ R).HasEvenExponents :=
  hasEvenExponents_monomial (fun _ ↦ Even.zero) r

/-- The polynomial `1` has even exponents. -/
theorem hasEvenExponents_one : (1 : MvPolynomial σ R).HasEvenExponents := by
  simpa only [map_one] using hasEvenExponents_C (σ := σ) (1 : R)

/-- An even power `X i ^ n` of a variable has even exponents. -/
theorem hasEvenExponents_X_pow {i : σ} {n : ℕ} (hn : Even n) :
    (X i ^ n : MvPolynomial σ R).HasEvenExponents := by
  classical
  rw [X_pow_eq_monomial]
  exact hasEvenExponents_monomial (fun j ↦ by by_cases h : i = j <;> simp [h, hn]) 1

/-- Every squared variable `X i ^ 2` has even exponents. -/
theorem hasEvenExponents_X_sq (i : σ) : (X i ^ 2 : MvPolynomial σ R).HasEvenExponents :=
  hasEvenExponents_X_pow even_two

/-- Every even variable power `X i ^ (2 * k)` has even exponents. -/
theorem hasEvenExponents_X_pow_two_mul (i : σ) (k : ℕ) :
    (X i ^ (2 * k) : MvPolynomial σ R).HasEvenExponents :=
  hasEvenExponents_X_pow (even_two_mul k)

/-- Even-exponent polynomials are closed under addition. -/
theorem HasEvenExponents.add {p q : MvPolynomial σ R}
    (hp : p.HasEvenExponents) (hq : q.HasEvenExponents) : (p + q).HasEvenExponents := by
  intro d hd i
  rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hd
  by_cases hpd : p.coeff d = 0
  · exact hq d (mem_support_iff.mpr (by simpa [hpd] using hd)) i
  · exact hp d (mem_support_iff.mpr hpd) i

/-- Even-exponent polynomials are closed under scalar multiplication. -/
theorem HasEvenExponents.smul {S : Type*} [SMulZeroClass S R] (s : S) {p : MvPolynomial σ R}
    (hp : p.HasEvenExponents) : (s • p).HasEvenExponents := fun d hd i ↦
  hp d (mem_support_iff.mpr fun h ↦ (mem_support_iff.mp hd) (by simp [h])) i

/-- Even-exponent polynomials are closed under multiplication. -/
theorem HasEvenExponents.mul {p q : MvPolynomial σ R}
    (hp : p.HasEvenExponents) (hq : q.HasEvenExponents) : (p * q).HasEvenExponents := by
  classical
  intro d hd i
  rcases Finset.mem_add.mp (support_mul p q hd) with ⟨a, ha, b, hb, rfl⟩
  exact (hp a ha i).add (hq b hb i)

/-- Even-exponent polynomials are closed under natural-number powers. -/
theorem HasEvenExponents.pow {p : MvPolynomial σ R} (hp : p.HasEvenExponents) (n : ℕ) :
    (p ^ n).HasEvenExponents :=
  Nat.rec (by simpa only [pow_zero] using hasEvenExponents_one)
    (fun _ ih ↦ by rw [pow_succ]; exact ih.mul hp) n

/-- Finite sums of even-exponent polynomials have even exponents. -/
theorem hasEvenExponents_sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ R}
    (hf : ∀ j ∈ s, (f j).HasEvenExponents) : (∑ j ∈ s, f j).HasEvenExponents :=
  Finset.sum_induction f HasEvenExponents (fun _ _ ↦ HasEvenExponents.add) hasEvenExponents_zero hf

/-- Finite products of even-exponent polynomials have even exponents. -/
theorem hasEvenExponents_prod {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ R}
    (hf : ∀ j ∈ s, (f j).HasEvenExponents) : (∏ j ∈ s, f j).HasEvenExponents :=
  Finset.prod_induction f HasEvenExponents (fun _ _ ↦ HasEvenExponents.mul) hasEvenExponents_one hf

/-- Every polynomial expanded by a factor of `2` has even exponents. -/
theorem hasEvenExponents_expand_two (q : MvPolynomial σ R) : (expand 2 q).HasEvenExponents := by
  classical
  intro d hd i
  rcases Finset.mem_image.mp (support_expand_subset q hd) with ⟨e, -, rfl⟩
  exact ⟨e i, by simp [two_mul]⟩

/-- Coefficientwise semiring homomorphisms preserve even exponents. -/
theorem HasEvenExponents.map {S : Type*} [CommSemiring S] (φ : R →+* S) {p : MvPolynomial σ R}
    (hp : p.HasEvenExponents) : (map φ p).HasEvenExponents := fun d hd i ↦
  hp d (mem_support_iff.mpr fun h ↦ (mem_support_iff.mp hd) (by simp [coeff_map, h])) i

end EvenExponentsSemiring

/-! ### Single-variable sign-flip automorphisms -/

section FlipVar

variable {σ : Type*} (R : Type*) [CommRing R]

/-- The `R`-algebra involution sending `X i ↦ -X i` and fixing `X j` for `j ≠ i`. -/
@[expose] noncomputable def flipVar (i : σ) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom
    (aeval fun j ↦ @ite _ (j = i) (Classical.propDecidable _) (-X j) (X j))
    (aeval fun j ↦ @ite _ (j = i) (Classical.propDecidable _) (-X j) (X j))
    (by ext j; by_cases h : j = i <;> simp [h]) (by ext j; by_cases h : j = i <;> simp [h])

@[simp] theorem flipVar_X_self (i : σ) : flipVar R i (X i) = -X i := by simp [flipVar]

@[simp] theorem flipVar_X_of_ne {i j : σ} (h : j ≠ i) : flipVar R i (X j) = X j := by
  simp [flipVar, h]

/-- Action of `flipVar R i` on an arbitrary variable `X j`. -/
theorem flipVar_X [DecidableEq σ] (i j : σ) :
    flipVar R i (X j) = if j = i then -X j else X j := by
  by_cases h : j = i <;> simp [h]

@[simp] theorem flipVar_symm (i : σ) : (flipVar R i).symm = flipVar R i := rfl

@[simp, grind =] theorem flipVar_flipVar (i : σ) (p : MvPolynomial σ R) :
    flipVar R i (flipVar R i p) = p := (flipVar R i).symm_apply_apply p

@[simp] theorem flipVar_C (i : σ) (r : R) : flipVar R i (C r) = C r :=
  AlgEquiv.commutes (flipVar R i) r

/-- Action of `flipVar R i` on a monomial scales it by `(-1) ^ (d i)`. -/
@[simp] theorem flipVar_monomial (i : σ) (d : σ →₀ ℕ) (r : R) :
    flipVar R i (monomial d r) = ((-1 : R) ^ d i) • monomial d r := by
  classical
  rw [monomial_eq, map_mul, flipVar_C, Finsupp.prod, map_prod]
  have hprod : ∏ j ∈ d.support, flipVar R i (X j ^ d j) =
      C ((-1 : R) ^ d i) * ∏ j ∈ d.support, X j ^ d j := by
    by_cases hi : i ∈ d.support
    · rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase d.support (fun j ↦ X j ^ d j) hi,
        Finset.prod_congr rfl fun j hj ↦ by
          rw [map_pow, flipVar_X_of_ne R (Finset.ne_of_mem_erase hj)],
        map_pow, flipVar_X_self, neg_eq_neg_one_mul, mul_pow, ← map_one C, ← map_neg, ← map_pow]
      ring
    · rw [Finsupp.notMem_support_iff.mp hi, pow_zero, map_one, one_mul]
      exact Finset.prod_congr rfl fun j hj ↦ by simp [ne_of_mem_of_not_mem hj hi]
  rw [hprod, ← mul_assoc, mul_comm (C r), mul_assoc, ← smul_eq_C_mul]

/-- The `d`-th coefficient of `flipVar R i p` equals `(-1) ^ (d i) * p.coeff d`. -/
@[simp, grind =] theorem coeff_flipVar (i : σ) (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    (flipVar R i p).coeff d = (-1 : R) ^ d i * p.coeff d := by
  classical
  induction p using induction_on' with
  | monomial e r =>
    rw [flipVar_monomial, coeff_smul, coeff_monomial, smul_eq_mul]
    split_ifs with h <;> simp [h]
  | add p q hp hq => simp [map_add, hp, hq, mul_add]

variable {R}

/-- Even-exponent polynomials are closed under negation. -/
theorem HasEvenExponents.neg {p : MvPolynomial σ R} (hp : p.HasEvenExponents) :
    (-p).HasEvenExponents := fun d hd i ↦
  hp d (mem_support_iff.mpr (neg_ne_zero.mp (by simpa using mem_support_iff.mp hd))) i

/-- Negating a polynomial preserves and reflects `HasEvenExponents`. -/
theorem hasEvenExponents_neg_iff {p : MvPolynomial σ R} :
    (-p).HasEvenExponents ↔ p.HasEvenExponents :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, HasEvenExponents.neg⟩

/-- Even-exponent polynomials are closed under subtraction. -/
theorem HasEvenExponents.sub {p q : MvPolynomial σ R}
    (hp : p.HasEvenExponents) (hq : q.HasEvenExponents) : (p - q).HasEvenExponents := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

/-- Every even-exponent polynomial is fixed by all single-variable sign-flip automorphisms. -/
theorem HasEvenExponents.flipVar_eq {p : MvPolynomial σ R} (hp : p.HasEvenExponents) (i : σ) :
    flipVar R i p = p := by
  ext d
  rw [coeff_flipVar]
  by_cases hd : p.coeff d = 0
  · simp [hd]
  · rw [(hp d (mem_support_iff.mpr hd) i).neg_one_pow, one_mul]

/-- Over a commutative ring without `2`-torsion, `p` has even exponents iff it is invariant under
every `flipVar R i`. -/
theorem hasEvenExponents_iff_forall_flipVar (h2 : ∀ r : R, r + r = 0 → r = 0)
    (p : MvPolynomial σ R) : p.HasEvenExponents ↔ ∀ i : σ, flipVar R i p = p := by
  refine ⟨HasEvenExponents.flipVar_eq, fun h d hd i ↦ ?_⟩
  rcases Nat.even_or_odd (d i) with he | ho
  · exact he
  · have hc := congr_arg (fun f : MvPolynomial σ R ↦ f.coeff d) (h i)
    rw [coeff_flipVar, ho.neg_one_pow, neg_one_mul] at hc
    exact absurd (h2 _ (eq_neg_iff_add_eq_zero.mp hc.symm)) (mem_support_iff.mp hd)

/-- Specialization of `hasEvenExponents_iff_forall_flipVar` for `[NoZeroDivisors R]` and
`(2 : R) ≠ 0`. -/
theorem hasEvenExponents_iff_forall_flipVar_of_noZeroDivisors [NoZeroDivisors R]
    (h2 : (2 : R) ≠ 0) (p : MvPolynomial σ R) :
    p.HasEvenExponents ↔ ∀ i : σ, flipVar R i p = p :=
  hasEvenExponents_iff_forall_flipVar
    (fun _ hr ↦ (mul_eq_zero.mp (by rwa [two_mul])).resolve_left h2) p

/-- Specialization of `hasEvenExponents_iff_forall_flipVar` for
`[CharZero R] [NoZeroDivisors R]`. -/
theorem hasEvenExponents_iff_forall_flipVar_of_charZero [CharZero R] [NoZeroDivisors R]
    (p : MvPolynomial σ R) : p.HasEvenExponents ↔ ∀ i : σ, flipVar R i p = p :=
  hasEvenExponents_iff_forall_flipVar_of_noZeroDivisors (by simp) p

/-- Specialization of `hasEvenExponents_iff_forall_flipVar` for `[Invertible (2 : R)]`. -/
theorem hasEvenExponents_iff_forall_flipVar_of_invertible [Invertible (2 : R)]
    (p : MvPolynomial σ R) : p.HasEvenExponents ↔ ∀ i : σ, flipVar R i p = p :=
  hasEvenExponents_iff_forall_flipVar (fun r hr ↦ by
    have := congr_arg (⅟2 * ·) (show (2 : R) * r = 0 by rwa [two_mul])
    rwa [← mul_assoc, invOf_mul_self, one_mul, mul_zero] at this) p

end FlipVar

/-! ### Exponent halving -/

section HalfExponentsSemiring

variable {σ R : Type*} [CommSemiring R]

private lemma two_smul_finsupp_injective : Function.Injective (fun d : σ →₀ ℕ ↦ (2 : ℕ) • d) :=
  fun _ _ h ↦ Finsupp.ext fun i ↦ Nat.mul_left_cancel two_pos
    (by simpa [smul_eq_mul] using congr_arg (· i) h)

/-- Pull back the coefficients of `p` along `d ↦ 2 • d`, sending `∑ c_d X^d` to `∑ c_{2 d} X^d`. -/
@[expose] noncomputable def halfExponents (p : MvPolynomial σ R) : MvPolynomial σ R :=
  AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain (fun d : σ →₀ ℕ ↦ (2 : ℕ) • d) p.coeff
    fun _ _ _ _ h ↦ Finsupp.ext fun i ↦ Nat.mul_left_cancel two_pos
      (by simpa [smul_eq_mul] using congr_arg (· i) h))

/-- Definitional coefficient formula for `halfExponents`. -/
theorem halfExponents_def (p : MvPolynomial σ R) : (halfExponents p).coeff =
    Finsupp.comapDomain (fun d : σ →₀ ℕ ↦ (2 : ℕ) • d) p.coeff
      fun _ _ _ _ h ↦ Finsupp.ext fun i ↦ Nat.mul_left_cancel two_pos
        (by simpa [smul_eq_mul] using congr_arg (· i) h) := rfl

@[simp, grind =] theorem coeff_halfExponents (p : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (halfExponents p).coeff d = p.coeff (2 • d) := Finsupp.comapDomain_apply ..

/-- Support membership characterization for `halfExponents p`. -/
@[grind =] theorem mem_support_halfExponents_iff {p : MvPolynomial σ R} {d : σ →₀ ℕ} :
    d ∈ (halfExponents p).support ↔ 2 • d ∈ p.support := by
  simp only [mem_support_iff, coeff_halfExponents]

/-- Every exponent in `(halfExponents p).support` arises by halving an exponent in `p.support`. -/
theorem support_halfExponents_subset [DecidableEq σ] (p : MvPolynomial σ R) :
    (halfExponents p).support ⊆ p.support.image (Finsupp.mapRange (· / 2) (Nat.zero_div 2)) :=
  fun d hd ↦ Finset.mem_image.mpr ⟨2 • d, mem_support_halfExponents_iff.mp hd,
    by ext i; simp [smul_eq_mul]⟩

@[simp] theorem halfExponents_monomial_two_smul (d : σ →₀ ℕ) (r : R) :
    halfExponents (monomial (2 • d) r) = monomial d r := by
  classical
  ext e
  simp only [coeff_halfExponents, coeff_monomial, two_smul_finsupp_injective.eq_iff]

@[simp] theorem halfExponents_zero : halfExponents (0 : MvPolynomial σ R) = 0 := by ext d; simp

@[simp] theorem halfExponents_C (r : R) : halfExponents (C r : MvPolynomial σ R) = C r := by
  simpa only [smul_zero, ← C_apply] using halfExponents_monomial_two_smul (0 : σ →₀ ℕ) r

@[simp] theorem halfExponents_one : halfExponents (1 : MvPolynomial σ R) = 1 := by
  simpa only [map_one] using halfExponents_C (σ := σ) (1 : R)

@[simp] theorem halfExponents_add (p q : MvPolynomial σ R) :
    halfExponents (p + q) = halfExponents p + halfExponents q := by ext d; simp

@[simp] theorem halfExponents_smul {S : Type*} [SMulZeroClass S R] (s : S) (p : MvPolynomial σ R) :
    halfExponents (s • p) = s • halfExponents p := by ext d; simp

@[simp] theorem halfExponents_C_mul (r : R) (p : MvPolynomial σ R) :
    halfExponents (C r * p) = C r * halfExponents p := by ext d; simp [coeff_C_mul]

@[simp] theorem halfExponents_X_pow_two_mul (i : σ) (k : ℕ) :
    halfExponents (X i ^ (2 * k) : MvPolynomial σ R) = X i ^ k := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial,
    show Finsupp.single i (2 * k) = (2 : ℕ) • Finsupp.single i k from by
      ext j; by_cases hj : i = j <;> simp [hj, smul_eq_mul], halfExponents_monomial_two_smul]

@[simp] theorem halfExponents_X_sq (i : σ) : halfExponents (X i ^ 2 : MvPolynomial σ R) = X i := by
  simpa only [mul_one, pow_one] using halfExponents_X_pow_two_mul (R := R) i 1

/-- Exponent halving distributes over finite sums. -/
theorem halfExponents_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    halfExponents (∑ j ∈ s, f j) = ∑ j ∈ s, halfExponents (f j) := by ext d; simp

/-- Exponent halving commutes with coefficientwise semiring homomorphisms. -/
theorem map_halfExponents {S : Type*} [CommSemiring S] (φ : R →+* S) (p : MvPolynomial σ R) :
    map φ (halfExponents p) = halfExponents (map φ p) := by ext d; simp [coeff_map]

/-- On even-exponent polynomials, `expand 2` is right-inverse to `halfExponents`. -/
theorem expand_two_halfExponents {p : MvPolynomial σ R} (hp : p.HasEvenExponents) :
    expand 2 (halfExponents p) = p := by
  ext d
  by_cases heven : ∀ i : σ, Even (d i)
  · have hde : (2 : ℕ) • d.mapRange (· / 2) (Nat.zero_div 2) = d := by
      ext i
      rcases heven i with ⟨k, hk⟩
      simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, hk]
      omega
    rw [← hde, coeff_expand_smul 2 (by decide), coeff_halfExponents]
  · obtain ⟨i, hi⟩ := not_forall.mp heven
    rw [coeff_expand_of_not_dvd (halfExponents p) (by simpa [even_iff_two_dvd] using hi)]
    by_contra hne
    exact hi (hp d (mem_support_iff.mpr (Ne.symm hne)) i)

/-- Substituting `X i ↦ X i ^ 2` into `halfExponents p` recovers `p` when `p` has even exponents. -/
theorem bind₁_X_sq_halfExponents {p : MvPolynomial σ R} (hp : p.HasEvenExponents) :
    bind₁ (fun i ↦ X i ^ 2) (halfExponents p) = p := expand_two_halfExponents hp

@[simp] theorem halfExponents_expand_two (q : MvPolynomial σ R) :
    halfExponents (expand 2 q) = q := by
  ext d
  rw [coeff_halfExponents, coeff_expand_smul 2 (by decide)]

@[simp] theorem halfExponents_bind₁_X_sq (q : MvPolynomial σ R) :
    halfExponents (bind₁ (fun i ↦ X i ^ 2) q) = q := halfExponents_expand_two q

/-- A polynomial has even exponents iff it lies in the range of `expand 2`. -/
theorem hasEvenExponents_iff_exists_expand_two (p : MvPolynomial σ R) :
    p.HasEvenExponents ↔ ∃ q : MvPolynomial σ R, expand 2 q = p :=
  ⟨fun hp ↦ ⟨halfExponents p, expand_two_halfExponents hp⟩,
    fun ⟨q, hq⟩ ↦ hq ▸ hasEvenExponents_expand_two q⟩

/-- Multiplicativity of `halfExponents` on even-exponent polynomials. -/
theorem halfExponents_mul {p q : MvPolynomial σ R}
    (hp : p.HasEvenExponents) (hq : q.HasEvenExponents) :
    halfExponents (p * q) = halfExponents p * halfExponents q :=
  expand_injective (n := 2) two_pos <| by
    rw [expand_two_halfExponents (hp.mul hq), map_mul,
      expand_two_halfExponents hp, expand_two_halfExponents hq]

/-- Power multiplicativity of `halfExponents` on even-exponent polynomials. -/
theorem halfExponents_pow {p : MvPolynomial σ R} (hp : p.HasEvenExponents) (n : ℕ) :
    halfExponents (p ^ n) = halfExponents p ^ n :=
  expand_injective (n := 2) two_pos <| by
    rw [expand_two_halfExponents (hp.pow n), map_pow, expand_two_halfExponents hp]

/-- Finite product multiplicativity of `halfExponents` on even-exponent polynomials. -/
theorem halfExponents_prod {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ R}
    (hf : ∀ j ∈ s, (f j).HasEvenExponents) :
    halfExponents (∏ j ∈ s, f j) = ∏ j ∈ s, halfExponents (f j) :=
  expand_injective (n := 2) two_pos <| by
    rw [expand_two_halfExponents (hasEvenExponents_prod s hf), map_prod]
    exact Finset.prod_congr rfl fun j hj ↦ (expand_two_halfExponents (hf j hj)).symm

/-- Evaluating `halfExponents p` at squares along `f : R →+* S` recovers `eval₂ f v p`. -/
theorem eval₂_sq_halfExponents {S : Type*} [CommSemiring S] (f : R →+* S) (v : σ → S)
    {p : MvPolynomial σ R} (hp : p.HasEvenExponents) :
    eval₂ f (fun i ↦ v i ^ 2) (halfExponents p) = eval₂ f v p := by
  have hfun : (fun i ↦ v i ^ 2) = v ^ 2 := rfl
  rw [hfun, ← eval₂_expand 2 f v, expand_two_halfExponents hp]

/-- Evaluating `halfExponents p` at squares in `R` recovers `eval v p`. -/
theorem eval_sq_halfExponents (v : σ → R) {p : MvPolynomial σ R} (hp : p.HasEvenExponents) :
    eval (fun i ↦ v i ^ 2) (halfExponents p) = eval v p :=
  eval₂_sq_halfExponents (RingHom.id R) v hp

/-- Evaluating `halfExponents p` at squares in an `R`-algebra `A` recovers `aeval f p`. -/
theorem aeval_sq_halfExponents {A : Type*} [CommSemiring A] [Algebra R A] (f : σ → A)
    {p : MvPolynomial σ R} (hp : p.HasEvenExponents) :
    aeval (fun i ↦ f i ^ 2) (halfExponents p) = aeval f p :=
  eval₂_sq_halfExponents (algebraMap R A) f hp

/-- Twice the total degree of `halfExponents p` is bounded above by `p.totalDegree`. -/
theorem two_mul_totalDegree_halfExponents_le (p : MvPolynomial σ R) :
    2 * (halfExponents p).totalDegree ≤ p.totalDegree := by
  rw [totalDegree, totalDegree, mul_comm, Finset.sup_mul₀]
  refine Finset.sup_le fun d hd ↦ ?_
  rw [show (d.sum fun _ k ↦ k) * 2 = (2 • d).sum fun _ k ↦ k from by
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (by simp), mul_comm, Finsupp.sum,
      Finset.mul_sum]; simp [Finsupp.smul_apply, smul_eq_mul]]
  exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ k ↦ k)
    (mem_support_halfExponents_iff.mp hd)

/-- On even-exponent polynomials, `halfExponents` halves the total degree exactly. -/
theorem two_mul_totalDegree_halfExponents {p : MvPolynomial σ R} (hp : p.HasEvenExponents) :
    2 * (halfExponents p).totalDegree = p.totalDegree := by
  rw [mul_comm, ← totalDegree_expand (p := 2), expand_two_halfExponents hp]

/-- Total-degree bound for substituting `q` into `f : MvPolynomial σ (MvPolynomial τ R)`. -/
theorem totalDegree_eval₂_le {τ : Type*} (f : MvPolynomial σ (MvPolynomial τ R))
    (q : σ → MvPolynomial τ R) {N : ℕ}
    (hf : ∀ d ∈ f.support, (f.coeff d).totalDegree + d.sum (fun i k ↦ k * (q i).totalDegree) ≤ N) :
    (eval₂ (RingHom.id (MvPolynomial τ R)) q f).totalDegree ≤ N := by
  rw [eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd ↦ ?_
  simp only [RingHom.id_apply]
  exact (totalDegree_mul _ _).trans <| (Nat.add_le_add_left ((totalDegree_finsetProd _ _).trans
    (Finset.sum_le_sum fun i _ ↦ by simpa [mul_comm] using totalDegree_pow (q i) (d i))) _).trans
    (hf d hd)

/-- Weighted total-degree bound for substituting `q` with `(q i).totalDegree ≤ 2 * w` into
`halfExponents p` (requires no `HasEvenExponents` assumption). -/
theorem totalDegree_eval₂_halfExponents_le {τ : Type*} (p : MvPolynomial σ (MvPolynomial τ R))
    (q : σ → MvPolynomial τ R) {w N : ℕ}
    (hp : ∀ d ∈ p.support, (p.coeff d).totalDegree + (d.sum fun _ k ↦ k) * w ≤ N)
    (hq : ∀ i : σ, (q i).totalDegree ≤ 2 * w) :
    (eval₂ (RingHom.id (MvPolynomial τ R)) q (halfExponents p)).totalDegree ≤ N := by
  refine totalDegree_eval₂_le (halfExponents p) q fun d hd ↦ ?_
  have hsum : d.sum (fun i k ↦ k * (q i).totalDegree) ≤ ((2 • d).sum fun _ k ↦ k) * w := by
    rw [Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (by simp)]
    simp only [Finsupp.sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ (Nat.mul_le_mul_left _ (hq i)).trans_eq
      (by simp [smul_eq_mul]; ring)
  rw [coeff_halfExponents]
  exact (Nat.add_le_add_left hsum _).trans (hp (2 • d) (mem_support_halfExponents_iff.mp hd))

end HalfExponentsSemiring

section HalfExponentsRing

variable {σ R : Type*} [CommRing R]

@[simp] theorem halfExponents_neg (p : MvPolynomial σ R) :
    halfExponents (-p) = -halfExponents p := by ext d; simp

@[simp] theorem halfExponents_sub (p q : MvPolynomial σ R) :
    halfExponents (p - q) = halfExponents p - halfExponents q := by ext d; simp

end HalfExponentsRing

/-! ### Sign-hypercube linear-form products and radical norms -/

section SignVal

/-- Map a Boolean sign bit `b` to `1` (`true`) or `-1` (`false`) in any ring `A`. -/
@[expose] def signVal {A : Type*} [Ring A] (b : Bool) : A := if b then 1 else -1

/-- Definitional formula for `signVal`. -/
theorem signVal_def {A : Type*} [Ring A] (b : Bool) :
    signVal (A := A) b = if b then 1 else -1 := rfl

@[simp, grind =] theorem signVal_true {A : Type*} [Ring A] : (signVal true : A) = 1 := rfl

@[simp, grind =] theorem signVal_false {A : Type*} [Ring A] : (signVal false : A) = -1 := rfl

@[simp] theorem signVal_not {A : Type*} [Ring A] (b : Bool) :
    (signVal (!b) : A) = -signVal b := by cases b <;> simp

@[simp] theorem signVal_sq {A : Type*} [Ring A] (b : Bool) : (signVal b : A) ^ 2 = 1 := by
  cases b <;> simp

@[simp] theorem signVal_mul_self {A : Type*} [Ring A] (b : Bool) :
    (signVal b : A) * signVal b = 1 := by cases b <;> simp

@[simp] theorem map_signVal {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (b : Bool) :
    φ (signVal b) = signVal b := by cases b <;> simp

end SignVal

section RadicalNormHelpers

private noncomputable def flipBit {ι : Type*} (k : ι) (σ : ι → Bool) : ι → Bool :=
  fun j ↦ @ite _ (j = k) (Classical.propDecidable _) (!σ j) (σ j)

private lemma flipBit_invol {ι : Type*} (k : ι) :
    Function.Involutive (flipBit k) := fun σ ↦ by
  classical
  funext j
  by_cases h : j = k <;> simp [flipBit, h]

private lemma prod_invol {α β : Type*} [CommMonoid β] {s t : Finset α} (g : α → α)
    (hg : Function.Involutive g) (hs : ∀ a ∈ s, g a ∈ t) (ht : ∀ b ∈ t, g b ∈ s)
    {f₁ f₂ : α → β} (hf : ∀ a ∈ s, f₁ a = f₂ (g a)) : ∏ a ∈ s, f₁ a = ∏ b ∈ t, f₂ b :=
  Finset.prod_bij (fun a _ ↦ g a) hs (fun _ _ _ _ h ↦ hg.injective h)
    (fun b hb ↦ ⟨g b, ht b hb, hg b⟩) hf

private noncomputable abbrev signLin {ι A : Type*} [CommRing A] [Fintype ι]
    (c : ι → A) (σ : ι → Bool) : MvPolynomial ι A := ∑ j : ι, C (signVal (σ j) * c j) * X j

private lemma linForm_negSign {ι A : Type*} [CommRing A] [Fintype ι] (c : ι → A) (σ : ι → Bool) :
    signLin c (fun j ↦ !(σ j)) = -signLin c σ := by
  rw [signLin, signLin, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [neg_mul]

private lemma flipVar_linForm {ι A : Type*} [CommRing A] [Fintype ι]
    (k : ι) (c : ι → A) (σ : ι → Bool) : flipVar A k (signLin c σ) = signLin c (flipBit k σ) := by
  classical
  rw [signLin, signLin, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, flipVar_C]
  by_cases h : j = k <;> simp [flipBit, h, neg_mul]

private lemma hasEvenExponents_of_flipVar_int {ι : Type*} {p : MvPolynomial ι (MvPolynomial ι ℤ)}
    (h : ∀ k : ι, flipVar (MvPolynomial ι ℤ) k p = p) : p.HasEvenExponents :=
  (hasEvenExponents_iff_forall_flipVar (fun f hf ↦ by
    ext d
    have h' := congr_arg (fun g : MvPolynomial ι ℤ ↦ g.coeff d) hf
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h'
    change f.coeff d + f.coeff d = 0 at h'
    change f.coeff d = 0
    omega) p).mpr h

private lemma support_bounds_mul {ι τ R : Type*} [CommRing R]
    {p₁ p₂ : MvPolynomial ι (MvPolynomial τ R)} {a₁ a₂ b₁ b₂ : ℕ}
    (hp₁ : ∀ e ∈ p₁.support, (p₁.coeff e).totalDegree ≤ a₁ ∧ e.sum (fun _ k ↦ k) ≤ b₁)
    (hp₂ : ∀ e ∈ p₂.support, (p₂.coeff e).totalDegree ≤ a₂ ∧ e.sum (fun _ k ↦ k) ≤ b₂) :
    ∀ e ∈ (p₁ * p₂).support,
      ((p₁ * p₂).coeff e).totalDegree ≤ a₁ + a₂ ∧ e.sum (fun _ k ↦ k) ≤ b₁ + b₂ := by
  classical
  intro e he
  refine ⟨?_, ?_⟩
  · rw [coeff_mul]
    refine totalDegree_finsetSum_le fun x _ ↦ ?_
    by_cases h1 : p₁.coeff x.1 = 0
    · simp [h1]
    by_cases h2 : p₂.coeff x.2 = 0
    · simp [h2]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add
      (hp₁ x.1 (mem_support_iff.mpr h1)).1 (hp₂ x.2 (mem_support_iff.mpr h2)).1)
  · rcases Finset.mem_add.mp (support_mul p₁ p₂ he) with ⟨u, hu, v, hv, rfl⟩
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact Nat.add_le_add (hp₁ u hu).2 (hp₂ v hv).2

private lemma support_bounds_signProd {ι τ R : Type*} [CommRing R] [Fintype ι]
    (S : Finset (ι → Bool)) (c : ι → MvPolynomial τ R) {d_c : ℕ}
    (hc : ∀ j : ι, (c j).totalDegree ≤ d_c) :
    ∀ e ∈ (∏ σ ∈ S, signLin c σ).support,
      ((∏ σ ∈ S, signLin c σ).coeff e).totalDegree ≤ S.card * d_c ∧
        e.sum (fun _ k ↦ k) ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro e he
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul] at he ⊢
    rcases eq_or_ne e 0 with rfl | hne
    · simp
    exfalso
    simp [mem_support_iff, coeff_one, hne.symm] at he
  | @insert σ t hσ ih =>
    intro e he
    simp only [Finset.prod_insert hσ, Finset.card_insert_of_notMem hσ] at he ⊢
    have hlin : ∀ u ∈ (signLin c σ).support,
        ((signLin c σ).coeff u).totalDegree ≤ d_c ∧ u.sum (fun _ k ↦ k) ≤ 1 := fun u hu ↦ by
      refine ⟨?_, ?_⟩
      · rw [signLin, coeff_sum]
        refine totalDegree_finsetSum_le fun j _ ↦ ?_
        rw [C_mul_X_eq_monomial, coeff_monomial]
        split_ifs
        · cases σ j <;> simp [totalDegree_neg, hc j]
        · simp
      · rw [signLin, mem_support_iff, coeff_sum] at hu
        obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
        rw [C_mul_X_eq_monomial, coeff_monomial] at hj
        split_ifs at hj with heq
        · subst heq; simp
        · exact absurd rfl hj
    have hb := support_bounds_mul hlin ih e he
    exact ⟨hb.1.trans_eq (by ring), by omega⟩

private lemma totalDegree_eval₂_signProd_le {ι τ R : Type*} [CommRing R] [Fintype ι]
    (S : Finset (ι → Bool)) (c q : ι → MvPolynomial τ R) {d_c d_q : ℕ}
    (hc : ∀ j : ι, (c j).totalDegree ≤ d_c) (hq : ∀ j : ι, (q j).totalDegree ≤ 2 * d_q) :
    (eval₂ (RingHom.id (MvPolynomial τ R)) q
      (halfExponents (∏ σ ∈ S, signLin c σ))).totalDegree ≤ (d_c + d_q) * S.card :=
  totalDegree_eval₂_halfExponents_le _ q (w := d_q) (fun e he ↦ by
    have hb := support_bounds_signProd S c hc e he
    exact (Nat.add_le_add hb.1 (Nat.mul_le_mul_right d_q hb.2)).trans_eq (by ring)) hq

end RadicalNormHelpers

section RadicalNorm

variable {ι A : Type*} [CommRing A] [Fintype ι]

/-- Product of all sign-hypercube linear forms `∑ j, ± c j * X j` over `σ : ι → Bool`. -/
@[expose] noncomputable def fullSignProd (c : ι → A) : MvPolynomial ι A :=
  let _ := Classical.decEq ι
  ∏ σ : ι → Bool, ∑ j : ι, C (signVal (σ j) * c j) * X j

/-- Definitional product formula for `fullSignProd` with an explicit `[DecidableEq ι]` instance. -/
theorem fullSignProd_def [DecidableEq ι] (c : ι → A) :
    fullSignProd c = ∏ σ : ι → Bool, ∑ j : ι, C (signVal (σ j) * c j) * X j := by
  unfold fullSignProd
  exact Finset.prod_congr (by ext σ; simp) fun _ _ ↦ rfl

/-- Reduced sign-hypercube linear-form product fixing the sign at `i₀` to `true` (`+1`). -/
@[expose] noncomputable def relSignProd (i₀ : ι) (c : ι → A) : MvPolynomial ι A :=
  let _ := Classical.decEq ι
  ∏ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ σ i₀ = true),
    ∑ j : ι, C (signVal (σ j) * c j) * X j

/-- Definitional product formula for `relSignProd` with an explicit `[DecidableEq ι]` instance. -/
theorem relSignProd_def [DecidableEq ι] (i₀ : ι) (c : ι → A) :
    relSignProd i₀ c = ∏ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ σ i₀ = true),
      ∑ j : ι, C (signVal (σ j) * c j) * X j := by
  unfold relSignProd
  exact Finset.prod_congr (by ext σ; simp) fun _ _ ↦ rfl

/-- Full sign-hypercube radical norm obtained by halving the exponents of `fullSignProd c`. -/
@[expose] noncomputable def fullRadicalNorm (c : ι → A) : MvPolynomial ι A :=
  halfExponents (fullSignProd c)

/-- Definitional formula for `fullRadicalNorm`. -/
theorem fullRadicalNorm_def (c : ι → A) :
    fullRadicalNorm c = halfExponents (fullSignProd c) := rfl

/-- Reduced sign-hypercube radical norm obtained by halving the exponents of `relSignProd i₀ c`. -/
@[expose] noncomputable def relRadicalNorm (i₀ : ι) (c : ι → A) : MvPolynomial ι A :=
  halfExponents (relSignProd i₀ c)

/-- Definitional formula for `relRadicalNorm`. -/
theorem relRadicalNorm_def (i₀ : ι) (c : ι → A) :
    relRadicalNorm i₀ c = halfExponents (relSignProd i₀ c) := rfl

/-- Exactly `2 ^ (|ι| - 1)` sign vectors `σ : ι → Bool` satisfy `σ i₀ = true`. -/
theorem card_filter_sign_eq_true [DecidableEq ι] (i₀ : ι) :
    (Finset.univ.filter (fun σ : ι → Bool ↦ σ i₀ = true)).card = 2 ^ (Fintype.card ι - 1) := by
  have hsum : (Finset.univ.filter (fun σ : ι → Bool ↦ σ i₀ = true)).card +
      (Finset.univ.filter (fun σ : ι → Bool ↦ ¬ (σ i₀ = true))).card = 2 ^ Fintype.card ι := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool]
  have heq : (Finset.univ.filter (fun σ : ι → Bool ↦ σ i₀ = true)).card =
      (Finset.univ.filter (fun σ : ι → Bool ↦ ¬ (σ i₀ = true))).card :=
    Finset.card_bij (fun σ _ ↦ flipBit i₀ σ)
      (fun σ hσ ↦ by simp [flipBit, (Finset.mem_filter.mp hσ).2])
      (fun _ _ _ _ h ↦ (flipBit_invol i₀).injective h)
      (fun τ hτ ↦ ⟨flipBit i₀ τ, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipBit, ite_true] at hτ ⊢
        cases h : τ i₀ <;> simp_all, flipBit_invol i₀ τ⟩)
  have hpow : 2 ^ Fintype.card ι = 2 * 2 ^ (Fintype.card ι - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i₀⟩), pow_succ, mul_comm]
  omega

/-- The full sign-hypercube product equals `(-1) ^ (2 ^ (|ι| - 1)) * (relSignProd i₀ c) ^ 2`. -/
theorem fullSignProd_eq_sign_mul_relSignProd_sq (i₀ : ι) (c : ι → A) :
    fullSignProd c =
      (-1 : MvPolynomial ι A) ^ (2 ^ (Fintype.card ι - 1)) * (relSignProd i₀ c) ^ 2 := by
  classical
  rw [fullSignProd_def, relSignProd_def]
  change ∏ σ ∈ Finset.univ, signLin c σ = _
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun σ : ι → Bool ↦ σ i₀ = true)]
  have hneg : ∏ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ ¬ (σ i₀ = true)), signLin c σ =
      ∏ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ σ i₀ = true), (-signLin c σ) :=
    prod_invol (fun σ j ↦ !(σ j)) (fun σ ↦ by funext j; simp)
      (fun σ hσ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        cases h : σ i₀ <;> simp_all)
      (fun τ hτ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp [hτ])
      (fun σ _ ↦ by rw [linForm_negSign, neg_neg])
  rw [hneg, Finset.prod_neg, card_filter_sign_eq_true i₀]
  change (∏ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ σ i₀ = true), signLin c σ) *
    ((-1) ^ (2 ^ (Fintype.card ι - 1)) *
      ∏ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ σ i₀ = true), signLin c σ) = _
  ring

/-- When `2 ≤ Fintype.card ι`, `fullSignProd c` equals `(relSignProd i₀ c) ^ 2`. -/
theorem fullSignProd_eq_relSignProd_sq (hι : 2 ≤ Fintype.card ι) (i₀ : ι) (c : ι → A) :
    fullSignProd c = (relSignProd i₀ c) ^ 2 := by
  rw [fullSignProd_eq_sign_mul_relSignProd_sq i₀ c,
    (even_two.pow_of_ne_zero (by omega)).neg_one_pow, one_mul]

/-- Every single-variable sign flip leaves `fullSignProd c` invariant. -/
theorem flipVar_fullSignProd (k : ι) (c : ι → A) :
    flipVar A k (fullSignProd c) = fullSignProd c := by
  classical
  rw [fullSignProd_def, map_prod]
  exact prod_invol (flipBit k) (flipBit_invol k) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _) (fun σ _ ↦ flipVar_linForm k c σ)

/-- Flipping any variable `k ≠ i₀` leaves `relSignProd i₀ c` invariant. -/
theorem flipVar_relSignProd_ne {i₀ k : ι} (hk : k ≠ i₀) (c : ι → A) :
    flipVar A k (relSignProd i₀ c) = relSignProd i₀ c := by
  classical
  rw [relSignProd_def, map_prod]
  exact prod_invol (flipBit k) (flipBit_invol k) (fun _ h ↦ by simpa [flipBit, hk.symm] using h)
    (fun _ h ↦ by simpa [flipBit, hk.symm] using h) (fun σ _ ↦ flipVar_linForm k c σ)

/-- Flipping `i₀` scales `relSignProd i₀ c` by `(-1) ^ (2 ^ (|ι| - 1))`. -/
theorem flipVar_relSignProd_self (i₀ : ι) (c : ι → A) :
    flipVar A i₀ (relSignProd i₀ c) =
      (-1 : MvPolynomial ι A) ^ (2 ^ (Fintype.card ι - 1)) * relSignProd i₀ c := by
  classical
  rw [relSignProd_def, map_prod]
  let S := Finset.univ.filter (fun σ : ι → Bool ↦ σ i₀ = true)
  let τ : (ι → Bool) → (ι → Bool) := fun σ j ↦ !(flipBit i₀ σ j)
  have hτ : Function.Involutive τ := fun σ ↦ by
    funext j
    by_cases h : j = i₀ <;> simp [τ, flipBit, h]
  rw [show (∏ σ ∈ S, flipVar A i₀ (signLin c σ)) = ∏ σ ∈ S, (-signLin c (τ σ)) from
    Finset.prod_congr rfl fun σ _ ↦ by
      rw [flipVar_linForm i₀ c σ, ← linForm_negSign c (τ σ)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [τ],
    Finset.prod_neg, card_filter_sign_eq_true i₀]
  congr 1
  exact prod_invol τ hτ (fun _ h ↦ by simpa [S, τ, flipBit] using h)
    (fun _ h ↦ by simpa [S, τ, flipBit] using h) (fun _ _ ↦ rfl)

/-- When `2 ≤ Fintype.card ι`, every sign flip `flipVar A k` leaves `relSignProd i₀ c` invariant. -/
theorem flipVar_relSignProd (hι : 2 ≤ Fintype.card ι) (i₀ k : ι) (c : ι → A) :
    flipVar A k (relSignProd i₀ c) = relSignProd i₀ c := by
  by_cases hk : k = i₀
  · subst hk
    rw [flipVar_relSignProd_self, (even_two.pow_of_ne_zero (by omega)).neg_one_pow, one_mul]
  · exact flipVar_relSignProd_ne hk c

/-- Base-change functoriality of `fullSignProd`. -/
theorem map_fullSignProd {B : Type*} [CommRing B] (φ : A →+* B) (c : ι → A) :
    map φ (fullSignProd c) = fullSignProd (φ ∘ c) := by
  classical
  simp [fullSignProd_def, map_prod, map_sum, Function.comp_apply]

/-- Base-change functoriality of `relSignProd`. -/
theorem map_relSignProd {B : Type*} [CommRing B] (φ : A →+* B) (i₀ : ι) (c : ι → A) :
    map φ (relSignProd i₀ c) = relSignProd i₀ (φ ∘ c) := by
  classical
  simp [relSignProd_def, map_prod, map_sum, Function.comp_apply]

/-- Base-change functoriality of `fullRadicalNorm`. -/
theorem map_fullRadicalNorm {B : Type*} [CommRing B] (φ : A →+* B) (c : ι → A) :
    map φ (fullRadicalNorm c) = fullRadicalNorm (φ ∘ c) := by
  rw [fullRadicalNorm, map_halfExponents, map_fullSignProd, fullRadicalNorm]

/-- Base-change functoriality of `relRadicalNorm`. -/
theorem map_relRadicalNorm {B : Type*} [CommRing B] (φ : A →+* B) (i₀ : ι) (c : ι → A) :
    map φ (relRadicalNorm i₀ c) = relRadicalNorm i₀ (φ ∘ c) := by
  rw [relRadicalNorm, map_halfExponents, map_relSignProd, relRadicalNorm]

/-- Over *every* commutative ring `A`, `fullSignProd c` has even exponents (by base change from
`ℤ[(Y_j)_{j ∈ ι}]`). -/
theorem hasEvenExponents_fullSignProd (c : ι → A) : (fullSignProd c).HasEvenExponents := by
  have h := (hasEvenExponents_of_flipVar_int
    (fun k ↦ flipVar_fullSignProd k (X : ι → MvPolynomial ι ℤ))).map
    (eval₂Hom (Int.castRingHom A) c)
  rwa [map_fullSignProd, show eval₂Hom (Int.castRingHom A) c ∘ X = c from funext fun _ ↦ by simp]
    at h

/-- Over *every* commutative ring `A`, `relSignProd i₀ c` has even exponents when `2 ≤ |ι|`. -/
theorem hasEvenExponents_relSignProd (hι : 2 ≤ Fintype.card ι) (i₀ : ι) (c : ι → A) :
    (relSignProd i₀ c).HasEvenExponents := by
  have h := (hasEvenExponents_of_flipVar_int
    (fun k ↦ flipVar_relSignProd hι i₀ k (X : ι → MvPolynomial ι ℤ))).map
    (eval₂Hom (Int.castRingHom A) c)
  rwa [map_relSignProd, show eval₂Hom (Int.castRingHom A) c ∘ X = c from funext fun _ ↦ by simp]
    at h

/-- When `2 ≤ Fintype.card ι`, `fullRadicalNorm c = (relRadicalNorm i₀ c) ^ 2`. -/
theorem fullRadicalNorm_eq_relRadicalNorm_sq (hι : 2 ≤ Fintype.card ι) (i₀ : ι) (c : ι → A) :
    fullRadicalNorm c = (relRadicalNorm i₀ c) ^ 2 := by
  rw [fullRadicalNorm, fullSignProd_eq_relSignProd_sq hι i₀ c,
    halfExponents_pow (hasEvenExponents_relSignProd hι i₀ c) 2, relRadicalNorm]

/-- Squared `eval₂` evaluation of `fullRadicalNorm c` along `φ : A →+* B`. -/
theorem eval₂_sq_fullRadicalNorm [DecidableEq ι] {B : Type*} [CommRing B] (φ : A →+* B)
    (v : ι → B) (c : ι → A) :
    eval₂ φ (fun j ↦ v j ^ 2) (fullRadicalNorm c) =
      ∏ σ : ι → Bool, ∑ j : ι, signVal (σ j) * φ (c j) * v j := by
  rw [fullRadicalNorm, eval₂_sq_halfExponents φ v (hasEvenExponents_fullSignProd c),
    fullSignProd_def]
  simp only [← coe_eval₂Hom, map_prod, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', map_signVal]

/-- Squared `eval` evaluation of `fullRadicalNorm c` in `A`. -/
theorem eval_sq_fullRadicalNorm [DecidableEq ι] (v : ι → A) (c : ι → A) :
    eval (fun j ↦ v j ^ 2) (fullRadicalNorm c) =
      ∏ σ : ι → Bool, ∑ j : ι, signVal (σ j) * c j * v j :=
  eval₂_sq_fullRadicalNorm (RingHom.id A) v c

/-- Squared `eval₂` evaluation of `relRadicalNorm i₀ c` along `φ : A →+* B` when `2 ≤ |ι|`. -/
theorem eval₂_sq_relRadicalNorm [DecidableEq ι] {B : Type*} [CommRing B] (φ : A →+* B) (v : ι → B)
    (hι : 2 ≤ Fintype.card ι) (i₀ : ι) (c : ι → A) :
    eval₂ φ (fun j ↦ v j ^ 2) (relRadicalNorm i₀ c) =
      ∏ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ σ i₀ = true),
        ∑ j : ι, signVal (σ j) * φ (c j) * v j := by
  rw [relRadicalNorm, eval₂_sq_halfExponents φ v (hasEvenExponents_relSignProd hι i₀ c),
    relSignProd_def]
  simp only [← coe_eval₂Hom, map_prod, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', map_signVal]

/-- Squared `eval` evaluation of `relRadicalNorm i₀ c` in `A` when `2 ≤ |ι|`. -/
theorem eval_sq_relRadicalNorm [DecidableEq ι] (v : ι → A) (hι : 2 ≤ Fintype.card ι) (i₀ : ι)
    (c : ι → A) :
    eval (fun j ↦ v j ^ 2) (relRadicalNorm i₀ c) =
      ∏ σ ∈ Finset.univ.filter (fun σ : ι → Bool ↦ σ i₀ = true),
        ∑ j : ι, signVal (σ j) * c j * v j :=
  eval₂_sq_relRadicalNorm (RingHom.id A) v hι i₀ c

/-- Weighted total-degree bound for `relRadicalNorm i₀ c` evaluated at `q` with deg `≤ 2 * d_q`. -/
theorem totalDegree_eval₂_relRadicalNorm_le {τ R : Type*} [CommRing R]
    (i₀ : ι) (c q : ι → MvPolynomial τ R) {d_c d_q : ℕ}
    (hc : ∀ j : ι, (c j).totalDegree ≤ d_c) (hq : ∀ j : ι, (q j).totalDegree ≤ 2 * d_q) :
    (eval₂ (RingHom.id (MvPolynomial τ R)) q (relRadicalNorm i₀ c)).totalDegree ≤
      (d_c + d_q) * 2 ^ (Fintype.card ι - 1) := by
  classical
  rw [relRadicalNorm, relSignProd_def]
  simpa only [card_filter_sign_eq_true i₀] using
    totalDegree_eval₂_signProd_le (Finset.univ.filter (fun σ : ι → Bool ↦ σ i₀ = true)) c q hc hq

/-- Weighted total-degree bound for `fullRadicalNorm c` evaluated at `q` with deg `≤ 2 * d_q`. -/
theorem totalDegree_eval₂_fullRadicalNorm_le {τ R : Type*} [CommRing R]
    (c q : ι → MvPolynomial τ R) {d_c d_q : ℕ}
    (hc : ∀ j : ι, (c j).totalDegree ≤ d_c) (hq : ∀ j : ι, (q j).totalDegree ≤ 2 * d_q) :
    (eval₂ (RingHom.id (MvPolynomial τ R)) q (fullRadicalNorm c)).totalDegree ≤
      (d_c + d_q) * 2 ^ Fintype.card ι := by
  classical
  rw [fullRadicalNorm, fullSignProd_def]
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] using
    totalDegree_eval₂_signProd_le (Finset.univ : Finset (ι → Bool)) c q hc hq

end RadicalNorm

/-! ### Concrete positive, negative, sharpness, and low-rank witnesses -/

section Witnesses

/-- Over `ℤ[X₀, X₁]`, `X 0 ^ 2 + 3 * X 1 ^ 2` has even exponents. -/
theorem hasEvenExponents_X_sq_add_three_X_sq :
    (X 0 ^ 2 + 3 * X 1 ^ 2 : MvPolynomial (Fin 2) ℤ).HasEvenExponents :=
  (hasEvenExponents_X_sq 0).add (by
    simpa only [C_eq_natCast, map_ofNat, smul_eq_C_mul] using
      (hasEvenExponents_X_sq (R := ℤ) (1 : Fin 2)).smul (3 : ℤ))

/-- Halving `X 0 ^ 2 + 3 * X 1 ^ 2` yields `X 0 + 3 * X 1`. -/
theorem halfExponents_X_sq_add_three_X_sq :
    halfExponents (X 0 ^ 2 + 3 * X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) = X 0 + 3 * X 1 := by
  rw [halfExponents_add, halfExponents_X_sq, show (3 : MvPolynomial (Fin 2) ℤ) = C 3 from by simp,
    halfExponents_C_mul, halfExponents_X_sq]

/-- Non-vacuity witness for `HasEvenExponents` over `ℤ[X₀, X₁]`. -/
theorem exists_hasEvenExponents_fin_two_int : ∃ p : MvPolynomial (Fin 2) ℤ, p.HasEvenExponents :=
  ⟨X 0 ^ 2 + 3 * X 1 ^ 2, hasEvenExponents_X_sq_add_three_X_sq⟩

/-- Over `ℤ[X₀, X₁]`, `X 0 + X 1` does not have even exponents. -/
theorem not_hasEvenExponents_X_zero_add_X_one :
    ¬ (X 0 + X 1 : MvPolynomial (Fin 2) ℤ).HasEvenExponents := fun h ↦ by
  have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun heq ↦ by
    have := congr_arg (· 0) heq
    simp at this
  have := h (Finsupp.single 0 1) (mem_support_iff.mpr (by simp [coeff_X, hne])) 0
  simp at this

/-- Non-tautology witness for `HasEvenExponents` over `ℤ[X₀, X₁]`. -/
theorem exists_not_hasEvenExponents_fin_two_int :
    ∃ p : MvPolynomial (Fin 2) ℤ, ¬ p.HasEvenExponents :=
  ⟨X 0 + X 1, not_hasEvenExponents_X_zero_add_X_one⟩

/-- Characteristic-2 sharpness: over `ZMod 2`, `X 0` is invariant under every `flipVar`. -/
theorem flipVar_X_zero_zmod_two (i : Fin 1) : flipVar (ZMod 2) i (X 0) = X 0 := by
  fin_cases i
  have hneg : (-1 : ZMod 2) = 1 := by decide
  change flipVar (ZMod 2) (0 : Fin 1) (X 0) = X 0
  rw [flipVar_X_self, show -(X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 2)) = C (-1) * X 0 by simp,
    hneg, map_one, one_mul]

/-- Characteristic-2 sharpness: over `ZMod 2`, `X 0` fails `HasEvenExponents`. -/
theorem not_hasEvenExponents_X_zero_zmod_two :
    ¬ (X 0 : MvPolynomial (Fin 1) (ZMod 2)).HasEvenExponents := fun h ↦ by
  simpa using h (Finsupp.single 0 1) (mem_support_iff.mpr (by rw [coeff_X_same]; decide)) 0

/-- Rank-1 formula: `relSignProd 0 c = C (c 0) * X 0`. -/
theorem relSignProd_fin_one {A : Type*} [CommRing A] (c : Fin 1 → A) :
    relSignProd (0 : Fin 1) c = C (c 0) * X 0 := by
  have hS : Finset.univ.filter (fun σ : Fin 1 → Bool ↦ σ 0 = true) = {fun _ ↦ true} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ by funext i; fin_cases i; exact h, fun h ↦ by rw [h]⟩
  rw [relSignProd_def, hS, Finset.prod_singleton, Fin.sum_univ_one]
  simp

/-- Cardinality sharpness: for `ι = Fin 1`, `relSignProd 0 (fun _ ↦ 1)` fails `HasEvenExponents`. -/
theorem not_hasEvenExponents_relSignProd_fin_one :
    ¬ (relSignProd (0 : Fin 1) (fun _ ↦ (1 : ℤ))).HasEvenExponents := fun h ↦ by
  rw [relSignProd_fin_one, map_one, one_mul] at h
  simpa using h (Finsupp.single 0 1) (mem_support_iff.mpr (by rw [coeff_X_same]; decide)) 0

/-- Cardinality sharpness: for `ι = Fin 1`, `fullRadicalNorm 1 ≠ (relRadicalNorm 0 1) ^ 2`. -/
theorem fullRadicalNorm_fin_one_ne_relRadicalNorm_sq :
    fullRadicalNorm (fun _ : Fin 1 ↦ (1 : ℤ)) ≠
      (relRadicalNorm (0 : Fin 1) (fun _ ↦ (1 : ℤ))) ^ 2 := by
  have hrel : relRadicalNorm (0 : Fin 1) (fun _ ↦ (1 : ℤ)) = 0 := by
    rw [relRadicalNorm, relSignProd_fin_one]
    ext d
    simp only [map_one, one_mul, coeff_halfExponents, coeff_X, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
    split_ifs with h
    · have := congr_arg (· 0) h
      simp [smul_eq_mul] at this
      omega
    · rfl
  have hfull : fullRadicalNorm (fun _ : Fin 1 ↦ (1 : ℤ)) = -X 0 := by
    rw [fullRadicalNorm, fullSignProd_eq_sign_mul_relSignProd_sq (0 : Fin 1), relSignProd_fin_one]
    simp only [Fintype.card_fin, Nat.sub_self, pow_zero, pow_one, map_one, one_mul, neg_one_mul,
      halfExponents_neg, halfExponents_X_sq]
  rw [hrel, hfull, zero_pow two_ne_zero]
  intro h
  simpa using congr_arg (fun p : MvPolynomial (Fin 1) ℤ ↦ p.coeff (Finsupp.single 0 1)) h

/-- Concrete `Fin 2` formula for `relSignProd`. -/
theorem relSignProd_fin_two {A : Type*} [CommRing A] (c : Fin 2 → A) :
    relSignProd (0 : Fin 2) c = C (c 0 ^ 2) * X 0 ^ 2 - C (c 1 ^ 2) * X 1 ^ 2 := by
  let σ₁ : Fin 2 → Bool := fun _ ↦ true
  let σ₂ : Fin 2 → Bool := fun i ↦ decide (i = 0)
  have hne : σ₁ ≠ σ₂ := fun h ↦ by
    have := congr_fun h 1
    simp [σ₁, σ₂] at this
  have hS : Finset.univ.filter (fun σ : Fin 2 → Bool ↦ σ 0 = true) = {σ₁, σ₂} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun h0 ↦ ?_, by rintro (rfl | rfl) <;> simp [σ₁, σ₂]⟩
    cases h1 : σ 1 <;> [right; left] <;> (funext i; fin_cases i <;> simp [σ₁, σ₂, h0, h1])
  rw [relSignProd_def, hS, Finset.prod_pair hne, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [show σ₂ 0 = true by decide, show σ₂ 1 = false by decide, σ₁, signVal_true,
    signVal_false, one_mul, map_neg, neg_mul, map_pow]
  ring

/-- Concrete `Fin 2` evaluation: `relRadicalNorm 0 c = C (c 0 ^ 2) * X 0 - C (c 1 ^ 2) * X 1`. -/
theorem relRadicalNorm_fin_two {A : Type*} [CommRing A] (c : Fin 2 → A) :
    relRadicalNorm (0 : Fin 2) c = C (c 0 ^ 2) * X 0 - C (c 1 ^ 2) * X 1 := by
  rw [relRadicalNorm, relSignProd_fin_two, halfExponents_sub, halfExponents_C_mul,
    halfExponents_C_mul, halfExponents_X_sq, halfExponents_X_sq]

end Witnesses

end MvPolynomial
