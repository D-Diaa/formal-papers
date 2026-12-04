/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.EquivariantMatroid.Basic
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Polynomial Reversal, Palindromicity, and Poset Incidence-Algebra KLS Engine

Degree-`r` polynomial reversal (`PaperLib.polyRev`), palindromicity
(`PaperLib.IsPalindromicOfDeg`), and the incidence-algebra Kazhdan–Lusztig–Stanley
(`PaperLib.PosetKLS.posetKLIA`, `PaperLib.PosetKLS.posetRightKLSIA`) machinery over
`Polynomial ℂ` for arbitrary strictly monotone ranked finite posets.

## Main declarations
- `PaperLib.polyRev`, `PaperLib.IsPalindromicOfDeg`, `PaperLib.isPalindromicOfDeg_iff_polyRev`,
  `PaperLib.eq_zero_of_isPalindromicOfDeg_of_coeff_eq_zero_of_le`.
- `PaperLib.PosetKLS.negLowerHalf`, `PaperLib.PosetKLS.iaRev`, `PaperLib.PosetKLS.zetaX`,
  `PaperLib.PosetKLS.posetCharPolyIA`, `PaperLib.PosetKLS.posetKLIA`,
  `PaperLib.PosetKLS.posetRightKLSIA`.

## References
- R. P. Stanley, *Subdivisions and local $h$-vectors*, J. Amer. Math. Soc. **5** (1992), 805–851,
  doi:10.2307/2152711.
- G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Z. Wahrscheinlichkeitstheorie und Verw. Gebiete **2** (1964), 340–368,
  doi:10.1007/bf00531932.
- B. Elias, N. Proudfoot, and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  Adv. Math. **299** (2016), 36–70, doi:10.1016/j.aim.2016.05.005.
-/

public section

open Set Polynomial
open scoped Pointwise

namespace PaperLib

/-! ### 1. Degree-`r` Polynomial Reversal, Palindromicity, and Half-Truncation -/

section PolyRevAndPalindromic
variable {R S : Type*}

section Semiring
variable [Semiring R] [Semiring S]

/-- Degree-`r` polynomial reversal $t^r p(t^{-1}) = \sum_{d=0}^r ([t^{r-d}]\,p)\,t^d$. -/
@[expose] noncomputable def polyRev (r : ℕ) (p : Polynomial R) : Polynomial R :=
  ∑ d ∈ Finset.range (r + 1), Polynomial.monomial d (p.coeff (r - d))

/-- Unfolding formula for `polyRev`. -/
theorem polyRev_def (r : ℕ) (p : Polynomial R) :
    polyRev r p = ∑ d ∈ Finset.range (r + 1), Polynomial.monomial d (p.coeff (r - d)) := rfl

@[simp, grind =] theorem coeff_polyRev (r : ℕ) (p : Polynomial R) (d : ℕ) :
    (polyRev r p).coeff d = if d ≤ r then p.coeff (r - d) else 0 := by
  rw [polyRev_def, Polynomial.finsetSum_coeff]
  by_cases hd : d ≤ r
  · rw [ite_eq_left hd, Finset.sum_eq_single d (fun _ _ hk ↦ coeff_monomial_of_ne _ hk.symm)
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) h), coeff_monomial_same]
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun k hk ↦
      coeff_monomial_of_ne _ (by have := Finset.mem_range.mp hk; omega)

@[simp] theorem polyRev_zero (r : ℕ) : polyRev r (0 : Polynomial R) = 0 := by ext; simp

@[simp] theorem polyRev_add (r : ℕ) (p q : Polynomial R) :
    polyRev r (p + q) = polyRev r p + polyRev r q := by
  ext d; simp only [coeff_polyRev, Polynomial.coeff_add]; split_ifs <;> simp

/-- `polyRev` distributes over finite sums. -/
theorem polyRev_sum {ι : Type*} (r : ℕ) (s : Finset ι) (f : ι → Polynomial R) :
    polyRev r (∑ i ∈ s, f i) = ∑ i ∈ s, polyRev r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, polyRev_add, ih]

@[simp] theorem polyRev_C (r : ℕ) (c : R) :
    polyRev r (Polynomial.C c) = Polynomial.monomial r c := by
  ext d; simp only [coeff_polyRev, Polynomial.coeff_C, Polynomial.coeff_monomial_apply]
  split_ifs <;> first | rfl | omega

@[simp] theorem polyRev_one_zero : polyRev 0 (1 : Polynomial R) = 1 := by
  rw [← Polynomial.C_1, polyRev_C, Polynomial.monomial_zero_left, Polynomial.C_1]

@[simp] theorem polyRev_monomial {k r : ℕ} (hk : k ≤ r) (c : R) :
    polyRev r (Polynomial.monomial k c) = Polynomial.monomial (r - k) c := by
  ext d; simp only [coeff_polyRev, Polynomial.coeff_monomial_apply]
  split_ifs <;> first | rfl | omega

@[simp] theorem polyRev_X_pow {k r : ℕ} (hk : k ≤ r) :
    polyRev r (Polynomial.X ^ k : Polynomial R) = Polynomial.X ^ (r - k) := by
  rw [← one_mul (Polynomial.X ^ k), ← Polynomial.C_1, Polynomial.C_mul_X_pow_eq_monomial,
    polyRev_monomial hk, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1, one_mul]

/-- Degree-`r` reversal is an involution on polynomials vanishing above degree `r`. -/
theorem polyRev_polyRev {r : ℕ} {p : Polynomial R} (hp : ∀ d, r < d → p.coeff d = 0) :
    polyRev r (polyRev r p) = p := by
  ext d; rw [coeff_polyRev]; by_cases hd : d ≤ r
  · rw [ite_eq_left hd, coeff_polyRev, ite_eq_left (Nat.sub_le r d), Nat.sub_sub_self hd]
  · rw [ite_eq_right hd, hp d (not_le.mp hd)]

/-- `polyRev` is multiplicative with respect to degree addition when terms vanish above the
bounds. -/
theorem polyRev_mul {r₁ r₂ : ℕ} {p q : Polynomial R} (hp : ∀ d, r₁ < d → p.coeff d = 0)
    (hq : ∀ d, r₂ < d → q.coeff d = 0) :
    polyRev (r₁ + r₂) (p * q) = polyRev r₁ p * polyRev r₂ q := by
  have hflt (n : ℕ) (f g : ℕ → R) (hf : ∀ k, r₁ < k → f k = 0) (hg : ∀ k, r₂ < k → g k = 0) :
      ∑ x ∈ Finset.antidiagonal n, f x.1 * g x.2 =
        ∑ x ∈ (Finset.antidiagonal n).filter (fun x ↦ x.1 ≤ r₁ ∧ x.2 ≤ r₂), f x.1 * g x.2 := by
    refine (Finset.sum_filter_of_ne fun x _ hne ↦ ?_).symm; by_contra hnot
    rw [not_and_or, not_le, not_le] at hnot
    exact hnot.elim (fun h ↦ hne (by rw [hf _ h, zero_mul]))
      (fun h ↦ hne (by rw [hg _ h, mul_zero]))
  ext d; rw [coeff_polyRev, Polynomial.coeff_mul]; by_cases hd : d ≤ r₁ + r₂
  · rw [ite_eq_left hd, Polynomial.coeff_mul, hflt (r₁ + r₂ - d) p.coeff q.coeff hp hq,
      hflt d (polyRev r₁ p).coeff (polyRev r₂ q).coeff
        (fun k hk ↦ by rw [coeff_polyRev, ite_eq_right (not_le.mpr hk)])
        (fun k hk ↦ by rw [coeff_polyRev, ite_eq_right (not_le.mpr hk)])]
    refine Finset.sum_bij (fun x _ ↦ (r₁ - x.1, r₂ - x.2))
      (fun x hx ↦ by
        have := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
        have hx2 := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_antidiagonal.mpr (by omega), Nat.sub_le _ _, Nat.sub_le _ _⟩)
      (fun _ hx₁ _ hx₂ hEq ↦ by
        have := (Finset.mem_filter.mp hx₁).2; have := (Finset.mem_filter.mp hx₂).2
        ext <;> simp only [Prod.mk.injEq] at hEq <;> omega)
      (fun y hy ↦ by
        have := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
        have hy2 := (Finset.mem_filter.mp hy).2
        exact ⟨(r₁ - y.1, r₂ - y.2), Finset.mem_filter.mpr
          ⟨Finset.mem_antidiagonal.mpr (by omega), Nat.sub_le _ _, Nat.sub_le _ _⟩,
          Prod.ext (by omega) (by omega)⟩)
      (fun x hx ↦ by
        have := (Finset.mem_filter.mp hx).2
        rw [coeff_polyRev, ite_eq_left (Nat.sub_le r₁ x.1), Nat.sub_sub_self this.1,
          coeff_polyRev, ite_eq_left (Nat.sub_le r₂ x.2), Nat.sub_sub_self this.2])
  · rw [ite_eq_right hd, eq_comm, Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx; rcases lt_or_ge r₁ x.1 with h1 | h1
    · rw [coeff_polyRev, ite_eq_right (not_le.mpr h1), zero_mul]
    · simp only [coeff_polyRev]; rw [ite_eq_right (show ¬x.2 ≤ r₂ by omega), mul_zero]

/-- `polyRev` commutes with coefficientwise ring homomorphisms. -/
theorem polyRev_map (φ : R →+* S) (r : ℕ) (p : Polynomial R) :
    Polynomial.map φ (polyRev r p) = polyRev r (Polynomial.map φ p) := by
  ext d; simp only [Polynomial.coeff_map, coeff_polyRev]; split_ifs <;> simp

/-- `polyRev` commutes with coefficientwise additive homomorphisms `polyMapAddHom`. -/
theorem polyRev_polyMapAddHom (φ : R →+ S) (r : ℕ) (p : Polynomial R) :
    polyMapAddHom φ (polyRev r p) = polyRev r (polyMapAddHom φ p) := by
  ext d; simp only [coeff_polyMapAddHom, coeff_polyRev]; split_ifs <;> simp

/-- A polynomial `p` is **palindromic of degree `r`** if all coefficients above `r` vanish and
`[t^d] p = [t^{r-d}] p` for all `d ≤ r`. -/
@[expose] def IsPalindromicOfDeg (r : ℕ) (p : Polynomial R) : Prop :=
  (∀ d : ℕ, r < d → p.coeff d = 0) ∧ ∀ d ≤ r, p.coeff d = p.coeff (r - d)

/-- Unfolding characterization of `IsPalindromicOfDeg`. -/
theorem isPalindromicOfDeg_def (r : ℕ) (p : Polynomial R) :
    IsPalindromicOfDeg r p ↔
      (∀ d : ℕ, r < d → p.coeff d = 0) ∧ ∀ d ≤ r, p.coeff d = p.coeff (r - d) := Iff.rfl

/-- `IsPalindromicOfDeg r p` holds if and only if `polyRev r p = p`. -/
theorem isPalindromicOfDeg_iff_polyRev (r : ℕ) (p : Polynomial R) :
    IsPalindromicOfDeg r p ↔ polyRev r p = p := by
  rw [isPalindromicOfDeg_def, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]; constructor
  · rintro ⟨hhi, hsym⟩ d; rw [coeff_polyRev]; by_cases hd : d ≤ r
    · rw [ite_eq_left hd, (hsym d hd).symm]
    · rw [ite_eq_right hd, (hhi d (not_le.mp hd)).symm]
  · intro h; refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_⟩
    · have := h d; rwa [coeff_polyRev, ite_eq_right (not_le_of_gt hd), eq_comm] at this
    · have := h d; rwa [coeff_polyRev, ite_eq_left hd, eq_comm] at this

/-- Zero is palindromic of any degree `r`. -/
theorem isPalindromicOfDeg_zero (r : ℕ) : IsPalindromicOfDeg r (0 : Polynomial R) :=
  (isPalindromicOfDeg_iff_polyRev r 0).mpr (polyRev_zero r)

/-- One is palindromic of degree `0`. -/
theorem isPalindromicOfDeg_one_zero : IsPalindromicOfDeg 0 (1 : Polynomial R) :=
  (isPalindromicOfDeg_iff_polyRev 0 1).mpr polyRev_one_zero

/-- Sum of two polynomials palindromic of degree `r` is palindromic of degree `r`. -/
theorem IsPalindromicOfDeg.add {r : ℕ} {p q : Polynomial R} (hp : IsPalindromicOfDeg r p)
    (hq : IsPalindromicOfDeg r q) : IsPalindromicOfDeg r (p + q) := by
  rw [isPalindromicOfDeg_iff_polyRev] at hp hq ⊢; rw [polyRev_add, hp, hq]

/-- Ring homomorphisms preserve `IsPalindromicOfDeg`. -/
theorem IsPalindromicOfDeg.map (φ : R →+* S) {r : ℕ} {p : Polynomial R}
    (hp : IsPalindromicOfDeg r p) : IsPalindromicOfDeg r (Polynomial.map φ p) := by
  rw [isPalindromicOfDeg_iff_polyRev] at hp ⊢; rw [← polyRev_map, hp]

/-- Coefficientwise additive homomorphisms `polyMapAddHom` preserve `IsPalindromicOfDeg`. -/
theorem IsPalindromicOfDeg.polyMapAddHom (φ : R →+ S) {r : ℕ} {p : Polynomial R}
    (hp : IsPalindromicOfDeg r p) : IsPalindromicOfDeg r (polyMapAddHom φ p) := by
  rw [isPalindromicOfDeg_iff_polyRev] at hp ⊢; rw [← polyRev_polyMapAddHom, hp]

/-- Any polynomial that is palindromic of degree `r` and vanishes for `r ≤ 2 * d` is zero. -/
theorem eq_zero_of_isPalindromicOfDeg_of_coeff_eq_zero_of_le {r : ℕ} {p : Polynomial R}
    (hpal : IsPalindromicOfDeg r p) (hdeg : ∀ d : ℕ, r ≤ 2 * d → p.coeff d = 0) : p = 0 := by
  ext d; rw [Polynomial.coeff_zero]; by_cases hd : r ≤ 2 * d
  · exact hdeg d hd
  · by_cases hdr : d ≤ r
    · rw [hpal.2 d hdr]; exact hdeg (r - d) (by omega)
    · exact hpal.1 d (not_le.mp hdr)
end Semiring

section Ring
variable [Ring R] [Ring S]

@[simp] theorem polyRev_neg (r : ℕ) (p : Polynomial R) : polyRev r (-p) = -polyRev r p := by
  ext d; simp only [coeff_polyRev, Polynomial.coeff_neg]; split_ifs <;> simp

@[simp] theorem polyRev_sub (r : ℕ) (p q : Polynomial R) :
    polyRev r (p - q) = polyRev r p - polyRev r q := by
  rw [sub_eq_add_neg, polyRev_add, polyRev_neg, ← sub_eq_add_neg]

theorem polyRev_zsmul (r : ℕ) (c : ℤ) (p : Polynomial R) :
    polyRev r (c • p) = c • polyRev r p := by
  ext d; simp only [coeff_polyRev, AddMonoidAlgebra.coeff_smul_apply]; split_ifs <;> simp

/-- Negation preserves `IsPalindromicOfDeg`. -/
theorem IsPalindromicOfDeg.neg {r : ℕ} {p : Polynomial R} (hp : IsPalindromicOfDeg r p) :
    IsPalindromicOfDeg r (-p) := by
  rw [isPalindromicOfDeg_iff_polyRev] at hp ⊢; rw [polyRev_neg, hp]

/-- Difference of two polynomials palindromic of degree `r` is palindromic of degree `r`. -/
theorem IsPalindromicOfDeg.sub {r : ℕ} {p q : Polynomial R} (hp : IsPalindromicOfDeg r p)
    (hq : IsPalindromicOfDeg r q) : IsPalindromicOfDeg r (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

end Ring
end PolyRevAndPalindromic

/-! ### 2. Ranked-Poset Incidence-Algebra KLS Engine -/

namespace PosetKLS

section HalfTruncation
variable {R S : Type*} [Ring R]

/-- Negated strict lower half $-\sum_{2d < r} ([t^d]\,p)\,t^d$ of a polynomial `p`. -/
noncomputable def negLowerHalf (r : ℕ) (p : Polynomial R) : Polynomial R :=
  -∑ d ∈ Finset.range ((r + 1) / 2), Polynomial.monomial d (p.coeff d)

/-- Coefficient formula for `negLowerHalf`. -/
lemma coeff_negLowerHalf (r : ℕ) (p : Polynomial R) (d : ℕ) :
    (negLowerHalf r p).coeff d = if 2 * d < r then -p.coeff d else 0 := by
  rw [negLowerHalf, Polynomial.coeff_neg, Polynomial.finsetSum_coeff]
  by_cases hd : 2 * d < r
  · rw [ite_eq_left hd, Finset.sum_eq_single d (fun _ _ hk ↦ coeff_monomial_of_ne _ hk.symm)
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h), coeff_monomial_same]
  · rw [ite_eq_right hd, Finset.sum_eq_zero fun k hk ↦
      coeff_monomial_of_ne _ (by have := Finset.mem_range.mp hk; omega), neg_zero]

/-- Ring homomorphisms commute with `negLowerHalf`. -/
lemma negLowerHalf_map [Ring S] (φ : R →+* S) (r : ℕ) (p : Polynomial R) :
    Polynomial.map φ (negLowerHalf r p) = negLowerHalf r (Polynomial.map φ p) := by
  ext d; simp only [Polynomial.coeff_map, coeff_negLowerHalf]; split_ifs <;> simp

end HalfTruncation

/-- Polynomial-valued Möbius function in the incidence algebra of `P`. -/
noncomputable def muC (P : Type*) [PartialOrder P] [LocallyFiniteOrder P] :
    IncidenceAlgebra (Polynomial ℂ) P where
  toFun a b := by classical exact if a ≤ b then Polynomial.C (IncidenceAlgebra.mu ℂ a b) else 0
  eq_zero_of_not_le' _ _ hab := by classical exact ite_eq_right hab

section IncidenceEngine
variable {P : Type*} [PartialOrder P]

/-- Interval-wise polynomial reversal in the incidence algebra of a ranked poset. -/
noncomputable def iaRev (rk : P → ℕ) (f : IncidenceAlgebra (Polynomial ℂ) P) :
    IncidenceAlgebra (Polynomial ℂ) P where
  toFun a b := by classical exact if a ≤ b then polyRev (rk b - rk a) (f a b) else 0
  eq_zero_of_not_le' _ _ hab := by classical exact ite_eq_right hab

/-- Evaluation of `iaRev` on `a ≤ b`. -/
lemma iaRev_apply {rk : P → ℕ} (f : IncidenceAlgebra (Polynomial ℂ) P) {a b : P}
    (hab : a ≤ b) : iaRev rk f a b = polyRev (rk b - rk a) (f a b) := by
  classical exact ite_eq_left hab

/-- `iaRev` is an algebra endomorphism on elements whose degrees are bounded by rank differences. -/
lemma iaRev_mul [LocallyFiniteOrder P] {rk : P → ℕ} (hrk : Monotone rk)
    {f g : IncidenceAlgebra (Polynomial ℂ) P}
    (hf : ∀ {a b d}, rk b - rk a < d → (f a b).coeff d = 0)
    (hg : ∀ {a b d}, rk b - rk a < d → (g a b).coeff d = 0) :
    iaRev rk (f * g) = iaRev rk f * iaRev rk g := by
  classical
  refine IncidenceAlgebra.ext fun a b hab ↦ ?_
  rw [iaRev_apply _ hab, IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply, polyRev_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hax, hxb⟩ := Finset.mem_Icc.mp hx; have := hrk hax; have := hrk hxb
  rw [iaRev_apply _ hax, iaRev_apply _ hxb,
    show rk b - rk a = (rk x - rk a) + (rk b - rk x) by omega]
  exact polyRev_mul (@hf a x) (@hg x b)

/-- The polynomial-weighted zeta function $(a, b) \mapsto t^{\mathrm{rk}(b)-\mathrm{rk}(a)}$. -/
noncomputable def zetaX (rk : P → ℕ) : IncidenceAlgebra (Polynomial ℂ) P where
  toFun a b := by classical exact if a ≤ b then Polynomial.X ^ (rk b - rk a) else 0
  eq_zero_of_not_le' _ _ hab := by classical exact ite_eq_right hab

/-- Evaluation of `zetaX` on `a ≤ b`. -/
lemma zetaX_apply {rk : P → ℕ} {a b : P} (hab : a ≤ b) :
    zetaX rk a b = Polynomial.X ^ (rk b - rk a) := by classical exact ite_eq_left hab

lemma muC_apply [LocallyFiniteOrder P] [DecidableEq P] {a b : P} (hab : a ≤ b) :
    muC P a b = Polynomial.C (IncidenceAlgebra.mu ℂ a b) := by
  classical rw [muC, IncidenceAlgebra.coe_mk, ite_eq_left hab]; congr!

lemma zetaP_mul_muC [LocallyFiniteOrder P] [DecidableEq P] [DecidableRel (α := P) (· ≤ ·)] :
    IncidenceAlgebra.zeta (Polynomial ℂ) * muC P = 1 := by
  refine IncidenceAlgebra.ext fun a b _ ↦ ?_
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
  have hsum : (∑ x ∈ Finset.Icc a b, IncidenceAlgebra.zeta (Polynomial ℂ) a x * muC P x b) =
      Polynomial.C (∑ x ∈ Finset.Icc a b, IncidenceAlgebra.mu ℂ x b) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [IncidenceAlgebra.zeta_apply, ite_eq_left (Finset.mem_Icc.mp hx).1, one_mul,
      muC_apply (Finset.mem_Icc.mp hx).2]
  rw [hsum, IncidenceAlgebra.sum_Icc_mu_left]; split_ifs <;> simp

/-- Interval-wise reversal of `zetaX rk` equals the constant zeta element. -/
lemma iaRev_zetaX [DecidableRel (α := P) (· ≤ ·)] (rk : P → ℕ) :
    iaRev rk (zetaX rk) = IncidenceAlgebra.zeta (Polynomial ℂ) := by
  refine IncidenceAlgebra.ext fun a b hab ↦ ?_
  rw [iaRev_apply _ hab, zetaX_apply hab, IncidenceAlgebra.zeta_apply, ite_eq_left hab,
    ← one_mul (Polynomial.X ^ _), ← Polynomial.C_1, Polynomial.C_mul_X_pow_eq_monomial,
    polyRev_monomial le_rfl, Nat.sub_self, Polynomial.monomial_zero_left, Polynomial.C_1]

/-- Characteristic-polynomial kernel `muC * zetaX` in the incidence algebra of `P`. -/
noncomputable def posetCharPolyIA [LocallyFiniteOrder P] (rk : P → ℕ) :
    IncidenceAlgebra (Polynomial ℂ) P := muC P * zetaX rk

/-- Interval expansion of `posetCharPolyIA`. -/
lemma posetCharPolyIA_apply [LocallyFiniteOrder P] [DecidableEq P] {rk : P → ℕ} (a b : P) :
    posetCharPolyIA rk a b =
      ∑ x ∈ Finset.Icc a b, Polynomial.C (IncidenceAlgebra.mu ℂ a x) * X ^ (rk b - rk x) := by
  rw [posetCharPolyIA, IncidenceAlgebra.mul_apply]
  exact Finset.sum_congr rfl fun x hx ↦
    by rw [muC_apply (Finset.mem_Icc.mp hx).1, zetaX_apply (Finset.mem_Icc.mp hx).2]

/-- On diagonal pairs `(a, a)`, `posetCharPolyIA` equals `1`. -/
lemma posetCharPolyIA_self [LocallyFiniteOrder P] (rk : P → ℕ) (a : P) :
    posetCharPolyIA rk a a = 1 := by classical rw [posetCharPolyIA_apply]; simp

/-- Coefficients of `posetCharPolyIA rk a b` vanish above degree `rk b - rk a`. -/
lemma coeff_posetCharPolyIA_eq_zero_of_gt [LocallyFiniteOrder P] {rk : P → ℕ}
    (hrk : Monotone rk) {a b : P} {d : ℕ} (hd : rk b - rk a < d) :
    (posetCharPolyIA rk a b).coeff d = 0 := by
  classical rw [posetCharPolyIA_apply, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun x hx ↦ by
    have := hrk (Finset.mem_Icc.mp hx).1
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

/-- Top coefficient of `posetCharPolyIA rk a b` at degree `rk b - rk a` is `1`. -/
lemma coeff_posetCharPolyIA_top [LocallyFiniteOrder P] {rk : P → ℕ} (hrk : StrictMono rk)
    {a b : P} (hab : a ≤ b) : (posetCharPolyIA rk a b).coeff (rk b - rk a) = 1 := by
  classical rw [posetCharPolyIA_apply, Polynomial.finsetSum_coeff, Finset.sum_eq_single a
    (fun x hx hxa ↦ by
      have := hrk (lt_of_le_of_ne (Finset.mem_Icc.mp hx).1 hxa.symm)
      have := hrk.monotone (Finset.mem_Icc.mp hx).2
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero])
    (fun h ↦ absurd (Finset.left_mem_Icc.mpr hab) h),
    IncidenceAlgebra.mu_self, Polynomial.C_1, one_mul, Polynomial.coeff_X_pow, ite_eq_left rfl]

/-- The characteristic kernel satisfies the $P$-kernel identity `iaRev rk χ * χ = 1`. -/
lemma iaRev_posetCharPolyIA_mul [LocallyFiniteOrder P] [DecidableEq P] {rk : P → ℕ}
    (hrk : Monotone rk) : iaRev rk (posetCharPolyIA rk) * posetCharPolyIA rk = 1 := by
  classical
  have hmu : ∀ {a b d}, rk b - rk a < d → (muC P a b).coeff d = 0 := fun {a b d} hd ↦ by
    by_cases hab : a ≤ b
    · rw [muC_apply hab, Polynomial.coeff_C, ite_eq_right (by omega)]
    · simp [IncidenceAlgebra.apply_eq_zero_of_not_le hab]
  have hzx : ∀ {a b d}, rk b - rk a < d → (zetaX rk a b).coeff d = 0 := fun {a b d} hd ↦ by
    by_cases hab : a ≤ b
    · rw [zetaX_apply hab, Polynomial.coeff_X_pow, ite_eq_right (by omega)]
    · simp [IncidenceAlgebra.apply_eq_zero_of_not_le hab]
  rw [posetCharPolyIA, iaRev_mul hrk hmu hzx, iaRev_zetaX, mul_assoc (iaRev rk (muC P)),
    ← mul_assoc (IncidenceAlgebra.zeta _), zetaP_mul_muC, one_mul]
  refine IncidenceAlgebra.ext fun a b _ ↦ ?_
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
  have hterm x (hx : x ∈ Finset.Icc a b) : iaRev rk (muC P) a x * zetaX rk x b =
      Polynomial.C (IncidenceAlgebra.mu ℂ a x) * X ^ (rk b - rk a) := by
    obtain ⟨hax, hxb⟩ := Finset.mem_Icc.mp hx; have := hrk hax; have := hrk hxb
    rw [iaRev_apply _ hax, muC_apply hax, zetaX_apply hxb, polyRev_C,
      ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add,
      show rk x - rk a + (rk b - rk x) = rk b - rk a by omega]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, IncidenceAlgebra.sum_Icc_mu_right]
  split_ifs with hEq <;> [subst hEq; skip] <;> simp

private lemma polyRev_negLowerHalf_of_anti {r : ℕ} {H : Polynomial ℂ}
    (hanti : polyRev r H = -H) (hdeg : ∀ d, r < d → H.coeff d = 0) :
    polyRev r (negLowerHalf r H) = negLowerHalf r H + H := by
  ext d; rw [coeff_polyRev, Polynomial.coeff_add, coeff_negLowerHalf]; by_cases hdr : d ≤ r
  · rw [ite_eq_left hdr, coeff_negLowerHalf]
    have hsym := congrArg (·.coeff d) hanti
    rw [coeff_polyRev, ite_eq_left hdr, Polynomial.coeff_neg] at hsym
    by_cases hd : 2 * d < r
    · rw [ite_eq_right (by omega), ite_eq_left hd]; ring
    · by_cases hmid : 2 * d = r
      · rw [ite_eq_right (by omega), ite_eq_right hd, zero_add]
        have hsym' : H.coeff d = -H.coeff d := by simpa [show r - d = d by omega] using hsym
        have h2 : (2 : ℂ) * H.coeff d = 0 := by
          rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hsym'
        exact ((mul_eq_zero.mp h2).resolve_left two_ne_zero).symm
      · rw [ite_eq_left (by omega), ite_eq_right hd, zero_add, hsym, neg_neg]
  · rw [ite_eq_right hdr, coeff_negLowerHalf, ite_eq_right (by omega), hdeg d (not_le.mp hdr),
      add_zero]

/-- Erasing the left endpoint from `Finset.Icc a b` gives `Finset.Ioc a b`. -/
lemma Icc_erase_left [LocallyFiniteOrder P] [DecidableEq P] {a b : P} :
    (Finset.Icc a b).erase a = Finset.Ioc a b := by
  ext x; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ioc]
  exact ⟨fun ⟨hne, h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 hne.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.ne', h1.le, h2⟩⟩

/-- Erasing the right endpoint from `Finset.Icc a b` gives `Finset.Ico a b`. -/
lemma Icc_erase_right [LocallyFiniteOrder P] [DecidableEq P] {a b : P} :
    (Finset.Icc a b).erase b = Finset.Ico a b := by
  ext x; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ico]
  exact ⟨fun ⟨hne, h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 hne⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.ne, h1, h2.le⟩⟩

/-- Recursive underlying function for the KLS right element `posetKLIA`. -/
noncomputable def posetKLFun [LocallyFiniteOrder P] {rk : P → ℕ} (hrk : StrictMono rk)
    (a b : P) : Polynomial ℂ :=
  let _ := Classical.decEq P
  let _ := Classical.decRel (· < · : P → P → Prop)
  if a = b then 1 else if a < b then negLowerHalf (rk b - rk a)
    (∑ x ∈ (Finset.Ioc a b).attach, posetCharPolyIA rk a x.1 * posetKLFun hrk x.1 b) else 0
termination_by rk b - rk a
decreasing_by
  obtain ⟨hax, hxb⟩ := Finset.mem_Ioc.mp x.2; have := hrk hax; have := hrk.monotone hxb; omega

/-- Kazhdan–Lusztig–Stanley right KLS element in the incidence algebra of `(P, rk)`. -/
noncomputable def posetKLIA [LocallyFiniteOrder P] {rk : P → ℕ} (hrk : StrictMono rk) :
    IncidenceAlgebra (Polynomial ℂ) P where
  toFun := posetKLFun hrk
  eq_zero_of_not_le' _ _ hab := by
    classical rw [posetKLFun, ite_eq_right (fun h ↦ hab h.le), ite_eq_right (fun h ↦ hab h.le)]

/-- On diagonal pairs `(a, a)`, `posetKLIA` equals `1`. -/
lemma posetKLIA_self [LocallyFiniteOrder P] {rk : P → ℕ} (hrk : StrictMono rk) (a : P) :
    posetKLIA hrk a a = 1 := by
  classical rw [posetKLIA, IncidenceAlgebra.coe_mk, posetKLFun, ite_eq_left rfl]

/-- Recursion formula for `posetKLIA` on strict intervals `a < b`. -/
lemma posetKLIA_of_lt [LocallyFiniteOrder P] {rk : P → ℕ} (hrk : StrictMono rk)
    {a b : P} (hlt : a < b) :
    posetKLIA hrk a b = negLowerHalf (rk b - rk a)
      (∑ x ∈ Finset.Ioc a b, posetCharPolyIA rk a x * posetKLIA hrk x b) := by
  classical
  rw [posetKLIA, IncidenceAlgebra.coe_mk, posetKLFun, ite_eq_right hlt.ne, ite_eq_left hlt]
  congr 1
  exact Finset.sum_attach (Finset.Ioc a b) fun x ↦
    posetCharPolyIA rk a x * posetKLFun hrk x b

private lemma posetKLIA_spec [LocallyFiniteOrder P] {rk : P → ℕ} (hrk : StrictMono rk) :
    ∀ (n : ℕ) {a b : P}, rk b - rk a ≤ n →
      (a < b → ∀ d, rk b - rk a ≤ 2 * d → (posetKLIA hrk a b).coeff d = 0) ∧
      (∀ d, rk b - rk a < d → (posetKLIA hrk a b).coeff d = 0) ∧
      (a ≤ b → iaRev rk (posetKLIA hrk) a b = (posetCharPolyIA rk * posetKLIA hrk) a b) := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hle; rcases eq_or_lt_of_le hle with rfl | hlt_n
    · by_cases habEq : a = b
      · subst habEq; refine ⟨fun h ↦ absurd h (lt_irrefl _), fun d hd ↦ ?_, fun _ ↦ ?_⟩
        · rw [posetKLIA_self, Polynomial.coeff_one, ite_eq_right (by omega)]
        · simp [iaRev_apply, posetKLIA_self, posetCharPolyIA_self]
      · by_cases hlt : a < b
        · let H := ∑ x ∈ Finset.Ioc a b, posetCharPolyIA rk a x * posetKLIA hrk x b
          have hP_eq : posetKLIA hrk a b = negLowerHalf (rk b - rk a) H := posetKLIA_of_lt hrk hlt
          have hHdeg : ∀ d, rk b - rk a < d → H.coeff d = 0 := fun d hd ↦ by
            rw [Polynomial.finsetSum_coeff]; refine Finset.sum_eq_zero fun x hx ↦ ?_
            obtain ⟨hax, hxb⟩ := Finset.mem_Ioc.mp hx; have := hrk hax; have := hrk.monotone hxb
            rw [Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun y hy ↦ ?_
            rw [Finset.mem_antidiagonal] at hy; rcases lt_or_ge (rk x - rk a) y.1 with hy1 | hy1
            · rw [coeff_posetCharPolyIA_eq_zero_of_gt hrk.monotone hy1, zero_mul]
            · rw [(ih (rk b - rk x) (by omega) le_rfl).2.1 y.2 (by omega), mul_zero]
          have hanti : polyRev (rk b - rk a) H = -H := by
            have h1 : polyRev (rk b - rk a) H = ∑ x ∈ Finset.Ioc a b, ∑ y ∈ Finset.Icc x b,
                (iaRev rk (posetCharPolyIA rk) a x * posetCharPolyIA rk x y) *
                  posetKLIA hrk y b := by
              rw [polyRev_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
              obtain ⟨hax, hxb⟩ := Finset.mem_Ioc.mp hx; have := hrk hax; have := hrk.monotone hxb
              rw [show rk b - rk a = (rk x - rk a) + (rk b - rk x) by omega,
                polyRev_mul (fun _ ↦ coeff_posetCharPolyIA_eq_zero_of_gt hrk.monotone)
                  fun d hd ↦ (ih (rk b - rk x) (by omega) le_rfl).2.1 d hd,
                ← iaRev_apply _ hax.le, ← iaRev_apply _ hxb,
                (ih (rk b - rk x) (by omega) le_rfl).2.2 hxb, IncidenceAlgebra.mul_apply,
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ ↦ (mul_assoc _ _ _).symm
            let F x y := (iaRev rk (posetCharPolyIA rk) a x * posetCharPolyIA rk x y) *
              posetKLIA hrk y b
            have hswap : (∑ x ∈ Finset.Ioc a b, ∑ y ∈ Finset.Icc x b, F x y) =
                ∑ y ∈ Finset.Ioc a b, ∑ x ∈ Finset.Ioc a y, F x y := by
              have hL x (hx : x ∈ Finset.Ioc a b) : (∑ y ∈ Finset.Icc x b, F x y) =
                  ∑ y ∈ Finset.Ioc a b, if x ≤ y then F x y else 0 := by
                rw [← Finset.sum_filter]; congr 1; ext y; simp only [Finset.mem_filter,
                  Finset.mem_Ioc, Finset.mem_Icc]
                exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨(Finset.mem_Ioc.mp hx).1.trans_le h1, h2⟩, h1⟩,
                  fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
              have hR y (hy : y ∈ Finset.Ioc a b) :
                  (∑ x ∈ Finset.Ioc a y, F x y) =
                  ∑ x ∈ Finset.Ioc a b, if x ≤ y then F x y else 0 := by
                rw [← Finset.sum_filter]; congr 1; ext x
                simp only [Finset.mem_filter, Finset.mem_Ioc]
                exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (Finset.mem_Ioc.mp hy).2⟩, h2⟩,
                  fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
              rw [Finset.sum_congr rfl hL, Finset.sum_comm, Finset.sum_congr rfl hR]
            rw [h1, hswap, show -H = ∑ y ∈ Finset.Ioc a b, -posetCharPolyIA rk a y *
                posetKLIA hrk y b from by
              dsimp only [H]; rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring]
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            obtain ⟨hay, _⟩ := Finset.mem_Ioc.mp hy; rw [← Finset.sum_mul]; congr 1
            have hmul := congrFun (DFunLike.congr_fun (iaRev_posetCharPolyIA_mul hrk.monotone) a) y
            rw [IncidenceAlgebra.one_apply, ite_eq_right hay.ne, IncidenceAlgebra.mul_apply,
              ← Finset.insert_erase (Finset.left_mem_Icc.mpr hay.le),
              Finset.sum_insert (Finset.notMem_erase _ _), Icc_erase_left, iaRev_apply _ le_rfl,
              Nat.sub_self, posetCharPolyIA_self, polyRev_one_zero, one_mul,
              add_eq_zero_iff_eq_neg] at hmul
            exact eq_neg_of_add_eq_zero_right (add_eq_zero_iff_eq_neg.mpr hmul)
          refine ⟨fun _ d hd ↦ by rw [hP_eq, coeff_negLowerHalf, ite_eq_right (by omega)],
            fun d hd ↦ by rw [hP_eq, coeff_negLowerHalf, ite_eq_right (by omega)], fun hab ↦ ?_⟩
          rw [iaRev_apply _ hab, hP_eq, polyRev_negLowerHalf_of_anti hanti hHdeg, ← hP_eq,
            IncidenceAlgebra.mul_apply, ← Finset.insert_erase (Finset.left_mem_Icc.mpr hab),
            Finset.sum_insert (Finset.notMem_erase _ _), Icc_erase_left, posetCharPolyIA_self,
            one_mul, add_comm]
        · have hnot : ¬ a ≤ b := fun hab ↦ hlt (lt_of_le_of_ne hab habEq)
          refine ⟨fun h ↦ absurd h hlt, fun _ _ ↦ by
            simp [IncidenceAlgebra.apply_eq_zero_of_not_le hnot], fun h ↦ absurd h hnot⟩
    · exact ih (rk b - rk a) hlt_n le_rfl

/-- Degree bound for `posetKLIA` on strict intervals `a < b`. -/
lemma coeff_posetKLIA_eq_zero_of_le [LocallyFiniteOrder P] {rk : P → ℕ}
    (hrk : StrictMono rk) {a b : P} (hab : a < b) {d : ℕ} (hd : rk b - rk a ≤ 2 * d) :
    (posetKLIA hrk a b).coeff d = 0 := (posetKLIA_spec hrk _ le_rfl).1 hab d hd

/-- Upper degree bound for `posetKLIA`. -/
lemma coeff_posetKLIA_eq_zero_of_gt [LocallyFiniteOrder P] {rk : P → ℕ}
    (hrk : StrictMono rk) {a b : P} {d : ℕ} (hd : rk b - rk a < d) :
    (posetKLIA hrk a b).coeff d = 0 := (posetKLIA_spec hrk _ le_rfl).2.1 d hd

/-- KLS involution equation `iaRev rk (posetKLIA hrk) = posetCharPolyIA rk * posetKLIA hrk`. -/
lemma iaRev_posetKLIA [LocallyFiniteOrder P] {rk : P → ℕ} (hrk : StrictMono rk) :
    iaRev rk (posetKLIA hrk) = posetCharPolyIA rk * posetKLIA hrk :=
  IncidenceAlgebra.ext fun _ _ hab ↦ (posetKLIA_spec hrk _ le_rfl).2.2 hab

/-- Constant term of `posetKLIA hrk a b` is `1` for `a ≤ b`. -/
lemma coeff_posetKLIA_zero [LocallyFiniteOrder P] {rk : P → ℕ} (hrk : StrictMono rk)
    {a b : P} (hab : a ≤ b) : (posetKLIA hrk a b).coeff 0 = 1 := by
  classical
  have hrev := congrArg (·.coeff (rk b - rk a))
    (congrFun (DFunLike.congr_fun (iaRev_posetKLIA hrk) a) b)
  rw [iaRev_apply _ hab, coeff_polyRev, ite_eq_left le_rfl, Nat.sub_self,
    IncidenceAlgebra.mul_apply, Polynomial.finsetSum_coeff,
    ← Finset.insert_erase (Finset.right_mem_Icc.mpr hab),
    Finset.sum_insert (Finset.notMem_erase _ _), Icc_erase_right, posetKLIA_self, mul_one,
    coeff_posetCharPolyIA_top hrk hab] at hrev
  rw [hrev, Finset.sum_eq_zero fun x hx ↦ ?_, add_zero]
  obtain ⟨hax, hxb⟩ := Finset.mem_Ico.mp hx; have := hrk.monotone hax; have := hrk hxb
  rw [Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun y hy ↦ ?_
  rw [Finset.mem_antidiagonal] at hy; rcases lt_or_ge (rk x - rk a) y.1 with hy1 | hy1
  · rw [coeff_posetCharPolyIA_eq_zero_of_gt hrk.monotone hy1, zero_mul]
  · rw [coeff_posetKLIA_eq_zero_of_le hrk hxb (by omega), mul_zero]

/-- Palindromicity of `(zetaX rk * posetKLIA hrk) a b` of degree `rk b - rk a`. -/
lemma zetaX_mul_posetKLIA_palindromic [LocallyFiniteOrder P] {rk : P → ℕ}
    (hrk : StrictMono rk) {a b : P} (hab : a ≤ b) :
    IsPalindromicOfDeg (rk b - rk a) ((zetaX rk * posetKLIA hrk) a b) := by
  classical
  rw [isPalindromicOfDeg_iff_polyRev, ← iaRev_apply _ hab]
  have hzx : ∀ {x y d}, rk y - rk x < d → (zetaX rk x y).coeff d = 0 := fun {x y d} hd ↦ by
    by_cases hxy : x ≤ y
    · rw [zetaX_apply hxy, Polynomial.coeff_X_pow, ite_eq_right (by omega)]
    · simp [IncidenceAlgebra.apply_eq_zero_of_not_le hxy]
  have h := congrFun (DFunLike.congr_fun
    (iaRev_mul hrk.monotone hzx (coeff_posetKLIA_eq_zero_of_gt hrk)) a) b
  rwa [iaRev_zetaX, iaRev_posetKLIA hrk, posetCharPolyIA, ← mul_assoc, ← mul_assoc, zetaP_mul_muC,
    one_mul] at h

/-- Recursive underlying function for the left inverse of a unit-diagonal incidence algebra
element. -/
noncomputable def leftInvOfUnitFun [LocallyFiniteOrder P] {rk : P → ℕ} (hrk : StrictMono rk)
    (f : IncidenceAlgebra (Polynomial ℂ) P) (a b : P) : Polynomial ℂ :=
  let _ := Classical.decEq P
  let _ := Classical.decRel (· < · : P → P → Prop)
  if a = b then 1
  else if a < b then -∑ x ∈ (Finset.Ico a b).attach, leftInvOfUnitFun hrk f a x.1 * f x.1 b
  else 0
termination_by rk b - rk a
decreasing_by
  obtain ⟨hax, hxb⟩ := Finset.mem_Ico.mp x.2; have := hrk.monotone hax; have := hrk hxb; omega

/-- Left inverse in the incidence algebra of an element `f` with `∀ a, f a a = 1`. -/
noncomputable def leftInvOfUnitIA [LocallyFiniteOrder P] {rk : P → ℕ} (hrk : StrictMono rk)
    (f : IncidenceAlgebra (Polynomial ℂ) P) : IncidenceAlgebra (Polynomial ℂ) P where
  toFun := leftInvOfUnitFun hrk f
  eq_zero_of_not_le' _ _ hab := by
    classical rw [leftInvOfUnitFun, ite_eq_right (fun h ↦ hab h.le),
      ite_eq_right (fun h ↦ hab h.le)]

lemma leftInvOfUnitIA_mul [LocallyFiniteOrder P] [DecidableEq P] {rk : P → ℕ}
    (hrk : StrictMono rk) {f : IncidenceAlgebra (Polynomial ℂ) P} (hf : ∀ a, f a a = 1) :
    leftInvOfUnitIA hrk f * f = 1 := by
  classical
  refine IncidenceAlgebra.ext fun a b hab ↦ ?_; rw [IncidenceAlgebra.one_apply]
  by_cases hEq : a = b
  · subst hEq; rw [ite_eq_left rfl, IncidenceAlgebra.mul_apply, Finset.Icc_self,
      Finset.sum_singleton, hf, mul_one]; change leftInvOfUnitFun hrk f a a = 1
    rw [leftInvOfUnitFun, ite_eq_left rfl]
  · have hlt : a < b := lt_of_le_of_ne hab hEq
    rw [ite_eq_right hEq, IncidenceAlgebra.mul_apply,
      ← Finset.insert_erase (Finset.right_mem_Icc.mpr hab),
      Finset.sum_insert (Finset.notMem_erase _ _), Icc_erase_right, hf, mul_one,
      show leftInvOfUnitIA hrk f a b =
          -∑ x ∈ Finset.Ico a b, leftInvOfUnitIA hrk f a x * f x b from by
        change leftInvOfUnitFun hrk f a b =
          -∑ x ∈ Finset.Ico a b, leftInvOfUnitFun hrk f a x * f x b
        rw [leftInvOfUnitFun, ite_eq_right hEq, ite_eq_left hlt]
        congr 1; exact Finset.sum_attach (Finset.Ico a b)
          fun x ↦ leftInvOfUnitFun hrk f a x * f x b,
      neg_add_cancel]

/-- Two-sided inverse of `posetKLIA hrk` in the incidence algebra of `P`. -/
noncomputable def posetRightKLSIA [LocallyFiniteOrder P] {rk : P → ℕ}
    (hrk : StrictMono rk) : IncidenceAlgebra (Polynomial ℂ) P :=
  leftInvOfUnitIA hrk (posetKLIA hrk)

/-- On diagonal pairs `(a, a)`, `posetRightKLSIA` equals `1`. -/
lemma posetRightKLSIA_self [LocallyFiniteOrder P] {rk : P → ℕ} (hrk : StrictMono rk)
    (a : P) : posetRightKLSIA hrk a a = 1 := by
  classical
  change leftInvOfUnitFun hrk (posetKLIA hrk) a a = 1; rw [leftInvOfUnitFun, ite_eq_left rfl]

/-- Left inversion `posetRightKLSIA hrk * posetKLIA hrk = 1`. -/
lemma posetRightKLSIA_mul_posetKLIA [LocallyFiniteOrder P] [DecidableEq P] {rk : P → ℕ}
    (hrk : StrictMono rk) : posetRightKLSIA hrk * posetKLIA hrk = 1 :=
  leftInvOfUnitIA_mul hrk (posetKLIA_self hrk)

/-- Right inversion `posetKLIA hrk * posetRightKLSIA hrk = 1`. -/
lemma posetKLIA_mul_posetRightKLSIA [LocallyFiniteOrder P] [DecidableEq P] {rk : P → ℕ}
    (hrk : StrictMono rk) : posetKLIA hrk * posetRightKLSIA hrk = 1 := by
  have hL := leftInvOfUnitIA_mul hrk (posetRightKLSIA_self hrk)
  rwa [left_inv_eq_right_inv hL (posetRightKLSIA_mul_posetKLIA hrk)] at hL

/-- Degree bound for `posetRightKLSIA` on strict intervals `a < b`. -/
lemma coeff_posetRightKLSIA_eq_zero_of_le [LocallyFiniteOrder P] {rk : P → ℕ}
    (hrk : StrictMono rk) : ∀ (n : ℕ) {a b : P}, rk b - rk a ≤ n → a < b →
      ∀ d, rk b - rk a ≤ 2 * d → (posetRightKLSIA hrk a b).coeff d = 0 := by
  classical intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b _ hab d hd
    have hmul := congrFun (DFunLike.congr_fun (posetRightKLSIA_mul_posetKLIA hrk) a) b
    rw [IncidenceAlgebra.one_apply, ite_eq_right hab.ne, IncidenceAlgebra.mul_apply,
      ← Finset.insert_erase (Finset.right_mem_Icc.mpr hab.le),
      Finset.sum_insert (Finset.notMem_erase _ _), Icc_erase_right, posetKLIA_self, mul_one,
      add_eq_zero_iff_eq_neg] at hmul
    rw [hmul, Polynomial.coeff_neg, Polynomial.finsetSum_coeff, neg_eq_zero]
    refine Finset.sum_eq_zero fun x hx ↦ ?_; obtain ⟨hax, hxb⟩ := Finset.mem_Ico.mp hx
    rcases eq_or_lt_of_le hax with rfl | hax'
    · rw [posetRightKLSIA_self, one_mul, coeff_posetKLIA_eq_zero_of_le hrk hab hd]
    · have := hrk hax'; have := hrk hxb; rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun y hy ↦ ?_; rw [Finset.mem_antidiagonal] at hy
      by_cases h1 : rk x - rk a ≤ 2 * y.1
      · rw [ih (rk x - rk a) (by omega) le_rfl hax' y.1 h1, zero_mul]
      · rw [coeff_posetKLIA_eq_zero_of_le hrk hxb (by omega), mul_zero]

section PosetKLSMap
variable {Q : Type*} [PartialOrder Q] [LocallyFiniteOrder Q] [LocallyFiniteOrder P]

private lemma sum_Icc_orderEmb {β : Type*} [AddCommMonoid β] (e : P ↪o Q)
    (he : ∀ ⦃x z : P⦄ ⦃y : Q⦄, e x ≤ y → y ≤ e z → ∃ u : P, e u = y)
    {a b : P} {f : P → β} {g : Q → β} (hfg : ∀ z ∈ Finset.Icc a b, f z = g (e z)) :
    ∑ z ∈ Finset.Icc a b, f z = ∑ y ∈ Finset.Icc (e a) (e b), g y :=
  Finset.sum_bij (fun z _ ↦ e z)
    (fun _ hz ↦ Finset.mem_Icc.mpr ⟨e.map_rel_iff.mpr (Finset.mem_Icc.mp hz).1,
      e.map_rel_iff.mpr (Finset.mem_Icc.mp hz).2⟩) (fun _ _ _ _ h ↦ e.injective h)
    (fun _ hy ↦ let ⟨hxw, hwy⟩ := Finset.mem_Icc.mp hy; let ⟨u, hu⟩ := he hxw hwy
      ⟨u, Finset.mem_Icc.mpr ⟨e.map_rel_iff.mp (hu ▸ hxw), e.map_rel_iff.mp (hu ▸ hwy)⟩, hu⟩) hfg

/-- Convex order embeddings preserve the incidence-algebra Möbius function. -/
lemma mu_orderEmb_convex [DecidableEq P] [DecidableEq Q] (e : P ↪o Q)
    (he : ∀ ⦃x z : P⦄ ⦃y : Q⦄, e x ≤ y → y ≤ e z → ∃ w : P, e w = y) (a b : P) :
    IncidenceAlgebra.mu ℂ (e a) (e b) = IncidenceAlgebra.mu ℂ a b := by
  classical induction hn : (Finset.Icc a b).card using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    rcases eq_or_ne a b with rfl | hab
    · simp
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (fun h ↦ hab (e.injective h)),
        IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hab]; congr 1; symm
      refine Finset.sum_bij (fun z _ ↦ e z)
        (fun _ hz ↦ Finset.mem_Ico.mpr ⟨e.map_rel_iff.mpr (Finset.mem_Ico.mp hz).1,
          e.lt_iff_lt.mpr (Finset.mem_Ico.mp hz).2⟩) (fun _ _ _ _ h ↦ e.injective h)
        (fun y hy ↦ let ⟨hay, hyb⟩ := Finset.mem_Ico.mp hy; let ⟨w, hw⟩ := he hay hyb.le
          ⟨w, Finset.mem_Ico.mpr ⟨e.map_rel_iff.mp (hw ▸ hay), e.lt_iff_lt.mp (hw ▸ hyb)⟩, hw⟩)
        fun z hz ↦ (ih _ (hn ▸ Finset.card_lt_card (Finset.Icc_ssubset_Icc_right
          ((Finset.mem_Ico.mp hz).1.trans (Finset.mem_Ico.mp hz).2.le) le_rfl
          (Finset.mem_Ico.mp hz).2)) z rfl).symm

/-- Convex rank-difference-preserving order embeddings preserve `posetCharPolyIA`. -/
lemma posetCharPolyIA_orderEmb_convex (e : P ↪o Q)
    (he : ∀ ⦃x z : P⦄ ⦃y : Q⦄, e x ≤ y → y ≤ e z → ∃ w : P, e w = y) {rkP : P → ℕ} {rkQ : Q → ℕ}
    (hrk : ∀ {x y : P}, x ≤ y → rkQ (e y) - rkQ (e x) = rkP y - rkP x) (a b : P) :
    posetCharPolyIA rkQ (e a) (e b) = posetCharPolyIA rkP a b := by
  let := Classical.decEq P; let := Classical.decEq Q
  rw [posetCharPolyIA_apply, posetCharPolyIA_apply]
  exact (sum_Icc_orderEmb e he fun z hz ↦ by
    rw [mu_orderEmb_convex e he, hrk (Finset.mem_Icc.mp hz).2]).symm

/-- Convex rank-difference-preserving order embeddings preserve `posetKLIA`. -/
lemma posetKLIA_orderEmb_convex (e : P ↪o Q)
    (he : ∀ ⦃x z : P⦄ ⦃y : Q⦄, e x ≤ y → y ≤ e z → ∃ w : P, e w = y)
    {rkP : P → ℕ} {rkQ : Q → ℕ} (hrkP : StrictMono rkP) (hrkQ : StrictMono rkQ)
    (hrk : ∀ {x y : P}, x ≤ y → rkQ (e y) - rkQ (e x) = rkP y - rkP x) :
    ∀ (n : ℕ) {a b : P}, rkP b - rkP a ≤ n → posetKLIA hrkQ (e a) (e b) = posetKLIA hrkP a b := by
  classical intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b _; by_cases hab : a = b
    · subst hab; simp [posetKLIA_self]
    · by_cases hlt : a < b
      · rw [posetKLIA_of_lt hrkQ (e.lt_iff_lt.mpr hlt), posetKLIA_of_lt hrkP hlt, hrk hlt.le]
        congr 1; symm; refine Finset.sum_bij (fun z _ ↦ e z)
          (fun _ hz ↦ Finset.mem_Ioc.mpr ⟨e.lt_iff_lt.mpr (Finset.mem_Ioc.mp hz).1,
            e.map_rel_iff.mpr (Finset.mem_Ioc.mp hz).2⟩) (fun _ _ _ _ h ↦ e.injective h)
          (fun y hy ↦ let ⟨hay, hyb⟩ := Finset.mem_Ioc.mp hy; let ⟨w, hw⟩ := he hay.le hyb
            ⟨w, Finset.mem_Ioc.mpr ⟨e.lt_iff_lt.mp (hw ▸ hay), e.map_rel_iff.mp (hw ▸ hyb)⟩, hw⟩)
          fun z hz ↦ by
            obtain ⟨haz, hzb⟩ := Finset.mem_Ioc.mp hz; have := hrkP haz; have := hrkP.monotone hzb
            rw [posetCharPolyIA_orderEmb_convex e he hrk a z, ih (rkP b - rkP z) (by omega) le_rfl]
      · have hnot : ¬ a ≤ b := fun h ↦ hlt (lt_of_le_of_ne h hab)
        simp [IncidenceAlgebra.apply_eq_zero_of_not_le hnot,
          IncidenceAlgebra.apply_eq_zero_of_not_le (fun h ↦ hnot (e.map_rel_iff.mp h))]

/-- Convex rank-difference-preserving order embeddings preserve `posetRightKLSIA`. -/
lemma posetRightKLSIA_orderEmb_convex (e : P ↪o Q)
    (he : ∀ ⦃x z : P⦄ ⦃y : Q⦄, e x ≤ y → y ≤ e z → ∃ w : P, e w = y)
    {rkP : P → ℕ} {rkQ : Q → ℕ} (hrkP : StrictMono rkP) (hrkQ : StrictMono rkQ)
    (hrk : ∀ {x y : P}, x ≤ y → rkQ (e y) - rkQ (e x) = rkP y - rkP x) (a b : P) :
    posetRightKLSIA hrkQ (e a) (e b) = posetRightKLSIA hrkP a b := by
  classical
  let R' : IncidenceAlgebra (Polynomial ℂ) P :=
    ⟨fun x y ↦ posetRightKLSIA hrkQ (e x) (e y), fun _ _ hxy ↦
      IncidenceAlgebra.apply_eq_zero_of_not_le (f := posetRightKLSIA hrkQ)
        (fun h ↦ hxy (e.map_rel_iff.mp h))⟩
  have hmul : R' * posetKLIA hrkP = 1 := IncidenceAlgebra.ext fun x y _ ↦ by
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply,
      sum_Icc_orderEmb e he
        (g := fun w ↦ posetRightKLSIA hrkQ (e x) w * posetKLIA hrkQ w (e y)) fun z _ ↦ by
          change posetRightKLSIA hrkQ (e x) (e z) * posetKLIA hrkP z y = _
          rw [← posetKLIA_orderEmb_convex e he hrkP hrkQ hrk _ le_rfl],
      ← IncidenceAlgebra.mul_apply, posetRightKLSIA_mul_posetKLIA hrkQ,
      IncidenceAlgebra.one_apply, e.injective.eq_iff]
  exact congrFun (DFunLike.congr_fun (left_inv_eq_right_inv hmul
    (posetKLIA_mul_posetRightKLSIA hrkP)) a) b
end PosetKLSMap
end IncidenceEngine
end PosetKLS

end PaperLib
