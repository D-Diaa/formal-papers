/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.Combinatorics.Enumerative.ChainProductUnimodality
public import PaperLib.RingTheory.GradedAlgebra.GradedKTModule
public import PaperLib.RingTheory.GradedAlgebra.StrongLefschetz
public import PaperLib.RingTheory.GradedAlgebra.WeakLefschetz
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.LinearMap.EqOn
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Poincaré Self-Duality, WLP Jordan-Type Criterion, and Strong-Lefschetz Centering

Poincaré self-duality of Artinian monomial complete intersections, the graded Han–Monsky Jordan-type
criterion for the weak Lefschetz property, unconditional strong-Lefschetz centering, and an explicit
characteristic-`3` non-centered Jordan summand. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.GradedAlgebra.monomialCIPairing`: nondegenerate Poincaré duality pairing on
  `k[X₀, ..., X_{n-1}] / (X₀^{c₀}, ..., X_{n-1}^{c_{n-1}})`.

## Main results

* `PaperLib.GradedAlgebra.monomialCIPairing_comm`,
  `PaperLib.GradedAlgebra.monomialCIPairing_mul_left`,
  `PaperLib.GradedAlgebra.monomialCIPairing_eq_zero_of_ne`,
  `PaperLib.GradedAlgebra.monomialCIPairing_nondegenerate_piece`: symmetry, self-adjointness,
  orthogonality of non-complementary degrees, and piece-level nondegeneracy of `monomialCIPairing`.
* `PaperLib.GradedAlgebra.monomialCI_finrank_quotientPiece`,
  `PaperLib.GradedAlgebra.monomialCI_finrank_symm`,
  `PaperLib.GradedAlgebra.monomialCI_finrank_eq_zero_of_gt`,
  `PaperLib.GradedAlgebra.monomialCI_finrank_mono`,
  `PaperLib.GradedAlgebra.monomialCI_surjective_mul_iff_injective_dual`: Hilbert function via
  `Polynomial.chainPoly`, palindromic symmetry, unimodality, and surjectivity–injectivity duality.
* `PaperLib.GradedAlgebra.monomialCI_isWeakLefschetzElement_sum_X_iff`,
  `PaperLib.GradedAlgebra.not_isWeakLefschetzElement_monomialCI_iff_jordanDegreeType`,
  `PaperLib.GradedAlgebra.not_hasWeakLefschetz_monomialCI_iff_jordanDegreeType`,
  `PaperLib.GradedAlgebra.not_hasWeakLefschetz_monomialCI_iff_jordanDegreeType_int`:
  graded Han–Monsky Jordan-type characterization of the weak Lefschetz property.
* `PaperLib.GradedAlgebra.IsStrongLefschetzElement.mem_jordanDegreeType_centering`,
  `PaperLib.GradedAlgebra.monomialCI_finOne_jordanDegreeType`,
  `PaperLib.GradedAlgebra.monomialCI_finOne_centering`,
  `PaperLib.GradedAlgebra.mem_jordanDegreeType_monomialCI_zmodThree_twoVars_three`:
  unconditional strong-Lefschetz centering, `n = 1` centering, and characteristic-`3` non-centering.

## References

* C. Han and P. Monsky, *Some surprising Hilbert-Kunz functions*, Math. Z. **214** (1993),
  119–135, `doi:10.1007/bf02572395`.
* D. Cook II, *The Lefschetz properties of monomial complete intersections in positive
  characteristic*, J. Algebra **369** (2012), 42–58, `doi:10.1016/j.jalgebra.2012.07.015`.
* T. Harima, T. Maeno, H. Morita, Y. Numata, A. Wachi, and J. Watanabe, *The Lefschetz
  Properties*, Lecture Notes in Mathematics 2080, Springer, Berlin, 2013,
  `doi:10.1007/978-3-642-38206-2`.
* A. Kyomuhangi, E. Marangone, C. Raicu, and E. Reed, *Cohomology on the incidence correspondence
  and related questions*, `arXiv:2411.13450` (2024).

## Tags

monomial complete intersection, Poincaré duality, weak Lefschetz property,
strong Lefschetz property, Jordan degree type, centering
-/

public section

open Module Submodule Finset
open GradedAlgebra

namespace PaperLib.GradedAlgebra

universe u

/-! ### Part 1: Self-Duality and WLP Characterization -/

section PoincareDualityAndWLP

private noncomputable def socExp {n : ℕ} (c : Fin n → ℕ) : Fin n →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single i (c i - 1)

private theorem socExp_apply {n : ℕ} (c : Fin n → ℕ) (i : Fin n) : socExp c i = c i - 1 := by
  simp only [socExp, Finset.sum_apply', Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i))

private theorem socExp_degree {n : ℕ} (c : Fin n → ℕ) :
    (socExp c).degree = ∑ i : Fin n, (c i - 1) := by
  rw [Finsupp.degree_eq_sum]; exact Finset.sum_congr rfl fun i _ ↦ socExp_apply c i

/-- Nondegenerate Poincaré duality pairing on
`k[X₀, ..., X_{n-1}] / (X₀^{c₀}, ..., X_{n-1}^{c_{n-1}})` induced by the coefficient of
`∏ᵢ Xᵢ^{cᵢ - 1}` in `f * g`. -/
noncomputable def monomialCIPairing (k : Type u) [Field k] {n : ℕ} (c : Fin n → ℕ)
    (hc : ∀ i, 1 ≤ c i) :
    (MvPolynomial (Fin n) k ⧸ GradedKTModule.monomialCIIdeal k c) →ₗ[k]
      (MvPolynomial (Fin n) k ⧸ GradedKTModule.monomialCIIdeal k c) →ₗ[k] k :=
  let I := GradedKTModule.monomialCIIdeal k c
  let soc : (MvPolynomial (Fin n) k ⧸ I) →ₗ[k] k :=
    Submodule.liftQ (I.restrictScalars k) (MvPolynomial.lcoeff k (socExp c)) fun f hf ↦ by
      rw [LinearMap.mem_ker, MvPolynomial.lcoeff_apply]; by_contra hnz
      obtain ⟨i, hi⟩ := (GradedKTModule.monomial_one_mem_monomialCIIdeal_iff c (socExp c)).mp
        ((GradedKTModule.isMonomialIdeal_monomialCIIdeal k c).mem_iff.mp hf (socExp c)
          (MvPolynomial.mem_support_iff.mpr hnz))
      rw [socExp_apply] at hi; have := hc i; omega
  LinearMap.mk₂ k (fun x y ↦ soc (x * y))
    (fun _ _ _ ↦ by rw [add_mul, map_add])
    (fun _ _ _ ↦ by rw [smul_mul_assoc, map_smul, smul_eq_mul])
    (fun _ _ _ ↦ by rw [mul_add, map_add])
    (fun _ _ _ ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul])

/-- Explicit formula for `monomialCIPairing` on quotient representatives. -/
@[simp] theorem monomialCIPairing_apply {k : Type u} [Field k] {n : ℕ} (c : Fin n → ℕ)
    (hc : ∀ i, 1 ≤ c i) (f g : MvPolynomial (Fin n) k) :
    monomialCIPairing k c hc (Ideal.Quotient.mk (GradedKTModule.monomialCIIdeal k c) f)
      (Ideal.Quotient.mk (GradedKTModule.monomialCIIdeal k c) g) =
        (f * g).coeff (∑ i : Fin n, Finsupp.single i (c i - 1)) := by rfl

/-- Symmetry of `monomialCIPairing`. -/
theorem monomialCIPairing_comm {k : Type u} [Field k] {n : ℕ} (c : Fin n → ℕ)
    (hc : ∀ i, 1 ≤ c i) (x y : MvPolynomial (Fin n) k ⧸ GradedKTModule.monomialCIIdeal k c) :
    monomialCIPairing k c hc x y = monomialCIPairing k c hc y x := by
  obtain ⟨fx, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨fy, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [monomialCIPairing_apply, monomialCIPairing_apply, mul_comm]

/-- Multiplication by any `z` is self-adjoint with respect to `monomialCIPairing`. -/
theorem monomialCIPairing_mul_left {k : Type u} [Field k] {n : ℕ} (c : Fin n → ℕ)
    (hc : ∀ i, 1 ≤ c i) (z x y : MvPolynomial (Fin n) k ⧸ GradedKTModule.monomialCIIdeal k c) :
    monomialCIPairing k c hc (z * x) y = monomialCIPairing k c hc x (z * y) := by
  obtain ⟨fz, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨fx, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨fy, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_mul, monomialCIPairing_apply, monomialCIPairing_apply, mul_left_comm,
    mul_assoc]

/-- Homogeneous pieces of non-complementary degrees are orthogonal under `monomialCIPairing`. -/
theorem monomialCIPairing_eq_zero_of_ne {k : Type u} [Field k] {n : ℕ} (c : Fin n → ℕ)
    (hc : ∀ i, 1 ≤ c i) {a b : ℕ} (hab : a + b ≠ ∑ i : Fin n, (c i - 1))
    {x y : MvPolynomial (Fin n) k ⧸ GradedKTModule.monomialCIIdeal k c}
    (hx : x ∈ TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c) a)
    (hy : y ∈ TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c) b) :
    monomialCIPairing k c hc x y = 0 := by
  let I := GradedKTModule.monomialCIIdeal k c
  obtain ⟨fx, hfx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ I).mp hx
  obtain ⟨fy, hfy, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ I).mp hy
  rw [monomialCIPairing_apply]
  have hhom : (fx * fy).IsHomogeneous (a + b) :=
    ((MvPolynomial.mem_homogeneousSubmodule a fx).mp hfx).mul
      ((MvPolynomial.mem_homogeneousSubmodule b fy).mp hfy)
  by_contra hnz
  have hdeg : (socExp c).degree = a + b := by
    rw [Finsupp.degree_eq_weight_one]
    exact hhom (show (fx * fy).coeff (socExp c) ≠ 0 from hnz)
  exact hab (hdeg.symm.trans (socExp_degree c))

/-- Nondegeneracy of `monomialCIPairing` between complementary homogeneous pieces `𝒜 m` and
`𝒜 (σ - m)` for `m ≤ σ`. -/
theorem monomialCIPairing_nondegenerate_piece {k : Type u} [Field k] {n : ℕ} (c : Fin n → ℕ)
    (hc : ∀ i, 1 ≤ c i) {m : ℕ} (hm : m ≤ ∑ i : Fin n, (c i - 1))
    {x : MvPolynomial (Fin n) k ⧸ GradedKTModule.monomialCIIdeal k c}
    (hx : x ∈ TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c) m)
    (horth : ∀ y ∈ TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c)
        (∑ i : Fin n, (c i - 1) - m),
      monomialCIPairing k c hc x y = 0) : x = 0 := by
  let I := GradedKTModule.monomialCIIdeal k c
  obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ I).mp hx
  rw [Ideal.Quotient.eq_zero_iff_mem, (GradedKTModule.isMonomialIdeal_monomialCIIdeal k c).mem_iff]
  intro α hα; by_contra hnot
  have hlt : ∀ i : Fin n, α i < c i := by
    by_contra! hex; exact hnot ((GradedKTModule.monomial_one_mem_monomialCIIdeal_iff c α).mpr hex)
  have hle : α ≤ socExp c := fun i ↦ by rw [socExp_apply]; have := hc i; have := hlt i; omega
  have hdegα : α.degree = m := by
    rw [Finsupp.degree_eq_weight_one]
    exact ((MvPolynomial.mem_homogeneousSubmodule m f).mp hf) (MvPolynomial.mem_support_iff.mp hα)
  have hdegβ : (socExp c - α).degree = ∑ i : Fin n, (c i - 1) - m := by
    have hsum := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
    rw [map_add, socExp_degree, hdegα] at hsum; omega
  have hy_mem : Ideal.Quotient.mk I (MvPolynomial.monomial (socExp c - α) (1 : k)) ∈
      TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin n) k) I
        (∑ i : Fin n, (c i - 1) - m) :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.isHomogeneous_monomial (1 : k) hdegβ))
  have h0 := horth _ hy_mem; rw [monomialCIPairing_apply] at h0
  change (f * MvPolynomial.monomial (socExp c - α) (1 : k)).coeff (socExp c) = 0 at h0
  rw [MvPolynomial.coeff_mul_monomial', ite_eq_left_iff.mpr (fun h ↦ absurd tsub_le_self h),
    mul_one, tsub_tsub_cancel_of_le hle] at h0
  exact (MvPolynomial.mem_support_iff.mp hα) h0

private theorem card_boundedAntidiag_eq_coeff {n : ℕ} (c : Fin n → ℕ)
    (s : Finset (Fin n)) (j : ℕ) :
    ((s.finsuppAntidiag j).filter (fun α : Fin n →₀ ℕ ↦ ∀ i, α i ≤ c i - 1)).card =
      (∏ i ∈ s, Polynomial.chainPoly ℕ (c i - 1)).coeff j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    have hfilt : (∅ : Finset (Fin n)).finsuppAntidiag j = if j = 0 then {0} else ∅ := by
      ext α; rw [Finset.mem_finsuppAntidiag]; by_cases hj : j = 0 <;> simp [hj, eq_comm]
    by_cases hj : j = 0
    · subst hj; rw [hfilt]; simp [Finset.filter_singleton]
    · simp [hfilt, hj, Polynomial.coeff_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_comm, Polynomial.coeff_mul_chainPoly]
    let F : Finset (Fin n) → ℕ → Finset (Fin n →₀ ℕ) := fun t m ↦
      (t.finsuppAntidiag m).filter (fun α : Fin n →₀ ℕ ↦ ∀ i, α i ≤ c i - 1)
    have hbij : (F (insert a s) j).card =
        ∑ r ∈ Finset.Icc (j - (c a - 1)) j, (F s r).card := by
      rw [← Finset.card_sigma]; symm
      refine Finset.card_bij (fun p _ ↦ p.2 + Finsupp.single a (j - p.1)) ?_ ?_ ?_
      · rintro ⟨r, α⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
          Finset.mem_finsuppAntidiag, F] at hp ⊢
        rcases hp with ⟨⟨hr1, hr2⟩, ⟨hsum, hsupp⟩, hle⟩
        have hαa : α a = 0 := Finsupp.notMem_support_iff.mp fun h ↦ ha (hsupp h)
        refine ⟨⟨?_, fun i hi ↦ ?_⟩, fun i ↦ ?_⟩
        · rw [Finset.sum_insert ha, Finset.sum_congr rfl fun i hi ↦ by
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hi ha),
                add_zero]]
          rw [Finsupp.add_apply, hαa, Finsupp.single_eq_same, zero_add, hsum]; omega
        · rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi' | hi'
          · exact Finset.mem_insert_of_mem (hsupp hi')
          · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hi')]
            exact Finset.mem_insert_self _ _
        · by_cases hia : i = a
          · subst hia; simp [hαa]; omega
          · simp [hia, hle i]
      · rintro ⟨r₁, α₁⟩ h₁ ⟨r₂, α₂⟩ h₂ heq
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
          Finset.mem_finsuppAntidiag, F] at h₁ h₂
        have ha₁ : α₁ a = 0 := Finsupp.notMem_support_iff.mp fun h ↦ ha (h₁.2.1.2 h)
        have ha₂ : α₂ a = 0 := Finsupp.notMem_support_iff.mp fun h ↦ ha (h₂.2.1.2 h)
        have hval := congrArg (fun f : Fin n →₀ ℕ ↦ f a) heq
        simp only [Finsupp.add_apply, ha₁, ha₂, zero_add, Finsupp.single_eq_same] at hval
        have hr : r₁ = r₂ := by omega
        subst hr; exact Sigma.ext rfl (heq_of_eq (add_right_cancel heq))
      · intro β hβ
        simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag, F] at hβ
        rcases hβ with ⟨⟨hsum, hsupp⟩, hle⟩
        have hsum' : β a + s.sum β = j := by rwa [← Finset.sum_insert ha]
        refine ⟨⟨s.sum β, β.erase a⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
            Finset.mem_finsuppAntidiag, F]
          refine ⟨⟨by have := hle a; omega, by omega⟩, ⟨⟨Finset.sum_congr rfl fun i hi ↦
              Finsupp.erase_ne (ne_of_mem_of_not_mem hi ha), fun i hi ↦ ?_⟩, fun i ↦ ?_⟩⟩
          · rw [Finsupp.mem_support_iff] at hi
            by_cases hia : i = a
            · subst hia; simp at hi
            · exact (Finset.mem_insert.mp (hsupp (Finsupp.mem_support_iff.mpr fun h0 ↦
                hi (by rw [Finsupp.erase_ne hia, h0])))).resolve_left hia
          · rw [Finsupp.erase_apply]; split_ifs
            · exact Nat.zero_le _
            · exact hle i
        · ext i; by_cases hia : i = a <;> simp [hia]; omega
    rw [hbij]; exact Finset.sum_congr rfl fun r _ ↦ ih r

/-- Hilbert function of a monomial complete intersection `k[X₀, ..., X_{n-1}] / (Xᵢ^{cᵢ})` via
`Polynomial.chainPoly`. -/
theorem monomialCI_finrank_quotientPiece {k : Type u} [Field k] {n : ℕ} (c : Fin n → ℕ)
    (hc : ∀ i, 1 ≤ c i) (j : ℕ) :
    Module.finrank k (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c) j) =
      (∏ i : Fin n, Polynomial.chainPoly ℕ (c i - 1)).coeff j := by
  rw [MvPolynomial.finrank_quotientPiece_monomialIdeal
    (GradedKTModule.isMonomialIdeal_monomialCIIdeal k c),
    ← card_boundedAntidiag_eq_coeff c Finset.univ j]
  congr 1; ext α
  simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true,
    MvPolynomial.mem_monomialBasisExponents_iff, Finsupp.degree_eq_sum,
    GradedKTModule.monomial_one_mem_monomialCIIdeal_iff]
  push Not; exact and_congr_right fun _ ↦ forall_congr' fun i ↦ by have := hc i; omega

/-- Hilbert symmetry of a monomial complete intersection about `σ = ∑ i, (c i - 1)`. -/
theorem monomialCI_finrank_symm {k : Type u} [Field k] {n : ℕ} (c : Fin n → ℕ)
    (hc : ∀ i, 1 ≤ c i) {j : ℕ} (hj : j ≤ ∑ i : Fin n, (c i - 1)) :
    Module.finrank k (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c) j) =
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c)
          (∑ i : Fin n, (c i - 1) - j)) := by
  rw [monomialCI_finrank_quotientPiece c hc, monomialCI_finrank_quotientPiece c hc]
  exact Polynomial.coeff_prod_chainPoly_symm hj

/-- Vanishing of graded pieces above the socle degree `σ = ∑ i, (c i - 1)`. -/
theorem monomialCI_finrank_eq_zero_of_gt {k : Type u} [Field k] {n : ℕ} (c : Fin n → ℕ)
    (hc : ∀ i, 1 ≤ c i) {j : ℕ} (hj : ∑ i : Fin n, (c i - 1) < j) :
    Module.finrank k (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c) j) =
      0 := by
  rw [monomialCI_finrank_quotientPiece c hc]
  exact Polynomial.coeff_prod_chainPoly_eq_zero_of_lt hj

/-- Hilbert unimodality up to half the socle degree: `dim 𝒜_m ≤ dim 𝒜_{m+1}` when
`2 * m + 1 ≤ σ`. -/
theorem monomialCI_finrank_mono {k : Type u} [Field k] {n : ℕ} (c : Fin n → ℕ)
    (hc : ∀ i, 1 ≤ c i) {m : ℕ} (hm : 2 * m + 1 ≤ ∑ i : Fin n, (c i - 1)) :
    Module.finrank k (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c) m) ≤
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c)
          (m + 1)) := by
  rw [monomialCI_finrank_quotientPiece c hc, monomialCI_finrank_quotientPiece c hc]
  by_cases heq : ∑ i : Fin n, (c i - 1) = 2 * m + 1
  · rw [Polynomial.coeff_prod_chainPoly_symm (by omega : m ≤ ∑ i : Fin n, (c i - 1)),
      show ∑ i : Fin n, (c i - 1) - m = m + 1 by omega]
  · exact Polynomial.coeff_prod_chainPoly_mono (Nat.succ_pos m) (by omega)

private noncomputable def monomialCIPieceDualEquiv (k : Type u) [Field k] {n : ℕ}
    (c : Fin n → ℕ) (hc : ∀ i, 1 ≤ c i) {a b : ℕ} (ha : a ≤ ∑ i : Fin n, (c i - 1))
    (hab : b = ∑ i : Fin n, (c i - 1) - a) :
    TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin n) k)
        (GradedKTModule.monomialCIIdeal k c) a ≃ₗ[k]
      Module.Dual k (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c) b) :=
  let I := GradedKTModule.monomialCIIdeal k c
  have : FiniteDimensional k (MvPolynomial (Fin n) k ⧸ I) :=
    (GradedKTModule.monomialCI k c).finiteDimensional
  let 𝒜 := TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin n) k) I
  let f : 𝒜 a →ₗ[k] Module.Dual k (𝒜 b) :=
    { toFun := fun x ↦ (monomialCIPairing k c hc x.1).comp (𝒜 b).subtype
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hinj : Function.Injective f := (LinearMap.ker_eq_bot).mp (eq_bot_iff.mpr fun x hx ↦ by
    rw [Submodule.mem_bot]
    exact Subtype.ext (monomialCIPairing_nondegenerate_piece c hc ha x.2 fun y hy ↦ by
      simpa [f] using LinearMap.congr_fun (LinearMap.mem_ker.mp hx) ⟨y, hab ▸ hy⟩))
  have hfin : Module.finrank k (𝒜 a) = Module.finrank k (Module.Dual k (𝒜 b)) := by
    rw [Subspace.dual_finrank_eq, monomialCI_finrank_symm c hc ha, hab]
  LinearEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

private theorem monomialCIPieceDualEquiv_apply (k : Type u) [Field k] {n : ℕ}
    (c : Fin n → ℕ) (hc : ∀ i, 1 ≤ c i) {a b : ℕ} (ha : a ≤ ∑ i : Fin n, (c i - 1))
    (hab : b = ∑ i : Fin n, (c i - 1) - a) (x y) :
    (monomialCIPieceDualEquiv k c hc ha hab x) y = monomialCIPairing k c hc x.1 y.1 := rfl

/-- Poincaré duality equates surjectivity of degree-`m` multiplication by `L = ∑ X_i` with
injectivity of degree-`(σ - m - 1)` multiplication by `L` when `m < σ`. -/
theorem monomialCI_surjective_mul_iff_injective_dual {k : Type u} [Field k] {n : ℕ} (c : Fin n → ℕ)
    (hc : ∀ i, 1 ≤ c i)
    {m : ℕ} (hm : m < ∑ i : Fin n, (c i - 1))
    (hL : Ideal.Quotient.mk (GradedKTModule.monomialCIIdeal k c) (∑ i : Fin n, MvPolynomial.X i) ∈
      TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c) 1 :=
      TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
        (MvPolynomial.sum_X_mem_homogeneousSubmodule_one (Fin n) k)) :
    Function.Surjective (GradedAlgebra.mulPowLinearMap
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin n) k)
          (GradedKTModule.monomialCIIdeal k c)) hL m 1) ↔
      Function.Injective (GradedAlgebra.mulPowLinearMap
        (TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin n) k)
          (GradedKTModule.monomialCIIdeal k c)) hL (∑ i : Fin n, (c i - 1) - m - 1) 1) := by
  let _ := MvPolynomial.gradedAlgebra (R := k) (σ := Fin n)
  let I := GradedKTModule.monomialCIIdeal k c
  have : FiniteDimensional k (MvPolynomial (Fin n) k ⧸ I) :=
    (GradedKTModule.monomialCI k c).finiteDimensional
  let 𝒜 := TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin n) k) I
  let σ := ∑ i : Fin n, (c i - 1); let m' := σ - m - 1
  let Φ₁ := monomialCIPieceDualEquiv k c hc (by omega : m + 1 ≤ σ) (by omega : m' = σ - (m + 1))
  let Φ₀ := monomialCIPieceDualEquiv k c hc (by omega : m ≤ σ) (by omega : m' + 1 = σ - m)
  have hcomm : Φ₁.toLinearMap ∘ₗ GradedAlgebra.mulPowLinearMap 𝒜 hL m 1 =
      (GradedAlgebra.mulPowLinearMap 𝒜 hL m' 1).dualMap ∘ₗ Φ₀.toLinearMap := by
    ext x y
    change Φ₁ (GradedAlgebra.mulPowLinearMap 𝒜 hL m 1 x) y =
      (GradedAlgebra.mulPowLinearMap 𝒜 hL m' 1).dualMap (Φ₀ x) y
    rw [LinearMap.dualMap_apply]
    dsimp only [Φ₁, Φ₀]
    rw [monomialCIPieceDualEquiv_apply, monomialCIPieceDualEquiv_apply,
      GradedAlgebra.coe_mulPowLinearMap, GradedAlgebra.coe_mulPowLinearMap, pow_one]
    exact monomialCIPairing_mul_left c hc _ x.1 y.1
  have hsurj_iff :
      Function.Surjective (⇑Φ₁.toLinearMap ∘ ⇑(GradedAlgebra.mulPowLinearMap 𝒜 hL m 1)) ↔
        Function.Surjective (GradedAlgebra.mulPowLinearMap 𝒜 hL m 1) :=
    ⟨fun h y ↦ let ⟨x, hx⟩ := h (Φ₁ y); ⟨x, Φ₁.injective hx⟩,
      fun h y ↦ let ⟨x, hx⟩ := h (Φ₁.symm y);
        ⟨x, (congrArg Φ₁ hx).trans (Φ₁.apply_symm_apply y)⟩⟩
  have hsurj_rhs :
      Function.Surjective
          (⇑(GradedAlgebra.mulPowLinearMap 𝒜 hL m' 1).dualMap ∘ ⇑Φ₀.toLinearMap) ↔
        Function.Surjective (GradedAlgebra.mulPowLinearMap 𝒜 hL m' 1).dualMap :=
    ⟨fun h y ↦ let ⟨x, hx⟩ := h y; ⟨Φ₀ x, hx⟩,
      fun h y ↦ let ⟨x, hx⟩ := h y; ⟨Φ₀.symm x, by
        dsimp only [Function.comp_apply]
        rw [LinearEquiv.coe_toLinearMap, Φ₀.apply_symm_apply]; exact hx⟩⟩
  rw [← hsurj_iff, ← LinearMap.coe_comp, hcomm, LinearMap.coe_comp,
    hsurj_rhs, LinearMap.dualMap_surjective_iff]

private theorem monomialCI_isWeakLefschetzElement_sum_X_iff_forall_injective
    {k : Type u} [Field k] {n : ℕ} (c : Fin n → ℕ) (hc : ∀ i, 1 ≤ c i)
    [GradedAlgebra (TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c))]
    (hL : Ideal.Quotient.mk (GradedKTModule.monomialCIIdeal k c) (∑ i : Fin n, MvPolynomial.X i) ∈
      TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c) 1) :
    GradedAlgebra.IsWeakLefschetzElement k
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c))
        (Ideal.Quotient.mk (GradedKTModule.monomialCIIdeal k c) (∑ i : Fin n, MvPolynomial.X i)) ↔
      ∀ m : ℕ, 2 * m + 1 ≤ ∑ i : Fin n, (c i - 1) →
        Function.Injective (GradedAlgebra.mulPowLinearMap
          (TauCeti.GradedAlgebra.quotientPiece
            (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c))
          hL m 1) := by
  let I := GradedKTModule.monomialCIIdeal k c
  let 𝒜 := TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin n) k) I
  let σ := ∑ i : Fin n, (c i - 1)
  have : FiniteDimensional k (MvPolynomial (Fin n) k ⧸ I) :=
    (GradedKTModule.monomialCI k c).finiteDimensional
  rw [GradedAlgebra.isWeakLefschetzElement_iff]
  refine ⟨fun ⟨_, h⟩ m hm ↦ ?_, fun h ↦ ⟨hL, fun m ↦ ?_⟩⟩
  · rcases h m with hinj | hsurj
    · exact hinj
    · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
        (monomialCI_finrank_mono c hc hm)
        (LinearMap.finrank_le_finrank_of_surjective hsurj))).mpr hsurj
  · by_cases hm : 2 * m + 1 ≤ σ
    · exact Or.inl (h m hm)
    · right
      by_cases hmσ : σ ≤ m
      · intro y
        have hbot : 𝒜 (m + 1) = ⊥ :=
          Submodule.finrank_eq_zero.mp (monomialCI_finrank_eq_zero_of_gt c hc (by omega))
        have hy2 : (y : MvPolynomial (Fin n) k ⧸ I) ∈ (⊥ : Submodule k _) := by
          rw [← hbot]; exact y.2
        rw [Submodule.mem_bot] at hy2; exact ⟨0, Subtype.ext (by simp [hy2])⟩
      · exact (monomialCI_surjective_mul_iff_injective_dual c hc (by omega) hL).mpr
          (h (σ - m - 1) (by omega))

/-- **Jordan-type characterization of `IsWeakLefschetzElement` (`∑ X_i`) on a monomial CI**:
`L = ∑ X_i` is a weak Lefschetz element if and only if every Jordan summand `(r, j)` ends at or
above `σ / 2`, i.e., `σ ≤ 2 * (r + j - 1)`. -/
theorem monomialCI_isWeakLefschetzElement_sum_X_iff {k : Type u} [Field k] {n : ℕ} (c : Fin n → ℕ)
    (hc : ∀ i, 1 ≤ c i)
    [GradedAlgebra (TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c))] :
    GradedAlgebra.IsWeakLefschetzElement k
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c))
        (Ideal.Quotient.mk (GradedKTModule.monomialCIIdeal k c) (∑ i : Fin n, MvPolynomial.X i)) ↔
      ∀ r j : ℕ, 1 ≤ r →
        (r, (j : ℤ)) ∈ (GradedKTModule.monomialCI k c).jordanDegreeType →
        ∑ i : Fin n, (c i - 1) ≤ 2 * (r + j - 1) := by
  classical
  -- Step 1: Reduce WLP to half-degree injectivity and extract a homogeneous Jordan-chain basis.
  let I := GradedKTModule.monomialCIIdeal k c
  let 𝒜 := TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule (Fin n) k) I
  let L : MvPolynomial (Fin n) k ⧸ I := Ideal.Quotient.mk I (∑ i : Fin n, MvPolynomial.X i)
  have hL : L ∈ 𝒜 1 := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I
    (MvPolynomial.sum_X_mem_homogeneousSubmodule_one (Fin n) k)
  let M := GradedKTModule.monomialCI k c
  obtain ⟨ι, _, cJ, degJ, hcJ⟩ := Module.End.exists_homogeneous_jordanChainBasis
    (𝒜 := M.grading) M.isHomogeneous_op M.isNilpotent_op
  have hM_eq : M.jordanDegreeType = cJ.degreeType degJ := M.jordanDegreeType_eq_of_chain cJ degJ hcJ
  have hdeg_nonneg : ∀ i : ι, 0 ≤ degJ i := fun i ↦ by
    by_contra! hneg
    have hmem : cJ.head i ∈ M.grading (degJ i) := hcJ i
    rw [GradedKTModule.monomialCI_grading, TauCeti.Graded.extendByZero_of_neg _ hneg] at hmem
    change cJ.head i ∈ (⊥ : Submodule k M.carrier) at hmem; rw [Submodule.mem_bot] at hmem
    exact cJ.basis.ne_zero ⟨i, ⟨0, cJ.len_pos i⟩⟩ (by simpa [cJ.basis_apply] using hmem)
  rw [monomialCI_isWeakLefschetzElement_sum_X_iff_forall_injective c hc hL]
  constructor
  · -- Step 2: Forward direction — each chain ends at `M.op ^ (r - 1) (cJ.head i) ∈ ker L`.
    intro hinj r j hr hrj
    rw [hM_eq, cJ.mem_degreeType] at hrj
    obtain ⟨i, hi⟩ := hrj; obtain ⟨hlen, hdeg⟩ := Prod.ext_iff.mp hi
    dsimp only at hlen hdeg; by_contra! hlt
    let m := r + j - 1; let v : M.carrier := (M.op ^ (r - 1)) (cJ.head i)
    have hv_mem : v ∈ 𝒜 m := by
      have hv' : v ∈ M.grading (degJ i + ((r - 1 : ℕ) : ℤ)) := by
        simpa [v, smul_eq_mul, mul_one] using (Module.End.isHomogeneous_pow_of_isHomogeneous
          M.isHomogeneous_op (r - 1)).map_mem (hcJ i)
      rw [hdeg, show (j : ℤ) + ((r - 1 : ℕ) : ℤ) = (m : ℤ) by omega,
        GradedKTModule.monomialCI_grading, TauCeti.Graded.extendByZero_natCast] at hv'
      exact hv'
    have hv_ne : v ≠ 0 := by
      have hbas : v = cJ.basis ⟨i, ⟨cJ.len i - 1, by have := cJ.len_pos i; omega⟩⟩ := by
        dsimp [v]; rw [cJ.basis_apply]
        exact congrArg (fun t ↦ (M.op ^ (t - 1)) (cJ.head i)) hlen.symm
      rw [hbas]; exact cJ.basis.ne_zero _
    let vQ : MvPolynomial (Fin n) k ⧸ I := v
    have hvQ_mem : vQ ∈ 𝒜 m := hv_mem
    have hmul0 : GradedAlgebra.mulPowLinearMap 𝒜 hL m 1 ⟨vQ, hvQ_mem⟩ = 0 := by
      ext1; simp only [GradedAlgebra.coe_mulPowLinearMap, pow_one, ZeroMemClass.coe_zero]
      change M.op ((M.op ^ (r - 1)) (cJ.head i)) = 0
      rw [← mul_apply_eq_comp, ← pow_succ', show r - 1 + 1 = cJ.len i by omega]
      exact cJ.pow_len_apply_head i
    exact hv_ne (congrArg Subtype.val ((hinj m (by omega)).eq_iff.mp
      (hmul0.trans (map_zero (GradedAlgebra.mulPowLinearMap 𝒜 hL m 1)).symm)))
  · -- Step 3: Backward direction — any nonzero `x ∈ ker(mulPowLinearMap 𝒜 hL m 1)` has a
    -- nonzero chain-end bead in `cJ.pieceBasis`, forcing `r + j - 1 = m`.
    intro hcent m hm
    rw [injective_iff_map_eq_zero]; intro ⟨x, hx⟩ hx0; by_contra hne
    have hne' : (x : MvPolynomial (Fin n) k ⧸ I) ≠ 0 := fun h ↦ hne (Subtype.ext h)
    let xM : M.carrier := x
    have hx_mem : xM ∈ M.grading (m : ℤ) := by
      rw [GradedKTModule.monomialCI_grading, TauCeti.Graded.extendByZero_natCast]; exact hx
    let B := cJ.pieceBasis M.isHomogeneous_op hcJ (m : ℤ)
    have hx_sum : (⟨xM, hx_mem⟩ : M.grading (m : ℤ)) =
        ∑ p, B.repr ⟨xM, hx_mem⟩ p • B p := (B.sum_repr ⟨xM, hx_mem⟩).symm
    obtain ⟨p₀, hp₀⟩ : ∃ p, B.repr ⟨xM, hx_mem⟩ p ≠ 0 := by
      by_contra! hall; apply hne'
      have hx0' : (⟨xM, hx_mem⟩ : M.grading (m : ℤ)) = 0 := by
        rw [hx_sum]; exact Finset.sum_eq_zero fun p _ ↦ by simp [hall p]
      exact congrArg Subtype.val hx0'
    have hopx : M.op xM = 0 := by
      change LinearMap.mulLeft k L x = 0; rw [LinearMap.mulLeft_apply]
      simpa [GradedAlgebra.coe_mulPowLinearMap, L] using congrArg Subtype.val hx0
    have hop_sum : ∑ p : {p : Σ i, Fin (cJ.len i) // degJ p.1 + (p.2 : ℕ) • (1 : ℤ) = (m : ℤ)},
        B.repr ⟨xM, hx_mem⟩ p • M.op (cJ.basis p.1) = 0 := by
      have hx_coe : xM = ∑ p, B.repr ⟨xM, hx_mem⟩ p • cJ.basis p.1 := by
        have hval := congrArg Subtype.val hx_sum; rw [AddSubmonoidClass.coe_finsetSum] at hval
        exact hval.trans (Finset.sum_congr rfl fun p _ ↦ by
          rw [SetLike.val_smul, cJ.pieceBasis_apply])
      rw [← hopx]; conv_rhs => rw [hx_coe]
      rw [map_sum]; simp_rw [map_smul]; rfl
    have hsig : ∀ {a₁ a₂ : ι} {b₁ : Fin (cJ.len a₁)} {b₂ : Fin (cJ.len a₂)},
        a₁ = a₂ → (b₁ : ℕ) = (b₂ : ℕ) → (⟨a₁, b₁⟩ : Σ i, Fin (cJ.len i)) = ⟨a₂, b₂⟩ := by
      rintro a _ b₁ b₂ rfl h; exact Sigma.ext rfl (heq_of_eq (Fin.ext h))
    have hp₀_top : (p₀.1.2 : ℕ) + 1 = cJ.len p₀.1.1 := by
      by_contra hnot
      have hlt : (p₀.1.2 : ℕ) + 1 < cJ.len p₀.1.1 := Nat.lt_of_le_of_ne p₀.1.2.isLt hnot
      let q₀ : Σ i, Fin (cJ.len i) := ⟨p₀.1.1, ⟨(p₀.1.2 : ℕ) + 1, hlt⟩⟩
      have hcoord : (∑ p : {p : Σ i, Fin (cJ.len i) // degJ p.1 + (p.2 : ℕ) • (1 : ℤ) = (m : ℤ)},
          cJ.basis.coord q₀ (B.repr ⟨xM, hx_mem⟩ p • M.op (cJ.basis p.1))) = 0 := by
        rw [← map_sum, hop_sum, map_zero]
      have hterm : ∀ p : {p : Σ i, Fin (cJ.len i) // degJ p.1 + (p.2 : ℕ) • (1 : ℤ) = (m : ℤ)},
          cJ.basis.coord q₀ (B.repr ⟨xM, hx_mem⟩ p • M.op (cJ.basis p.1)) =
            if p = p₀ then B.repr ⟨xM, hx_mem⟩ p₀ else 0 := fun p ↦ by
        rw [map_smul, cJ.apply_basis]
        by_cases hp_lt : (p.1.2 : ℕ) + 1 < cJ.len p.1.1
        · simp only [hp_lt, ↓reduceDIte]
          by_cases hp_eq : p = p₀
          · subst hp_eq
            have hq_eq : (⟨p.1.1, ⟨(p.1.2 : ℕ) + 1, hp_lt⟩⟩ : Σ i, Fin (cJ.len i)) = q₀ := rfl
            rw [hq_eq, Module.Basis.coord_apply, cJ.basis.repr_self, Finsupp.single_eq_same,
              smul_eq_mul, mul_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          · have hne_q : (⟨p.1.1, ⟨(p.1.2 : ℕ) + 1, hp_lt⟩⟩ : Σ i, Fin (cJ.len i)) ≠ q₀ :=
              fun heq ↦ by
                have h1 := congrArg (fun z : Σ i, Fin (cJ.len i) ↦ z.1) heq
                change p.1.1 = p₀.1.1 at h1
                have h2 : (p.1.2 : ℕ) = (p₀.1.2 : ℕ) := by
                  have h3 := congrArg (fun z : Σ i, Fin (cJ.len i) ↦ (z.2 : ℕ)) heq
                  change (p.1.2 : ℕ) + 1 = (p₀.1.2 : ℕ) + 1 at h3; omega
                exact hp_eq (Subtype.ext (hsig h1 h2))
            rw [Module.Basis.coord_apply, cJ.basis.repr_self, Finsupp.single_apply,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne_q), smul_eq_mul, mul_zero,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hp_eq)]
        · have hp_ne : p ≠ p₀ := fun heq ↦ hp_lt (heq ▸ hlt)
          simp [hp_lt, hp_ne]
      have hsum_eq :
          (∑ p : {p : Σ i, Fin (cJ.len i) // degJ p.1 + (p.2 : ℕ) • (1 : ℤ) = (m : ℤ)},
            cJ.basis.coord q₀ (B.repr ⟨xM, hx_mem⟩ p • M.op (cJ.basis p.1))) =
            B.repr ⟨xM, hx_mem⟩ p₀ := by
        rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ p₀) h]
      exact hp₀ (hsum_eq.symm.trans hcoord)
    let j := (degJ p₀.1.1).toNat
    have hj : (j : ℤ) = degJ p₀.1.1 := Int.toNat_of_nonneg (hdeg_nonneg p₀.1.1)
    have hrj : (cJ.len p₀.1.1, (j : ℤ)) ∈ M.jordanDegreeType := by
      rw [hM_eq, cJ.mem_degreeType]; exact ⟨p₀.1.1, Prod.ext rfl hj.symm⟩
    have hle := hcent (cJ.len p₀.1.1) j (cJ.len_pos _) hrj
    have hdeg_p₀ : degJ p₀.1.1 + ((p₀.1.2 : ℕ) : ℤ) = (m : ℤ) := by
      simpa [smul_eq_mul, mul_one] using p₀.2
    rw [← hj] at hdeg_p₀; omega

/-- **Failure of WLP on a monomial CI (`IsWeakLefschetzElement` form)**: `∑ X_i` fails to be a
weak Lefschetz element iff there is a Jordan summand `(r, j)` with `2 * (r + j - 1) + 1 ≤ σ`. -/
theorem not_isWeakLefschetzElement_monomialCI_iff_jordanDegreeType {k : Type u} [Field k] {n : ℕ}
    (c : Fin n → ℕ) (hc : ∀ i, 1 ≤ c i)
    [GradedAlgebra (TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c))] :
    ¬ GradedAlgebra.IsWeakLefschetzElement k
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c))
        (Ideal.Quotient.mk (GradedKTModule.monomialCIIdeal k c) (∑ i : Fin n, MvPolynomial.X i)) ↔
      ∃ r j : ℕ, 1 ≤ r ∧
        (r, (j : ℤ)) ∈ (GradedKTModule.monomialCI k c).jordanDegreeType ∧
        2 * (r + j - 1) + 1 ≤ ∑ i : Fin n, (c i - 1) := by
  rw [monomialCI_isWeakLefschetzElement_sum_X_iff c hc]; push Not
  exact exists₂_congr fun _ _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ Nat.lt_iff_add_one_le

/-- **Exact Jordan-type characterization of WLP failure on a monomial CI (`HasWeakLefschetz`
form)**: `k[X₀, ..., X_{n-1}] / (Xᵢ^{cᵢ})` fails WLP iff its Jordan degree type contains a summand
`(r, j)` with `2 * (r + j - 1) + 1 ≤ σ`. -/
theorem not_hasWeakLefschetz_monomialCI_iff_jordanDegreeType {k : Type u} [Field k] {n : ℕ}
    (c : Fin n → ℕ) (hc : ∀ i, 1 ≤ c i)
    [GradedAlgebra (TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c))] :
    ¬ GradedAlgebra.HasWeakLefschetz k
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c)) ↔
      ∃ r j : ℕ, 1 ≤ r ∧
        (r, (j : ℤ)) ∈ (GradedKTModule.monomialCI k c).jordanDegreeType ∧
        2 * (r + j - 1) + 1 ≤ ∑ i : Fin n, (c i - 1) := by
  rw [MvPolynomial.hasWeakLefschetz_iff_isWeakLefschetzElement_sum_X
    (GradedKTModule.isMonomialIdeal_monomialCIIdeal k c)]
  exact not_isWeakLefschetzElement_monomialCI_iff_jordanDegreeType c hc

/-- Integer-inequality form of `not_hasWeakLefschetz_monomialCI_iff_jordanDegreeType`:
`2 * ((r : ℤ) + j - 1) ≤ (∑ i, ((c i : ℤ) - 1)) - 1`. -/
theorem not_hasWeakLefschetz_monomialCI_iff_jordanDegreeType_int {k : Type u} [Field k] {n : ℕ}
    (c : Fin n → ℕ) (hc : ∀ i, 1 ≤ c i)
    [GradedAlgebra (TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c))] :
    ¬ GradedAlgebra.HasWeakLefschetz k
        (TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c)) ↔
      ∃ (r : ℕ) (j : ℤ), 1 ≤ r ∧
        (r, j) ∈ (GradedKTModule.monomialCI k c).jordanDegreeType ∧
        2 * ((r : ℤ) + j - 1) ≤ (∑ i : Fin n, ((c i : ℤ) - 1)) - 1 := by
  rw [not_hasWeakLefschetz_monomialCI_iff_jordanDegreeType c hc]
  have hcast : ((∑ i : Fin n, (c i - 1) : ℕ) : ℤ) = ∑ i : Fin n, ((c i : ℤ) - 1) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ by have := hc i; omega
  constructor
  · rintro ⟨r, j, hr, hrj, hle⟩; exact ⟨r, (j : ℤ), hr, hrj, by rw [← hcast]; omega⟩
  · rintro ⟨r, j, hr, hrj, hle⟩
    let M := GradedKTModule.monomialCI k c
    obtain ⟨hr, v, hv_mem, _, hv_pow, _⟩ :=
      Module.End.exists_mem_not_mem_range_of_mem_jordanDegreeType
        M.isHomogeneous_op M.isNilpotent_op ((GradedKTModule.jordanDegreeType_def M) ▸ hrj)
    have hj_nonneg : 0 ≤ j := by
      by_contra! hneg
      rw [GradedKTModule.monomialCI_grading, TauCeti.Graded.extendByZero_of_neg _ hneg] at hv_mem
      change v ∈ (⊥ : Submodule k M.carrier) at hv_mem
      rw [Submodule.mem_bot] at hv_mem; exact hv_pow (by rw [hv_mem, map_zero])
    exact ⟨r, j.toNat, hr, by rwa [Int.toNat_of_nonneg hj_nonneg], by
      have hj_eq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj_nonneg
      rw [← hcast] at hle; omega⟩

end PoincareDualityAndWLP

/-! ### Part 2: Strong Lefschetz Centering and Characteristic-`3` Non-Centering -/

section StrongLefschetzCenteringAndSharpness

/-- Helper: left multiplication by a degree-`1` element of an `ℕ`-graded algebra is homogeneous
of degree `(1 : ℤ)` for `TauCeti.Graded.extendByZero 𝒜`. -/
theorem isHomogeneous_mulLeft_extendByZero {k A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    {𝒜 : ℕ → Submodule k A} [SetLike.GradedMonoid 𝒜] {L : A} (hL : L ∈ 𝒜 1) :
    TauCeti.LinearMap.IsHomogeneous (LinearMap.mulLeft k L)
      (TauCeti.Graded.extendByZero 𝒜) (TauCeti.Graded.extendByZero 𝒜) (1 : ℤ) := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro d x hx
  rcases lt_or_ge d 0 with hd | hd
  · rw [TauCeti.Graded.extendByZero_of_neg _ hd, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _
  · lift d to ℕ using hd
    rw [TauCeti.Graded.extendByZero_natCast] at hx
    rw [show (d : ℤ) + (1 : ℤ) = ((d + 1 : ℕ) : ℤ) by omega,
      TauCeti.Graded.extendByZero_natCast, LinearMap.mulLeft_apply, add_comm d 1]
    exact SetLike.mul_mem_graded hL hx

/-- Helper: left multiplication by a degree-`1` element of a top-bounded `ℕ`-graded algebra is
nilpotent. -/
theorem isNilpotent_mulLeft_of_grade_eq_bot {k A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜] {σ : ℕ} (hbot : ∀ m, σ < m → 𝒜 m = ⊥)
    {L : A} (hL : L ∈ 𝒜 1) : IsNilpotent (LinearMap.mulLeft k L) := by
  refine ⟨σ + 1, LinearMap.ext_of_iSup_eq_top
    (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top fun m x hx ↦ ?_⟩
  rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, LinearMap.zero_apply]
  have hp : L ^ (σ + 1) ∈ 𝒜 (σ + 1) := by
    simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded (σ + 1) hL
  have hmem := SetLike.mul_mem_graded hp hx
  rw [hbot (σ + 1 + m) (by omega), Submodule.mem_bot] at hmem; exact hmem

/-- **Unconditional Strong Lefschetz Centering**: if `(A, 𝒜)` has a narrow strong Lefschetz
element `L` of top degree `σ`, then every summand `(r, j)` in the Jordan degree type of
`mulLeft L` satisfies `r + 2 * j = σ + 1`. -/
theorem IsStrongLefschetzElement.mem_jordanDegreeType_centering
    {k : Type*} {A : Type*} [Field k] [Ring A] [Algebra k A]
    {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜] {σ : ℕ} {L : A}
    (hL : GradedAlgebra.IsStrongLefschetzElement k 𝒜 σ L)
    {inst_fd : FiniteDimensional k A}
    {inst_dec : DirectSum.Decomposition (TauCeti.Graded.extendByZero 𝒜)}
    {hf_hom : TauCeti.LinearMap.IsHomogeneous (LinearMap.mulLeft k L)
      (TauCeti.Graded.extendByZero 𝒜) (TauCeti.Graded.extendByZero 𝒜) (1 : ℤ)}
    {hf_nil : IsNilpotent (LinearMap.mulLeft k L)}
    {r : ℕ} {g : ℤ}
    (hrg : (r, g) ∈ @Module.End.jordanDegreeType k A _ _ _ inst_fd ℤ _ _
      (TauCeti.Graded.extendByZero 𝒜) inst_dec (1 : ℤ) (LinearMap.mulLeft k L) hf_hom hf_nil) :
    (r : ℤ) + 2 * g = (σ : ℤ) + 1 := by
  let _ := inst_fd
  let _ := inst_dec
  let f := LinearMap.mulLeft k L
  -- Step 1: Extract a homogeneous Jordan-chain basis and locate the head `c.head i ∈ 𝒜 j`.
  obtain ⟨ι, _, c, deg, hc⟩ := Module.End.exists_homogeneous_jordanChainBasis
    (𝒜 := TauCeti.Graded.extendByZero 𝒜) hf_hom hf_nil
  rw [c.jordanDegreeType_eq hc hf_hom hf_nil, c.mem_degreeType] at hrg
  obtain ⟨i, hi⟩ := hrg; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hi
  have hg_nonneg : 0 ≤ deg i := by
    by_contra! hneg
    have hmem := hc i
    rw [TauCeti.Graded.extendByZero_of_neg _ hneg, Submodule.mem_bot] at hmem
    exact c.basis.ne_zero ⟨i, ⟨0, c.len_pos i⟩⟩ (by simpa [c.basis_apply] using hmem)
  lift deg i to ℕ using hg_nonneg with j hj
  have hr : 1 ≤ c.len i := c.len_pos i
  have hj_mem : c.head i ∈ 𝒜 j := by
    have hmem := hc i
    rwa [← hj, TauCeti.Graded.extendByZero_natCast] at hmem
  -- Step 2: Show `2 * j ≤ σ` since `c.head i ∉ LinearMap.range f`.
  have hj_nrange : c.head i ∉ LinearMap.range f := by
    rintro ⟨w, hw⟩
    have h0 := LinearMap.congr_fun
      (c.basis_coord_comp_pow_eq_zero (p := ⟨i, ⟨0, hr⟩⟩) (k := 1) (by simp)) w
    have h1 : c.basis.coord ⟨i, ⟨0, hr⟩⟩ (c.head i) = 1 := by
      rw [show c.head i = c.basis ⟨i, ⟨0, hr⟩⟩ by simp [c.basis_apply],
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    rw [LinearMap.comp_apply, pow_one, hw, h1] at h0; exact one_ne_zero h0
  have h2j : 2 * j ≤ σ := by
    by_contra! hlt
    obtain ⟨⟨w, hw⟩, hweq⟩ := (hL.surjective_mulPowLinearMap (j := j - 1) (d := 1)
      (by omega)) ⟨c.head i, by rwa [show j - 1 + 1 = j by omega]⟩
    exact hj_nrange ⟨w, by
      simpa [GradedAlgebra.coe_mulPowLinearMap, f] using congrArg Subtype.val hweq⟩
  -- Step 3: Show `σ ≤ 2 * j + (c.len i - 1)` from injectivity of `L^(σ - 2j)` on `𝒜 j`.
  have hσ_le : σ ≤ 2 * j + (c.len i - 1) := by
    have hnz : (f ^ (σ - 2 * j)) (c.head i) ≠ 0 := fun h0 ↦ by
      have heq : GradedAlgebra.mulPowLinearMap 𝒜 hL.mem_one j (σ - 2 * j)
          ⟨c.head i, hj_mem⟩ = 0 :=
        Subtype.ext (by
          simpa [GradedAlgebra.coe_mulPowLinearMap, f, LinearMap.pow_mulLeft] using h0)
      have hc0 := congrArg Subtype.val ((hL.bijective_mulPowLinearMap_symm h2j).1
        (heq.trans (map_zero _).symm))
      exact c.basis.ne_zero ⟨i, ⟨0, hr⟩⟩ (by simpa [c.basis_apply] using hc0)
    by_contra! hgt; exact hnz (Module.End.pow_map_zero_of_le (by omega) (c.pow_len_apply_head i))
  -- Step 4: Show `2 * j + (c.len i - 1) ≤ σ` from surjectivity of `L^(σ - 2j')` onto `𝒜 m`.
  have h_le_σ : 2 * j + (c.len i - 1) ≤ σ := by
    have hm_le : j + (c.len i - 1) ≤ σ := by
      by_contra! hgt
      have hv_mem : (f ^ (c.len i - 1)) (c.head i) ∈ 𝒜 (j + (c.len i - 1)) := by
        rw [show f = LinearMap.mulLeft k L from rfl, LinearMap.pow_mulLeft,
          LinearMap.mulLeft_apply, add_comm j]
        exact SetLike.mul_mem_graded (by
          simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded (c.len i - 1) hL.mem_one)
          hj_mem
      rw [hL.grade_eq_bot _ hgt, Submodule.mem_bot] at hv_mem
      exact c.basis.ne_zero ⟨i, ⟨c.len i - 1, by omega⟩⟩
        ((show (f ^ (c.len i - 1)) (c.head i) = c.basis ⟨i, ⟨c.len i - 1, by omega⟩⟩ by
          dsimp [f]; rw [c.basis_apply]).symm.trans hv_mem)
    by_contra! hlt
    let m := j + (c.len i - 1); let j' := σ - m; let d := σ - 2 * j'
    have h2j' : 2 * j' ≤ σ := by dsimp [j', m]; omega
    have hv_mem : (f ^ (c.len i - 1)) (c.head i) ∈ 𝒜 (j' + d) := by
      rw [show j' + d = m by dsimp [j', d, m]; omega,
        show f = LinearMap.mulLeft k L from rfl, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply,
        ← show c.len i - 1 + j = m by dsimp [m]; omega]
      exact SetLike.mul_mem_graded (by
        simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded (c.len i - 1) hL.mem_one)
        hj_mem
    obtain ⟨w, hw⟩ := (hL.bijective_mulPowLinearMap_symm h2j').2
      ⟨(f ^ (c.len i - 1)) (c.head i), hv_mem⟩
    have hrange : (f ^ (c.len i - 1)) (c.head i) ∈ LinearMap.range (f ^ d) :=
      ⟨w.1, by
        simpa [GradedAlgebra.coe_mulPowLinearMap, f, LinearMap.pow_mulLeft, d] using
          congrArg Subtype.val hw⟩
    have hd_lt := (c.pow_apply_head_mem_range_pow_iff i d).mp hrange
    dsimp [d, j', m] at hd_lt; omega
  have : 2 * j + (c.len i - 1) = σ := le_antisymm h_le_σ hσ_le
  omega

/-- For `n = 1` (`k[X₀]/(X₀^{c₀})`), the Jordan degree type is `{(c 0, 0)}`. -/
theorem monomialCI_finOne_jordanDegreeType {k : Type u} [Field k] (c : Fin 1 → ℕ)
    (hc : ∀ i, 1 ≤ c i) :
    (GradedKTModule.monomialCI k c).jordanDegreeType = {(c 0, (0 : ℤ))} := by
  have heq := (GradedKTModule.monomialCIEquivPiTensor k c).trans
    (GradedKTModule.piTensorSubsingletonEquiv
      (fun i ↦ GradedKTModule.deltaModule k (c i) 0) (0 : Fin 1))
  rw [heq.jordanDegreeType_eq, GradedKTModule.deltaModule_jordanDegreeType k (c 0) (hc 0) 0]

/-- Unconditional centering for `n = 1` (`k[X₀]/(X₀^{c₀})`) over any field `k`. -/
theorem monomialCI_finOne_centering {k : Type u} [Field k] (c : Fin 1 → ℕ)
    (hc : ∀ i, 1 ≤ c i) {r : ℕ} {j : ℤ}
    (hrj : (r, j) ∈ (GradedKTModule.monomialCI k c).jordanDegreeType) :
    (r : ℤ) + 2 * j = (∑ i : Fin 1, ((c i : ℤ) - 1)) + 1 := by
  rw [monomialCI_finOne_jordanDegreeType c hc, Multiset.mem_singleton] at hrj
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hrj; simp

/-- **Non-centered Jordan summand (`p ∣ r`)**: over `ZMod 3`, `k[X₀, X₁] / (X₀³, X₁³)` (`σ = 4`)
has Jordan summand `(3, 0)`, which is not centered (`3 + 2 * 0 = 3 ≠ 5 = σ + 1`) and satisfies
`3 ∣ 3`. -/
theorem mem_jordanDegreeType_monomialCI_zmodThree_twoVars_three :
    (3, (0 : ℤ)) ∈ (GradedKTModule.monomialCI (ZMod 3) ![3, 3]).jordanDegreeType ∧
      (3 : ℤ) + 2 * 0 ≠ (∑ i : Fin 2, ((![3, 3] i : ℤ) - 1)) + 1 := by
  let c : Fin 2 → ℕ := ![3, 3]; let M := GradedKTModule.monomialCI (ZMod 3) c
  let I := GradedKTModule.monomialCIIdeal (ZMod 3) c
  let Q := MvPolynomial (Fin 2) (ZMod 3) ⧸ I
  let L : Q := Ideal.Quotient.mk I (MvPolynomial.X 0 + MvPolynomial.X 1)
  have hL_eq : Ideal.Quotient.mk I (∑ i : Fin 2, MvPolynomial.X i) = L := by
    simp [L, Fin.sum_univ_two]
  have hop_eq : (M.op : Module.End (ZMod 3) Q) = LinearMap.mulLeft (ZMod 3) L := by
    rw [GradedKTModule.monomialCI_op, hL_eq]
  -- Step 1: Establish `L ^ 3 = 0` via Frobenius and vanishing in negative degrees.
  have hbot_neg : M.grading (-1 : ℤ) = ⊥ := by
    rw [GradedKTModule.monomialCI_grading, TauCeti.Graded.extendByZero_of_neg _ (by norm_num)]; rfl
  have hm3_0 : (M.grading (-1 : ℤ)).map (M.op ^ 3) = ⊥ := by rw [hbot_neg, Submodule.map_bot]
  have hm4_0 : (M.grading (-1 : ℤ)).map (M.op ^ 4) = ⊥ := by rw [hbot_neg, Submodule.map_bot]
  have hL3 : L ^ 3 = 0 := by
    dsimp [L]; rw [← map_pow, add_pow_char, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.add_mem _ (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩)
  have hop3 : M.op ^ 3 = 0 := by
    have h : (LinearMap.mulLeft (ZMod 3) L) ^ 3 = 0 := LinearMap.ext fun x ↦ by
      rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, hL3, zero_mul, LinearMap.zero_apply]
    dsimp only [M, GradedKTModule.monomialCI_carrier]
    rw [show M.op = LinearMap.mulLeft (ZMod 3) L from hop_eq]
    exact h
  have hm0_3 : (M.grading (0 : ℤ)).map (M.op ^ 3) = ⊥ := by rw [hop3, Submodule.map_zero]
  -- Step 2: Show `L ^ 2 ≠ 0` by checking the `X₀ * X₁` coefficient (`2 ≠ 0` in `ZMod 3`).
  have hL2_ne : L ^ 2 ≠ 0 := by
    dsimp [L]; rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; intro hmem
    let α : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    have hcoeff : ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 3)) ^ 2).coeff
        α = (2 : ZMod 3) := by
      rw [add_sq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have h0 : ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 3)) ^ 2).coeff α = 0 := by
        rw [MvPolynomial.coeff_X_pow, ite_eq_right_iff]; intro h
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [α] at this
      have h1 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 3)) ^ 2).coeff α = 0 := by
        rw [MvPolynomial.coeff_X_pow, ite_eq_right_iff]; intro h
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [α] at this
      have h01 : (2 * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 :
          MvPolynomial (Fin 2) (ZMod 3)).coeff α = 2 := by
        rw [mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          one_mul, show (2 : MvPolynomial (Fin 2) (ZMod 3)) = MvPolynomial.C (2 : ZMod 3) from rfl,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      rw [h0, h01, h1]; ring
    have hsupp := MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; decide)
    obtain ⟨i, hi⟩ := (GradedKTModule.monomial_one_mem_monomialCIIdeal_iff c α).mp
      ((GradedKTModule.isMonomialIdeal_monomialCIIdeal (ZMod 3) c).mem_iff.mp hmem α hsupp)
    fin_cases i <;> simp [c, α] at hi
  -- Step 3: Apply the multiplicity formula for `(3, 0)` using `L ^ 2 (1) ≠ 0`.
  have h1_mem : ((1 : Q) : M.carrier) ∈ M.grading (0 : ℤ) := by
    rw [GradedKTModule.monomialCI_grading,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, TauCeti.Graded.extendByZero_natCast]
    let _ := MvPolynomial.gradedAlgebra (R := ZMod 3) (σ := Fin 2)
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I
      ((MvPolynomial.mem_homogeneousSubmodule 0 1).mpr (MvPolynomial.isHomogeneous_one _ _))
  have hmap2_pos : 0 < Module.finrank (ZMod 3) ((M.grading (0 : ℤ)).map (M.op ^ 2)) := by
    rw [Module.finrank_pos_iff]
    refine ⟨⟨⟨(M.op ^ 2) ((1 : Q) : M.carrier), Submodule.mem_map_of_mem h1_mem⟩,
      0, fun h0 ↦ hL2_ne ?_⟩⟩
    have hval : ((M.op ^ 2) ((1 : Q) : M.carrier) : Q) = (0 : Q) := congrArg Subtype.val h0
    have hval' : ((LinearMap.mulLeft (ZMod 3) L) ^ 2) (1 : Q) = 0 := by
      dsimp only [M] at hval; rw [hop_eq] at hval; exact hval
    rw [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one] at hval'; exact hval'
  have hcount := Module.End.count_jordanDegreeType_of_add_eq M.grading M.op
    M.isHomogeneous_op M.isNilpotent_op 2 (g := (0 : ℤ)) (g' := (-1 : ℤ)) (by norm_num)
  have hpos : 0 < M.jordanDegreeType.count (3, (0 : ℤ)) := by
    rw [GradedKTModule.jordanDegreeType_def]
    change 0 < (Module.End.jordanDegreeType M.grading M.op M.isHomogeneous_op
      M.isNilpotent_op).count (2 + 1, 0)
    rw [hcount, hm3_0, hm4_0, hm0_3, finrank_bot]; omega
  exact ⟨Multiset.count_pos.mp hpos, by simp [Fin.sum_univ_two]⟩

end StrongLefschetzCenteringAndSharpness

end PaperLib.GradedAlgebra
