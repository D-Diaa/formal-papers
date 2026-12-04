module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.Meromorphic

import Mathlib.RingTheory.Polynomial.Basic

/-!
# Meromorphic Bernstein–Sato Ideals and Unconditional Existence

This module defines the global meromorphic Bernstein–Sato ideal `WeylAlgebra.meromorphicBSIdeal`,
the ratio meromorphic ideal `WeylAlgebra.meromorphicRatioBSIdeal`, and Takeuchi's higher-order
meromorphic Bernstein–Sato ideal `WeylAlgebra.takeuchiMeromorphicBSIdeal` together with their
normalized monic generators (`WeylAlgebra.meromorphicBSPolynomial`,
`WeylAlgebra.meromorphicRatioBSPolynomial`, `WeylAlgebra.takeuchiMeromorphicBSPolynomial`).

It establishes the ideal-polynomial correspondence, the divisibility hierarchy among the three
meromorphic `b`-polynomials, the unconditional nonvanishing of Takeuchi's ideal in characteristic
zero (`WeylAlgebra.takeuchiMeromorphicBSIdeal_ne_bot`), the unconditional `g^k`-multiplied
functional equation (`WeylAlgebra.exists_gPow_functional_equation`), and the coprime existence
theorems (`WeylAlgebra.meromorphicBSIdeal_ne_bot_of_isCoprime`,
`WeylAlgebra.meromorphicRatioBSIdeal_ne_bot_of_isCoprime`).

## Main declarations

- `WeylAlgebra.meromorphicBSIdeal`, `WeylAlgebra.meromorphicRatioBSIdeal`,
  `WeylAlgebra.takeuchiMeromorphicBSIdeal`, `WeylAlgebra.meromorphicBSPolynomial`,
  `WeylAlgebra.meromorphicRatioBSPolynomial`, `WeylAlgebra.takeuchiMeromorphicBSPolynomial`,
  together with `_def`, `mem_*_iff`, `span_*`, `*_dvd_iff`, `monic_*`, and uniqueness lemmas.
- `WeylAlgebra.meromorphicBSIdeal_le_meromorphicRatioBSIdeal`,
  `WeylAlgebra.meromorphicRatioBSIdeal_le_takeuchiMeromorphicBSIdeal`,
  `WeylAlgebra.meromorphicBSIdeal_shift_le_meromorphicRatioBSIdeal`, and the corresponding
  polynomial divisibilities.
- `WeylAlgebra.takeuchiMeromorphicBSIdeal_ne_bot`,
  `WeylAlgebra.exists_gPow_functional_equation_of_mem_takeuchi`,
  `WeylAlgebra.exists_gPow_functional_equation`,
  `WeylAlgebra.meromorphicBSIdeal_ne_bot_of_isCoprime`,
  `WeylAlgebra.meromorphicRatioBSIdeal_ne_bot_of_isCoprime`.
-/

public section

open scoped Polynomial

namespace WeylAlgebra

section MeromorphicBernsteinSatoDefs

private lemma ratFunc_smul_mero_assoc {K σ : Type*} [Field K] {α : K}
    {f g : MvPolynomial σ K} (q b : K[X]) (u : ParametricMeromorphicModule K σ α f g) :
    algebraMap K[X] (RatFunc K) q • (algebraMap K[X] (RatFunc K) b • u) =
      algebraMap K[X] (RatFunc K) (q * b) • u := by
  rw [smul_smul]; congr 1; exact (map_mul _ _ _).symm

private lemma sum_fin_pad {M R : Type*} [AddCommMonoid M] [Semiring R] [Module R M]
    {ℓ m : ℕ} (h : ℓ ≤ m) (P : Fin ℓ → R) (v : ℕ → M) :
    (∑ j : Fin m, (if hj : j.1 < ℓ then P ⟨j.1, hj⟩ else 0) • v (j.1 + 1)) =
      ∑ j : Fin ℓ, P j • v (j.1 + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  have h1 : (∑ j : Fin ℓ, (if hj : (Fin.castAdd k j).1 < ℓ then P ⟨_, hj⟩ else 0) •
      v ((Fin.castAdd k j).1 + 1)) = ∑ j : Fin ℓ, P j • v (j.1 + 1) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  have h2 : (∑ j : Fin k, (if hj : (Fin.natAdd ℓ j).1 < ℓ then P ⟨_, hj⟩ else 0) •
      v ((Fin.natAdd ℓ j).1 + 1)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  rw [h1, h2, add_zero]

variable (K σ : Type*) [Field K] (α : K) (f g : MvPolynomial σ K)

/-- The meromorphic Bernstein–Sato ideal `ℐ^α_{f / g} ⊆ K[X]`, consisting of polynomials
`b(s)` admitting `P ∈ W_σ(K)[s]` with `P • f (f^s g^{-(s + α)}) = b(s) (f^s g^{-(s + α)})`. -/
noncomputable def meromorphicBSIdeal : Ideal K[X] where
  carrier := {b : K[X] | ∃ P ∈ parametricSubalgebra K σ,
    P • meroFGen K σ α f g = algebraMap K[X] (RatFunc K) b • meroGen K σ α f g}
  add_mem' := by
    rintro b₁ b₂ ⟨P₁, hP₁, hb₁⟩ ⟨P₂, hP₂, hb₂⟩
    exact ⟨P₁ + P₂, add_mem hP₁ hP₂, by rw [add_smul, hb₁, hb₂, map_add, add_smul]⟩
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' q b := by
    rintro ⟨P, hP, hb⟩
    refine ⟨q • P, Subalgebra.smul_mem _ hP q, ?_⟩
    rw [← IsScalarTower.algebraMap_smul (RatFunc K) q P, smul_assoc, hb,
      ratFunc_smul_mero_assoc, smul_eq_mul]

/-- Set characterization of `WeylAlgebra.meromorphicBSIdeal`. -/
theorem meromorphicBSIdeal_def :
    (meromorphicBSIdeal K σ α f g : Set K[X]) =
      {b : K[X] | ∃ P ∈ parametricSubalgebra K σ,
        P • meroFGen K σ α f g = algebraMap K[X] (RatFunc K) b • meroGen K σ α f g} := by rfl

variable {K σ α f g} in
/-- Membership characterization for `meromorphicBSIdeal K σ α f g`. -/
@[grind =] theorem mem_meromorphicBSIdeal_iff {b : K[X]} :
    b ∈ meromorphicBSIdeal K σ α f g ↔
      ∃ P ∈ parametricSubalgebra K σ,
        P • meroFGen K σ α f g = algebraMap K[X] (RatFunc K) b • meroGen K σ α f g := by rfl

/-- The ratio meromorphic Bernstein–Sato ideal `ℐ_{f / g, α} ⊆ K[X]`, consisting of polynomials
`b(s)` admitting `P ∈ W_σ(K)[s]` with `P • (f / g)(f^s g^{-(s + α)}) = b(s) (f^s g^{-(s + α)})`. -/
noncomputable def meromorphicRatioBSIdeal : Ideal K[X] where
  carrier := {b : K[X] | ∃ P ∈ parametricSubalgebra K σ,
    P • meroRatioGen K σ α f g = algebraMap K[X] (RatFunc K) b • meroGen K σ α f g}
  add_mem' := by
    rintro b₁ b₂ ⟨P₁, hP₁, hb₁⟩ ⟨P₂, hP₂, hb₂⟩
    exact ⟨P₁ + P₂, add_mem hP₁ hP₂, by rw [add_smul, hb₁, hb₂, map_add, add_smul]⟩
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  smul_mem' q b := by
    rintro ⟨P, hP, hb⟩
    refine ⟨q • P, Subalgebra.smul_mem _ hP q, ?_⟩
    rw [← IsScalarTower.algebraMap_smul (RatFunc K) q P, smul_assoc, hb,
      ratFunc_smul_mero_assoc, smul_eq_mul]

/-- Set characterization of `WeylAlgebra.meromorphicRatioBSIdeal`. -/
theorem meromorphicRatioBSIdeal_def :
    (meromorphicRatioBSIdeal K σ α f g : Set K[X]) =
      {b : K[X] | ∃ P ∈ parametricSubalgebra K σ,
        P • meroRatioGen K σ α f g = algebraMap K[X] (RatFunc K) b • meroGen K σ α f g} := by rfl

variable {K σ α f g} in
/-- Membership characterization for `meromorphicRatioBSIdeal K σ α f g`. -/
@[grind =] theorem mem_meromorphicRatioBSIdeal_iff {b : K[X]} :
    b ∈ meromorphicRatioBSIdeal K σ α f g ↔
      ∃ P ∈ parametricSubalgebra K σ,
        P • meroRatioGen K σ α f g = algebraMap K[X] (RatFunc K) b • meroGen K σ α f g := by rfl

/-- Takeuchi's meromorphic Bernstein–Sato ideal `ℐ_{f / g, α}^{\mathrm{mero}} ⊆ K[X]`, consisting
of polynomials `b(s)` admitting finitely many `P_1, ..., P_ℓ ∈ W_σ(K)[s]` with
`∑_{j = 1}^ℓ P_j • (f / g)^j (f^s g^{-(s + α)}) = b(s) (f^s g^{-(s + α)})`. -/
noncomputable def takeuchiMeromorphicBSIdeal : Ideal K[X] where
  carrier := {b : K[X] | ∃ (ℓ : ℕ) (P : Fin ℓ → WeylAlgebra (RatFunc K) σ),
    (∀ j, P j ∈ parametricSubalgebra K σ) ∧
    (∑ j : Fin ℓ, P j • meroRatioPowGen K σ α f g (j.1 + 1)) =
      algebraMap K[X] (RatFunc K) b • meroGen K σ α f g}
  add_mem' := by
    rintro b₁ b₂ ⟨ℓ₁, P₁, hP₁, hb₁⟩ ⟨ℓ₂, P₂, hP₂, hb₂⟩
    refine ⟨max ℓ₁ ℓ₂,
      fun j ↦ (if h₁ : j.1 < ℓ₁ then P₁ ⟨j.1, h₁⟩ else 0) +
        (if h₂ : j.1 < ℓ₂ then P₂ ⟨j.1, h₂⟩ else 0),
      fun j ↦ add_mem
        (by
          split_ifs with h₁
          · exact hP₁ _
          · exact zero_mem _)
        (by
          split_ifs with h₂
          · exact hP₂ _
          · exact zero_mem _), ?_⟩
    simp_rw [add_smul, Finset.sum_add_distrib]
    rw [sum_fin_pad (le_max_left ℓ₁ ℓ₂) P₁ (meroRatioPowGen K σ α f g),
      sum_fin_pad (le_max_right ℓ₁ ℓ₂) P₂ (meroRatioPowGen K σ α f g), hb₁, hb₂,
      map_add, add_smul]
  zero_mem' := ⟨0, Fin.elim0, fun j ↦ Fin.elim0 j, by simp⟩
  smul_mem' q b := by
    rintro ⟨ℓ, P, hP, hb⟩
    refine ⟨ℓ, fun j ↦ q • P j, fun j ↦ Subalgebra.smul_mem _ (hP j) q, ?_⟩
    have hsmul : ∀ j : Fin ℓ, (q • P j) • meroRatioPowGen K σ α f g (j.1 + 1) =
        algebraMap K[X] (RatFunc K) q • (P j • meroRatioPowGen K σ α f g (j.1 + 1)) :=
      fun j ↦ by rw [← IsScalarTower.algebraMap_smul (RatFunc K) q (P j), smul_assoc]
    simp_rw [hsmul, ← Finset.smul_sum, hb, ratFunc_smul_mero_assoc, smul_eq_mul]

/-- Set characterization of `WeylAlgebra.takeuchiMeromorphicBSIdeal`. -/
theorem takeuchiMeromorphicBSIdeal_def :
    (takeuchiMeromorphicBSIdeal K σ α f g : Set K[X]) =
      {b : K[X] | ∃ (ℓ : ℕ) (P : Fin ℓ → WeylAlgebra (RatFunc K) σ),
        (∀ j, P j ∈ parametricSubalgebra K σ) ∧
        (∑ j : Fin ℓ, P j • meroRatioPowGen K σ α f g (j.1 + 1)) =
          algebraMap K[X] (RatFunc K) b • meroGen K σ α f g} := by rfl

variable {K σ α f g} in
/-- Membership characterization for `takeuchiMeromorphicBSIdeal K σ α f g`. -/
@[grind =] theorem mem_takeuchiMeromorphicBSIdeal_iff {b : K[X]} :
    b ∈ takeuchiMeromorphicBSIdeal K σ α f g ↔
      ∃ (ℓ : ℕ) (P : Fin ℓ → WeylAlgebra (RatFunc K) σ),
        (∀ j, P j ∈ parametricSubalgebra K σ) ∧
        (∑ j : Fin ℓ, P j • meroRatioPowGen K σ α f g (j.1 + 1)) =
          algebraMap K[X] (RatFunc K) b • meroGen K σ α f g := by rfl

/-- Normalized monic generator of `meromorphicBSIdeal K σ α f g` (or `0` when `⊥`). -/
noncomputable def meromorphicBSPolynomial : K[X] :=
  let p := Submodule.IsPrincipal.generator (meromorphicBSIdeal K σ α f g)
  p * Polynomial.C p.leadingCoeff⁻¹

/-- Definitional expansion of `WeylAlgebra.meromorphicBSPolynomial`. -/
theorem meromorphicBSPolynomial_def :
    meromorphicBSPolynomial K σ α f g =
      let p := Submodule.IsPrincipal.generator (meromorphicBSIdeal K σ α f g)
      p * Polynomial.C p.leadingCoeff⁻¹ := by rfl

/-- Normalized monic generator of `meromorphicRatioBSIdeal K σ α f g` (or `0` when `⊥`). -/
noncomputable def meromorphicRatioBSPolynomial : K[X] :=
  let p := Submodule.IsPrincipal.generator (meromorphicRatioBSIdeal K σ α f g)
  p * Polynomial.C p.leadingCoeff⁻¹

/-- Definitional expansion of `WeylAlgebra.meromorphicRatioBSPolynomial`. -/
theorem meromorphicRatioBSPolynomial_def :
    meromorphicRatioBSPolynomial K σ α f g =
      let p := Submodule.IsPrincipal.generator (meromorphicRatioBSIdeal K σ α f g)
      p * Polynomial.C p.leadingCoeff⁻¹ := by rfl

/-- Normalized monic generator of `takeuchiMeromorphicBSIdeal K σ α f g` (or `0` when `⊥`). -/
noncomputable def takeuchiMeromorphicBSPolynomial : K[X] :=
  let p := Submodule.IsPrincipal.generator (takeuchiMeromorphicBSIdeal K σ α f g)
  p * Polynomial.C p.leadingCoeff⁻¹

/-- Definitional expansion of `WeylAlgebra.takeuchiMeromorphicBSPolynomial`. -/
theorem takeuchiMeromorphicBSPolynomial_def :
    takeuchiMeromorphicBSPolynomial K σ α f g =
      let p := Submodule.IsPrincipal.generator (takeuchiMeromorphicBSIdeal K σ α f g)
      p * Polynomial.C p.leadingCoeff⁻¹ := by rfl

end MeromorphicBernsteinSatoDefs

section IdealPolynomialCorrespondence

private noncomputable def normGen {K : Type*} [Field K] (I : Ideal K[X]) : K[X] :=
  let p := Submodule.IsPrincipal.generator I
  p * Polynomial.C p.leadingCoeff⁻¹

private lemma span_normGen {K : Type*} [Field K] (I : Ideal K[X]) :
    Ideal.span {normGen I} = I := by
  dsimp only [normGen]
  by_cases hI : I = ⊥
  · subst hI; have hg : Submodule.IsPrincipal.generator (⊥ : Ideal K[X]) = 0 := by simp
    simp [hg]
  · have hg_ne : Submodule.IsPrincipal.generator I ≠ 0 := fun h0 ↦ hI <| by
      simpa [h0] using (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hu : IsUnit (Polynomial.C (Submodule.IsPrincipal.generator I).leadingCoeff⁻¹) :=
      (IsUnit.mk0 _ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg_ne))).map Polynomial.C
    exact (Ideal.span_singleton_mul_right_unit hu _).trans
      (Submodule.IsPrincipal.span_singleton_generator I)

private lemma monic_normGen {K : Type*} [Field K] {I : Ideal K[X]} (hI : I ≠ ⊥) :
    (normGen I).Monic := by
  have hg_ne : Submodule.IsPrincipal.generator I ≠ 0 := fun h0 ↦ hI <| by
    simpa [h0] using (Submodule.IsPrincipal.span_singleton_generator I).symm
  exact Polynomial.monic_mul_leadingCoeff_inv hg_ne

private lemma normGen_eq_zero_iff {K : Type*} [Field K] {I : Ideal K[X]} :
    normGen I = 0 ↔ I = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun hI ↦ ?_⟩
  · have hs := span_normGen I; rw [h0, Ideal.span_singleton_zero] at hs; exact hs.symm
  · subst hI
    exact Ideal.mem_bot.mp
      ((span_normGen (⊥ : Ideal K[X])).le (Ideal.mem_span_singleton_self _))

private lemma eq_normGen_of_monic_of_span {K : Type*} [Field K] {I : Ideal K[X]} {q : K[X]}
    (hq : q.Monic) (hspan : Ideal.span {q} = I) : q = normGen I := by
  have hne : I ≠ ⊥ := by rw [← hspan, ne_eq, Ideal.span_singleton_eq_bot]; exact hq.ne_zero
  exact Polynomial.eq_of_monic_of_associated hq (monic_normGen hne)
    (Ideal.span_singleton_eq_span_singleton.mp (hspan.trans (span_normGen I).symm))

variable {K σ : Type*} [Field K] {α : K} {f g : MvPolynomial σ K}

/-- `meromorphicBSPolynomial K σ α f g` generates `meromorphicBSIdeal K σ α f g`. -/
theorem span_meromorphicBSPolynomial :
    Ideal.span {meromorphicBSPolynomial K σ α f g} = meromorphicBSIdeal K σ α f g :=
  span_normGen _

/-- `meromorphicBSPolynomial K σ α f g` belongs to `meromorphicBSIdeal K σ α f g`. -/
theorem meromorphicBSPolynomial_mem_meromorphicBSIdeal :
    meromorphicBSPolynomial K σ α f g ∈ meromorphicBSIdeal K σ α f g := by
  rw [← span_meromorphicBSPolynomial]; exact Ideal.mem_span_singleton_self _

/-- Divisibility characterization of `meromorphicBSPolynomial K σ α f g`. -/
@[simp, grind =] theorem meromorphicBSPolynomial_dvd_iff (b : K[X]) :
    meromorphicBSPolynomial K σ α f g ∣ b ↔ b ∈ meromorphicBSIdeal K σ α f g := by
  rw [← Ideal.mem_span_singleton, span_meromorphicBSPolynomial]

/-- `meromorphicBSPolynomial K σ α f g` is monic whenever `meromorphicBSIdeal K σ α f g ≠ ⊥`. -/
theorem monic_meromorphicBSPolynomial_of_ne_bot (hne : meromorphicBSIdeal K σ α f g ≠ ⊥) :
    (meromorphicBSPolynomial K σ α f g).Monic := monic_normGen hne

/-- `meromorphicBSPolynomial K σ α f g` is nonzero whenever `meromorphicBSIdeal K σ α f g ≠ ⊥`. -/
theorem meromorphicBSPolynomial_ne_zero_of_ne_bot (hne : meromorphicBSIdeal K σ α f g ≠ ⊥) :
    meromorphicBSPolynomial K σ α f g ≠ 0 := (monic_meromorphicBSPolynomial_of_ne_bot hne).ne_zero

/-- `meromorphicBSPolynomial K σ α f g = 0` iff `meromorphicBSIdeal K σ α f g = ⊥`. -/
theorem meromorphicBSPolynomial_eq_zero_iff :
    meromorphicBSPolynomial K σ α f g = 0 ↔ meromorphicBSIdeal K σ α f g = ⊥ := normGen_eq_zero_iff

/-- Any monic generator of `meromorphicBSIdeal K σ α f g` equals
`meromorphicBSPolynomial K σ α f g`. -/
theorem eq_meromorphicBSPolynomial_of_monic_of_span {q : K[X]} (hq : q.Monic)
    (hspan : Ideal.span {q} = meromorphicBSIdeal K σ α f g) :
    q = meromorphicBSPolynomial K σ α f g := eq_normGen_of_monic_of_span hq hspan

/-- `meromorphicRatioBSPolynomial K σ α f g` generates `meromorphicRatioBSIdeal K σ α f g`. -/
theorem span_meromorphicRatioBSPolynomial :
    Ideal.span {meromorphicRatioBSPolynomial K σ α f g} = meromorphicRatioBSIdeal K σ α f g :=
  span_normGen _

/-- `meromorphicRatioBSPolynomial K σ α f g` belongs to `meromorphicRatioBSIdeal K σ α f g`. -/
theorem meromorphicRatioBSPolynomial_mem_meromorphicRatioBSIdeal :
    meromorphicRatioBSPolynomial K σ α f g ∈ meromorphicRatioBSIdeal K σ α f g := by
  rw [← span_meromorphicRatioBSPolynomial]; exact Ideal.mem_span_singleton_self _

/-- Divisibility characterization of `meromorphicRatioBSPolynomial K σ α f g`. -/
@[simp, grind =] theorem meromorphicRatioBSPolynomial_dvd_iff (b : K[X]) :
    meromorphicRatioBSPolynomial K σ α f g ∣ b ↔ b ∈ meromorphicRatioBSIdeal K σ α f g := by
  rw [← Ideal.mem_span_singleton, span_meromorphicRatioBSPolynomial]

/-- `meromorphicRatioBSPolynomial` is monic whenever `meromorphicRatioBSIdeal ≠ ⊥`. -/
theorem monic_meromorphicRatioBSPolynomial_of_ne_bot
    (hne : meromorphicRatioBSIdeal K σ α f g ≠ ⊥) :
    (meromorphicRatioBSPolynomial K σ α f g).Monic := monic_normGen hne

/-- `meromorphicRatioBSPolynomial` is nonzero whenever `meromorphicRatioBSIdeal ≠ ⊥`. -/
theorem meromorphicRatioBSPolynomial_ne_zero_of_ne_bot
    (hne : meromorphicRatioBSIdeal K σ α f g ≠ ⊥) :
    meromorphicRatioBSPolynomial K σ α f g ≠ 0 :=
  (monic_meromorphicRatioBSPolynomial_of_ne_bot hne).ne_zero

/-- `meromorphicRatioBSPolynomial K σ α f g = 0` iff `meromorphicRatioBSIdeal K σ α f g = ⊥`. -/
theorem meromorphicRatioBSPolynomial_eq_zero_iff :
    meromorphicRatioBSPolynomial K σ α f g = 0 ↔ meromorphicRatioBSIdeal K σ α f g = ⊥ :=
  normGen_eq_zero_iff

/-- Any monic generator of `meromorphicRatioBSIdeal K σ α f g` equals
`meromorphicRatioBSPolynomial K σ α f g`. -/
theorem eq_meromorphicRatioBSPolynomial_of_monic_of_span {q : K[X]} (hq : q.Monic)
    (hspan : Ideal.span {q} = meromorphicRatioBSIdeal K σ α f g) :
    q = meromorphicRatioBSPolynomial K σ α f g := eq_normGen_of_monic_of_span hq hspan

/-- `takeuchiMeromorphicBSPolynomial K σ α f g` generates `takeuchiMeromorphicBSIdeal K σ α f g`. -/
theorem span_takeuchiMeromorphicBSPolynomial :
    Ideal.span {takeuchiMeromorphicBSPolynomial K σ α f g} =
      takeuchiMeromorphicBSIdeal K σ α f g := span_normGen _

/-- `takeuchiMeromorphicBSPolynomial` belongs to `takeuchiMeromorphicBSIdeal`. -/
theorem takeuchiMeromorphicBSPolynomial_mem_takeuchiMeromorphicBSIdeal :
    takeuchiMeromorphicBSPolynomial K σ α f g ∈ takeuchiMeromorphicBSIdeal K σ α f g := by
  rw [← span_takeuchiMeromorphicBSPolynomial]; exact Ideal.mem_span_singleton_self _

/-- Divisibility characterization of `takeuchiMeromorphicBSPolynomial K σ α f g`. -/
@[simp, grind =] theorem takeuchiMeromorphicBSPolynomial_dvd_iff (b : K[X]) :
    takeuchiMeromorphicBSPolynomial K σ α f g ∣ b ↔ b ∈ takeuchiMeromorphicBSIdeal K σ α f g := by
  rw [← Ideal.mem_span_singleton, span_takeuchiMeromorphicBSPolynomial]

/-- Any monic generator of `takeuchiMeromorphicBSIdeal K σ α f g` equals
`takeuchiMeromorphicBSPolynomial K σ α f g`. -/
theorem eq_takeuchiMeromorphicBSPolynomial_of_monic_of_span {q : K[X]} (hq : q.Monic)
    (hspan : Ideal.span {q} = takeuchiMeromorphicBSIdeal K σ α f g) :
    q = takeuchiMeromorphicBSPolynomial K σ α f g := eq_normGen_of_monic_of_span hq hspan

end IdealPolynomialCorrespondence

section IdealInclusions

variable (K σ : Type*) [Field K] (α : K) (f g : MvPolynomial σ K)

private lemma ofMvPolynomialX_map_mem_parametricSubalgebra (p : MvPolynomial σ K) :
    ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) p) ∈
      parametricSubalgebra K σ :=
  (mem_parametricSubalgebra_iff K σ).mpr
    ⟨ofMvPolynomialX K[X] σ (MvPolynomial.map Polynomial.C p), by
      rw [polyToRatFuncWeylAlgHom_def, ← AlgHom.coe_toRingHom, coe_mapScalarsAlgHom,
        mapScalars_ofMvPolynomialX, MvPolynomial.map_map, RatFunc.algebraMap_comp_C,
        RatFunc.algebraMap_eq_C]⟩

/-- Every element of `meromorphicBSIdeal K σ α f g` lies in `meromorphicRatioBSIdeal K σ α f g`. -/
theorem meromorphicBSIdeal_le_meromorphicRatioBSIdeal :
    meromorphicBSIdeal K σ α f g ≤ meromorphicRatioBSIdeal K σ α f g := by
  rintro b hb
  rcases (mem_meromorphicBSIdeal_iff).mp hb with ⟨P, hP, hEq⟩
  let gOp := ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) g)
  refine mem_meromorphicRatioBSIdeal_iff.mpr
    ⟨P * gOp, mul_mem hP (ofMvPolynomialX_map_mem_parametricSubalgebra K σ g), ?_⟩
  rw [mul_smul, ofMvPolynomialX_map_g_smul_meroRatioGen, hEq]

/-- Consequently, `meromorphicRatioBSPolynomial K σ α f g` divides
`meromorphicBSPolynomial K σ α f g`. -/
theorem meromorphicRatioBSPolynomial_dvd_meromorphicBSPolynomial :
    meromorphicRatioBSPolynomial K σ α f g ∣ meromorphicBSPolynomial K σ α f g :=
  (meromorphicRatioBSPolynomial_dvd_iff _).mpr
    (meromorphicBSIdeal_le_meromorphicRatioBSIdeal K σ α f g
      meromorphicBSPolynomial_mem_meromorphicBSIdeal)

/-- Every element of `meromorphicRatioBSIdeal K σ α f g` lies in
`takeuchiMeromorphicBSIdeal K σ α f g`. -/
theorem meromorphicRatioBSIdeal_le_takeuchiMeromorphicBSIdeal :
    meromorphicRatioBSIdeal K σ α f g ≤ takeuchiMeromorphicBSIdeal K σ α f g := by
  rintro b hb
  rcases (mem_meromorphicRatioBSIdeal_iff).mp hb with ⟨P, hP, hEq⟩
  refine mem_takeuchiMeromorphicBSIdeal_iff.mpr ⟨1, fun _ ↦ P, fun _ ↦ hP, ?_⟩
  simpa [meroRatioPowGen_one] using hEq

/-- Consequently, `takeuchiMeromorphicBSPolynomial K σ α f g` divides
`meromorphicRatioBSPolynomial K σ α f g`. -/
theorem takeuchiMeromorphicBSPolynomial_dvd_meromorphicRatioBSPolynomial :
    takeuchiMeromorphicBSPolynomial K σ α f g ∣ meromorphicRatioBSPolynomial K σ α f g :=
  (takeuchiMeromorphicBSPolynomial_dvd_iff _).mpr
    (meromorphicRatioBSIdeal_le_takeuchiMeromorphicBSIdeal K σ α f g
      meromorphicRatioBSPolynomial_mem_meromorphicRatioBSIdeal)

private lemma val_biTwisted_congr_s2 {S σ : Type*} [CommRing S] {s₁ s₂ s₂' : S}
    (hs₂ : s₂ = s₂') (f g : MvPolynomial σ S) (u : BiTwistedLoc S σ s₁ s₂ f g) :
    (BiTwistedLoc.congr (rfl : s₁ = s₁) hs₂ (rfl : f = f) (rfl : g = g) u).val = u.val := by
  subst hs₂; simp

/-- Shifting `α ↦ α + 1` embeds `meromorphicBSIdeal K σ (α + 1) f g` into
`meromorphicRatioBSIdeal K σ α f g`. -/
theorem meromorphicBSIdeal_shift_le_meromorphicRatioBSIdeal :
    meromorphicBSIdeal K σ (α + 1) f g ≤ meromorphicRatioBSIdeal K σ α f g := by
  rintro b hb
  rcases (mem_meromorphicBSIdeal_iff).mp hb with ⟨P, hP, hEq⟩
  let fR := MvPolynomial.map (algebraMap K (RatFunc K)) f
  let gR := MvPolynomial.map (algebraMap K (RatFunc K)) g
  have hs₂ : -(RatFunc.X + algebraMap K (RatFunc K) (α + 1)) + ((1 : ℕ) : RatFunc K) =
      -(RatFunc.X + algebraMap K (RatFunc K) α) := by rw [map_add, map_one, Nat.cast_one]; ring
  let E : ParametricMeromorphicModule K σ (α + 1) f g ≃ₗ[WeylAlgebra (RatFunc K) σ]
      ParametricMeromorphicModule K σ α f g :=
    (BiTwistedLoc.shiftGInvLinearEquiv RatFunc.X
      (-(RatFunc.X + algebraMap K (RatFunc K) (α + 1))) fR gR 1).trans
      (BiTwistedLoc.congr rfl hs₂ rfl rfl)
  let s1 : Submonoid.powers (fR * gR) := ⟨fR * gR, Submonoid.mem_powers _⟩
  let s1' : Submonoid.powers (fR * gR) := ⟨(fR * gR) ^ 1, pow_mem (Submonoid.mem_powers _) 1⟩
  have hval_E : ∀ u, (E u).val =
      IsLocalization.mk' (Localization.Away (fR * gR)) (fR ^ 1) s1' * u.val := fun u ↦ by
    change (BiTwistedLoc.congr rfl hs₂ rfl rfl
      (BiTwistedLoc.shiftGInvLinearEquiv RatFunc.X _ fR gR 1 u)).val = _
    rw [val_biTwisted_congr_s2, BiTwistedLoc.val_shiftGInvLinearEquiv_apply]
  have hE1 : E (meroGen K σ (α + 1) f g) =
      ⟨IsLocalization.mk' (Localization.Away (fR * gR)) fR s1⟩ := by
    ext; rw [hval_E, val_meroGen, mul_one, pow_one]
    refine (IsLocalization.map_units (Localization.Away (fR * gR)) s1).mul_right_inj.mp ?_
    have hsp := IsLocalization.mk'_spec' (Localization.Away (fR * gR)) fR s1'
    change algebraMap _ _ ((fR * gR) ^ 1) * _ = _ at hsp
    rw [pow_one] at hsp; exact hsp.trans (IsLocalization.mk'_spec' _ fR s1).symm
  have hEF : E (meroFGen K σ (α + 1) f g) = meroRatioGen K σ α f g := by
    ext; rw [hval_E, val_meroFGen, val_meroRatioGen, pow_one]
    refine (IsLocalization.map_units (Localization.Away (fR * gR)) s1).mul_right_inj.mp ?_
    calc algebraMap _ _ (fR * gR) * (IsLocalization.mk' _ fR s1' * algebraMap _ _ fR)
        = (algebraMap _ _ ((fR * gR) ^ 1) * IsLocalization.mk' _ fR s1') *
            algebraMap _ _ fR := by rw [pow_one]; ring
      _ = algebraMap _ _ (fR ^ 2) := by
          rw [IsLocalization.mk'_spec' _ fR s1', ← map_mul, ← sq, ← map_pow]
      _ = _ := (IsLocalization.mk'_spec' _ (fR ^ 2) s1).symm
  let gOp := ofMvPolynomialX (RatFunc K) σ gR
  refine mem_meromorphicRatioBSIdeal_iff.mpr
    ⟨gOp * P, mul_mem (ofMvPolynomialX_map_mem_parametricSubalgebra K σ g) hP, ?_⟩
  have h1 := congrArg (fun v ↦ gOp • E v) hEq
  rw [E.map_smul, hEF, ← mul_smul] at h1
  rw [h1, weyl_scalar_smul_biTwistedLoc, E.map_smul, ← weyl_scalar_smul_biTwistedLoc, hE1,
    smul_comm gOp]
  congr 1; ext
  rw [val_ofMvPolynomialX_smul_biTwistedLoc, val_meroGen]
  refine (IsLocalization.map_units (Localization.Away (fR * gR)) s1).mul_right_inj.mp ?_
  have hsp := IsLocalization.mk'_spec' (Localization.Away (fR * gR)) fR s1
  change algebraMap _ _ (fR * gR) * _ = _ at hsp
  rw [mul_left_comm, hsp, ← map_mul (algebraMap _ (Localization.Away (fR * gR))), mul_comm gR fR,
    mul_one]

/-- Consequently, `meromorphicRatioBSPolynomial K σ α f g` divides
`meromorphicBSPolynomial K σ (α + 1) f g`. -/
theorem meromorphicRatioBSPolynomial_dvd_meromorphicBSPolynomial_shift :
    meromorphicRatioBSPolynomial K σ α f g ∣ meromorphicBSPolynomial K σ (α + 1) f g :=
  (meromorphicRatioBSPolynomial_dvd_iff _).mpr
    (meromorphicBSIdeal_shift_le_meromorphicRatioBSIdeal K σ α f g
      meromorphicBSPolynomial_mem_meromorphicBSIdeal)

end IdealInclusions

section UnconditionalExistence

private lemma ratFunc_clear_denom_mero {K : Type*} [Field K] (r : RatFunc K) :
    algebraMap K[X] (RatFunc K) r.denom * r = algebraMap K[X] (RatFunc K) r.num := by
  rw [mul_comm, ← (div_eq_iff (RatFunc.algebraMap_ne_zero r.denom_ne_zero)).mp
    (RatFunc.num_div_denom r)]

private lemma exists_poly_smul_eq_polyToRatFunc_mero {K σ : Type*} [Field K]
    (Q : WeylAlgebra (RatFunc K) σ) :
    ∃ c : K[X], c ≠ 0 ∧ ∃ P : WeylAlgebra K[X] σ, polyToRatFuncWeylAlgHom K σ P = c • Q := by
  set φ := polyToRatFuncWeylAlgHom K σ
  induction Q using induction_on with
  | halg r =>
    refine ⟨r.denom, r.denom_ne_zero, algebraMap K[X] (WeylAlgebra K[X] σ) r.num, ?_⟩
    rw [φ.commutes, Algebra.smul_def,
      IsScalarTower.algebraMap_apply K[X] (RatFunc K) (WeylAlgebra (RatFunc K) σ) r.denom,
      ← RingHom.map_mul, ratFunc_clear_denom_mero r,
      ← IsScalarTower.algebraMap_apply K[X] (RatFunc K) (WeylAlgebra (RatFunc K) σ)]
  | hX i => exact ⟨1, one_ne_zero, X K[X] i, by simp [φ]⟩
  | hD i => exact ⟨1, one_ne_zero, D K[X] i, by simp [φ]⟩
  | hadd _ _ ih₁ ih₂ =>
    obtain ⟨c₁, hc₁, P₁, h₁⟩ := ih₁; obtain ⟨c₂, hc₂, P₂, h₂⟩ := ih₂
    exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, c₂ • P₁ + c₁ • P₂, by
      rw [map_add, map_smul, map_smul, h₁, h₂, smul_add, smul_smul, smul_smul, mul_comm c₂ c₁]⟩
  | hmul _ _ ih₁ ih₂ =>
    obtain ⟨c₁, hc₁, P₁, h₁⟩ := ih₁; obtain ⟨c₂, hc₂, P₂, h₂⟩ := ih₂
    exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, P₁ * P₂, by
      rw [map_mul, h₁, h₂, mul_smul, smul_mul_assoc, mul_smul_comm]⟩

private lemma map_ratFunc_comp_C_mero {K σ : Type*} [Field K] (p : MvPolynomial σ K) :
    MvPolynomial.map (algebraMap K[X] (RatFunc K)) (MvPolynomial.map Polynomial.C p) =
      MvPolynomial.map (algebraMap K (RatFunc K)) p := by
  rw [MvPolynomial.map_map, RatFunc.algebraMap_comp_C, RatFunc.algebraMap_eq_C]

private lemma algebraMap_neg_add_C_mero {K : Type*} [Field K] (α : K) :
    algebraMap K[X] (RatFunc K) (-(Polynomial.X + Polynomial.C α)) =
      -(RatFunc.X + algebraMap K (RatFunc K) α) := by
  simp [RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]

private lemma biTwisted_congr_mapScalars_mk'_pow {R S σ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {s₁ s₂ : R} {s₁' s₂' : S} {f g : MvPolynomial σ R} {f' g' : MvPolynomial σ S}
    (hs₁ : φ s₁ = s₁') (hs₂ : φ s₂ = s₂') (hf : MvPolynomial.map φ f = f')
    (hg : MvPolynomial.map φ g = g') (h : MvPolynomial σ R) (j : ℕ) :
    BiTwistedLoc.congr hs₁ hs₂ hf hg (BiTwistedLoc.mapScalars φ
      ⟨IsLocalization.mk' _ h ⟨(f * g) ^ j, pow_mem (Submonoid.mem_powers _) j⟩⟩) =
      ⟨IsLocalization.mk' _ (MvPolynomial.map φ h)
        ⟨(f' * g') ^ j, pow_mem (Submonoid.mem_powers _) j⟩⟩ := by
  subst hs₁; subst hs₂; subst hf; subst hg
  ext; simp [BiTwistedLoc.congr_rfl, BiTwistedLoc.val_mapScalars_mk'_pow]

private noncomputable def polyBiTwistedToParametric {K σ : Type*} [Field K] (α : K)
    (f g : MvPolynomial σ K) :
    BiTwistedLoc K[X] σ Polynomial.X (-(Polynomial.X + Polynomial.C α))
        (MvPolynomial.map Polynomial.C f) (MvPolynomial.map Polynomial.C g) →+
      ParametricMeromorphicModule K σ α f g :=
  (BiTwistedLoc.congr RatFunc.algebraMap_X (algebraMap_neg_add_C_mero α)
    (map_ratFunc_comp_C_mero f) (map_ratFunc_comp_C_mero g)).toAddMonoidHom.comp
    (BiTwistedLoc.mapScalars (algebraMap K[X] (RatFunc K)))

private lemma polyBiTwistedToParametric_injective {K σ : Type*} [Field K] (α : K)
    (f g : MvPolynomial σ K) : Function.Injective (polyBiTwistedToParametric α f g) :=
  (BiTwistedLoc.congr _ _ _ _).injective.comp
    (BiTwistedLoc.mapScalars_injective (IsFractionRing.injective K[X] (RatFunc K)))

private lemma polyBiTwistedToParametric_weylSMul {K σ : Type*} [Field K] (α : K)
    (f g : MvPolynomial σ K) (P : WeylAlgebra K[X] σ) (u) :
    polyBiTwistedToParametric α f g (P • u) =
      polyToRatFuncWeylAlgHom K σ P • polyBiTwistedToParametric α f g u := by
  change BiTwistedLoc.congr _ _ _ _ (BiTwistedLoc.mapScalars _ (P • u)) = _
  rw [BiTwistedLoc.mapScalars_weylSMul, (BiTwistedLoc.congr _ _ _ _).map_smul,
    polyToRatFuncWeylAlgHom_def, ← coe_mapScalarsAlgHom]; rfl

private lemma polyBiTwistedToParametric_scalarSMul {K σ : Type*} [Field K] (α : K)
    (f g : MvPolynomial σ K) (c : K[X]) (u) :
    polyBiTwistedToParametric α f g (c • u) =
      algebraMap K[X] (RatFunc K) c • polyBiTwistedToParametric α f g u := by
  rw [weyl_scalar_smul_biTwistedLoc c, polyBiTwistedToParametric_weylSMul, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K[X] (RatFunc K) (WeylAlgebra (RatFunc K) σ),
    ← weyl_scalar_smul_biTwistedLoc]

private lemma polyBiTwistedToParametric_ratioPow {K σ : Type*} [Field K] (α : K)
    (f g : MvPolynomial σ K) (j : ℕ) :
    polyBiTwistedToParametric α f g
      ⟨IsLocalization.mk' _ (MvPolynomial.map Polynomial.C f ^ (2 * j))
        ⟨(MvPolynomial.map Polynomial.C f * MvPolynomial.map Polynomial.C g) ^ j,
          pow_mem (Submonoid.mem_powers _) j⟩⟩ =
      meroRatioPowGen K σ α f g j := by
  change BiTwistedLoc.congr _ _ _ _ (BiTwistedLoc.mapScalars _ _) = _
  rw [biTwisted_congr_mapScalars_mk'_pow, map_pow, map_ratFunc_comp_C_mero, meroRatioPowGen_def]

private lemma shift_poly_ne_zero_mero {K : Type*} [Field K] {c : K[X]} (hc : c ≠ 0) (m : ℕ) :
    Polynomial.aeval (Polynomial.X - Polynomial.C (m : K) : K[X]) c ≠ 0 := fun h0 ↦ by
  let φ : K[X] →ₐ[K] K[X] := Polynomial.aeval (Polynomial.X - Polynomial.C (m : K))
  let ψ : K[X] →ₐ[K] K[X] := Polynomial.aeval (Polynomial.X + Polynomial.C (m : K))
  have hinv : ψ.comp φ = AlgHom.id K K[X] := by ext; simp [φ, ψ]
  exact hc ((AlgHom.congr_fun hinv c).symm.trans (by change ψ (φ c) = 0; rw [h0, map_zero]))

/-- **Unconditional nonvanishing of Takeuchi's meromorphic Bernstein–Sato ideal**: over any
characteristic-zero field `K` and finite index set `σ`, `takeuchiMeromorphicBSIdeal K σ α f g ≠ ⊥`
for all `α : K` and `f, g : MvPolynomial σ K`. -/
theorem takeuchiMeromorphicBSIdeal_ne_bot (K σ : Type*) [Field K] [CharZero K] [Finite σ]
    (α : K) (f g : MvPolynomial σ K) : takeuchiMeromorphicBSIdeal K σ α f g ≠ ⊥ := by
  have _ := isArtinian_parametricMeromorphicModule K σ α f g
  let N : ℕ → Submodule (WeylAlgebra (RatFunc K) σ) (ParametricMeromorphicModule K σ α f g) :=
    fun m ↦ ⨆ k : ℕ, Submodule.span (WeylAlgebra (RatFunc K) σ)
      {meroRatioPowGen K σ α f g (m + k)}
  have hanti : Antitone N := antitone_nat_of_succ_le fun m ↦
    iSup_le fun k ↦ le_iSup_of_le (k + 1) (by rw [Nat.add_right_comm, Nat.add_assoc])
  let ch : ℕ →o
      (Submodule (WeylAlgebra (RatFunc K) σ) (ParametricMeromorphicModule K σ α f g))ᵒᵈ :=
    ⟨fun m ↦ OrderDual.toDual (N m), fun _ _ hkl ↦ hanti hkl⟩
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_artinian.mpr inferInstance ch
  have hNm : N m = N (m + 1) := congrArg OrderDual.ofDual (hm (m + 1) (Nat.le_succ m))
  have hmem : meroRatioPowGen K σ α f g m ∈ N (m + 1) :=
    hNm ▸ Submodule.mem_iSup_of_mem 0 (by simp [Submodule.mem_span_singleton_self])
  change meroRatioPowGen K σ α f g m ∈ ⨆ k : ℕ,
    Submodule.span (WeylAlgebra (RatFunc K) σ) {meroRatioPowGen K σ α f g (m + 1 + k)} at hmem
  rw [← Submodule.span_range_eq_iSup, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨d, hd⟩ := hmem
  let ℓ : ℕ := d.support.sup (fun k ↦ k + 1)
  have hsum_rat : (∑ j : Fin ℓ, d j.1 • meroRatioPowGen K σ α f g (m + (j.1 + 1))) =
      meroRatioPowGen K σ α f g m := by
    have hsub : d.support ⊆ Finset.range ℓ := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_of_succ_le (Finset.le_sup (f := fun k ↦ k + 1) hk))
    have h1 : (∑ j : Fin ℓ, d j.1 • meroRatioPowGen K σ α f g (m + (j.1 + 1))) =
        ∑ k ∈ Finset.range ℓ, d k • meroRatioPowGen K σ α f g (m + 1 + k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ d k • meroRatioPowGen K σ α f g (m + 1 + k)) ℓ]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_comm j.1 1, ← Nat.add_assoc]
    rw [h1, ← hd, Finsupp.sum]
    exact (Finset.sum_subset hsub
      (fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk])).symm
  have hclear : ∀ j : Fin ℓ, ∃ (c : K[X]) (P : WeylAlgebra K[X] σ),
      c ≠ 0 ∧ polyToRatFuncWeylAlgHom K σ P = c • d j.1 := fun j ↦ by
    obtain ⟨c, hc, P, hP⟩ := exists_poly_smul_eq_polyToRatFunc_mero (d j.1)
    exact ⟨c, P, hc, hP⟩
  choose cj Pj hcj hPj using hclear
  let c : K[X] := ∏ j : Fin ℓ, cj j
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hcj j
  let Qj : Fin ℓ → WeylAlgebra K[X] σ := fun j ↦ (∏ i ∈ Finset.univ.erase j, cj i) • Pj j
  have hQj : ∀ j : Fin ℓ, polyToRatFuncWeylAlgHom K σ (Qj j) = c • d j.1 := fun j ↦ by
    rw [map_smul, hPj j, smul_smul, Finset.prod_erase_mul Finset.univ cj (Finset.mem_univ j)]
  let fP : MvPolynomial σ K[X] := MvPolynomial.map Polynomial.C f
  let gP : MvPolynomial σ K[X] := MvPolynomial.map Polynomial.C g
  let genP : ℕ → BiTwistedLoc K[X] σ Polynomial.X (-(Polynomial.X + Polynomial.C α)) fP gP :=
    fun r ↦ ⟨IsLocalization.mk' _ (fP ^ (2 * r))
      ⟨(fP * gP) ^ r, pow_mem (Submonoid.mem_powers _) r⟩⟩
  have hpoly : (∑ j : Fin ℓ, Qj j • genP (m + (j.1 + 1))) = c • genP m :=
    polyBiTwistedToParametric_injective α f g <| by
      rw [map_sum, polyBiTwistedToParametric_scalarSMul, polyBiTwistedToParametric_ratioPow]
      have hterm : ∀ j : Fin ℓ,
          polyBiTwistedToParametric α f g (Qj j • genP (m + (j.1 + 1))) =
            algebraMap K[X] (RatFunc K) c •
              (d j.1 • meroRatioPowGen K σ α f g (m + (j.1 + 1))) := fun j ↦ by
        rw [polyBiTwistedToParametric_weylSMul, polyBiTwistedToParametric_ratioPow, hQj,
          Algebra.smul_def, mul_smul,
          IsScalarTower.algebraMap_apply K[X] (RatFunc K) (WeylAlgebra (RatFunc K) σ),
          ← weyl_scalar_smul_biTwistedLoc]
      simp_rw [hterm, ← Finset.smul_sum, hsum_rat]
  let sh : K[X] →ₐ[K] K[X] := Polynomial.aeval (Polynomial.X - Polynomial.C (m : K))
  have hfP_sh : MvPolynomial.map sh.toRingHom fP = fP := by
    rw [MvPolynomial.map_map, show sh.toRingHom.comp Polynomial.C = Polynomial.C from
      RingHom.ext fun r ↦ sh.commutes r]
  have hgP_sh : MvPolynomial.map sh.toRingHom gP = gP := by
    rw [MvPolynomial.map_map, show sh.toRingHom.comp Polynomial.C = Polynomial.C from
      RingHom.ext fun r ↦ sh.commutes r]
  have hsh_X : sh.toRingHom Polynomial.X = Polynomial.X - (m : K[X]) := by
    change sh Polynomial.X = _; rw [Polynomial.aeval_X, Polynomial.C_eq_natCast]
  have hsh_s₂ : sh.toRingHom (-(Polynomial.X + Polynomial.C α)) =
      -(Polynomial.X + Polynomial.C α) + (m : K[X]) := by
    change sh (-(Polynomial.X + Polynomial.C α)) = _
    rw [map_neg, map_add, Polynomial.aeval_X,
      show sh (Polynomial.C α) = Polynomial.C α from sh.commutes α, Polynomial.C_eq_natCast]; ring
  let φ_sh := (BiTwistedLoc.congr hsh_X hsh_s₂ hfP_sh hgP_sh).toAddMonoidHom.comp
    (BiTwistedLoc.mapScalars sh.toRingHom)
  have hφ_pow : ∀ r : ℕ, φ_sh (genP r) =
      ⟨IsLocalization.mk' _ (fP ^ (2 * r))
        ⟨(fP * gP) ^ r, pow_mem (Submonoid.mem_powers _) r⟩⟩ := fun r ↦ by
    change BiTwistedLoc.congr _ _ _ _ (BiTwistedLoc.mapScalars _ _) = _
    rw [biTwisted_congr_mapScalars_mk'_pow, map_pow, hfP_sh]
  have hφ_smul : ∀ (P : WeylAlgebra K[X] σ) (u : BiTwistedLoc K[X] σ Polynomial.X
      (-(Polynomial.X + Polynomial.C α)) fP gP),
      φ_sh (P • u) = mapScalars sh.toRingHom P • φ_sh u := fun P u ↦ by
    change BiTwistedLoc.congr _ _ _ _ (BiTwistedLoc.mapScalars _ (P • u)) = _
    rw [BiTwistedLoc.mapScalars_weylSMul, (BiTwistedLoc.congr _ _ _ _).map_smul]; rfl
  let E := BiTwistedLoc.shiftRatioLinearEquiv (Polynomial.X : K[X])
    (-(Polynomial.X + Polynomial.C α)) fP gP m
  have hE_pow : ∀ r : ℕ, E (genP r) =
      ⟨IsLocalization.mk' _ (fP ^ (2 * (m + r)))
        ⟨(fP * gP) ^ (m + r), pow_mem (Submonoid.mem_powers _) (m + r)⟩⟩ := fun r ↦ by
    ext; rw [BiTwistedLoc.val_shiftRatioLinearEquiv_apply]
    let sm : Submonoid.powers (fP * gP) := ⟨(fP * gP) ^ m, pow_mem (Submonoid.mem_powers _) m⟩
    let sr : Submonoid.powers (fP * gP) := ⟨(fP * gP) ^ r, pow_mem (Submonoid.mem_powers _) r⟩
    let smr : Submonoid.powers (fP * gP) :=
      ⟨(fP * gP) ^ (m + r), pow_mem (Submonoid.mem_powers _) (m + r)⟩
    refine (IsLocalization.map_units (Localization.Away (fP * gP)) smr).mul_right_inj.mp ?_
    calc algebraMap _ _ ((fP * gP) ^ (m + r)) *
          (IsLocalization.mk' _ (fP ^ m) sm *
            (algebraMap _ _ (fP ^ m) * IsLocalization.mk' _ (fP ^ (2 * r)) sr))
        = (algebraMap _ _ ((fP * gP) ^ m) * IsLocalization.mk' _ (fP ^ m) sm) *
            algebraMap _ _ (fP ^ m) *
            (algebraMap _ _ ((fP * gP) ^ r) * IsLocalization.mk' _ (fP ^ (2 * r)) sr) := by
          rw [pow_add, map_mul]; ring
      _ = algebraMap _ _ (fP ^ (2 * (m + r))) := by
          rw [IsLocalization.mk'_spec' _ _ sm, IsLocalization.mk'_spec' _ _ sr,
            ← map_mul (algebraMap _ (Localization.Away (fP * gP))),
            ← map_mul (algebraMap _ (Localization.Away (fP * gP))),
            ← pow_add, ← pow_add, show m + m + 2 * r = 2 * (m + r) by ring]
      _ = _ := (IsLocalization.mk'_spec' _ _ smr).symm
  let b : K[X] := sh c
  let Rj : Fin ℓ → WeylAlgebra K[X] σ := fun j ↦ mapScalars sh.toRingHom (Qj j)
  have hsh_eq : (∑ j : Fin ℓ, Rj j • E (genP (j.1 + 1))) = b • E (genP 0) := by
    have h1 := congrArg φ_sh hpoly
    rw [map_sum] at h1
    simp_rw [hφ_smul, hφ_pow, ← hE_pow] at h1
    rw [weyl_scalar_smul_biTwistedLoc c, hφ_smul, mapScalars_algebraMap,
      ← weyl_scalar_smul_biTwistedLoc, hφ_pow] at h1
    have hE0 := hE_pow 0; rw [Nat.add_zero] at hE0; rw [hE0]; exact h1
  have hpull : (∑ j : Fin ℓ, Rj j • genP (j.1 + 1)) = b • genP 0 := E.injective <| by
    rw [map_sum, weyl_scalar_smul_biTwistedLoc b, E.map_smul, ← weyl_scalar_smul_biTwistedLoc]
    simp_rw [E.map_smul]; exact hsh_eq
  have hmem_b : b ∈ takeuchiMeromorphicBSIdeal K σ α f g := by
    refine mem_takeuchiMeromorphicBSIdeal_iff.mpr ⟨ℓ, fun j ↦ polyToRatFuncWeylAlgHom K σ (Rj j),
      fun j ↦ (mem_parametricSubalgebra_iff K σ).mpr ⟨Rj j, rfl⟩, ?_⟩
    have h2 := congrArg (polyBiTwistedToParametric α f g) hpull
    dsimp only [genP, fP, gP] at h2
    rw [map_sum, polyBiTwistedToParametric_scalarSMul, polyBiTwistedToParametric_ratioPow,
      meroRatioPowGen_zero] at h2
    have hsum2 : (∑ j : Fin ℓ, polyBiTwistedToParametric α f g (Rj j •
        ⟨IsLocalization.mk' _ (MvPolynomial.map Polynomial.C f ^ (2 * (j.1 + 1)))
          ⟨(MvPolynomial.map Polynomial.C f * MvPolynomial.map Polynomial.C g) ^ (j.1 + 1),
            pow_mem (Submonoid.mem_powers _) (j.1 + 1)⟩⟩)) =
        ∑ j : Fin ℓ, polyToRatFuncWeylAlgHom K σ (Rj j) •
          meroRatioPowGen K σ α f g (j.1 + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [polyBiTwistedToParametric_weylSMul, polyBiTwistedToParametric_ratioPow]
    rwa [hsum2] at h2
  intro hbot; rw [hbot, Submodule.mem_bot] at hmem_b; exact shift_poly_ne_zero_mero hc0 m hmem_b

/-- `takeuchiMeromorphicBSPolynomial K σ α f g` is monic in characteristic zero for finite `σ`. -/
theorem monic_takeuchiMeromorphicBSPolynomial (K σ : Type*) [Field K] [CharZero K] [Finite σ]
    (α : K) (f g : MvPolynomial σ K) : (takeuchiMeromorphicBSPolynomial K σ α f g).Monic :=
  monic_normGen (takeuchiMeromorphicBSIdeal_ne_bot K σ α f g)

/-- `takeuchiMeromorphicBSPolynomial K σ α f g` is nonzero in characteristic zero for finite `σ`. -/
theorem takeuchiMeromorphicBSPolynomial_ne_zero (K σ : Type*) [Field K] [CharZero K] [Finite σ]
    (α : K) (f g : MvPolynomial σ K) : takeuchiMeromorphicBSPolynomial K σ α f g ≠ 0 :=
  (monic_takeuchiMeromorphicBSPolynomial K σ α f g).ne_zero

private lemma exists_pow_mul_eq_mul_pow {S σ : Type*} [CommRing S] (P : WeylAlgebra S σ)
    (g : MvPolynomial σ S) (m : ℕ) :
    ∃ (r : ℕ) (P' : WeylAlgebra S σ),
      ofMvPolynomialX S σ (g ^ r) * P = P' * ofMvPolynomialX S σ (g ^ m) := by
  induction P using induction_on generalizing m with
  | halg c => exact ⟨m, algebraMap S (WeylAlgebra S σ) c, (Algebra.commutes c _).symm⟩
  | hX i => refine ⟨m, X S i, ?_⟩; rw [← ofMvPolynomialX_X, ← map_mul, ← map_mul, mul_comm]
  | hD i =>
    refine ⟨m + 1, D S i * ofMvPolynomialX S σ g -
        ofMvPolynomialX S σ ((m + 1 : ℕ) • MvPolynomial.pderiv i g), ?_⟩
    have hcomm := D_mul_ofMvPolynomialX (k := S) (σ := σ) i (g ^ (m + 1))
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul] at hcomm
    have hsub := eq_sub_of_add_eq hcomm.symm
    rw [hsub, pow_succ', map_mul, sub_mul, mul_assoc, ← map_mul, ← pow_succ']
    congr 2; rw [← map_mul, smul_mul_assoc, mul_comm (MvPolynomial.pderiv i g) (g ^ m)]
  | hadd _ _ ih₁ ih₂ =>
    obtain ⟨r₁, Q₁, h₁⟩ := ih₁ m; obtain ⟨r₂, Q₂, h₂⟩ := ih₂ m
    refine ⟨max r₁ r₂,
      ofMvPolynomialX S σ (g ^ (max r₁ r₂ - r₁)) * Q₁ +
        ofMvPolynomialX S σ (g ^ (max r₁ r₂ - r₂)) * Q₂, ?_⟩
    rw [mul_add, add_mul, mul_assoc, mul_assoc, ← h₁, ← h₂, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, ← pow_add, ← pow_add, Nat.sub_add_cancel (le_max_left r₁ r₂),
      Nat.sub_add_cancel (le_max_right r₁ r₂)]
  | hmul _ _ ih₁ ih₂ =>
    obtain ⟨r₂, Q₂, h₂⟩ := ih₂ m; obtain ⟨r₁, Q₁, h₁⟩ := ih₁ r₂
    exact ⟨r₁, Q₁ * Q₂, by rw [← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]⟩

private lemma ofMvPolynomialX_map_pow_smul_meroFGen {K σ : Type*} [Field K] (α : K)
    (f g : MvPolynomial σ K) (j : ℕ) :
    ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) f ^ j) •
      meroFGen K σ α f g = meroFPowGen K σ α f g (j + 1) := by
  ext; rw [val_ofMvPolynomialX_smul_biTwistedLoc, val_meroFGen, val_meroFPowGen, pow_succ, map_mul]

/-- Any element `b ∈ takeuchiMeromorphicBSIdeal K σ α f g` satisfies a `g^k`-multiplied
functional equation `P • meroFGen = b • meroGPowGen k`. -/
theorem exists_gPow_functional_equation_of_mem_takeuchi {K σ : Type*} [Field K] {α : K}
    {f g : MvPolynomial σ K} {b : K[X]} (hb : b ∈ takeuchiMeromorphicBSIdeal K σ α f g) :
    ∃ (k : ℕ) (P : WeylAlgebra (RatFunc K) σ), P ∈ parametricSubalgebra K σ ∧
      P • meroFGen K σ α f g = algebraMap K[X] (RatFunc K) b • meroGPowGen K σ α f g k := by
  rcases (mem_takeuchiMeromorphicBSIdeal_iff).mp hb with ⟨ℓ, P, hP, hEq⟩
  let gR := MvPolynomial.map (algebraMap K (RatFunc K)) g
  let fR := MvPolynomial.map (algebraMap K (RatFunc K)) f
  have hex : ∀ j : Fin ℓ, ∃ (r : ℕ) (Q : WeylAlgebra (RatFunc K) σ),
      Q ∈ parametricSubalgebra K σ ∧
      ofMvPolynomialX (RatFunc K) σ (gR ^ r) * P j =
        Q * ofMvPolynomialX (RatFunc K) σ (gR ^ (j.1 + 1)) := fun j ↦ by
    obtain ⟨P₀, hP₀⟩ := (mem_parametricSubalgebra_iff K σ).mp (hP j)
    let gP := MvPolynomial.map Polynomial.C g
    obtain ⟨r, Q₀, hQ₀⟩ := exists_pow_mul_eq_mul_pow P₀ gP (j.1 + 1)
    refine ⟨r, polyToRatFuncWeylAlgHom K σ Q₀,
      (mem_parametricSubalgebra_iff K σ).mpr ⟨Q₀, rfl⟩, ?_⟩
    have hmap := congrArg (polyToRatFuncWeylAlgHom K σ) hQ₀
    have hgp : ∀ n : ℕ, polyToRatFuncWeylAlgHom K σ (ofMvPolynomialX K[X] σ (gP ^ n)) =
        ofMvPolynomialX (RatFunc K) σ (gR ^ n) := fun n ↦ by
      rw [polyToRatFuncWeylAlgHom_def, ← AlgHom.coe_toRingHom, coe_mapScalarsAlgHom,
        mapScalars_ofMvPolynomialX, map_pow, map_ratFunc_comp_C_mero]
    simpa only [map_mul, hP₀, hgp] using hmap
  choose rj Qj hQj_mem hQj_eq using hex
  let k : ℕ := Finset.univ.sup rj
  let gOp : ℕ → WeylAlgebra (RatFunc K) σ := fun m ↦ ofMvPolynomialX (RatFunc K) σ (gR ^ m)
  let Ptot : WeylAlgebra (RatFunc K) σ :=
    ∑ j : Fin ℓ, gOp (k - rj j) * Qj j * ofMvPolynomialX (RatFunc K) σ (fR ^ j.1)
  have hPtot_mem : Ptot ∈ parametricSubalgebra K σ := by
    refine sum_mem fun j _ ↦ mul_mem (mul_mem ?_ (hQj_mem j)) ?_
    · change ofMvPolynomialX (RatFunc K) σ (gR ^ (k - rj j)) ∈ parametricSubalgebra K σ
      rw [← map_pow]; exact ofMvPolynomialX_map_mem_parametricSubalgebra K σ (g ^ (k - rj j))
    · rw [← map_pow]; exact ofMvPolynomialX_map_mem_parametricSubalgebra K σ (f ^ j.1)
  refine ⟨k, Ptot, hPtot_mem, ?_⟩
  have hmul : gOp k • ∑ j : Fin ℓ, P j • meroRatioPowGen K σ α f g (j.1 + 1) =
      gOp k • (algebraMap K[X] (RatFunc K) b • meroGen K σ α f g) :=
    congrArg (fun v ↦ gOp k • v) hEq
  rw [Finset.smul_sum] at hmul
  have hlhs : (∑ j : Fin ℓ, gOp k • (P j • meroRatioPowGen K σ α f g (j.1 + 1))) =
      Ptot • meroFGen K σ α f g := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgk : gOp k = gOp (k - rj j) * gOp (rj j) := by
      dsimp only [gOp]
      rw [← map_mul, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ j))]
    rw [← mul_smul, hgk, mul_assoc, hQj_eq j, ← mul_assoc, mul_smul, mul_smul,
      ofMvPolynomialX_map_g_pow_smul_meroRatioPowGen,
      ← ofMvPolynomialX_map_pow_smul_meroFGen α f g j.1, ← mul_smul, ← mul_smul]
  rw [← hlhs, hmul, smul_comm (gOp k)]
  congr 1; ext
  rw [val_ofMvPolynomialX_smul_biTwistedLoc, val_meroGen, val_meroGPowGen, mul_one]

/-- **Unconditional `g^k`-multiplied functional equation**: over a characteristic-zero field `K`
and finite index set `σ`, for all `α : K` and `f, g : MvPolynomial σ K` there exist `k : ℕ`,
nonzero `b : K[X]`, and `P ∈ parametricSubalgebra K σ` such that
`P • meroFGen K σ α f g = algebraMap K[X] (RatFunc K) b • meroGPowGen K σ α f g k`. -/
theorem exists_gPow_functional_equation (K σ : Type*) [Field K] [CharZero K] [Finite σ]
    (α : K) (f g : MvPolynomial σ K) :
    ∃ (k : ℕ) (b : K[X]), b ≠ 0 ∧ ∃ P ∈ parametricSubalgebra K σ,
      P • meroFGen K σ α f g = algebraMap K[X] (RatFunc K) b • meroGPowGen K σ α f g k := by
  obtain ⟨k, P, hP, hEq⟩ := exists_gPow_functional_equation_of_mem_takeuchi
    (takeuchiMeromorphicBSPolynomial_mem_takeuchiMeromorphicBSIdeal
      (K := K) (σ := σ) (α := α) (f := f) (g := g))
  exact ⟨k, takeuchiMeromorphicBSPolynomial K σ α f g,
    takeuchiMeromorphicBSPolynomial_ne_zero K σ α f g, P, hP, hEq⟩

/-- **Coprime existence theorem**: if `IsCoprime f g` in `MvPolynomial σ K`, then
`meromorphicBSIdeal K σ α f g ≠ ⊥`. -/
theorem meromorphicBSIdeal_ne_bot_of_isCoprime {K σ : Type*} [Field K] [CharZero K] [Finite σ]
    (α : K) {f g : MvPolynomial σ K} (hcop : IsCoprime f g) :
    meromorphicBSIdeal K σ α f g ≠ ⊥ := by
  obtain ⟨k, b, hb0, P, hP, hEq⟩ := exists_gPow_functional_equation K σ α f g
  obtain ⟨u, v, huv⟩ := hcop.pow_right (n := k)
  let uOp := ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) u)
  let vOp := ofMvPolynomialX (RatFunc K) σ (MvPolynomial.map (algebraMap K (RatFunc K)) v)
  have hmem : b ∈ meromorphicBSIdeal K σ α f g := by
    refine mem_meromorphicBSIdeal_iff.mpr ⟨vOp * P + b • uOp,
      add_mem (mul_mem (ofMvPolynomialX_map_mem_parametricSubalgebra K σ v) hP)
        (Subalgebra.smul_mem _ (ofMvPolynomialX_map_mem_parametricSubalgebra K σ u) b), ?_⟩
    rw [add_smul, mul_smul, hEq, ← IsScalarTower.algebraMap_smul (RatFunc K) b uOp, smul_assoc,
      smul_comm vOp (algebraMap K[X] (RatFunc K) b), ← smul_add]
    congr 1; ext
    have hmap : MvPolynomial.map (algebraMap K (RatFunc K)) u *
          MvPolynomial.map (algebraMap K (RatFunc K)) f +
        MvPolynomial.map (algebraMap K (RatFunc K)) v *
          MvPolynomial.map (algebraMap K (RatFunc K)) (g ^ k) = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, huv, map_one]
    rw [BiTwistedLoc.val_add, val_ofMvPolynomialX_smul_biTwistedLoc,
      val_ofMvPolynomialX_smul_biTwistedLoc, val_meroGPowGen, val_meroFGen, val_meroGen,
      ← map_pow, ← map_mul (algebraMap _ _), ← map_mul (algebraMap _ _),
      ← map_add (algebraMap _ _), add_comm, hmap, map_one]
  intro hbot; rw [hbot, Submodule.mem_bot] at hmem; exact hb0 hmem

/-- **Coprime existence theorem for the ratio ideal**: if `IsCoprime f g` in `MvPolynomial σ K`,
then `meromorphicRatioBSIdeal K σ α f g ≠ ⊥`. -/
theorem meromorphicRatioBSIdeal_ne_bot_of_isCoprime {K σ : Type*} [Field K] [CharZero K]
    [Finite σ] (α : K) {f g : MvPolynomial σ K} (hcop : IsCoprime f g) :
    meromorphicRatioBSIdeal K σ α f g ≠ ⊥ := fun hbot ↦
  meromorphicBSIdeal_ne_bot_of_isCoprime α hcop
    (le_bot_iff.mp ((meromorphicBSIdeal_le_meromorphicRatioBSIdeal K σ α f g).trans_eq hbot))

/-- Monicity of `meromorphicBSPolynomial` under `IsCoprime f g`. -/
theorem monic_meromorphicBSPolynomial_of_isCoprime {K σ : Type*} [Field K] [CharZero K]
    [Finite σ] (α : K) {f g : MvPolynomial σ K} (hcop : IsCoprime f g) :
    (meromorphicBSPolynomial K σ α f g).Monic :=
  monic_meromorphicBSPolynomial_of_ne_bot (meromorphicBSIdeal_ne_bot_of_isCoprime α hcop)

/-- Monicity of `meromorphicRatioBSPolynomial` under `IsCoprime f g`. -/
theorem monic_meromorphicRatioBSPolynomial_of_isCoprime {K σ : Type*} [Field K] [CharZero K]
    [Finite σ] (α : K) {f g : MvPolynomial σ K} (hcop : IsCoprime f g) :
    (meromorphicRatioBSPolynomial K σ α f g).Monic :=
  monic_meromorphicRatioBSPolynomial_of_ne_bot
    (meromorphicRatioBSIdeal_ne_bot_of_isCoprime α hcop)

end UnconditionalExistence

end WeylAlgebra
