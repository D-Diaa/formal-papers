/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Polynomial.Vieta

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Artin–Lagrange Hecke Separation and Newton–Girard Trace Rigidity Carriers

Under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), this pure-Mathlib
module formalizes separating Hecke idempotent families, Newton–Girard power-sum identities for
inverse characteristic polynomials, endomorphism power-trace multiplicity extraction, and Satake
multiset rigidity in characteristic zero.
-/

public section

open Finset Polynomial

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.NewtonTrace

/-! ### 3. Artin–Lagrange Hecke Separation and Newton–Girard Trace Rigidity -/

section HeckeSeparation

variable {Spec : Type*}

/-- Predicate asserting that `e : Spec → ℋ` Kronecker-separates the algebra characters `χ`:
`χ π (e π') = if π = π' then 1 else 0` for all `π, π' : Spec`. -/
@[expose] def IsSeparatingHeckeFamily [DecidableEq Spec] {L : Type*} [CommSemiring L] {ℋ : Type*}
    [Semiring ℋ] [Algebra L ℋ] (χ : Spec → (ℋ →ₐ[L] L)) (e : Spec → ℋ) : Prop :=
  ∀ π π' : Spec, χ π (e π') = if π = π' then 1 else 0

/-- Definitional unfolding of `IsSeparatingHeckeFamily`. -/
theorem isSeparatingHeckeFamily_iff [DecidableEq Spec] {L : Type*} [CommSemiring L]
    {ℋ : Type*} [Semiring ℋ] [Algebra L ℋ] (χ : Spec → (ℋ →ₐ[L] L)) (e : Spec → ℋ) :
    IsSeparatingHeckeFamily χ e ↔ ∀ π π' : Spec, χ π (e π') = if π = π' then 1 else 0 :=
  Iff.rfl

/-- Diagonal evaluation `χ π (e π) = 1` of a separating Hecke family. -/
theorem IsSeparatingHeckeFamily.apply_self [DecidableEq Spec] {L : Type*} [CommSemiring L]
    {ℋ : Type*} [Semiring ℋ] [Algebra L ℋ] {χ : Spec → (ℋ →ₐ[L] L)} {e : Spec → ℋ}
    (he : IsSeparatingHeckeFamily χ e) (π : Spec) : χ π (e π) = 1 := by
  simpa using he π π

/-- Off-diagonal evaluation `χ π (e π') = 0` (`π ≠ π'`) of a separating Hecke family. -/
theorem IsSeparatingHeckeFamily.apply_of_ne [DecidableEq Spec] {L : Type*} [CommSemiring L]
    {ℋ : Type*} [Semiring ℋ] [Algebra L ℋ] {χ : Spec → (ℋ →ₐ[L] L)} {e : Spec → ℋ}
    (he : IsSeparatingHeckeFamily χ e) {π π' : Spec} (hne : π ≠ π') : χ π (e π') = 0 := by
  simpa [hne] using he π π'

/-- A non-injective character family admits no separating Hecke family. -/
theorem not_exists_isSeparatingHeckeFamily_of_not_injective [DecidableEq Spec] {L : Type*}
    [CommSemiring L] [Nontrivial L] {ℋ : Type*} [Semiring ℋ] [Algebra L ℋ]
    {χ : Spec → (ℋ →ₐ[L] L)} (hni : ¬ Function.Injective χ) :
    ¬ ∃ e : Spec → ℋ, IsSeparatingHeckeFamily χ e := by
  rintro ⟨e, he⟩
  rw [Function.Injective] at hni
  push Not at hni
  rcases hni with ⟨π, π', hχeq, hne⟩
  have h1 : χ π (e π) = 1 := he.apply_self π
  have h0 : χ π' (e π) = 0 := he.apply_of_ne hne.symm
  rw [hχeq] at h1
  exact one_ne_zero (h1.symm.trans h0)

variable {L : Type*} [Field L] {ℋ : Type*} [Ring ℋ] [Algebra L ℋ]

/-- Pairwise Lagrange Hecke interpolant `(ψ₁ a - ψ₂ a)⁻¹ • (a - algebraMap L ℋ (ψ₂ a))`. -/
@[expose] def heckePairFactor (ψ₁ ψ₂ : ℋ →ₐ[L] L) (a : ℋ) : ℋ :=
  (ψ₁ a - ψ₂ a)⁻¹ • (a - algebraMap L ℋ (ψ₂ a))

/-- Evaluation of `heckePairFactor` at `ψ₁`. -/
@[simp] theorem map_heckePairFactor_left {ψ₁ ψ₂ : ℋ →ₐ[L] L} {a : ℋ} (ha : ψ₁ a ≠ ψ₂ a) :
    ψ₁ (heckePairFactor ψ₁ ψ₂ a) = 1 := by
  simp [heckePairFactor, smul_eq_mul, inv_mul_cancel₀ (sub_ne_zero.mpr ha)]

/-- Evaluation of `heckePairFactor` at `ψ₂`. -/
@[simp] theorem map_heckePairFactor_right (ψ₁ ψ₂ : ℋ →ₐ[L] L) (a : ℋ) :
    ψ₂ (heckePairFactor ψ₁ ψ₂ a) = 0 := by
  simp [heckePairFactor]

private lemma exists_hecke_vanishing_on_finset (χ : Spec → (ℋ →ₐ[L] L)) (π₀ : Spec)
    (s : Finset Spec) (hs : ∀ π ∈ s, χ π₀ ≠ χ π) :
    ∃ u : ℋ, χ π₀ u = 1 ∧ ∀ π ∈ s, χ π u = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, map_one (χ π₀), ?_⟩
    intro π hπ
    exact False.elim (Finset.notMem_empty π hπ)
  | insert π₁ s' _ ih =>
    rcases ih (fun π hπ ↦ hs π (Finset.mem_insert_of_mem hπ)) with ⟨u, hu₀, hus'⟩
    have hneq : χ π₀ ≠ χ π₁ := hs π₁ (Finset.mem_insert_self π₁ s')
    have hex : ∃ a : ℋ, χ π₀ a ≠ χ π₁ a := by
      by_contra hall
      push Not at hall
      exact hneq (AlgHom.ext hall)
    rcases hex with ⟨a, ha⟩
    let w : ℋ := heckePairFactor (χ π₀) (χ π₁) a
    refine ⟨w * u, ?_, ?_⟩
    · rw [map_mul, map_heckePairFactor_left ha, hu₀, mul_one]
    · intro π hπ
      rcases Finset.mem_insert.mp hπ with rfl | hπs'
      · rw [map_mul, map_heckePairFactor_right, zero_mul]
      · rw [map_mul, hus' π hπs', mul_zero]

/-- **Artin–Lagrange Hecke Separation Theorem**: for any finite index type `Spec` and any injective
family of `L`-algebra characters `χ : Spec → (ℋ →ₐ[L] L)` on an `L`-algebra `ℋ` over a field `L`,
there exist Hecke elements `e : Spec → ℋ` satisfying `χ π (e π') = if π = π' then 1 else 0`. -/
theorem exists_separating_hecke_idempotents [Finite Spec] [DecidableEq Spec]
    {χ : Spec → (ℋ →ₐ[L] L)} (hχ : Function.Injective χ) :
    ∃ e : Spec → ℋ, IsSeparatingHeckeFamily χ e := by
  let _ : Fintype Spec := Fintype.ofFinite Spec
  have hpoint : ∀ π' : Spec,
      ∃ u : ℋ, χ π' u = 1 ∧ ∀ π ∈ Finset.univ.erase π', χ π u = 0 := by
    intro π'
    apply exists_hecke_vanishing_on_finset χ π' (Finset.univ.erase π')
    intro π hπ hEq
    exact (Finset.ne_of_mem_erase hπ).symm (hχ hEq)
  choose e he_one he_zero using hpoint
  refine ⟨e, fun π π' ↦ ?_⟩
  by_cases h : π = π'
  · subst h
    simpa using he_one π
  · simp only [h, ↓reduceIte]
    exact he_zero π' π (Finset.mem_erase.mpr ⟨h, Finset.mem_univ π⟩)

/-- Spectral `L`-linear functional `f ↦ ∑ π : Spec, c π * χ π f`. -/
@[expose] def spectralLinearForm [Fintype Spec] (χ : Spec → (ℋ →ₐ[L] L)) (c : Spec → L) :
    ℋ →ₗ[L] L :=
  ∑ π : Spec, c π • (χ π).toLinearMap

/-- Pointwise evaluation of `spectralLinearForm`. -/
@[simp] theorem spectralLinearForm_apply [Fintype Spec] (χ : Spec → (ℋ →ₐ[L] L)) (c : Spec → L)
    (f : ℋ) :
    spectralLinearForm χ c f = ∑ π : Spec, c π * χ π f := by
  simp [spectralLinearForm, LinearMap.sum_apply, smul_eq_mul]

/-- Evaluating `spectralLinearForm χ c` at a separating Hecke element `e π₀` isolates `c π₀`. -/
theorem spectralLinearForm_apply_separating [Fintype Spec] [DecidableEq Spec]
    {χ : Spec → (ℋ →ₐ[L] L)} {e : Spec → ℋ} (he : IsSeparatingHeckeFamily χ e)
    (c : Spec → L) (π₀ : Spec) :
    spectralLinearForm χ c (e π₀) = c π₀ := by
  rw [spectralLinearForm_apply]
  have hcongr : ∀ π ∈ (Finset.univ : Finset Spec),
      c π * χ π (e π₀) = if π = π₀ then c π₀ else 0 := by
    intro π _
    rw [he π π₀]
    split_ifs with h
    · subst h
      exact mul_one (c π)
    · exact mul_zero (c π)
  rw [Finset.sum_congr rfl hcongr]
  simp

/-- **All-Exponent Isotypic Trace Isolation**. -/
theorem isotypic_family_eq_of_forall_hecke_trace_eq [Fintype Spec]
    {χ : Spec → (ℋ →ₐ[L] L)} (hχ : Function.Injective χ) {a b : Spec → ℕ → L}
    (htrace : ∀ r : ℕ, 1 ≤ r → ∀ f : ℋ,
      (∑ π : Spec, a π r * χ π f) = ∑ π : Spec, b π r * χ π f) :
    ∀ π : Spec, ∀ r : ℕ, 1 ≤ r → a π r = b π r := by
  classical
  rcases exists_separating_hecke_idempotents hχ with ⟨e, he⟩
  intro π₀ r hr
  have hEq := htrace r hr (e π₀)
  have ha : (∑ π : Spec, a π r * χ π (e π₀)) = a π₀ r := by
    rw [← spectralLinearForm_apply]
    exact spectralLinearForm_apply_separating he (fun π ↦ a π r) π₀
  have hb : (∑ π : Spec, b π r * χ π (e π₀)) = b π₀ r := by
    rw [← spectralLinearForm_apply]
    exact spectralLinearForm_apply_separating he (fun π ↦ b π r) π₀
  exact ha.symm.trans (hEq.trans hb)

end HeckeSeparation

private lemma coe_flatten_replicate_ofFn {T : Type*} {n : ℕ} (β : Fin n → T) (m : ℕ) :
    ((List.replicate m (List.ofFn β)).flatten : Multiset T) =
      m • (List.ofFn β : Multiset T) := by
  induction m with
  | zero => simp
  | succ _ ih =>
    rw [List.replicate_succ, List.flatten_cons, ← Multiset.coe_add, ih, succ_nsmul, add_comm]

section SymmetricPolynomials

variable {R : Type*} [CommRing R]

/-- Reverse characteristic (or local Euler `L`-factor) polynomial
`∏ i : Fin n, (1 - C (α i) * X)` of a tuple `α : Fin n → R`. -/
@[expose] noncomputable def invCharPoly {n : ℕ} (α : Fin n → R) : R[X] :=
  ∏ i : Fin n, (1 - C (α i) * X)

/-- Evaluation of `invCharPoly` on the empty tuple. -/
@[simp] theorem invCharPoly_zero (α : Fin 0 → R) : invCharPoly α = 1 := by simp [invCharPoly]

/-- Recursive factorization of `invCharPoly` on `Fin (n + 1)`. -/
theorem invCharPoly_succ {n : ℕ} (α : Fin (n + 1) → R) :
    invCharPoly α = (1 - C (α 0) * X) * invCharPoly (fun i : Fin n ↦ α i.succ) := by
  simp [invCharPoly, Fin.prod_univ_succ]

/-- Monic characteristic polynomial `∏ i : Fin n, (X - C (α i))` of a tuple `α : Fin n → R`. -/
@[expose] noncomputable def monicCharPoly {n : ℕ} (α : Fin n → R) : R[X] :=
  ∏ i : Fin n, (X - C (α i))

/-- The `k`-th elementary symmetric function `∑_{s ⊆ Fin n, |s| = k} ∏_{i ∈ s} α i`. -/
@[expose] def elemSymm {n : ℕ} (α : Fin n → R) (k : ℕ) : R :=
  ∑ s ∈ Finset.univ.powersetCard k, ∏ i ∈ s, α i

/-- Vanishing of `elemSymm α k` for `k > n`. -/
theorem elemSymm_of_gt {n k : ℕ} (α : Fin n → R) (hk : n < k) : elemSymm α k = 0 := by
  have hcard : (Finset.univ : Finset (Fin n)).card < k := by simpa using hk
  simp [elemSymm, Finset.powersetCard_eq_empty.mpr hcard]

/-- Equivalence of `elemSymm α k` with `Multiset.esymm`. -/
theorem elemSymm_eq_multiset_esymm {n : ℕ} (α : Fin n → R) (k : ℕ) :
    elemSymm α k = ((List.ofFn α : Multiset R)).esymm k := by
  rw [← Fin.univ_val_map α, Finset.esymm_map_val, elemSymm]

private lemma elemSymm_succ_succ {n : ℕ} (α : Fin (n + 1) → R) (k : ℕ) :
    elemSymm α (k + 1) =
      elemSymm (fun i : Fin n ↦ α i.succ) (k + 1) +
        α 0 * elemSymm (fun i : Fin n ↦ α i.succ) k := by
  rw [elemSymm_eq_multiset_esymm, elemSymm_eq_multiset_esymm, elemSymm_eq_multiset_esymm,
    List.ofFn_succ]
  change (α 0 ::ₘ (List.ofFn (fun i : Fin n ↦ α i.succ) : Multiset R)).esymm (k + 1) = _
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

/-- The `r`-th Newton power sum `∑ i : Fin n, (α i) ^ r` of a tuple `α : Fin n → R`. -/
@[expose] def powerSum {n : ℕ} (α : Fin n → R) (r : ℕ) : R :=
  ∑ i : Fin n, (α i) ^ r

/-- Evaluation of `powerSum` at `r = 0`. -/
@[simp] theorem powerSum_zero {n : ℕ} (α : Fin n → R) : powerSum α 0 = (n : R) := by simp [powerSum]

/-- Evaluation of `powerSum` at `r = 1`. -/
@[simp] theorem powerSum_one {n : ℕ} (α : Fin n → R) : powerSum α 1 = ∑ i : Fin n, α i := by
  simp [powerSum]

/-- Multiset expression for `powerSum α r`. -/
theorem powerSum_eq_multiset_sum {n : ℕ} (α : Fin n → R) (r : ℕ) :
    powerSum α r = (((List.ofFn α : Multiset R)).map (· ^ r)).sum := by
  simp [powerSum, List.sum_ofFn]

private lemma powerSum_fin_repeat {n : ℕ} (β : Fin n → R) (m r : ℕ) :
    powerSum (Fin.repeat m β) r = (m : R) * powerSum β r := by
  rw [powerSum_eq_multiset_sum, List.ofFn_fin_repeat, coe_flatten_replicate_ofFn,
    Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul, ← powerSum_eq_multiset_sum]

/-- Degree-`(k - 1)` truncated power-sum generating polynomial. -/
@[expose] noncomputable def truncatedPowerSeries {n : ℕ} (α : Fin n → R) (k : ℕ) : R[X] :=
  ∑ m ∈ Finset.range k, C (powerSum α (m + 1)) * X ^ m

/-- Coefficients of `truncatedPowerSeries`. -/
@[simp] theorem coeff_truncatedPowerSeries {n : ℕ} (α : Fin n → R) (k m : ℕ) :
    (truncatedPowerSeries α k).coeff m = if m < k then powerSum α (m + 1) else 0 := by
  rw [truncatedPowerSeries, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < k
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      simp [hbm.symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hm))
  · simp only [hm, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : m ≠ b := fun hEq ↦ hm (hEq ▸ Finset.mem_range.mp hb)
    simp [hne]

/-- **Vieta Coefficient Formula for `invCharPoly`**. -/
@[simp] theorem coeff_invCharPoly {n : ℕ} (α : Fin n → R) (k : ℕ) :
    (invCharPoly α).coeff k = (-1) ^ k * elemSymm α k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [invCharPoly, elemSymm]
    | succ k =>
      rw [invCharPoly_zero, Polynomial.coeff_one, elemSymm_of_gt α (Nat.succ_pos k), mul_zero]
      simp
  | succ n ih =>
    let α' : Fin n → R := fun i ↦ α i.succ
    rw [invCharPoly_succ]
    cases k with
    | zero =>
      rw [Polynomial.mul_coeff_zero, ih α' 0]
      simp [elemSymm]
    | succ k =>
      have hmul : ((1 - C (α 0) * X) * invCharPoly α').coeff (k + 1) =
          (invCharPoly α').coeff (k + 1) - α 0 * (invCharPoly α').coeff k := by
        have hrew : (1 - C (α 0) * X) * invCharPoly α' =
            invCharPoly α' - C (α 0) * (invCharPoly α' * X) := by ring
        rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
      rw [hmul, ih α' (k + 1), ih α' k, elemSymm_succ_succ]
      ring

/-- Multiset product form of `monicCharPoly`. -/
theorem monicCharPoly_eq_multiset_prod {n : ℕ} (α : Fin n → R) :
    monicCharPoly α = (((List.ofFn α : Multiset R)).map (fun t ↦ X - C t)).prod := by
  have hlist : List.map (fun t ↦ X - C t) (List.ofFn α) =
      List.ofFn (fun i : Fin n ↦ X - C (α i)) := by
    rw [List.map_ofFn]
    rfl
  rw [monicCharPoly, ← Fin.prod_ofFn, ← hlist]
  rfl

/-- **Vieta Coefficient Formula for `monicCharPoly`**. -/
theorem coeff_monicCharPoly {n : ℕ} (α : Fin n → R) (k : ℕ) :
    (monicCharPoly α).coeff k = if k ≤ n then (-1) ^ (n - k) * elemSymm α (n - k) else 0 := by
  split_ifs with hk
  · rw [monicCharPoly_eq_multiset_prod, elemSymm_eq_multiset_esymm]
    have hcard : Multiset.card (List.ofFn α : Multiset R) = n := by simp
    have hk' : k ≤ Multiset.card (List.ofFn α : Multiset R) := by simpa [hcard] using hk
    have hv := Multiset.prod_X_sub_C_coeff (List.ofFn α : Multiset R) hk'
    simpa [hcard] using hv
  · push Not at hk
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [monicCharPoly]
    have h1 : (∏ i : Fin n, (X - C (α i))).natDegree ≤
        ∑ i : Fin n, (X - C (α i)).natDegree :=
      Polynomial.natDegree_prod_le Finset.univ (fun i : Fin n ↦ X - C (α i))
    have h2 : ∑ i : Fin n, (X - C (α i)).natDegree ≤ ∑ _i : Fin n, 1 :=
      Finset.sum_le_sum (fun i _ ↦ Polynomial.natDegree_X_sub_C_le (α i))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
    omega

/-- Polynomial reversal maps `monicCharPoly α` to `invCharPoly α`. -/
@[simp] theorem reverse_monicCharPoly {n : ℕ} (α : Fin n → R) :
    (monicCharPoly α).reverse = invCharPoly α := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hdeg : (monicCharPoly α).natDegree = n := by
      rw [monicCharPoly, Polynomial.natDegree_prod_of_monic]
      · simp
      · exact fun i _ ↦ Polynomial.monic_X_sub_C (α i)
    ext k
    rw [Polynomial.coeff_reverse, hdeg, coeff_invCharPoly]
    by_cases hk : k ≤ n
    · rw [Polynomial.revAt_le hk, coeff_monicCharPoly]
      simp [Nat.sub_le n k, Nat.sub_sub_self hk]
    · push Not at hk
      rw [Polynomial.revAt_eq_self_of_lt hk, coeff_monicCharPoly, elemSymm_of_gt α hk, mul_zero]
      simp [not_le_of_gt hk]

/-- Equality of `invCharPoly` is equivalent to equality of `monicCharPoly`. -/
theorem invCharPoly_eq_iff_monicCharPoly_eq {n : ℕ} (α β : Fin n → R) :
    invCharPoly α = invCharPoly β ↔ monicCharPoly α = monicCharPoly β := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← reverse_monicCharPoly α, ← reverse_monicCharPoly β, h]⟩
  ext k
  rw [coeff_monicCharPoly, coeff_monicCharPoly]
  split_ifs with hk
  · simpa [coeff_invCharPoly] using congrArg (fun p : R[X] ↦ p.coeff (n - k)) h
  · rfl

/-- **Formal Logarithmic-Derivative Numerator Identity**. -/
theorem neg_derivative_invCharPoly {n : ℕ} (α : Fin n → R) :
    -Polynomial.derivative (invCharPoly α) =
      ∑ i : Fin n, C (α i) * ∏ j ∈ Finset.univ.erase i, (1 - C (α j) * X) := by
  rw [invCharPoly, Polynomial.derivative_prod_finset, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  have hderiv : Polynomial.derivative (1 - C (α i) * X) = -C (α i) := by simp
  rw [hderiv, mul_comm, neg_mul, neg_neg]

private lemma one_sub_C_mul_X_mul_geom {a : R} (k : ℕ) :
    (1 - C a * X) * (∑ m ∈ Finset.range k, C (a ^ (m + 1)) * X ^ m) =
      C a - C (a ^ (k + 1)) * X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : C a * C (a ^ (k + 1)) = C (a ^ (k + 2)) := by
      rw [← map_mul, ← _root_.pow_succ']
    have hstep : (1 - C a * X) * (C (a ^ (k + 1)) * X ^ k) =
        C (a ^ (k + 1)) * X ^ k - C (a ^ (k + 2)) * X ^ (k + 1) := by
      calc
        (1 - C a * X) * (C (a ^ (k + 1)) * X ^ k)
            = C (a ^ (k + 1)) * X ^ k - (C a * C (a ^ (k + 1))) * (X * X ^ k) := by ring
        _ = C (a ^ (k + 1)) * X ^ k - C (a ^ (k + 2)) * X ^ (k + 1) := by
            rw [hpow, ← _root_.pow_succ']
    rw [hstep]
    ring

/-- **Exact Truncated Logarithmic-Derivative Identity**. -/
theorem invCharPoly_mul_truncatedPowerSeries_eq {n : ℕ} (α : Fin n → R) (k : ℕ) :
    invCharPoly α * truncatedPowerSeries α k =
      -Polynomial.derivative (invCharPoly α) -
        (∑ i : Fin n, C (α i ^ (k + 1)) *
          ∏ j ∈ Finset.univ.erase i, (1 - C (α j) * X)) * X ^ k := by
  have hts : truncatedPowerSeries α k =
      ∑ i : Fin n, ∑ m ∈ Finset.range k, C (α i ^ (m + 1)) * X ^ m := by
    rw [truncatedPowerSeries, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro _ _
    simp [powerSum, map_sum, Finset.sum_mul]
  rw [hts, Finset.mul_sum, neg_derivative_invCharPoly, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let Q : R[X] := ∏ j ∈ Finset.univ.erase i, (1 - C (α j) * X)
  have hfac : invCharPoly α = Q * (1 - C (α i) * X) := by
    rw [invCharPoly, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
  calc
    invCharPoly α * ∑ m ∈ Finset.range k, C (α i ^ (m + 1)) * X ^ m
        = Q * ((1 - C (α i) * X) * ∑ m ∈ Finset.range k, C (α i ^ (m + 1)) * X ^ m) := by
          rw [hfac, mul_assoc]
    _ = Q * (C (α i) - C (α i ^ (k + 1)) * X ^ k) := by rw [one_sub_C_mul_X_mul_geom]
    _ = C (α i) * Q - C (α i ^ (k + 1)) * Q * X ^ k := by ring

/-- **Newton–Girard Recurrence for `invCharPoly`**. -/
theorem newton_girard_invCharPoly {n : ℕ} (α : Fin n → R) (k : ℕ) :
    k • (invCharPoly α).coeff k =
      -∑ r ∈ Finset.Icc 1 k, (invCharPoly α).coeff (k - r) * powerSum α r := by
  cases k with
  | zero => simp
  | succ k =>
    have hpoly := congrArg (fun p : R[X] ↦ p.coeff k)
      (invCharPoly_mul_truncatedPowerSeries_eq α (k + 1))
    have hrhs_rem : (((∑ i : Fin n, C (α i ^ (k + 2)) *
        ∏ j ∈ Finset.univ.erase i, (1 - C (α j) * X)) * X ^ (k + 1)).coeff k) = 0 := by
      have hnotle : ¬ k + 1 ≤ k := Nat.not_le_of_gt (Nat.lt_succ_self k)
      rw [mul_comm, Polynomial.coeff_X_pow_mul']
      simp [hnotle]
    have hrhs : (-Polynomial.derivative (invCharPoly α) -
        (∑ i : Fin n, C (α i ^ (k + 2)) *
          ∏ j ∈ Finset.univ.erase i, (1 - C (α j) * X)) * X ^ (k + 1)).coeff k =
        -((k + 1) • (invCharPoly α).coeff (k + 1)) := by
      rw [Polynomial.coeff_sub, hrhs_rem, sub_zero, Polynomial.coeff_neg,
        Polynomial.coeff_derivative, nsmul_eq_mul, mul_comm]
      push_cast
      rfl
    have hlhs : (invCharPoly α * truncatedPowerSeries α (k + 1)).coeff k =
        ∑ r ∈ Finset.Icc 1 (k + 1), (invCharPoly α).coeff (k + 1 - r) * powerSum α r := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hrange : ∑ j ∈ Finset.range (k + 1),
          (invCharPoly α).coeff j * (truncatedPowerSeries α (k + 1)).coeff (k - j) =
          ∑ j ∈ Finset.range (k + 1),
            (invCharPoly α).coeff j * powerSum α (k - j + 1) := by
        apply Finset.sum_congr rfl
        intro j _
        have hlt : k - j < k + 1 := by omega
        rw [coeff_truncatedPowerSeries]
        simp [hlt]
      rw [hrange]
      refine Finset.sum_bij (fun j _ ↦ k - j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        have hlt : j < k + 1 := Finset.mem_range.mp hj
        rw [Finset.mem_Icc]
        omega
      · intro j₁ hj₁ j₂ hj₂ hEq
        have h1 : j₁ < k + 1 := Finset.mem_range.mp hj₁
        have h2 : j₂ < k + 1 := Finset.mem_range.mp hj₂
        omega
      · intro r hr
        rw [Finset.mem_Icc] at hr
        refine ⟨k + 1 - r, ?_, ?_⟩
        · rw [Finset.mem_range]
          omega
        · omega
      · intro j hj
        have hlt : j < k + 1 := Finset.mem_range.mp hj
        have hsub : k + 1 - (k - j + 1) = j := by omega
        rw [hsub]
    rw [hlhs, hrhs] at hpoly
    have hneg := congrArg Neg.neg hpoly
    simpa [neg_neg] using hneg.symm

end SymmetricPolynomials

section CharZeroRigidity

variable {L : Type*} [Field L] [CharZero L]

private lemma coeff_invCharPoly_eq_of_powerSum_eq {n : ℕ} {α β : Fin n → L}
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ n → powerSum α r = powerSum β r) :
    ∀ k : ℕ, k ≤ n → (invCharPoly α).coeff k = (invCharPoly β).coeff k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkn
    cases k with
    | zero => simp [coeff_invCharPoly, elemSymm]
    | succ m =>
      have hm_pos : ((m + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmul : (m + 1) • (invCharPoly α).coeff (m + 1) =
          (m + 1) • (invCharPoly β).coeff (m + 1) := by
        rw [newton_girard_invCharPoly α (m + 1), newton_girard_invCharPoly β (m + 1)]
        congr 1
        refine Finset.sum_congr rfl (fun r hr ↦ ?_)
        rw [Finset.mem_Icc] at hr
        rw [ih (m + 1 - r) (by omega) (by omega), h r hr.1 (le_trans hr.2 hkn)]
      rw [nsmul_eq_mul, nsmul_eq_mul] at hmul
      exact mul_left_cancel₀ hm_pos hmul

/-- **Characteristic-Zero Reverse Characteristic Polynomial Rigidity**. -/
theorem invCharPoly_eq_of_powerSum_eq {n : ℕ} {α β : Fin n → L}
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ n → powerSum α r = powerSum β r) : invCharPoly α = invCharPoly β := by
  ext k
  by_cases hkn : k ≤ n
  · exact coeff_invCharPoly_eq_of_powerSum_eq h k hkn
  · push Not at hkn
    simp [coeff_invCharPoly, elemSymm_of_gt α hkn, elemSymm_of_gt β hkn]

/-- **Characteristic-Zero Monic Characteristic Polynomial Rigidity**. -/
theorem monicCharPoly_eq_of_powerSum_eq {n : ℕ} {α β : Fin n → L}
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ n → powerSum α r = powerSum β r) :
    monicCharPoly α = monicCharPoly β :=
  (invCharPoly_eq_iff_monicCharPoly_eq α β).mp (invCharPoly_eq_of_powerSum_eq h)

/-- **Characteristic-Zero Eigenvalue/Satake Multiset Rigidity**. -/
theorem multiset_eq_of_powerSum_eq {n : ℕ} {α β : Fin n → L}
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ n → powerSum α r = powerSum β r) :
    (List.ofFn α : Multiset L) = (List.ofFn β : Multiset L) := by
  have hpoly := congrArg Polynomial.roots (monicCharPoly_eq_of_powerSum_eq h)
  rw [monicCharPoly_eq_multiset_prod, monicCharPoly_eq_multiset_prod,
    Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hpoly
  exact hpoly

end CharZeroRigidity

section EndomorphismPowerTrace

universe u v

/-- Basis-independent reverse characteristic polynomial `det(1 - X F | V) = F.charpoly.reverse`. -/
@[expose] noncomputable def endCharPolyRev {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] (F : Module.End R V) : R[X] :=
  F.charpoly.reverse

/-- In any finite `R`-basis `b` of `V`, `endCharPolyRev F` equals
`(LinearMap.toMatrix b b F).charpolyRev`. -/
theorem endCharPolyRev_eq_matrix_charpolyRev {R V ι : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Module.Free R V] [Module.Finite R V] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R V) (F : Module.End R V) :
    endCharPolyRev F = (LinearMap.toMatrix b b F).charpolyRev := by
  rw [endCharPolyRev, ← LinearMap.charpoly_toMatrix F b, Matrix.reverse_charpoly]

private lemma isNilpotent_pow_sub_pow_smul {K : Type u} [Field K] {U : Type v} [AddCommGroup U]
    [Module K U] (T : Module.End K U) (μ : K) (hN : IsNilpotent (T - μ • (1 : Module.End K U)))
    (r : ℕ) : IsNilpotent (T ^ r - (μ ^ r) • (1 : Module.End K U)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrew : T ^ (r + 1) - (μ ^ (r + 1)) • (1 : Module.End K U) =
        T * (T ^ r - (μ ^ r) • 1) + (μ ^ r) • (T - μ • 1) := by
      rw [_root_.pow_succ', _root_.pow_succ', mul_sub, mul_smul_comm, mul_one, smul_sub,
        smul_smul, mul_comm μ (μ ^ r)]
      abel
    rw [hrew]
    have hcomm_T : Commute T (T ^ r - (μ ^ r) • (1 : Module.End K U)) :=
      Commute.sub_right (Commute.pow_right (Commute.refl T) r)
        (Algebra.commute_algebraMap_right (μ ^ r) T)
    have hnil1 : IsNilpotent (T * (T ^ r - (μ ^ r) • (1 : Module.End K U))) :=
      hcomm_T.isNilpotent_mul_left ih
    have hnil2 : IsNilpotent ((μ ^ r) • (T - μ • (1 : Module.End K U))) := by
      have hc : Commute (algebraMap K (Module.End K U) (μ ^ r)) (T - μ • 1) :=
        Algebra.commute_algebraMap_left (μ ^ r) _
      rw [Algebra.smul_def]
      exact hc.isNilpotent_mul_left hN
    have hcomm_sum : Commute (T * (T ^ r - (μ ^ r) • (1 : Module.End K U)))
        ((μ ^ r) • (T - μ • (1 : Module.End K U))) := by
      have hc1 : Commute T (T - μ • (1 : Module.End K U)) :=
        Commute.sub_right (Commute.refl T) (Algebra.commute_algebraMap_right μ T)
      have hc2 : Commute (T ^ r - (μ ^ r) • (1 : Module.End K U))
          (T - μ • (1 : Module.End K U)) :=
        Commute.sub_left (hc1.pow_left r) (Algebra.commute_algebraMap_left (μ ^ r) _)
      exact (hc1.mul_left hc2).smul_right (μ ^ r)
    exact hcomm_sum.isNilpotent_add hnil1 hnil2

private lemma charpoly_eq_X_sub_C_pow_of_isNilpotent {K : Type u} [Field K] {U : Type v}
    [AddCommGroup U] [Module K U] [Module.Finite K U] (T : Module.End K U) (μ : K)
    (hN : IsNilpotent (T - μ • (1 : Module.End K U))) :
    T.charpoly = (X - C μ) ^ Module.finrank K U := by
  have hsub : (T - μ • (1 : Module.End K U)).charpoly = X ^ Module.finrank K U :=
    hN.charpoly_eq_X_pow_finrank
  rw [LinearMap.charpoly_sub_smul] at hsub
  have hcomp := congrArg (fun p : K[X] ↦ p.comp (X - C μ)) hsub
  have hlhs : (T.charpoly.comp (X + C μ)).comp (X - C μ) = T.charpoly := by
    rw [Polynomial.comp_assoc]
    have hlin : (X + C μ).comp (X - C μ) = (X : K[X]) := by simp
    rw [hlin, Polynomial.comp_X]
  have hrhs : ((X : K[X]) ^ Module.finrank K U).comp (X - C μ) =
      (X - C μ) ^ Module.finrank K U := by simp
  exact hlhs.symm.trans (hcomp.trans hrhs)

private lemma prodMap_pow_end {K : Type u} [Field K] {A B : Type v} [AddCommGroup A]
    [Module K A] [AddCommGroup B] [Module K B] (f : Module.End K A) (g : Module.End K B)
    (r : ℕ) : (f.prodMap g) ^ r = (f ^ r).prodMap (g ^ r) := by
  induction r with
  | zero =>
    apply LinearMap.ext
    rintro ⟨_, _⟩
    rfl
  | succ _ ihm =>
    rw [_root_.pow_succ', _root_.pow_succ', _root_.pow_succ', ihm]
    apply LinearMap.ext
    rintro ⟨_, _⟩
    rfl

private lemma conj_pow_end {K : Type u} [Field K] {A B : Type v} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (e : A ≃ₗ[K] B) (f : Module.End K A) (r : ℕ) :
    (e.conj f) ^ r = e.conj (f ^ r) := by
  induction r with
  | zero =>
    apply LinearMap.ext
    intro _
    simp [LinearEquiv.conj_apply]
  | succ _ ihm =>
    rw [_root_.pow_succ', _root_.pow_succ', ihm]
    apply LinearMap.ext
    intro _
    simp [LinearEquiv.conj_apply]

private lemma splits_and_roots_charpoly_pow_aux {L : Type u} [Field L] (r : ℕ) (d : ℕ) :
    ∀ {W : Type v} [AddCommGroup W] [Module L W] [Module.Finite L W],
      Module.finrank L W = d → ∀ (T : Module.End L W), T.charpoly.Splits →
        (T ^ r).charpoly.Splits ∧ (T ^ r).charpoly.roots = T.charpoly.roots.map (· ^ r) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro W _ _ _ hd T hTsplit
    cases d with
    | zero =>
      have h1 : T.charpoly = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero T.charpoly_monic
          (by rw [LinearMap.charpoly_natDegree, hd])
      have h2 : (T ^ r).charpoly = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero (T ^ r).charpoly_monic
          (by rw [LinearMap.charpoly_natDegree, hd])
      rw [h1, h2]
      simp
    | succ d' =>
      have hdeg : T.charpoly.natDegree = d' + 1 := by rw [LinearMap.charpoly_natDegree, hd]
      have hroots_ne : T.charpoly.roots ≠ 0 := hTsplit.roots_ne_zero (by omega)
      obtain ⟨μ, hμmem⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
      have hμroot : T.charpoly.IsRoot μ :=
        (Polynomial.mem_roots T.charpoly_monic.ne_zero).mp hμmem
      let N : Module.End L W := T - μ • 1
      let U : Submodule L W := ⨆ k : ℕ, LinearMap.ker (N ^ k)
      let Q : Submodule L W := ⨅ k : ℕ, LinearMap.range (N ^ k)
      have hUQ : IsCompl U Q := LinearMap.isCompl_iSup_ker_pow_iInf_range_pow N
      have hcommTN : Commute T N :=
        Commute.sub_right (Commute.refl T) (Algebra.commute_algebraMap_right μ T)
      have hTU : ∀ x ∈ U, T x ∈ U := by
        intro x hx
        have hmem : x ∈ N.maxGenEigenspace 0 := by
          simpa [U, ← Module.End.iSup_genEigenspace_eq, Module.End.genEigenspace_nat] using hx
        rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero] at hmem
        rcases hmem with ⟨k, hk⟩
        have hTk : (N ^ k) (T x) = 0 := by
          have hc : ((N ^ k * T) : Module.End L W) x = ((T * N ^ k) : Module.End L W) x :=
            congrFun (congrArg DFunLike.coe (hcommTN.symm.pow_left k).eq) x
          change (N ^ k) (T x) = T ((N ^ k) x) at hc
          rw [hc, hk, map_zero]
        have hmem' : T x ∈ N.maxGenEigenspace 0 := by
          rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
          exact ⟨k, hTk⟩
        simpa [U, ← Module.End.iSup_genEigenspace_eq, Module.End.genEigenspace_nat] using hmem'
      have hTQ : ∀ x ∈ Q, T x ∈ Q := by
        intro x hx
        rw [Submodule.mem_iInf] at hx ⊢
        intro k
        rcases hx k with ⟨y, rfl⟩
        refine ⟨T y, ?_⟩
        have hc : ((N ^ k * T) : Module.End L W) y = ((T * N ^ k) : Module.End L W) y :=
          congrFun (congrArg DFunLike.coe (hcommTN.symm.pow_left k).eq) y
        exact hc
      let TU : Module.End L U := T.restrict hTU
      let TQ : Module.End L Q := T.restrict hTQ
      let e : (U × Q) ≃ₗ[L] W := Submodule.prodEquivOfIsCompl U Q hUQ
      have hconj : TU.prodMap TQ = e.symm.conj T := by
        apply LinearMap.ext
        rintro ⟨_, _⟩
        apply e.injective
        rw [LinearEquiv.conj_apply]
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
        simp [e, TU, TQ, map_add]
      have hconj_pow : (TU ^ r).prodMap (TQ ^ r) = e.symm.conj (T ^ r) := by
        rw [← prodMap_pow_end, hconj, conj_pow_end]
      have hcharT : T.charpoly = TU.charpoly * TQ.charpoly := by
        rw [← e.symm.charpoly_conj T, ← hconj, LinearMap.charpoly_prodMap]
      have hcharTr : (T ^ r).charpoly = (TU ^ r).charpoly * (TQ ^ r).charpoly := by
        rw [← e.symm.charpoly_conj (T ^ r), ← hconj_pow, LinearMap.charpoly_prodMap]
      have hUNil : IsNilpotent (TU - μ • (1 : Module.End L U)) := by
        have hker : ∀ u : U, ∃ k : ℕ, ((TU - μ • (1 : Module.End L U)) ^ k) u = 0 := by
          rintro ⟨x, hx⟩
          have hmem : x ∈ N.maxGenEigenspace 0 := by
            simpa [U, ← Module.End.iSup_genEigenspace_eq, Module.End.genEigenspace_nat] using hx
          rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero] at hmem
          rcases hmem with ⟨k, hk⟩
          refine ⟨k, Subtype.ext ?_⟩
          have hcoe : ∀ m : ℕ, ∀ y : U,
              (((TU - μ • (1 : Module.End L U)) ^ m) y : W) = (N ^ m) y.1 := by
            intro m
            induction m with
            | zero => exact fun _ ↦ rfl
            | succ _ ihm =>
              intro y
              rw [_root_.pow_succ', _root_.pow_succ']
              have hstep : ∀ z : U, ((TU - μ • (1 : Module.End L U)) z : W) = N z.1 := by
                intro z
                simp [TU, N]
              change (((TU - μ • (1 : Module.End L U))
                (((TU - μ • (1 : Module.End L U)) ^ _) y)) : W) = N ((N ^ _) y.1)
              rw [hstep, ihm y]
          rw [hcoe k ⟨x, hx⟩, ZeroMemClass.coe_zero, hk]
        exact (LinearMap.isNilpotent_iff_charpoly _).mpr
          ((LinearMap.charpoly_eq_X_pow_iff _).mpr hker)
      have hTUchar : TU.charpoly = (X - C μ) ^ Module.finrank L U :=
        charpoly_eq_X_sub_C_pow_of_isNilpotent TU μ hUNil
      have hTUrchar : (TU ^ r).charpoly = (X - C (μ ^ r)) ^ Module.finrank L U :=
        charpoly_eq_X_sub_C_pow_of_isNilpotent (TU ^ r) (μ ^ r)
          (isNilpotent_pow_sub_pow_smul TU μ hUNil r)
      have hUeq : U = T.maxGenEigenspace μ := by
        ext x
        simp [U, N, ← Module.End.iSup_genEigenspace_eq, Module.End.genEigenspace_nat]
      have hUpos : 0 < Module.finrank L U := by
        rw [hUeq, LinearMap.finrank_maxGenEigenspace_eq]
        exact (Polynomial.rootMultiplicity_pos T.charpoly_monic.ne_zero).mpr hμroot
      have hsum_dim : Module.finrank L U + Module.finrank L Q = d' + 1 := by
        rw [← Module.finrank_prod, LinearEquiv.finrank_eq e, hd]
      have hTQsplit : TQ.charpoly.Splits := by
        refine hTsplit.of_dvd T.charpoly_monic.ne_zero ⟨TU.charpoly, ?_⟩
        rw [hcharT, mul_comm]
      obtain ⟨hTQrsplit, hTQrroots⟩ := ih (Module.finrank L Q) (by omega) rfl TQ hTQsplit
      have hTUr_splits : (TU ^ r).charpoly.Splits := by
        rw [hTUrchar]
        have hlin : (X - C (μ ^ r)).Splits := by
          rw [sub_eq_add_neg, ← map_neg]
          exact Polynomial.Splits.X_add_C (-μ ^ r)
        exact hlin.pow _
      refine ⟨?_, ?_⟩
      · rw [hcharTr]
        exact hTUr_splits.mul hTQrsplit
      · rw [hcharTr, Polynomial.roots_mul (mul_ne_zero (TU ^ r).charpoly_monic.ne_zero
          (TQ ^ r).charpoly_monic.ne_zero)]
        rw [hcharT, Polynomial.roots_mul (mul_ne_zero TU.charpoly_monic.ne_zero
          TQ.charpoly_monic.ne_zero), Multiset.map_add, hTQrroots]
        rw [hTUchar, hTUrchar, Polynomial.roots_pow, Polynomial.roots_pow,
          Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
        simp [Multiset.map_nsmul]

/-- **Fitting Decomposition Power-Root Theorem**: if `F.charpoly.Splits`, then `(F ^ r).charpoly`
splits and `(F ^ r).charpoly.roots = F.charpoly.roots.map (· ^ r)`. -/
theorem splits_and_roots_charpoly_pow {L : Type u} [Field L] {V : Type v} [AddCommGroup V]
    [Module L V] [Module.Finite L V] (F : Module.End L V) (hsplit : F.charpoly.Splits) (r : ℕ) :
    (F ^ r).charpoly.Splits ∧ (F ^ r).charpoly.roots = F.charpoly.roots.map (· ^ r) :=
  splits_and_roots_charpoly_pow_aux r (Module.finrank L V) rfl F hsplit

/-- **Endomorphism Iterated Power-Trace Formula**. -/
theorem trace_pow_eq_sum_roots_charpoly_of_splits {L : Type u} [Field L] {V : Type v}
    [AddCommGroup V] [Module L V] [Module.Finite L V] (F : Module.End L V)
    (hsplit : F.charpoly.Splits) (r : ℕ) :
    LinearMap.trace L V (F ^ r) = (F.charpoly.roots.map (· ^ r)).sum := by
  obtain ⟨hrsplit, hrroots⟩ := splits_and_roots_charpoly_pow F hsplit r
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits hrsplit, hrroots]

end EndomorphismPowerTrace

/-- **Combined Kottwitz-to-Satake Isotypic Power-Trace Isolation**. -/
theorem isotypic_trace_pow_eq_of_spectral_eq {L Spec : Type*} [Field L] [Fintype Spec]
    {ℋ : Type*} [Ring ℋ] [Algebra L ℋ] {χ : Spec → (ℋ →ₐ[L] L)} (hχ : Function.Injective χ)
    {V : Spec → Type*} [∀ π, AddCommGroup (V π)] [∀ π, Module L (V π)]
    (F : ∀ π, Module.End L (V π)) (m : Spec → ℕ) {n : ℕ} (β : Spec → Fin n → L)
    (hspec : ∀ r : ℕ, 1 ≤ r → ∀ f : ℋ,
      (∑ π : Spec, LinearMap.trace L (V π) ((F π) ^ r) * χ π f) =
        ∑ π : Spec, ((m π : L) * powerSum (β π) r) * χ π f) :
    ∀ π : Spec, ∀ r : ℕ, 1 ≤ r →
      LinearMap.trace L (V π) ((F π) ^ r) = (m π : L) * powerSum (β π) r :=
  isotypic_family_eq_of_forall_hecke_trace_eq hχ hspec

private lemma reverse_pow_of_domain {F : Type*} [Field F] (p : F[X]) (m : ℕ) :
    (p ^ m).reverse = p.reverse ^ m := by
  induction m with
  | zero => simpa using Polynomial.reverse_C (1 : F)
  | succ _ ihm => rw [_root_.pow_succ, Polynomial.reverse_mul_of_domain, ihm, _root_.pow_succ]

section MultiplicityExtraction

variable {L : Type*} [Field L] [CharZero L]

/-- **Multiplicity-Scaled Virtual Eigenvalue Extraction**. -/
theorem roots_charpoly_eq_nsmul_of_trace_pow_eq {V : Type*} [AddCommGroup V] [Module L V]
    [Module.Finite L V] {F : Module.End L V} (hsplit : F.charpoly.Splits) {m n : ℕ}
    {β : Fin n → L} (hcard : Multiset.card F.charpoly.roots = m * n)
    (htrace : ∀ r : ℕ, 1 ≤ r → r ≤ m * n →
      LinearMap.trace L V (F ^ r) = (m : L) * powerSum β r) :
    F.charpoly.roots = m • (List.ofFn β : Multiset L) := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep F.charpoly.roots
  have hlen : l.length = m * n := by
    have hc : Multiset.card (l : Multiset L) = m * n := by simpa [← hl] using hcard
    simpa using hc
  let α : Fin (m * n) → L := fun i ↦ l.get (i.cast hlen.symm)
  have hα_list : List.ofFn α = l := by
    change List.ofFn (fun i : Fin (m * n) ↦ l.get (i.cast hlen.symm)) = l
    rw [← List.ofFn_congr hlen l.get, List.ofFn_get]
  have hα_multiset : (List.ofFn α : Multiset L) = F.charpoly.roots := hα_list ▸ hl
  have hp_eq : ∀ r : ℕ, 1 ≤ r → r ≤ m * n → powerSum α r = powerSum (Fin.repeat m β) r := by
    intro r hr1 hr2
    rw [powerSum_eq_multiset_sum, hα_multiset, ← trace_pow_eq_sum_roots_charpoly_of_splits F
      hsplit r, htrace r hr1 hr2, powerSum_fin_repeat]
  rw [← hα_multiset, multiset_eq_of_powerSum_eq hp_eq, List.ofFn_fin_repeat,
    coe_flatten_replicate_ofFn]

/-- Under the hypotheses of `roots_charpoly_eq_nsmul_of_trace_pow_eq`,
`endCharPolyRev F = (invCharPoly β) ^ m`. -/
theorem endCharPolyRev_eq_invCharPoly_pow_of_trace_pow_eq {V : Type*} [AddCommGroup V]
    [Module L V] [Module.Finite L V] {F : Module.End L V} (hsplit : F.charpoly.Splits) {m n : ℕ}
    {β : Fin n → L} (hcard : Multiset.card F.charpoly.roots = m * n)
    (htrace : ∀ r : ℕ, 1 ≤ r → r ≤ m * n →
      LinearMap.trace L V (F ^ r) = (m : L) * powerSum β r) :
    endCharPolyRev F = (invCharPoly β) ^ m := by
  have hroots := roots_charpoly_eq_nsmul_of_trace_pow_eq hsplit hcard htrace
  have hchar : F.charpoly = (monicCharPoly β) ^ m := by
    rw [hsplit.eq_prod_roots_of_monic F.charpoly_monic, hroots, Multiset.map_nsmul,
      Multiset.prod_nsmul, ← monicCharPoly_eq_multiset_prod]
  rw [endCharPolyRev, hchar, reverse_pow_of_domain, reverse_monicCharPoly]

/-- Matrix form `det(1 - X M_b(F)) = (invCharPoly β) ^ m` in any `L`-basis `b`. -/
theorem matrix_charpolyRev_eq_invCharPoly_pow_of_trace_pow_eq {V ι : Type*} [AddCommGroup V]
    [Module L V] [Module.Finite L V] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι L V)
    {F : Module.End L V} (hsplit : F.charpoly.Splits) {m n : ℕ} {β : Fin n → L}
    (hdim : Fintype.card ι = m * n)
    (htrace : ∀ r : ℕ, 1 ≤ r → LinearMap.trace L V (F ^ r) = (m : L) * ∑ j : Fin n, (β j) ^ r) :
    (LinearMap.toMatrix b b F).charpolyRev = (invCharPoly β) ^ m := by
  have hcard : Multiset.card F.charpoly.roots = m * n := by
    rw [← hsplit.natDegree_eq_card_roots, LinearMap.charpoly_natDegree,
      Module.finrank_eq_card_basis b, hdim]
  rw [← endCharPolyRev_eq_matrix_charpolyRev b F]
  exact endCharPolyRev_eq_invCharPoly_pow_of_trace_pow_eq hsplit hcard (fun r hr1 _ ↦ htrace r hr1)

/-- **Satake Multiset Uniqueness at Positive Multiplicity**. -/
theorem satake_multiset_unique_of_multiplicity_trace_eq {V : Type*} [AddCommGroup V] [Module L V]
    (F : Module.End L V) {m n : ℕ} (hm : 0 < m) {β β' : Fin n → L}
    (hβ : ∀ r : ℕ, 1 ≤ r → r ≤ n → LinearMap.trace L V (F ^ r) = (m : L) * powerSum β r)
    (hβ' : ∀ r : ℕ, 1 ≤ r → r ≤ n → LinearMap.trace L V (F ^ r) = (m : L) * powerSum β' r) :
    (List.ofFn β : Multiset L) = (List.ofFn β' : Multiset L) ∧
      invCharPoly β = invCharPoly β' := by
  have hm_ne : (m : L) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hp : ∀ r : ℕ, 1 ≤ r → r ≤ n → powerSum β r = powerSum β' r := fun r hr1 hr2 ↦
    mul_left_cancel₀ hm_ne ((hβ r hr1 hr2).symm.trans (hβ' r hr1 hr2))
  exact ⟨multiset_eq_of_powerSum_eq hp, invCharPoly_eq_of_powerSum_eq hp⟩

end MultiplicityExtraction

section Fin3HeckeWitness

/-- Three distinct Hecke eigenvalues `![1, 2, 4] : Fin 3 → ℚ` for the polynomial Hecke witness. -/
@[expose] def heckeEigenvalFin3 : Fin 3 → ℚ := ![1, 2, 4]

/-- Three evaluation Hecke characters `χ_i = aeval (heckeEigenvalFin3 i) : ℚ[X] →ₐ[ℚ] ℚ`. -/
@[expose] noncomputable def heckeCharFin3 (i : Fin 3) : ℚ[X] →ₐ[ℚ] ℚ :=
  Polynomial.aeval (heckeEigenvalFin3 i)

/-- Explicit quadratic Lagrange Hecke idempotent polynomials `e₀, e₁, e₂ ∈ ℚ[X]` for `(1, 2, 4)`. -/
@[expose] noncomputable def lagrangeHeckeFin3 : Fin 3 → ℚ[X]
  | 0 => C (1 / 3 : ℚ) * (X - C 2) * (X - C 4)
  | 1 => C (-1 / 2 : ℚ) * (X - C 1) * (X - C 4)
  | 2 => C (1 / 6 : ℚ) * (X - C 1) * (X - C 2)

/-- **Witness (`Fin 3` Hecke Separation)**: `heckeCharFin3` is injective and `lagrangeHeckeFin3`
is an explicit separating Hecke family. -/
theorem isSeparatingHeckeFamily_fin3_diag :
    Function.Injective heckeCharFin3 ∧
      IsSeparatingHeckeFamily heckeCharFin3 lagrangeHeckeFin3 := by
  have hsep : IsSeparatingHeckeFamily heckeCharFin3 lagrangeHeckeFin3 := by
    intro i j
    fin_cases i
    all_goals fin_cases j
    all_goals
      simp only [heckeCharFin3, heckeEigenvalFin3, lagrangeHeckeFin3, Polynomial.aeval_mul,
        Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      norm_num
  refine ⟨?_, hsep⟩
  intro i j hij
  by_contra hne
  have h1 : heckeCharFin3 i (lagrangeHeckeFin3 i) = 1 := hsep.apply_self i
  have h0 : heckeCharFin3 j (lagrangeHeckeFin3 i) = 0 := hsep.apply_of_ne (Ne.symm hne)
  rw [hij] at h1
  exact one_ne_zero (h1.symm.trans h0)

/-- **Sharpness Counterexample (`Fin 3` Non-Injective Hecke Family)**: `(1, 2, 1)` admits no
separating Hecke family. -/
theorem not_exists_isSeparatingHeckeFamily_fin3_counterexample :
    let χ' : Fin 3 → (ℚ[X] →ₐ[ℚ] ℚ) := fun i ↦ Polynomial.aeval (![1, 2, (1 : ℚ)] i)
    (¬ ∃ e : Fin 3 → ℚ[X], IsSeparatingHeckeFamily χ' e) ∧
      (![1, 0, (0 : ℚ)] ≠ ![0, 0, (1 : ℚ)]) ∧
      ∀ f : ℚ[X], spectralLinearForm χ' ![1, 0, 0] f = spectralLinearForm χ' ![0, 0, 1] f := by
  dsimp only
  refine ⟨?_, ?_, fun f ↦ by simp [spectralLinearForm_apply, Fin.sum_univ_three]⟩
  · apply not_exists_isSeparatingHeckeFamily_of_not_injective
    intro hinj
    have hidx : (0 : Fin 3) = 2 :=
      hinj (rfl : (Polynomial.aeval (![1, 2, (1 : ℚ)] 0) : ℚ[X] →ₐ[ℚ] ℚ) =
        Polynomial.aeval (![1, 2, (1 : ℚ)] 2))
    exact absurd hidx (by decide)
  · intro hEq
    have h0 := congrFun hEq 0
    norm_num at h0

end Fin3HeckeWitness

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.NewtonTrace

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

namespace NewtonTraceRigidity
export PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.NewtonTrace (
  IsSeparatingHeckeFamily isSeparatingHeckeFamily_iff
  not_exists_isSeparatingHeckeFamily_of_not_injective
  heckePairFactor map_heckePairFactor_left map_heckePairFactor_right
  exists_separating_hecke_idempotents spectralLinearForm spectralLinearForm_apply
  spectralLinearForm_apply_separating isotypic_family_eq_of_forall_hecke_trace_eq
  invCharPoly invCharPoly_zero invCharPoly_succ monicCharPoly
  elemSymm elemSymm_of_gt elemSymm_eq_multiset_esymm
  powerSum powerSum_zero powerSum_one powerSum_eq_multiset_sum
  truncatedPowerSeries coeff_truncatedPowerSeries coeff_invCharPoly
  monicCharPoly_eq_multiset_prod coeff_monicCharPoly reverse_monicCharPoly
  invCharPoly_eq_iff_monicCharPoly_eq neg_derivative_invCharPoly
  invCharPoly_mul_truncatedPowerSeries_eq newton_girard_invCharPoly
  invCharPoly_eq_of_powerSum_eq monicCharPoly_eq_of_powerSum_eq multiset_eq_of_powerSum_eq
  endCharPolyRev endCharPolyRev_eq_matrix_charpolyRev
  splits_and_roots_charpoly_pow trace_pow_eq_sum_roots_charpoly_of_splits
  isotypic_trace_pow_eq_of_spectral_eq
  roots_charpoly_eq_nsmul_of_trace_pow_eq
  endCharPolyRev_eq_invCharPoly_pow_of_trace_pow_eq
  matrix_charpolyRev_eq_invCharPoly_pow_of_trace_pow_eq
  satake_multiset_unique_of_multiplicity_trace_eq
  heckeEigenvalFin3 heckeCharFin3 lagrangeHeckeFin3
  isSeparatingHeckeFamily_fin3_diag not_exists_isSeparatingHeckeFamily_fin3_counterexample
)
namespace IsSeparatingHeckeFamily
export
  NewtonTrace.IsSeparatingHeckeFamily (
    apply_self apply_of_ne
  )
end IsSeparatingHeckeFamily
end NewtonTraceRigidity

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
