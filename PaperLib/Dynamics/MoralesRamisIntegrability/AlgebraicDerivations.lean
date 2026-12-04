module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Derivations on Finitely Generated Extensions and Algebraic Varieties

Characteristic-zero derivation extension lemmas over $\mathbb{C}$ and their consequence that a
polynomial whose differential vanishes on the Zariski tangent space at every point of an
irreducible affine variety over $\mathbb{C}$ is constant on that variety.

## Main declarations

- `Dynamics.exists_derivation_of_algIndep`: over $\mathbb{C}$, any finitely generated field
  extension admits a $\mathbb{C}$-derivation taking prescribed values on a finite algebraically
  independent family.
- `Dynamics.aeval_eq_const_of_pderiv_vanish`: a polynomial whose differential vanishes on the
  Zariski tangent space at every point of the zero locus of a prime ideal $P \subset
  \mathbb{C}[x_\sigma]$ is constant on the zero locus of $P$.
-/

@[expose] public section

namespace Dynamics

section CharZeroDerivations

private noncomputable def coeffDeriv {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α : K) (p : Polynomial E) : K :=
  p.sum fun k c ↦ D c * α ^ k

private lemma coeffDeriv_zero {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α : K) :
    coeffDeriv D α 0 = 0 := by
  simp [coeffDeriv]

private lemma coeffDeriv_C {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α : K) (c : E) :
    coeffDeriv D α (Polynomial.C c) = D c := by
  simp [coeffDeriv, Polynomial.sum_C_index]

private lemma coeffDeriv_monomial {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α : K) (n : ℕ) (c : E) :
    coeffDeriv D α (Polynomial.monomial n c) = D c * α ^ n := by
  simp [coeffDeriv, Polynomial.sum_monomial_index]

private lemma coeffDeriv_X {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α : K) :
    coeffDeriv D α Polynomial.X = 0 := by
  rw [← Polynomial.monomial_one_one_eq_X, coeffDeriv_monomial, D.map_one_eq_zero, zero_mul]

private lemma coeffDeriv_add {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α : K) (p q : Polynomial E) :
    coeffDeriv D α (p + q) = coeffDeriv D α p + coeffDeriv D α q := by
  unfold coeffDeriv
  rw [Polynomial.sum_def, Polynomial.sum_def, Polynomial.sum_def]
  have hp : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
  have hq : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
  have hpq : (p + q).support ⊆ p.support ∪ q.support := Polynomial.support_add
  rw [Finset.sum_subset hpq (fun k _ hk ↦ by
        rw [Polynomial.notMem_support_iff.mp hk, map_zero, zero_mul]),
    Finset.sum_subset hp (fun k _ hk ↦ by
      rw [Polynomial.notMem_support_iff.mp hk, map_zero, zero_mul]),
    Finset.sum_subset hq (fun k _ hk ↦ by
      rw [Polynomial.notMem_support_iff.mp hk, map_zero, zero_mul]),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_add, map_add, add_mul]

private lemma coeffDeriv_mul {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α : K) (p q : Polynomial E) :
    coeffDeriv D α (p * q) =
      Polynomial.aeval α p * coeffDeriv D α q + Polynomial.aeval α q * coeffDeriv D α p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [add_mul, coeffDeriv_add, coeffDeriv_add, map_add, hp₁, hp₂]
    ring
  | monomial n a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      rw [mul_add, coeffDeriv_add, coeffDeriv_add, map_add, hq₁, hq₂]
      ring
    | monomial m b =>
      rw [Polynomial.monomial_mul_monomial, coeffDeriv_monomial, coeffDeriv_monomial,
        coeffDeriv_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        D.leibniz a b, Algebra.smul_def, Algebra.smul_def, pow_add]
      ring

private noncomputable def polyDerivMap {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α w : K) (p : Polynomial E) : K :=
  coeffDeriv D α p + Polynomial.aeval α p.derivative * w

private lemma polyDerivMap_zero {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α w : K) :
    polyDerivMap D α w 0 = 0 := by
  simp [polyDerivMap, coeffDeriv_zero]

private lemma polyDerivMap_C {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α w : K) (c : E) :
    polyDerivMap D α w (Polynomial.C c) = D c := by
  simp [polyDerivMap, coeffDeriv_C]

private lemma polyDerivMap_one {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α w : K) :
    polyDerivMap D α w 1 = 0 := by
  rw [← Polynomial.C_1, polyDerivMap_C, D.map_one_eq_zero]

private lemma polyDerivMap_X {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α w : K) :
    polyDerivMap D α w Polynomial.X = w := by
  simp [polyDerivMap, coeffDeriv_X]

private lemma polyDerivMap_add {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α w : K) (p q : Polynomial E) :
    polyDerivMap D α w (p + q) = polyDerivMap D α w p + polyDerivMap D α w q := by
  simp only [polyDerivMap, coeffDeriv_add, map_add]
  ring

private lemma polyDerivMap_neg {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α w : K) (p : Polynomial E) :
    polyDerivMap D α w (-p) = -polyDerivMap D α w p := by
  have h := polyDerivMap_add D α w p (-p)
  rw [add_neg_cancel, polyDerivMap_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma polyDerivMap_sub {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α w : K) (p q : Polynomial E) :
    polyDerivMap D α w (p - q) = polyDerivMap D α w p - polyDerivMap D α w q := by
  rw [sub_eq_add_neg, polyDerivMap_add, polyDerivMap_neg, sub_eq_add_neg]

private lemma polyDerivMap_mul {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α w : K) (p q : Polynomial E) :
    polyDerivMap D α w (p * q) =
      Polynomial.aeval α p * polyDerivMap D α w q +
        Polynomial.aeval α q * polyDerivMap D α w p := by
  simp only [polyDerivMap, coeffDeriv_mul, Polynomial.derivative_mul, map_add, map_mul]
  ring

private lemma exists_poly_div_of_mem_adjoin_simple {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} {α : K} {x : K}
    (hx : x ∈ (IntermediateField.adjoin E ({α} : Set K)).restrictScalars ℂ) :
    ∃ p : Polynomial E × Polynomial E,
      Polynomial.aeval α p.2 ≠ 0 ∧ x = Polynomial.aeval α p.1 / Polynomial.aeval α p.2 := by
  have hx' : x ∈ IntermediateField.adjoin E ({α} : Set K) := hx
  rw [IntermediateField.mem_adjoin_simple_iff] at hx'
  rcases hx' with ⟨r, s, hrs⟩
  by_cases hs : Polynomial.aeval α s = 0
  · refine ⟨(0, 1), by simp, ?_⟩
    simp [hrs, hs]
  · exact ⟨(r, s), hs, hrs⟩

private lemma extend_derivation_simple {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) {α w : K}
    (hcompat : ∀ p : Polynomial E, Polynomial.aeval α p = 0 → polyDerivMap D α w p = 0) :
    ∃ D' : Derivation ℂ ((IntermediateField.adjoin E ({α} : Set K)).restrictScalars ℂ) K,
      (∀ e : E, D' ⟨e.1, IntermediateField.algebraMap_mem _ e⟩ = D e) ∧
      D' ⟨α, IntermediateField.mem_adjoin_simple_self E α⟩ = w := by
  let E' : IntermediateField ℂ K := (IntermediateField.adjoin E ({α} : Set K)).restrictScalars ℂ
  let rep : E' → Polynomial E × Polynomial E :=
    fun x ↦ Classical.choose (exists_poly_div_of_mem_adjoin_simple x.2)
  have hrep_ne : ∀ x : E', Polynomial.aeval α (rep x).2 ≠ 0 :=
    fun x ↦ (Classical.choose_spec (exists_poly_div_of_mem_adjoin_simple x.2)).1
  have hrep_eq : ∀ x : E', (x : K) =
      Polynomial.aeval α (rep x).1 / Polynomial.aeval α (rep x).2 :=
    fun x ↦ (Classical.choose_spec (exists_poly_div_of_mem_adjoin_simple x.2)).2
  let val : Polynomial E → Polynomial E → K := fun r s ↦
    (polyDerivMap D α w r * Polynomial.aeval α s -
      Polynomial.aeval α r * polyDerivMap D α w s) / (Polynomial.aeval α s) ^ 2
  have hval_eq : ∀ (r₁ s₁ r₂ s₂ : Polynomial E),
      Polynomial.aeval α s₁ ≠ 0 → Polynomial.aeval α s₂ ≠ 0 →
      Polynomial.aeval α r₁ / Polynomial.aeval α s₁ =
        Polynomial.aeval α r₂ / Polynomial.aeval α s₂ →
      val r₁ s₁ = val r₂ s₂ := by
    intro r₁ s₁ r₂ s₂ hs₁ hs₂ heq
    have hcross : Polynomial.aeval α r₁ * Polynomial.aeval α s₂ =
        Polynomial.aeval α r₂ * Polynomial.aeval α s₁ := by
      rwa [div_eq_div_iff hs₁ hs₂] at heq
    have hzero : Polynomial.aeval α (r₁ * s₂ - r₂ * s₁) = 0 := by
      simp only [map_sub, map_mul, hcross, sub_self]
    have hDzero := hcompat (r₁ * s₂ - r₂ * s₁) hzero
    rw [polyDerivMap_sub, polyDerivMap_mul, polyDerivMap_mul] at hDzero
    simp only [val]
    rw [div_eq_div_iff (pow_ne_zero 2 hs₁) (pow_ne_zero 2 hs₂)]
    linear_combination
      Polynomial.aeval α s₁ * Polynomial.aeval α s₂ * hDzero -
        (polyDerivMap D α w s₁ * Polynomial.aeval α s₂ +
          polyDerivMap D α w s₂ * Polynomial.aeval α s₁) * hcross
  let f : E' → K := fun x ↦ val (rep x).1 (rep x).2
  have hf_eq : ∀ (x : E') (r s : Polynomial E),
      Polynomial.aeval α s ≠ 0 → (x : K) = Polynomial.aeval α r / Polynomial.aeval α s →
      f x = val r s := by
    intro x r s hs hxeq
    exact hval_eq (rep x).1 (rep x).2 r s (hrep_ne x) hs ((hrep_eq x).symm.trans hxeq)
  have hf_add : ∀ x y : E', f (x + y) = f x + f y := by
    intro x y
    set r₁ := (rep x).1; set s₁ := (rep x).2
    set r₂ := (rep y).1; set s₂ := (rep y).2
    have hs₁ : Polynomial.aeval α s₁ ≠ 0 := hrep_ne x
    have hs₂ : Polynomial.aeval α s₂ ≠ 0 := hrep_ne y
    have hx_eq : (x : K) = Polynomial.aeval α r₁ / Polynomial.aeval α s₁ := hrep_eq x
    have hy_eq : (y : K) = Polynomial.aeval α r₂ / Polynomial.aeval α s₂ := hrep_eq y
    have hs₁₂ : Polynomial.aeval α (s₁ * s₂) ≠ 0 := by
      rw [map_mul]; exact mul_ne_zero hs₁ hs₂
    have hxy : ((x + y : E') : K) =
        Polynomial.aeval α (r₁ * s₂ + r₂ * s₁) / Polynomial.aeval α (s₁ * s₂) := by
      change (x : K) + (y : K) = _
      rw [hx_eq, hy_eq, map_add, map_mul, map_mul, map_mul]
      field_simp [hs₁, hs₂]
    rw [hf_eq (x + y) (r₁ * s₂ + r₂ * s₁) (s₁ * s₂) hs₁₂ hxy]
    change val (r₁ * s₂ + r₂ * s₁) (s₁ * s₂) = val r₁ s₁ + val r₂ s₂
    simp only [val, polyDerivMap_add, polyDerivMap_mul, map_add, map_mul]
    field_simp [hs₁, hs₂]
    ring
  have hf_smul : ∀ (c : ℂ) (x : E'), f (c • x) = c • f x := by
    intro c x
    set r := (rep x).1; set s := (rep x).2
    have hs : Polynomial.aeval α s ≠ 0 := hrep_ne x
    have hx_eq : (x : K) = Polynomial.aeval α r / Polynomial.aeval α s := hrep_eq x
    have hcx : ((c • x : E') : K) =
        Polynomial.aeval α (Polynomial.C (algebraMap ℂ E c) * r) / Polynomial.aeval α s := by
      change c • (x : K) = _
      rw [hx_eq, map_mul, Polynomial.aeval_C, Algebra.smul_def,
        IsScalarTower.algebraMap_apply ℂ E K, mul_div_assoc]
    rw [hf_eq (c • x) (Polynomial.C (algebraMap ℂ E c) * r) s hs hcx]
    change val (Polynomial.C (algebraMap ℂ E c) * r) s = c • val r s
    simp only [val, polyDerivMap_mul, polyDerivMap_C, D.map_algebraMap, map_mul,
      Polynomial.aeval_C, Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ E K]
    field_simp [hs]
    ring
  have hf_one : f 1 = 0 := by
    rw [hf_eq 1 1 1 (by simp) (by simp)]
    simp [val, polyDerivMap_one]
  have hf_leibniz : ∀ x y : E', f (x * y) = x • f y + y • f x := by
    intro x y
    set r₁ := (rep x).1; set s₁ := (rep x).2
    set r₂ := (rep y).1; set s₂ := (rep y).2
    have hs₁ : Polynomial.aeval α s₁ ≠ 0 := hrep_ne x
    have hs₂ : Polynomial.aeval α s₂ ≠ 0 := hrep_ne y
    have hx_eq : (x : K) = Polynomial.aeval α r₁ / Polynomial.aeval α s₁ := hrep_eq x
    have hy_eq : (y : K) = Polynomial.aeval α r₂ / Polynomial.aeval α s₂ := hrep_eq y
    have hs₁₂ : Polynomial.aeval α (s₁ * s₂) ≠ 0 := by
      rw [map_mul]; exact mul_ne_zero hs₁ hs₂
    have hxy : ((x * y : E') : K) =
        Polynomial.aeval α (r₁ * r₂) / Polynomial.aeval α (s₁ * s₂) := by
      change (x : K) * (y : K) = _
      rw [hx_eq, hy_eq, map_mul, map_mul]
      field_simp [hs₁, hs₂]
    rw [hf_eq (x * y) (r₁ * r₂) (s₁ * s₂) hs₁₂ hxy]
    change val (r₁ * r₂) (s₁ * s₂) = (x : K) * val r₂ s₂ + (y : K) * val r₁ s₁
    rw [hx_eq, hy_eq]
    simp only [val, polyDerivMap_mul, map_mul]
    field_simp [hs₁, hs₂]
    ring
  let D' : Derivation ℂ E' K :=
    { toFun := f
      map_add' := hf_add
      map_smul' := hf_smul
      map_one_eq_zero' := hf_one
      leibniz' := hf_leibniz }
  refine ⟨D', ?_, ?_⟩
  · intro e
    change f ⟨e.1, IntermediateField.algebraMap_mem _ e⟩ = D e
    rw [hf_eq ⟨e.1, IntermediateField.algebraMap_mem _ e⟩ (Polynomial.C e) 1 (by simp) (by simp)]
    simp [val, polyDerivMap_C, polyDerivMap_one]
  · change f ⟨α, IntermediateField.mem_adjoin_simple_self E α⟩ = w
    rw [hf_eq ⟨α, IntermediateField.mem_adjoin_simple_self E α⟩ Polynomial.X 1 (by simp) (by simp)]
    simp [val, polyDerivMap_X, polyDerivMap_one]

private lemma extend_derivation_transcendental {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) {α : K}
    (htr : Transcendental E α) (w : K) :
    ∃ D' : Derivation ℂ ((IntermediateField.adjoin E ({α} : Set K)).restrictScalars ℂ) K,
      (∀ e : E, D' ⟨e.1, IntermediateField.algebraMap_mem _ e⟩ = D e) ∧
      D' ⟨α, IntermediateField.mem_adjoin_simple_self E α⟩ = w := by
  refine extend_derivation_simple D fun p hp ↦ ?_
  have hp0 : p = 0 := by
    by_contra hne
    exact htr ⟨p, hne, hp⟩
  rw [hp0, polyDerivMap_zero]

private lemma aeval_minpoly_derivative_ne_zero {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} {α : K} (halg : IsAlgebraic E α) :
    Polynomial.aeval α (minpoly E α).derivative ≠ 0 := by
  set m := minpoly E α
  have hint : IsIntegral E α := halg.isIntegral
  have hmon : m.Monic := minpoly.monic hint
  have hdeg_pos : 0 < m.natDegree := minpoly.natDegree_pos hint
  have hdeg_ne : m.natDegree ≠ 0 := hdeg_pos.ne'
  have hderiv_ne : m.derivative ≠ 0 := by
    intro h0
    have hc : m.derivative.coeff (m.natDegree - 1) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg_pos, ← Polynomial.leadingCoeff,
      hmon.leadingCoeff, one_mul] at hc
    have hc1 : ((m.natDegree - 1 + 1 : ℕ) : E) = 0 := by simpa using hc
    rw [Nat.sub_add_cancel hdeg_pos] at hc1
    have hcast : ((m.natDegree : ℕ) : E) = algebraMap ℂ E (m.natDegree : ℂ) := by
      simp
    rw [hcast] at hc1
    have hc' : (m.natDegree : ℂ) = 0 :=
      (algebraMap ℂ E).injective (hc1.trans (map_zero (algebraMap ℂ E)).symm)
    exact hdeg_ne (Nat.cast_eq_zero.mp hc')
  intro haev
  have hdvd : m ∣ m.derivative := minpoly.dvd E α haev
  have hle : m.natDegree ≤ m.derivative.natDegree := Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
  exact not_lt_of_ge hle (Polynomial.natDegree_derivative_lt hdeg_ne)

private lemma extend_derivation_algebraic {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) {α : K} (halg : IsAlgebraic E α) :
    ∃ D' : Derivation ℂ ((IntermediateField.adjoin E ({α} : Set K)).restrictScalars ℂ) K,
      ∀ e : E, D' ⟨e.1, IntermediateField.algebraMap_mem _ e⟩ = D e := by
  set m := minpoly E α
  have hder_ne : Polynomial.aeval α m.derivative ≠ 0 := aeval_minpoly_derivative_ne_zero halg
  set w : K := -(coeffDeriv D α m) / Polynomial.aeval α m.derivative
  have hm_deriv : polyDerivMap D α w m = 0 := by
    simp only [polyDerivMap, w]
    rw [mul_div_cancel₀ _ hder_ne, add_neg_cancel]
  obtain ⟨D', hD', -⟩ := extend_derivation_simple D (w := w) fun p hp ↦ by
    obtain ⟨q, rfl⟩ := minpoly.dvd E α hp
    rw [polyDerivMap_mul, minpoly.aeval E α, hm_deriv, zero_mul, mul_zero, add_zero]
  exact ⟨D', hD'⟩

private lemma extend_derivation_any {K : Type*} [Field K] [Algebra ℂ K]
    {E : IntermediateField ℂ K} (D : Derivation ℂ E K) (α : K) :
    ∃ D' : Derivation ℂ ((IntermediateField.adjoin E ({α} : Set K)).restrictScalars ℂ) K,
      ∀ e : E, D' ⟨e.1, IntermediateField.algebraMap_mem _ e⟩ = D e := by
  by_cases h : IsAlgebraic E α
  · exact extend_derivation_algebraic D h
  · obtain ⟨D', hD', -⟩ := extend_derivation_transcendental D h 0
    exact ⟨D', hD'⟩

private lemma transcendental_intermediateField_adjoin_of_algebra_adjoin
    {K : Type*} [Field K] [Algebra ℂ K] {S : Set K} {α : K}
    (htr : Transcendental (Algebra.adjoin ℂ S) α) :
    Transcendental (IntermediateField.adjoin ℂ S) α := by
  rintro ⟨p, hp0, hpaev⟩
  have hdiv : ∀ k : ℕ, ∃ ab : Algebra.adjoin ℂ S × Algebra.adjoin ℂ S,
      (ab.2 : K) ≠ 0 ∧ ((p.coeff k : IntermediateField.adjoin ℂ S) : K) =
        (ab.1 : K) / (ab.2 : K) := by
    intro k
    have hmem : ((p.coeff k : IntermediateField.adjoin ℂ S) : K) ∈ IntermediateField.adjoin ℂ S :=
      (p.coeff k).2
    rw [IntermediateField.mem_adjoin_iff_div] at hmem
    rcases hmem with ⟨a, ha, b, hb, hab⟩
    by_cases hb0 : b = 0
    · refine ⟨(0, 1), by simp, ?_⟩
      simp [hab, hb0]
    · exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hb0, hab⟩
  choose ab hab_ne hab_eq using hdiv
  let a : ℕ → Algebra.adjoin ℂ S := fun k ↦ (ab k).1
  let b : ℕ → Algebra.adjoin ℂ S := fun k ↦ (ab k).2
  let B : Algebra.adjoin ℂ S := ∏ k ∈ p.support, b k
  have hB_coe : (B : K) = ∏ k ∈ p.support, (b k : K) := by
    simp [B]
  have hB_ne : (B : K) ≠ 0 := by
    rw [hB_coe]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hab_ne k
  let q : Polynomial (Algebra.adjoin ℂ S) :=
    ∑ k ∈ p.support, Polynomial.monomial k (a k * ∏ j ∈ p.support.erase k, b j)
  have hq_coeff_raw : ∀ k ∈ p.support,
      q.coeff k = a k * ∏ j ∈ p.support.erase k, b j := by
    intro k hk
    have hsum : q.coeff k = ∑ i ∈ p.support,
        (Polynomial.monomial i (a i * ∏ j ∈ p.support.erase i, b j)).coeff k := by
      simp [q]
    rw [hsum, Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Polynomial.coeff_monomial, hik]
    · intro hnk; exact (hnk hk).elim
  have hq_coeff : ∀ k ∈ p.support,
      ((q.coeff k : Algebra.adjoin ℂ S) : K) = (B : K) * ((p.coeff k : _) : K) := by
    intro k hk
    rw [hq_coeff_raw k hk]
    have hprod_coe : ((a k * ∏ j ∈ p.support.erase k, b j : Algebra.adjoin ℂ S) : K) =
        (a k : K) * ∏ j ∈ p.support.erase k, (b j : K) := by
      rw [Subalgebra.coe_mul]
      congr 1
      exact map_prod (Algebra.adjoin ℂ S).val b (p.support.erase k)
    rw [hprod_coe, hB_coe, hab_eq k, ← Finset.mul_prod_erase p.support (fun j ↦ (b j : K)) hk]
    field_simp [hab_ne k]
    dsimp [a, b]
    ring
  have hq_ne : q ≠ 0 := by
    have hsupp : p.support.Nonempty := Polynomial.support_nonempty.mpr hp0
    rcases hsupp with ⟨k, hk⟩
    intro hq0
    have hc0 : ((q.coeff k : Algebra.adjoin ℂ S) : K) = 0 := by
      rw [hq0, Polynomial.coeff_zero]; rfl
    rw [hq_coeff k hk] at hc0
    have hpk_ne : ((p.coeff k : IntermediateField.adjoin ℂ S) : K) ≠ 0 := by
      intro h0
      exact (Polynomial.mem_support_iff.mp hk) (Subtype.ext h0)
    exact mul_ne_zero hB_ne hpk_ne hc0
  have hq_aev : Polynomial.aeval α q = 0 := by
    have hq_sum : Polynomial.aeval α q =
        ∑ k ∈ p.support, ((q.coeff k : Algebra.adjoin ℂ S) : K) * α ^ k := by
      simp only [q, map_sum, Polynomial.aeval_monomial]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hq_coeff_raw k hk]
      rfl
    rw [hq_sum]
    have hp_sum : Polynomial.aeval α p =
        ∑ k ∈ p.support, ((p.coeff k : IntermediateField.adjoin ℂ S) : K) * α ^ k := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      rfl
    have hfac : ∑ k ∈ p.support, ((q.coeff k : Algebra.adjoin ℂ S) : K) * α ^ k =
        (B : K) * ∑ k ∈ p.support, ((p.coeff k : IntermediateField.adjoin ℂ S) : K) * α ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hq_coeff k hk, mul_assoc]
    rw [hfac, ← hp_sum, hpaev, mul_zero]
  exact htr ⟨q, hq_ne, hq_aev⟩

private lemma transport_derivation_eq {K : Type*} [Field K] [Algebra ℂ K]
    {E₁ E₂ : IntermediateField ℂ K} (h : E₁ = E₂) (D : Derivation ℂ E₁ K) :
    ∃ D' : Derivation ℂ E₂ K, ∀ (x : K) (hx₁ : x ∈ E₁) (hx₂ : x ∈ E₂),
      D' ⟨x, hx₂⟩ = D ⟨x, hx₁⟩ := by
  subst h
  exact ⟨D, fun _ _ _ ↦ rfl⟩

/-- Over `ℂ`, any finitely generated field extension admits a `ℂ`-derivation taking prescribed
values on a finite algebraically independent family. -/
theorem exists_derivation_of_algIndep {K : Type*} [Field K] [Algebra ℂ K]
    {m : ℕ} {f : Fin m → K} (hind : AlgebraicIndependent ℂ f)
    (s : Finset K) (hgen : IntermediateField.adjoin ℂ (s : Set K) = ⊤)
    (v : Fin m → K) :
    ∃ D : Derivation ℂ K K, ∀ i : Fin m, D (f i) = v i := by
  have hstep : ∀ k : ℕ, k ≤ m →
      ∃ D : Derivation ℂ (IntermediateField.adjoin ℂ (f '' {i : Fin m | i.1 < k})) K,
        ∀ (i : Fin m) (hi : i.1 < k),
          D ⟨f i, IntermediateField.subset_adjoin ℂ _ ⟨i, hi, rfl⟩⟩ = v i := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      intro hkm
      obtain ⟨D, hD⟩ := ih (Nat.le_of_succ_le hkm)
      let i₀ : Fin m := ⟨k, hkm⟩
      have hi₀_not : i₀ ∉ {i : Fin m | i.1 < k} := by simp [i₀]
      have htr_alg : Transcendental (Algebra.adjoin ℂ (f '' {i : Fin m | i.1 < k})) (f i₀) :=
        hind.transcendental_adjoin hi₀_not
      have htr : Transcendental
          (IntermediateField.adjoin ℂ (f '' {i : Fin m | i.1 < k})) (f i₀) :=
        transcendental_intermediateField_adjoin_of_algebra_adjoin htr_alg
      obtain ⟨D₁, hD₁_old, hD₁_new⟩ := extend_derivation_transcendental D htr (v i₀)
      have heq : (IntermediateField.adjoin
            (IntermediateField.adjoin ℂ (f '' {i : Fin m | i.1 < k}))
            ({f i₀} : Set K)).restrictScalars ℂ =
          IntermediateField.adjoin ℂ (f '' {i : Fin m | i.1 < k + 1}) := by
        rw [IntermediateField.restrictScalars_adjoin_eq_sup, ← IntermediateField.adjoin_union]
        congr 1
        ext x
        simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro (⟨i, hi, rfl⟩ | rfl)
          · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
          · exact ⟨i₀, Nat.lt_succ_self k, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq_i
          · exact Or.inl ⟨i, hlt, rfl⟩
          · exact Or.inr (congrArg f (Fin.ext heq_i))
      obtain ⟨D₂, hD₂⟩ := transport_derivation_eq heq D₁
      refine ⟨D₂, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq_i
      · have hmem_old : f i ∈ IntermediateField.adjoin ℂ (f '' {j : Fin m | j.1 < k}) :=
          IntermediateField.subset_adjoin ℂ _ ⟨i, hlt, rfl⟩
        have hmem_ext : f i ∈ (IntermediateField.adjoin
            (IntermediateField.adjoin ℂ (f '' {j : Fin m | j.1 < k}))
            ({f i₀} : Set K)).restrictScalars ℂ :=
          IntermediateField.algebraMap_mem _
            (⟨f i, hmem_old⟩ : IntermediateField.adjoin ℂ (f '' {j : Fin m | j.1 < k}))
        rw [hD₂ (f i) hmem_ext _, hD₁_old ⟨f i, hmem_old⟩, hD i hlt]
      · have hi_eq : i = i₀ := Fin.ext heq_i
        subst hi_eq
        rw [hD₂ (f i₀) (IntermediateField.mem_adjoin_simple_self _ (f i₀)) _, hD₁_new]
  obtain ⟨Dm, hDm⟩ := hstep m le_rfl
  let E₀ : IntermediateField ℂ K := IntermediateField.adjoin ℂ (f '' {i : Fin m | i.1 < m})
  have hgen_ext : ∀ (t : Finset K),
      ∃ D : Derivation ℂ ↥(E₀ ⊔ IntermediateField.adjoin ℂ (t : Set K)) K,
        ∀ e : E₀, D ⟨e.1, (le_sup_left : E₀ ≤ E₀ ⊔ IntermediateField.adjoin ℂ (t : Set K)) e.2⟩ =
          Dm e := by
    intro t
    induction t using Finset.cons_induction with
    | empty =>
      have heq : E₀ = E₀ ⊔ IntermediateField.adjoin ℂ ((∅ : Finset K) : Set K) := by
        simp [IntermediateField.adjoin_empty]
      obtain ⟨D', hD'⟩ := transport_derivation_eq heq Dm
      exact ⟨D', fun e ↦ hD' e.1 e.2 _⟩
    | cons a t ha ih =>
      obtain ⟨Dt, hDt⟩ := ih
      obtain ⟨D₁, hD₁⟩ := extend_derivation_any Dt a
      have heq : (IntermediateField.adjoin ↥(E₀ ⊔ IntermediateField.adjoin ℂ (t : Set K))
            ({a} : Set K)).restrictScalars ℂ =
          E₀ ⊔ IntermediateField.adjoin ℂ ((Finset.cons a t ha : Finset K) : Set K) := by
        rw [IntermediateField.restrictScalars_adjoin_eq_sup, sup_assoc,
          ← IntermediateField.adjoin_union, Finset.coe_cons, Set.union_comm,
          Set.singleton_union]
      obtain ⟨D₂, hD₂⟩ := transport_derivation_eq heq D₁
      refine ⟨D₂, fun e ↦ ?_⟩
      have hmem_t : e.1 ∈ E₀ ⊔ IntermediateField.adjoin ℂ (t : Set K) :=
        (le_sup_left : E₀ ≤ E₀ ⊔ IntermediateField.adjoin ℂ (t : Set K)) e.2
      have hmem_ext : e.1 ∈ (IntermediateField.adjoin
          ↥(E₀ ⊔ IntermediateField.adjoin ℂ (t : Set K)) ({a} : Set K)).restrictScalars ℂ :=
        IntermediateField.algebraMap_mem _
          (⟨e.1, hmem_t⟩ : ↥(E₀ ⊔ IntermediateField.adjoin ℂ (t : Set K)))
      rw [hD₂ e.1 hmem_ext _, hD₁ ⟨e.1, hmem_t⟩, hDt e]
  obtain ⟨Dtop, hDtop⟩ := hgen_ext s
  have htop : E₀ ⊔ IntermediateField.adjoin ℂ (s : Set K) = ⊤ := by
    rw [hgen, sup_top_eq]
  obtain ⟨D₁, hD₁⟩ := transport_derivation_eq htop Dtop
  let D : Derivation ℂ K K :=
    { toFun := fun x ↦ D₁ ⟨x, trivial⟩
      map_add' := fun x y ↦ D₁.map_add ⟨x, trivial⟩ ⟨y, trivial⟩
      map_smul' := fun c x ↦ D₁.map_smul c ⟨x, trivial⟩
      map_one_eq_zero' := D₁.map_one_eq_zero
      leibniz' := fun x y ↦ D₁.leibniz ⟨x, trivial⟩ ⟨y, trivial⟩ }
  refine ⟨D, fun i ↦ ?_⟩
  have hmem0 : f i ∈ E₀ := IntermediateField.subset_adjoin ℂ _ ⟨i, i.2, rfl⟩
  have hmem_sup : f i ∈ E₀ ⊔ IntermediateField.adjoin ℂ (s : Set K) :=
    (le_sup_left : E₀ ≤ E₀ ⊔ IntermediateField.adjoin ℂ (s : Set K)) hmem0
  change D₁ ⟨f i, trivial⟩ = v i
  rw [hD₁ (f i) hmem_sup trivial, hDtop ⟨f i, hmem0⟩, hDm i i.2]

end CharZeroDerivations

section ZeroDifferentialOnVariety

private lemma eq_algebraMap_of_aeval_eq_zero {K : Type*} [Field K] [Algebra ℂ K]
    {x : K} {p : Polynomial ℂ} (hp : p ≠ 0) (haev : Polynomial.aeval x p = 0) :
    ∃ c : ℂ, x = algebraMap ℂ K c := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    rcases eq_or_ne d 0 with rfl | hd
    · have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
      have hc0 : p.coeff 0 ≠ 0 := by
        intro h0
        apply hp
        rw [hpC, h0, map_zero]
      rw [hpC, Polynomial.aeval_C] at haev
      have hcontra : p.coeff 0 = 0 :=
        (algebraMap ℂ K).injective (haev.trans (map_zero (algebraMap ℂ K)).symm)
      exact (hc0 hcontra).elim
    · have hdeg : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp, hn]
        exact Nat.cast_ne_zero.mpr hd
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hq_ne : q ≠ 0 := by
        intro hq0
        apply hp
        rw [hq, hq0, mul_zero]
      have hq_deg : q.natDegree < d := by
        have hlin : (Polynomial.X - Polynomial.C r).natDegree = 1 :=
          Polynomial.natDegree_X_sub_C r
        have hmul : p.natDegree = (Polynomial.X - Polynomial.C r).natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq_ne]
        omega
      rw [hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at haev
      rcases mul_eq_zero.mp haev with hxr | hqaev
      · exact ⟨r, sub_eq_zero.mp hxr⟩
      · exact ih q.natDegree hq_deg hq_ne hqaev rfl

private lemma derivation_comp_algHom_mvPoly {σ : Type*} [Fintype σ]
    {K : Type*} [Field K] [Algebra ℂ K]
    (π : MvPolynomial σ ℂ →ₐ[ℂ] K) (D : Derivation ℂ K K) (f : MvPolynomial σ ℂ) :
    D (π f) = ∑ k : σ, π (MvPolynomial.pderiv k f) * D (π (MvPolynomial.X k)) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hπC : π (MvPolynomial.C c) = algebraMap ℂ K c := π.commutes c
    rw [hπC, D.map_algebraMap]
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, D.leibniz, smul_eq_mul, hp, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      Pi.single_apply, map_add]
    have hsplit : ∀ k : σ,
        (π (MvPolynomial.pderiv k p) * π (MvPolynomial.X i) +
          π p * π (if i = k then (1 : MvPolynomial σ ℂ) else 0)) * D (π (MvPolynomial.X k)) =
        π (MvPolynomial.X i) * (π (MvPolynomial.pderiv k p) * D (π (MvPolynomial.X k))) +
          (if i = k then π p * D (π (MvPolynomial.X k)) else 0) := by
      intro k
      split_ifs <;> simp <;> ring
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring

/-- If a polynomial $h \in \mathbb{C}[x_\sigma]$ has vanishing directional derivative along every
Zariski tangent vector at every point of the zero locus of a prime ideal $P$, then $h$ takes the
same value at every pair of points in the zero locus of $P$. -/
theorem aeval_eq_const_of_pderiv_vanish
    {σ : Type*} [Fintype σ]
    {P : Ideal (MvPolynomial σ ℂ)} [P.IsPrime]
    {h : MvPolynomial σ ℂ}
    (hdiff : ∀ a ∈ MvPolynomial.zeroLocus ℂ P,
      ∀ v : σ → ℂ,
        (∀ f ∈ P, ∑ k : σ, MvPolynomial.aeval a (MvPolynomial.pderiv k f) * v k = 0) →
        ∑ k : σ, MvPolynomial.aeval a (MvPolynomial.pderiv k h) * v k = 0) :
    ∀ a ∈ MvPolynomial.zeroLocus ℂ P, ∀ b ∈ MvPolynomial.zeroLocus ℂ P,
      MvPolynomial.aeval a h = MvPolynomial.aeval b h := by
  classical
  intro a ha b hb
  by_contra hne
  let R := MvPolynomial σ ℂ ⧸ P
  let K := FractionRing R
  let π : MvPolynomial σ ℂ →ₐ[ℂ] K :=
    (IsScalarTower.toAlgHom ℂ R K).comp (Ideal.Quotient.mkₐ ℂ P)
  have hπC : ∀ c : ℂ, π (MvPolynomial.C c) = algebraMap ℂ K c := fun c ↦ π.commutes c
  have hπ_zero : ∀ f : MvPolynomial σ ℂ, π f = 0 ↔ f ∈ P := by
    intro f
    change algebraMap R K (Ideal.Quotient.mk P f) = 0 ↔ f ∈ P
    rw [map_eq_zero_iff (algebraMap R K) (IsFractionRing.injective R K),
      Ideal.Quotient.eq_zero_iff_mem]
  have htr : Transcendental ℂ (π h) := by
    rintro ⟨p, hp0, hpaev⟩
    obtain ⟨c, hc⟩ := eq_algebraMap_of_aeval_eq_zero hp0 hpaev
    have hmem : h - MvPolynomial.C c ∈ P := by
      rw [← hπ_zero, map_sub, hπC c, hc, sub_self]
    have ha0 : MvPolynomial.aeval a (h - MvPolynomial.C c) = 0 := ha _ hmem
    have hb0 : MvPolynomial.aeval b (h - MvPolynomial.C c) = 0 := hb _ hmem
    simp only [map_sub, MvPolynomial.aeval_C, sub_eq_zero] at ha0 hb0
    exact hne (ha0.trans hb0.symm)
  let s : Finset K := Finset.univ.image fun k : σ ↦ π (MvPolynomial.X k)
  have hgen : IntermediateField.adjoin ℂ (s : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hπ_mem : ∀ f : MvPolynomial σ ℂ, π f ∈ IntermediateField.adjoin ℂ (s : Set K) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C c =>
        rw [hπC c]
        exact IntermediateField.algebraMap_mem _ c
      | add p q hp hq =>
        rw [map_add]
        exact add_mem hp hq
      | mul_X p k hp =>
        rw [map_mul]
        refine mul_mem hp (IntermediateField.subset_adjoin ℂ _ ?_)
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    obtain ⟨num, den, _, hx⟩ := IsFractionRing.div_surjective (A := R) x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective num
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective den
    rw [← hx]
    exact div_mem (hπ_mem f) (hπ_mem g)
  have hind : AlgebraicIndependent ℂ ![π h] := algebraicIndependent_iff_transcendental.mpr htr
  obtain ⟨D, hD⟩ := exists_derivation_of_algIndep hind s hgen ![1]
  have hDh : D (π h) = 1 := hD 0
  have hfrac : ∀ k : σ, ∃ ab : MvPolynomial σ ℂ × MvPolynomial σ ℂ,
      ab.2 ∉ P ∧ D (π (MvPolynomial.X k)) = π ab.1 / π ab.2 := by
    intro k
    obtain ⟨num, den, hden, hdiv⟩ := IsFractionRing.div_surjective (A := R)
      (D (π (MvPolynomial.X k)))
    have hden_ne : den ≠ 0 := nonZeroDivisors.ne_zero hden
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective num
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective den
    refine ⟨(f, g), ?_, hdiv.symm⟩
    intro hg
    exact hden_ne (Ideal.Quotient.eq_zero_iff_mem.mpr hg)
  choose ab hab_not hab_eq using hfrac
  let denom : MvPolynomial σ ℂ := ∏ k : σ, (ab k).2
  have hdenom_not : denom ∉ P := by
    intro hmem
    have hprime : P.IsPrime := inferInstance
    obtain ⟨k, -, hk⟩ := hprime.prod_mem_iff.mp hmem
    exact hab_not k hk
  let num : σ → MvPolynomial σ ℂ := fun k ↦ (ab k).1 * ∏ j ∈ Finset.univ.erase k, (ab j).2
  have hclear : ∀ k : σ, π denom * D (π (MvPolynomial.X k)) = π (num k) := by
    intro k
    have hg_ne : π (ab k).2 ≠ 0 := by
      intro h0
      exact hab_not k ((hπ_zero _).mp h0)
    rw [hab_eq k]
    simp only [denom, num, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ π (ab j).2) (Finset.mem_univ k)]
    field_simp [hg_ne]
  have hchain : ∀ f : MvPolynomial σ ℂ,
      π denom * D (π f) = π (∑ k : σ, MvPolynomial.pderiv k f * num k) := by
    intro f
    rw [derivation_comp_algHom_mvPoly π D f, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, ← hclear k]
    ring
  have hmemP : ∀ f ∈ P, ∑ k : σ, MvPolynomial.pderiv k f * num k ∈ P := by
    intro f hf
    rw [← hπ_zero, ← hchain f, (hπ_zero f).mpr hf, D.map_zero, mul_zero]
  have hmemH : (∑ k : σ, MvPolynomial.pderiv k h * num k) - denom ∈ P := by
    rw [← hπ_zero, map_sub, ← hchain h, hDh, mul_one, sub_self]
  have hvan : MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ P) = P :=
    MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P
  have hnot_van : denom ∉ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ P) := by
    rwa [hvan]
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hnot_van
  push Not at hnot_van
  obtain ⟨a₀, ha₀, hdenom_ne⟩ := hnot_van
  let v : σ → ℂ := fun k ↦ MvPolynomial.aeval a₀ (num k)
  have hv : ∀ f ∈ P, ∑ k : σ, MvPolynomial.aeval a₀ (MvPolynomial.pderiv k f) * v k = 0 := by
    intro f hf
    have h0 := ha₀ _ (hmemP f hf)
    simpa only [map_sum, map_mul, v] using h0
  have hh0 := hdiff a₀ ha₀ v hv
  have hH0 := ha₀ _ hmemH
  simp only [map_sub, map_sum, map_mul] at hH0
  change (∑ k : σ, MvPolynomial.aeval a₀ (MvPolynomial.pderiv k h) * v k) -
    MvPolynomial.aeval a₀ denom = 0 at hH0
  rw [hh0, zero_sub, neg_eq_zero] at hH0
  exact hdenom_ne hH0

end ZeroDifferentialOnVariety

end Dynamics
