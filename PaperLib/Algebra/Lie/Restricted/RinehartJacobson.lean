/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.Restricted.Rinehart
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import PaperLib.Algebra.CharP.Derivation
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.Data.Finsupp.Order

/-!
# Dokas's Proposition for Free Restricted Lie–Rinehart Algebras

Faithful Lie–Rinehart polynomial representation (`LieRinehartAlgebra.pbwToEnd`) and Dokas's basis
existence and uniqueness theorem for restricted structures on free Lie–Rinehart algebras over
arbitrary commutative rings of prime characteristic, without assuming a ground field, base
freeness over `R`, or injectivity of `ad`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `LieRinehartAlgebra.pbwToEnd`: the faithful PBW Lie–Rinehart representation of `L` by
  `R`-linear differential operators on `MvPolynomial ι A` associated with an `A`-basis `b`.
* `IsRestrictedLieRinehart.restrictedLieAlgebraOfBasis`: Dokas's constructor producing a
  restricted Lie–Rinehart structure from an `A`-basis `b` and elements `y` with
  `ad (y i) = ad (b i) ^ p`.

## Main results

* `LieRinehartAlgebra.pbwToEnd_smul`, `LieRinehartAlgebra.pbwToEnd_lie_smul`,
  `LieRinehartAlgebra.pbwToEnd_basis_monomial_of_le`,
  `LieRinehartAlgebra.pbwToEnd_sub_mul_mem_restrictTotalDegree`,
  `LieRinehartAlgebra.pbwToEnd_mem_restrictTotalDegree`, `LieRinehartAlgebra.pbwToEnd_apply_one`,
  `LieRinehartAlgebra.pbwToEnd_injective`, `LieRinehartAlgebra.pbwRinehartModule`: structural,
  degree-filtration, and faithfulness properties of the PBW representation.
* `LieRinehartAlgebra.eq_zero_of_pbwToEnd_add_sum_smul_pow_sub`: direct-sum disjointness of
  linear operators and `p`-power remainder terms in `Module.End R (MvPolynomial ι A)`.
* `IsRestrictedLieRinehart.ofBasis`,
  `IsRestrictedLieRinehart.pMap_restrictedLieAlgebraOfBasis_basis`,
  `IsRestrictedLieRinehart.eq_of_basis_eq`, `IsRestrictedLieRinehart.existsUnique_of_basis`,
  `IsRestrictedLieRinehart.nonempty_of_basis`, `IsRestrictedLieRinehart.exists_of_free`,
  `IsRestrictedLieRinehart.exists_of_free_of_forall_ad_pow`: Dokas's existence and uniqueness
  criteria for restricted structures on free Lie–Rinehart algebras.
* `IsRestrictedLieRinehart.exists_nonabelian_noncenterless_free_action_witness` and
  `IsRestrictedLieRinehart.exists_free_nonzero_anchor_nonrestrictable_zmodTwo_witness`:
  non-vacuity and separation witnesses for free Lie–Rinehart algebras with non-injective `ad` and
  for the inner `p`-th adjoint power hypothesis.

## References

* Ioannis Dokas, *Cohomology of restricted Lie–Rinehart algebras and the Brauer group*,
  Advances in Mathematics **231** (2012), 2573–2592, DOI `10.1016/j.aim.2012.08.003`.
* George S. Rinehart, *Differential forms on general commutative algebras*,
  Transactions of the American Mathematical Society **108** (1963), 195–222,
  DOI `10.1090/s0002-9947-1963-0154906-3`.
* Gerhard P. Hochschild, *Simple algebras with purely inseparable splitting fields of exponent 1*,
  Transactions of the American Mathematical Society **79** (1955), 477–489,
  DOI `10.1090/s0002-9947-1955-0070961-9`.
* Nathan Jacobson, *Structure of rings*,
  American Mathematical Society, Providence, RI, 1956.
* Helmut Strade, *Simple Lie Algebras over Fields of Positive Characteristic*,
  Walter de Gruyter, Berlin, 2004, DOI `10.1515/9783110197945`.
* Nicolas Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*,
  Springer-Verlag, Berlin, 1998, ISBN `3-540-64242-0`.

## Tags

Lie-Rinehart algebra, restricted Lie algebra, Poincaré-Birkhoff-Witt theorem, Dokas proposition
-/

public section

open MvPolynomial

universe u v w t

/-! ### Part 1: Faithful PBW Lie–Rinehart Representation on `MvPolynomial ι A` -/

namespace LieRinehartAlgebra

namespace PBWRinehartRep

open scoped LieRinehartAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local simp] monomial_single_add

section NaiveAndDegree
variable {R : Type u} {A : Type v} {L : Type w} {ι : Type t} [CommRing A] [AddCommGroup L]
  [Module A L]

private def DegreeBound [CommRing R] [Algebra R A] (b : Module.Basis ι A L)
    (g : L →ₗ[A] MvPolynomial ι A →ₗ[R] MvPolynomial ι A) : Prop :=
  ∀ (d : ℕ) (x : L) (p : MvPolynomial ι A), p ∈ MvPolynomial.restrictTotalDegree ι A d →
    g x p - b.constr A X x * p ∈ MvPolynomial.restrictTotalDegree ι A d

private theorem DegreeBound.mem [CommRing R] [Algebra R A] {b : Module.Basis ι A L}
    {g : L →ₗ[A] MvPolynomial ι A →ₗ[R] MvPolynomial ι A} (hg : DegreeBound b g) {d : ℕ}
    (x : L) {p : MvPolynomial ι A} (hp : p ∈ MvPolynomial.restrictTotalDegree ι A d) :
    g x p ∈ MvPolynomial.restrictTotalDegree ι A (d + 1) :=
  sub_add_cancel (g x p) (b.constr A X x * p) ▸ Submodule.add_mem _
    (restrictTotalDegree_mono ι A (Nat.le_succ d) (hg d x p hp))
    (b.constr_X_mul_mem_restrictTotalDegree x hp)

private theorem apply_mem_of_monomial [CommRing R] [Algebra R A] (b : Module.Basis ι A L)
    (Φ : L →ₗ[A] MvPolynomial ι A →ₗ[R] MvPolynomial ι A) (N : Submodule A (MvPolynomial ι A))
    (d : ℕ) (h : ∀ (l : ι) (σ : ι →₀ ℕ) (c : A), σ.degree ≤ d → Φ (b l) (monomial σ c) ∈ N)
    (x : L) {p : MvPolynomial ι A} (hp : p ∈ MvPolynomial.restrictTotalDegree ι A d) :
    Φ x p ∈ N := by
  rw [← show ∑ l ∈ (b.repr x).support, b.repr x l • b l = x by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr x,
    map_sum, LinearMap.sum_apply]
  refine N.sum_mem fun l _ ↦ ?_; rw [map_smul, LinearMap.smul_apply]; refine N.smul_mem _ ?_
  rw [show Φ (b l) p = ∑ σ ∈ p.support, Φ (b l) (monomial σ (p.coeff σ)) by
    conv_lhs => rw [← support_sum_monomial_coeff p, map_sum]]
  exact N.sum_mem fun σ hσ ↦ h l σ (p.coeff σ) (le_of_not_gt fun hlt ↦
    (mem_support_iff.mp hσ) (coeff_eq_zero_of_mem_restrictTotalDegree hp hlt))

private theorem apply_eq_of_monomial [CommRing R] [Algebra R A] (b : Module.Basis ι A L)
    {Φ Ψ : L →ₗ[A] MvPolynomial ι A →ₗ[R] MvPolynomial ι A} (d : ℕ) (h : ∀ (l : ι) (σ : ι →₀ ℕ)
      (c : A), σ.degree ≤ d → Φ (b l) (monomial σ c) = Ψ (b l) (monomial σ c))
    (x : L) {p : MvPolynomial ι A} (hp : p ∈ MvPolynomial.restrictTotalDegree ι A d) :
    Φ x p = Ψ x p :=
  sub_eq_zero.mp <| (Submodule.mem_bot A).mp <| apply_mem_of_monomial b (Φ - Ψ) ⊥ d
    (fun l σ c hσ ↦ (Submodule.mem_bot A).mpr (sub_eq_zero.mpr (h l σ c hσ))) x hp
end NaiveAndDegree

section LeibnizExtension
variable (R : Type u) {A : Type v} {L : Type w} {ι : Type t} [CommRing R] [CommRing A]
  [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
local notation "S" => MvPolynomial ι A
local notation "S≤" => MvPolynomial.restrictTotalDegree ι A

omit [LieRinehartRing A L] in
private lemma sum_subset_leibniz (b : Module.Basis ι A L) (l : ι) (h : (ι →₀ ℕ) → S) (r : S)
    {s : Finset (ι →₀ ℕ)} (hs : r.support ⊆ s) :
    ∑ σ ∈ r.support, (C ⁅b l, r.coeff σ⁆ * monomial σ 1 + C (r.coeff σ) * h σ) =
      ∑ σ ∈ s, (C ⁅b l, r.coeff σ⁆ * monomial σ 1 + C (r.coeff σ) * h σ) :=
  Finset.sum_subset hs fun σ _ hσ ↦ by simp [notMem_support_iff.mp hσ]

private noncomputable def leibnizExtend (b : Module.Basis ι A L) (l : ι) (h : (ι →₀ ℕ) → S) :
    S →ₗ[R] S where
  toFun p := ∑ σ ∈ p.support, (C ⁅b l, p.coeff σ⁆ * monomial σ 1 + C (p.coeff σ) * h σ)
  map_add' p q := by
    classical
    change ∑ σ ∈ (p + q).support, _ = (∑ σ ∈ p.support, _) + ∑ σ ∈ q.support, _
    rw [sum_subset_leibniz b l h _ support_add, sum_subset_leibniz b l h p
      Finset.subset_union_left, sum_subset_leibniz b l h q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      have hc : (p + q).coeff σ = p.coeff σ + q.coeff σ := (MvPolynomial.lcoeff A σ).map_add p q
      change C ⁅b l, (p + q).coeff σ⁆ * _ + _ = _; rw [hc]; simp only [lie_add, map_add, add_mul]
      abel
  map_smul' r p := by
    classical
    have hCr (a : A) : (C (r • a) : S) = r • C a := by
      rw [Algebra.smul_def, map_mul, Algebra.smul_def, C_eq_algebraMap]
      exact congrArg (· * algebraMap A S a) (IsScalarTower.algebraMap_apply R A S r).symm
    change ∑ σ ∈ (r • p).support, _ = r • ∑ σ ∈ p.support, _
    rw [sum_subset_leibniz b l h _ MvPolynomial.support_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      simp only [MvPolynomial.coeff_smul, lie_smul, hCr, smul_mul_assoc, smul_add]

private theorem leibnizExtend_monomial (b : Module.Basis ι A L) (l : ι) (h : (ι →₀ ℕ) → S)
    (σ : ι →₀ ℕ) (c : A) :
    leibnizExtend R b l h (monomial σ c) = C ⁅b l, c⁆ * monomial σ 1 + C c * h σ := by
  classical
  by_cases hc : c = 0; · subst hc; simp [leibnizExtend]
  change ∑ τ ∈ (monomial σ c).support, _ = _
  rw [support_monomial, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hc, Finset.sum_singleton,
    coeff_monomial, ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0]

private theorem leibnizExtend_smul (b : Module.Basis ι A L) (l : ι) (h : (ι →₀ ℕ) → S) (a : A)
    (p : S) : leibnizExtend R b l h (a • p) = a • leibnizExtend R b l h p + ⁅b l, a⁆ • p := by
  classical
  change ∑ σ ∈ (a • p).support, _ = a • ∑ σ ∈ p.support, _ + ⁅b l, a⁆ • p
  rw [sum_subset_leibniz b l h _ MvPolynomial.support_smul, Finset.smul_sum]
  conv_rhs => arg 2; rw [← support_sum_monomial_coeff p]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul,
    show monomial σ (p.coeff σ) = C (p.coeff σ) * monomial σ 1 by rw [C_mul_monomial, mul_one]]
  simp only [LieRinehartRing.leibniz_mul_right, smul_eq_mul, map_add, map_mul, add_mul, ← C_mul']
  ring

private noncomputable def liftLeibniz (b : Module.Basis ι A L) (H : ι → (ι →₀ ℕ) → S) :
    L →ₗ[A] S →ₗ[R] S := b.constr A fun l ↦ leibnizExtend R b l (H l)

private theorem liftLeibniz_basis_monomial (b : Module.Basis ι A L) (H : ι → (ι →₀ ℕ) → S)
    (l : ι) (σ : ι →₀ ℕ) (c : A) : liftLeibniz R b H (b l) (monomial σ c) =
    C ⁅b l, c⁆ * monomial σ 1 + C c * H l σ := by
  rw [liftLeibniz, Module.Basis.constr_basis, leibnizExtend_monomial R]

private theorem liftLeibniz_lie_smul (b : Module.Basis ι A L) (H : ι → (ι →₀ ℕ) → S) (x : L)
    (a : A) (p : S) : liftLeibniz R b H x (a • p) = a • liftLeibniz R b H x p + ⁅x, a⁆ • p := by
  have hx : ∑ l ∈ (b.repr x).support, b.repr x l • b l = x := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr x
  conv_lhs => rw [← hx]
  conv_rhs => rw [← hx]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sum_lie,
    LieRinehartRing.lie_smul_eq_mul, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [liftLeibniz, Module.Basis.constr_basis, leibnizExtend_smul R, smul_add]
  simp only [smul_smul, mul_comm (b.repr x l) a]

private theorem degreeBound_liftLeibniz (b : Module.Basis ι A L) (H : ι → (ι →₀ ℕ) → S)
    (hH : ∀ (l : ι) (σ : ι →₀ ℕ), H l σ - X l * monomial σ 1 ∈ S≤ σ.degree) :
    DegreeBound b (liftLeibniz R b H) := fun d x p hp ↦ by
  let naiveR : L →ₗ[A] S →ₗ[R] S :=
    { toFun z := ((LinearMap.mul A S) (b.constr A X z)).restrictScalars R
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  refine apply_mem_of_monomial b (liftLeibniz R b H - naiveR) (S≤ d) d (fun l σ c hσ ↦ ?_) x hp
  simp only [LinearMap.sub_apply, naiveR, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mul_apply',
    LinearMap.coe_restrictScalars, Module.Basis.constr_basis, liftLeibniz_basis_monomial R]
  rw [show C ⁅b l, c⁆ * monomial σ 1 + C c * H l σ - X l * monomial σ c =
      monomial σ ⁅b l, c⁆ + c • (H l σ - X l * monomial σ 1) by
    rw [C_mul_monomial, mul_one, ← C_mul', show (monomial σ c : S) = C c * monomial σ 1 by
      rw [C_mul_monomial, mul_one]]; ring]
  exact Submodule.add_mem _ (monomial_mem_restrictTotalDegree hσ _)
    (Submodule.smul_mem _ c (restrictTotalDegree_mono ι A hσ (hH l σ)))
end LeibnizExtension

section Construction
variable (R : Type u) {A : Type v} {L : Type w} {ι : Type t} [CommRing R] [CommRing A]
  [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L] [LinearOrder ι]
local notation "S" => MvPolynomial ι A
local notation "S≤" => MvPolynomial.restrictTotalDegree ι A

private lemma min'_single_add {μ : ι} {τ : ι →₀ ℕ} (hμτ : ∀ i ∈ τ.support, μ ≤ i) :
    (Finsupp.single μ 1 + τ).support.min' ⟨μ, by simp⟩ = μ :=
  le_antisymm (Finset.min'_le _ _ (by simp))
    (Finset.le_min' _ _ _ (by simpa [Finsupp.support_add_eq_union] using hμτ))

private noncomputable def step (b : Module.Basis ι A L) (g : L →ₗ[A] S →ₗ[R] S) :
    L →ₗ[A] S →ₗ[R] S :=
  liftLeibniz R b fun l σ ↦ if h : ∀ i ∈ σ.support, l ≤ i then X l * monomial σ 1 else
    let μ := σ.support.min' (by push Not at h; exact ⟨h.choose, h.choose_spec.1⟩)
    let τ := σ - Finsupp.single μ 1
    X μ * X l * monomial τ 1 + g (b μ) (g (b l) (monomial τ 1) - X l * monomial τ 1) +
      g ⁅b l, b μ⁆ (monomial τ 1)

private theorem step_of_le (b : Module.Basis ι A L) (g : L →ₗ[A] S →ₗ[R] S) {l : ι}
    {σ : ι →₀ ℕ} (h : ∀ i ∈ σ.support, l ≤ i) :
    step R b g (b l) (monomial σ 1) = X l * monomial σ 1 := by
  rw [step, liftLeibniz_basis_monomial R, dite_eq_left_of_eq_true (eq_true h)]; simp

private theorem step_of_lt (b : Module.Basis ι A L) (g : L →ₗ[A] S →ₗ[R] S) {l μ : ι}
    {τ : ι →₀ ℕ} (hμl : μ < l) (hμτ : ∀ i ∈ τ.support, μ ≤ i) :
    step R b g (b l) (monomial (Finsupp.single μ 1 + τ) 1) = X μ * X l * monomial τ 1 +
      g (b μ) (g (b l) (monomial τ 1) - X l * monomial τ 1) + g ⁅b l, b μ⁆ (monomial τ 1) := by
  have h : ¬ ∀ i ∈ (Finsupp.single μ 1 + τ).support, l ≤ i := fun a ↦ (a μ (by simp)).not_gt hμl
  rw [step, liftLeibniz_basis_monomial R, dite_eq_right_of_eq_false (eq_false h)]
  simp [min'_single_add hμτ]

private theorem degreeBound_step (b : Module.Basis ι A L) {g : L →ₗ[A] S →ₗ[R] S}
    (hg : DegreeBound b g) : DegreeBound b (step R b g) := by
  refine degreeBound_liftLeibniz R b _ fun l σ ↦ ?_
  by_cases h : ∀ i ∈ σ.support, l ≤ i
  · rw [dite_eq_left_of_eq_true (eq_true h), sub_self]; exact Submodule.zero_mem _
  obtain ⟨μ, τ, hμl, hμτ, rfl⟩ := σ.exists_eq_single_add_of_not_forall_le h
  have hnot : ¬ ∀ i ∈ (Finsupp.single μ 1 + τ).support, l ≤ i :=
    fun a ↦ (a μ (by simp)).not_gt hμl
  rw [dite_eq_right_of_eq_false (eq_false hnot)]
  simp only [min'_single_add hμτ, add_tsub_cancel_left, monomial_single_add, pow_one]
  have hτ : (monomial τ 1 : S) ∈ S≤ τ.degree := monomial_mem_restrictTotalDegree le_rfl 1
  rw [show X μ * X l * monomial τ 1 + g (b μ) (g (b l) (monomial τ 1) - X l * monomial τ 1) +
      g ⁅b l, b μ⁆ (monomial τ 1) - X l * (X μ * monomial τ 1) =
    g (b μ) (g (b l) (monomial τ 1) - X l * monomial τ 1) + g ⁅b l, b μ⁆ (monomial τ 1) by ring]
  exact restrictTotalDegree_mono ι A (by simp [Nat.one_add]) (Submodule.add_mem _
    (DegreeBound.mem hg _ (by simpa [Module.Basis.constr_basis] using hg τ.degree (b l) _ hτ))
    (DegreeBound.mem hg _ hτ))

private theorem step_congr (b : Module.Basis ι A L) {g g' : L →ₗ[A] S →ₗ[R] S}
    (hg : DegreeBound b g) {d : ℕ} (hgg' : ∀ (x : L) (p : S), p ∈ (S≤ d) → g x p = g' x p)
    (x : L) {p : S} (hp : p ∈ S≤ (d + 1)) : step R b g x p = step R b g' x p := by
  refine apply_eq_of_monomial b (d + 1) (fun l σ c hσ ↦ ?_) x hp
  have hterm (H : L →ₗ[A] S →ₗ[R] S) : step R b H (b l) (monomial σ c) =
      C ⁅b l, c⁆ * monomial σ 1 + C c * step R b H (b l) (monomial σ 1) := by
    simp [step, liftLeibniz_basis_monomial R]
  rw [hterm g, hterm g']; congr 2
  by_cases h : ∀ i ∈ σ.support, l ≤ i; · rw [step_of_le R b g h, step_of_le R b g' h]
  obtain ⟨μ, τ, hμl, hμτ, rfl⟩ := σ.exists_eq_single_add_of_not_forall_le h
  have hτ : (monomial τ 1 : S) ∈ S≤ d :=
    monomial_mem_restrictTotalDegree (by simpa [Nat.one_add] using hσ) 1
  have hq : g (b l) (monomial τ 1) - X l * monomial τ 1 ∈ S≤ d := by
    simpa [Module.Basis.constr_basis] using hg d (b l) _ hτ
  rw [step_of_lt R b g hμl hμτ, step_of_lt R b g' hμl hμτ, hgg' _ _ hq, hgg' _ _ hτ, hgg' _ _ hτ]

private noncomputable def approx (b : Module.Basis ι A L) : ℕ → L →ₗ[A] S →ₗ[R] S
  | 0 => liftLeibniz R b fun l σ ↦ X l * monomial σ 1
  | n + 1 => step R b (approx b n)

private theorem degreeBound_approx (b : Module.Basis ι A L) :
    ∀ n : ℕ, DegreeBound b (approx R b n)
  | 0 => degreeBound_liftLeibniz R b _ fun _ _ ↦ by rw [sub_self]; exact Submodule.zero_mem _
  | n + 1 => degreeBound_step R b (degreeBound_approx b n)

private theorem approx_succ_eq (b : Module.Basis ι A L) (n : ℕ) (x : L) {p : S} (hp : p ∈ S≤ n) :
    approx R b (n + 1) x p = approx R b n x p := by
  induction n generalizing x p with
  | zero =>
    refine apply_eq_of_monomial b 0 (fun l σ c hσ ↦ ?_) x hp
    obtain rfl : σ = 0 := (Finsupp.degree_eq_zero_iff σ).1 (Nat.le_zero.1 hσ)
    rw [approx, approx, step, liftLeibniz_basis_monomial R, liftLeibniz_basis_monomial R,
      dite_eq_left_of_eq_true (eq_true (by simp))]
  | succ _ ih => exact step_congr R b (degreeBound_approx R b _) ih x hp

private theorem approx_add_eq (b : Module.Basis ι A L) (n : ℕ) : ∀ (k : ℕ) (x : L) {p : S},
    p ∈ S≤ n → approx R b (n + k) x p = approx R b n x p
  | 0, _, _, _ => rfl
  | k + 1, x, _, hp => (approx_succ_eq R b (n + k) x
      (restrictTotalDegree_mono ι A (Nat.le_add_right n k) hp)).trans (approx_add_eq b n k x hp)

private noncomputable def act (b : Module.Basis ι A L) : L →ₗ[A] S →ₗ[R] S :=
  liftLeibniz R b fun l σ ↦ approx R b σ.degree (b l) (monomial σ 1)

private theorem act_eq_approx (b : Module.Basis ι A L) {d n : ℕ} (hdn : d ≤ n) (x : L) {p : S}
    (hp : p ∈ S≤ d) : act R b x p = approx R b n x p := by
  refine apply_eq_of_monomial b d (fun l σ c hσ ↦ ?_) x hp
  have hap (m : ℕ) (q : S) : approx R b m (b l) (c • q) =
      c • approx R b m (b l) q + ⁅b l, c⁆ • q := by
    cases m <;> exact liftLeibniz_lie_smul R b _ _ _ _
  rw [act, liftLeibniz_basis_monomial R, show approx R b n (b l) (monomial σ c) =
    C ⁅b l, c⁆ * monomial σ 1 + C c * approx R b n (b l) (monomial σ 1) by
    rw [← mul_one c, ← C_mul_monomial, C_mul', hap, ← C_mul', ← C_mul', mul_one]; ring]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hσ.trans hdn)
  rw [approx_add_eq R b _ k _ (monomial_mem_restrictTotalDegree le_rfl 1)]

private theorem act_lie_smul (b : Module.Basis ι A L) (x : L) (a : A) (p : S) :
    act R b x (a • p) = a • act R b x p + ⁅x, a⁆ • p := liftLeibniz_lie_smul R b _ x a p

private theorem act_sub_mem (b : Module.Basis ι A L) {d : ℕ} (x : L) {p : S} (hp : p ∈ S≤ d) :
    act R b x p - b.constr A X x * p ∈ S≤ d :=
  act_eq_approx R b le_rfl x hp ▸ degreeBound_approx R b d d x p hp

private theorem act_of_le (b : Module.Basis ι A L) {l : ι} {σ : ι →₀ ℕ}
    (h : ∀ i ∈ σ.support, l ≤ i) : act R b (b l) (monomial σ 1) = X l * monomial σ 1 := by
  rw [act_eq_approx R b (Nat.le_succ _) _ (monomial_mem_restrictTotalDegree le_rfl 1), approx,
    step_of_le R b _ h]

private theorem act_comm_of_lt (b : Module.Basis ι A L) {l μ : ι} {τ : ι →₀ ℕ} (hμl : μ < l)
    (hμτ : ∀ i ∈ τ.support, μ ≤ i) : act R b (b l) (act R b (b μ) (monomial τ 1)) =
      act R b (b μ) (act R b (b l) (monomial τ 1)) + act R b ⁅b l, b μ⁆ (monomial τ 1) := by
  have hμ : act R b (b μ) (X l * monomial τ 1) = X μ * X l * monomial τ 1 := by
    have h := act_of_le R b (l := μ) (σ := Finsupp.single l 1 + τ)
      (by simpa [Finsupp.support_add_eq_union] using And.intro hμl.le hμτ)
    simpa [monomial_single_add, pow_one, mul_assoc] using h
  rw [act_of_le R b hμτ, ← pow_one (X μ), ← monomial_single_add,
    show act R b (b l) (monomial (Finsupp.single μ 1 + τ) 1) = X μ * X l * monomial τ 1 +
      act R b (b μ) (act R b (b l) (monomial τ 1) - X l * monomial τ 1) +
      act R b ⁅b l, b μ⁆ (monomial τ 1) by
    have hτ : (monomial τ 1 : S) ∈ S≤ τ.degree := monomial_mem_restrictTotalDegree le_rfl 1
    have hq : approx R b τ.degree (b l) (monomial τ 1) - X l * monomial τ 1 ∈ S≤ τ.degree := by
      have hbl := degreeBound_approx R b τ.degree τ.degree (b l) _ hτ
      rwa [Module.Basis.constr_basis] at hbl
    rw [act_eq_approx R b le_rfl _ (monomial_mem_restrictTotalDegree (s := Finsupp.single μ 1 + τ)
        le_rfl 1), map_add, Finsupp.degree_single, add_comm 1 τ.degree, approx,
      step_of_lt R b _ hμl hμτ, act_eq_approx R b le_rfl _ hτ, act_eq_approx R b le_rfl _ hτ,
      act_eq_approx R b le_rfl _ hq]]
  rw [map_sub, hμ]; abel

private def CommRel (b : Module.Basis ι A L) (d : ℕ) : Prop :=
  ∀ (x y : L) (p : S), p ∈ (S≤ d) →
    act R b x (act R b y p) = act R b y (act R b x p) + act R b ⁅x, y⁆ p

private theorem act_act_eq_of_lt (b : Module.Basis ι A L) {l m ν : ι} {Ψ : ι →₀ ℕ}
    (hνl : ν < l) (hνm : ν < m) (hνΨ : ∀ i ∈ Ψ.support, ν ≤ i) (ih : CommRel R b Ψ.degree) :
    act R b (b l) (act R b (b m) (monomial (Finsupp.single ν 1 + Ψ) 1)) =
      act R b (b ν) (act R b (b l) (act R b (b m) (monomial Ψ 1))) +
        act R b ⁅b l, b ν⁆ (act R b (b m) (monomial Ψ 1)) +
        act R b ⁅b m, b ν⁆ (act R b (b l) (monomial Ψ 1)) +
        act R b ⁅b l, ⁅b m, b ν⁆⁆ (monomial Ψ 1) := by
  have hΨ : (monomial Ψ 1 : S) ∈ S≤ Ψ.degree := monomial_mem_restrictTotalDegree le_rfl 1
  set w := act R b (b m) (monomial Ψ 1) - monomial (Finsupp.single m 1 + Ψ) 1 with hw
  have hwmem : w ∈ S≤ Ψ.degree := by
    rw [hw]; simpa [Module.Basis.constr_basis] using act_sub_mem R b (b m) hΨ
  have hlν : act R b (b l) (act R b (b ν) (act R b (b m) (monomial Ψ 1))) =
      act R b (b ν) (act R b (b l) (act R b (b m) (monomial Ψ 1))) +
        act R b ⁅b l, b ν⁆ (act R b (b m) (monomial Ψ 1)) := by
    rw [show act R b (b m) (monomial Ψ 1) = monomial (Finsupp.single m 1 + Ψ) 1 + w by
      rw [hw, add_sub_cancel]]; simp only [map_add]
    rw [act_comm_of_lt R b hνl
      (by simpa [Finsupp.support_add_eq_union] using And.intro hνm.le hνΨ), ih _ _ _ hwmem]
    abel
  simp only [monomial_single_add, pow_one]
  rw [← act_of_le R b hνΨ, ih (b m) (b ν) _ hΨ, map_add, hlν, ih (b l) ⁅b m, b ν⁆ _ hΨ]; abel

private noncomputable def defect (b : Module.Basis ι A L) : L →ₗ[A] L →ₗ[A] S →ₗ[A] S :=
  let mkEnd (x y : L) : Module.End A S :=
    { toFun p := act R b x (act R b y p) - act R b y (act R b x p) - act R b ⁅x, y⁆ p
      map_add' _ _ := by simp only [map_add]; abel
      map_smul' a p := by
        have hj : ⁅x, ⁅y, a⁆⁆ • p - ⁅y, ⁅x, a⁆⁆ • p - ⁅⁅x, y⁆, a⁆ • p = 0 := by
          rw [← sub_smul, ← sub_smul, leibniz_lie x y a]; simp
        rw [← sub_eq_zero, ← hj]; simp only [RingHom.id_apply, act_lie_smul R, map_add, smul_sub]
        abel }
  LinearMap.mk₂ A mkEnd
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [mkEnd, LinearMap.coe_mk, AddHom.coe_mk, map_add, add_lie, LinearMap.add_apply]
      abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [mkEnd, LinearMap.coe_mk, AddHom.coe_mk, (act R b).map_smul, LinearMap.smul_apply,
        act_lie_smul R, LieRinehartRing.smul_lie_left, map_sub, LinearMap.sub_apply, smul_sub]
      abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [mkEnd, LinearMap.coe_mk, AddHom.coe_mk, map_add, lie_add, LinearMap.add_apply]
      abel)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [mkEnd, LinearMap.coe_mk, AddHom.coe_mk, (act R b).map_smul, LinearMap.smul_apply,
        act_lie_smul R, LieRinehartRing.leibniz_smul_right, map_add, LinearMap.add_apply, smul_sub]
      abel)

private theorem commRel_of_basis (b : Module.Basis ι A L) {d : ℕ}
    (h : ∀ (l m : ι) (τ : ι →₀ ℕ), τ.degree ≤ d → act R b (b l) (act R b (b m) (monomial τ 1)) =
      act R b (b m) (act R b (b l) (monomial τ 1)) + act R b ⁅b l, b m⁆ (monomial τ 1)) :
    CommRel R b d := fun x y p hp ↦ by
  have hx := LinearMap.congr_fun (b.ext fun l ↦ by
    have key := (Submodule.mem_bot A).mp <| b.apply_mem_of_monomial_degree_le
      (defect R b (b l)) ⊥ d (fun m τ hτ ↦ by simp [defect, h l m τ hτ]) y hp
    simpa using key : ((defect R b).flip y).flip p = 0) x
  simp only [defect, LinearMap.flip_apply, LinearMap.mk₂_apply, LinearMap.zero_apply,
    LinearMap.coe_mk, AddHom.coe_mk] at hx; rw [← sub_eq_zero, ← hx]; abel

private theorem commRel (b : Module.Basis ι A L) (d : ℕ) : CommRel R b d := by
  induction d using Nat.strong_induction_on with | _ d ih =>
  refine commRel_of_basis R b fun l m τ hτ ↦ ?_
  have step_lt {l m : ι} (hml : m < l) : act R b (b l) (act R b (b m) (monomial τ 1)) =
      act R b (b m) (act R b (b l) (monomial τ 1)) + act R b ⁅b l, b m⁆ (monomial τ 1) := by
    by_cases hm : ∀ i ∈ τ.support, m ≤ i; · exact act_comm_of_lt R b hml hm
    obtain ⟨ν, Ψ, hνm, hνΨ, rfl⟩ := τ.exists_eq_single_add_of_not_forall_le hm
    have hΨ : Ψ.degree < d := by simp at hτ; omega
    have hΨm : (monomial Ψ 1 : S) ∈ S≤ Ψ.degree := monomial_mem_restrictTotalDegree le_rfl 1
    rw [act_act_eq_of_lt R b (hνm.trans hml) hνm hνΨ (ih _ hΨ),
      act_act_eq_of_lt R b hνm (hνm.trans hml) hνΨ (ih _ hΨ), monomial_single_add, pow_one,
      ← act_of_le R b hνΨ, ih _ hΨ ⁅b l, b m⁆ (b ν) _ hΨm, ih _ hΨ (b l) (b m) _ hΨm,
      map_add, leibniz_lie (b l) (b m) (b ν), map_add, LinearMap.add_apply]; abel
  rcases lt_trichotomy m l with hml | rfl | hlm
  · exact step_lt hml
  · rw [lie_self, map_zero, LinearMap.zero_apply, add_zero]
  · rw [step_lt hlm, ← lie_skew, map_neg, LinearMap.neg_apply]; abel
end Construction
end PBWRinehartRep

section PublicPBWRep
open PBWRinehartRep
variable {R : Type u} {A : Type v} {L : Type w} {ι : Type t} [CommRing R] [CommRing A]
  [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L] [LinearOrder ι]
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The PBW Lie–Rinehart representation** of `L` by `R`-linear differential operators on
`MvPolynomial ι A`. -/
noncomputable def pbwToEnd (b : Module.Basis ι A L) :
    L →ₗ⁅R⁆ Module.End R (MvPolynomial ι A) where
  toLinearMap := (act R b).restrictScalars R
  map_lie' {x y} := LinearMap.ext fun p ↦ by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, _root_.mul_apply_eq_comp, LinearMap.coe_restrictScalars,
      commRel R b p.totalDegree x y p ((mem_restrictTotalDegree ι _ p).2 le_rfl)]; abel

/-- `pbwToEnd b` intertwines `A`-scalar multiplication with `LieRinehartModule.smulEnd`. -/
theorem pbwToEnd_smul (b : Module.Basis ι A L) (a : A) (x : L) : pbwToEnd (R := R) b (a • x) =
    LieRinehartModule.smulEnd R A (MvPolynomial ι A) a * pbwToEnd (R := R) b x :=
  LinearMap.ext fun p ↦ by
    rw [_root_.mul_apply_eq_comp, LieRinehartModule.smulEnd_apply]
    exact (LinearMap.congr_fun ((act R b).map_smul a x) p).trans (LinearMap.smul_apply a _ p)

/-- `pbwToEnd b` satisfies the Lie–Rinehart Leibniz rule on `MvPolynomial ι A`. -/
theorem pbwToEnd_lie_smul (b : Module.Basis ι A L) (x : L) (a : A) (p : MvPolynomial ι A) :
    pbwToEnd (R := R) b x (a • p) = a • pbwToEnd (R := R) b x p + ⁅x, a⁆ • p :=
  liftLeibniz_lie_smul R b _ x a p

/-- Action of a basis vector `b l` on a monomial `monomial σ c` whose variables are `≥ l`. -/
theorem pbwToEnd_basis_monomial_of_le (b : Module.Basis ι A L) {l : ι} {σ : ι →₀ ℕ} (c : A)
    (h : ∀ i ∈ σ.support, l ≤ i) : pbwToEnd (R := R) b (b l) (monomial σ c) =
      C ⁅b l, c⁆ * monomial σ 1 + X l * monomial σ c := by
  have h1 : pbwToEnd (R := R) b (b l) (monomial σ 1) = X l * monomial σ 1 := act_of_le R b h
  conv_lhs =>
    rw [show (monomial σ c : MvPolynomial ι A) = c • monomial σ 1 by simp [smul_monomial],
      pbwToEnd_lie_smul, h1, ← C_mul', ← C_mul', add_comm, mul_left_comm]
    arg 2; rw [C_mul_monomial, mul_one]

/-- On degree `≤ d`, `pbwToEnd b x` acts as `b.constr A X x * ·` up to degree `≤ d`. -/
theorem pbwToEnd_sub_mul_mem_restrictTotalDegree (b : Module.Basis ι A L) {d : ℕ} (x : L)
    {p : MvPolynomial ι A} (hp : p ∈ MvPolynomial.restrictTotalDegree ι A d) :
    pbwToEnd (R := R) b x p - b.constr A X x * p ∈ MvPolynomial.restrictTotalDegree ι A d :=
  act_eq_approx R b le_rfl x hp ▸ degreeBound_approx R b d d x p hp

/-- `pbwToEnd b x` raises total degree by at most one. -/
theorem pbwToEnd_mem_restrictTotalDegree (b : Module.Basis ι A L) {d : ℕ} (x : L)
    {p : MvPolynomial ι A} (hp : p ∈ MvPolynomial.restrictTotalDegree ι A d) :
    pbwToEnd (R := R) b x p ∈ MvPolynomial.restrictTotalDegree ι A (d + 1) :=
  DegreeBound.mem (R := R) (fun _ y _ h ↦ pbwToEnd_sub_mul_mem_restrictTotalDegree b y h) x hp

/-- Evaluating `pbwToEnd b x` at `1 : MvPolynomial ι A` yields `b.constr A X x`. -/
@[simp] theorem pbwToEnd_apply_one (b : Module.Basis ι A L) (x : L) :
    pbwToEnd (R := R) b x 1 = b.constr A X x := by
  let f : L →ₗ[A] MvPolynomial ι A :=
    { toFun z := pbwToEnd (R := R) b z 1, map_add' _ _ := by simp
      map_smul' _ _ := by
        simp [pbwToEnd_smul, _root_.mul_apply_eq_comp, LieRinehartModule.smulEnd_apply] }
  change f x = b.constr A X x; refine LinearMap.congr_fun (b.ext fun i ↦ ?_) x
  simpa [f, monomial_zero] using
    pbwToEnd_basis_monomial_of_le (R := R) b (l := i) (σ := 0) 1 (by simp)

/-- The PBW Lie–Rinehart representation `LieRinehartAlgebra.pbwToEnd b` is injective. -/
theorem pbwToEnd_injective (b : Module.Basis ι A L) :
    Function.Injective (pbwToEnd (R := R) b) := fun x y hxy ↦ b.repr.injective <| by
  have h1 : b.constr A (X : ι → MvPolynomial ι A) (x - y) = 0 := by
    rw [← pbwToEnd_apply_one (R := R) b, map_sub, hxy, sub_self, LinearMap.zero_apply]
  ext i
  have hcoord : (b.coord i : L →ₗ[A] A) =
      (MvPolynomial.lcoeff A (Finsupp.single i 1)).comp (b.constr A X) := b.ext fun j ↦ by
    classical
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      LinearMap.comp_apply, Module.Basis.constr_basis, MvPolynomial.lcoeff_apply, coeff_X]
    by_cases hij : j = i; · subst hij; simp
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      ite_eq_right_iff.mpr fun h ↦ absurd (Finsupp.single_left_injective one_ne_zero h) hij]
  have hi := congrArg (MvPolynomial.lcoeff A (Finsupp.single i 1)) h1
  rw [← LinearMap.comp_apply, ← hcoord, map_zero, Module.Basis.coord_apply] at hi
  simpa [map_sub, sub_eq_zero] using hi

/-- `MvPolynomial ι A` equipped with `LieRinehartAlgebra.pbwToEnd b` is a `LieRinehartModule`. -/
theorem pbwRinehartModule (b : Module.Basis ι A L) :
    let _ := LieRingModule.compLieHom (MvPolynomial ι A) (pbwToEnd (R := R) b)
    let _ := LieModule.compLieHom (MvPolynomial ι A) (pbwToEnd (R := R) b)
    LieRinehartModule A L (MvPolynomial ι A) :=
  let _ := LieRingModule.compLieHom (MvPolynomial ι A) (pbwToEnd (R := R) b)
  let _ := LieModule.compLieHom (MvPolynomial ι A) (pbwToEnd (R := R) b)
  { smul_lie_eq_smul' a x p := by
      change pbwToEnd (R := R) b (a • x) p = a • pbwToEnd (R := R) b x p
      rw [pbwToEnd_smul, _root_.mul_apply_eq_comp, LieRinehartModule.smulEnd_apply]
    leibniz_smul' x a p := (pbwToEnd_lie_smul (R := R) b x a p).trans (add_comm _ _) }

private theorem pbwToEnd_basis_pow_one (b : Module.Basis ι A L) (i : ι) :
    ∀ k : ℕ, (pbwToEnd (R := R) b (b i) ^ k) 1 = monomial (Finsupp.single i k) 1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', _root_.mul_apply_eq_comp, pbwToEnd_basis_pow_one b i k,
      pbwToEnd_basis_monomial_of_le (R := R) b (1 : A) fun j hj ↦ by
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hj)],
      LieRinehartRing.lie_one_right, map_zero, zero_mul, zero_add, ← pow_one (X i),
      ← monomial_single_add, add_comm, ← Finsupp.single_add, add_comm k 1]

/-- **Direct-sum disjointness in `Module.End R (MvPolynomial ι A)`** at `1 : MvPolynomial ι A`. -/
theorem eq_zero_of_pbwToEnd_add_sum_smul_pow_sub {p : ℕ} [Fact p.Prime]
    (b : Module.Basis ι A L) (y : ι → L) (z : L) (s : Finset ι) (d : ι → A)
    (h : pbwToEnd (R := R) b z + ∑ i ∈ s, LieRinehartModule.smulEnd R A (MvPolynomial ι A)
      (d i) * (pbwToEnd (R := R) b (b i) ^ p - pbwToEnd (R := R) b (y i)) = 0) :
    z = 0 ∧ ∀ i ∈ s, d i = 0 := by
  classical
  have hp : Nat.Prime p := Fact.out
  have hone : (1 : MvPolynomial ι A) ∈ MvPolynomial.restrictTotalDegree ι A 0 :=
    monomial_mem_restrictTotalDegree (by simp) 1
  have hymem (i : ι) : d i • pbwToEnd (R := R) b (y i) 1 ∈ MvPolynomial.restrictTotalDegree ι A 1 :=
    Submodule.smul_mem _ (d i) (pbwToEnd_mem_restrictTotalDegree (R := R) b (y i) hone)
  have hd : ∀ j ∈ s, d j = 0 := fun j hj ↦ by
    have hdeg : 1 < (Finsupp.single j p).degree := by simpa using hp.one_lt
    have hc := congrArg (MvPolynomial.lcoeff A (Finsupp.single j p)) (LinearMap.congr_fun h 1)
    simp only [LinearMap.add_apply, LinearMap.sum_apply, _root_.mul_apply_eq_comp,
      LieRinehartModule.smulEnd_apply, LinearMap.sub_apply, pbwToEnd_basis_pow_one, map_add,
      map_sub, map_sum, map_zero, LinearMap.zero_apply, MvPolynomial.lcoeff_apply] at hc
    rw [coeff_eq_zero_of_mem_restrictTotalDegree
        (pbwToEnd_mem_restrictTotalDegree (R := R) b z hone) hdeg, zero_add,
      Finset.sum_eq_single j (fun i _ hij ↦ by
        rw [coeff_eq_zero_of_mem_restrictTotalDegree (hymem i) hdeg, sub_zero, smul_monomial,
          smul_eq_mul, mul_one, coeff_monomial, ite_eq_right_iff.mpr fun heq ↦
            absurd ((Finsupp.single_left_inj hp.ne_zero).mp heq) hij])
        (fun hj' ↦ absurd hj hj'),
      coeff_eq_zero_of_mem_restrictTotalDegree (hymem j) hdeg, sub_zero, smul_monomial,
      smul_eq_mul, mul_one, coeff_monomial, ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0] at hc
    exact hc
  rw [Finset.sum_eq_zero fun i hi ↦ by rw [hd i hi, LieRinehartModule.smulEnd_zero, zero_mul],
    add_zero] at h
  exact ⟨pbwToEnd_injective b (h.trans (map_zero (pbwToEnd (R := R) b)).symm), hd⟩
end PublicPBWRep
end LieRinehartAlgebra

/-! ### Part 2: Dokas's Proposition for Free Restricted Lie–Rinehart Algebras -/

namespace IsRestrictedLieRinehart
section Dokas
open LieRinehartAlgebra

@[instance_reducible] private noncomputable def dokasOrder (ι : Type t) : LinearOrder ι :=
  let _ := Classical.decRel (WellOrderingRel (α := ι)); linearOrderOfSTO WellOrderingRel

section OrderedDokas
variable (R : Type u) (p : ℕ) {A : Type v} {L : Type w} {ι : Type t} [CommRing R] [CharP R p]
  [Fact p.Prime] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L]
  [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra R A L]
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "S" => MvPolynomial ι A
local notation "smulE" => LieRinehartModule.smulEnd R A (MvPolynomial ι A)

include R in
private lemma charP_algebra_nontrivial [Nontrivial A] : CharP A p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
    rw [← map_natCast (algebraMap R A), CharP.cast_eq_zero, map_zero]

include R in
private lemma add_pow_prime_algebra (a b : A) : (a + b) ^ p = a ^ p + b ^ p := by
  rcases subsingleton_or_nontrivial A with _ | _; · exact Subsingleton.elim _ _
  have : CharP A p := charP_algebra_nontrivial R p; exact add_pow_char a b p

include R in
private lemma lie_pow_prime_eq_zero (w : L) (a : A) : ⁅w, a ^ p⁆ = 0 := by
  rcases subsingleton_or_nontrivial A with _ | _; · exact Subsingleton.elim _ _
  have : CharP A p := charP_algebra_nontrivial R p; have : ExpChar A p := ExpChar.prime Fact.out
  exact (anchor R A L w).map_pow_expChar_eq_zero p (Fact.out : p.Prime).one_lt a

private lemma lie_pow_prime_end (U V : Module.End R S) :
    ⁅U ^ p, V⁆ = (LieAlgebra.ad R (Module.End R S) U ^ p) V := by
  let _ := RestrictedLieAlgebra.ofAssociative R p (Module.End R S)
  rw [← RestrictedLieAlgebra.pMap_ofAssociative (R := R) (p := p) U, RestrictedLieAlgebra.pMap_lie]

variable [LinearOrder ι]

omit [CharP R p] [Fact p.Prime] in
private lemma ad_pbwToEnd_pow (b : Module.Basis ι A L) (x w : L) :
    ∀ k : ℕ, (LieAlgebra.ad R (Module.End R S) (pbwToEnd (R := R) b x) ^ k)
        (pbwToEnd (R := R) b w) = pbwToEnd (R := R) b ((LieAlgebra.ad R L x ^ k) w)
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ', _root_.mul_apply_eq_comp, ad_pbwToEnd_pow b x w k, pow_succ',
      _root_.mul_apply_eq_comp, LieAlgebra.ad_apply, LieAlgebra.ad_apply, LieHom.map_lie]

private noncomputable def pbwPhi (b : Module.Basis ι A L) (y : ι → L) (i : ι) : Module.End R S :=
  pbwToEnd (R := R) b (b i) ^ p - pbwToEnd (R := R) b (y i)

private noncomputable def pbwRem (b : Module.Basis ι A L) (y : ι → L) (x : L) : Module.End R S :=
  (b.repr x).sum fun i c ↦ smulE (c ^ p) * pbwPhi R p b y i

private lemma pbwRem_commute_pbwToEnd (b : Module.Basis ι A L) (y : ι → L)
    (hy : ∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p) (x w : L) :
    pbwRem R p b y x * pbwToEnd (R := R) b w = pbwToEnd (R := R) b w * pbwRem R p b y x := by
  rw [pbwRem, Finsupp.sum, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hphi : pbwPhi R p b y i * pbwToEnd (R := R) b w =
      pbwToEnd (R := R) b w * pbwPhi R p b y i := by
    have had : ⁅pbwToEnd (R := R) b (b i) ^ p, pbwToEnd (R := R) b w⁆ =
        ⁅pbwToEnd (R := R) b (y i), pbwToEnd (R := R) b w⁆ := by
      rw [lie_pow_prime_end, ad_pbwToEnd_pow R, ← hy i, LieAlgebra.ad_apply,
        ← (pbwToEnd (R := R) b).map_lie]
    simp only [Ring.lie_def] at had
    rw [pbwPhi, sub_mul, mul_sub, ← sub_eq_zero, sub_sub_sub_comm, had, sub_self]
  have hsm : smulE (b.repr x i ^ p) * pbwToEnd (R := R) b w =
      pbwToEnd (R := R) b w * smulE (b.repr x i ^ p) := LinearMap.ext fun q ↦ by
    simp only [_root_.mul_apply_eq_comp, LieRinehartModule.smulEnd_apply, pbwToEnd_lie_smul,
      lie_pow_prime_eq_zero R p w, zero_smul, add_zero]
  rw [mul_assoc, hphi, ← mul_assoc, hsm, mul_assoc]

omit [CharP R p] in
private lemma pbwRem_basis (b : Module.Basis ι A L) (y : ι → L) (i : ι) :
    pbwRem R p b y (b i) = pbwPhi R p b y i := by
  rw [pbwRem, b.repr_self, Finsupp.sum_single_index (by simp [zero_pow (Fact.out :
    p.Prime).ne_zero]), one_pow, LieRinehartModule.smulEnd_one, one_mul]

private lemma pbwRem_add (b : Module.Basis ι A L) (y : ι → L) (u v : L) :
    pbwRem R p b y (u + v) = pbwRem R p b y u + pbwRem R p b y v := by
  rw [pbwRem, map_add, Finsupp.sum_add_index' (fun _ ↦ by simp [zero_pow (Fact.out :
    p.Prime).ne_zero]) (fun _ _ _ ↦ by rw [add_pow_prime_algebra R p,
      LieRinehartModule.smulEnd_add, add_mul])]; rfl

omit [CharP R p] in
private lemma pbwRem_smul_base (b : Module.Basis ι A L) (y : ι → L) (a : A) (x : L) :
    pbwRem R p b y (a • x) = smulE (a ^ p) * pbwRem R p b y x := by
  rw [pbwRem, pbwRem, map_smul, Finsupp.sum_smul_index' (fun _ ↦ by simp [zero_pow (Fact.out :
    p.Prime).ne_zero])]
  simp only [Finsupp.sum]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [smul_eq_mul, mul_pow, LieRinehartModule.smulEnd_mul, mul_assoc]

omit [CharP R p] in
private lemma pbwRem_smul_ring (b : Module.Basis ι A L) (y : ι → L) (r : R) (x : L) :
    pbwRem R p b y (r • x) = r ^ p • pbwRem R p b y x := by
  rw [← algebraMap_smul A r x, pbwRem_smul_base]; ext q; simp [← map_pow, Algebra.smul_def]

private lemma pbw_smul_pow_prime (b : Module.Basis ι A L) (a : A) (x : L) :
    pbwToEnd (R := R) b (a • x) ^ p = smulE (a ^ p) * pbwToEnd (R := R) b x ^ p +
      pbwToEnd (R := R) b ((((anchor R A L (a • x) : A →ₗ[R] A) ^ (p - 1)) a) • x) := by
  have hmod := Module.End.smulEnd_mul_pow_prime (R := R) (p := p) (anchor R A L x)
    (pbwToEnd (R := R) b x) (fun e q ↦ by rw [pbwToEnd_lie_smul, anchor_apply, add_comm]) a
  rwa [show (a • anchor R A L x : Derivation R A A) = anchor R A L (a • x) from
    ((anchor R A L).map_smul_apply a x).symm, ← pbwToEnd_smul, ← pbwToEnd_smul] at hmod

private lemma exists_pbw_pMap (b : Module.Basis ι A L) (y : ι → L) (x : L) :
    ∃ z : L, pbwToEnd (R := R) b x ^ p = pbwToEnd (R := R) b z + pbwRem R p b y x := by
  obtain ⟨c, rfl⟩ : ∃ c : ι →₀ A, b.repr.symm c = x := ⟨b.repr x, b.repr.symm_apply_apply x⟩
  induction c using Finsupp.induction with
  | zero => exact ⟨0, by simp [pbwRem, zero_pow (Fact.out : p.Prime).ne_zero]⟩
  | single_add i a c _ _ ih =>
    rw [map_add, Module.Basis.repr_symm_single]; obtain ⟨z₂, hz₂⟩ := ih
    let z₁ : L := a ^ p • y i + (((anchor R A L (a • b i) : A →ₗ[R] A) ^ (p - 1)) a) • b i
    have hz₁ : pbwToEnd (R := R) b (a • b i) ^ p =
        pbwToEnd (R := R) b z₁ + pbwRem R p b y (a • b i) := by
      rw [pbw_smul_pow_prime, show pbwToEnd (R := R) b (b i) ^ p = pbwToEnd (R := R) b (y i) +
        pbwPhi R p b y i by simp [pbwPhi], mul_add, pbwRem_smul_base, pbwRem_basis]
      simp only [z₁, map_add, pbwToEnd_smul]; abel
    refine ⟨z₁ + z₂ + LieAlgebra.jacobsonSum L p (a • b i) (b.repr.symm c), ?_⟩
    rw [map_add, LieAlgebra.add_pow_prime_eq_add_jacobsonSum (R := R) (p := p),
      hz₁, hz₂, ← (pbwToEnd (R := R) b).map_jacobsonSum, pbwRem_add]; simp only [map_add]; abel

@[instance_reducible]
private noncomputable def restrictedLieAlgebraOfOrderedBasis (b : Module.Basis ι A L) (y : ι → L)
    (hy : ∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p) :
    RestrictedLieAlgebra R p L :=
  let dokasPMap (x : L) : L := Classical.choose (exists_pbw_pMap R p b y x)
  have hspec (x : L) : pbwToEnd (R := R) b x ^ p =
      pbwToEnd (R := R) b (dokasPMap x) + pbwRem R p b y x :=
    Classical.choose_spec (exists_pbw_pMap R p b y x)
  RestrictedLieAlgebra.ofPMap R p L dokasPMap
    (fun r x ↦ pbwToEnd_injective (R := R) b <| add_right_cancel <| by
      have h1 := hspec (r • x); have h2 := congrArg (r ^ p • ·) (hspec x)
      rw [map_smul (pbwToEnd (R := R) b), smul_pow] at h1
      rw [smul_add, ← map_smul (pbwToEnd (R := R) b), ← pbwRem_smul_ring] at h2
      exact h1.symm.trans h2)
    (fun x ↦ LinearMap.ext fun w ↦ pbwToEnd_injective (R := R) b <| by
      rw [LieAlgebra.ad_apply, (pbwToEnd (R := R) b).map_lie, eq_sub_of_add_eq (hspec x).symm,
        sub_lie, Ring.lie_def (pbwRem R p b y x), pbwRem_commute_pbwToEnd R p b y hy x w,
        sub_self, sub_zero, lie_pow_prime_end, ad_pbwToEnd_pow R])
    (fun u v ↦ pbwToEnd_injective (R := R) b <| add_right_cancel <| by
      have huv := hspec (u + v)
      rw [map_add, LieAlgebra.add_pow_prime_eq_add_jacobsonSum (R := R) (p := p),
        hspec u, hspec v, ← (pbwToEnd (R := R) b).map_jacobsonSum] at huv
      rw [map_add, map_add, ← huv, pbwRem_add]; abel)

private theorem orderedBasis_spec (b : Module.Basis ι A L) (y : ι → L)
    (hy : ∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p) :
    let r := restrictedLieAlgebraOfOrderedBasis R p b y hy
    (let _ := r; IsRestrictedLieRinehart R p A L) ∧
      ∀ i : ι, @RestrictedLieAlgebra.pMap R p L _ _ _ _ _ r (b i) = y i := by
  let r := restrictedLieAlgebraOfOrderedBasis R p b y hy; let _ := r
  have hspec (x : L) : pbwToEnd (R := R) b x ^ p =
      pbwToEnd (R := R) b (@RestrictedLieAlgebra.pMap R p L _ _ _ _ _ r x) + pbwRem R p b y x :=
    Classical.choose_spec (exists_pbw_pMap R p b y x)
  refine ⟨⟨fun x ↦ anchor_eq_pMap_of_ad_eq_pow_of_basis b (RestrictedLieAlgebra.ad_pMap x),
    fun a x ↦ pbwToEnd_injective (R := R) b ?_⟩, fun i ↦ pbwToEnd_injective (R := R) b ?_⟩
  · have hax := hspec (a • x)
    rw [pbw_smul_pow_prime, hspec x, mul_add, ← pbwRem_smul_base] at hax
    change pbwToEnd (R := R) b (RestrictedLieAlgebra.pOp (R := R) (p := p) (a • x)) =
      pbwToEnd (R := R) b (a ^ p • RestrictedLieAlgebra.pOp (R := R) (p := p) x + _)
    rw [map_add, pbwToEnd_smul]; exact add_right_cancel (by rw [← hax]; abel)
  · have hbi := hspec (b i); rw [pbwRem_basis, pbwPhi] at hbi
    change pbwToEnd (R := R) b (RestrictedLieAlgebra.pOp (R := R) (p := p) (b i)) =
      pbwToEnd (R := R) b (y i)
    exact add_right_cancel (by rw [← hbi]; abel)
end OrderedDokas

variable {R : Type u} {p : ℕ} {A : Type v} {L : Type w} {ι : Type t} [CommRing R] [CharP R p]
  [Fact p.Prime] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L]
  [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra R A L]

/-- **Dokas's restricted structure constructor** from an `A`-basis `b` and `y` with
`ad (y i) = ad (b i) ^ p`. -/
@[instance_reducible] noncomputable def restrictedLieAlgebraOfBasis (b : Module.Basis ι A L)
    (y : ι → L) (hy : ∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p) :
    RestrictedLieAlgebra R p L :=
  let _ := dokasOrder ι; restrictedLieAlgebraOfOrderedBasis R p b y hy

/-- `restrictedLieAlgebraOfBasis b y hy` satisfies `IsRestrictedLieRinehart R p A L`. -/
theorem ofBasis (b : Module.Basis ι A L) (y : ι → L)
    (hy : ∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p) :
    let _ := restrictedLieAlgebraOfBasis b y hy; IsRestrictedLieRinehart R p A L :=
  let _ := dokasOrder ι; (orderedBasis_spec R p b y hy).1

/-- Evaluating `pMap` of `restrictedLieAlgebraOfBasis b y hy` on `b i` yields `y i`. -/
@[simp] theorem pMap_restrictedLieAlgebraOfBasis_basis (b : Module.Basis ι A L) (y : ι → L)
    (hy : ∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p) (i : ι) :
    let _ := restrictedLieAlgebraOfBasis b y hy
    RestrictedLieAlgebra.pOp (R := R) (p := p) (b i) = y i :=
  let _ := dokasOrder ι; (orderedBasis_spec R p b y hy).2 i

/-- Two restricted Lie–Rinehart structures on `L` agreeing on an `A`-basis `b` are equal. -/
theorem eq_of_basis_eq {r₁ r₂ : RestrictedLieAlgebra R p L}
    (h₁ : let _ := r₁; IsRestrictedLieRinehart R p A L)
    (h₂ : let _ := r₂; IsRestrictedLieRinehart R p A L) (b : Module.Basis ι A L)
    (hb : ∀ i : ι, @RestrictedLieAlgebra.pMap R p L _ _ _ _ _ r₁ (b i) =
      @RestrictedLieAlgebra.pMap R p L _ _ _ _ _ r₂ (b i)) : r₁ = r₂ := by
  have hp_eq : @RestrictedLieAlgebra.pMap R p L _ _ _ _ _ r₁ =
      @RestrictedLieAlgebra.pMap R p L _ _ _ _ _ r₂ := by
    ext x
    obtain ⟨c, rfl⟩ : ∃ c : ι →₀ A, b.repr.symm c = x := ⟨b.repr x, b.repr.symm_apply_apply x⟩
    induction c using Finsupp.induction with
    | zero =>
      rw [map_zero]; exact (@RestrictedLieAlgebra.pMap_zero R p L _ _ _ _ _ r₁).trans
        (@RestrictedLieAlgebra.pMap_zero R p L _ _ _ _ _ r₂).symm
    | single_add i a c _ _ ih =>
      let f (r : RestrictedLieAlgebra R p L) := @RestrictedLieAlgebra.pMap R p L _ _ _ _ _ r
      have had (r : RestrictedLieAlgebra R p L) (u v : L) :
          f r (u + v) = f r u + f r v + LieAlgebra.jacobsonSum L p u v :=
        let _ := r; RestrictedLieAlgebra.pMap_add u v
      have hsm (r : RestrictedLieAlgebra R p L) (_ : let _ := r; IsRestrictedLieRinehart R p A L)
          (u : L) : f r (a • u) =
            a ^ p • f r u + (((anchor R A L (a • u) : A →ₗ[R] A) ^ (p - 1)) a) • u :=
        let _ := r; pMap_smul_base (R := R) (p := p) a u
      change f r₁ (b.repr.symm (Finsupp.single i a + c)) =
        f r₂ (b.repr.symm (Finsupp.single i a + c))
      rw [map_add, Module.Basis.repr_symm_single, had r₁, had r₂, hsm r₁ h₁, hsm r₂ h₂,
        show f r₁ (b i) = f r₂ (b i) from hb i, show f r₁ (b.repr.symm c) = f r₂ _ from ih]
  cases r₁; cases r₂; dsimp only at hp_eq; subst hp_eq; rfl

/-- **Dokas's Proposition (existence and uniqueness)**: over arbitrary `(R, A, L)` with `R` of
prime characteristic `p`, an `A`-basis `b`, and `y` with `ad (y i) = ad (b i) ^ p`, there is a
unique restricted Lie–Rinehart structure extending `y`. -/
theorem existsUnique_of_basis (b : Module.Basis ι A L) (y : ι → L)
    (hy : ∀ i : ι, LieAlgebra.ad R L (y i) = LieAlgebra.ad R L (b i) ^ p) :
    ∃! r : RestrictedLieAlgebra R p L, (let _ := r; IsRestrictedLieRinehart R p A L) ∧
      ∀ i : ι, @RestrictedLieAlgebra.pMap R p L _ _ _ _ _ r (b i) = y i :=
  ⟨restrictedLieAlgebraOfBasis b y hy,
    ⟨ofBasis b y hy, pMap_restrictedLieAlgebraOfBasis_basis b y hy⟩,
    fun r' ⟨hr', h'⟩ ↦ eq_of_basis_eq (r₁ := r') hr' (ofBasis b y hy) b fun i ↦
      (h' i).trans (pMap_restrictedLieAlgebraOfBasis_basis b y hy i).symm⟩

/-- Existence of a restricted Lie–Rinehart structure from inner `p`-th adjoint powers on `b`. -/
theorem nonempty_of_basis (b : Module.Basis ι A L)
    (hy : ∀ i : ι, ∃ y : L, LieAlgebra.ad R L y = LieAlgebra.ad R L (b i) ^ p) :
    Nonempty {r : RestrictedLieAlgebra R p L // let _ := r; IsRestrictedLieRinehart R p A L} :=
  ⟨⟨restrictedLieAlgebraOfBasis b (fun i ↦ (hy i).choose) (fun i ↦ (hy i).choose_spec),
    ofBasis b _ _⟩⟩

/-- Existence of a restricted Lie–Rinehart structure for `[Module.Free A L]` from basis `ad^p`. -/
theorem exists_of_free [Module.Free A L] (hy : ∀ i : Module.Free.ChooseBasisIndex A L,
      ∃ y : L, LieAlgebra.ad R L y = LieAlgebra.ad R L (Module.Free.chooseBasis A L i) ^ p) :
    ∃ r : RestrictedLieAlgebra R p L, let _ := r; IsRestrictedLieRinehart R p A L :=
  let ⟨r⟩ := nonempty_of_basis (Module.Free.chooseBasis A L) hy; ⟨r.1, r.2⟩

/-- Existence of a restricted Lie–Rinehart structure for `[Module.Free A L]` from `∀ x, ad^p`. -/
theorem exists_of_free_of_forall_ad_pow [Module.Free A L]
    (hy : ∀ x : L, ∃ y : L, LieAlgebra.ad R L y = LieAlgebra.ad R L x ^ p) :
    ∃ r : RestrictedLieAlgebra R p L, let _ := r; IsRestrictedLieRinehart R p A L :=
  exists_of_free fun i ↦ hy (Module.Free.chooseBasis A L i)
end Dokas

/-! ### Part 3: Non-Vacuity and Separation Witnesses -/

section Witnesses
open scoped TensorProduct

private lemma bracket_smul_derivation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (c₁ c₂ : R) (d : Derivation R A A) : ⁅c₁ • d, c₂ • d⁆ = 0 :=
  Derivation.ext fun f ↦ by
    simp only [Derivation.commutator_apply, smul_apply, Derivation.map_smul, smul_smul,
      zero_apply]
    rw [mul_comm c₁ c₂, sub_self]

private noncomputable def actionBasisFin {R A g : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing g] [LieAlgebra R g] (α : g →ₗ⁅R⁆ Derivation R A A) {n : ℕ}
    (eg : g ≃ₗ[R] (Fin n → R)) : Module.Basis (Fin n) A (LieRinehartAlgebra.Action A α) :=
  let e : (A ⊗[R] g) ≃ₗ[A] LieRinehartAlgebra.Action A α :=
    { toFun := (LieRinehartAlgebra.Action.toTensorEquivPlain).symm
      invFun := LieRinehartAlgebra.Action.toTensorEquivPlain
      map_add' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl
      map_smul' a t := TensorProduct.inductionOn t (fun c x ↦ by
        change (LieRinehartAlgebra.Action.toTensorEquivPlain).symm (a • (c ⊗ₜ[R] x)) =
          a • LieRinehartAlgebra.Action.tmul c x
        rw [TensorProduct.smul_tmul', smul_eq_mul, LieRinehartAlgebra.Action.smul_tmul]; rfl)
        fun s₁ s₂ h₁ h₂ ↦ by
          change (LieRinehartAlgebra.Action.toTensorEquivPlain).symm (a • (s₁ + s₂)) =
            a • ((LieRinehartAlgebra.Action.toTensorEquivPlain).symm s₁ +
              (LieRinehartAlgebra.Action.toTensorEquivPlain).symm s₂)
          rw [smul_add, smul_add]; exact congrArg₂ (· + ·) h₁ h₂ }
  (((Pi.basisFun R (Fin n)).map eg.symm).baseChange A).map e

private lemma actionBasisFin_apply {R A g : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing g] [LieAlgebra R g] (α : g →ₗ⁅R⁆ Derivation R A A) {n : ℕ}
    (eg : g ≃ₗ[R] (Fin n → R)) (i : Fin n) :
    actionBasisFin α eg i = LieRinehartAlgebra.Action.tmul 1 (eg.symm (Pi.single i 1)) := by
  simp only [actionBasisFin, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    Pi.basisFun_apply]
  rfl

/-- Non-vacuity and separation witness for `IsRestrictedLieRinehart` on a non-abelian,
non-centerless rank-`2` free transformation Lie–Rinehart algebra over `Polynomial (ZMod p)`. -/
theorem exists_nonabelian_noncenterless_free_action_witness (p : ℕ) [Fact p.Prime] :
    let _ := LieRing.ofAssociativeRing (A := Fin 2 → ZMod p)
    let α : (Fin 2 → ZMod p) →ₗ⁅ZMod p⁆
        Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p)) :=
      { toFun v := v 0 • Polynomial.derivative', map_add' _ _ := by simp [add_smul]
        map_smul' _ _ := by simp [mul_smul]
        map_lie' {u v} := by
          rw [show ⁅u, v⁆ = 0 from by rw [Ring.lie_def, mul_comm, sub_self],
            Pi.zero_apply, zero_smul]
          exact (bracket_smul_derivation _ _ _).symm }
    ∃ b : Module.Basis (Fin 2) (Polynomial (ZMod p))
        (LieRinehartAlgebra.Action (Polynomial (ZMod p)) α),
      ⁅b 0, Polynomial.X⁆ = (1 : Polynomial (ZMod p)) ∧
      ⁅b 0, (Polynomial.X : Polynomial (ZMod p)) • b 0⁆ ≠ 0 ∧ b 1 ≠ 0 ∧
      LieAlgebra.ad (ZMod p) (LieRinehartAlgebra.Action (Polynomial (ZMod p)) α) (b 1) = 0 ∧
      ∃ r₁ r₂ : RestrictedLieAlgebra (ZMod p) p
          (LieRinehartAlgebra.Action (Polynomial (ZMod p)) α), r₁ ≠ r₂ ∧
        (let _ := r₁; IsRestrictedLieRinehart (ZMod p) p (Polynomial (ZMod p))
            (LieRinehartAlgebra.Action (Polynomial (ZMod p)) α)) ∧
        (let _ := r₂; IsRestrictedLieRinehart (ZMod p) p (Polynomial (ZMod p))
            (LieRinehartAlgebra.Action (Polynomial (ZMod p)) α)) ∧
        @RestrictedLieAlgebra.pMap (ZMod p) p _ _ _ _ _ _ r₁
            ((Polynomial.X : Polynomial (ZMod p)) • b 0) =
          (Polynomial.X : Polynomial (ZMod p)) • b 0 ∧
        (Polynomial.X : Polynomial (ZMod p)) • b 0 ≠ 0 := by
  intro _ α; let A := Polynomial (ZMod p); let L := LieRinehartAlgebra.Action A α
  let b := actionBasisFin α (LinearEquiv.refl (ZMod p) (Fin 2 → ZMod p))
  have hb (i : Fin 2) : b i = .tmul 1 (Pi.single i 1) := actionBasisFin_apply α _ i
  have hcomm (u v : Fin 2 → ZMod p) : ⁅u, v⁆ = 0 := by rw [Ring.lie_def, mul_comm, sub_self]
  have hb0X : ⁅b 0, (Polynomial.X : A)⁆ = 1 := by
    rw [hb 0, LieRinehartAlgebra.Action.lie_apply_tmul]; simp [α, Polynomial.derivative'_apply]
  have hb0_ne : ⁅b 0, (Polynomial.X : A) • b 0⁆ ≠ 0 := by
    rw [LieRinehartRing.leibniz_smul_right, lie_self, smul_zero, zero_add, hb0X, one_smul]
    exact b.ne_zero 0
  have had1 : LieAlgebra.ad (ZMod p) L (b 1) = 0 := LinearMap.ext fun w ↦ by
    rw [LieAlgebra.ad_apply, LinearMap.zero_apply]
    induction w using LieRinehartAlgebra.Action.induction_on with
    | add _ _ h₁ h₂ => rw [lie_add, h₁, h₂, add_zero]
    | tmul_mem a v => rw [hb 1, LieRinehartAlgebra.Action.lie_tmul, hcomm]; simp [α]
  have had0_pow (k : ℕ) (a : A) (v : Fin 2 → ZMod p) : (LieAlgebra.ad (ZMod p) L (b 0) ^ k)
      (.tmul (α := α) a v) = .tmul ((((Polynomial.derivative' :
        Derivation (ZMod p) A A) : A →ₗ[ZMod p] A) ^ k) a) v := by
    induction k with | zero => rfl | succ k ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, ih, pow_succ', _root_.mul_apply_eq_comp,
        LieAlgebra.ad_apply, hb 0, LieRinehartAlgebra.Action.lie_tmul, hcomm, show
          α (Pi.single 0 1 : Fin 2 → ZMod p) = Polynomial.derivative' from by ext; simp [α]]
      simp [α]
  have had0 : LieAlgebra.ad (ZMod p) L (b 0) ^ p = 0 := LinearMap.ext fun w ↦ by
    rw [LinearMap.zero_apply]; induction w using LieRinehartAlgebra.Action.induction_on with
    | add _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
    | tmul_mem a v =>
      rw [had0_pow p a v, _root_.pow_apply_eq_iterate, Derivation.coeFn_coe,
        ← Derivation.powExpChar_apply, Polynomial.powExpChar_derivative'_zmod]; simp
  let y₁ : Fin 2 → L := fun _ ↦ 0; let y₂ : Fin 2 → L := fun i ↦ if i = 0 then 0 else b 1
  have hy (y : Fin 2 → L) (h0 : y 0 = 0) (h1 : y 1 = 0 ∨ y 1 = b 1) (i : Fin 2) :
      LieAlgebra.ad (ZMod p) L (y i) = LieAlgebra.ad (ZMod p) L (b i) ^ p := by
    fin_cases i; · simp [h0, had0]
    rcases h1 with h | h <;> simp [h, had1, zero_pow (Fact.out : p.Prime).ne_zero]
  have hy₁ := hy y₁ rfl (Or.inl rfl); have hy₂ := hy y₂ rfl (Or.inr rfl)
  let r₁ := restrictedLieAlgebraOfBasis b y₁ hy₁; let r₂ := restrictedLieAlgebraOfBasis b y₂ hy₂
  have hne : r₁ ≠ r₂ := fun heq ↦ b.ne_zero 1 <| by
    have h1 := pMap_restrictedLieAlgebraOfBasis_basis b y₁ hy₁ 1
    have h2 := pMap_restrictedLieAlgebraOfBasis_basis b y₂ hy₂ 1
    change @RestrictedLieAlgebra.pMap (ZMod p) p L _ _ _ _ _ r₁ (b 1) = 0 at h1
    change @RestrictedLieAlgebra.pMap (ZMod p) p L _ _ _ _ _ r₂ (b 1) = b 1 at h2
    rw [heq, h2] at h1; exact h1
  have hX_ne : (Polynomial.X : A) • b 0 ≠ 0 := fun h0 ↦ (Polynomial.X_ne_zero (R := ZMod p)) <| by
    simpa [b.repr_self] using congrArg (fun u : L ↦ b.repr u 0) h0
  have hX_pMap : @RestrictedLieAlgebra.pMap (ZMod p) p L _ _ _ _ _ r₁
      ((Polynomial.X : A) • b 0) = (Polynomial.X : A) • b 0 := by
    let _ := r₁; have _ : IsRestrictedLieRinehart (ZMod p) p A L := ofBasis b y₁ hy₁
    have heul : (LieRinehartAlgebra.anchor (ZMod p) A L ((Polynomial.X : A) • b 0) :
        A →ₗ[ZMod p] A) = (Polynomial.eulerDerivation (ZMod p) : A →ₗ[ZMod p] A) :=
      LinearMap.ext fun f ↦ by
        change ⁅(Polynomial.X : A) • b 0, f⁆ = Polynomial.eulerDerivation (ZMod p) f
        rw [LieRinehartRing.lie_smul_eq_mul, hb 0, LieRinehartAlgebra.Action.lie_apply_tmul]
        dsimp [α]; rw [one_mul, smul_apply, Pi.single_eq_same, one_smul,
          Polynomial.derivative'_apply, Polynomial.eulerDerivation_apply]
    have hpow (k : ℕ) : ((Polynomial.eulerDerivation (ZMod p) : A →ₗ[ZMod p] A) ^ k)
        (Polynomial.X : A) = Polynomial.X := by
      induction k with | zero => rfl | succ k ih =>
        rw [pow_succ', _root_.mul_apply_eq_comp, ih]; exact Polynomial.eulerDerivation_X (ZMod p)
    change RestrictedLieAlgebra.pOp ((Polynomial.X : A) • b 0) = _
    rw [pMap_smul_base, pMap_restrictedLieAlgebraOfBasis_basis b y₁ hy₁ 0, smul_zero, zero_add,
      heul, hpow]
  exact ⟨b, hb0X, hb0_ne, b.ne_zero 1, had1,
    ⟨r₁, r₂, hne, ofBasis b y₁ hy₁, ofBasis b y₂ hy₂, hX_pMap, hX_ne⟩⟩

private structure NonRestr3 where toFun : Fin 3 → ZMod 2

private lemma nr3_ext {u v : NonRestr3} (h : ∀ i, u.1 i = v.1 i) : u = v := by
  cases u; cases v; congr; exact funext h

private instance instAddCommGroupNonRestr3 : AddCommGroup NonRestr3 where
  add u v := ⟨u.1 + v.1⟩; zero := ⟨0⟩; neg u := ⟨-u.1⟩; nsmul n u := ⟨n • u.1⟩
  zsmul n u := ⟨n • u.1⟩; add_assoc _ _ _ := nr3_ext fun _ ↦ add_assoc _ _ _
  zero_add _ := nr3_ext fun _ ↦ zero_add _; add_zero _ := nr3_ext fun _ ↦ add_zero _
  neg_add_cancel _ := nr3_ext fun _ ↦ neg_add_cancel _; add_comm _ _ := nr3_ext fun _ ↦ add_comm _ _

private instance instModuleNonRestr3 : Module (ZMod 2) NonRestr3 where
  smul c u := ⟨fun i ↦ c * u.1 i⟩; one_smul _ := nr3_ext fun _ ↦ one_mul _
  mul_smul _ _ _ := nr3_ext fun _ ↦ mul_assoc _ _ _; smul_zero _ := nr3_ext fun _ ↦ mul_zero _
  smul_add _ _ _ := nr3_ext fun _ ↦ mul_add _ _ _; add_smul _ _ _ := nr3_ext fun _ ↦ add_mul _ _ _
  zero_smul _ := nr3_ext fun _ ↦ zero_mul _

@[simp] private lemma nr3_zero (i : Fin 3) : (0 : NonRestr3).1 i = 0 := rfl

@[simp] private lemma nr3_add (u v : NonRestr3) (i : Fin 3) : (u + v).1 i = u.1 i + v.1 i := rfl

@[simp] private lemma nr3_smul (c : ZMod 2) (u : NonRestr3) (i : Fin 3) :
    (c • u).1 i = c * u.1 i := rfl

private def nonRestr3LinEquiv : NonRestr3 ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  { toFun := NonRestr3.toFun, invFun := NonRestr3.mk, map_add' _ _ := rfl
    map_smul' c u := funext fun i ↦ by simp [nr3_smul, smul_eq_mul]
    left_inv _ := rfl, right_inv _ := rfl }

private instance instBracketNonRestr3 : Bracket NonRestr3 NonRestr3 where
  bracket u v := ⟨fun
    | 0 => 0
    | 1 => (u.1 0 * v.1 1 - v.1 0 * u.1 1) + (u.1 0 * v.1 2 - v.1 0 * u.1 2)
    | 2 => u.1 0 * v.1 2 - v.1 0 * u.1 2⟩

private instance instLieRingNonRestr3 : LieRing NonRestr3 where
  add_lie _ _ _ := nr3_ext fun i ↦ by fin_cases i <;> simp [Bracket.bracket] <;> ring
  lie_add _ _ _ := nr3_ext fun i ↦ by fin_cases i <;> simp [Bracket.bracket] <;> ring
  lie_self _ := nr3_ext fun i ↦ by fin_cases i <;> simp [Bracket.bracket]
  leibniz_lie _ _ _ := nr3_ext fun i ↦ by fin_cases i <;> simp only [Bracket.bracket, nr3_add] <;>
    ring

private instance instLieAlgebraNonRestr3 : LieAlgebra (ZMod 2) NonRestr3 where
  lie_smul _ _ _ := nr3_ext fun i ↦ by fin_cases i <;> simp [Bracket.bracket] <;> ring

/-- Separation witness showing that the inner `p`-th adjoint power assumption in Dokas's theorem
is essential: there is a rank-`3` free `Polynomial (ZMod 2)` action Lie–Rinehart algebra with
nonzero anchor admitting no `RestrictedLieAlgebra (ZMod 2) 2` structure. -/
theorem exists_free_nonzero_anchor_nonrestrictable_zmodTwo_witness :
    ∃ (g : Type) (_ : LieRing g) (_ : LieAlgebra (ZMod 2) g)
      (α : g →ₗ⁅ZMod 2⁆ Derivation (ZMod 2) (Polynomial (ZMod 2)) (Polynomial (ZMod 2))),
      let L := LieRinehartAlgebra.Action (Polynomial (ZMod 2)) α
      Module.Free (Polynomial (ZMod 2)) L ∧
      (∃ (x : L) (a : Polynomial (ZMod 2)), ⁅x, a⁆ ≠ 0) ∧
      IsEmpty (RestrictedLieAlgebra (ZMod 2) 2 L) := by
  let A := Polynomial (ZMod 2)
  let α : NonRestr3 →ₗ⁅ZMod 2⁆ Derivation (ZMod 2) A A :=
    { toFun u := u.1 0 • Polynomial.derivative', map_add' _ _ := by simp [add_smul]
      map_smul' _ _ := by simp [mul_smul]
      map_lie' {u v} := by
        rw [show ⁅u, v⁆.1 0 = 0 from rfl, zero_smul]
        exact (bracket_smul_derivation _ _ _).symm }
  let L := LieRinehartAlgebra.Action A α; let b := actionBasisFin α nonRestr3LinEquiv
  let e (i : Fin 3) : NonRestr3 := nonRestr3LinEquiv.symm (Pi.single i 1)
  have hb (i : Fin 3) : b i = .tmul 1 (e i) := actionBasisFin_apply α _ i
  have hanc0 : ⁅b 0, (Polynomial.X : A)⁆ ≠ 0 := by
    rw [hb 0, LieRinehartAlgebra.Action.lie_apply_tmul]
    simp [α, e, nonRestr3LinEquiv, Polynomial.derivative'_apply]
  have hz12 (j : Fin 3) (hj : j ≠ 0) (a : A) : ⁅b j, a⁆ = 0 := by
    rw [hb j, LieRinehartAlgebra.Action.lie_apply_tmul]; dsimp [α, e, nonRestr3LinEquiv]
    rw [one_mul, smul_apply, Pi.single_eq_of_ne hj.symm, zero_smul]
  have hbb (i j : Fin 3) : ⁅b i, b j⁆ = LieRinehartAlgebra.Action.tmul 1 ⁅e i, e j⁆ := by
    rw [hb i, hb j, LieRinehartAlgebra.Action.lie_tmul]; simp [α]
  have h10 : ⁅b 1, b 0⁆ = b 1 := by
    rw [hbb, show ⁅e 1, e 0⁆ = e 1 from nr3_ext fun i ↦ by
      fin_cases i <;> simp [e, nonRestr3LinEquiv, Bracket.bracket], ← hb 1]
  have h20 : ⁅b 2, b 0⁆ = b 1 + b 2 := by
    rw [hbb, show ⁅e 2, e 0⁆ = e 1 + e 2 from nr3_ext fun i ↦ by
      fin_cases i <;> simp [e, nonRestr3LinEquiv, Bracket.bracket], map_add, ← hb 1, ← hb 2]
  have h21 : ⁅b 2, b 1⁆ = 0 := by
    rw [hbb, show ⁅e 2, e 1⁆ = 0 from nr3_ext fun i ↦ by
      fin_cases i <;> simp [e, nonRestr3LinEquiv, Bracket.bracket], map_zero]
  have h12 : ⁅b 1, b 2⁆ = 0 := by rw [← lie_skew, h21, neg_zero]
  refine ⟨NonRestr3, instLieRingNonRestr3, instLieAlgebraNonRestr3, α, Module.Free.of_basis b,
    ⟨b 0, Polynomial.X, hanc0⟩, ⟨fun r ↦ ?_⟩⟩
  let y := @RestrictedLieAlgebra.pMap (ZMod 2) 2 L _ _ _ _ _ r (b 0)
  have hlie (j : Fin 3) (hj : j ≠ 0) :
      ⁅b j, y⁆ = b.repr y 0 • ⁅b j, b 0⁆ + b.repr y 1 • ⁅b j, b 1⁆ + b.repr y 2 • ⁅b j, b 2⁆ := by
    conv_lhs => rw [← b.sum_repr y, Fin.sum_univ_three]
    simp only [lie_add, LieRinehartRing.leibniz_smul_right, hz12 j hj, zero_smul, add_zero]
  have hlie1 : ⁅b 1, y⁆ = b 1 := by
    change ⁅b 1, @RestrictedLieAlgebra.pMap (ZMod 2) 2 L _ _ _ _ _ r (b 0)⁆ = b 1
    rw [@RestrictedLieAlgebra.lie_pMap (ZMod 2) 2 L _ _ _ _ _ r]
    simp [Function.iterate_succ_apply', h10]
  have hlie2 : ⁅b 2, y⁆ = b 2 := by
    change ⁅b 2, @RestrictedLieAlgebra.pMap (ZMod 2) 2 L _ _ _ _ _ r (b 0)⁆ = b 2
    rw [@RestrictedLieAlgebra.lie_pMap (ZMod 2) 2 L _ _ _ _ _ r]
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, h20, add_lie, h10]
    have h2 : (2 : A) = 0 := by
      rw [← map_ofNat (Polynomial.C : ZMod 2 →+* A) 2]; simp [CharTwo.two_eq_zero]
    rw [show b 1 + (b 1 + b 2) = (2 : A) • b 1 + b 2 by rw [two_smul]; abel, h2, zero_smul,
      zero_add]
  have hp0_one : b.repr y 0 = 1 := by
    simpa [hlie 1 (by decide), h10, h12] using congrArg (fun u : L ↦ b.repr u 1) hlie1
  have hp0_zero : b.repr y 0 = 0 := by
    simpa [hlie 2 (by decide), h20, h21] using congrArg (fun u : L ↦ b.repr u 1) hlie2
  exact one_ne_zero (hp0_one.symm.trans hp0_zero)
end Witnesses
end IsRestrictedLieRinehart
end
