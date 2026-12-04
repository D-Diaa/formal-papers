module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Harish-Chandra--Satake Multiplier Algebra and Cuspidal Spectrum Isolation on Unitary Groups

Algebraic and spectral foundations of unramified Harish-Chandra--Satake Hecke multipliers and
cuspidal spectrum isolation for product unitary groups `U(V_{n+1}) × U(V_n)` of arbitrary rank
`n : ℕ`, following Beuzart-Plessis, Liu, Zhang, and Zhu (2021), Theorems 1.1, 1.5, and 3.6,
Arthur (2013), Chapters 1--2, and Howe and Piatetski-Shapiro (1979):

1. **Unramified Satake pairs, Weyl symmetry, and conjugate-self-dual reciprocal pairings**:
   `UnitarySatakePair`, Weyl permutation invariance (`IsWeylSymmetricObservable`) of factor
   traces, Rankin--Selberg tensor traces, quadratic Newton sums, and monic Satake characteristic
   polynomials, together with invertible unit configurations `UnitarySatakePair n Cˣ` and
   contragredient trace invariance under `Fin.rev` self-duality (`IsConjugateSelfDualPair`).
2. **Harish-Chandra--Satake polynomial multiplier algebra and multi-place tensor products**:
   scalar and factorized polynomial multipliers (`FactorizedSatakeMultiplier`) via
   `Polynomial.aeval` and restricted finite-place products (`MultiPlaceMultiplier`) forming
   multiplicative convolution algebras over arbitrary finite sets of unramified places.
3. **Lagrange--Vandermonde spectral annihilation and identity normalization**:
   unit-guarded Vandermonde denominators (`spectralDiffUnit`, `vandermondeDiffUnit`), the
   normalized isolating polynomial `isolatingPoly`, exact vanishing on continuous spectral sets,
   identity evaluation at the cuspidal parameter, exact degree `S.card` and leading-coefficient
   formulas, characteristic-zero shifted spectra of arbitrary cardinality, and multi-place
   lifting to `UnitarySatakePair` packets (`packetFamilyIsolatingMultiplier` and coordinate
   separation `coordTupleIsolatingEval`).
4. **Cuspidal spectrum isolation and unitary Gan--Gross--Prasad period projection**:
   spectral decomposition across a target cuspidal mode and finite families of parabolic
   Eisenstein modes (`AutomorphicMode`, `SpectralIsolationConfig`), exact cuspidal projection
   (`cuspidalIsolation_proj_eq`), operator and convolution idempotence, adjoint shift symmetry
   under `u ↦ u⁻¹`, and bidirectional equivalence between cuspidal period nonvanishing and
   multiplier-isolated global period nonvanishing (`UnitaryPeriodConfig`).
5. **Closed rational ground configurations in ranks `n = 1, 2, 3` and sharpness**:
   explicit rational Satake pairs, self-dual reciprocal unit pairs, multipliers, modes, spectral
   isolation configurations, and period configurations on `U(2) × U(1)`, `U(3) × U(2)`, and
   `U(4) × U(3)`, plus three sharpness obstructions: spectral collision (CAP obstruction),
   unisolated Eisenstein period leakage, and single-place insufficiency versus two-place
   separation.
-/

@[expose] public section

namespace NumberTheory.Automorphic.ArthurMultiplierU

/-! ### 1. Unramified Satake Pairs, Weyl Symmetry, and Conjugate-Self-Dual Reciprocal Pairings -/
/-- Unramified Satake parameter pair `(α, β)` for `U(V_{n+1}) × U(V_n)` at an unramified place. -/
structure UnitarySatakePair (n : ℕ) (C : Type*) where
  /-- Unramified Satake parameters `(α₀, …, αₙ)` of the rank-`(n + 1)` unitary factor. -/
  largeEigen : Fin (n + 1) → C
  /-- Unramified Satake parameters `(β₀, …, β_{n-1})` of the rank-`n` unitary factor. -/
  smallEigen : Fin n → C
/-- Two unramified unitary Satake pairs are equal when both parameter tuples agree pointwise. -/
@[scoped ext] theorem unitarySatakePair_ext {n : ℕ} {C : Type*} {p q : UnitarySatakePair n C}
    (hl : p.largeEigen = q.largeEigen) (hs : p.smallEigen = q.smallEigen) : p = q :=
  match p, q, hl, hs with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Coordinate action of the symmetric Weyl subgroup `Perm (Fin (n + 1)) × Perm (Fin n)`. -/
def permuteUnitarySatakePair {n : ℕ} {C : Type*}
    (σ : Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin n))
    (p : UnitarySatakePair n C) : UnitarySatakePair n C :=
  ⟨fun i => p.largeEigen (σ i), fun j => p.smallEigen (τ j)⟩
/-- Identity Weyl permutations act trivially on unramified Satake pairs. -/
@[scoped simp]
theorem permuteUnitarySatakePair_refl {n : ℕ} {C : Type*} (p : UnitarySatakePair n C) :
    permuteUnitarySatakePair (Equiv.refl (Fin (n + 1))) (Equiv.refl (Fin n)) p = p :=
  unitarySatakePair_ext rfl rfl
/-- Composition law for Weyl coordinate permutations on unramified Satake pairs. -/
theorem permuteUnitarySatakePair_trans {n : ℕ} {C : Type*}
    (σ₁ σ₂ : Equiv.Perm (Fin (n + 1))) (τ₁ τ₂ : Equiv.Perm (Fin n))
    (p : UnitarySatakePair n C) :
    permuteUnitarySatakePair σ₁ τ₁ (permuteUnitarySatakePair σ₂ τ₂ p) =
      permuteUnitarySatakePair (σ₁.trans σ₂) (τ₁.trans τ₂) p :=
  unitarySatakePair_ext rfl rfl
/-- Invariance of an observable `f : UnitarySatakePair n C → α` under Weyl permutations. -/
def IsWeylSymmetricObservable {n : ℕ} {C α : Type*} (f : UnitarySatakePair n C → α) : Prop :=
  ∀ (σ : Equiv.Perm (Fin (n + 1))) (τ : Equiv.Perm (Fin n)) (p : UnitarySatakePair n C),
    f (permuteUnitarySatakePair σ τ p) = f p
/-- Standard degree-`(n + 1)` Satake trace `∑ i, α_i` on `U(V_{n+1})`. -/
def largeSatakeTrace {n : ℕ} {C : Type*} [AddCommMonoid C] (p : UnitarySatakePair n C) : C :=
  ∑ i : Fin (n + 1), p.largeEigen i
/-- Standard degree-`n` Satake trace `∑ j, β_j` on `U(V_n)`. -/
def smallSatakeTrace {n : ℕ} {C : Type*} [AddCommMonoid C] (p : UnitarySatakePair n C) : C :=
  ∑ j : Fin n, p.smallEigen j
/-- Direct-sum Satake trace `(∑ i, α_i) + (∑ j, β_j)` on `U(V_{n+1}) × U(V_n)`. -/
def jointSatakeTrace {n : ℕ} {C : Type*} [AddCommMonoid C] (p : UnitarySatakePair n C) : C :=
  largeSatakeTrace p + smallSatakeTrace p
/-- Unramified Rankin--Selberg tensor Satake trace `(∑ i, α_i) * (∑ j, β_j)`. -/
def rankinSelbergSatakeTrace {n : ℕ} {C : Type*} [CommSemiring C]
    (p : UnitarySatakePair n C) : C :=
  largeSatakeTrace p * smallSatakeTrace p
/-- Second power-sum Newton invariant `∑ i, α_i²` on `U(V_{n+1})`. -/
def largeQuadraticSatakeSum {n : ℕ} {C : Type*} [CommSemiring C]
    (p : UnitarySatakePair n C) : C :=
  ∑ i : Fin (n + 1), p.largeEigen i ^ 2
/-- Second power-sum Newton invariant `∑ j, β_j²` on `U(V_n)`. -/
def smallQuadraticSatakeSum {n : ℕ} {C : Type*} [CommSemiring C]
    (p : UnitarySatakePair n C) : C :=
  ∑ j : Fin n, p.smallEigen j ^ 2
/-- The Satake trace `largeSatakeTrace` is Weyl-symmetric. -/
theorem isWeylSymmetricObservable_largeSatakeTrace {n : ℕ} {C : Type*} [AddCommMonoid C] :
    IsWeylSymmetricObservable (largeSatakeTrace (n := n) (C := C)) :=
  fun σ _ p => Equiv.sum_comp σ p.largeEigen
/-- The Satake trace `smallSatakeTrace` is Weyl-symmetric. -/
theorem isWeylSymmetricObservable_smallSatakeTrace {n : ℕ} {C : Type*} [AddCommMonoid C] :
    IsWeylSymmetricObservable (smallSatakeTrace (n := n) (C := C)) :=
  fun _ τ p => Equiv.sum_comp τ p.smallEigen
/-- The joint Satake trace `jointSatakeTrace` is Weyl-symmetric. -/
theorem isWeylSymmetricObservable_jointSatakeTrace {n : ℕ} {C : Type*} [AddCommMonoid C] :
    IsWeylSymmetricObservable (jointSatakeTrace (n := n) (C := C)) := fun σ τ p => by
  unfold jointSatakeTrace
  rw [isWeylSymmetricObservable_largeSatakeTrace σ τ p,
    isWeylSymmetricObservable_smallSatakeTrace σ τ p]
/-- The Rankin--Selberg tensor Satake trace `rankinSelbergSatakeTrace` is Weyl-symmetric. -/
theorem isWeylSymmetric_rankinSelbergSatakeTrace {n : ℕ} {C : Type*} [CommSemiring C] :
    IsWeylSymmetricObservable (rankinSelbergSatakeTrace (n := n) (C := C)) := fun σ τ p => by
  unfold rankinSelbergSatakeTrace
  rw [isWeylSymmetricObservable_largeSatakeTrace σ τ p,
    isWeylSymmetricObservable_smallSatakeTrace σ τ p]
/-- The quadratic Newton sum `largeQuadraticSatakeSum` is Weyl-symmetric. -/
theorem isWeylSymmetricObservable_largeQuadraticSatakeSum {n : ℕ} {C : Type*} [CommSemiring C] :
    IsWeylSymmetricObservable (largeQuadraticSatakeSum (n := n) (C := C)) :=
  fun σ _ p => Equiv.sum_comp σ (fun i => p.largeEigen i ^ 2)
/-- The quadratic Newton sum `smallQuadraticSatakeSum` is Weyl-symmetric. -/
theorem isWeylSymmetricObservable_smallQuadraticSatakeSum {n : ℕ} {C : Type*} [CommSemiring C] :
    IsWeylSymmetricObservable (smallQuadraticSatakeSum (n := n) (C := C)) :=
  fun _ τ p => Equiv.sum_comp τ (fun j => p.smallEigen j ^ 2)
/-- Double-sum expansion of `rankinSelbergSatakeTrace` across all `(n + 1) n` pairs `α_i * β_j`. -/
theorem rankinSelbergSatakeTrace_eq_double_sum {n : ℕ} {C : Type*} [CommSemiring C]
    (p : UnitarySatakePair n C) :
    ∑ i : Fin (n + 1), ∑ j : Fin n, p.largeEigen i * p.smallEigen j =
      rankinSelbergSatakeTrace p :=
  (Finset.sum_mul_sum Finset.univ Finset.univ p.largeEigen p.smallEigen).symm
/-- Monic degree-`(n + 1)` Satake characteristic polynomial `∏ i, (X - C α_i)` on `U(V_{n+1})`. -/
noncomputable def satakeLargeCharPoly {n : ℕ} {C : Type*} [CommRing C]
    (p : UnitarySatakePair n C) : Polynomial C :=
  ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (p.largeEigen i))
/-- Monic degree-`n` Satake characteristic polynomial `∏ j, (X - C β_j)` on `U(V_n)`. -/
noncomputable def satakeSmallCharPoly {n : ℕ} {C : Type*} [CommRing C]
    (p : UnitarySatakePair n C) : Polynomial C :=
  ∏ j : Fin n, (Polynomial.X - Polynomial.C (p.smallEigen j))
/-- The Satake characteristic polynomial `satakeLargeCharPoly` is Weyl-symmetric. -/
theorem isWeylSymmetricObservable_satakeLargeCharPoly {n : ℕ} {C : Type*} [CommRing C] :
    IsWeylSymmetricObservable (satakeLargeCharPoly (n := n) (C := C)) :=
  fun σ _ p => Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (p.largeEigen i))
/-- The Satake characteristic polynomial `satakeSmallCharPoly` is Weyl-symmetric. -/
theorem isWeylSymmetricObservable_satakeSmallCharPoly {n : ℕ} {C : Type*} [CommRing C] :
    IsWeylSymmetricObservable (satakeSmallCharPoly (n := n) (C := C)) :=
  fun _ τ p => Equiv.prod_comp τ (fun j => Polynomial.X - Polynomial.C (p.smallEigen j))
/-- `satakeLargeCharPoly p` is monic. -/
theorem monic_satakeLargeCharPoly {n : ℕ} {C : Type*} [CommRing C]
    (p : UnitarySatakePair n C) : (satakeLargeCharPoly p).Monic :=
  Polynomial.monic_prod_of_monic Finset.univ _ (fun _ _ => Polynomial.monic_X_sub_C _)
/-- `satakeSmallCharPoly p` is monic. -/
theorem monic_satakeSmallCharPoly {n : ℕ} {C : Type*} [CommRing C]
    (p : UnitarySatakePair n C) : (satakeSmallCharPoly p).Monic :=
  Polynomial.monic_prod_of_monic Finset.univ _ (fun _ _ => Polynomial.monic_X_sub_C _)
/-- Every `U(V_{n+1})` Satake eigenvalue `p.largeEigen i` is a root of `satakeLargeCharPoly p`. -/
theorem aeval_largeEigen_satakeLargeCharPoly {n : ℕ} {C : Type*} [CommRing C]
    (p : UnitarySatakePair n C) (i : Fin (n + 1)) :
    Polynomial.aeval (p.largeEigen i) (satakeLargeCharPoly p) = 0 := by
  unfold satakeLargeCharPoly
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
/-- Every `U(V_n)` Satake eigenvalue `p.smallEigen j` is a root of `satakeSmallCharPoly p`. -/
theorem aeval_smallEigen_satakeSmallCharPoly {n : ℕ} {C : Type*} [CommRing C]
    (p : UnitarySatakePair n C) (j : Fin n) :
    Polynomial.aeval (p.smallEigen j) (satakeSmallCharPoly p) = 0 := by
  unfold satakeSmallCharPoly
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
/-- Coercion from invertible unit Satake parameters `UnitarySatakePair n Cˣ` to `C`. -/
def coerceUnitSatakePair {n : ℕ} {C : Type*} [CommRing C] (u : UnitarySatakePair n Cˣ) :
    UnitarySatakePair n C := ⟨fun i => (u.largeEigen i : C), fun j => (u.smallEigen j : C)⟩
/-- Contragredient Satake inversion `u ↦ u⁻¹` acting coordinatewise on `UnitarySatakePair n Cˣ`. -/
def contragredientSatakePair {n : ℕ} {C : Type*} [CommRing C] (u : UnitarySatakePair n Cˣ) :
    UnitarySatakePair n Cˣ := ⟨fun i => (u.largeEigen i)⁻¹, fun j => (u.smallEigen j)⁻¹⟩
/-- Contragredient Satake inversion is an involution. -/
@[scoped simp] theorem contragredientSatakePair_involutive {n : ℕ} {C : Type*} [CommRing C]
    (u : UnitarySatakePair n Cˣ) : contragredientSatakePair (contragredientSatakePair u) = u :=
  unitarySatakePair_ext (funext fun i => inv_inv (u.largeEigen i))
    (funext fun j => inv_inv (u.smallEigen j))
/-- Every `U(V_{n+1})` Satake parameter coerced from `Cˣ` is nonzero over a nontrivial ring. -/
theorem largeEigen_coerceUnitSatakePair_ne_zero {n : ℕ} {C : Type*} [CommRing C] [Nontrivial C]
    (u : UnitarySatakePair n Cˣ) (i : Fin (n + 1)) : (coerceUnitSatakePair u).largeEigen i ≠ 0 :=
  Units.ne_zero (u.largeEigen i)
/-- Self-reciprocal Laurent trace `∑ i, (u_i + u_i⁻¹)` on `U(V_{n+1})`. -/
def laurentLargeSatakeTrace {n : ℕ} {C : Type*} [CommRing C] (u : UnitarySatakePair n Cˣ) : C :=
  ∑ i : Fin (n + 1), ((u.largeEigen i : C) + (((u.largeEigen i)⁻¹ : Cˣ) : C))
/-- Self-reciprocal Laurent trace `∑ j, (v_j + v_j⁻¹)` on `U(V_n)`. -/
def laurentSmallSatakeTrace {n : ℕ} {C : Type*} [CommRing C] (u : UnitarySatakePair n Cˣ) : C :=
  ∑ j : Fin n, ((u.smallEigen j : C) + (((u.smallEigen j)⁻¹ : Cˣ) : C))
/-- Joint self-reciprocal Laurent trace across both factors of `U(V_{n+1}) × U(V_n)`. -/
def laurentJointSatakeTrace {n : ℕ} {C : Type*} [CommRing C] (u : UnitarySatakePair n Cˣ) : C :=
  laurentLargeSatakeTrace u + laurentSmallSatakeTrace u
/-- `laurentLargeSatakeTrace` is invariant under contragredient inversion `u ↦ u⁻¹`. -/
@[scoped simp] theorem laurentLargeSatakeTrace_contragredient {n : ℕ} {C : Type*} [CommRing C]
    (u : UnitarySatakePair n Cˣ) :
    laurentLargeSatakeTrace (contragredientSatakePair u) = laurentLargeSatakeTrace u :=
  Finset.sum_congr rfl fun i _ => by
    dsimp [contragredientSatakePair]
    rw [inv_inv, add_comm]
/-- `laurentSmallSatakeTrace` is invariant under contragredient inversion `u ↦ u⁻¹`. -/
@[scoped simp] theorem laurentSmallSatakeTrace_contragredient {n : ℕ} {C : Type*} [CommRing C]
    (u : UnitarySatakePair n Cˣ) :
    laurentSmallSatakeTrace (contragredientSatakePair u) = laurentSmallSatakeTrace u :=
  Finset.sum_congr rfl fun j _ => by
    dsimp [contragredientSatakePair]
    rw [inv_inv, add_comm]
/-- `laurentJointSatakeTrace` is invariant under contragredient inversion `u ↦ u⁻¹`. -/
@[scoped simp] theorem laurentJointSatakeTrace_contragredient {n : ℕ} {C : Type*} [CommRing C]
    (u : UnitarySatakePair n Cˣ) :
    laurentJointSatakeTrace (contragredientSatakePair u) = laurentJointSatakeTrace u := by
  unfold laurentJointSatakeTrace
  rw [laurentLargeSatakeTrace_contragredient, laurentSmallSatakeTrace_contragredient]
/-- Sum of direct and contragredient joint Satake traces equals `laurentJointSatakeTrace`. -/
theorem jointSatakeTrace_add_contragredient_eq_laurent {n : ℕ} {C : Type*} [CommRing C]
    (u : UnitarySatakePair n Cˣ) : jointSatakeTrace (coerceUnitSatakePair u) +
        jointSatakeTrace (coerceUnitSatakePair (contragredientSatakePair u)) =
      laurentJointSatakeTrace u := by
  unfold jointSatakeTrace laurentJointSatakeTrace laurentLargeSatakeTrace laurentSmallSatakeTrace
  unfold largeSatakeTrace smallSatakeTrace coerceUnitSatakePair contragredientSatakePair
  dsimp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring
/-- Arthur conjugate-self-duality: index reversal `Fin.rev` equals unit inversion `u ↦ u⁻¹`. -/
def IsConjugateSelfDualPair {n : ℕ} {C : Type*} [CommRing C] (u : UnitarySatakePair n Cˣ) : Prop :=
  (∀ i : Fin (n + 1), u.largeEigen (Fin.rev i) = (u.largeEigen i)⁻¹) ∧
    (∀ j : Fin n, u.smallEigen (Fin.rev j) = (u.smallEigen j)⁻¹)
/-- Conjugate-self-duality is preserved under contragredient Satake inversion. -/
theorem isConjugateSelfDualPair_contragredient {n : ℕ} {C : Type*} [CommRing C]
    {u : UnitarySatakePair n Cˣ} (h : IsConjugateSelfDualPair u) :
    IsConjugateSelfDualPair (contragredientSatakePair u) :=
  ⟨fun i => congrArg Inv.inv (h.1 i), fun j => congrArg Inv.inv (h.2 j)⟩
/-- For a conjugate-self-dual pair, contragredient inversion preserves `largeSatakeTrace`. -/
theorem largeSatakeTrace_contragredient_of_selfDual {n : ℕ} {C : Type*} [CommRing C]
    {u : UnitarySatakePair n Cˣ} (h : IsConjugateSelfDualPair u) :
    largeSatakeTrace (coerceUnitSatakePair (contragredientSatakePair u)) =
      largeSatakeTrace (coerceUnitSatakePair u) := by
  unfold largeSatakeTrace coerceUnitSatakePair contragredientSatakePair
  dsimp
  have hrew :
      (∑ i : Fin (n + 1), (((u.largeEigen i)⁻¹ : Cˣ) : C)) =
        ∑ i : Fin (n + 1), (u.largeEigen (Fin.revPerm i) : C) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change (((u.largeEigen i)⁻¹ : Cˣ) : C) = (u.largeEigen (Fin.rev i) : C)
    rw [h.1 i]
  rw [hrew]
  exact Equiv.sum_comp Fin.revPerm (fun i => (u.largeEigen i : C))
/-- For a conjugate-self-dual pair, contragredient inversion preserves `smallSatakeTrace`. -/
theorem smallSatakeTrace_contragredient_of_selfDual {n : ℕ} {C : Type*} [CommRing C]
    {u : UnitarySatakePair n Cˣ} (h : IsConjugateSelfDualPair u) :
    smallSatakeTrace (coerceUnitSatakePair (contragredientSatakePair u)) =
      smallSatakeTrace (coerceUnitSatakePair u) := by
  unfold smallSatakeTrace coerceUnitSatakePair contragredientSatakePair
  dsimp
  have hrew :
      (∑ j : Fin n, (((u.smallEigen j)⁻¹ : Cˣ) : C)) =
        ∑ j : Fin n, (u.smallEigen (Fin.revPerm j) : C) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    change (((u.smallEigen j)⁻¹ : Cˣ) : C) = (u.smallEigen (Fin.rev j) : C)
    rw [h.2 j]
  rw [hrew]
  exact Equiv.sum_comp Fin.revPerm (fun j => (u.smallEigen j : C))
/-- For a conjugate-self-dual pair, contragredient inversion preserves `jointSatakeTrace`. -/
theorem jointSatakeTrace_contragredient_of_selfDual {n : ℕ} {C : Type*} [CommRing C]
    {u : UnitarySatakePair n Cˣ} (h : IsConjugateSelfDualPair u) :
    jointSatakeTrace (coerceUnitSatakePair (contragredientSatakePair u)) =
      jointSatakeTrace (coerceUnitSatakePair u) := by
  unfold jointSatakeTrace
  rw [largeSatakeTrace_contragredient_of_selfDual h]
  rw [smallSatakeTrace_contragredient_of_selfDual h]
/-- Contragredient inversion preserves `rankinSelbergSatakeTrace` for conjugate-self-dual pairs. -/
theorem rankinSelbergTrace_contragredient_selfDual {n : ℕ} {C : Type*} [CommRing C]
    {u : UnitarySatakePair n Cˣ} (h : IsConjugateSelfDualPair u) :
    rankinSelbergSatakeTrace (coerceUnitSatakePair (contragredientSatakePair u)) =
      rankinSelbergSatakeTrace (coerceUnitSatakePair u) := by
  unfold rankinSelbergSatakeTrace
  rw [largeSatakeTrace_contragredient_of_selfDual h, smallSatakeTrace_contragredient_of_selfDual h]

/-! ### 2. Harish-Chandra--Satake Polynomial Multiplier Algebra and Multi-Place Tensor Products -/
/-- Spectral evaluation of `P : Polynomial C` on `jointSatakeTrace p`. -/
noncomputable def evalJointPolyMultiplier {n : ℕ} {C : Type*} [CommRing C]
    (P : Polynomial C) (p : UnitarySatakePair n C) : C :=
  Polynomial.aeval (jointSatakeTrace p) P
/-- Identity polynomial multiplier `1 : Polynomial C` evaluates to `1` on every Satake pair. -/
@[scoped simp] theorem evalJointPolyMultiplier_one {n : ℕ} {C : Type*} [CommRing C]
    (p : UnitarySatakePair n C) : evalJointPolyMultiplier (1 : Polynomial C) p = 1 :=
  map_one (Polynomial.aeval (jointSatakeTrace p))
/-- Convolution product `P * Q` of polynomial multipliers acts by pointwise multiplication. -/
@[scoped simp] theorem evalJointPolyMultiplier_mul {n : ℕ} {C : Type*} [CommRing C]
    (P Q : Polynomial C) (p : UnitarySatakePair n C) :
    evalJointPolyMultiplier (P * Q) p =
      evalJointPolyMultiplier P p * evalJointPolyMultiplier Q p :=
  map_mul (Polynomial.aeval (jointSatakeTrace p)) P Q
/-- Addition of polynomial multipliers acts by pointwise addition. -/
@[scoped simp] theorem evalJointPolyMultiplier_add {n : ℕ} {C : Type*} [CommRing C]
    (P Q : Polynomial C) (p : UnitarySatakePair n C) :
    evalJointPolyMultiplier (P + Q) p =
      evalJointPolyMultiplier P p + evalJointPolyMultiplier Q p :=
  map_add (Polynomial.aeval (jointSatakeTrace p)) P Q
/-- Scalar linearity of polynomial multipliers on Satake parameters. -/
@[scoped simp] theorem evalJointPolyMultiplier_smul {n : ℕ} {C : Type*} [CommRing C]
    (c : C) (P : Polynomial C) (p : UnitarySatakePair n C) :
    evalJointPolyMultiplier (c • P) p = c * evalJointPolyMultiplier P p := by
  unfold evalJointPolyMultiplier
  rw [AlgHom.map_smul_of_tower, smul_eq_mul]
/-- Unital `C`-algebra homomorphism realizing `Polynomial C` as multiplier functions on pairs. -/
noncomputable def jointMultiplierAlgHom (n : ℕ) (C : Type*) [CommRing C] :
    Polynomial C →ₐ[C] (UnitarySatakePair n C → C) where
  toFun P p := evalJointPolyMultiplier P p
  map_one' := funext evalJointPolyMultiplier_one
  map_mul' P Q := funext (evalJointPolyMultiplier_mul P Q)
  map_zero' := funext fun p => map_zero (Polynomial.aeval (jointSatakeTrace p))
  map_add' P Q := funext (evalJointPolyMultiplier_add P Q)
  commutes' c := funext fun p => Polynomial.aeval_C (jointSatakeTrace p) c
/-- Agreement between `jointMultiplierAlgHom` and `jointSatakeTrace` on `Polynomial.X`. -/
theorem jointMultiplierAlgHom_X_apply {n : ℕ} {C : Type*} [CommRing C]
    (p : UnitarySatakePair n C) :
    jointMultiplierAlgHom n C Polynomial.X p = jointSatakeTrace p :=
  Polynomial.aeval_X (jointSatakeTrace p)
/-- Every joint polynomial Hecke multiplier defines a Weyl-symmetric observable. -/
theorem isWeylSymmetricObservable_evalJointPolyMultiplier {n : ℕ} {C : Type*} [CommRing C]
    (P : Polynomial C) :
    IsWeylSymmetricObservable (evalJointPolyMultiplier (n := n) P) := by
  intro σ τ p
  unfold evalJointPolyMultiplier
  rw [isWeylSymmetricObservable_jointSatakeTrace σ τ p]
/-- Factorized Harish-Chandra--Satake polynomial multiplier `(largePoly, smallPoly)` on
`U(V_{n+1}) × U(V_n)`. -/
structure FactorizedSatakeMultiplier (C : Type*) [CommRing C] where
  /-- Polynomial multiplier evaluated on `largeSatakeTrace`. -/
  largePoly : Polynomial C
  /-- Polynomial multiplier evaluated on `smallSatakeTrace`. -/
  smallPoly : Polynomial C
/-- Extensionality for `FactorizedSatakeMultiplier`. -/
@[scoped ext] theorem factorizedSatakeMultiplier_ext {C : Type*} [CommRing C]
    {M₁ M₂ : FactorizedSatakeMultiplier C}
    (hl : M₁.largePoly = M₂.largePoly) (hs : M₁.smallPoly = M₂.smallPoly) : M₁ = M₂ :=
  match M₁, M₂, hl, hs with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Identity factorized Satake multiplier `(1, 1)`. -/
noncomputable def oneFactorizedMultiplier (C : Type*) [CommRing C] :
    FactorizedSatakeMultiplier C := ⟨1, 1⟩
/-- Convolution product `(P₁ * P₂, Q₁ * Q₂)` of factorized Satake multipliers. -/
noncomputable def mulFactorizedMultiplier {C : Type*} [CommRing C]
    (M₁ M₂ : FactorizedSatakeMultiplier C) : FactorizedSatakeMultiplier C :=
  ⟨M₁.largePoly * M₂.largePoly, M₁.smallPoly * M₂.smallPoly⟩
/-- Scalar scaling `(c • P, Q)` of a factorized Satake multiplier by `c : C`. -/
noncomputable def smulFactorizedMultiplier {C : Type*} [CommRing C]
    (c : C) (M : FactorizedSatakeMultiplier C) : FactorizedSatakeMultiplier C :=
  ⟨c • M.largePoly, M.smallPoly⟩
/-- Embedding of a `U(V_{n+1})` polynomial multiplier into `FactorizedSatakeMultiplier C`. -/
noncomputable def ofLargePolyMultiplier {C : Type*} [CommRing C]
    (P : Polynomial C) : FactorizedSatakeMultiplier C := ⟨P, 1⟩
/-- Embedding of a `U(V_n)` polynomial multiplier into `FactorizedSatakeMultiplier C`. -/
noncomputable def ofSmallPolyMultiplier {C : Type*} [CommRing C]
    (Q : Polynomial C) : FactorizedSatakeMultiplier C := ⟨1, Q⟩
/-- Unital `One` instance on `FactorizedSatakeMultiplier C`. -/
noncomputable scoped instance instOneFactorizedSatakeMultiplier {C : Type*} [CommRing C] :
    One (FactorizedSatakeMultiplier C) := ⟨oneFactorizedMultiplier C⟩
/-- Convolution `Mul` instance on `FactorizedSatakeMultiplier C`. -/
noncomputable scoped instance instMulFactorizedSatakeMultiplier {C : Type*} [CommRing C] :
    Mul (FactorizedSatakeMultiplier C) := ⟨mulFactorizedMultiplier⟩
/-- Commutative monoid structure on `FactorizedSatakeMultiplier C` under Hecke convolution. -/
noncomputable scoped instance instCommMonoidFactorizedSatakeMultiplier {C : Type*}
    [CommRing C] : CommMonoid (FactorizedSatakeMultiplier C) where
  mul_assoc a b c :=
    factorizedSatakeMultiplier_ext
      (mul_assoc a.largePoly b.largePoly c.largePoly)
      (mul_assoc a.smallPoly b.smallPoly c.smallPoly)
  one_mul a := factorizedSatakeMultiplier_ext (one_mul a.largePoly) (one_mul a.smallPoly)
  mul_one a := factorizedSatakeMultiplier_ext (mul_one a.largePoly) (mul_one a.smallPoly)
  mul_comm a b :=
    factorizedSatakeMultiplier_ext
      (mul_comm a.largePoly b.largePoly) (mul_comm a.smallPoly b.smallPoly)
/-- Tensor factorization of any `FactorizedSatakeMultiplier` into large and small factors. -/
theorem ofLargePoly_mul_ofSmallPoly {C : Type*} [CommRing C] (P Q : Polynomial C) :
    mulFactorizedMultiplier (ofLargePolyMultiplier P) (ofSmallPolyMultiplier Q) =
      ({ largePoly := P, smallPoly := Q } : FactorizedSatakeMultiplier C) :=
  factorizedSatakeMultiplier_ext (mul_one P) (one_mul Q)
/-- Spectral evaluation of `M : FactorizedSatakeMultiplier C` on `p : UnitarySatakePair n C`. -/
noncomputable def evalFactorizedMultiplier {n : ℕ} {C : Type*} [CommRing C]
    (M : FactorizedSatakeMultiplier C) (p : UnitarySatakePair n C) : C :=
  Polynomial.aeval (largeSatakeTrace p) M.largePoly *
    Polynomial.aeval (smallSatakeTrace p) M.smallPoly
/-- Evaluating `oneFactorizedMultiplier` on any unramified Satake pair yields `1`. -/
@[scoped simp] theorem evalFactorizedMultiplier_one {n : ℕ} {C : Type*} [CommRing C]
    (p : UnitarySatakePair n C) :
    evalFactorizedMultiplier (oneFactorizedMultiplier C) p = 1 := by
  unfold evalFactorizedMultiplier oneFactorizedMultiplier
  simp
/-- Convolution of factorized Satake multipliers acts by pointwise multiplication. -/
@[scoped simp] theorem evalFactorizedMultiplier_mul {n : ℕ} {C : Type*} [CommRing C]
    (M₁ M₂ : FactorizedSatakeMultiplier C) (p : UnitarySatakePair n C) :
    evalFactorizedMultiplier (mulFactorizedMultiplier M₁ M₂) p =
      evalFactorizedMultiplier M₁ p * evalFactorizedMultiplier M₂ p := by
  unfold evalFactorizedMultiplier
  change Polynomial.aeval (largeSatakeTrace p) (M₁.largePoly * M₂.largePoly) *
      Polynomial.aeval (smallSatakeTrace p) (M₁.smallPoly * M₂.smallPoly) = _
  rw [map_mul, map_mul]
  ring
/-- Scalar multiplication on `FactorizedSatakeMultiplier` scales spectral evaluation by `c`. -/
@[scoped simp] theorem evalFactorizedMultiplier_smul {n : ℕ} {C : Type*} [CommRing C]
    (c : C) (M : FactorizedSatakeMultiplier C) (p : UnitarySatakePair n C) :
    evalFactorizedMultiplier (smulFactorizedMultiplier c M) p =
      c * evalFactorizedMultiplier M p := by
  unfold evalFactorizedMultiplier
  change Polynomial.aeval (largeSatakeTrace p) (c • M.largePoly) *
      Polynomial.aeval (smallSatakeTrace p) M.smallPoly = _
  rw [AlgHom.map_smul_of_tower, smul_eq_mul, mul_assoc]
/-- Every factorized Satake multiplier defines a Weyl-symmetric observable. -/
theorem isWeylSymmetric_evalFactorizedMultiplier {n : ℕ} {C : Type*} [CommRing C]
    (M : FactorizedSatakeMultiplier C) :
    IsWeylSymmetricObservable (evalFactorizedMultiplier (n := n) M) := fun σ τ p => by
  unfold evalFactorizedMultiplier
  rw [isWeylSymmetricObservable_largeSatakeTrace σ τ p,
    isWeylSymmetricObservable_smallSatakeTrace σ τ p]
/-- Adjoint spectral evaluation via contragredient Satake inversion `u ↦ u⁻¹`. -/
noncomputable def evalAdjointFactorizedMultiplier {n : ℕ} {C : Type*} [CommRing C]
    (M : FactorizedSatakeMultiplier C) (u : UnitarySatakePair n Cˣ) : C :=
  evalFactorizedMultiplier M (coerceUnitSatakePair (contragredientSatakePair u))
/-- Adjoint symmetry: on conjugate-self-dual pairs, adjoint and direct evaluations coincide. -/
theorem evalAdjointFactorizedMultiplier_eq_of_selfDual {n : ℕ} {C : Type*} [CommRing C]
    (M : FactorizedSatakeMultiplier C) {u : UnitarySatakePair n Cˣ}
    (h : IsConjugateSelfDualPair u) :
    evalAdjointFactorizedMultiplier M u =
      evalFactorizedMultiplier M (coerceUnitSatakePair u) := by
  unfold evalAdjointFactorizedMultiplier evalFactorizedMultiplier
  rw [largeSatakeTrace_contragredient_of_selfDual h]
  rw [smallSatakeTrace_contragredient_of_selfDual h]
/-- Global restricted-tensor-product Hecke multiplier supported on `activePlaces`. -/
structure MultiPlaceMultiplier (Place : Type*) (C : Type*) [CommRing C] where
  /-- Finite set of unramified places at which local Satake multipliers are applied. -/
  activePlaces : Finset Place
  /-- Assignment of a local factorized Satake multiplier to each place. -/
  localFactor : Place → FactorizedSatakeMultiplier C
/-- Extensionality for `MultiPlaceMultiplier`. -/
@[scoped ext] theorem multiPlaceMultiplier_ext {Place C : Type*} [CommRing C]
    {M₁ M₂ : MultiPlaceMultiplier Place C}
    (ha : M₁.activePlaces = M₂.activePlaces) (hl : M₁.localFactor = M₂.localFactor) :
    M₁ = M₂ :=
  match M₁, M₂, ha, hl with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Global identity multiplier supported on the empty set of places. -/
noncomputable def oneMultiPlaceMultiplier (Place C : Type*) [CommRing C] :
    MultiPlaceMultiplier Place C := ⟨∅, fun _ => oneFactorizedMultiplier C⟩
/-- Single-place global multiplier supported solely at the unramified place `v₀`. -/
noncomputable def singlePlaceMultiplier {Place C : Type*} [CommRing C]
    (v₀ : Place) (F : FactorizedSatakeMultiplier C) : MultiPlaceMultiplier Place C :=
  ⟨{v₀}, fun _ => F⟩
/-- Effective local Satake factor at `v`, equal to `1` outside `M.activePlaces`. -/
noncomputable def effectiveLocalFactor {Place C : Type*} [DecidableEq Place] [CommRing C]
    (M : MultiPlaceMultiplier Place C) (v : Place) : FactorizedSatakeMultiplier C :=
  if v ∈ M.activePlaces then M.localFactor v else oneFactorizedMultiplier C
/-- Global convolution of two multi-place Hecke multipliers over the union of active places. -/
noncomputable def mulMultiPlaceMultiplier {Place C : Type*} [DecidableEq Place] [CommRing C]
    (M₁ M₂ : MultiPlaceMultiplier Place C) : MultiPlaceMultiplier Place C where
  activePlaces := M₁.activePlaces ∪ M₂.activePlaces
  localFactor v := mulFactorizedMultiplier (effectiveLocalFactor M₁ v) (effectiveLocalFactor M₂ v)
/-- Global spectral evaluation of `M : MultiPlaceMultiplier Place C` on `π`. -/
noncomputable def evalMultiPlaceMultiplier {Place : Type*} {n : ℕ} {C : Type*} [CommRing C]
    (M : MultiPlaceMultiplier Place C) (π : Place → UnitarySatakePair n C) : C :=
  ∏ v ∈ M.activePlaces, evalFactorizedMultiplier (M.localFactor v) (π v)
/-- Evaluating `oneMultiPlaceMultiplier` on any global packet family yields `1`. -/
@[scoped simp]
theorem evalMultiPlaceMultiplier_one {Place : Type*} {n : ℕ} {C : Type*} [CommRing C]
    (π : Place → UnitarySatakePair n C) :
    evalMultiPlaceMultiplier (oneMultiPlaceMultiplier Place C) π = 1 := by
  unfold evalMultiPlaceMultiplier oneMultiPlaceMultiplier
  simp
/-- Evaluating `singlePlaceMultiplier v₀ F` extracts the local spectral value at `v₀`. -/
@[scoped simp]
theorem evalMultiPlaceMultiplier_singlePlace {Place : Type*} {n : ℕ} {C : Type*} [CommRing C]
    (v₀ : Place) (F : FactorizedSatakeMultiplier C) (π : Place → UnitarySatakePair n C) :
    evalMultiPlaceMultiplier (singlePlaceMultiplier v₀ F) π =
      evalFactorizedMultiplier F (π v₀) := by
  unfold evalMultiPlaceMultiplier singlePlaceMultiplier
  simp
/-- Expanding `effectiveLocalFactor M` to any superset `T ⊇ M.activePlaces` preserves value. -/
theorem prod_effectiveLocalFactor_eq_evalMultiPlace {Place : Type*} [DecidableEq Place]
    {n : ℕ} {C : Type*} [CommRing C] (M : MultiPlaceMultiplier Place C)
    {T : Finset Place} (hsub : M.activePlaces ⊆ T) (π : Place → UnitarySatakePair n C) :
    (∏ v ∈ T, evalFactorizedMultiplier (effectiveLocalFactor M v) (π v)) =
      evalMultiPlaceMultiplier M π := by
  symm
  unfold evalMultiPlaceMultiplier
  have hcongr :
      (∏ v ∈ M.activePlaces, evalFactorizedMultiplier (M.localFactor v) (π v)) =
        ∏ v ∈ M.activePlaces, evalFactorizedMultiplier (effectiveLocalFactor M v) (π v) :=
    Finset.prod_congr rfl fun v hv => by simp [effectiveLocalFactor, hv]
  rw [hcongr]
  exact Finset.prod_subset hsub fun v _ hvnot => by simp [effectiveLocalFactor, hvnot]
/-- Multiplicativity of global multi-place Hecke convolution on every global Satake packet `π`. -/
@[scoped simp] theorem evalMultiPlaceMultiplier_mul {Place : Type*} [DecidableEq Place]
    {n : ℕ} {C : Type*} [CommRing C]
    (M₁ M₂ : MultiPlaceMultiplier Place C) (π : Place → UnitarySatakePair n C) :
    evalMultiPlaceMultiplier (mulMultiPlaceMultiplier M₁ M₂) π =
      evalMultiPlaceMultiplier M₁ π * evalMultiPlaceMultiplier M₂ π := by
  change (∏ v ∈ M₁.activePlaces ∪ M₂.activePlaces,
      evalFactorizedMultiplier
        (mulFactorizedMultiplier (effectiveLocalFactor M₁ v) (effectiveLocalFactor M₂ v)) (π v)) =
    evalMultiPlaceMultiplier M₁ π * evalMultiPlaceMultiplier M₂ π
  have hmul :
      (∏ v ∈ M₁.activePlaces ∪ M₂.activePlaces,
          evalFactorizedMultiplier
            (mulFactorizedMultiplier (effectiveLocalFactor M₁ v) (effectiveLocalFactor M₂ v))
            (π v)) =
        (∏ v ∈ M₁.activePlaces ∪ M₂.activePlaces,
            evalFactorizedMultiplier (effectiveLocalFactor M₁ v) (π v)) *
          (∏ v ∈ M₁.activePlaces ∪ M₂.activePlaces,
            evalFactorizedMultiplier (effectiveLocalFactor M₂ v) (π v)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ =>
      evalFactorizedMultiplier_mul (effectiveLocalFactor M₁ v) (effectiveLocalFactor M₂ v) (π v)
  rw [hmul, prod_effectiveLocalFactor_eq_evalMultiPlace M₁ Finset.subset_union_left π]
  rw [prod_effectiveLocalFactor_eq_evalMultiPlace M₂ Finset.subset_union_right π]
/-- Global adjoint spectral evaluation via placewise contragredient inversion `u ↦ u⁻¹`. -/
noncomputable def evalAdjointMultiPlaceMultiplier {Place : Type*} {n : ℕ} {C : Type*} [CommRing C]
    (M : MultiPlaceMultiplier Place C) (U : Place → UnitarySatakePair n Cˣ) : C :=
  evalMultiPlaceMultiplier M (fun v => coerceUnitSatakePair (contragredientSatakePair (U v)))
/-- Global adjoint symmetry under placewise conjugate-self-duality on `M.activePlaces`. -/
theorem evalAdjointMultiPlaceMultiplier_eq_of_selfDual {Place : Type*} {n : ℕ} {C : Type*}
    [CommRing C] (M : MultiPlaceMultiplier Place C) (U : Place → UnitarySatakePair n Cˣ)
    (h : ∀ v ∈ M.activePlaces, IsConjugateSelfDualPair (U v)) :
    evalAdjointMultiPlaceMultiplier M U =
      evalMultiPlaceMultiplier M (fun v => coerceUnitSatakePair (U v)) :=
  Finset.prod_congr rfl fun v hv =>
    evalAdjointFactorizedMultiplier_eq_of_selfDual (M.localFactor v) (h v hv)

/-! ### 3. Lagrange--Vandermonde Spectral Annihilation and Identity Normalization -/
/-- Unnormalized monic annihilating polynomial `∏ s ∈ S, (X - C s)` of `S : Finset C`. -/
noncomputable def monicAnnihilatorPoly {C : Type*} [CommRing C] (S : Finset C) : Polynomial C :=
  ∏ s ∈ S, (Polynomial.X - Polynomial.C s)
/-- `monicAnnihilatorPoly S` is monic. -/
theorem monic_monicAnnihilatorPoly {C : Type*} [CommRing C] (S : Finset C) :
    (monicAnnihilatorPoly S).Monic :=
  Polynomial.monic_prod_of_monic S _ (fun s _ => Polynomial.monic_X_sub_C s)
/-- `monicAnnihilatorPoly S` has exact degree `S.card` over a nontrivial commutative ring. -/
theorem natDegree_monicAnnihilatorPoly {C : Type*} [CommRing C] [Nontrivial C] (S : Finset C) :
    (monicAnnihilatorPoly S).natDegree = S.card := by
  unfold monicAnnihilatorPoly
  rw [Polynomial.natDegree_prod_of_monic S _ (fun s _ => Polynomial.monic_X_sub_C s)]
  simp
/-- `monicAnnihilatorPoly S` vanishes at every spectral parameter `s ∈ S`. -/
theorem aeval_monicAnnihilatorPoly_eq_zero_of_mem {C : Type*} [CommRing C] {S : Finset C} {s : C}
    (hs : s ∈ S) : Polynomial.aeval s (monicAnnihilatorPoly S) = 0 := by
  unfold monicAnnihilatorPoly
  rw [map_prod]
  exact Finset.prod_eq_zero hs (by simp)
/-- Invertible unit `μ₀ - s ∈ Cˣ` guarded by `sub_ne_zero.mpr hne` for `μ₀ ≠ s` over a field. -/
noncomputable def spectralDiffUnit {C : Type*} [Field C] (μ₀ s : C) (hne : μ₀ ≠ s) : Cˣ :=
  Units.mk0 (μ₀ - s) (sub_ne_zero.mpr hne)
/-- Right-inverse cancellation for `spectralDiffUnit μ₀ s hne` in `C`. -/
theorem spectralDiffUnit_mul_inv {C : Type*} [Field C] (μ₀ s : C) (hne : μ₀ ≠ s) :
    (spectralDiffUnit μ₀ s hne : C) * (((spectralDiffUnit μ₀ s hne)⁻¹ : Cˣ) : C) = 1 :=
  Units.mul_inv (spectralDiffUnit μ₀ s hne)
/-- Vandermonde difference unit `∏ s ∈ S, (μ₀ - s) ∈ Cˣ` for `μ₀ ∉ S`. -/
noncomputable def vandermondeDiffUnit {C : Type*} [Field C] (S : Finset C) (μ₀ : C)
    (hdisj : μ₀ ∉ S) : Cˣ :=
  ∏ s ∈ S.attach, spectralDiffUnit μ₀ s.1 (fun heq => hdisj (heq ▸ s.2))
/-- Normalized Lagrange linear factor `(μ₀ - s)⁻¹ * (X - C s)` guarded by `hne : μ₀ ≠ s`. -/
noncomputable def isolatingLinearFactor {C : Type*} [Field C] (μ₀ s : C)
    (hne : μ₀ ≠ s) : Polynomial C :=
  Polynomial.C (((spectralDiffUnit μ₀ s hne)⁻¹ : Cˣ) : C) * (Polynomial.X - Polynomial.C s)
/-- Normalized Lagrange--Vandermonde isolating polynomial for `μ₀` against `S` (`μ₀ ∉ S`). -/
noncomputable def isolatingPoly {C : Type*} [Field C] (S : Finset C) (μ₀ : C)
    (hdisj : μ₀ ∉ S) : Polynomial C :=
  ∏ s ∈ S.attach, isolatingLinearFactor μ₀ s.1 (fun heq => hdisj (heq ▸ s.2))
/-- Each normalized linear factor `isolatingLinearFactor μ₀ s hne` vanishes at `s`. -/
@[scoped simp] theorem aeval_isolatingLinearFactor_source {C : Type*} [Field C] (μ₀ s : C)
    (hne : μ₀ ≠ s) : Polynomial.aeval s (isolatingLinearFactor μ₀ s hne) = 0 := by
  unfold isolatingLinearFactor
  simp
/-- Each normalized linear factor `isolatingLinearFactor μ₀ s hne` evaluates to `1` at `μ₀`. -/
@[scoped simp] theorem aeval_isolatingLinearFactor_target {C : Type*} [Field C] (μ₀ s : C)
    (hne : μ₀ ≠ s) : Polynomial.aeval μ₀ (isolatingLinearFactor μ₀ s hne) = 1 := by
  unfold isolatingLinearFactor
  rw [map_mul, Polynomial.aeval_C, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  exact Units.inv_mul (spectralDiffUnit μ₀ s hne)
/-- Each normalized linear factor has degree `1`. -/
theorem natDegree_isolatingLinearFactor {C : Type*} [Field C] (μ₀ s : C)
    (hne : μ₀ ≠ s) : (isolatingLinearFactor μ₀ s hne).natDegree = 1 := by
  unfold isolatingLinearFactor
  rw [Polynomial.natDegree_C_mul (Units.ne_zero (spectralDiffUnit μ₀ s hne)⁻¹)]
  exact Polynomial.natDegree_X_sub_C s
/-- Each normalized linear factor is nonzero in `Polynomial C`. -/
theorem isolatingLinearFactor_ne_zero {C : Type*} [Field C] (μ₀ s : C)
    (hne : μ₀ ≠ s) : isolatingLinearFactor μ₀ s hne ≠ 0 := fun hzero => by
  have hdeg := congrArg Polynomial.natDegree hzero
  rw [natDegree_isolatingLinearFactor μ₀ s hne, Polynomial.natDegree_zero] at hdeg
  exact one_ne_zero hdeg
/-- Spectral annihilation: `isolatingPoly S μ₀ hdisj` vanishes at every parameter `s ∈ S`. -/
theorem aeval_isolatingPoly_eq_zero_of_mem {C : Type*} [Field C] {S : Finset C} {μ₀ s : C}
    (hdisj : μ₀ ∉ S) (hs : s ∈ S) : Polynomial.aeval s (isolatingPoly S μ₀ hdisj) = 0 := by
  unfold isolatingPoly
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_attach S ⟨s, hs⟩)
    (aeval_isolatingLinearFactor_source μ₀ s (fun heq => hdisj (heq ▸ hs)))
/-- Identity normalization: `isolatingPoly S μ₀ hdisj` evaluates to `1` at `μ₀`. -/
@[scoped simp] theorem aeval_isolatingPoly_self {C : Type*} [Field C] (S : Finset C) (μ₀ : C)
    (hdisj : μ₀ ∉ S) : Polynomial.aeval μ₀ (isolatingPoly S μ₀ hdisj) = 1 := by
  unfold isolatingPoly
  rw [map_prod]
  exact Finset.prod_eq_one fun x _ =>
    aeval_isolatingLinearFactor_target μ₀ x.1 (fun heq => hdisj (heq ▸ x.2))
/-- Monic factorization of `isolatingPoly S μ₀ hdisj` via `vandermondeDiffUnit` and
`monicAnnihilatorPoly`. -/
theorem isolatingPoly_eq_C_inv_mul_monicAnnihilatorPoly {C : Type*} [Field C] (S : Finset C)
    (μ₀ : C) (hdisj : μ₀ ∉ S) : isolatingPoly S μ₀ hdisj =
      Polynomial.C (((vandermondeDiffUnit S μ₀ hdisj)⁻¹ : Cˣ) : C) * monicAnnihilatorPoly S := by
  unfold isolatingPoly isolatingLinearFactor vandermondeDiffUnit monicAnnihilatorPoly
  rw [Finset.prod_mul_distrib]
  let valHom : Cˣ →* C :=
    { toFun := Units.val, map_one' := Units.val_one, map_mul' := Units.val_mul }
  have hconst : (∏ x ∈ S.attach, Polynomial.C
      (((spectralDiffUnit μ₀ x.1 (fun heq => hdisj (heq ▸ x.2)))⁻¹ : Cˣ) : C)) =
      Polynomial.C (((∏ x ∈ S.attach,
        spectralDiffUnit μ₀ x.1 (fun heq => hdisj (heq ▸ x.2)))⁻¹ : Cˣ) : C) := by
    rw [← map_prod Polynomial.C]
    congr 1
    change (∏ x ∈ S.attach,
        valHom ((spectralDiffUnit μ₀ x.1 (fun heq => hdisj (heq ▸ x.2)))⁻¹)) =
      valHom ((∏ x ∈ S.attach, spectralDiffUnit μ₀ x.1 (fun heq => hdisj (heq ▸ x.2)))⁻¹)
    rw [← map_prod valHom, Finset.prod_inv_distrib]
  rw [hconst]
  congr 1
  exact Finset.prod_attach S (fun s => Polynomial.X - Polynomial.C s)
/-- Exact degree formula: `(isolatingPoly S μ₀ hdisj).natDegree = S.card`. -/
theorem natDegree_isolatingPoly_eq {C : Type*} [Field C] (S : Finset C) (μ₀ : C)
    (hdisj : μ₀ ∉ S) : (isolatingPoly S μ₀ hdisj).natDegree = S.card := by
  unfold isolatingPoly
  rw [Polynomial.natDegree_prod S.attach _
    (fun x _ => isolatingLinearFactor_ne_zero μ₀ x.1 (fun heq => hdisj (heq ▸ x.2)))]
  have hsum : (∑ x ∈ S.attach,
      (isolatingLinearFactor μ₀ x.1 (fun heq => hdisj (heq ▸ x.2))).natDegree) =
      ∑ _x ∈ S.attach, 1 := Finset.sum_congr rfl fun x _ =>
    natDegree_isolatingLinearFactor μ₀ x.1 (fun heq => hdisj (heq ▸ x.2))
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_attach]
/-- Degree upper bound: `(isolatingPoly S μ₀ hdisj).natDegree ≤ S.card`. -/
theorem natDegree_isolatingPoly_le {C : Type*} [Field C] (S : Finset C) (μ₀ : C)
    (hdisj : μ₀ ∉ S) : (isolatingPoly S μ₀ hdisj).natDegree ≤ S.card :=
  le_of_eq (natDegree_isolatingPoly_eq S μ₀ hdisj)
/-- Exact leading-coefficient formula for `isolatingPoly S μ₀ hdisj`. -/
theorem leadingCoeff_isolatingPoly {C : Type*} [Field C] (S : Finset C) (μ₀ : C)
    (hdisj : μ₀ ∉ S) : (isolatingPoly S μ₀ hdisj).leadingCoeff =
      (((vandermondeDiffUnit S μ₀ hdisj)⁻¹ : Cˣ) : C) := by
  rw [isolatingPoly_eq_C_inv_mul_monicAnnihilatorPoly]
  set c : C := (((vandermondeDiffUnit S μ₀ hdisj)⁻¹ : Cˣ) : C)
  have hc : c ≠ 0 := Units.ne_zero (vandermondeDiffUnit S μ₀ hdisj)⁻¹
  have hmon : (monicAnnihilatorPoly S).Monic := monic_monicAnnihilatorPoly S
  rw [Polynomial.leadingCoeff, Polynomial.natDegree_C_mul hc, Polynomial.coeff_C_mul]
  rw [← Polynomial.leadingCoeff, hmon.leadingCoeff, mul_one]
/-- Product of `vandermondeDiffUnit` with `(isolatingPoly S μ₀ hdisj).leadingCoeff` equals `1`. -/
theorem vandermondeDiffUnit_mul_leadingCoeff_eq_one {C : Type*} [Field C]
    (S : Finset C) (μ₀ : C) (hdisj : μ₀ ∉ S) :
    (vandermondeDiffUnit S μ₀ hdisj : C) * (isolatingPoly S μ₀ hdisj).leadingCoeff = 1 := by
  rw [leadingCoeff_isolatingPoly]
  exact Units.mul_inv (vandermondeDiffUnit S μ₀ hdisj)
/-- Characteristic-zero shifted spectral set `{μ₀ + 1, …, μ₀ + k}` of exact size `k`. -/
noncomputable def shiftedSpectralFinset {C : Type*} [Field C] [DecidableEq C]
    (μ₀ : C) (k : ℕ) : Finset C :=
  (Finset.range k).image (fun m : ℕ => μ₀ + ((m + 1 : ℕ) : C))
/-- Over a characteristic-zero field, `μ₀` never belongs to `shiftedSpectralFinset μ₀ k`. -/
theorem notMem_shiftedSpectralFinset {C : Type*} [Field C] [CharZero C] [DecidableEq C]
    (μ₀ : C) (k : ℕ) : μ₀ ∉ shiftedSpectralFinset μ₀ k := by
  unfold shiftedSpectralFinset
  intro hmem
  rw [Finset.mem_image] at hmem
  rcases hmem with ⟨m, _, hm⟩
  have heq : μ₀ + ((m + 1 : ℕ) : C) = μ₀ + 0 := by rw [hm, add_zero]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) (add_left_cancel heq)
/-- Over a characteristic-zero field, `isolatingPoly` on `shiftedSpectralFinset μ₀ k` has exact
degree `k` for every `k : ℕ`. -/
theorem natDegree_isolatingPoly_shiftedSpectralFinset {C : Type*} [Field C] [CharZero C]
    [DecidableEq C] (μ₀ : C) (k : ℕ) :
    (isolatingPoly (shiftedSpectralFinset μ₀ k) μ₀
        (notMem_shiftedSpectralFinset μ₀ k)).natDegree = k := by
  rw [natDegree_isolatingPoly_eq]
  unfold shiftedSpectralFinset
  have hinj : Function.Injective (fun m : ℕ => μ₀ + ((m + 1 : ℕ) : C)) := fun a b hab =>
    Nat.succ.inj (Nat.cast_injective (add_left_cancel hab))
  rw [Finset.card_image_of_injective (Finset.range k) hinj, Finset.card_range]
/-- Local factorized isolating multiplier at `v` separating `π₀ v` from trace-distinct packets. -/
noncomputable def localPacketIsolatingFactor {Place PacketIdx : Type*} {n : ℕ} {C : Type*}
    [Field C] [DecidableEq C] (E : Finset PacketIdx)
    (π₀ : Place → UnitarySatakePair n C) (σ : PacketIdx → Place → UnitarySatakePair n C)
    (v : Place) : FactorizedSatakeMultiplier C where
  largePoly :=
    isolatingPoly
      ((E.image (fun e => largeSatakeTrace (σ e v))).erase (largeSatakeTrace (π₀ v)))
      (largeSatakeTrace (π₀ v)) (Finset.notMem_erase (largeSatakeTrace (π₀ v)) _)
  smallPoly :=
    isolatingPoly
      ((E.image (fun e => smallSatakeTrace (σ e v))).erase (smallSatakeTrace (π₀ v)))
      (smallSatakeTrace (π₀ v)) (Finset.notMem_erase (smallSatakeTrace (π₀ v)) _)
/-- Multi-place isolating multiplier on `W` separating `π₀` from a finite packet family `E`. -/
noncomputable def packetFamilyIsolatingMultiplier {Place PacketIdx : Type*} {n : ℕ} {C : Type*}
    [Field C] [DecidableEq C] (W : Finset Place) (E : Finset PacketIdx)
    (π₀ : Place → UnitarySatakePair n C) (σ : PacketIdx → Place → UnitarySatakePair n C) :
    MultiPlaceMultiplier Place C :=
  ⟨W, localPacketIsolatingFactor E π₀ σ⟩
/-- `localPacketIsolatingFactor E π₀ σ v` evaluates to `1` on `π₀ v` at every place `v`. -/
@[scoped simp]
theorem evalFactorized_localPacketIsolatingFactor_target {Place PacketIdx : Type*} {n : ℕ}
    {C : Type*} [Field C] [DecidableEq C] (E : Finset PacketIdx)
    (π₀ : Place → UnitarySatakePair n C) (σ : PacketIdx → Place → UnitarySatakePair n C)
    (v : Place) :
    evalFactorizedMultiplier (localPacketIsolatingFactor E π₀ σ v) (π₀ v) = 1 := by
  unfold evalFactorizedMultiplier localPacketIsolatingFactor
  change Polynomial.aeval (largeSatakeTrace (π₀ v)) _ *
      Polynomial.aeval (smallSatakeTrace (π₀ v)) _ = 1
  rw [aeval_isolatingPoly_self, aeval_isolatingPoly_self, mul_one]
/-- `packetFamilyIsolatingMultiplier W E π₀ σ` evaluates to `1` on the target packet `π₀`. -/
@[scoped simp] theorem eval_packetFamilyIsolatingMultiplier_target {Place PacketIdx : Type*}
    {n : ℕ} {C : Type*} [Field C] [DecidableEq C] (W : Finset Place) (E : Finset PacketIdx)
    (π₀ : Place → UnitarySatakePair n C) (σ : PacketIdx → Place → UnitarySatakePair n C) :
    evalMultiPlaceMultiplier (packetFamilyIsolatingMultiplier W E π₀ σ) π₀ = 1 :=
  Finset.prod_eq_one fun v _ => evalFactorized_localPacketIsolatingFactor_target E π₀ σ v
/-- If `σ e` differs from `π₀` in `largeSatakeTrace` or `smallSatakeTrace` at some `v ∈ W`,
`packetFamilyIsolatingMultiplier W E π₀ σ` annihilates `σ e`. -/
theorem eval_packetFamilyIsolatingMultiplier_zero {Place PacketIdx : Type*}
    {n : ℕ} {C : Type*} [Field C] [DecidableEq C] (W : Finset Place) (E : Finset PacketIdx)
    (π₀ : Place → UnitarySatakePair n C) (σ : PacketIdx → Place → UnitarySatakePair n C)
    {e : PacketIdx} (he : e ∈ E)
    (hsep : ∃ v ∈ W, largeSatakeTrace (π₀ v) ≠ largeSatakeTrace (σ e v) ∨
      smallSatakeTrace (π₀ v) ≠ smallSatakeTrace (σ e v)) :
    evalMultiPlaceMultiplier (packetFamilyIsolatingMultiplier W E π₀ σ) (σ e) = 0 := by
  rcases hsep with ⟨v, hvW, hdiff⟩
  unfold evalMultiPlaceMultiplier packetFamilyIsolatingMultiplier
  refine Finset.prod_eq_zero hvW ?_
  rcases hdiff with hL | hS
  · refine mul_eq_zero_of_left ?_ _
    exact aeval_isolatingPoly_eq_zero_of_mem (Finset.notMem_erase _ _) (Finset.mem_erase.mpr
      ⟨Ne.symm hL, Finset.mem_image_of_mem (fun x => largeSatakeTrace (σ x v)) he⟩)
  · refine mul_eq_zero_of_right _ ?_
    exact aeval_isolatingPoly_eq_zero_of_mem (Finset.notMem_erase _ _) (Finset.mem_erase.mpr
      ⟨Ne.symm hS, Finset.mem_image_of_mem (fun x => smallSatakeTrace (σ x v)) he⟩)
/-- Coordinate-product Lagrange spectral evaluation separating `π₀` from any finite family `E`
whenever `π₀ v ≠ σ e v` at some unramified place `v ∈ W`. -/
noncomputable def coordTupleIsolatingEval {Place PacketIdx : Type*} {n : ℕ} {C : Type*}
    [Field C] [DecidableEq C] (W : Finset Place) (E : Finset PacketIdx)
    (π₀ : Place → UnitarySatakePair n C) (σ : PacketIdx → Place → UnitarySatakePair n C)
    (τ : Place → UnitarySatakePair n C) : C :=
  ∏ v ∈ W,
    ((∏ i : Fin (n + 1),
        Polynomial.aeval ((τ v).largeEigen i)
          (isolatingPoly
            ((E.image (fun e => (σ e v).largeEigen i)).erase ((π₀ v).largeEigen i))
            ((π₀ v).largeEigen i) (Finset.notMem_erase ((π₀ v).largeEigen i) _))) *
      (∏ j : Fin n,
        Polynomial.aeval ((τ v).smallEigen j)
          (isolatingPoly
            ((E.image (fun e => (σ e v).smallEigen j)).erase ((π₀ v).smallEigen j))
            ((π₀ v).smallEigen j) (Finset.notMem_erase ((π₀ v).smallEigen j) _))))
/-- `coordTupleIsolatingEval` normalizes to `1` on `π₀` and vanishes on every `σ e` (`e ∈ E`)
that differs from `π₀` at some place in `W`. -/
theorem coordTupleIsolatingEval_separates_packets {Place PacketIdx : Type*} {n : ℕ} {C : Type*}
    [Field C] [DecidableEq C] (W : Finset Place) (E : Finset PacketIdx)
    (π₀ : Place → UnitarySatakePair n C) (σ : PacketIdx → Place → UnitarySatakePair n C)
    (hsep : ∀ e ∈ E, ∃ v ∈ W, π₀ v ≠ σ e v) :
    coordTupleIsolatingEval W E π₀ σ π₀ = 1 ∧
      ∀ e ∈ E, coordTupleIsolatingEval W E π₀ σ (σ e) = 0 := by
  refine ⟨?_, ?_⟩
  · unfold coordTupleIsolatingEval
    exact Finset.prod_eq_one fun _ _ => by simp
  · intro e he
    rcases hsep e he with ⟨v, hvW, hne⟩
    unfold coordTupleIsolatingEval
    refine Finset.prod_eq_zero hvW ?_
    by_cases hL : (π₀ v).largeEigen = (σ e v).largeEigen
    · have hSne : (π₀ v).smallEigen ≠ (σ e v).smallEigen := fun hS =>
        hne (unitarySatakePair_ext hL hS)
      have hexj : ∃ j : Fin n, (π₀ v).smallEigen j ≠ (σ e v).smallEigen j :=
        Classical.byContradiction fun hall =>
          hSne (funext fun j => Classical.byContradiction fun hneJ => hall ⟨j, hneJ⟩)
      rcases hexj with ⟨j₀, hj₀⟩
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j₀) ?_)
      exact aeval_isolatingPoly_eq_zero_of_mem _
        (Finset.mem_erase.mpr ⟨Ne.symm hj₀, Finset.mem_image_of_mem _ he⟩)
    · have hexi : ∃ i : Fin (n + 1), (π₀ v).largeEigen i ≠ (σ e v).largeEigen i :=
        Classical.byContradiction fun hall =>
          hL (funext fun i => Classical.byContradiction fun hneI => hall ⟨i, hneI⟩)
      rcases hexi with ⟨i₀, hi₀⟩
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_) _
      exact aeval_isolatingPoly_eq_zero_of_mem _
        (Finset.mem_erase.mpr ⟨Ne.symm hi₀, Finset.mem_image_of_mem _ he⟩)
/-- Multiplicative idempotence of `coordTupleIsolatingEval` on the target packet `π₀`. -/
theorem mul_coordTupleIsolatingEval_target {Place PacketIdx : Type*} {n : ℕ} {C : Type*}
    [Field C] [DecidableEq C] (W : Finset Place) (E : Finset PacketIdx)
    (π₀ : Place → UnitarySatakePair n C) (σ : PacketIdx → Place → UnitarySatakePair n C) :
    coordTupleIsolatingEval W E π₀ σ π₀ * coordTupleIsolatingEval W E π₀ σ π₀ =
      coordTupleIsolatingEval W E π₀ σ π₀ := by
  have h1 : coordTupleIsolatingEval W E π₀ σ π₀ = 1 := by
    unfold coordTupleIsolatingEval
    exact Finset.prod_eq_one fun _ _ => by simp
  rw [h1, mul_one]

/-! ### 4. Cuspidal Spectrum Isolation and Unitary Gan--Gross--Prasad Period Projection -/
/-- Automorphic spectral mode carrying a Satake parameter family `modeParam` and vector in `V`. -/
structure AutomorphicMode (Place : Type*) (n : ℕ) (C V : Type*) where
  /-- Unramified Satake parameter family of this automorphic mode across places. -/
  modeParam : Place → UnitarySatakePair n C
  /-- Automorphic test-vector component in `V` attached to this spectral mode. -/
  modeVector : V
/-- Extensionality for `AutomorphicMode`. -/
@[scoped ext] theorem automorphicMode_ext {Place : Type*} {n : ℕ} {C V : Type*}
    {m₁ m₂ : AutomorphicMode Place n C V}
    (hp : m₁.modeParam = m₂.modeParam) (hv : m₁.modeVector = m₂.modeVector) : m₁ = m₂ :=
  match m₁, m₂, hp, hv with | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
/-- Spectral action of `M` scaling `m.modeVector` by `evalMultiPlaceMultiplier M m.modeParam`. -/
noncomputable def applyMultiplierToMode {Place : Type*} {n : ℕ} {C V : Type*}
    [CommRing C] [AddCommGroup V] [Module C V]
    (M : MultiPlaceMultiplier Place C) (m : AutomorphicMode Place n C V) :
    AutomorphicMode Place n C V :=
  ⟨m.modeParam, evalMultiPlaceMultiplier M m.modeParam • m.modeVector⟩
/-- `oneMultiPlaceMultiplier` acts as the identity operator on every `AutomorphicMode`. -/
@[scoped simp] theorem applyMultiplierToMode_one {Place : Type*} {n : ℕ} {C V : Type*}
    [CommRing C] [AddCommGroup V] [Module C V] (m : AutomorphicMode Place n C V) :
    applyMultiplierToMode (oneMultiPlaceMultiplier Place C) m = m := by
  refine automorphicMode_ext rfl ?_
  dsimp [applyMultiplierToMode]
  rw [evalMultiPlaceMultiplier_one, one_smul]
/-- Convolution of multi-place multipliers acts associatively on `AutomorphicMode`s. -/
theorem applyMultiplierToMode_mul {Place : Type*} [DecidableEq Place] {n : ℕ} {C V : Type*}
    [CommRing C] [AddCommGroup V] [Module C V]
    (M₁ M₂ : MultiPlaceMultiplier Place C) (m : AutomorphicMode Place n C V) :
    applyMultiplierToMode (mulMultiPlaceMultiplier M₁ M₂) m =
      applyMultiplierToMode M₁ (applyMultiplierToMode M₂ m) := by
  refine automorphicMode_ext rfl ?_
  dsimp [applyMultiplierToMode]
  rw [evalMultiPlaceMultiplier_mul, mul_smul]
/-- Spectral decomposition configuration across `targetCuspidal` and parabolic Eisenstein modes. -/
structure SpectralIsolationConfig (Place Idx : Type*) (n : ℕ) (C V : Type*) where
  /-- Target cuspidal spectral mode `π₀` to be isolated. -/
  targetCuspidal : AutomorphicMode Place n C V
  /-- Finite support of active continuous/parabolic Eisenstein mode indices. -/
  eisensteinIndices : Finset Idx
  /-- Indexed family of parabolic Eisenstein modes contributing to the continuous spectrum. -/
  eisensteinModes : Idx → AutomorphicMode Place n C V
/-- Extensionality for `SpectralIsolationConfig`. -/
@[scoped ext] theorem spectralIsolationConfig_ext {Place Idx : Type*} {n : ℕ} {C V : Type*}
    {Φ₁ Φ₂ : SpectralIsolationConfig Place Idx n C V}
    (ht : Φ₁.targetCuspidal = Φ₂.targetCuspidal) (hi : Φ₁.eisensteinIndices = Φ₂.eisensteinIndices)
    (hm : Φ₁.eisensteinModes = Φ₂.eisensteinModes) : Φ₁ = Φ₂ :=
  match Φ₁, Φ₂, ht, hi, hm with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Target cuspidal `π₀`-isotypic vector component of `Φ`. -/
def cuspComponent {Place Idx : Type*} {n : ℕ} {C V : Type*}
    (Φ : SpectralIsolationConfig Place Idx n C V) : V :=
  Φ.targetCuspidal.modeVector
/-- Total parabolic Eisenstein vector component `∑ i ∈ Φ.eisensteinIndices, v_i` of `Φ`. -/
def eisensteinComponent {Place Idx : Type*} {n : ℕ} {C V : Type*} [AddCommGroup V]
    (Φ : SpectralIsolationConfig Place Idx n C V) : V :=
  ∑ i ∈ Φ.eisensteinIndices, (Φ.eisensteinModes i).modeVector
/-- Total automorphic test vector `φ = φ_cusp + φ_eis` synthesized by `Φ`. -/
def totalAutomorphicVector {Place Idx : Type*} {n : ℕ} {C V : Type*} [AddCommGroup V]
    (Φ : SpectralIsolationConfig Place Idx n C V) : V :=
  cuspComponent Φ + eisensteinComponent Φ
/-- Spectral action of `M : MultiPlaceMultiplier Place C` across all modes of `Φ`. -/
noncomputable def applyMultiplierConfig {Place Idx : Type*} {n : ℕ} {C V : Type*}
    [CommRing C] [AddCommGroup V] [Module C V]
    (M : MultiPlaceMultiplier Place C) (Φ : SpectralIsolationConfig Place Idx n C V) :
    SpectralIsolationConfig Place Idx n C V where
  targetCuspidal := applyMultiplierToMode M Φ.targetCuspidal
  eisensteinIndices := Φ.eisensteinIndices
  eisensteinModes i := applyMultiplierToMode M (Φ.eisensteinModes i)
/-- Predicate asserting `M` acts as `1` on `targetCuspidal` and `0` on active Eisenstein modes. -/
def IsIsolatingMultiplierFor {Place Idx : Type*} {n : ℕ} {C V : Type*} [CommRing C]
    (M : MultiPlaceMultiplier Place C) (Φ : SpectralIsolationConfig Place Idx n C V) : Prop :=
  evalMultiPlaceMultiplier M Φ.targetCuspidal.modeParam = 1 ∧
    ∀ i ∈ Φ.eisensteinIndices, evalMultiPlaceMultiplier M (Φ.eisensteinModes i).modeParam = 0
/-- Trace separation of `Φ.targetCuspidal` from every active Eisenstein packet on `W`. -/
def IsTraceSeparatedAtPlaces {Place Idx : Type*} {n : ℕ} {C V : Type*} [CommRing C]
    (W : Finset Place) (Φ : SpectralIsolationConfig Place Idx n C V) : Prop :=
  ∀ i ∈ Φ.eisensteinIndices, ∃ v ∈ W,
    largeSatakeTrace (Φ.targetCuspidal.modeParam v) ≠
        largeSatakeTrace ((Φ.eisensteinModes i).modeParam v) ∨
      smallSatakeTrace (Φ.targetCuspidal.modeParam v) ≠
        smallSatakeTrace ((Φ.eisensteinModes i).modeParam v)
/-- Canonical multi-place Lagrange--Vandermonde isolating multiplier attached to `Φ` on `W`. -/
noncomputable def configIsolatingMultiplier {Place Idx : Type*} {n : ℕ} {C V : Type*}
    [Field C] [DecidableEq C] (W : Finset Place)
    (Φ : SpectralIsolationConfig Place Idx n C V) : MultiPlaceMultiplier Place C :=
  packetFamilyIsolatingMultiplier W Φ.eisensteinIndices Φ.targetCuspidal.modeParam
    (fun i => (Φ.eisensteinModes i).modeParam)
/-- Whenever `Φ` is trace-separated on `W`, `configIsolatingMultiplier W Φ` isolates `Φ`
(Beuzart-Plessis--Liu--Zhang--Zhu, Theorem 3.6). -/
theorem isIsolating_configIsolatingMultiplier {Place Idx : Type*} {n : ℕ}
    {C V : Type*} [Field C] [DecidableEq C] (W : Finset Place)
    (Φ : SpectralIsolationConfig Place Idx n C V) (hsep : IsTraceSeparatedAtPlaces W Φ) :
    IsIsolatingMultiplierFor (configIsolatingMultiplier W Φ) Φ :=
  ⟨eval_packetFamilyIsolatingMultiplier_target W _ _ _, fun i hi =>
    eval_packetFamilyIsolatingMultiplier_zero W Φ.eisensteinIndices
      Φ.targetCuspidal.modeParam (fun j => (Φ.eisensteinModes j).modeParam) hi (hsep i hi)⟩
/-- An isolating multiplier fixes the target cuspidal component `cuspComponent Φ`. -/
theorem cuspComponent_applyMultiplierConfig_eq {Place Idx : Type*} {n : ℕ} {C V : Type*}
    [CommRing C] [AddCommGroup V] [Module C V]
    {M : MultiPlaceMultiplier Place C} {Φ : SpectralIsolationConfig Place Idx n C V}
    (hiso : IsIsolatingMultiplierFor M Φ) :
    cuspComponent (applyMultiplierConfig M Φ) = cuspComponent Φ := by
  unfold cuspComponent applyMultiplierConfig applyMultiplierToMode
  dsimp
  rw [hiso.1, one_smul]
/-- An isolating multiplier annihilates the continuous component `eisensteinComponent Φ`. -/
theorem eisensteinComponent_applyMultiplierConfig_eq_zero {Place Idx : Type*} {n : ℕ}
    {C V : Type*} [CommRing C] [AddCommGroup V] [Module C V]
    {M : MultiPlaceMultiplier Place C} {Φ : SpectralIsolationConfig Place Idx n C V}
    (hiso : IsIsolatingMultiplierFor M Φ) :
    eisensteinComponent (applyMultiplierConfig M Φ) = 0 := by
  unfold eisensteinComponent applyMultiplierConfig applyMultiplierToMode
  dsimp
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hiso.2 i hi, zero_smul]
/-- Cuspidal spectrum isolation (`cuspidalIsolation_proj_eq`, BPLZZ Theorem 1.5). -/
theorem cuspidalIsolation_proj_eq {Place Idx : Type*} {n : ℕ} {C V : Type*}
    [CommRing C] [AddCommGroup V] [Module C V] {M : MultiPlaceMultiplier Place C}
    {Φ : SpectralIsolationConfig Place Idx n C V} (hiso : IsIsolatingMultiplierFor M Φ) :
    totalAutomorphicVector (applyMultiplierConfig M Φ) = cuspComponent Φ := by
  unfold totalAutomorphicVector
  rw [cuspComponent_applyMultiplierConfig_eq hiso,
    eisensteinComponent_applyMultiplierConfig_eq_zero hiso, add_zero]
/-- Iterated operator idempotence of an isolating multiplier on `π₀ ⊕ E_cont`. -/
theorem cuspidalIsolation_iterated_idem {Place Idx : Type*} {n : ℕ} {C V : Type*}
    [CommRing C] [AddCommGroup V] [Module C V] {M : MultiPlaceMultiplier Place C}
    {Φ : SpectralIsolationConfig Place Idx n C V} (hiso : IsIsolatingMultiplierFor M Φ) :
    totalAutomorphicVector (applyMultiplierConfig M (applyMultiplierConfig M Φ)) =
      totalAutomorphicVector (applyMultiplierConfig M Φ) := by
  have hiso2 : IsIsolatingMultiplierFor M (applyMultiplierConfig M Φ) := hiso
  rw [cuspidalIsolation_proj_eq hiso2, cuspidalIsolation_proj_eq hiso]
  exact cuspComponent_applyMultiplierConfig_eq hiso
/-- Convolution-square idempotence of `mulMultiPlaceMultiplier M M` on `π₀ ⊕ E_cont`. -/
theorem cuspidalIsolation_conv_idem {Place Idx : Type*} [DecidableEq Place] {n : ℕ} {C V : Type*}
    [CommRing C] [AddCommGroup V] [Module C V] {M : MultiPlaceMultiplier Place C}
    {Φ : SpectralIsolationConfig Place Idx n C V} (hiso : IsIsolatingMultiplierFor M Φ) :
    totalAutomorphicVector (applyMultiplierConfig (mulMultiPlaceMultiplier M M) Φ) =
      totalAutomorphicVector (applyMultiplierConfig M Φ) := by
  have hisoSq : IsIsolatingMultiplierFor (mulMultiPlaceMultiplier M M) Φ :=
    ⟨by rw [evalMultiPlaceMultiplier_mul, hiso.1, mul_one], fun i hi => by
      rw [evalMultiPlaceMultiplier_mul, hiso.2 i hi, mul_zero]⟩
  rw [cuspidalIsolation_proj_eq hisoSq, cuspidalIsolation_proj_eq hiso]
/-- Bilinear pairing adjoint shift under conjugate-self-dual Satake inversion `u ↦ u⁻¹`. -/
theorem bilinear_adjoint_shift_of_selfDual {Place : Type*} {n : ℕ} {C V W : Type*}
    [CommRing C] [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W]
    (B : V →ₗ[C] W →ₗ[C] C) (M : MultiPlaceMultiplier Place C) (U : Place → UnitarySatakePair n Cˣ)
    (h : ∀ v ∈ M.activePlaces, IsConjugateSelfDualPair (U v)) (x : V) (y : W) :
    B (evalMultiPlaceMultiplier M (fun v => coerceUnitSatakePair (U v)) • x) y =
      B x (evalAdjointMultiPlaceMultiplier M U • y) := by
  rw [map_smul, LinearMap.smul_apply, map_smul]
  rw [evalAdjointMultiPlaceMultiplier_eq_of_selfDual M U h]
/-- Unitary Gan--Gross--Prasad period configuration with spectral profile, isolator, and `P_H`. -/
structure UnitaryPeriodConfig (Place Idx : Type*) (n : ℕ)
    (C : Type*) [CommRing C] (V : Type*) [AddCommGroup V] [Module C V] where
  /-- Spectral decomposition configuration of the automorphic test vector. -/
  profile : SpectralIsolationConfig Place Idx n C V
  /-- Multi-place Hecke multiplier applied prior to period evaluation. -/
  isolator : MultiPlaceMultiplier Place C
  /-- Linear unitary Gan--Gross--Prasad period functional `P_H : V →ₗ[C] C`. -/
  periodFunctional : V →ₗ[C] C
/-- Extensionality for `UnitaryPeriodConfig`. -/
@[scoped ext] theorem unitaryPeriodConfig_ext {Place Idx : Type*} {n : ℕ} {C V : Type*}
    [CommRing C] [AddCommGroup V] [Module C V] {cfg₁ cfg₂ : UnitaryPeriodConfig Place Idx n C V}
    (hp : cfg₁.profile = cfg₂.profile) (hi : cfg₁.isolator = cfg₂.isolator)
    (hf : cfg₁.periodFunctional = cfg₂.periodFunctional) : cfg₁ = cfg₂ :=
  match cfg₁, cfg₂, hp, hi, hf with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Unisolated global period `P_H(φ_cusp + φ_eis)` prior to multiplier isolation. -/
def rawGlobalPeriod {Place Idx : Type*} {n : ℕ} {C V : Type*} [CommRing C] [AddCommGroup V]
    [Module C V] (cfg : UnitaryPeriodConfig Place Idx n C V) : C :=
  cfg.periodFunctional (totalAutomorphicVector cfg.profile)
/-- Multiplier-isolated global period `P_H(M φ)`. -/
noncomputable def isolatedGlobalPeriod {Place Idx : Type*} {n : ℕ} {C V : Type*} [CommRing C]
    [AddCommGroup V] [Module C V] (cfg : UnitaryPeriodConfig Place Idx n C V) : C :=
  cfg.periodFunctional (totalAutomorphicVector (applyMultiplierConfig cfg.isolator cfg.profile))
/-- Target cuspidal `π₀`-period `P_H(φ_cusp)`. -/
def cuspidalTargetPeriod {Place Idx : Type*} {n : ℕ} {C V : Type*} [CommRing C] [AddCommGroup V]
    [Module C V] (cfg : UnitaryPeriodConfig Place Idx n C V) : C :=
  cfg.periodFunctional (cuspComponent cfg.profile)
/-- Continuous Eisenstein leakage period `P_H(φ_eis)`. -/
def eisensteinLeakagePeriod {Place Idx : Type*} {n : ℕ} {C V : Type*} [CommRing C] [AddCommGroup V]
    [Module C V] (cfg : UnitaryPeriodConfig Place Idx n C V) : C :=
  cfg.periodFunctional (eisensteinComponent cfg.profile)
/-- Additive decomposition of `rawGlobalPeriod` into cuspidal plus Eisenstein periods. -/
theorem cuspidal_add_leakage_eq_rawGlobalPeriod {Place Idx : Type*} {n : ℕ} {C V : Type*}
    [CommRing C] [AddCommGroup V] [Module C V] (cfg : UnitaryPeriodConfig Place Idx n C V) :
    cuspidalTargetPeriod cfg + eisensteinLeakagePeriod cfg = rawGlobalPeriod cfg :=
  (map_add cfg.periodFunctional (cuspComponent cfg.profile)
    (eisensteinComponent cfg.profile)).symm
/-- Period isolation identity (`P_H(M φ) = P_H(φ_cusp)`, BPLZZ Theorem 1.5). -/
theorem isolatedGlobalPeriod_eq_cuspidalTargetPeriod {Place Idx : Type*} {n : ℕ} {C V : Type*}
    [CommRing C] [AddCommGroup V] [Module C V] {cfg : UnitaryPeriodConfig Place Idx n C V}
    (hiso : IsIsolatingMultiplierFor cfg.isolator cfg.profile) :
    isolatedGlobalPeriod cfg = cuspidalTargetPeriod cfg := by
  unfold isolatedGlobalPeriod cuspidalTargetPeriod
  rw [cuspidalIsolation_proj_eq hiso]
/-- Symmetric period isolation identity with `isolatedGlobalPeriod` on the right-hand side. -/
theorem cuspidalTargetPeriod_eq_isolatedGlobalPeriod {Place Idx : Type*} {n : ℕ} {C V : Type*}
    [CommRing C] [AddCommGroup V] [Module C V] {cfg : UnitaryPeriodConfig Place Idx n C V}
    (hiso : IsIsolatingMultiplierFor cfg.isolator cfg.profile) :
    cuspidalTargetPeriod cfg = isolatedGlobalPeriod cfg :=
  (isolatedGlobalPeriod_eq_cuspidalTargetPeriod hiso).symm
/-- Bidirectional equivalence between isolated global and cuspidal `π₀`-period nonvanishing. -/
theorem isolatedGlobalPeriod_ne_zero_iff_cuspidal {Place Idx : Type*} {n : ℕ} {C V : Type*}
    [CommRing C] [AddCommGroup V] [Module C V] {cfg : UnitaryPeriodConfig Place Idx n C V}
    (hiso : IsIsolatingMultiplierFor cfg.isolator cfg.profile) :
    isolatedGlobalPeriod cfg ≠ 0 ↔ cuspidalTargetPeriod cfg ≠ 0 := by
  rw [isolatedGlobalPeriod_eq_cuspidalTargetPeriod hiso]
/-- Family-level bidirectional period nonvanishing equivalence across test configurations. -/
theorem exists_isolated_period_ne_zero_iff_cuspidal {Place Idx TestIdx : Type*} {n : ℕ}
    {C V : Type*} [CommRing C] [AddCommGroup V] [Module C V]
    (fam : TestIdx → UnitaryPeriodConfig Place Idx n C V)
    (hiso : ∀ t : TestIdx, IsIsolatingMultiplierFor (fam t).isolator (fam t).profile) :
    (∃ t : TestIdx, isolatedGlobalPeriod (fam t) ≠ 0) ↔
      (∃ t : TestIdx, cuspidalTargetPeriod (fam t) ≠ 0) :=
  ⟨fun ⟨t, ht⟩ => ⟨t, (isolatedGlobalPeriod_ne_zero_iff_cuspidal (hiso t)).mp ht⟩,
    fun ⟨t, ht⟩ => ⟨t, (isolatedGlobalPeriod_ne_zero_iff_cuspidal (hiso t)).mpr ht⟩⟩

/-! ### 5. Closed Rational Ground Configurations in Ranks `1, 2, 3` and Sharpness Obstructions -/
/-- Invertible unit `2 ∈ ℚˣ` guarded by natural cast nonvanishing. -/
def amuUnitTwo : ℚˣ := Units.mk0 ((2 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (by decide))
/-- Invertible unit `3 ∈ ℚˣ` guarded by natural cast nonvanishing. -/
def amuUnitThree : ℚˣ := Units.mk0 ((3 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (by decide))
/-- Invertible unit `5 ∈ ℚˣ` guarded by natural cast nonvanishing. -/
def amuUnitFive : ℚˣ := Units.mk0 ((5 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (by decide))
/-- Product identity confirming `(amuUnitTwo : ℚ) * (amuUnitThree : ℚ) * (amuUnitFive : ℚ) = 30`. -/
theorem amuUnits_product_eq :
    (amuUnitTwo : ℚ) * (amuUnitThree : ℚ) * (amuUnitFive : ℚ) = 30 := by
  unfold amuUnitTwo amuUnitThree amuUnitFive
  norm_num
/-- Closed rank-`1` (`U(2) × U(1)`) cuspidal Satake pair over `ℚ`. -/
def amuRankOneCuspidalPair : UnitarySatakePair 1 ℚ := ⟨![2, 5], fun k => 3 + (k.val : ℚ)⟩
/-- Closed rank-`1` (`U(2) × U(1)`) Eisenstein Satake pair over `ℚ`. -/
def amuRankOneEisensteinPair : UnitarySatakePair 1 ℚ := ⟨![1, 4], fun k => 2 + (k.val : ℚ)⟩
/-- Closed rank-`2` (`U(3) × U(2)`) cuspidal Satake pair over `ℚ`. -/
def amuRankTwoCuspidalPair : UnitarySatakePair 2 ℚ := ⟨![3, 2, 1], ![4, 1]⟩
/-- Closed rank-`2` (`U(3) × U(2)`) Eisenstein Satake pair over `ℚ`. -/
def amuRankTwoEisensteinPair : UnitarySatakePair 2 ℚ := ⟨![1, 1, 1], ![2, 0]⟩
/-- Closed rank-`3` (`U(4) × U(3)`) cuspidal Satake pair over `ℚ`. -/
def amuRankThreeCuspidalPair : UnitarySatakePair 3 ℚ := ⟨![4, 3, 2, 1], ![3, 2, 1]⟩
/-- Closed rank-`3` (`U(4) × U(3)`) Eisenstein Satake pair over `ℚ`. -/
def amuRankThreeEisensteinPair : UnitarySatakePair 3 ℚ := ⟨![2, 2, 1, 1], ![1, 1, 1]⟩
/-- Exact joint and Rankin--Selberg traces for the rank-`1` (`U(2) × U(1)`) ground pairs. -/
theorem amuRankOne_traces_and_sep : jointSatakeTrace amuRankOneCuspidalPair = 10 ∧
      jointSatakeTrace amuRankOneEisensteinPair = 7 ∧
      rankinSelbergSatakeTrace amuRankOneCuspidalPair = 21 := by
  unfold jointSatakeTrace rankinSelbergSatakeTrace largeSatakeTrace smallSatakeTrace
  unfold amuRankOneCuspidalPair amuRankOneEisensteinPair
  simp [Fin.sum_univ_two]
  norm_num
/-- Exact traces and quadratic Newton sums for the rank-`2` (`U(3) × U(2)`) ground pairs. -/
theorem amuRankTwo_traces_and_quadratic : largeSatakeTrace amuRankTwoCuspidalPair = 6 ∧
      largeSatakeTrace amuRankTwoEisensteinPair = 3 ∧
      largeQuadraticSatakeSum amuRankTwoCuspidalPair = 14 ∧
      smallQuadraticSatakeSum amuRankTwoCuspidalPair = 17 := by
  unfold largeSatakeTrace largeQuadraticSatakeSum smallQuadraticSatakeSum
  unfold amuRankTwoCuspidalPair amuRankTwoEisensteinPair
  simp [Fin.sum_univ_three, Fin.sum_univ_two]
  norm_num
/-- Exact traces and Rankin--Selberg trace for the rank-`3` (`U(4) × U(3)`) ground pairs. -/
theorem amuRankThree_traces_and_rankinSelberg : largeSatakeTrace amuRankThreeCuspidalPair = 10 ∧
      smallSatakeTrace amuRankThreeCuspidalPair = 6 ∧
      rankinSelbergSatakeTrace amuRankThreeCuspidalPair = 60 ∧
      rankinSelbergSatakeTrace amuRankThreeEisensteinPair = 18 := by
  unfold rankinSelbergSatakeTrace largeSatakeTrace smallSatakeTrace
  unfold amuRankThreeCuspidalPair amuRankThreeEisensteinPair
  simp [Fin.sum_univ_four, Fin.sum_univ_three]
  norm_num
/-- Closed conjugate-self-dual `UnitarySatakePair 1 ℚˣ` on `U(2) × U(1)`. -/
def amuRankOneSelfDualPair : UnitarySatakePair 1 ℚˣ := ⟨![amuUnitTwo, amuUnitTwo⁻¹], fun _ => 1⟩
/-- Closed conjugate-self-dual `UnitarySatakePair 2 ℚˣ` on `U(3) × U(2)`. -/
def amuRankTwoSelfDualPair : UnitarySatakePair 2 ℚˣ :=
  ⟨![amuUnitTwo, 1, amuUnitTwo⁻¹], ![amuUnitThree, amuUnitThree⁻¹]⟩
/-- Closed conjugate-self-dual `UnitarySatakePair 3 ℚˣ` on `U(4) × U(3)`. -/
def amuRankThreeSelfDualPair : UnitarySatakePair 3 ℚˣ :=
  ⟨![amuUnitTwo, amuUnitThree, amuUnitThree⁻¹, amuUnitTwo⁻¹], ![amuUnitFive, 1, amuUnitFive⁻¹]⟩
/-- Conjugate-self-duality holds for all three ground unit pairs in ranks `1, 2, 3`. -/
theorem isConjugateSelfDualPair_amuGroundRanks :
    IsConjugateSelfDualPair amuRankOneSelfDualPair ∧
      IsConjugateSelfDualPair amuRankTwoSelfDualPair ∧
      IsConjugateSelfDualPair amuRankThreeSelfDualPair := by
  refine ⟨⟨?_, fun _ => inv_one.symm⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i
    fin_cases i
    · rfl
    · exact (inv_inv amuUnitTwo).symm
  · intro i
    fin_cases i
    · rfl
    · exact inv_one.symm
    · exact (inv_inv amuUnitTwo).symm
  · intro j
    fin_cases j
    · rfl
    · exact (inv_inv amuUnitThree).symm
  · intro i
    fin_cases i
    · rfl
    · rfl
    · exact (inv_inv amuUnitThree).symm
    · exact (inv_inv amuUnitTwo).symm
  · intro j
    fin_cases j
    · rfl
    · exact inv_one.symm
    · exact (inv_inv amuUnitFive).symm
/-- Closed factorized Satake multiplier over `ℚ` annihilating traces `(3, 2)`. -/
noncomputable def amuFactorizedGroundOne : FactorizedSatakeMultiplier ℚ :=
  ⟨Polynomial.X - Polynomial.C 3, Polynomial.X - Polynomial.C 2⟩
/-- Second closed factorized Satake multiplier over `ℚ` acting linearly on both traces. -/
noncomputable def amuFactorizedGroundTwo : FactorizedSatakeMultiplier ℚ :=
  ⟨Polynomial.X + Polynomial.C 1, Polynomial.C 2 * Polynomial.X⟩
/-- Ground evaluations of `amuFactorizedGroundOne` and `amuFactorizedGroundTwo` in rank `2`. -/
theorem amuFactorizedGround_evaluations :
    evalFactorizedMultiplier amuFactorizedGroundOne amuRankTwoCuspidalPair = 9 ∧
      evalFactorizedMultiplier amuFactorizedGroundOne amuRankTwoEisensteinPair = 0 ∧
      evalFactorizedMultiplier amuFactorizedGroundTwo amuRankTwoCuspidalPair = 70 := by
  unfold evalFactorizedMultiplier amuFactorizedGroundOne amuFactorizedGroundTwo
  rw [amuRankTwo_traces_and_quadratic.1, amuRankTwo_traces_and_quadratic.2.1]
  have hs1 : smallSatakeTrace amuRankTwoCuspidalPair = 5 := by
    unfold smallSatakeTrace amuRankTwoCuspidalPair
    simp [Fin.sum_univ_two]
    norm_num
  have hs2 : smallSatakeTrace amuRankTwoEisensteinPair = 2 := by
    unfold smallSatakeTrace amuRankTwoEisensteinPair
    simp [Fin.sum_univ_two]
  rw [hs1, hs2]
  simp
  norm_num
/-- First closed multi-place Hecke multiplier over `ℚ`, active at place `0`. -/
noncomputable def amuMultiPlaceGroundOne : MultiPlaceMultiplier ℕ ℚ :=
  singlePlaceMultiplier 0 amuFactorizedGroundOne
/-- Second closed multi-place Hecke multiplier over `ℚ`, active at places `{0, 1}`. -/
noncomputable def amuMultiPlaceGroundTwo : MultiPlaceMultiplier ℕ ℚ :=
  ⟨{0, 1}, fun v => if v = 0 then amuFactorizedGroundOne else amuFactorizedGroundTwo⟩
/-- Ground evaluations of `amuMultiPlaceGroundOne` and `amuMultiPlaceGroundTwo`. -/
theorem amuMultiPlaceGround_evaluations :
    evalMultiPlaceMultiplier amuMultiPlaceGroundOne (fun _ => amuRankTwoCuspidalPair) = 9 ∧
      evalMultiPlaceMultiplier amuMultiPlaceGroundTwo
        (fun _ => amuRankTwoCuspidalPair) = 630 := by
  refine ⟨?_, ?_⟩
  · rw [amuMultiPlaceGroundOne, evalMultiPlaceMultiplier_singlePlace]
    exact amuFactorizedGround_evaluations.1
  · unfold evalMultiPlaceMultiplier amuMultiPlaceGroundTwo
    rw [Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
    simp [amuFactorizedGround_evaluations.1, amuFactorizedGround_evaluations.2.2]
    norm_num
/-- Closed cuspidal `AutomorphicMode` in rank `n = 2` with nonzero vector `![5, -2] ∈ ℚ²`. -/
def amuCuspidalModeGround : AutomorphicMode ℕ 2 ℚ (Fin 2 → ℚ) :=
  ⟨fun _ => amuRankTwoCuspidalPair, ![5, -2]⟩
/-- First closed Eisenstein `AutomorphicMode` in rank `n = 2` with vector `![2, 1] ∈ ℚ²`. -/
def amuEisensteinModeGroundZero : AutomorphicMode ℕ 2 ℚ (Fin 2 → ℚ) :=
  ⟨fun _ => amuRankTwoEisensteinPair, ![2, 1]⟩
/-- Second closed Eisenstein `AutomorphicMode` in rank `n = 2` with vector `![1, 0] ∈ ℚ²`. -/
def amuEisensteinModeGroundOne : AutomorphicMode ℕ 2 ℚ (Fin 2 → ℚ) :=
  ⟨fun _ => ⟨![2, 1, 1], ![1, 0]⟩, ![1, 0]⟩
/-- Closed rank-`3` (`U(4) × U(3)`) cuspidal `AutomorphicMode` over `ℚ`. -/
def amuRankThreeCuspidalMode : AutomorphicMode ℕ 3 ℚ (Fin 2 → ℚ) :=
  ⟨fun _ => amuRankThreeCuspidalPair, ![3, 4]⟩
/-- Sharpness Obstruction 1 (Scalar CAP Collision): if `μ₀ ∈ S`, no polynomial `P` vanishes on
`S` while evaluating to `1` at `μ₀`. -/
theorem not_exists_isolating_poly_of_mem {C : Type*} [CommRing C] [Nontrivial C]
    {S : Finset C} {μ₀ : C} (hmem : μ₀ ∈ S) :
    ¬ ∃ P : Polynomial C,
      (∀ s ∈ S, Polynomial.aeval s P = 0) ∧ Polynomial.aeval μ₀ P = 1 := by
  rintro ⟨P, hzero, hone⟩
  have h0 : Polynomial.aeval μ₀ P = 0 := hzero μ₀ hmem
  rw [h0] at hone
  exact zero_ne_one hone
/-- Exact necessary and sufficient criterion: an isolating polynomial exists iff `μ₀ ∉ S`. -/
theorem exists_isolating_poly_iff_notMem {C : Type*} [Field C] (S : Finset C) (μ₀ : C) :
    (∃ P : Polynomial C,
      (∀ s ∈ S, Polynomial.aeval s P = 0) ∧ Polynomial.aeval μ₀ P = 1) ↔ μ₀ ∉ S :=
  ⟨fun hex hmem => not_exists_isolating_poly_of_mem hmem hex, fun hdisj =>
    ⟨isolatingPoly S μ₀ hdisj, fun _ hs => aeval_isolatingPoly_eq_zero_of_mem hdisj hs,
      aeval_isolatingPoly_self S μ₀ hdisj⟩⟩
/-- Automorphic CAP collision obstruction: if an active Eisenstein mode shares both local Satake
traces with `targetCuspidal` at every place, no `MultiPlaceMultiplier` can isolate `Φ`. -/
theorem not_isIsolatingMultiplierFor_of_trace_collision {Place Idx : Type*} {n : ℕ}
    {C V : Type*} [CommRing C] [Nontrivial C]
    (M : MultiPlaceMultiplier Place C) (Φ : SpectralIsolationConfig Place Idx n C V)
    {i₀ : Idx} (hi₀ : i₀ ∈ Φ.eisensteinIndices)
    (hcoll : ∀ v : Place,
      largeSatakeTrace (Φ.targetCuspidal.modeParam v) =
          largeSatakeTrace ((Φ.eisensteinModes i₀).modeParam v) ∧
        smallSatakeTrace (Φ.targetCuspidal.modeParam v) =
          smallSatakeTrace ((Φ.eisensteinModes i₀).modeParam v)) :
    ¬ IsIsolatingMultiplierFor M Φ := by
  intro hiso
  have heq :
      evalMultiPlaceMultiplier M Φ.targetCuspidal.modeParam =
        evalMultiPlaceMultiplier M (Φ.eisensteinModes i₀).modeParam := by
    unfold evalMultiPlaceMultiplier evalFactorizedMultiplier
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [(hcoll v).1, (hcoll v).2]
  have h1 : evalMultiPlaceMultiplier M Φ.targetCuspidal.modeParam = 1 := hiso.1
  have h0 : evalMultiPlaceMultiplier M (Φ.eisensteinModes i₀).modeParam = 0 := hiso.2 i₀ hi₀
  rw [heq, h0] at h1
  exact zero_ne_one h1
/-- Closed CAP-collision `SpectralIsolationConfig` on `U(3) × U(2)` over `ℚ`. -/
def amuCollisionSpectralConfig : SpectralIsolationConfig ℕ (Fin 2) 2 ℚ (Fin 2 → ℚ) :=
  ⟨amuCuspidalModeGround, Finset.univ, fun i =>
    if i = 0 then ⟨fun _ => amuRankTwoCuspidalPair, ![1, 1]⟩ else amuEisensteinModeGroundZero⟩
/-- Total automorphic vector synthesized by `amuCollisionSpectralConfig` equals `![8, 0]`. -/
theorem amuCollision_totalAutomorphicVector :
    totalAutomorphicVector amuCollisionSpectralConfig = ![8, 0] := by
  funext i
  fin_cases i
  · unfold totalAutomorphicVector cuspComponent eisensteinComponent amuCollisionSpectralConfig
    unfold amuCuspidalModeGround amuEisensteinModeGroundZero
    simp [Fin.sum_univ_two]
    norm_num
  · unfold totalAutomorphicVector cuspComponent eisensteinComponent amuCollisionSpectralConfig
    unfold amuCuspidalModeGround amuEisensteinModeGroundZero
    simp [Fin.sum_univ_two]
    norm_num
/-- Closed ground CAP collision theorem: no multi-place multiplier isolates this configuration. -/
theorem amuCollision_no_isolating_multiplier (M : MultiPlaceMultiplier ℕ ℚ) :
    ¬ IsIsolatingMultiplierFor M amuCollisionSpectralConfig :=
  not_isIsolatingMultiplierFor_of_trace_collision M amuCollisionSpectralConfig
    (Finset.mem_univ (0 : Fin 2)) fun _ => ⟨rfl, rfl⟩
/-- Closed `SpectralIsolationConfig` on `U(3) × U(2)` exhibiting Eisenstein period leakage. -/
def amuLeakageSpectralConfig : SpectralIsolationConfig ℕ (Fin 2) 2 ℚ (Fin 2 → ℚ) :=
  ⟨amuCuspidalModeGround, Finset.univ, fun i =>
    if i = 0 then amuEisensteinModeGroundZero else amuEisensteinModeGroundOne⟩
/-- Closed rank-`3` `SpectralIsolationConfig` on `U(4) × U(3)` over `ℚ`. -/
def amuRankThreeSpectralConfig : SpectralIsolationConfig ℕ (Fin 2) 3 ℚ (Fin 2 → ℚ) :=
  ⟨amuRankThreeCuspidalMode, Finset.univ, fun _ => ⟨fun _ => amuRankThreeEisensteinPair, ![1, 2]⟩⟩
/-- Linear unitary Gan--Gross--Prasad ground period functional `P_H(v) = 2 v₀ + 5 v₁` on `ℚ²`. -/
def amuGroundPeriodFunctional : (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  (2 : ℚ) • LinearMap.proj (0 : Fin 2) + (5 : ℚ) • LinearMap.proj (1 : Fin 2)
/-- Ground spectral multiplier actions on all four closed `AutomorphicMode` configurations. -/
theorem amuGroundModes_applyMultiplier_evals :
    applyMultiplierToMode amuMultiPlaceGroundOne amuCuspidalModeGround =
        ⟨fun _ => amuRankTwoCuspidalPair, (9 : ℚ) • ![5, -2]⟩ ∧
      applyMultiplierToMode amuMultiPlaceGroundOne amuEisensteinModeGroundZero =
        ⟨fun _ => amuRankTwoEisensteinPair, 0⟩ ∧
      applyMultiplierToMode (singlePlaceMultiplier 0 amuFactorizedGroundTwo)
          amuEisensteinModeGroundOne = ⟨fun _ => ⟨![2, 1, 1], ![1, 0]⟩, (10 : ℚ) • ![1, 0]⟩ ∧
      applyMultiplierToMode (singlePlaceMultiplier 0 amuFactorizedGroundTwo)
          amuRankThreeCuspidalMode =
        ⟨fun _ => amuRankThreeCuspidalPair, (132 : ℚ) • ![3, 4]⟩ := by
  refine ⟨automorphicMode_ext rfl ?_, automorphicMode_ext rfl ?_,
    automorphicMode_ext rfl ?_, automorphicMode_ext rfl ?_⟩
  · dsimp [applyMultiplierToMode, amuCuspidalModeGround]
    rw [amuMultiPlaceGround_evaluations.1]
  · dsimp [applyMultiplierToMode, amuEisensteinModeGroundZero]
    rw [amuMultiPlaceGroundOne, evalMultiPlaceMultiplier_singlePlace,
      amuFactorizedGround_evaluations.2.1, zero_smul]
  · dsimp [applyMultiplierToMode, amuEisensteinModeGroundOne]
    rw [evalMultiPlaceMultiplier_singlePlace]
    have hval : evalFactorizedMultiplier amuFactorizedGroundTwo ⟨![2, 1, 1], ![1, 0]⟩ = 10 := by
      unfold evalFactorizedMultiplier amuFactorizedGroundTwo largeSatakeTrace smallSatakeTrace
      simp [Fin.sum_univ_three, Fin.sum_univ_two]
      norm_num
    rw [hval]
  · dsimp [applyMultiplierToMode, amuRankThreeCuspidalMode]
    rw [evalMultiPlaceMultiplier_singlePlace]
    have hval : evalFactorizedMultiplier amuFactorizedGroundTwo amuRankThreeCuspidalPair = 132 := by
      unfold evalFactorizedMultiplier amuFactorizedGroundTwo
      rw [amuRankThree_traces_and_rankinSelberg.1, amuRankThree_traces_and_rankinSelberg.2.1]
      simp
      norm_num
    rw [hval]
/-- Pairwise evaluation of `amuGroundPeriodFunctional` on basis vectors `![1, 0]` and `![0, 1]`. -/
theorem amuGroundPeriodFunctional_basis_sum :
    amuGroundPeriodFunctional ![1, 0] + amuGroundPeriodFunctional ![0, 1] = 7 := by
  unfold amuGroundPeriodFunctional
  simp
  norm_num
/-- Closed `UnitaryPeriodConfig` for Sharpness Obstruction 2 (Eisenstein period leakage). -/
noncomputable def amuLeakagePeriodConfig : UnitaryPeriodConfig ℕ (Fin 2) 2 ℚ (Fin 2 → ℚ) :=
  ⟨amuLeakageSpectralConfig, configIsolatingMultiplier {0} amuLeakageSpectralConfig,
    amuGroundPeriodFunctional⟩
/-- Second closed `UnitaryPeriodConfig` in rank `n = 3` (`U(4) × U(3)`) with period `26 ≠ 0`. -/
noncomputable def amuRankThreePeriodConfig : UnitaryPeriodConfig ℕ (Fin 2) 3 ℚ (Fin 2 → ℚ) :=
  ⟨amuRankThreeSpectralConfig, configIsolatingMultiplier {0} amuRankThreeSpectralConfig,
    amuGroundPeriodFunctional⟩
/-- `amuLeakageSpectralConfig` is trace-separated at the single place `{0}`. -/
theorem isTraceSeparatedAtPlaces_amuLeakage :
    IsTraceSeparatedAtPlaces {0} amuLeakageSpectralConfig := by
  intro i _
  refine ⟨0, Finset.mem_singleton_self 0, Or.inl ?_⟩
  fin_cases i
  · dsimp [amuLeakageSpectralConfig, amuCuspidalModeGround, amuEisensteinModeGroundZero]
    rw [amuRankTwo_traces_and_quadratic.1, amuRankTwo_traces_and_quadratic.2.1]
    norm_num
  · dsimp [amuLeakageSpectralConfig, amuCuspidalModeGround, amuEisensteinModeGroundOne]
    rw [amuRankTwo_traces_and_quadratic.1]
    unfold largeSatakeTrace
    simp [Fin.sum_univ_three]
    norm_num
/-- `amuLeakagePeriodConfig.isolator` isolates `amuLeakagePeriodConfig.profile`. -/
theorem isIsolatingMultiplierFor_amuLeakagePeriodConfig :
    IsIsolatingMultiplierFor amuLeakagePeriodConfig.isolator amuLeakagePeriodConfig.profile :=
  isIsolating_configIsolatingMultiplier {0} amuLeakageSpectralConfig
    isTraceSeparatedAtPlaces_amuLeakage
/-- `amuRankThreeSpectralConfig` is trace-separated at `{0}` and yields isolated period `26`. -/
theorem isIsolating_and_period_amuRankThreePeriodConfig :
    IsTraceSeparatedAtPlaces {0} amuRankThreeSpectralConfig ∧
      IsIsolatingMultiplierFor amuRankThreePeriodConfig.isolator amuRankThreePeriodConfig.profile ∧
      isolatedGlobalPeriod amuRankThreePeriodConfig = 26 := by
  have hsep : IsTraceSeparatedAtPlaces {0} amuRankThreeSpectralConfig := by
    intro i _
    refine ⟨0, Finset.mem_singleton_self 0, Or.inl ?_⟩
    dsimp [amuRankThreeSpectralConfig, amuRankThreeCuspidalMode]
    rw [amuRankThree_traces_and_rankinSelberg.1]
    unfold largeSatakeTrace amuRankThreeEisensteinPair
    simp [Fin.sum_univ_four]
    norm_num
  have hiso : IsIsolatingMultiplierFor
      amuRankThreePeriodConfig.isolator amuRankThreePeriodConfig.profile :=
    isIsolating_configIsolatingMultiplier {0} amuRankThreeSpectralConfig hsep
  refine ⟨hsep, hiso, ?_⟩
  rw [isolatedGlobalPeriod_eq_cuspidalTargetPeriod hiso]
  unfold cuspidalTargetPeriod amuRankThreePeriodConfig amuRankThreeSpectralConfig
  unfold amuGroundPeriodFunctional cuspComponent amuRankThreeCuspidalMode
  simp
  norm_num
/-- Sharpness Obstruction 2: `φ_cusp = ![5, -2] ≠ 0` has `P_H(φ_cusp) = 0`, `P_H(φ) = 11 ≠ 0`
unisolated, and `P_H(M φ) = 0` after multiplier isolation. -/
theorem amuLeakage_unisolated_vs_isolated_period : cuspComponent amuLeakageSpectralConfig ≠ 0 ∧
      cuspidalTargetPeriod amuLeakagePeriodConfig = 0 ∧
      rawGlobalPeriod amuLeakagePeriodConfig = 11 ∧
      isolatedGlobalPeriod amuLeakagePeriodConfig = 0 := by
  have hcusp_ne : cuspComponent amuLeakageSpectralConfig ≠ 0 := fun hzero => by
    have h0 := congrFun hzero 0
    dsimp [cuspComponent, amuLeakageSpectralConfig, amuCuspidalModeGround] at h0
    norm_num at h0
  have hcusp_per : cuspidalTargetPeriod amuLeakagePeriodConfig = 0 := by
    unfold cuspidalTargetPeriod amuLeakagePeriodConfig amuGroundPeriodFunctional
    unfold cuspComponent amuLeakageSpectralConfig amuCuspidalModeGround
    simp
    norm_num
  have hleak : eisensteinLeakagePeriod amuLeakagePeriodConfig = 11 := by
    unfold eisensteinLeakagePeriod amuLeakagePeriodConfig amuGroundPeriodFunctional
    unfold eisensteinComponent amuLeakageSpectralConfig
    unfold amuEisensteinModeGroundZero amuEisensteinModeGroundOne
    simp [Fin.sum_univ_two]
    norm_num
  have hraw : rawGlobalPeriod amuLeakagePeriodConfig = 11 := by
    rw [← cuspidal_add_leakage_eq_rawGlobalPeriod, hcusp_per, hleak, zero_add]
  have hiso : isolatedGlobalPeriod amuLeakagePeriodConfig = 0 := by
    rw [isolatedGlobalPeriod_eq_cuspidalTargetPeriod
      isIsolatingMultiplierFor_amuLeakagePeriodConfig, hcusp_per]
  exact ⟨hcusp_ne, hcusp_per, hraw, hiso⟩
/-- Closed `SpectralIsolationConfig` on `U(3) × U(2)` for Sharpness Obstruction 3. -/
def amuTwoPlaceSpectralConfig : SpectralIsolationConfig ℕ (Fin 2) 2 ℚ (Fin 2 → ℚ) where
  targetCuspidal :=
    ⟨fun v => if v = 0 then amuRankTwoCuspidalPair else ⟨![2, 2, 1], ![3, 1]⟩, ![4, 1]⟩
  eisensteinIndices := Finset.univ
  eisensteinModes i :=
    if i = 0 then
      ⟨fun v => if v = 0 then amuRankTwoCuspidalPair else amuRankTwoEisensteinPair, ![1, 2]⟩
    else ⟨fun v => if v = 0 then amuRankTwoEisensteinPair else ⟨![2, 2, 1], ![3, 1]⟩, ![2, -1]⟩
/-- Local Satake parameter agreement at `v₁ = 0` with mode `0` and at `v₂ = 1` with mode `1`. -/
theorem amuTwoPlace_local_agreements : amuTwoPlaceSpectralConfig.targetCuspidal.modeParam 0 =
        (amuTwoPlaceSpectralConfig.eisensteinModes 0).modeParam 0 ∧
      amuTwoPlaceSpectralConfig.targetCuspidal.modeParam 1 =
        (amuTwoPlaceSpectralConfig.eisensteinModes 1).modeParam 1 := ⟨rfl, rfl⟩
/-- Sharpness Obstruction 3a: neither place `0` alone nor place `1` alone can isolate `π₀`. -/
theorem amuTwoPlace_single_place_insufficient : (∀ F : FactorizedSatakeMultiplier ℚ,
      ¬ IsIsolatingMultiplierFor (singlePlaceMultiplier 0 F) amuTwoPlaceSpectralConfig) ∧
    (∀ F : FactorizedSatakeMultiplier ℚ,
      ¬ IsIsolatingMultiplierFor (singlePlaceMultiplier 1 F) amuTwoPlaceSpectralConfig) := by
  refine ⟨fun F hiso => ?_, fun F hiso => ?_⟩
  · have h1 := hiso.1
    have h0 := hiso.2 0 (Finset.mem_univ 0)
    rw [evalMultiPlaceMultiplier_singlePlace, amuTwoPlace_local_agreements.1] at h1
    rw [evalMultiPlaceMultiplier_singlePlace] at h0
    exact zero_ne_one (h0 ▸ h1)
  · have h1 := hiso.1
    have h0 := hiso.2 1 (Finset.mem_univ 1)
    rw [evalMultiPlaceMultiplier_singlePlace, amuTwoPlace_local_agreements.2] at h1
    rw [evalMultiPlaceMultiplier_singlePlace] at h0
    exact zero_ne_one (h0 ▸ h1)
/-- Sharpness Obstruction 3b: across `{0, 1}`, `configIsolatingMultiplier {0, 1}` isolates `π₀`. -/
theorem amuTwoPlace_two_place_isolation_succeeds :
    IsTraceSeparatedAtPlaces {0, 1} amuTwoPlaceSpectralConfig ∧
      IsIsolatingMultiplierFor
        (configIsolatingMultiplier {0, 1} amuTwoPlaceSpectralConfig)
        amuTwoPlaceSpectralConfig := by
  have hsep : IsTraceSeparatedAtPlaces {0, 1} amuTwoPlaceSpectralConfig := by
    intro i _
    fin_cases i
    · refine ⟨1, by simp, Or.inl ?_⟩
      dsimp [amuTwoPlaceSpectralConfig]
      rw [amuRankTwo_traces_and_quadratic.2.1]
      unfold largeSatakeTrace
      simp [Fin.sum_univ_three]
      norm_num
    · refine ⟨0, by simp, Or.inl ?_⟩
      dsimp [amuTwoPlaceSpectralConfig]
      rw [amuRankTwo_traces_and_quadratic.1, amuRankTwo_traces_and_quadratic.2.1]
      norm_num
  exact ⟨hsep,
    isIsolating_configIsolatingMultiplier {0, 1} amuTwoPlaceSpectralConfig hsep⟩

end NumberTheory.Automorphic.ArthurMultiplierU
