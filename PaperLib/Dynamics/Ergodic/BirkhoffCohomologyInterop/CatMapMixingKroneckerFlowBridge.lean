/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import PaperLib.Dynamics.Ergodic.AbelianKroneckerFactor
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Dynamics.CatMap
public import TauCeti.Dynamics.Flow.Basic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Arnold's Cat Map, Mixing, Trivial Kronecker Factor, Fibonacci Periodic Points, and Flows

This module bridges hyperbolic toral automorphisms, ergodic mixing, the abelian Kronecker factor,
exact Fibonacci periodic-point counts, and continuous-time Birkhoff cocycles via time-one
discretization:

1. **Linear toral endomorphisms and Arnold's cat map**:
   `toralEndoMap` on `UnitAddTorus (Fin d)`, `toralAutoEquiv` for unimodular integer matrices
   (`|A.det| = 1`) via the integer inverse `A.det • A.adjugate`, Arnold's cat map `catMapTorus` on
   `UnitAddTorus (Fin 2)`, and `measurePreserving_toralAutoEquiv` proved via Haar uniqueness on
   compact topological additive groups.
2. **Dual Fourier action, infinite nonzero `SL(2, ℤ)` orbits, and strong mixing**:
   `mFourier_comp_toralEndoMap`, injectivity and infinitude of nonzero dual orbits under
   `TauCeti.catMap` (`catMap_dualOrbit_injective`, `catMap_dualOrbit_infinite`) from
   `TauCeti.det_one_sub_catMap_pow_neg`, and `catMap_preserves_haar_isMixing` via
   `UnitAddTorus.mFourierLp 2`, `UnitAddTorus.span_mFourierLp_closure_eq_top`, and
   `MeasureTheory.MeasurePreserving.isStronglyMixing_prob_iff_tendsto_inner_compMeasurePreserving`,
   with corollaries `catMap_isWeaklyMixing` and `catMap_ergodic`.
3. **Triviality of the abelian Kronecker factor**:
   `catMap_eigenfunction_ae_const` via Parseval's identity `UnitAddTorus.hasSum_sq_mFourierCoeff`
   and injectivity of nonzero dual orbits, the discrete `ℤ`-action `catMapAddAction`, and
   `catMap_trivial_abelianKroneckerFactor` establishing both existence of the trivial Kronecker
   factor map and collapse of every `MeasureTheory.IsAbelianKroneckerMap` to the trivial group.
4. **Exact Fibonacci periodic-point counts**:
   `card_ker_toralEndoMap` via an explicit isomorphism with `(Fin d → ℤ) ⧸ range B.mulVecLin` and
   `AddSubgroup.index_eq_natAbs_det`, the Fibonacci matrix power formula `catMap_pow_eq_fib`,
   `det_catMap_pow_sub_one_natAbs`, `catMap_periodicPoint_fibonacci_count`, and explicit small-`n`
   evaluations for `n = 1, 2, 3, 4`.
5. **Time-one flow and continuous-time Birkhoff cocycle discretization**:
   universe-polymorphic `timeOneMap`, `timeOneHomeomorph`, `flowBirkhoffCocycle`,
   `timeOneObservable`, cocycle and time-reversal identities bridging `Flow.reverse`, the
   discretization bridge `timeOneMap_flow_birkhoffCocycle_bridge` (with `birkhoffAverage`,
   periodic-orbit, and invariant-measure integral corollaries).
6. **Non-vacuity witnesses**:
   explicit witnesses exercising all cat-map mixing/Kronecker/periodic-count theorems and a
   concrete circle-rotation flow on `UnitAddCircle` with a nonconstant continuous observable.

All results are proved under standard Lean axioms.
-/

public section

open Filter Function Matrix MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Dynamics.ErgodicBirkhoffInterop

/-! ### 1. Linear toral endomorphisms and Arnold's cat map -/

section ToralEndomorphisms

/-- The additive group endomorphism of `UnitAddTorus (Fin d)` induced by an integer matrix
`A : Matrix (Fin d) (Fin d) ℤ`, acting coordinatewise by `(A x) i = ∑ j, A i j • x j`. -/
@[expose]
def toralEndoMap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    UnitAddTorus (Fin d) →+ UnitAddTorus (Fin d) where
  toFun x i := ∑ j : Fin d, A i j • x j
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [smul_add, Finset.sum_add_distrib]

/-- Definitional formula for `toralEndoMap`. -/
lemma toralEndoMap_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    (toralEndoMap A : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) =
      fun x i ↦ ∑ j : Fin d, A i j • x j :=
  rfl

/-- Coordinate evaluation of `toralEndoMap`. -/
@[simp]
lemma toralEndoMap_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (x : UnitAddTorus (Fin d))
    (i : Fin d) :
    toralEndoMap A x i = ∑ j : Fin d, A i j • x j :=
  rfl

/-- Continuity of `toralEndoMap A`. -/
@[simp, fun_prop]
theorem continuous_toralEndoMap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    Continuous (toralEndoMap A) := by
  change Continuous (fun x : UnitAddTorus (Fin d) ↦ fun i : Fin d ↦ ∑ j : Fin d, A i j • x j)
  fun_prop

/-- Borel measurability of `toralEndoMap A`. -/
@[simp, fun_prop]
theorem measurable_toralEndoMap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    Measurable (toralEndoMap A) :=
  (continuous_toralEndoMap A).measurable

/-- The identity matrix induces the identity endomorphism of `UnitAddTorus (Fin d)`. -/
@[simp]
theorem toralEndoMap_one {d : ℕ} :
    toralEndoMap (1 : Matrix (Fin d) (Fin d) ℤ) = AddMonoidHom.id (UnitAddTorus (Fin d)) := by
  refine AddMonoidHom.ext fun x ↦ funext fun i ↦ ?_
  rw [toralEndoMap_apply, AddMonoidHom.id_apply]
  have hterm (j : Fin d) : (1 : Matrix (Fin d) (Fin d) ℤ) i j • x j = if i = j then x j else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij, hij]
  simp [hterm]

/-- Matrix multiplication corresponds to composition of toral endomorphisms. -/
@[simp]
theorem toralEndoMap_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ) :
    toralEndoMap (A * B) = (toralEndoMap A).comp (toralEndoMap B) := by
  refine AddMonoidHom.ext fun x ↦ funext fun i ↦ ?_
  rw [toralEndoMap_apply, AddMonoidHom.comp_apply, toralEndoMap_apply]
  have hlhs : ∑ j : Fin d, (A * B) i j • x j =
      ∑ j : Fin d, ∑ k : Fin d, (A i k * B k j) • x j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_smul]
  have hrhs : ∑ k : Fin d, A i k • (toralEndoMap B x k) =
      ∑ k : Fin d, ∑ j : Fin d, (A i k * B k j) • x j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [toralEndoMap_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ (mul_zsmul _ _ _).symm
  rw [hlhs, hrhs]
  exact Finset.sum_comm

/-- Iterates of `toralEndoMap A` agree with `toralEndoMap (A ^ n)`. -/
@[simp]
theorem toralEndoMap_pow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (n : ℕ) :
    (toralEndoMap A)^[n] = toralEndoMap (A ^ n) := by
  induction n with
  | zero =>
    ext x i
    simp
  | succ n ih =>
    ext x i
    rw [Function.iterate_succ', Function.comp_apply, ih, pow_succ', toralEndoMap_mul,
      AddMonoidHom.comp_apply]

/-- Subtraction of matrices acts subtractively under `toralEndoMap`. -/
theorem toralEndoMap_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ) (x : UnitAddTorus (Fin d)) :
    toralEndoMap (A - B) x = toralEndoMap A x - toralEndoMap B x := by
  ext i
  simp [sub_smul, Finset.sum_sub_distrib]

private lemma mul_adjugate_smul_det_eq_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) :
    A * (A.det • A.adjugate) = 1 := by
  have hsq : A.det * A.det = 1 := by
    rcases abs_eq zero_le_one |>.mp hA with h | h <;> simp [h]
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hsq, one_smul]

private lemma adjugate_smul_det_mul_eq_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) :
    (A.det • A.adjugate) * A = 1 := by
  have hsq : A.det * A.det = 1 := by
    rcases abs_eq zero_le_one |>.mp hA with h | h <;> simp [h]
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hsq, one_smul]

/-- The topological additive group automorphism of `UnitAddTorus (Fin d)` induced by an integer
matrix `A` with `|A.det| = 1`, whose inverse is induced by `A.det • A.adjugate`. -/
@[expose]
def toralAutoEquiv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1) :
    UnitAddTorus (Fin d) ≃ₜ+ UnitAddTorus (Fin d) where
  toFun := toralEndoMap A
  invFun := toralEndoMap (A.det • A.adjugate)
  left_inv x := by
    change ((toralEndoMap (A.det • A.adjugate)).comp (toralEndoMap A)) x = x
    rw [← toralEndoMap_mul, adjugate_smul_det_mul_eq_one hA, toralEndoMap_one,
      AddMonoidHom.id_apply]
  right_inv x := by
    change ((toralEndoMap A).comp (toralEndoMap (A.det • A.adjugate))) x = x
    rw [← toralEndoMap_mul, mul_adjugate_smul_det_eq_one hA, toralEndoMap_one,
      AddMonoidHom.id_apply]
  map_add' := map_add (toralEndoMap A)
  continuous_toFun := continuous_toralEndoMap A
  continuous_invFun := continuous_toralEndoMap (A.det • A.adjugate)

/-- Forward evaluation of `toralAutoEquiv`. -/
@[simp]
lemma toralAutoEquiv_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (x : UnitAddTorus (Fin d)) :
    toralAutoEquiv hA x = toralEndoMap A x :=
  rfl

/-- Inverse evaluation of `toralAutoEquiv`. -/
@[simp]
lemma toralAutoEquiv_symm_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (x : UnitAddTorus (Fin d)) :
    (toralAutoEquiv hA).symm x = toralEndoMap (A.det • A.adjugate) x :=
  rfl

/-- Arnold's cat map on `UnitAddTorus (Fin 2)`, induced by `TauCeti.catMap = !![2, 1; 1, 1]`. -/
@[expose]
def catMapTorus : UnitAddTorus (Fin 2) ≃ₜ+ UnitAddTorus (Fin 2) :=
  toralAutoEquiv (A := TauCeti.catMap) (by rw [TauCeti.det_catMap, abs_one])

/-- Definitional formula for `catMapTorus`. -/
lemma catMapTorus_def :
    catMapTorus = toralAutoEquiv (A := TauCeti.catMap) (by rw [TauCeti.det_catMap, abs_one]) :=
  rfl

/-- Forward evaluation of `catMapTorus`. -/
@[simp]
lemma catMapTorus_apply (x : UnitAddTorus (Fin 2)) :
    catMapTorus x = toralEndoMap TauCeti.catMap x :=
  rfl

/-- Iterates of `catMapTorus` correspond to matrix powers `TauCeti.catMap ^ n`. -/
theorem catMapTorus_iterate (n : ℕ) :
    (catMapTorus : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2))^[n] =
      toralEndoMap (TauCeti.catMap ^ n) := by
  have hfn : (catMapTorus : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) =
      toralEndoMap TauCeti.catMap :=
    funext catMapTorus_apply
  rw [hfn, toralEndoMap_pow]

/-- Pointwise evaluation of iterates of `catMapTorus`. -/
theorem catMapTorus_iterate_apply (n : ℕ) (x : UnitAddTorus (Fin 2)) :
    catMapTorus^[n] x = toralEndoMap (TauCeti.catMap ^ n) x :=
  congrFun (catMapTorus_iterate n) x

private lemma isProbabilityMeasure_volume_unitAddTorus (d : Type*) [Fintype d] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  infer_instance

private lemma isAddHaarMeasure_volume_unitAddTorus (d : Type*) [Fintype d] :
    (volume : Measure (UnitAddTorus d)).IsAddHaarMeasure := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) :=
    isProbabilityMeasure_volume_unitAddTorus d
  have hleft : (volume : Measure (UnitAddTorus d)).IsAddLeftInvariant := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    infer_instance
  have hopen : (volume : Measure (UnitAddTorus d)).IsOpenPosMeasure := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    infer_instance
  exact ⟨⟩

/-- Every `GL(d, ℤ)` toral automorphism preserves the normalized Haar probability measure
`volume` on `UnitAddTorus (Fin d)`, proved via Haar uniqueness on compact topological groups. -/
theorem measurePreserving_toralAutoEquiv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) :
    MeasurePreserving (toralAutoEquiv hA)
      (volume : Measure (UnitAddTorus (Fin d))) volume := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
    isProbabilityMeasure_volume_unitAddTorus (Fin d)
  have : (volume : Measure (UnitAddTorus (Fin d))).IsAddHaarMeasure :=
    isAddHaarMeasure_volume_unitAddTorus (Fin d)
  exact (toralEndoMap A).measurePreserving (continuous_toralEndoMap A)
    (toralAutoEquiv hA).surjective rfl

end ToralEndomorphisms

/-! ### 2. Dual Fourier action, infinite nonzero `SL(2, ℤ)` orbits, and strong mixing -/

section Mixing

private lemma fourier_apply_sum {ι : Type*} (n : ℤ) (s : Finset ι) (f : ι → UnitAddCircle) :
    fourier n (∑ i ∈ s, f i) = ∏ i ∈ s, fourier n (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
    simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

private lemma fourier_sum_index {ι : Type*} (s : Finset ι) (c : ι → ℤ) (x : UnitAddCircle) :
    fourier (∑ i ∈ s, c i) x = ∏ i ∈ s, fourier (c i) x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, fourier_add, ih]

private lemma fourier_zsmul (m c : ℤ) (x : UnitAddCircle) :
    fourier m (c • x) = fourier (m * c) x := by
  simp only [fourier_apply, mul_zsmul]

/-- Dual character action of `toralEndoMap A` on multivariate Fourier monomials:
`mFourier k (toralEndoMap A x) = mFourier (Aᵀ *ᵥ k) x`. -/
theorem mFourier_comp_toralEndoMap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (k : Fin d → ℤ)
    (x : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier k (toralEndoMap A x) = UnitAddTorus.mFourier (Aᵀ *ᵥ k) x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, toralEndoMap_apply]
  calc
    ∏ i : Fin d, fourier (k i) (∑ j : Fin d, A i j • x j)
        = ∏ i : Fin d, ∏ j : Fin d, fourier (k i * A i j) (x j) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [fourier_apply_sum]
      refine Finset.prod_congr rfl fun j _ ↦ fourier_zsmul (k i) (A i j) (x j)
    _ = ∏ j : Fin d, ∏ i : Fin d, fourier (A i j * k i) (x j) := by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_comm]
    _ = ∏ j : Fin d, fourier ((Aᵀ *ᵥ k) j) (x j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← fourier_sum_index]
      rfl

/-- Symmetry of Arnold's cat matrix `TauCeti.catMap`. -/
theorem catMap_transpose : TauCeti.catMapᵀ = TauCeti.catMap := by
  rw [TauCeti.catMap_def]
  decide

/-- Iterated dual character action of `catMapTorus`:
`mFourier k (catMapTorus^[n] x) = mFourier (TauCeti.catMap ^ n *ᵥ k) x`. -/
theorem mFourier_comp_catMapTorus_iterate (k : Fin 2 → ℤ) (n : ℕ)
    (x : UnitAddTorus (Fin 2)) :
    UnitAddTorus.mFourier k (catMapTorus^[n] x) =
      UnitAddTorus.mFourier (TauCeti.catMap ^ n *ᵥ k) x := by
  rw [catMapTorus_iterate_apply, mFourier_comp_toralEndoMap, Matrix.transpose_pow,
    catMap_transpose]

private lemma catMap_inv_mul_catMap :
    (TauCeti.catMap.det • TauCeti.catMap.adjugate) * TauCeti.catMap = 1 :=
  adjugate_smul_det_mul_eq_one (by simp [TauCeti.det_catMap])

private lemma catMap_inv_pow_mul_pow (m : ℕ) :
    ((TauCeti.catMap.det • TauCeti.catMap.adjugate) ^ m) * (TauCeti.catMap ^ m) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ', Matrix.mul_assoc,
      ← Matrix.mul_assoc (TauCeti.catMap.det • TauCeti.catMap.adjugate),
      catMap_inv_mul_catMap, Matrix.one_mul, ih]

/-- For every nonzero dual frequency `k : Fin 2 → ℤ`, the forward `SL(2, ℤ)` orbit
`n ↦ TauCeti.catMap ^ n *ᵥ k` is injective. -/
theorem catMap_dualOrbit_injective {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    Function.Injective (fun n : ℕ ↦ TauCeti.catMap ^ n *ᵥ k) := by
  intro m n hmn
  wlog hle : m ≤ n
  · exact (this hk hmn.symm (le_of_not_ge hle)).symm
  by_contra hne
  have hpos : n - m ≠ 0 := by omega
  have hmul : TauCeti.catMap ^ m *ᵥ (TauCeti.catMap ^ (n - m) *ᵥ k) = TauCeti.catMap ^ m *ᵥ k := by
    dsimp only at hmn; rw [Matrix.mulVec_mulVec, ← pow_add, show m + (n - m) = n by omega, hmn]
  have hfix : TauCeti.catMap ^ (n - m) *ᵥ k = k := calc
    TauCeti.catMap ^ (n - m) *ᵥ k
        = ((TauCeti.catMap.det • TauCeti.catMap.adjugate) ^ m * TauCeti.catMap ^ m) *ᵥ
            (TauCeti.catMap ^ (n - m) *ᵥ k) := by rw [catMap_inv_pow_mul_pow, Matrix.one_mulVec]
    _ = ((TauCeti.catMap.det • TauCeti.catMap.adjugate) ^ m) *ᵥ (TauCeti.catMap ^ m *ᵥ k) := by
          rw [← Matrix.mulVec_mulVec, hmul]
    _ = k := by rw [Matrix.mulVec_mulVec, catMap_inv_pow_mul_pow, Matrix.one_mulVec]
  have hker : (1 - TauCeti.catMap ^ (n - m)) *ᵥ k = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]
  exact (TauCeti.det_one_sub_catMap_pow_neg hpos).ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨k, hk,
    hker⟩)

/-- For every nonzero dual frequency `k : Fin 2 → ℤ`, the forward orbit
`{TauCeti.catMap ^ n *ᵥ k | n : ℕ}` is infinite. -/
theorem catMap_dualOrbit_infinite {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    (Set.range fun n : ℕ ↦ TauCeti.catMap ^ n *ᵥ k).Infinite :=
  Set.infinite_range_of_injective (catMap_dualOrbit_injective hk)

/-- Every nonzero dual orbit eventually avoids any prescribed frequency `l : Fin 2 → ℤ`. -/
theorem catMap_dualOrbit_eventually_ne {k : Fin 2 → ℤ} (hk : k ≠ 0) (l : Fin 2 → ℤ) :
    ∀ᶠ n : ℕ in atTop, TauCeti.catMap ^ n *ᵥ k ≠ l := by
  by_cases h : ∃ n₀ : ℕ, TauCeti.catMap ^ n₀ *ᵥ k = l
  · obtain ⟨n₀, hn₀⟩ := h
    refine eventually_atTop.mpr ⟨n₀ + 1, fun n hn hnl ↦ ?_⟩
    have heq := catMap_dualOrbit_injective hk (hnl.trans hn₀.symm); omega
  · exact Eventually.of_forall fun n hnl ↦ h ⟨n, hnl⟩

private lemma inner_mFourierLp_catMap {μπ : Measure (UnitAddTorus (Fin 2))}
    [IsProbabilityMeasure μπ]
    (hμπ : μπ = (volume : Measure (UnitAddTorus (Fin 2))))
    (hT : MeasurePreserving catMapTorus μπ μπ)
    (k l : Fin 2 → ℤ) (n : ℕ) :
    ⟪(Lp.compMeasurePreserving catMapTorus hT)^[n]
        (ContinuousMap.toLp (E := ℂ) 2 μπ ℂ (UnitAddTorus.mFourier k)),
      ContinuousMap.toLp (E := ℂ) 2 μπ ℂ (UnitAddTorus.mFourier l)⟫_ℂ =
      if TauCeti.catMap ^ n *ᵥ k = l then (1 : ℂ) else 0 := by
  let uk := ContinuousMap.toLp (E := ℂ) 2 μπ ℂ (UnitAddTorus.mFourier k)
  let ul := ContinuousMap.toLp (E := ℂ) 2 μπ ℂ (UnitAddTorus.mFourier l)
  rw [Lp.compMeasurePreserving_iterate hT n, L2.inner_def]
  have hcomp_ae : ⇑(Lp.compMeasurePreserving (catMapTorus^[n]) (hT.iterate n) uk) =ᵐ[μπ]
      fun x ↦ UnitAddTorus.mFourier (TauCeti.catMap ^ n *ᵥ k) x := by
    have hcoe : (uk : UnitAddTorus (Fin 2) → ℂ) =ᵐ[μπ] UnitAddTorus.mFourier k :=
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) μπ (UnitAddTorus.mFourier k)
    filter_upwards [Lp.coeFn_compMeasurePreserving uk (hT.iterate n),
      (hT.iterate n).quasiMeasurePreserving.ae_eq_comp hcoe] with x h1 h2
    rw [h1, h2, Function.comp_apply, mFourier_comp_catMapTorus_iterate]
  have hprod_ae :
      (fun x ↦ ⟪(Lp.compMeasurePreserving (catMapTorus^[n]) (hT.iterate n) uk) x, ul x⟫_ℂ) =ᵐ[μπ]
        fun x ↦ UnitAddTorus.mFourier (l - TauCeti.catMap ^ n *ᵥ k) x := by
    have hcoe : (ul : UnitAddTorus (Fin 2) → ℂ) =ᵐ[μπ] UnitAddTorus.mFourier l :=
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) μπ (UnitAddTorus.mFourier l)
    filter_upwards [hcomp_ae, hcoe] with x h1 h2
    rw [RCLike.inner_apply, h1, h2, sub_eq_add_neg, UnitAddTorus.mFourier_add,
      UnitAddTorus.mFourier_neg, mul_comm]
  rw [integral_congr_ae hprod_ae, hμπ, TauCeti.UnitAddTorus.integral_mFourier]
  by_cases hkl : TauCeti.catMap ^ n *ᵥ k = l
  · rw [hkl, sub_self]; simp
  · have hsub : l - TauCeti.catMap ^ n *ᵥ k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkl)
    simp [hkl, hsub]

private lemma tendsto_inner_mFourierLp_catMap {μπ : Measure (UnitAddTorus (Fin 2))}
    [IsProbabilityMeasure μπ]
    (hμπ : μπ = (volume : Measure (UnitAddTorus (Fin 2))))
    (hT : MeasurePreserving catMapTorus μπ μπ)
    (k l : Fin 2 → ℤ) :
    Tendsto (fun n : ℕ ↦
        ⟪(Lp.compMeasurePreserving catMapTorus hT)^[n]
            (ContinuousMap.toLp (E := ℂ) 2 μπ ℂ (UnitAddTorus.mFourier k)),
          ContinuousMap.toLp (E := ℂ) 2 μπ ℂ (UnitAddTorus.mFourier l)⟫_ℂ)
      atTop (𝓝
        (conj (∫ x, (ContinuousMap.toLp (E := ℂ) 2 μπ ℂ (UnitAddTorus.mFourier k)) x ∂μπ) *
          ∫ x, (ContinuousMap.toLp (E := ℂ) 2 μπ ℂ (UnitAddTorus.mFourier l)) x ∂μπ)) := by
  have hint_k : ∫ x, (ContinuousMap.toLp (E := ℂ) 2 μπ ℂ (UnitAddTorus.mFourier k)) x ∂μπ =
      if k = 0 then (1 : ℂ) else 0 := by
    rw [integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℂ) μπ (UnitAddTorus.mFourier k)), hμπ,
      TauCeti.UnitAddTorus.integral_mFourier]
  have hint_l : ∫ x, (ContinuousMap.toLp (E := ℂ) 2 μπ ℂ (UnitAddTorus.mFourier l)) x ∂μπ =
      if l = 0 then (1 : ℂ) else 0 := by
    rw [integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℂ) μπ (UnitAddTorus.mFourier l)), hμπ,
      TauCeti.UnitAddTorus.integral_mFourier]
  simp_rw [inner_mFourierLp_catMap hμπ hT k l, hint_k, hint_l]
  by_cases hk : k = 0
  · subst hk
    simp only [Matrix.mulVec_zero, ite_true, map_one, one_mul]
    have hconst : (if (0 : Fin 2 → ℤ) = l then (1 : ℂ) else 0) =
        if l = 0 then (1 : ℂ) else 0 := by
      by_cases hl : l = 0
      · subst hl; simp
      · simp [hl, Ne.symm hl]
    rw [hconst]
    exact tendsto_const_nhds
  · simp only [hk, ite_false, map_zero, zero_mul]
    have hev : (fun n : ℕ ↦ if TauCeti.catMap ^ n *ᵥ k = l then (1 : ℂ) else 0) =ᶠ[atTop]
        fun _ ↦ 0 :=
      (catMap_dualOrbit_eventually_ne hk l).mono fun _ hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn
    exact tendsto_const_nhds.congr' hev.symm

private lemma norm_integral_Lp_complex_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (w : Lp ℂ 2 μ) :
    ‖∫ x, w x ∂μ‖ ≤ ‖w‖ := by
  have heq : ∫ x, w x ∂μ =
      ⟪indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ), w⟫_ℂ := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ Set.univ) w,
      Measure.restrict_univ]
  rw [heq]
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
  rw [MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp [probReal_univ]

private lemma compMeasurePreserving_smul {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : Measure X} (hT : MeasurePreserving T μ μ) (c : ℂ) (w : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving T hT (c • w) = c • Lp.compMeasurePreserving T hT w := by
  rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_compMeasurePreserving (c • w) hT,
    hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c w),
    Lp.coeFn_smul c (Lp.compMeasurePreserving T hT w),
    Lp.coeFn_compMeasurePreserving w hT] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, hx3]
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hx4 ⊢
  rw [hx4]

private lemma tendsto_inner_of_dense_span {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    {S : Set (Lp ℂ 2 μ)} (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hbase : ∀ u ∈ S, ∀ v ∈ S,
      Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_ℂ)
        atTop (𝓝 (conj (∫ x, u x ∂μ) * ∫ x, v x ∂μ)))
    (u v : Lp ℂ 2 μ) :
    Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_ℂ)
      atTop (𝓝 (conj (∫ x, u x ∂μ) * ∫ x, v x ∂μ)) := by
  have int_add (w₁ w₂ : Lp ℂ 2 μ) : ∫ x, (w₁ + w₂) x ∂μ = (∫ x, w₁ x ∂μ) + ∫ x, w₂ x ∂μ :=
    (integral_congr_ae (Lp.coeFn_add w₁ w₂)).trans
      (integral_add ((Lp.memLp w₁).integrable one_le_two) ((Lp.memLp w₂).integrable one_le_two))
  have int_smul (c : ℂ) (w : Lp ℂ 2 μ) : ∫ x, (c • w) x ∂μ = c * ∫ x, w x ∂μ := by
    rw [integral_congr_ae (Lp.coeFn_smul c w)]
    simpa only [Pi.smul_apply, smul_eq_mul] using integral_const_mul c (fun x ↦ w x)
  have int_zero : ∫ x, (0 : Lp ℂ 2 μ) x ∂μ = 0 := by
    rw [integral_congr_ae (Lp.coeFn_zero ℂ 2 μ), Pi.zero_def, integral_zero]
  have hspan_base : ∀ u ∈ Submodule.span ℂ S, ∀ v ∈ Submodule.span ℂ S,
      Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_ℂ)
        atTop (𝓝 (conj (∫ x, u x ∂μ) * ∫ x, v x ∂μ)) := by
    intro u₀ hu₀ v₀ hv₀
    induction hu₀ using Submodule.span_induction generalizing v₀ with
    | mem x hx =>
      induction hv₀ using Submodule.span_induction with
      | mem y hy => exact hbase x hx y hy
      | zero => simp only [inner_zero_right, int_zero, mul_zero]; exact tendsto_const_nhds
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        simp only [inner_add_right, int_add, mul_add]; exact ih₁.add ih₂
      | smul c y _ ih =>
        simp only [inner_smul_right, int_smul]; simpa [mul_left_comm] using ih.const_mul c
    | zero =>
      simp only [int_zero, map_zero, zero_mul]
      have h0 (n : ℕ) : ⟪(Lp.compMeasurePreserving T hT)^[n] (0 : Lp ℂ 2 μ), v₀⟫_ℂ = 0 := by
        rw [Lp.compMeasurePreserving_iterate hT n]; simp
      simp_rw [h0]; exact tendsto_const_nhds
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      have hterm (n : ℕ) : ⟪(Lp.compMeasurePreserving T hT)^[n] (x₁ + x₂), v₀⟫_ℂ =
          ⟪(Lp.compMeasurePreserving T hT)^[n] x₁, v₀⟫_ℂ +
            ⟪(Lp.compMeasurePreserving T hT)^[n] x₂, v₀⟫_ℂ := by
        rw [Lp.compMeasurePreserving_iterate hT n, map_add, inner_add_left]
      simp_rw [hterm, int_add, map_add, add_mul]; exact (ih₁ v₀ hv₀).add (ih₂ v₀ hv₀)
    | smul c x _ ih =>
      have hterm (n : ℕ) : ⟪(Lp.compMeasurePreserving T hT)^[n] (c • x), v₀⟫_ℂ =
          conj c * ⟪(Lp.compMeasurePreserving T hT)^[n] x, v₀⟫_ℂ := by
        rw [Lp.compMeasurePreserving_iterate hT n, compMeasurePreserving_smul, inner_smul_left]
      simp_rw [hterm, int_smul, map_mul, mul_assoc]; exact (ih v₀ hv₀).const_mul (conj c)
  have hdense : Dense (Submodule.span ℂ S : Set (Lp ℂ 2 μ)) := by
    rw [dense_iff_closure_eq]; exact congrArg SetLike.coe hS
  rw [Metric.tendsto_atTop]; intro ε hε
  let M : ℝ := 2 * (‖u‖ + ‖v‖ + 1)
  have hM : 0 < M := by positivity
  obtain ⟨u', hu'_mem, hu'_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense.closure_eq ▸ Set.mem_univ u) ((ε / 3) / M) (by positivity)
  obtain ⟨v', hv'_mem, hv'_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense.closure_eq ▸ Set.mem_univ v) ((ε / 3) / (2 * (‖u'‖ + 1)))
      (by positivity)
  rw [dist_eq_norm] at hu'_dist hv'_dist
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hspan_base u' hu'_mem v' hv'_mem) (ε / 3) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
  let a := ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_ℂ
  let b := ⟪(Lp.compMeasurePreserving T hT)^[n] u', v'⟫_ℂ
  let Lu := conj (∫ x, u x ∂μ) * ∫ x, v x ∂μ
  let Lu' := conj (∫ x, u' x ∂μ) * ∫ x, v' x ∂μ
  have hab : ‖a - b‖ ≤ ‖u - u'‖ * ‖v‖ + ‖u'‖ * ‖v - v'‖ := by
    have hsplit : a - b = ⟪(Lp.compMeasurePreserving T hT)^[n] (u - u'), v⟫_ℂ +
        ⟪(Lp.compMeasurePreserving T hT)^[n] u', v - v'⟫_ℂ := by
      dsimp [a, b]; rw [Lp.compMeasurePreserving_iterate hT n, map_sub, inner_sub_left,
        inner_sub_right]; ring
    have h1 : ‖(Lp.compMeasurePreserving T hT)^[n] (u - u')‖ = ‖u - u'‖ := by
      rw [Lp.compMeasurePreserving_iterate hT n, Lp.norm_compMeasurePreserving]
    have h2 : ‖(Lp.compMeasurePreserving T hT)^[n] u'‖ = ‖u'‖ := by
      rw [Lp.compMeasurePreserving_iterate hT n, Lp.norm_compMeasurePreserving]
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans_eq (by rw [h1]))
      ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans_eq (by rw [h2])))
  have hL : ‖Lu - Lu'‖ ≤ ‖u - u'‖ * ‖v‖ + ‖u'‖ * ‖v - v'‖ := by
    have hsub (w₁ w₂ : Lp ℂ 2 μ) : (∫ x, w₁ x ∂μ) - ∫ x, w₂ x ∂μ = ∫ x, (w₁ - w₂) x ∂μ := by
      rw [integral_congr_ae (Lp.coeFn_sub w₁ w₂)]
      exact (integral_sub ((Lp.memLp w₁).integrable one_le_two)
        ((Lp.memLp w₂).integrable one_le_two)).symm
    have hsplit : Lu - Lu' = conj ((∫ x, u x ∂μ) - ∫ x, u' x ∂μ) * ∫ x, v x ∂μ +
        conj (∫ x, u' x ∂μ) * ((∫ x, v x ∂μ) - ∫ x, v' x ∂μ) := by
      dsimp [Lu, Lu']; rw [map_sub]; ring
    rw [hsplit, hsub u u', hsub v v']
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (norm_integral_Lp_complex_le μ (u - u'))
        (norm_integral_Lp_complex_le μ v) (norm_nonneg _) (norm_nonneg _)
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (norm_integral_Lp_complex_le μ u')
        (norm_integral_Lp_complex_le μ (v - v')) (norm_nonneg _) (norm_nonneg _)
  have hbLu' : ‖b - Lu'‖ < ε / 3 := by simpa only [dist_eq_norm] using hN n hn
  have h1 : ‖u - u'‖ * ‖v‖ < ε / 6 := by
    have heq : ((ε / 3) / M) * (M / 2) = ε / 6 := by field_simp [hM.ne']; norm_num
    have hvM : ‖v‖ ≤ M / 2 := by dsimp [M]; linarith [norm_nonneg u]
    nlinarith [norm_nonneg (u - u'), mul_le_mul_of_nonneg_left hvM (norm_nonneg (u - u')),
      mul_lt_mul_of_pos_right hu'_dist (by positivity : 0 < M / 2)]
  have h2 : ‖u'‖ * ‖v - v'‖ < ε / 6 := by
    have hKpos : 0 < 2 * (‖u'‖ + 1) := by positivity
    have heq : (‖u'‖ + 1) * ((ε / 3) / (2 * (‖u'‖ + 1))) = ε / 6 := by
      field_simp [hKpos.ne']; norm_num
    nlinarith [norm_nonneg (v - v'), mul_le_mul_of_nonneg_right (by linarith : ‖u'‖ ≤ ‖u'‖ + 1)
      (norm_nonneg (v - v')), mul_lt_mul_of_pos_left hv'_dist (by positivity : 0 < ‖u'‖ + 1)]
  have htri1 : ‖a - Lu‖ ≤ ‖a - b‖ + ‖b - Lu'‖ + ‖Lu - Lu'‖ := by
    calc ‖a - Lu‖ = ‖(a - b) + (b - Lu') - (Lu - Lu')‖ := by congr 1; ring
      _ ≤ ‖(a - b) + (b - Lu')‖ + ‖Lu - Lu'‖ := norm_sub_le _ _
      _ ≤ ‖a - b‖ + ‖b - Lu'‖ + ‖Lu - Lu'‖ := by gcongr; exact norm_add_le _ _
  linarith

/-- **Arnold's cat map preserves normalized Haar measure and is strongly mixing** on
`UnitAddTorus (Fin 2)`. -/
theorem catMap_preserves_haar_isMixing :
    MeasurePreserving catMapTorus (volume : Measure (UnitAddTorus (Fin 2))) volume ∧
      MeasureTheory.IsStronglyMixing catMapTorus (volume : Measure (UnitAddTorus (Fin 2))) := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) :=
    isProbabilityMeasure_volume_unitAddTorus (Fin 2)
  have hmp : MeasurePreserving catMapTorus (volume : Measure (UnitAddTorus (Fin 2))) volume :=
    measurePreserving_toralAutoEquiv (A := TauCeti.catMap) (by rw [TauCeti.det_catMap, abs_one])
  refine ⟨hmp, ?_⟩
  rw [hmp.isStronglyMixing_prob_iff_tendsto_inner_compMeasurePreserving]
  intro u v
  let μπ : Measure (UnitAddTorus (Fin 2)) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  have hμπ : μπ = (volume : Measure (UnitAddTorus (Fin 2))) :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle.symm
  have : IsProbabilityMeasure μπ := hμπ ▸ this
  have hTπ : MeasurePreserving catMapTorus μπ μπ := hμπ ▸ hmp
  have hspan :
      (Submodule.span ℂ
        (Set.range (UnitAddTorus.mFourierLp (d := Fin 2) 2))).topologicalClosure = ⊤ :=
    UnitAddTorus.span_mFourierLp_closure_eq_top (by norm_num)
  have hU_mem : MemLp (fun x ↦ (u x : ℂ)) 2 μπ := by
    rw [hμπ]; exact Complex.ofRealCLM.comp_memLp u
  have hV_mem : MemLp (fun x ↦ (v x : ℂ)) 2 μπ := by
    rw [hμπ]; exact Complex.ofRealCLM.comp_memLp v
  let U : Lp ℂ 2 μπ := hU_mem.toLp (fun x ↦ (u x : ℂ))
  let V : Lp ℂ 2 μπ := hV_mem.toLp (fun x ↦ (v x : ℂ))
  have hlimC := tendsto_inner_of_dense_span hTπ hspan
    (by rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩; exact tendsto_inner_mFourierLp_catMap hμπ hTπ k l) U V
  have hre_inner (n : ℕ) :
      (⟪(Lp.compMeasurePreserving catMapTorus hTπ)^[n] U, V⟫_ℂ).re =
        ⟪(Lp.compMeasurePreserving catMapTorus hmp)^[n] u, v⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def, Lp.compMeasurePreserving_iterate hTπ n,
      Lp.compMeasurePreserving_iterate hmp n, ← Complex.reCLM_apply]
    have hcomm := Complex.reCLM.integral_comp_comm (L2.integrable_inner
      (Lp.compMeasurePreserving (catMapTorus^[n]) (hTπ.iterate n) U) V)
    rw [← hcomm]
    have hU_iter : ⇑(Lp.compMeasurePreserving (catMapTorus^[n]) (hTπ.iterate n) U) =ᵐ[μπ]
        fun x ↦ (u (catMapTorus^[n] x) : ℂ) :=
      (Lp.coeFn_compMeasurePreserving U (hTπ.iterate n)).trans
        ((hTπ.iterate n).quasiMeasurePreserving.ae_eq_comp hU_mem.coeFn_toLp)
    have hu_iter : ⇑(Lp.compMeasurePreserving (catMapTorus^[n]) (hmp.iterate n) u) =ᵐ[μπ]
        fun x ↦ u (catMapTorus^[n] x) :=
      Filter.EventuallyEq.filter_mono (Lp.coeFn_compMeasurePreserving u (hmp.iterate n))
        (le_of_eq (congrArg MeasureTheory.ae hμπ))
    have h_ae_eq :
        (fun x ↦ Complex.reCLM ⟪(Lp.compMeasurePreserving (catMapTorus^[n]) (hTπ.iterate n) U) x,
            V x⟫_ℂ) =ᵐ[μπ]
          fun x ↦ ⟪(Lp.compMeasurePreserving (catMapTorus^[n]) (hmp.iterate n) u) x, v x⟫_ℝ := by
      filter_upwards [hU_iter, hV_mem.coeFn_toLp, hu_iter] with x hUx hVx hux
      rw [Complex.reCLM_apply, RCLike.inner_apply, RCLike.inner_apply, hUx, hVx, hux]
      simp [conj_trivial]
    rw [integral_congr_ae h_ae_eq]
    exact congrArg (fun ν ↦ ∫ x, ⟪(Lp.compMeasurePreserving (catMapTorus^[n]) (hmp.iterate n) u) x,
      v x⟫_ℝ ∂ν) hμπ
  have hint_re (w : Lp ℝ 2 volume) (W : Lp ℂ 2 μπ)
      (hW : (W : UnitAddTorus (Fin 2) → ℂ) =ᵐ[μπ] fun x ↦ (w x : ℂ)) :
      (∫ x, W x ∂μπ).re = ∫ x, w x ∂volume ∧ (∫ x, W x ∂μπ).im = 0 := by
    refine ⟨?_, ?_⟩
    · have hcomm := Complex.reCLM.integral_comp_comm ((Lp.memLp W).integrable one_le_two)
      rw [← Complex.reCLM_apply, ← hcomm,
        integral_congr_ae (hW.mono fun _ hx ↦ by rw [Complex.reCLM_apply, hx, Complex.ofReal_re])]
      exact congrArg (fun ν ↦ ∫ x, w x ∂ν) hμπ
    · have hcomm := Complex.imCLM.integral_comp_comm ((Lp.memLp W).integrable one_le_two)
      rw [← Complex.imCLM_apply, ← hcomm,
        integral_congr_ae (hW.mono fun _ hx ↦ by rw [Complex.imCLM_apply, hx, Complex.ofReal_im]),
        integral_zero]
  obtain ⟨hint_U, hint_U_im⟩ := hint_re u U hU_mem.coeFn_toLp
  obtain ⟨hint_V, hint_V_im⟩ := hint_re v V hV_mem.coeFn_toLp
  have hlim_re := (Complex.continuous_re.tendsto _).comp hlimC
  have hlim_val : (conj (∫ x, U x ∂μπ) * ∫ x, V x ∂μπ).re =
      (∫ x, u x ∂volume) * ∫ x, v x ∂volume := by
    simp [Complex.mul_re, hint_U, hint_U_im, hint_V, hint_V_im]
  simpa only [Function.comp_def, hre_inner, hlim_val] using hlim_re

/-- Arnold's cat map is weakly mixing on `(UnitAddTorus (Fin 2), volume)`. -/
theorem catMap_isWeaklyMixing :
    MeasureTheory.IsWeaklyMixing catMapTorus (volume : Measure (UnitAddTorus (Fin 2))) :=
  catMap_preserves_haar_isMixing.2.isWeaklyMixing

/-- Arnold's cat map is ergodic on `(UnitAddTorus (Fin 2), volume)`. -/
theorem catMap_ergodic :
    Ergodic catMapTorus (volume : Measure (UnitAddTorus (Fin 2))) :=
  catMap_isWeaklyMixing.ergodic

end Mixing

/-! ### 3. Triviality of the abelian Kronecker eigenfunction factor -/

section KroneckerFactor

private lemma integral_comp_catMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hmp : MeasurePreserving catMapTorus (volume : Measure (UnitAddTorus (Fin 2))) volume)
    {φ : UnitAddTorus (Fin 2) → E} (hφ : AEStronglyMeasurable φ volume) :
    ∫ z, φ (catMapTorus z) ∂volume = ∫ z, φ z ∂volume := by
  have hφ_map : AEStronglyMeasurable φ (Measure.map catMapTorus volume) := by
    rw [hmp.map_eq]
    exact hφ
  have h := integral_map hmp.measurable.aemeasurable hφ_map
  rw [hmp.map_eq] at h
  exact h.symm

private lemma catMap_eigenvalue_norm_eq_one {h : UnitAddTorus (Fin 2) → ℂ}
    (hh2 : MemLp h 2 (volume : Measure (UnitAddTorus (Fin 2))))
    (hh_ne : ¬ (h =ᵐ[volume] 0)) {lam : ℂ}
    (hlam : (fun x ↦ h (catMapTorus x)) =ᵐ[volume] fun x ↦ lam * h x) :
    ‖lam‖ = 1 := by
  have hmp : MeasurePreserving catMapTorus (volume : Measure (UnitAddTorus (Fin 2))) volume :=
    catMap_preserves_haar_isMixing.1
  have hint : Integrable (fun z ↦ ‖h z‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hh2.aestronglyMeasurable).mp hh2
  have hnorm_int_ne : ∫ z, ‖h z‖ ^ 2 ∂volume ≠ 0 := fun h0 ↦
    hh_ne (((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp h0).mono
      fun _ hz ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  have hcomp : ∫ z, ‖h (catMapTorus z)‖ ^ 2 ∂volume = ∫ z, ‖h z‖ ^ 2 ∂volume :=
    integral_comp_catMap hmp hint.aestronglyMeasurable
  have hae : (fun z ↦ ‖h (catMapTorus z)‖ ^ 2) =ᵐ[volume] fun z ↦ ‖lam‖ ^ 2 * ‖h z‖ ^ 2 :=
    hlam.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz, norm_mul, mul_pow]
  have hshift_norm : ∫ z, ‖h z‖ ^ 2 ∂volume = ‖lam‖ ^ 2 * ∫ z, ‖h z‖ ^ 2 ∂volume :=
    hcomp.symm.trans ((integral_congr_ae hae).trans (integral_const_mul _ _))
  have hlam_sq : ‖lam‖ ^ 2 = 1 :=
    mul_right_cancel₀ hnorm_int_ne (hshift_norm.symm.trans (one_mul _).symm)
  rcases sq_eq_one_iff.mp hlam_sq with h1 | hneg
  · exact h1
  · linarith [norm_nonneg lam]

private lemma catMap_mFourierCoeff_shift {h : UnitAddTorus (Fin 2) → ℂ}
    (hh2 : MemLp h 2 (volume : Measure (UnitAddTorus (Fin 2)))) {lam : ℂ}
    (hlam : (fun x ↦ h (catMapTorus x)) =ᵐ[volume] fun x ↦ lam * h x)
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff h k = lam * UnitAddTorus.mFourierCoeff h (TauCeti.catMap *ᵥ k) := by
  have hmp : MeasurePreserving catMapTorus (volume : Measure (UnitAddTorus (Fin 2))) volume :=
    catMap_preserves_haar_isMixing.1
  have hmeas : AEStronglyMeasurable (fun z ↦ UnitAddTorus.mFourier (-k) z • h z) volume :=
    (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable.smul hh2.aestronglyMeasurable
  have hcomp := integral_comp_catMap hmp hmeas
  have hae :
      (fun z ↦ UnitAddTorus.mFourier (-k) (catMapTorus z) • h (catMapTorus z)) =ᵐ[volume]
        fun z ↦ lam * (UnitAddTorus.mFourier (-(TauCeti.catMap *ᵥ k)) z • h z) := by
    filter_upwards [hlam] with z hz
    have hfour : UnitAddTorus.mFourier (-k) (catMapTorus z) =
        UnitAddTorus.mFourier (-(TauCeti.catMap *ᵥ k)) z := by
      rw [catMapTorus_apply, mFourier_comp_toralEndoMap, catMap_transpose, Matrix.mulVec_neg]
    rw [hfour, hz, smul_eq_mul, smul_eq_mul]
    ring
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← hcomp, integral_congr_ae hae,
    integral_const_mul]

private lemma mFourierCoeff_toLp_eq {f : UnitAddTorus (Fin 2) → ℂ}
    {μπ : Measure (UnitAddTorus (Fin 2))}
    (hμπ : μπ = (volume : Measure (UnitAddTorus (Fin 2))))
    (hf : MemLp f 2 μπ) (j : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (hf.toLp f : UnitAddTorus (Fin 2) → ℂ) j =
      UnitAddTorus.mFourierCoeff f j := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have h_ae : (hf.toLp f : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] f :=
    Filter.EventuallyEq.filter_mono hf.coeFn_toLp (le_of_eq (congrArg MeasureTheory.ae hμπ.symm))
  exact integral_congr_ae (h_ae.mono fun _ hz ↦ by dsimp only; rw [hz])

private lemma ae_const_of_mFourierCoeff_vanish {h : UnitAddTorus (Fin 2) → ℂ}
    (hh2 : MemLp h 2 (volume : Measure (UnitAddTorus (Fin 2))))
    (hvanish : ∀ k : Fin 2 → ℤ, k ≠ 0 → UnitAddTorus.mFourierCoeff h k = 0) :
    h =ᵐ[volume] fun _ ↦ UnitAddTorus.mFourierCoeff h 0 := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) :=
    isProbabilityMeasure_volume_unitAddTorus (Fin 2)
  let μπ : Measure (UnitAddTorus (Fin 2)) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  have hμπ : μπ = (volume : Measure (UnitAddTorus (Fin 2))) :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle.symm
  let c₀ : ℂ := UnitAddTorus.mFourierCoeff h 0
  let g : UnitAddTorus (Fin 2) → ℂ := fun x ↦ h x - c₀
  have hg2 : MemLp g 2 μπ := (hμπ ▸ hh2).sub (memLp_const c₀)
  let gLp : Lp ℂ 2 μπ := hg2.toLp g
  have hg_coeff (j : Fin 2 → ℤ) :
      UnitAddTorus.mFourierCoeff (gLp : UnitAddTorus (Fin 2) → ℂ) j = 0 := by
    rw [mFourierCoeff_toLp_eq hμπ hg2 j, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have h1 : Integrable (fun z ↦ UnitAddTorus.mFourier (-j) z • h z) volume := by
      have hfour_mem : MemLp (fun z ↦ UnitAddTorus.mFourier (-j) z) 2 volume :=
        (memLp_top_of_bound (UnitAddTorus.mFourier (-j)).continuous.aestronglyMeasurable 1
          (Eventually.of_forall fun z ↦ by simp [UnitAddTorus.mFourier])).mono_exponent le_top
      exact (hfour_mem.integrable_mul hh2).congr (Eventually.of_forall fun _ ↦ by
        simp [smul_eq_mul])
    have h2 : Integrable (fun z ↦ c₀ * UnitAddTorus.mFourier (-j) z) volume :=
      ((UnitAddTorus.mFourier (-j)).continuous.const_mul c₀).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hae : (fun z ↦ UnitAddTorus.mFourier (-j) z • g z) =ᵐ[volume]
        fun z ↦ UnitAddTorus.mFourier (-j) z • h z - c₀ * UnitAddTorus.mFourier (-j) z :=
      Eventually.of_forall fun z ↦ by simp only [g, smul_eq_mul]; ring
    rw [integral_congr_ae hae, integral_sub h1 h2, integral_const_mul,
      ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.integral_mFourier]
    by_cases hj : j = 0
    · subst hj; simp [c₀]
    · simp [neg_ne_zero.mpr hj, hvanish j hj]
  have hg_parseval := UnitAddTorus.hasSum_sq_mFourierCoeff gLp
  simp only [hg_coeff, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hg_parseval
  have hg_sq_int : ∫ t : UnitAddTorus (Fin 2), ‖gLp t‖ ^ 2 ∂μπ = 0 :=
    (hasSum_zero.unique hg_parseval).symm
  have hgLp_int : Integrable (fun t : UnitAddTorus (Fin 2) ↦ ‖gLp t‖ ^ 2) μπ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp gLp).aestronglyMeasurable).mp (Lp.memLp gLp)
  have hgLp_zero : (gLp : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] 0 :=
    Filter.EventuallyEq.filter_mono
      (((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hgLp_int).mp hg_sq_int).mono
        fun _ hz ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
      (le_of_eq (congrArg MeasureTheory.ae hμπ.symm))
  have hg_ae : (gLp : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] g :=
    Filter.EventuallyEq.filter_mono hg2.coeFn_toLp (le_of_eq (congrArg MeasureTheory.ae hμπ.symm))
  filter_upwards [hgLp_zero, hg_ae] with z hz1 hz2
  exact sub_eq_zero.mp (hz2.symm.trans hz1)

/-- Every square-integrable `L²` Koopman eigenfunction of `catMapTorus` is almost everywhere
constant and equal to its zeroth Fourier coefficient, proved via Parseval's identity and
injectivity of nonzero dual orbits. -/
theorem catMap_eigenfunction_ae_const {h : UnitAddTorus (Fin 2) → ℂ}
    (hh2 : MemLp h 2 (volume : Measure (UnitAddTorus (Fin 2))))
    (heig : ∃ lam : ℂ, (fun x ↦ h (catMapTorus x)) =ᵐ[volume] fun x ↦ lam * h x) :
    h =ᵐ[volume] fun _ ↦ UnitAddTorus.mFourierCoeff h 0 := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) :=
    isProbabilityMeasure_volume_unitAddTorus (Fin 2)
  obtain ⟨lam, hlam⟩ := heig
  by_cases hh0 : h =ᵐ[volume] 0
  · have hm0 : UnitAddTorus.mFourierCoeff h 0 = 0 := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      have hae : (fun z ↦ UnitAddTorus.mFourier (-0) z • h z) =ᵐ[volume] fun _ ↦ (0 : ℂ) :=
        hh0.mono fun z hz ↦ by dsimp only; rw [hz, Pi.zero_apply, smul_zero]
      rw [integral_congr_ae hae, integral_zero]
    filter_upwards [hh0] with z hz; simp [hz, hm0]
  · have hlam_norm := catMap_eigenvalue_norm_eq_one hh2 hh0 hlam
    have hcoeff_pow_norm (k : Fin 2 → ℤ) (n : ℕ) :
        ‖UnitAddTorus.mFourierCoeff h (TauCeti.catMap ^ n *ᵥ k)‖ =
          ‖UnitAddTorus.mFourierCoeff h k‖ := by
      induction n generalizing k with
      | zero => simp
      | succ n ih =>
        have heq := catMap_mFourierCoeff_shift hh2 hlam (TauCeti.catMap ^ n *ᵥ k)
        have hnorm : ‖UnitAddTorus.mFourierCoeff h (TauCeti.catMap ^ n *ᵥ k)‖ =
            ‖UnitAddTorus.mFourierCoeff h (TauCeti.catMap *ᵥ (TauCeti.catMap ^ n *ᵥ k))‖ := by
          rw [heq, norm_mul, hlam_norm, one_mul]
        rw [pow_succ', ← Matrix.mulVec_mulVec, ← hnorm, ih k]
    let μπ : Measure (UnitAddTorus (Fin 2)) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
    have hμπ : μπ = (volume : Measure (UnitAddTorus (Fin 2))) :=
      TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle.symm
    let hLp : Lp ℂ 2 μπ := (hμπ ▸ hh2).toLp h
    have hcoeff_lp (j : Fin 2 → ℤ) :
        UnitAddTorus.mFourierCoeff (hLp : UnitAddTorus (Fin 2) → ℂ) j =
          UnitAddTorus.mFourierCoeff h j := mFourierCoeff_toLp_eq hμπ (hμπ ▸ hh2) j
    have hsum_sq : Summable (fun j : Fin 2 → ℤ ↦ ‖UnitAddTorus.mFourierCoeff h j‖ ^ 2) := by
      simpa only [hcoeff_lp] using (UnitAddTorus.hasSum_sq_mFourierCoeff hLp).summable
    have hvanish : ∀ k : Fin 2 → ℤ, k ≠ 0 → UnitAddTorus.mFourierCoeff h k = 0 := fun k hk ↦ by
      have hcomp_sum :
          Summable (fun n : ℕ ↦ ‖UnitAddTorus.mFourierCoeff h (TauCeti.catMap ^ n *ᵥ k)‖ ^ 2) :=
        hsum_sq.comp_injective (catMap_dualOrbit_injective hk)
      have hconst_sum : Summable (fun _ : ℕ ↦ ‖UnitAddTorus.mFourierCoeff h k‖ ^ 2) := by
        simpa only [hcoeff_pow_norm] using hcomp_sum
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        (tendsto_nhds_unique tendsto_const_nhds hconst_sum.tendsto_atTop_zero))
    exact ae_const_of_mFourierCoeff_vanish hh2 hvanish

/-- The discrete `ℤ`-action on `UnitAddTorus (Fin 2)` induced by iterating `catMapTorus`. -/
@[instance_reducible]
scoped instance catMapAddAction : AddAction ℤ (UnitAddTorus (Fin 2)) :=
  (catMapTorus.toHomeomorph).flow.toAddAction

/-- Evaluating `1 +ᵥ x` under `catMapAddAction` applies `catMapTorus`. -/
@[simp]
lemma catMapAddAction_one_vadd (x : UnitAddTorus (Fin 2)) :
    (1 : ℤ) +ᵥ x = catMapTorus x := by
  change (catMapTorus.toHomeomorph ^ (1 : ℤ)) x = catMapTorus x
  rw [zpow_one]
  rfl

/-- Evaluating `(n : ℤ) +ᵥ x` under `catMapAddAction` for `n : ℕ` gives `catMapTorus^[n] x`. -/
@[simp]
lemma catMapAddAction_natCast_vadd (n : ℕ) (x : UnitAddTorus (Fin 2)) :
    (n : ℤ) +ᵥ x = catMapTorus^[n] x := by
  change (catMapTorus.toHomeomorph ^ (n : ℤ)) x = catMapTorus^[n] x
  rw [zpow_natCast]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Homeomorph.mul_apply, ih, Function.iterate_succ', Function.comp_apply]
    rfl

private lemma fourier_one_add (x y : UnitAddCircle) :
    fourier 1 (x + y) = fourier 1 x * fourier 1 y := by
  simp only [fourier_apply, one_zsmul, AddCircle.toCircle_add, Circle.coe_mul]

private lemma fourier_one_norm (x : UnitAddCircle) : ‖fourier 1 x‖ = 1 := by
  simp only [fourier_apply, one_zsmul, Circle.norm_coe]

private lemma fourier_one_eq_one {x : UnitAddCircle} (hx : fourier 1 x = 1) : x = 0 := by
  simp only [fourier_apply, one_zsmul] at hx
  have hc : AddCircle.toCircle x = 1 := Subtype.ext hx
  exact AddCircle.injective_toCircle one_ne_zero (hc.trans AddCircle.toCircle_zero.symm)

private lemma subsingleton_bot_topologicalClosure {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] :
    Subsingleton ↥((⊥ : AddSubgroup G).topologicalClosure) := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
  have hcl : ((⊥ : AddSubgroup G).topologicalClosure : Set G) = {0} := by
    rw [AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_bot]
    exact isClosed_singleton.closure_eq
  have hx0 : x = 0 := Set.mem_singleton_iff.mp (hcl ▸ (SetLike.mem_coe.mpr hx))
  have hy0 : y = 0 := Set.mem_singleton_iff.mp (hcl ▸ (SetLike.mem_coe.mpr hy))
  exact hx0.trans hy0.symm

private lemma subsingleton_prob_measure_eq {Z : Type*} [MeasurableSpace Z] [Subsingleton Z]
    (μ₁ μ₂ : Measure Z) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] : μ₁ = μ₂ := by
  refine Measure.ext fun s _ ↦ ?_
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨z, hz⟩
  · simp
  · have hs : s = Set.univ := Set.eq_univ_of_forall fun w ↦ Subsingleton.elim w z ▸ hz
    rw [hs, measure_univ, measure_univ]

/-- **Triviality of the abelian Kronecker factor for Arnold's cat map.**
(a) The trivial homomorphism `0 : ℤ →+ MeasureTheory.CountableTorus` and constant map
`fun _ ↦ 0` satisfy `IsAbelianKroneckerMap` for `catMapAddAction` and `volume`.
(b) Conversely, every `IsAbelianKroneckerMap` for `catMapAddAction` and `volume` collapses to
`α = 0` and `Subsingleton (MeasureTheory.AbelianKroneckerGroup α)`. -/
theorem catMap_trivial_abelianKroneckerFactor :
    @MeasureTheory.IsAbelianKroneckerMap ℤ (UnitAddTorus (Fin 2)) _ _ catMapAddAction
        (volume : Measure (UnitAddTorus (Fin 2))) 0
        (fun _ ↦ (0 : MeasureTheory.AbelianKroneckerGroup
          (0 : ℤ →+ MeasureTheory.CountableTorus))) ∧
      ∀ (α : ℤ →+ MeasureTheory.CountableTorus)
        (κ : UnitAddTorus (Fin 2) → MeasureTheory.AbelianKroneckerGroup α),
        @MeasureTheory.IsAbelianKroneckerMap ℤ (UnitAddTorus (Fin 2)) _ _ catMapAddAction
            (volume : Measure (UnitAddTorus (Fin 2))) α κ →
          α = 0 ∧ Subsingleton (MeasureTheory.AbelianKroneckerGroup α) := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) :=
    isProbabilityMeasure_volume_unitAddTorus (Fin 2)
  have hsub0 : Subsingleton
      (MeasureTheory.AbelianKroneckerGroup (0 : ℤ →+ MeasureTheory.CountableTorus)) := by
    have hcl : MeasureTheory.abelianKroneckerSubgroup (0 : ℤ →+ MeasureTheory.CountableTorus) =
        (⊥ : AddSubgroup MeasureTheory.CountableTorus).topologicalClosure := by
      rw [MeasureTheory.abelianKroneckerSubgroup_def, AddMonoidHom.range_zero]
    change Subsingleton
      ↥(MeasureTheory.abelianKroneckerSubgroup (0 : ℤ →+ MeasureTheory.CountableTorus))
    rw [hcl]
    exact subsingleton_bot_topologicalClosure
  refine ⟨⟨measurable_const, ?_, fun _ ↦ Eventually.of_forall fun _ ↦ Subsingleton.elim _ _,
      fun h hh2 ⟨ψ, hψ⟩ ↦ ⟨fun _ ↦ UnitAddTorus.mFourierCoeff h 0, measurable_const,
        catMap_eigenfunction_ae_const hh2
          ⟨ψ 1, by simpa only [catMapAddAction_one_vadd] using hψ 1⟩⟩⟩, ?_⟩
  · have : IsProbabilityMeasure ((volume : Measure (UnitAddTorus (Fin 2))).map
        (fun _ ↦ (0 : MeasureTheory.AbelianKroneckerGroup
          (0 : ℤ →+ MeasureTheory.CountableTorus)))) :=
      ⟨by rw [Measure.map_apply measurable_const MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    exact subsingleton_prob_measure_eq _ _
  · intro α κ hκ
    have hα0 : α = 0 := by
      have h1 : α 1 = 0 := by
        ext i
        let χ : C(MeasureTheory.AbelianKroneckerGroup α, ℂ) :=
          { toFun := fun z ↦ fourier 1 ((z : MeasureTheory.CountableTorus) i)
            continuous_toFun :=
              (fourier 1).continuous.comp ((continuous_apply i).comp continuous_subtype_val) }
        have hχ_mul (z w : MeasureTheory.AbelianKroneckerGroup α) : χ (z + w) = χ z * χ w :=
          fourier_one_add ((z : MeasureTheory.CountableTorus) i)
            ((w : MeasureTheory.CountableTorus) i)
        have hχ_mem : MemLp (χ ∘ κ) 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
          hκ.memLp_comp_continuous χ
        have hχ_eig : (fun y ↦ (χ ∘ κ) (catMapTorus y)) =ᵐ[volume]
            fun y ↦ χ (MeasureTheory.abelianKroneckerHom α 1) * (χ ∘ κ) y := by
          simpa only [catMapAddAction_one_vadd] using hκ.ae_eigen_comp_continuous χ hχ_mul 1
        have hconst := catMap_eigenfunction_ae_const hχ_mem ⟨_, hχ_eig⟩
        have hconst_shift : (fun y ↦ (χ ∘ κ) (catMapTorus y)) =ᵐ[volume]
            fun _ ↦ UnitAddTorus.mFourierCoeff (χ ∘ κ) 0 :=
          catMap_preserves_haar_isMixing.1.quasiMeasurePreserving.ae_eq_comp hconst
        obtain ⟨y, hy1, hy2, hy3⟩ := (hconst.and (hconst_shift.and hχ_eig)).exists
        have hmul : χ (MeasureTheory.abelianKroneckerHom α 1) * (χ ∘ κ) y = (χ ∘ κ) y :=
          hy3.symm.trans (hy2.trans hy1.symm)
        have hne : (χ ∘ κ) y ≠ 0 := by
          intro h0
          have hn : ‖(χ ∘ κ) y‖ = 1 := fourier_one_norm _
          rw [h0, norm_zero] at hn
          exact zero_ne_one hn
        have hχ1 : χ (MeasureTheory.abelianKroneckerHom α 1) = 1 :=
          mul_right_cancel₀ hne (hmul.trans (one_mul _).symm)
        exact fourier_one_eq_one (by
          simpa only [χ, ContinuousMap.coe_mk, MeasureTheory.coe_abelianKroneckerHom] using hχ1)
      exact AddMonoidHom.ext_int (by simpa using h1)
    refine ⟨hα0, ?_⟩
    subst hα0
    exact hsub0

end KroneckerFactor

/-! ### 4. Exact Fibonacci and Lucas periodic-point counts `|det(A^n - I)|` -/

section PeriodicPoints

private lemma toralEndoMap_coe {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → ℝ) :
    toralEndoMap B (fun j ↦ (v j : UnitAddCircle)) =
      fun i ↦ (((B.map (Int.castRingHom ℝ)) *ᵥ v) i : UnitAddCircle) := by
  ext i
  rw [toralEndoMap_apply, Matrix.mulVec, dotProduct]
  have hcoe (k : ℤ) (r : ℝ) : k • (r : UnitAddCircle) = ((k : ℝ) * r : UnitAddCircle) := by
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  simp_rw [hcoe]
  have hsum : ∀ (s : Finset (Fin d)) (f : Fin d → ℝ),
      (∑ j ∈ s, (f j : UnitAddCircle)) = ((∑ j ∈ s, f j : ℝ) : UnitAddCircle) := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
      rfl
  rw [hsum]
  simp [Matrix.map_apply]

private lemma ker_toralEndoMap_equiv_quotient {d : ℕ} {B : Matrix (Fin d) (Fin d) ℤ}
    (hB : B.det ≠ 0) :
    Nonempty
      ((toralEndoMap B).ker ≃+
        (Fin d → ℤ) ⧸ (LinearMap.range B.mulVecLin).toAddSubgroup) := by
  let Bℝ : Matrix (Fin d) (Fin d) ℝ := B.map (Int.castRingHom ℝ)
  have hdet : IsUnit Bℝ.det := by
    have hmap : Bℝ.det = (B.det : ℝ) := by
      simpa [Bℝ] using (RingHom.map_det (Int.castRingHom ℝ) B).symm
    rw [hmap, isUnit_iff_ne_zero]; exact_mod_cast hB
  have hmul_inv : Bℝ * Bℝ⁻¹ = 1 := Matrix.mul_nonsing_inv Bℝ hdet
  have hinv_mul : Bℝ⁻¹ * Bℝ = 1 := Matrix.nonsing_inv_mul Bℝ hdet
  let lift : (Fin d → ℤ) → (Fin d → ℝ) := fun k j ↦ (k j : ℝ)
  have hlift_zero : lift 0 = 0 := funext fun _ ↦ Int.cast_zero
  have hlift_add (k₁ k₂ : Fin d → ℤ) : lift (k₁ + k₂) = lift k₁ + lift k₂ :=
    funext fun j ↦ Int.cast_add _ _
  have hcast (m : Fin d → ℤ) : lift (B *ᵥ m) = Bℝ *ᵥ lift m := funext fun i ↦ by
    simp only [Bℝ, lift, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
      Int.coe_castRingHom]
  have hzero_vec (w : Fin d → ℝ) (hw : (fun i ↦ (w i : UnitAddCircle)) = 0) :
      ∃ k : Fin d → ℤ, w = lift k := by
    have hi : ∀ i, ∃ m : ℤ, w i = (m : ℝ) := fun i ↦ by
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (congrFun hw i)
      exact ⟨m, by simpa [zsmul_eq_mul] using hm.symm⟩
    obtain ⟨k, hk⟩ := Classical.skolem.mp hi
    exact ⟨k, funext hk⟩
  let φ₀ : (Fin d → ℤ) → UnitAddTorus (Fin d) := fun k i ↦ ((Bℝ⁻¹ *ᵥ lift k) i : UnitAddCircle)
  have hφ₀_ker (k : Fin d → ℤ) : φ₀ k ∈ (toralEndoMap B).ker := by
    rw [AddMonoidHom.mem_ker]
    change toralEndoMap B (fun i ↦ ((Bℝ⁻¹ *ᵥ lift k) i : UnitAddCircle)) = 0
    rw [toralEndoMap_coe]
    change (fun i ↦ ((Bℝ *ᵥ (Bℝ⁻¹ *ᵥ lift k)) i : UnitAddCircle)) = 0
    rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]; ext i; simp [lift]
  let φ : (Fin d → ℤ) →+ (toralEndoMap B).ker :=
    { toFun := fun k ↦ ⟨φ₀ k, hφ₀_ker k⟩
      map_zero' := by apply Subtype.ext; ext i; simp [φ₀, hlift_zero]
      map_add' := fun k₁ k₂ ↦ by
        apply Subtype.ext; ext i
        simp [φ₀, hlift_add, Matrix.mulVec_add, QuotientAddGroup.mk_add] }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    obtain ⟨v, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe x
    rw [AddMonoidHom.mem_ker, toralEndoMap_coe] at hx
    obtain ⟨k, hk⟩ := hzero_vec (Bℝ *ᵥ v) hx
    refine ⟨k, Subtype.ext ?_⟩
    change (fun i ↦ ((Bℝ⁻¹ *ᵥ lift k) i : UnitAddCircle)) = fun j ↦ (v j : UnitAddCircle)
    rw [← hk, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
  have hker_eq : φ.ker = (LinearMap.range B.mulVecLin).toAddSubgroup := by
    ext k
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
    change (fun i ↦ ((Bℝ⁻¹ *ᵥ lift k) i : UnitAddCircle)) = 0 ↔
      k ∈ (LinearMap.range B.mulVecLin).toAddSubgroup
    constructor
    · intro hk0
      obtain ⟨m, hm⟩ := hzero_vec (Bℝ⁻¹ *ᵥ lift k) hk0
      have hmul : lift k = lift (B *ᵥ m) := by
        rw [hcast, ← hm, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
      exact ⟨m, funext fun i ↦ Int.cast_inj.mp (congrFun hmul i).symm⟩
    · rintro ⟨m, rfl⟩
      change (fun i ↦ ((Bℝ⁻¹ *ᵥ lift (B *ᵥ m)) i : UnitAddCircle)) = 0
      rw [hcast, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]; ext i; simp [lift]
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hker_eq)⟩

/-- For any integer matrix `B : Matrix (Fin d) (Fin d) ℤ` with `B.det ≠ 0`, the kernel of
`toralEndoMap B` in `UnitAddTorus (Fin d)` is finite of cardinality `B.det.natAbs`. -/
theorem card_ker_toralEndoMap {d : ℕ} {B : Matrix (Fin d) (Fin d) ℤ} (hB : B.det ≠ 0) :
    Nat.card (toralEndoMap B).ker = B.det.natAbs := by
  obtain ⟨e⟩ := ker_toralEndoMap_equiv_quotient hB
  rw [Nat.card_congr e.toEquiv]
  let N : AddSubgroup (Fin d → ℤ) := (LinearMap.range B.mulVecLin).toAddSubgroup
  have hcard_idx : Nat.card ((Fin d → ℤ) ⧸ N) = N.index := rfl
  have hinj : Function.Injective B.mulVecLin := by
    intro u v huv
    have h0 : B *ᵥ (u - v) = 0 := by
      change B.mulVecLin (u - v) = 0; rw [map_sub, huv, sub_self]
    have hmul : B.adjugate *ᵥ (B *ᵥ (u - v)) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    have hzero : u - v = 0 := funext fun i ↦ by
      have hi := congrFun hmul i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hB
    exact sub_eq_zero.mp hzero
  let eqv : (Fin d → ℤ) ≃ₗ[ℤ] B.mulVecLin.range := LinearEquiv.ofInjective B.mulVecLin hinj
  let bE : Module.Basis (Fin d) ℤ (Fin d → ℤ) := Pi.basisFun ℤ (Fin d)
  let bN : Module.Basis (Fin d) ℤ N := bE.map eqv
  have hidx := AddSubgroup.index_eq_natAbs_det bE N bN
  have hdet : bE.det (fun j ↦ (bN j : Fin d → ℤ)) = B.det := by
    rw [Pi.basisFun_det_apply]
    have hof : (Matrix.of fun j i ↦ (bN j : Fin d → ℤ) i) = Bᵀ := by
      ext j i
      have hcol : (bN j : Fin d → ℤ) = B *ᵥ Pi.single j (1 : ℤ) := by
        change B *ᵥ (Pi.basisFun ℤ (Fin d)) j = B *ᵥ Pi.single j (1 : ℤ)
        rw [Pi.basisFun_apply]
      change (bN j : Fin d → ℤ) i = B i j
      rw [hcol, Matrix.mulVec_single]
      simp
    change (Matrix.of fun j ↦ (bN j : Fin d → ℤ)).det = B.det
    rw [hof, Matrix.det_transpose]
  change Nat.card ((Fin d → ℤ) ⧸ N) = B.det.natAbs
  rw [hcard_idx, hidx, hdet]

/-- Exact Fibonacci formula for powers of Arnold's cat matrix `TauCeti.catMap ^ n` (`n ≥ 1`):
`catMap ^ n = !![F_{2n+1}, F_{2n}; F_{2n}, F_{2n-1}]`. -/
theorem catMap_pow_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.catMap ^ n =
      !![(Nat.fib (2 * n + 1) : ℤ), (Nat.fib (2 * n) : ℤ);
         (Nat.fib (2 * n) : ℤ), (Nat.fib (2 * n - 1) : ℤ)] := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [pow_one, TauCeti.catMap_def]
    decide
  | succ k hk ih =>
    rw [pow_succ, ih, TauCeti.catMap_def]
    ext i j
    have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have hf1 : Nat.fib (2 * k + 1) = Nat.fib (2 * k - 1) + Nat.fib (2 * k) := by
      have heq : 2 * k + 1 = (2 * k - 1) + 2 := by omega
      rw [heq, Nat.fib_add_two]; congr 2; omega
    have hf2 : Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := by
      rw [Nat.fib_add_two]
    have hf3 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
      rw [Nat.fib_add_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · rw [h3]; push_cast [hf3, hf2]; ring
    · rw [h2]; push_cast [hf2]; ring
    · rw [h2]; push_cast [hf2, hf1]; ring
    · rw [h1]; push_cast [hf1]; ring

/-- Exact trace-determinant formula `(catMap ^ n - 1).det = 2 - (F_{2n+1} + F_{2n-1})` for
`n ≥ 1`. -/
theorem det_catMap_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (TauCeti.catMap ^ n - 1).det =
      2 - ((Nat.fib (2 * n + 1) : ℤ) + (Nat.fib (2 * n - 1) : ℤ)) := by
  set a : ℤ := ↑(Nat.fib (2 * n + 1))
  set b : ℤ := ↑(Nat.fib (2 * n))
  set c : ℤ := ↑(Nat.fib (2 * n - 1))
  have hpow : TauCeti.catMap ^ n = !![a, b; b, c] := catMap_pow_eq_fib hn
  have hdet_pow : a * c - b * b = 1 := by
    have hd : (TauCeti.catMap ^ n).det = 1 := by
      rw [Matrix.det_pow, TauCeti.det_catMap, one_pow]
    rw [hpow, Matrix.det_fin_two] at hd
    simpa using hd
  rw [hpow, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero]
  linarith

/-- Exact absolute determinant formula `((catMap ^ n - 1).det).natAbs = F_{2n+1} + F_{2n-1} - 2`
for `n ≥ 1`. -/
theorem det_catMap_pow_sub_one_natAbs {n : ℕ} (hn : 1 ≤ n) :
    ((TauCeti.catMap ^ n - 1).det).natAbs = Nat.fib (2 * n + 1) + Nat.fib (2 * n - 1) - 2 := by
  rw [det_catMap_pow_sub_one hn]
  have hge1 : 2 ≤ Nat.fib (2 * n + 1) := by
    have : 3 ≤ 2 * n + 1 := by omega
    exact le_trans (by decide : 2 ≤ Nat.fib 3) (Nat.fib_mono this)
  have hge2 : 1 ≤ Nat.fib (2 * n - 1) := by
    have : 1 ≤ 2 * n - 1 := by omega
    exact le_trans (by decide : 1 ≤ Nat.fib 1) (Nat.fib_mono this)
  omega

/-- **Exact Fibonacci/Lucas periodic-point count for Arnold's cat map.**
For every `n ≥ 1`, the number of `n`-periodic points of `catMapTorus` equals
`((TauCeti.catMap ^ n - 1).det).natAbs = Nat.fib (2 * n + 1) + Nat.fib (2 * n - 1) - 2`. -/
theorem catMap_periodicPoint_fibonacci_count {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {x : UnitAddTorus (Fin 2) // Function.IsPeriodicPt catMapTorus n x} =
      ((TauCeti.catMap ^ n - 1).det).natAbs ∧
      Nat.card {x : UnitAddTorus (Fin 2) // Function.IsPeriodicPt catMapTorus n x} =
        Nat.fib (2 * n + 1) + Nat.fib (2 * n - 1) - 2 := by
  let eqv : {x : UnitAddTorus (Fin 2) // Function.IsPeriodicPt catMapTorus n x} ≃
      (toralEndoMap (TauCeti.catMap ^ n - 1)).ker :=
    { toFun := fun x ↦ ⟨x.1, by
        rw [AddMonoidHom.mem_ker, toralEndoMap_sub, toralEndoMap_one, AddMonoidHom.id_apply]
        have hx : catMapTorus^[n] x.1 = x.1 := x.2
        rw [catMapTorus_iterate_apply] at hx; rw [hx, sub_self]⟩
      invFun := fun x ↦ ⟨x.1, by
        have hx := x.2
        rw [AddMonoidHom.mem_ker, toralEndoMap_sub, toralEndoMap_one, AddMonoidHom.id_apply,
          sub_eq_zero] at hx
        change catMapTorus^[n] x.1 = x.1; rw [catMapTorus_iterate_apply, hx]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdet_ne : (TauCeti.catMap ^ n - 1).det ≠ 0 := by
    have hdet_eq : (TauCeti.catMap ^ n - 1).det = (1 - TauCeti.catMap ^ n).det := by
      rw [show TauCeti.catMap ^ n - 1 = -(1 - TauCeti.catMap ^ n) by abel, Matrix.det_neg,
        Fintype.card_fin]
      norm_num
    rw [hdet_eq]; exact (TauCeti.det_one_sub_catMap_pow_neg (by omega)).ne
  have hcard : Nat.card {x : UnitAddTorus (Fin 2) // Function.IsPeriodicPt catMapTorus n x} =
      ((TauCeti.catMap ^ n - 1).det).natAbs := by
    rw [Nat.card_congr eqv, card_ker_toralEndoMap hdet_ne]
  exact ⟨hcard, hcard.trans (det_catMap_pow_sub_one_natAbs hn)⟩

/-- `catMapTorus` has exactly `1` fixed point (`n = 1`). -/
theorem catMap_periodicPoint_count_one :
    Nat.card {x : UnitAddTorus (Fin 2) // Function.IsPeriodicPt catMapTorus 1 x} = 1 := by
  rw [(catMap_periodicPoint_fibonacci_count (n := 1) le_rfl).2]; decide

/-- `catMapTorus` has exactly `5` points of period dividing `2`. -/
theorem catMap_periodicPoint_count_two :
    Nat.card {x : UnitAddTorus (Fin 2) // Function.IsPeriodicPt catMapTorus 2 x} = 5 := by
  rw [(catMap_periodicPoint_fibonacci_count (n := 2) (by omega)).2]; decide

/-- `catMapTorus` has exactly `16` points of period dividing `3`. -/
theorem catMap_periodicPoint_count_three :
    Nat.card {x : UnitAddTorus (Fin 2) // Function.IsPeriodicPt catMapTorus 3 x} = 16 := by
  rw [(catMap_periodicPoint_fibonacci_count (n := 3) (by omega)).2]; decide

/-- `catMapTorus` has exactly `45` points of period dividing `4`. -/
theorem catMap_periodicPoint_count_four :
    Nat.card {x : UnitAddTorus (Fin 2) // Function.IsPeriodicPt catMapTorus 4 x} = 45 := by
  rw [(catMap_periodicPoint_fibonacci_count (n := 4) (by omega)).2]; decide

end PeriodicPoints

/-! ### 5. Time-one flow and continuous-time Birkhoff cocycle discretization -/

section FlowBirkhoff

variable {X : Type*} [TopologicalSpace X]

/-- The time-one map `x ↦ ϕ 1 x` of a continuous real flow `ϕ : Flow ℝ X`. -/
@[expose]
def timeOneMap (ϕ : Flow ℝ X) : X → X :=
  ϕ 1

/-- Definitional formula for `timeOneMap`. -/
lemma timeOneMap_def (ϕ : Flow ℝ X) : timeOneMap ϕ = ϕ 1 := rfl

/-- Pointwise evaluation of `timeOneMap`. -/
@[simp]
lemma timeOneMap_apply (ϕ : Flow ℝ X) (x : X) : timeOneMap ϕ x = ϕ 1 x := rfl

/-- Continuity of `timeOneMap ϕ`. -/
@[fun_prop]
theorem continuous_timeOneMap (ϕ : Flow ℝ X) : Continuous (timeOneMap ϕ) := ϕ.continuous_toFun 1

/-- Borel measurability of `timeOneMap ϕ`. -/
@[fun_prop]
theorem measurable_timeOneMap [MeasurableSpace X] [BorelSpace X] (ϕ : Flow ℝ X) :
    Measurable (timeOneMap ϕ) := (continuous_timeOneMap ϕ).measurable

/-- Iterates of `timeOneMap ϕ` equal the flow at integer times `(n : ℝ)`. -/
@[simp]
theorem timeOneMap_iterate (ϕ : Flow ℝ X) (n : ℕ) (x : X) :
    (timeOneMap ϕ)^[n] x = ϕ (n : ℝ) x := by
  induction n with
  | zero => simp [ϕ.map_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, timeOneMap_apply, ← ϕ.map_add,
      add_comm, Nat.cast_add, Nat.cast_one]

/-- The time-one homeomorphism `ϕ.toHomeomorph 1 : X ≃ₜ X`. -/
@[expose]
def timeOneHomeomorph (ϕ : Flow ℝ X) : X ≃ₜ X := ϕ.toHomeomorph 1

/-- Forward evaluation of `timeOneHomeomorph`. -/
@[simp]
lemma timeOneHomeomorph_apply (ϕ : Flow ℝ X) (x : X) :
    timeOneHomeomorph ϕ x = timeOneMap ϕ x := rfl

/-- Inverse evaluation of `timeOneHomeomorph`. -/
@[simp]
lemma timeOneHomeomorph_symm_apply (ϕ : Flow ℝ X) (x : X) :
    (timeOneHomeomorph ϕ).symm x = ϕ (-1) x := rfl

/-- The continuous-time Birkhoff integral cocycle `∫ s in 0..t, f (ϕ s x)`. -/
@[expose]
noncomputable def flowBirkhoffCocycle (ϕ : Flow ℝ X) (f : X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ∫ s in (0 : ℝ)..t, f (ϕ s x)

/-- Definitional formula for `flowBirkhoffCocycle`. -/
lemma flowBirkhoffCocycle_def (ϕ : Flow ℝ X) (f : X → ℝ) (t : ℝ) (x : X) :
    flowBirkhoffCocycle ϕ f t x = ∫ s in (0 : ℝ)..t, f (ϕ s x) := rfl

/-- At `t = 0`, `flowBirkhoffCocycle ϕ f 0 x = 0`. -/
@[simp]
lemma flowBirkhoffCocycle_zero (ϕ : Flow ℝ X) (f : X → ℝ) (x : X) :
    flowBirkhoffCocycle ϕ f 0 x = 0 := by simp [flowBirkhoffCocycle_def]

/-- Cocycle identity for `flowBirkhoffCocycle` along continuous observables `f : X → ℝ`. -/
theorem flowBirkhoffCocycle_add (ϕ : Flow ℝ X) {f : X → ℝ} (hf : Continuous f) (s t : ℝ) (x : X) :
    flowBirkhoffCocycle ϕ f (s + t) x =
      flowBirkhoffCocycle ϕ f s x + flowBirkhoffCocycle ϕ f t (ϕ s x) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ f (ϕ u x)) volume a b := fun a b ↦
    (hf.comp (ϕ.continuous continuous_id continuous_const)).intervalIntegrable a b
  have hshift : flowBirkhoffCocycle ϕ f t (ϕ s x) = ∫ u in s..(s + t), f (ϕ u x) := by
    rw [flowBirkhoffCocycle_def]
    have hfun : (fun u ↦ f (ϕ u (ϕ s x))) = fun u ↦ f (ϕ (u + s) x) :=
      funext fun u ↦ by rw [← ϕ.map_add]
    rw [hfun, intervalIntegral.integral_comp_add_right (f := fun u ↦ f (ϕ u x)), zero_add,
      add_comm t s]
  rw [flowBirkhoffCocycle_def, hshift]
  exact (intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s (s + t))).symm

/-- Negated-time identity for `flowBirkhoffCocycle`. -/
theorem flowBirkhoffCocycle_neg_apply (ϕ : Flow ℝ X) {f : X → ℝ} (hf : Continuous f)
    (t : ℝ) (x : X) :
    flowBirkhoffCocycle ϕ f (-t) x = -flowBirkhoffCocycle ϕ f t (ϕ (-t) x) := by
  have h := flowBirkhoffCocycle_add ϕ hf (-t) t x
  rw [neg_add_cancel, flowBirkhoffCocycle_zero] at h; linarith

/-- Time-reversal identity bridging `flowBirkhoffCocycle` and `Flow.reverse`. -/
theorem flowBirkhoffCocycle_reverse (ϕ : Flow ℝ X) (f : X → ℝ) (t : ℝ) (x : X) :
    flowBirkhoffCocycle ϕ.reverse f t x = -flowBirkhoffCocycle ϕ f (-t) x := by
  rw [flowBirkhoffCocycle_def, flowBirkhoffCocycle_def]
  simp only [Flow.reverse_apply]
  rw [intervalIntegral.integral_comp_neg (f := fun s ↦ f (ϕ s x)), neg_zero,
    intervalIntegral.integral_symm]

/-- Time-reversal cocycle identity on continuous observables along a forward-shifted point. -/
theorem flowBirkhoffCocycle_reverse_apply_map (ϕ : Flow ℝ X) {f : X → ℝ} (hf : Continuous f)
    (t : ℝ) (x : X) :
    flowBirkhoffCocycle ϕ.reverse f t (ϕ t x) = flowBirkhoffCocycle ϕ f t x := by
  rw [flowBirkhoffCocycle_reverse, flowBirkhoffCocycle_neg_apply ϕ hf, neg_neg,
    Flow.map_neg_apply_map]

/-- The discretized time-one observable `x ↦ ∫ s in 0..1, f (ϕ s x)`. -/
@[expose]
noncomputable def timeOneObservable (ϕ : Flow ℝ X) (f : X → ℝ) (x : X) : ℝ :=
  flowBirkhoffCocycle ϕ f 1 x

/-- Definitional formula for `timeOneObservable`. -/
lemma timeOneObservable_def (ϕ : Flow ℝ X) (f : X → ℝ) (x : X) :
    timeOneObservable ϕ f x = flowBirkhoffCocycle ϕ f 1 x := rfl

/-- **Time-one Birkhoff cocycle discretization bridge.**
For any continuous observable `f : X → ℝ`, natural `n : ℕ`, and `x : X`, the discrete Birkhoff
sum of `timeOneObservable ϕ f` under `timeOneMap ϕ` equals the continuous-time Birkhoff integral
`flowBirkhoffCocycle ϕ f (n : ℝ) x`. -/
theorem timeOneMap_flow_birkhoffCocycle_bridge (ϕ : Flow ℝ X) {f : X → ℝ} (hf : Continuous f)
    (n : ℕ) (x : X) :
    birkhoffSum (timeOneMap ϕ) (timeOneObservable ϕ f) n x =
      flowBirkhoffCocycle ϕ f (n : ℝ) x := by
  induction n with
  | zero =>
    simp [birkhoffSum_zero_apply]
  | succ n ih =>
    rw [birkhoffSum_succ_apply, ih, timeOneMap_iterate, timeOneObservable_def,
      ← flowBirkhoffCocycle_add ϕ hf, Nat.cast_add, Nat.cast_one]

/-- Birkhoff average discretization bridge for all `n : ℕ` (both sides vanish at `n = 0`). -/
theorem timeOneMap_flow_birkhoffAverage_bridge (ϕ : Flow ℝ X) {f : X → ℝ} (hf : Continuous f)
    (n : ℕ) (x : X) :
    birkhoffAverage ℝ (timeOneMap ϕ) (timeOneObservable ϕ f) n x =
      (n : ℝ)⁻¹ * flowBirkhoffCocycle ϕ f (n : ℝ) x := by
  rw [birkhoffAverage, smul_eq_mul, timeOneMap_flow_birkhoffCocycle_bridge ϕ hf n x]

/-- Periodic-orbit multiplicativity along integer-period orbits `ϕ (m : ℝ) x = x`. -/
theorem flowBirkhoffCocycle_mul_of_periodic (ϕ : Flow ℝ X) {f : X → ℝ} (hf : Continuous f)
    {m : ℕ} {x : X} (hper : ϕ (m : ℝ) x = x) (k : ℕ) :
    Function.IsPeriodicPt (timeOneMap ϕ) m x ∧
      flowBirkhoffCocycle ϕ f ((k * m : ℕ) : ℝ) x =
        (k : ℝ) * flowBirkhoffCocycle ϕ f (m : ℝ) x := by
  have hpt : Function.IsPeriodicPt (timeOneMap ϕ) m x := by
    change (timeOneMap ϕ)^[m] x = x
    rw [timeOneMap_iterate, hper]
  refine ⟨hpt, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul_pt : ϕ ((k * m : ℕ) : ℝ) x = x := by
      rw [← timeOneMap_iterate, mul_comm k m]
      exact (hpt.mul_const k).eq
    rw [Nat.succ_mul, Nat.cast_add, flowBirkhoffCocycle_add ϕ hf, ih, hmul_pt]
    push_cast
    ring

/-- On a compact space equipped with a flow-invariant Borel probability measure `μ`, the time-one
discretized observable `timeOneObservable ϕ f` has the same `μ`-integral as `f`. -/
theorem integral_timeOneObservable_eq [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ϕ : Flow ℝ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hμ : ∀ t : ℝ, MeasurePreserving (ϕ t) μ μ) {f : X → ℝ} (hf : Continuous f) :
    ∫ x, timeOneObservable ϕ f x ∂μ = ∫ x, f x ∂μ := by
  let g₁ : ℝ → X → ℝ := fun s x ↦ f (ϕ s x)
  let g : ℝ × X → ℝ := Function.uncurry g₁
  have hg_cont : Continuous g := hf.comp (ϕ.continuous continuous_fst continuous_snd)
  let K : Set (ℝ × X) := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ
  have hK_cpct : IsCompact K := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK_cpct.bddAbove_image hg_cont.norm.continuousOn
  let ν : Measure ℝ := volume.restrict (Set.uIoc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hmem : ∀ᵐ p ∂(ν.prod μ), ‖g p‖ ≤ C := by
    have hae : ∀ᵐ s ∂ν, s ∈ Set.Icc (0 : ℝ) 1 :=
      (ae_restrict_mem measurableSet_uIoc).mono fun _ hs ↦
        (Set.uIcc_of_le (zero_le_one' ℝ)) ▸ Set.uIoc_subset_uIcc hs
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).ae hae] with p hp
    exact hC ⟨p, ⟨hp, Set.mem_univ p.2⟩, rfl⟩
  have hg_int : Integrable g (ν.prod μ) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable C hmem
  have hswap := MeasureTheory.intervalIntegral_integral_swap hg_int
  have hLHS : ∫ s in (0 : ℝ)..1, ∫ x, g₁ s x ∂μ = ∫ x, f x ∂μ := by
    have hpt (s : ℝ) : ∫ x, g₁ s x ∂μ = ∫ x, f x ∂μ := by
      have hf_map : AEStronglyMeasurable f (Measure.map (ϕ s) μ) :=
        (hμ s).map_eq.symm ▸ hf.aestronglyMeasurable
      have hint := integral_map (hμ s).measurable.aemeasurable hf_map
      rw [(hμ s).map_eq] at hint
      exact hint.symm
    simp_rw [hpt, intervalIntegral.integral_const, sub_zero, one_smul]
  have hRHS : ∫ x, (∫ s in (0 : ℝ)..1, g₁ s x) ∂μ = ∫ x, timeOneObservable ϕ f x ∂μ := rfl
  rw [← hRHS, ← hswap, hLHS]

end FlowBirkhoff

/-! ### 6. Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete rotation flow `ϕ t x = x + (t : UnitAddCircle)` on `UnitAddCircle`. -/
@[expose]
def unitCircleRotationFlow : Flow ℝ UnitAddCircle where
  toFun t x := x + (t : UnitAddCircle)
  cont' := continuous_snd.add (QuotientAddGroup.continuous_mk.comp continuous_fst)
  map_add' t₁ t₂ x := by
    simp only [QuotientAddGroup.mk_add]
    abel
  map_zero' x := by simp

/-- Evaluation of `unitCircleRotationFlow`. -/
@[simp]
lemma unitCircleRotationFlow_apply (t : ℝ) (x : UnitAddCircle) :
    unitCircleRotationFlow t x = x + (t : UnitAddCircle) :=
  rfl

/-- Concrete non-vacuity witness exercising cat-map mixing, triviality of the abelian Kronecker
factor, Fibonacci periodic-point counts at `n = 1, 2, 3`, and
`timeOneMap_flow_birkhoffCocycle_bridge` on `unitCircleRotationFlow`. -/
theorem catMap_kronecker_flow_witness :
    MeasurePreserving catMapTorus (volume : Measure (UnitAddTorus (Fin 2))) volume ∧
      MeasureTheory.IsStronglyMixing catMapTorus (volume : Measure (UnitAddTorus (Fin 2))) ∧
      (@MeasureTheory.IsAbelianKroneckerMap ℤ (UnitAddTorus (Fin 2)) _ _ catMapAddAction
          (volume : Measure (UnitAddTorus (Fin 2))) 0
          (fun _ ↦ (0 : MeasureTheory.AbelianKroneckerGroup
            (0 : ℤ →+ MeasureTheory.CountableTorus))) ∧
        ∀ (α : ℤ →+ MeasureTheory.CountableTorus)
          (κ : UnitAddTorus (Fin 2) → MeasureTheory.AbelianKroneckerGroup α),
          @MeasureTheory.IsAbelianKroneckerMap ℤ (UnitAddTorus (Fin 2)) _ _ catMapAddAction
              (volume : Measure (UnitAddTorus (Fin 2))) α κ →
            α = 0 ∧ Subsingleton (MeasureTheory.AbelianKroneckerGroup α)) ∧
      (Nat.card {x : UnitAddTorus (Fin 2) // Function.IsPeriodicPt catMapTorus 1 x} = 1 ∧
        Nat.card {x : UnitAddTorus (Fin 2) // Function.IsPeriodicPt catMapTorus 2 x} = 5 ∧
        Nat.card {x : UnitAddTorus (Fin 2) // Function.IsPeriodicPt catMapTorus 3 x} = 16) ∧
      ∃ (f : UnitAddCircle → ℝ) (n : ℕ) (x : UnitAddCircle),
        Continuous f ∧ (∃ y z : UnitAddCircle, f y ≠ f z) ∧ n = 3 ∧
          birkhoffSum (timeOneMap unitCircleRotationFlow)
            (timeOneObservable unitCircleRotationFlow f) n x =
            flowBirkhoffCocycle unitCircleRotationFlow f (n : ℝ) x := by
  let f : UnitAddCircle → ℝ := fun z ↦ 1 + (fourier 1 z).re
  have hf_cont : Continuous f :=
    continuous_const.add (Complex.continuous_re.comp (fourier 1).continuous)
  have hf_nonconst : ∃ y z : UnitAddCircle, f y ≠ f z := by
    refine ⟨0, ((1 / 2 : ℝ) : UnitAddCircle), ?_⟩
    have h0 : f 0 = 2 := by simp only [f, fourier_eval_zero, Complex.one_re]; norm_num
    have hhalf : f ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
      simp only [f, fourier_coe_apply]
      rw [show (2 : ℂ) * ↑π * Complex.I * ↑(1 : ℤ) * ↑((1 / 2 : ℝ)) / ↑(1 : ℝ) =
        ↑π * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
      norm_num
    rw [h0, hhalf]; norm_num
  refine ⟨catMap_preserves_haar_isMixing.1, catMap_preserves_haar_isMixing.2,
    catMap_trivial_abelianKroneckerFactor,
    ⟨catMap_periodicPoint_count_one, catMap_periodicPoint_count_two,
      catMap_periodicPoint_count_three⟩,
    f, 3, 0, hf_cont, hf_nonconst, rfl,
    timeOneMap_flow_birkhoffCocycle_bridge unitCircleRotationFlow hf_cont 3 0⟩

end Witnesses

end Dynamics.ErgodicBirkhoffInterop
