module

public import PaperLib.LowDimTopology.QuantumInvariant.DottedCobordism.Monoidal
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Formal Power Series Evaluations and Universal Linearized Cobordism Categories

This module develops formal power series evaluations `PaperLib.DottedCobordism.PowerSeriesEval` on
closed dotted 1-cobordisms (`PaperLib.DottedCobordism.CobOne 0 0`), constructs the associated
bilinear state-space pairings and nondegenerate universal state spaces
`PaperLib.DottedCobordism.stateSpace`, and quotients the free linearized cobordism modules by the
two-sided trace radical `PaperLib.DottedCobordism.homTraceRadical` to obtain the universal strict
monoidal `R`-linear category `PaperLib.DottedCobordism.CobAlphaHom`. All results are proved under
standard Lean axioms.

## Main definitions
* `PaperLib.DottedCobordism.PowerSeriesEval`, `PowerSeriesEval.evalClosed`,
  `PowerSeriesEval.linear`.
* `PaperLib.DottedCobordism.statePairing`, `stateRadical`, `stateSpace`, `stateSpacePairing`.
* `PaperLib.DottedCobordism.homTracePairing`, `homTraceRadical`, `CobAlphaHom`, `CobAlpha.mk`,
  `CobAlpha.id`, `CobAlpha.comp`, `CobAlpha.tensor`, `CobAlpha.refl`, `CobAlpha.bendIso`.
* `PaperLib.DottedCobordism.CobOne.oneArc`.

## Main results
* `PaperLib.DottedCobordism.stateSpacePairing_nondegenerate`.
* `PaperLib.DottedCobordism.stateSpace_zero_finrank_linear`,
  `stateSpace_one_linearIndependent_iff`, `stateSpace_one_finrank_of_ne_zero`,
  `stateSpace_one_finrank_of_eq_zero`, `stateSpace_one_subsingleton_of_zero`.

## References
* C. Blanchet, N. Habegger, G. Masbaum, and P. Vogel, *Topological quantum field theories derived
  from the Kauffman bracket*, Topology 34 (1995), 883–927, `doi:10.1016/0040-9383(94)00051-4`.
* J. Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, LMS Student Texts 59,
  Cambridge Univ. Press, 2003, `doi:10.1017/cbo9780511615443`.
* M. S. Im and P. Zimmer, *One-dimensional topological theories with defects and linear generating
  functions*, Involve 15 (2022), 319–351, `doi:10.2140/involve.2022.15.319`.
* M. Khovanov, *Decorated one-dimensional cobordisms and tensor envelopes of noncommutative
  recognizable power series*, J. Pure Appl. Algebra 228 (2024), `doi:10.1016/j.jpaa.2024.107689`.
-/
public section
namespace PaperLib.DottedCobordism
/-! ### 1. Formal power series evaluations on closed dotted 1-cobordisms -/
section Evaluation

private def prodFinsuppPow {R : Type*} [CommRing R] (a : ℕ → R) (f : ℕ →₀ ℕ) : R :=
  ∏ k ∈ f.support, (a k) ^ f k
private lemma prodFinsuppPow_eq_prod_of_subset {R : Type*} [CommRing R] (a : ℕ → R)
    (f : ℕ →₀ ℕ) {s : Finset ℕ} (hs : f.support ⊆ s) :
    prodFinsuppPow a f = ∏ k ∈ s, (a k) ^ f k := by
  dsimp only [prodFinsuppPow]
  exact Finset.prod_subset (f := fun k ↦ (a k) ^ f k) hs
    fun _ _ hns ↦ by rw [Finsupp.notMem_support_iff.mp hns, pow_zero]
private lemma prodFinsuppPow_zero {R : Type*} [CommRing R] (a : ℕ → R) :
    prodFinsuppPow a 0 = 1 := by simp [prodFinsuppPow]
private lemma prodFinsuppPow_add {R : Type*} [CommRing R] (a : ℕ → R) (f₁ f₂ : ℕ →₀ ℕ) :
    prodFinsuppPow a (f₁ + f₂) = prodFinsuppPow a f₁ * prodFinsuppPow a f₂ := by
  classical
  rw [prodFinsuppPow_eq_prod_of_subset a (f₁ + f₂) Finsupp.support_add,
    prodFinsuppPow_eq_prod_of_subset a f₁ Finset.subset_union_left,
    prodFinsuppPow_eq_prod_of_subset a f₂ Finset.subset_union_right, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [Finsupp.add_apply, pow_add]
private lemma prodFinsuppPow_single_one {R : Type*} [CommRing R] (a : ℕ → R) (k₀ : ℕ) :
    prodFinsuppPow a (Finsupp.single k₀ 1) = a k₀ := by simp [prodFinsuppPow]
private lemma prodFinsuppPow_eq_zero_of_pos {R : Type*} [CommRing R] (a : ℕ → R) (f : ℕ →₀ ℕ)
    {k₀ : ℕ} (hf : 1 ≤ f k₀) (ha : a k₀ = 0) : prodFinsuppPow a f = 0 := by
  have hk₀ : k₀ ∈ f.support := Finsupp.mem_support_iff.mpr (by omega)
  exact Finset.prod_eq_zero hk₀ (by rw [ha, zero_pow (by omega)])
/-- A formal power series evaluation `α = (Z₀(T), Z₁(T))` over a commutative ring `R`, assigning
`PowerSeries.coeff k α.intervals` to a `k`-dotted closed interval and
`PowerSeries.coeff k α.circles` to a `k`-dotted closed circle. -/
@[ext] structure PowerSeriesEval (R : Type*) [CommRing R] where
  /-- Generating power series `Z₀(T) = ∑_{k ≥ 0} β_k T^k` for `k`-dotted closed intervals. -/
  intervals : PowerSeries R
  /-- Generating power series `Z₁(T) = ∑_{k ≥ 0} γ_k T^k` for `k`-dotted closed circles. -/
  circles : PowerSeries R

namespace PowerSeriesEval
/-- Multiplicative scalar evaluation `α.evalClosed M : R` of a closed dotted 1-cobordism
`M : CobOne 0 0`. -/
noncomputable def evalClosed {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    (M : CobOne 0 0) : R :=
  (∏ k ∈ M.closedIntervals.support, (PowerSeries.coeff k α.intervals) ^ M.closedIntervals k) *
    (∏ k ∈ M.closedCircles.support, (PowerSeries.coeff k α.circles) ^ M.closedCircles k)
/-- Unfolding formula for `PowerSeriesEval.evalClosed`. -/
theorem evalClosed_def {R : Type*} [CommRing R] (α : PowerSeriesEval R) (M : CobOne 0 0) :
    α.evalClosed M =
      (∏ k ∈ M.closedIntervals.support, (PowerSeries.coeff k α.intervals) ^ M.closedIntervals k) *
        (∏ k ∈ M.closedCircles.support,
          (PowerSeries.coeff k α.circles) ^ M.closedCircles k) := by rfl
private lemma evalClosed_eq_prodFinsuppPow {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    (M : CobOne 0 0) : α.evalClosed M =
      prodFinsuppPow (fun k ↦ PowerSeries.coeff k α.intervals) M.closedIntervals *
        prodFinsuppPow (fun k ↦ PowerSeries.coeff k α.circles) M.closedCircles := by rfl
/-- Evaluating the empty closed cobordism `CobOne.id 0` yields `1`. -/
@[simp] theorem evalClosed_id {R : Type*} [CommRing R] (α : PowerSeriesEval R) :
    α.evalClosed (CobOne.id 0) = 1 := by simp [evalClosed]
/-- Multiplicativity of `evalClosed` under horizontal disjoint union on `CobOne 0 0`. -/
theorem evalClosed_tensor {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    (M₁ M₂ : CobOne 0 0) :
    α.evalClosed (CobOne.tensor M₁ M₂) = α.evalClosed M₁ * α.evalClosed M₂ := by
  simp only [evalClosed_eq_prodFinsuppPow, CobOne.tensor_closedIntervals,
    CobOne.tensor_closedCircles, prodFinsuppPow_add]; ring
end PowerSeriesEval
/-- Composition and horizontal disjoint union coincide on `CobOne 0 0`. -/
theorem CobOne.comp_eq_tensor_of_zero (M₁ M₂ : CobOne 0 0) :
    CobOne.comp M₁ M₂ = CobOne.tensor M₁ M₂ := by
  apply CobOne.ext_zero
  · dsimp only [CobOne.comp_closedIntervals, CobOne.tensor_closedIntervals]
    have h0 : (CobOne.gluingSystem M₁ M₂).newIntervals = 0 := by
      ext d; rw [TwoInvGluing.newIntervals_apply, Finsupp.coe_zero, Pi.zero_apply,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro c _ _; induction c using Quotient.inductionOn with | h v =>
      rcases v with (k | k) | (k | k) <;> exact Fin.elim0 k
    rw [h0, add_zero, add_comm]
  · dsimp only [CobOne.comp_closedCircles, CobOne.tensor_closedCircles]
    have h0 : (CobOne.gluingSystem M₁ M₂).newCircles = 0 := by
      ext d; rw [TwoInvGluing.newCircles_apply, Finsupp.coe_zero, Pi.zero_apply,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro c _ _; induction c using Quotient.inductionOn with | h v =>
      rcases v with (k | k) | (k | k) <;> exact Fin.elim0 k
    rw [h0, add_zero, add_comm]
namespace PowerSeriesEval
/-- Multiplicativity of `evalClosed` under sequential composition on `CobOne 0 0`. -/
theorem evalClosed_comp_zero {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    (M₁ M₂ : CobOne 0 0) :
    α.evalClosed (CobOne.comp M₁ M₂) = α.evalClosed M₁ * α.evalClosed M₂ := by
  rw [CobOne.comp_eq_tensor_of_zero, evalClosed_tensor]
/-- Reflection invariance of `evalClosed` on `CobOne 0 0`. -/
theorem evalClosed_refl {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    (M : CobOne 0 0) : α.evalClosed (CobOne.refl M) = α.evalClosed M := by
  rw [CobOne.refl_eq_self_of_zero]
end PowerSeriesEval
end Evaluation
/-! ### 2. Bilinear state-space pairings, universal state spaces, and hom-space trace pairings -/
section PairingsAndStateSpaces

private lemma finsupp_lmap_ext {R X M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    (f g : (X →₀ R) →ₗ[R] M)
    (h : ∀ x : X, f (Finsupp.single x 1) = g (Finsupp.single x 1)) (u : X →₀ R) : f u = g u :=
  DFunLike.congr_fun (Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]; exact h x)) u
/-- Bilinear extension of a scalar kernel `f : X → Y → R` to `Finsupp` modules. -/
@[expose] noncomputable def finsuppBilinear {R X Y : Type*} [CommRing R] (f : X → Y → R) :
    (X →₀ R) →ₗ[R] (Y →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun x ↦ Finsupp.linearCombination R (f x)
private lemma finsuppBilinear_single_single {R X Y : Type*} [CommRing R] (f : X → Y → R)
    (x : X) (a : R) (y : Y) (b : R) :
    finsuppBilinear f (Finsupp.single x a) (Finsupp.single y b) = a * b * f x y := by
  simp [finsuppBilinear, Finsupp.linearCombination_single, smul_eq_mul, mul_assoc]
private lemma finsuppBilinear_symm {R X : Type*} [CommRing R] (f : X → X → R)
    (hf : ∀ x y, f x y = f y x) (u v : X →₀ R) : finsuppBilinear f u v = finsuppBilinear f v u := by
  have hsingle : ∀ (y : X) (u : X →₀ R),
      finsuppBilinear f u (Finsupp.single y 1) = finsuppBilinear f (Finsupp.single y 1) u :=
    fun y ↦ finsupp_lmap_ext ((LinearMap.flip (finsuppBilinear f)) (Finsupp.single y 1))
      (finsuppBilinear f (Finsupp.single y 1))
      fun x ↦ by simp [finsuppBilinear_single_single, hf x y]
  exact finsupp_lmap_ext (finsuppBilinear f u)
    ((LinearMap.flip (finsuppBilinear f)) u) (fun y ↦ hsingle y u) v
/-- Symmetric `R`-bilinear state-space pairing `(u, v)_α` on `CobOne 0 n →₀ R`, extending
`(x, y) ↦ α.evalClosed (CobOne.trace x y)`. -/
@[expose] noncomputable def statePairing {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n : ℕ) :
    (CobOne 0 n →₀ R) →ₗ[R] (CobOne 0 n →₀ R) →ₗ[R] R :=
  finsuppBilinear fun x y ↦ α.evalClosed (CobOne.trace x y)
/-- Unfolding formula for `statePairing`. -/
theorem statePairing_def {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n : ℕ) :
    statePairing α n = finsuppBilinear fun x y ↦ α.evalClosed (CobOne.trace x y) := by rfl
@[simp] theorem statePairing_single_single {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    (n : ℕ) (x y : CobOne 0 n) (a b : R) :
    statePairing α n (Finsupp.single x a) (Finsupp.single y b) =
      a * b * α.evalClosed (CobOne.trace x y) := finsuppBilinear_single_single _ x a y b
/-- Basis evaluation of `statePairing` in composition form
`α.evalClosed (CobOne.comp (CobOne.refl y) x)`. -/
theorem statePairing_single_single_comp {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    (n : ℕ) (x y : CobOne 0 n) (a b : R) :
    statePairing α n (Finsupp.single x a) (Finsupp.single y b) =
      a * b * α.evalClosed (CobOne.comp (CobOne.refl y) x) := by
  rw [statePairing_single_single, CobOne.trace_zero_left]
/-- Symmetry of the state-space pairing `(u, v)_α = (v, u)_α`. -/
theorem statePairing_symm {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n : ℕ)
    (u v : CobOne 0 n →₀ R) : statePairing α n u v = statePairing α n v u :=
  finsuppBilinear_symm _ (fun x y ↦ congrArg α.evalClosed (CobOne.trace_symm x y)) u v
/-- Radical (kernel) submodule `ker((·, ·)_α) ⊆ CobOne 0 n →₀ R`. -/
@[expose] noncomputable def stateRadical {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n : ℕ) :
    Submodule R (CobOne 0 n →₀ R) := LinearMap.ker (statePairing α n)
/-- Unfolding characterization of `stateRadical`. -/
theorem mem_stateRadical_iff {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n : ℕ)
    (u : CobOne 0 n →₀ R) :
    u ∈ stateRadical α n ↔ ∀ v : CobOne 0 n →₀ R, statePairing α n u v = 0 := by
  rw [stateRadical, LinearMap.mem_ker, LinearMap.ext_iff]; rfl
/-- Basis test characterization of `stateRadical`. -/
theorem mem_stateRadical_iff_single {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n : ℕ)
    (u : CobOne 0 n →₀ R) :
    u ∈ stateRadical α n ↔ ∀ y : CobOne 0 n, statePairing α n u (Finsupp.single y 1) = 0 := by
  rw [mem_stateRadical_iff]
  exact ⟨fun h y ↦ h (Finsupp.single y 1), fun h v ↦ finsupp_lmap_ext (statePairing α n u) 0 h v⟩
/-- Universal state space `A_α(n) = (CobOne 0 n →₀ R) ⧸ stateRadical α n`. -/
abbrev stateSpace {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n : ℕ) : Type _ :=
  (CobOne 0 n →₀ R) ⧸ stateRadical α n
lemma statePairing_eq_zero_of_mem_right {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    (n : ℕ) (u : CobOne 0 n →₀ R) {v : CobOne 0 n →₀ R} (hv : v ∈ stateRadical α n) :
    statePairing α n u v = 0 := by
  rw [statePairing_symm]; exact (mem_stateRadical_iff α n v).mp hv u
/-- Descended symmetric `R`-bilinear pairing
`(·, ·)_α : stateSpace α n →ₗ[R] stateSpace α n →ₗ[R] R`. -/
noncomputable def stateSpacePairing {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n : ℕ) :
    stateSpace α n →ₗ[R] stateSpace α n →ₗ[R] R :=
  (stateRadical α n).liftQ
    { toFun := fun u ↦ (stateRadical α n).liftQ (statePairing α n u)
        (fun _ hv ↦ statePairing_eq_zero_of_mem_right α n u hv)
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun η ↦ by
        induction η using Submodule.Quotient.induction_on with | H v =>
        change statePairing α n (u₁ + u₂) v = statePairing α n u₁ v + statePairing α n u₂ v
        simp
      map_smul' := fun r u ↦ LinearMap.ext fun η ↦ by
        induction η using Submodule.Quotient.induction_on with | H v =>
        rw [LinearMap.smul_apply, RingHom.id_apply]
        change statePairing α n (r • u) v = r * statePairing α n u v
        simp }
    (fun u hu ↦ LinearMap.ext fun η ↦ by
      induction η using Submodule.Quotient.induction_on with | H v =>
      exact (mem_stateRadical_iff α n u).mp hu v)
/-- Evaluation of `stateSpacePairing` on quotient representatives. -/
@[simp] theorem stateSpacePairing_mk_mk {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n : ℕ)
    (u v : CobOne 0 n →₀ R) :
    stateSpacePairing α n (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      statePairing α n u v := by rfl
/-- Symmetry of the descended state-space pairing `stateSpacePairing`. -/
theorem stateSpacePairing_symm {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n : ℕ)
    (ξ η : stateSpace α n) : stateSpacePairing α n ξ η = stateSpacePairing α n η ξ := by
  induction ξ using Submodule.Quotient.induction_on with | H u =>
  induction η using Submodule.Quotient.induction_on with | H v => exact statePairing_symm α n u v
/-- Nondegeneracy of `stateSpacePairing`: if `(ξ, η)_α = 0` for all `η`, then `ξ = 0`. -/
theorem stateSpacePairing_nondegenerate {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n : ℕ)
    (ξ : stateSpace α n) (h : ∀ η : stateSpace α n, stateSpacePairing α n ξ η = 0) :
    ξ = 0 := by
  induction ξ using Submodule.Quotient.induction_on with | H u =>
  rw [Submodule.Quotient.mk_eq_zero, mem_stateRadical_iff]
  exact fun v ↦ h (Submodule.Quotient.mk v)
/-- Two-sided hom-space trace pairing `⟨u, w⟩_α` on `CobOne n m →₀ R`, extending
`(f, g) ↦ α.evalClosed (CobOne.trace f g)`. -/
@[expose] noncomputable def homTracePairing {R : Type*} [CommRing R]
    (α : PowerSeriesEval R) (n m : ℕ) :
    (CobOne n m →₀ R) →ₗ[R] (CobOne n m →₀ R) →ₗ[R] R :=
  finsuppBilinear fun f g ↦ α.evalClosed (CobOne.trace f g)
/-- Unfolding formula for `homTracePairing`. -/
theorem homTracePairing_def {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n m : ℕ) :
    homTracePairing α n m = finsuppBilinear fun f g ↦ α.evalClosed (CobOne.trace f g) := by rfl
@[simp] theorem homTracePairing_single_single {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    (n m : ℕ) (f g : CobOne n m) (a b : R) :
    homTracePairing α n m (Finsupp.single f a) (Finsupp.single g b) =
      a * b * α.evalClosed (CobOne.trace f g) := finsuppBilinear_single_single _ f a g b
/-- Symmetry of the two-sided hom-space trace pairing `⟨u, w⟩_α = ⟨w, u⟩_α`. -/
theorem homTracePairing_symm {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n m : ℕ)
    (u w : CobOne n m →₀ R) : homTracePairing α n m u w = homTracePairing α n m w u :=
  finsuppBilinear_symm _ (fun f g ↦ congrArg α.evalClosed (CobOne.trace_symm f g)) u w
/-- Invariance of `homTracePairing` under reflection `Finsupp.lmapDomain R R CobOne.refl`. -/
theorem homTracePairing_refl {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n m : ℕ)
    (u w : CobOne n m →₀ R) :
    homTracePairing α m n (Finsupp.lmapDomain R R CobOne.refl u)
      (Finsupp.lmapDomain R R CobOne.refl w) = homTracePairing α n m u w := by
  let L : (CobOne n m →₀ R) →ₗ[R] (CobOne n m →₀ R) →ₗ[R] R :=
    { toFun := fun u ↦ (homTracePairing α m n (Finsupp.lmapDomain R R CobOne.refl u)).comp
        (Finsupp.lmapDomain R R CobOne.refl)
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun w ↦ by simp [map_add]
      map_smul' := fun r u ↦ LinearMap.ext fun w ↦ by simp [map_smul] }
  have hsingle : ∀ (g : CobOne n m) (u : CobOne n m →₀ R),
      L u (Finsupp.single g 1) = homTracePairing α n m u (Finsupp.single g 1) :=
    fun g ↦ finsupp_lmap_ext ((LinearMap.flip L) (Finsupp.single g 1))
      ((LinearMap.flip (homTracePairing α n m)) (Finsupp.single g 1))
      fun f ↦ by simp [L, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, CobOne.trace_refl]
  exact finsupp_lmap_ext (L u) (homTracePairing α n m u) (fun g ↦ hsingle g u) w
/-- Isometry between `homTracePairing α n m` and `statePairing α (n + m)` under source-to-target
bending `Finsupp.lmapDomain R R CobOne.bend`. -/
theorem homTracePairing_bend {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n m : ℕ)
    (u w : CobOne n m →₀ R) :
    statePairing α (n + m) (Finsupp.lmapDomain R R CobOne.bend u)
      (Finsupp.lmapDomain R R CobOne.bend w) = homTracePairing α n m u w := by
  let L : (CobOne n m →₀ R) →ₗ[R] (CobOne n m →₀ R) →ₗ[R] R :=
    { toFun := fun u ↦ (statePairing α (n + m) (Finsupp.lmapDomain R R CobOne.bend u)).comp
        (Finsupp.lmapDomain R R CobOne.bend)
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun w ↦ by simp [map_add]
      map_smul' := fun r u ↦ LinearMap.ext fun w ↦ by simp [map_smul] }
  have hsingle : ∀ (g : CobOne n m) (u : CobOne n m →₀ R),
      L u (Finsupp.single g 1) = homTracePairing α n m u (Finsupp.single g 1) :=
    fun g ↦ finsupp_lmap_ext ((LinearMap.flip L) (Finsupp.single g 1))
      ((LinearMap.flip (homTracePairing α n m)) (Finsupp.single g 1))
      fun f ↦ by
        dsimp only [L, LinearMap.flip_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
        simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, CobOne.trace_zero_left,
          ← CobOne.trace_eq_comp_refl_bend]
  exact finsupp_lmap_ext (L u) (homTracePairing α n m u) (fun g ↦ hsingle g u) w
/-- Two-sided hom-space trace radical `K_α(n, m) = ker(⟨·, ·⟩_α) ⊆ CobOne n m →₀ R`. -/
@[expose] noncomputable def homTraceRadical {R : Type*} [CommRing R]
    (α : PowerSeriesEval R) (n m : ℕ) :
    Submodule R (CobOne n m →₀ R) := LinearMap.ker (homTracePairing α n m)
/-- Unfolding characterization of `homTraceRadical`. -/
theorem mem_homTraceRadical_iff {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n m : ℕ)
    (u : CobOne n m →₀ R) :
    u ∈ homTraceRadical α n m ↔ ∀ w : CobOne n m →₀ R, homTracePairing α n m u w = 0 := by
  rw [homTraceRadical, LinearMap.mem_ker, LinearMap.ext_iff]; rfl
/-- Basis test characterization of `homTraceRadical`. -/
theorem mem_homTraceRadical_iff_single {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n m : ℕ)
    (u : CobOne n m →₀ R) :
    u ∈ homTraceRadical α n m ↔
      ∀ g : CobOne n m, homTracePairing α n m u (Finsupp.single g 1) = 0 := by
  rw [mem_homTraceRadical_iff]
  exact ⟨fun h g ↦ h (Finsupp.single g 1),
    fun h w ↦ finsupp_lmap_ext (homTracePairing α n m u) 0 h w⟩
/-- Morphism `R`-module `Hom_{Cob_α}(n, m) = (CobOne n m →₀ R) ⧸ homTraceRadical α n m`. -/
abbrev CobAlphaHom {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n m : ℕ) : Type _ :=
  (CobOne n m →₀ R) ⧸ homTraceRadical α n m
end PairingsAndStateSpaces
/-! ### 3. Partial trace closure and two-sided categorical & monoidal congruence -/
section Congruence

/-- `R`-linear extension of reflection `CobOne.refl` to `CobOne n m →₀ R`. -/
noncomputable def freeRefl (R : Type*) [CommRing R] {n m : ℕ} :
    (CobOne n m →₀ R) →ₗ[R] (CobOne m n →₀ R) := Finsupp.lmapDomain R R CobOne.refl
@[simp] theorem freeRefl_single (R : Type*) [CommRing R] {n m : ℕ} (M : CobOne n m) (a : R) :
    freeRefl R (Finsupp.single M a) = Finsupp.single (CobOne.refl M) a := by
  simp [freeRefl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
@[simp] theorem freeRefl_freeRefl (R : Type*) [CommRing R] {n m : ℕ} (u : CobOne n m →₀ R) :
    freeRefl R (freeRefl R u) = u :=
  finsupp_lmap_ext ((freeRefl R).comp (freeRefl R)) LinearMap.id (fun _ ↦ by simp) u
/-- `R`-bilinear extension of composition `CobOne.comp` to free cobordism modules. -/
noncomputable def freeComp (R : Type*) [CommRing R] {n m p : ℕ} :
    (CobOne m p →₀ R) →ₗ[R] (CobOne n m →₀ R) →ₗ[R] (CobOne n p →₀ R) :=
  Finsupp.linearCombination R fun g ↦ Finsupp.lmapDomain R R (CobOne.comp g)
@[simp] theorem freeComp_single_single (R : Type*) [CommRing R] {n m p : ℕ}
    (g : CobOne m p) (b : R) (f : CobOne n m) (a : R) :
    freeComp R (Finsupp.single g b) (Finsupp.single f a) =
      Finsupp.single (CobOne.comp g f) (b * a) := by
  simp [freeComp, Finsupp.linearCombination_single, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul]
/-- `R`-bilinear extension of horizontal disjoint union `CobOne.tensor` to free modules. -/
noncomputable def freeTensor (R : Type*) [CommRing R] {n₁ m₁ n₂ m₂ : ℕ} :
    (CobOne n₁ m₁ →₀ R) →ₗ[R] (CobOne n₂ m₂ →₀ R) →ₗ[R]
      (CobOne (n₁ + n₂) (m₁ + m₂) →₀ R) :=
  Finsupp.linearCombination R fun M₁ ↦ Finsupp.lmapDomain R R (CobOne.tensor M₁)
@[simp] theorem freeTensor_single_single (R : Type*) [CommRing R] {n₁ m₁ n₂ m₂ : ℕ}
    (M₁ : CobOne n₁ m₁) (a : R) (M₂ : CobOne n₂ m₂) (b : R) :
    freeTensor R (Finsupp.single M₁ a) (Finsupp.single M₂ b) =
      Finsupp.single (CobOne.tensor M₁ M₂) (a * b) := by
  simp [freeTensor, Finsupp.linearCombination_single, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul]
/-- Frobenius adjunction on the left for `homTracePairing`:
`⟨g ∘ u, w⟩_α = ⟨u, refl g ∘ w⟩_α`. -/
theorem homTracePairing_freeComp_left {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    {n m p : ℕ} (g : CobOne m p →₀ R) (u : CobOne n m →₀ R) (w : CobOne n p →₀ R) :
    homTracePairing α n p (freeComp R g u) w =
      homTracePairing α n m u (freeComp R (freeRefl R g) w) := by
  have h1 : ∀ (g₀ : CobOne m p) (u₀ : CobOne n m) (w : CobOne n p →₀ R),
      homTracePairing α n p (freeComp R (Finsupp.single g₀ 1) (Finsupp.single u₀ 1)) w =
        homTracePairing α n m (Finsupp.single u₀ 1)
          (freeComp R (freeRefl R (Finsupp.single g₀ 1)) w) :=
    fun g₀ u₀ ↦ finsupp_lmap_ext
      (homTracePairing α n p (freeComp R (Finsupp.single g₀ 1) (Finsupp.single u₀ 1)))
      (homTracePairing α n m (Finsupp.single u₀ 1) ∘ₗ
        freeComp R (freeRefl R (Finsupp.single g₀ 1))) fun _ ↦ by simp [CobOne.trace_comp_left]
  have h2 : ∀ (g₀ : CobOne m p) (u : CobOne n m →₀ R) (w : CobOne n p →₀ R),
      homTracePairing α n p (freeComp R (Finsupp.single g₀ 1) u) w =
        homTracePairing α n m u (freeComp R (freeRefl R (Finsupp.single g₀ 1)) w) :=
    fun g₀ u w ↦ finsupp_lmap_ext
      ((LinearMap.flip (homTracePairing α n p)) w ∘ₗ freeComp R (Finsupp.single g₀ 1))
      ((LinearMap.flip (homTracePairing α n m)) (freeComp R (freeRefl R (Finsupp.single g₀ 1)) w))
      (fun u₀ ↦ h1 g₀ u₀ w) u
  let Rhs : (CobOne m p →₀ R) →ₗ[R] R :=
    { toFun := fun g ↦ homTracePairing α n m u (freeComp R (freeRefl R g) w)
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  exact finsupp_lmap_ext
    ((LinearMap.flip (homTracePairing α n p)) w ∘ₗ (LinearMap.flip (freeComp R)) u) Rhs
    (fun g₀ ↦ h2 g₀ u w) g
/-- Frobenius adjunction on the right for `homTracePairing`:
`⟨v ∘ f, w⟩_α = ⟨v, w ∘ refl f⟩_α`. -/
theorem homTracePairing_freeComp_right {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    {n m p : ℕ} (v : CobOne m p →₀ R) (f : CobOne n m →₀ R) (w : CobOne n p →₀ R) :
    homTracePairing α n p (freeComp R v f) w =
      homTracePairing α m p v (freeComp R w (freeRefl R f)) := by
  have h1 : ∀ (v₀ : CobOne m p) (f₀ : CobOne n m) (w : CobOne n p →₀ R),
      homTracePairing α n p (freeComp R (Finsupp.single v₀ 1) (Finsupp.single f₀ 1)) w =
        homTracePairing α m p (Finsupp.single v₀ 1)
          (freeComp R w (freeRefl R (Finsupp.single f₀ 1))) :=
    fun v₀ f₀ ↦ finsupp_lmap_ext
      (homTracePairing α n p (freeComp R (Finsupp.single v₀ 1) (Finsupp.single f₀ 1)))
      (homTracePairing α m p (Finsupp.single v₀ 1) ∘ₗ
        (LinearMap.flip (freeComp R)) (freeRefl R (Finsupp.single f₀ 1)))
      fun _ ↦ by simp [CobOne.trace_comp_right]
  have h2 : ∀ (v₀ : CobOne m p) (f : CobOne n m →₀ R) (w : CobOne n p →₀ R),
      homTracePairing α n p (freeComp R (Finsupp.single v₀ 1) f) w =
        homTracePairing α m p (Finsupp.single v₀ 1) (freeComp R w (freeRefl R f)) :=
    fun v₀ f w ↦ finsupp_lmap_ext
      ((LinearMap.flip (homTracePairing α n p)) w ∘ₗ freeComp R (Finsupp.single v₀ 1))
      (homTracePairing α m p (Finsupp.single v₀ 1) ∘ₗ freeComp R w ∘ₗ freeRefl R)
      (fun f₀ ↦ h1 v₀ f₀ w) f
  exact finsupp_lmap_ext
    ((LinearMap.flip (homTracePairing α n p)) w ∘ₗ (LinearMap.flip (freeComp R)) f)
    ((LinearMap.flip (homTracePairing α m p)) (freeComp R w (freeRefl R f)))
    (fun v₀ ↦ h2 v₀ f w) v
/-- Reflection preserves `homTraceRadical`: `u ∈ K_α(n, m) → refl u ∈ K_α(m, n)`. -/
theorem refl_mem_homTraceRadical {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m : ℕ}
    {u : CobOne n m →₀ R} (hu : u ∈ homTraceRadical α n m) :
    freeRefl R u ∈ homTraceRadical α m n := by
  rw [mem_homTraceRadical_iff] at hu ⊢; intro w; rw [← freeRefl_freeRefl R w]
  exact (homTracePairing_refl α n m u (freeRefl R w)).trans (hu (freeRefl R w))
/-- Left composition congruence: `u ∈ K_α(n, m) → g ∘ u ∈ K_α(n, p)`. -/
theorem comp_mem_homTraceRadical_left {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m p : ℕ}
    (g : CobOne m p →₀ R) {u : CobOne n m →₀ R} (hu : u ∈ homTraceRadical α n m) :
    freeComp R g u ∈ homTraceRadical α n p := by
  rw [mem_homTraceRadical_iff] at hu ⊢
  intro w; rw [homTracePairing_freeComp_left]; exact hu (freeComp R (freeRefl R g) w)
/-- Right composition congruence: `v ∈ K_α(m, p) → v ∘ f ∈ K_α(n, p)`. -/
theorem comp_mem_homTraceRadical_right {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m p : ℕ}
    {v : CobOne m p →₀ R} (hv : v ∈ homTraceRadical α m p) (f : CobOne n m →₀ R) :
    freeComp R v f ∈ homTraceRadical α n p := by
  rw [mem_homTraceRadical_iff] at hv ⊢
  intro w; rw [homTracePairing_freeComp_right]; exact hv (freeComp R w (freeRefl R f))

private def partialTraceGlue {n₁ m₁ n₂ m₂ : ℕ} :
    Equiv.Perm ((Fin n₂ ⊕ Fin m₂) ⊕ ((Fin n₁ ⊕ Fin m₁) ⊕ (Fin n₂ ⊕ Fin m₂))) :=
  Function.Involutive.toPerm
    (fun v ↦ match v with
      | Sum.inl y => Sum.inr (Sum.inr y)
      | Sum.inr (Sum.inl x) => Sum.inr (Sum.inl x)
      | Sum.inr (Sum.inr y) => Sum.inl y)
    (by rintro (y | (x | y)) <;> rfl)

private def partialTraceGluing {n₁ m₁ n₂ m₂ : ℕ} (N : CobOne n₂ m₂)
    (W : CobOne (n₁ + n₂) (m₁ + m₂)) :
    TwoInvGluing ((Fin n₂ ⊕ Fin m₂) ⊕ ((Fin n₁ ⊕ Fin m₁) ⊕ (Fin n₂ ⊕ Fin m₂))) where
  arc := Equiv.Perm.sumCongr N.arc ((CobOne.tensorBoundaryEquiv n₁ m₁ n₂ m₂).permCongr W.arc)
  arc_involutive := by rintro (y | z) <;> simp [Equiv.permCongr_apply]
  glue := partialTraceGlue; glue_involutive v := partialTraceGlue.left_inv v
  dots := Sum.elim N.dots (fun z ↦ W.dots ((CobOne.tensorBoundaryEquiv n₁ m₁ n₂ m₂).symm z))
  dots_arc := by rintro (y | z) <;> simp [Equiv.permCongr_apply]
private def partialTraceOuterEquiv {n₁ m₁ n₂ m₂ : ℕ} (N : CobOne n₂ m₂)
    (W : CobOne (n₁ + n₂) (m₁ + m₂)) : (Fin n₁ ⊕ Fin m₁) ≃ (partialTraceGluing N W).Outer where
  toFun x := ⟨Sum.inr (Sum.inl x), rfl⟩
  invFun
    | ⟨Sum.inl _, h⟩ => False.elim (by cases h)
    | ⟨Sum.inr (Sum.inl x), _⟩ => x
    | ⟨Sum.inr (Sum.inr _), h⟩ => False.elim (by cases h)
  left_inv _ := rfl; right_inv := by rintro ⟨y | (x | y), h⟩ <;> [cases h; rfl; cases h]
private noncomputable def partialTraceRight {n₁ m₁ n₂ m₂ : ℕ} (N : CobOne n₂ m₂)
    (W : CobOne (n₁ + n₂) (m₁ + m₂)) : CobOne n₁ m₁ where
  arc := (partialTraceOuterEquiv N W).symm.permCongr (partialTraceGluing N W).inducedArc
  arc_involutive x := by simp [Equiv.permCongr_apply]
  dots x := (partialTraceGluing N W).inducedDots (partialTraceOuterEquiv N W x)
  dots_arc x := by simp [Equiv.permCongr_apply]
  closedIntervals := N.closedIntervals + W.closedIntervals + (partialTraceGluing N W).newIntervals
  closedCircles := N.closedCircles + W.closedCircles + (partialTraceGluing N W).newCircles
private def localTrivialGluing {n m : ℕ} (M : CobOne n m) : TwoInvGluing (Fin n ⊕ Fin m) :=
  CobOne.trivialGluing M
@[simp] private lemma localTrivialGluing_arc {n m : ℕ} (M : CobOne n m) :
    (localTrivialGluing M).arc = M.arc := rfl
private def localSum {V₁ V₂ : Type*} (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) :
    TwoInvGluing (V₁ ⊕ V₂) := S₁.sum S₂
@[simp] private lemma localSum_arc {V₁ V₂ : Type*} (S₁ : TwoInvGluing V₁) (S₂ : TwoInvGluing V₂) :
    (localSum S₁ S₂).arc = Equiv.Perm.sumCongr S₁.arc S₂.arc := rfl
private lemma trace_tensor_left {n₁ m₁ n₂ m₂ : ℕ} (M : CobOne n₁ m₁) (N : CobOne n₂ m₂)
    (W : CobOne (n₁ + n₂) (m₁ + m₂)) :
    CobOne.trace (CobOne.tensor M N) W = CobOne.trace M (partialTraceRight N W) := by
  classical
  let P := partialTraceGluing N W; let S₀ := (CobOne.trivialGluing M).sum P
  let S := localSum (localTrivialGluing M) P
  let g₁ : Equiv.Perm
      ((Fin n₁ ⊕ Fin m₁) ⊕ ((Fin n₂ ⊕ Fin m₂) ⊕ ((Fin n₁ ⊕ Fin m₁) ⊕ (Fin n₂ ⊕ Fin m₂)))) :=
    Function.Involutive.toPerm
      (fun v ↦ match v with
        | Sum.inl x => Sum.inr (Sum.inr (Sum.inl x))
        | Sum.inr (Sum.inl y) => Sum.inr (Sum.inl y)
        | Sum.inr (Sum.inr (Sum.inl x)) => Sum.inl x
        | Sum.inr (Sum.inr (Sum.inr y)) => Sum.inr (Sum.inr (Sum.inr y)))
      (by rintro (x | (y | (x | y))) <;> rfl)
  have hg₁ : Function.Involutive g₁ := fun v ↦ g₁.left_inv v
  have hdisj : ∀ v, S₀.glue v = v ∨ g₁ v = v := by
    rintro (x | (y | (x | y))) <;>
      [exact Or.inl rfl; exact Or.inr rfl; exact Or.inl rfl; exact Or.inr rfl]
  let bStage : S₀.Outer ≃ (Fin n₁ ⊕ Fin m₁) ⊕ P.Outer :=
    ((CobOne.trivialGluing M).sumOuterEquiv P).trans
      (Equiv.sumCongr (CobOne.trivialOuterEquiv M).symm (Equiv.refl _))
  let eStage : S₀.Outer ≃ ((Fin n₁ ⊕ Fin m₁) ⊕ (Fin n₁ ⊕ Fin m₁)) :=
    bStage.trans (Equiv.sumCongr (Equiv.refl _) (partialTraceOuterEquiv N W).symm)
  have hStage_arc : ∀ u, (CobOne.traceGluing M (partialTraceRight N W)).arc (eStage u) =
      eStage ((S₀.stageTwo hg₁ hdisj).arc u) := by
    intro u; dsimp only [eStage, Equiv.trans_apply]; rw [TwoInvGluing.stageTwo_arc]
    rw [CobOne.trivial_left_sum_inducedArc M P u]; rcases bStage u with x | y
    · rfl
    · simp only [P, Equiv.sumCongr_apply, Sum.map_inr, CobOne.traceGluing_arc, partialTraceRight,
        Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  have hStage_glue : ∀ u, (CobOne.traceGluing M (partialTraceRight N W)).glue (eStage u) =
      eStage ((S₀.stageTwo hg₁ hdisj).glue u) := by
    rintro ⟨x | (y | (x | y)), hu⟩ <;> [rfl; cases hu; rfl; cases hu]
  have hStage_dots : ∀ u, (CobOne.traceGluing M (partialTraceRight N W)).dots (eStage u) =
      (S₀.stageTwo hg₁ hdisj).dots u := by
    intro u; dsimp only [eStage, Equiv.trans_apply]; rw [TwoInvGluing.stageTwo_dots]
    rw [CobOne.trivial_left_sum_inducedDots M P u]; rcases bStage u with x | y
    · rfl
    · simp only [P, Equiv.sumCongr_apply, Sum.map_inr, CobOne.traceGluing_dots, Sum.elim_inr,
        partialTraceRight, Equiv.apply_symm_apply]
  let eW := CobOne.tensorBoundaryEquiv n₁ m₁ n₂ m₂
  let eTot :
      ((Fin n₁ ⊕ Fin m₁) ⊕ ((Fin n₂ ⊕ Fin m₂) ⊕ ((Fin n₁ ⊕ Fin m₁) ⊕ (Fin n₂ ⊕ Fin m₂)))) ≃
        ((Fin (n₁ + n₂) ⊕ Fin (m₁ + m₂)) ⊕ (Fin (n₁ + n₂) ⊕ Fin (m₁ + m₂))) :=
    { toFun := fun v ↦ match v with
        | Sum.inl x => Sum.inl (eW.symm (Sum.inl x))
        | Sum.inr (Sum.inl y) => Sum.inl (eW.symm (Sum.inr y))
        | Sum.inr (Sum.inr (Sum.inl x)) => Sum.inr (eW.symm (Sum.inl x))
        | Sum.inr (Sum.inr (Sum.inr y)) => Sum.inr (eW.symm (Sum.inr y))
      invFun := fun z ↦ match z with
        | Sum.inl u => match eW u with | Sum.inl x => Sum.inl x | Sum.inr y => Sum.inr (Sum.inl y)
        | Sum.inr u => match eW u with
          | Sum.inl x => Sum.inr (Sum.inr (Sum.inl x))
          | Sum.inr y => Sum.inr (Sum.inr (Sum.inr y))
      left_inv := by rintro (x | (y | (x | y))) <;> simp [eW]
      right_inv := by rintro (u | u) <;> dsimp only <;> cases h : eW u <;> simp [← h] }
  have hdisj' : ∀ v, S.glue v = v ∨ g₁ v = v := hdisj
  have hTot_arc : ∀ v, (CobOne.traceGluing (CobOne.tensor M N) W).arc (eTot v) =
      eTot ((S.totalGluing hg₁ hdisj').arc v) := by
    rintro (x | (y | (x | y)))
    · simp [eTot, eW, CobOne.tensor_arc_apply, S, P, partialTraceGluing]
    · simp [eTot, eW, CobOne.tensor_arc_apply, S, P, partialTraceGluing]
    · rw [TwoInvGluing.totalGluing_arc]
      rcases h : W.arc (eW.symm (Sum.inl x)) with i | j
      · rcases CobOne.fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
          simp [eTot, eW, CobOne.traceGluing_arc, S, P, partialTraceGluing, h]
      · rcases CobOne.fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;>
          simp [eTot, eW, CobOne.traceGluing_arc, S, P, partialTraceGluing, h]
    · rw [TwoInvGluing.totalGluing_arc]
      rcases h : W.arc (eW.symm (Sum.inr y)) with i | j
      · rcases CobOne.fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ <;>
          simp [eTot, eW, CobOne.traceGluing_arc, S, P, partialTraceGluing, h]
      · rcases CobOne.fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩ <;>
          simp [eTot, eW, CobOne.traceGluing_arc, S, P, partialTraceGluing, h]
  have hTot_glue : ∀ v, (CobOne.traceGluing (CobOne.tensor M N) W).glue (eTot v) =
      eTot ((S.totalGluing hg₁ hdisj').glue v) := by rintro (x | (y | (x | y))) <;> rfl
  have hTot_dots : ∀ v, (CobOne.traceGluing (CobOne.tensor M N) W).dots (eTot v) =
      (S.totalGluing hg₁ hdisj').dots v := by
    rintro (x | (y | (x | y))) <;>
      · simp [CobOne.traceGluing_dots, CobOne.tensor_dots_apply, eTot, eW, S, P]; rfl
  have hStageInt : (S₀.stageTwo hg₁ hdisj).newIntervals =
      (CobOne.traceGluing M (partialTraceRight N W)).newIntervals :=
    TwoInvGluing.newIntervals_eq_of_equiv eStage hStage_arc hStage_glue hStage_dots
  have hTotInt : (S.totalGluing hg₁ hdisj').newIntervals =
      (CobOne.traceGluing (CobOne.tensor M N) W).newIntervals :=
    TwoInvGluing.newIntervals_eq_of_equiv eTot hTot_arc hTot_glue hTot_dots
  have hSInt : S₀.newIntervals = P.newIntervals := by
    have h1 : S₀.newIntervals = ((CobOne.trivialGluing M).sum P).newIntervals := rfl
    rw [h1, TwoInvGluing.newIntervals_sum,
      TwoInvGluing.newIntervals_of_glue_eq_one (S := CobOne.trivialGluing M) rfl, zero_add]
  have hInt : P.newIntervals + (CobOne.traceGluing M (partialTraceRight N W)).newIntervals =
      ((M.tensor N).traceGluing W).newIntervals := by
    rw [← hSInt, ← hStageInt, ← hTotInt]; convert S₀.newIntervals_add_stageTwo hg₁ hdisj; rfl
  have hStageCir : (S₀.stageTwo hg₁ hdisj).newCircles =
      (CobOne.traceGluing M (partialTraceRight N W)).newCircles :=
    TwoInvGluing.newCircles_eq_of_equiv eStage hStage_arc hStage_glue hStage_dots
  have hTotCir : (S.totalGluing hg₁ hdisj').newCircles =
      (CobOne.traceGluing (CobOne.tensor M N) W).newCircles :=
    TwoInvGluing.newCircles_eq_of_equiv eTot hTot_arc hTot_glue hTot_dots
  have hSCir : S₀.newCircles = P.newCircles := by
    have h1 : S₀.newCircles = ((CobOne.trivialGluing M).sum P).newCircles := rfl
    rw [h1, TwoInvGluing.newCircles_sum,
      TwoInvGluing.newCircles_of_glue_eq_one (S := CobOne.trivialGluing M) rfl, zero_add]
  have hCir : P.newCircles + (CobOne.traceGluing M (partialTraceRight N W)).newCircles =
      ((M.tensor N).traceGluing W).newCircles := by
    rw [← hSCir, ← hStageCir, ← hTotCir]; convert S₀.newCircles_add_stageTwo hg₁ hdisj; rfl
  apply CobOne.ext_zero
  · dsimp only [CobOne.trace_closedIntervals, CobOne.tensor_closedIntervals, partialTraceRight]
    rw [← hInt]; abel
  · dsimp only [CobOne.trace_closedCircles, CobOne.tensor_closedCircles, partialTraceRight]
    rw [← hCir]; abel
private def swapBoundaryEquiv (n₁ m₁ n₂ m₂ : ℕ) :
    (Fin (n₁ + n₂) ⊕ Fin (m₁ + m₂)) ≃ (Fin (n₂ + n₁) ⊕ Fin (m₂ + m₁)) :=
  Equiv.sumCongr finAddFlip finAddFlip
private def swapCob {n₁ m₁ n₂ m₂ : ℕ} (W : CobOne (n₁ + n₂) (m₁ + m₂)) :
    CobOne (n₂ + n₁) (m₂ + m₁) where
  arc := (swapBoundaryEquiv n₁ m₁ n₂ m₂).permCongr W.arc
  arc_involutive x := by simp [Equiv.permCongr_apply]
  dots x := W.dots ((swapBoundaryEquiv n₁ m₁ n₂ m₂).symm x)
  dots_arc x := by simp [Equiv.permCongr_apply]
  closedIntervals := W.closedIntervals; closedCircles := W.closedCircles
private lemma swapCob_tensor {n₁ m₁ n₂ m₂ : ℕ} (M : CobOne n₁ m₁) (N : CobOne n₂ m₂) :
    swapCob (CobOne.tensor M N) = CobOne.tensor N M := by
  let φ := swapBoundaryEquiv n₁ m₁ n₂ m₂
  let e₁ := CobOne.tensorBoundaryEquiv n₁ m₁ n₂ m₂; let e₂ := CobOne.tensorBoundaryEquiv n₂ m₂ n₁ m₁
  have hcomm : ∀ x, e₂ (φ x) = Equiv.sumComm _ _ (e₁ x) := by
    rintro (i | j)
    · rcases CobOne.fin_add_cases i with ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩
      · have h : finAddFlip (Fin.castAdd n₂ i₁) = (Fin.natAdd n₂ i₁ : Fin (n₂ + n₁)) :=
          Fin.ext (by simp)
        simp only [φ, swapBoundaryEquiv, Equiv.sumCongr_apply, Sum.map_inl, h, e₁, e₂,
          CobOne.tensorBoundaryEquiv_inl_natAdd, CobOne.tensorBoundaryEquiv_inl_castAdd,
          Equiv.sumComm_apply, Sum.swap_inl]
      · have h : finAddFlip (Fin.natAdd n₁ i₂) = (Fin.castAdd n₁ i₂ : Fin (n₂ + n₁)) :=
          Fin.ext (by simp)
        simp only [φ, swapBoundaryEquiv, Equiv.sumCongr_apply, Sum.map_inl, h, e₁, e₂,
          CobOne.tensorBoundaryEquiv_inl_castAdd, CobOne.tensorBoundaryEquiv_inl_natAdd,
          Equiv.sumComm_apply, Sum.swap_inr]
    · rcases CobOne.fin_add_cases j with ⟨j₁, rfl⟩ | ⟨j₂, rfl⟩
      · have h : finAddFlip (Fin.castAdd m₂ j₁) = (Fin.natAdd m₂ j₁ : Fin (m₂ + m₁)) :=
          Fin.ext (by simp)
        simp only [φ, swapBoundaryEquiv, Equiv.sumCongr_apply, Sum.map_inr, h, e₁, e₂,
          CobOne.tensorBoundaryEquiv_inr_natAdd, CobOne.tensorBoundaryEquiv_inr_castAdd,
          Equiv.sumComm_apply, Sum.swap_inl]
      · have h : finAddFlip (Fin.natAdd m₁ j₂) = (Fin.castAdd m₁ j₂ : Fin (m₂ + m₁)) :=
          Fin.ext (by simp)
        simp only [φ, swapBoundaryEquiv, Equiv.sumCongr_apply, Sum.map_inr, h, e₁, e₂,
          CobOne.tensorBoundaryEquiv_inr_castAdd, CobOne.tensorBoundaryEquiv_inr_natAdd,
          Equiv.sumComm_apply, Sum.swap_inr]
  ext x
  · obtain ⟨y, rfl⟩ := φ.surjective x; apply e₂.injective
    change e₂ (φ ((CobOne.tensor M N).arc (φ.symm (φ y)))) = e₂ ((CobOne.tensor N M).arc (φ y))
    rw [Equiv.symm_apply_apply, CobOne.tensor_arc_apply, CobOne.tensor_arc_apply,
      Equiv.apply_symm_apply, hcomm, Equiv.apply_symm_apply, hcomm]
    rcases e₁ y with u₁ | u₂ <;> rfl
  · obtain ⟨y, rfl⟩ := φ.surjective x
    change (CobOne.tensor M N).dots (φ.symm (φ y)) = (CobOne.tensor N M).dots (φ y)
    rw [Equiv.symm_apply_apply, CobOne.tensor_dots_apply, CobOne.tensor_dots_apply, hcomm]
    rcases e₁ y with u₁ | u₂ <;> rfl
  · simp [swapCob, add_comm]
  · simp [swapCob, add_comm]
private lemma trace_swapCob {n₁ m₁ n₂ m₂ : ℕ} (X W : CobOne (n₁ + n₂) (m₁ + m₂)) :
    CobOne.trace (swapCob X) (swapCob W) = CobOne.trace X W := by
  let φ := swapBoundaryEquiv n₁ m₁ n₂ m₂; let e := Equiv.sumCongr φ.symm φ.symm
  apply CobOne.ext_zero
  · dsimp only [CobOne.trace_closedIntervals, swapCob]
    rw [TwoInvGluing.newIntervals_eq_of_equiv (S₂ := CobOne.traceGluing X W) e
      (by rintro (x | x) <;> simp [e, φ, Equiv.permCongr_apply])
      (by rintro (x | x) <;> rfl) (by rintro (x | x) <;> rfl)]
  · dsimp only [CobOne.trace_closedCircles, swapCob]
    rw [TwoInvGluing.newCircles_eq_of_equiv (S₂ := CobOne.traceGluing X W) e
      (by rintro (x | x) <;> simp [e, φ, Equiv.permCongr_apply])
      (by rintro (x | x) <;> rfl) (by rintro (x | x) <;> rfl)]
private noncomputable def partialTraceLeft {n₁ m₁ n₂ m₂ : ℕ} (M : CobOne n₁ m₁)
    (W : CobOne (n₁ + n₂) (m₁ + m₂)) : CobOne n₂ m₂ := partialTraceRight M (swapCob W)
private lemma trace_tensor_right {n₁ m₁ n₂ m₂ : ℕ} (M : CobOne n₁ m₁) (N : CobOne n₂ m₂)
    (W : CobOne (n₁ + n₂) (m₁ + m₂)) :
    CobOne.trace (CobOne.tensor M N) W = CobOne.trace N (partialTraceLeft M W) := by
  rw [← trace_swapCob (CobOne.tensor M N) W, swapCob_tensor, trace_tensor_left]; rfl
/-- Left monoidal congruence: `u₁ ∈ K_α(n₁, m₁) → u₁ ⊗ f₂ ∈ K_α(n₁ + n₂, m₁ + m₂)`. -/
theorem tensor_mem_homTraceRadical_left {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    {n₁ m₁ n₂ m₂ : ℕ} {u₁ : CobOne n₁ m₁ →₀ R} (hu₁ : u₁ ∈ homTraceRadical α n₁ m₁)
    (f₂ : CobOne n₂ m₂ →₀ R) : freeTensor R u₁ f₂ ∈ homTraceRadical α (n₁ + n₂) (m₁ + m₂) := by
  have hbasis : ∀ (N : CobOne n₂ m₂) (W : CobOne (n₁ + n₂) (m₁ + m₂)),
      homTracePairing α (n₁ + n₂) (m₁ + m₂) (freeTensor R u₁ (Finsupp.single N 1))
        (Finsupp.single W 1) = 0 := by
    intro N W
    have hlin : ∀ u : CobOne n₁ m₁ →₀ R,
        homTracePairing α (n₁ + n₂) (m₁ + m₂) (freeTensor R u (Finsupp.single N 1))
          (Finsupp.single W 1) =
        homTracePairing α n₁ m₁ u (Finsupp.single (partialTraceRight N W) 1) :=
      finsupp_lmap_ext
        ((LinearMap.flip (homTracePairing α (n₁ + n₂) (m₁ + m₂))) (Finsupp.single W 1) ∘ₗ
          (LinearMap.flip (freeTensor R)) (Finsupp.single N 1))
        ((LinearMap.flip (homTracePairing α n₁ m₁)) (Finsupp.single (partialTraceRight N W) 1))
        fun M ↦ by simp [trace_tensor_left]
    rw [hlin u₁]; exact (mem_homTraceRadical_iff_single α n₁ m₁ u₁).mp hu₁ (partialTraceRight N W)
  rw [mem_homTraceRadical_iff_single]
  exact fun W ↦ finsupp_lmap_ext
    ((LinearMap.flip (homTracePairing α (n₁ + n₂) (m₁ + m₂))) (Finsupp.single W 1) ∘ₗ
      freeTensor R u₁) 0 (fun N ↦ hbasis N W) f₂
/-- Right monoidal congruence: `u₂ ∈ K_α(n₂, m₂) → f₁ ⊗ u₂ ∈ K_α(n₁ + n₂, m₁ + m₂)`. -/
theorem tensor_mem_homTraceRadical_right {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    {n₁ m₁ n₂ m₂ : ℕ} (f₁ : CobOne n₁ m₁ →₀ R) {u₂ : CobOne n₂ m₂ →₀ R}
    (hu₂ : u₂ ∈ homTraceRadical α n₂ m₂) :
    freeTensor R f₁ u₂ ∈ homTraceRadical α (n₁ + n₂) (m₁ + m₂) := by
  have hbasis : ∀ (M : CobOne n₁ m₁) (W : CobOne (n₁ + n₂) (m₁ + m₂)),
      homTracePairing α (n₁ + n₂) (m₁ + m₂) (freeTensor R (Finsupp.single M 1) u₂)
        (Finsupp.single W 1) = 0 := by
    intro M W
    have hlin : ∀ u : CobOne n₂ m₂ →₀ R,
        homTracePairing α (n₁ + n₂) (m₁ + m₂) (freeTensor R (Finsupp.single M 1) u)
          (Finsupp.single W 1) =
        homTracePairing α n₂ m₂ u (Finsupp.single (partialTraceLeft M W) 1) :=
      finsupp_lmap_ext
        ((LinearMap.flip (homTracePairing α (n₁ + n₂) (m₁ + m₂))) (Finsupp.single W 1) ∘ₗ
          freeTensor R (Finsupp.single M 1))
        ((LinearMap.flip (homTracePairing α n₂ m₂)) (Finsupp.single (partialTraceLeft M W) 1))
        fun N ↦ by simp [trace_tensor_right]
    rw [hlin u₂]; exact (mem_homTraceRadical_iff_single α n₂ m₂ u₂).mp hu₂ (partialTraceLeft M W)
  rw [mem_homTraceRadical_iff_single]
  exact fun W ↦ finsupp_lmap_ext
    ((LinearMap.flip (homTracePairing α (n₁ + n₂) (m₁ + m₂))) (Finsupp.single W 1) ∘ₗ
      (LinearMap.flip (freeTensor R)) u₂) 0 (fun M ↦ hbasis M W) f₁

end Congruence

/-! ### 4. Universal `R`-linear category `CobAlpha`, bending isomorphism, and truncation laws -/

namespace CobAlpha

/-- Class `[M] ∈ CobAlphaHom α n m` of a dotted 1-cobordism `M : CobOne n m`. -/
noncomputable def mk {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m : ℕ}
    (M : CobOne n m) : CobAlphaHom α n m := Submodule.Quotient.mk (Finsupp.single M 1)
/-- Unfolding formula for `CobAlpha.mk`. -/
theorem mk_def {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m : ℕ} (M : CobOne n m) :
    mk α M = Submodule.Quotient.mk (Finsupp.single M 1) := by rfl
/-- Identity morphism `[id n] ∈ CobAlphaHom α n n`. -/
noncomputable def id {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n : ℕ) :
    CobAlphaHom α n n := mk α (CobOne.id n)
/-- Unfolding formula for `CobAlpha.id`. -/
theorem id_def {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n : ℕ) :
    id α n = mk α (CobOne.id n) := by rfl
/-- Free precomposition map into the quotient hom-space `CobAlphaHom α n p`. -/
noncomputable def freeCompTo {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    {n m p : ℕ} (g : CobOne m p →₀ R) : (CobOne n m →₀ R) →ₗ[R] CobAlphaHom α n p where
  toFun u := Submodule.Quotient.mk (freeComp R g u)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
/-- Descended composition map `CobAlphaHom α n m →ₗ[R] CobAlphaHom α n p` for fixed `g`. -/
noncomputable def freeCompLinToFun {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    (n m p : ℕ) (g : CobOne m p →₀ R) : CobAlphaHom α n m →ₗ[R] CobAlphaHom α n p :=
  (homTraceRadical α n m).liftQ (freeCompTo α g)
    (fun _ hu ↦ (Submodule.Quotient.mk_eq_zero _).mpr (comp_mem_homTraceRadical_left α g hu))
/-- Bilinear precomposition map before descending in the left argument. -/
noncomputable def freeCompLin {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    (n m p : ℕ) : (CobOne m p →₀ R) →ₗ[R] CobAlphaHom α n m →ₗ[R] CobAlphaHom α n p :=
  LinearMap.mk₂ R (fun g f ↦ freeCompLinToFun α n m p g f)
    (fun g₁ g₂ f ↦ by
      induction f using Submodule.Quotient.induction_on with | H u =>
      change Submodule.Quotient.mk (freeComp R (g₁ + g₂) u) =
        Submodule.Quotient.mk (freeComp R g₁ u) + Submodule.Quotient.mk (freeComp R g₂ u)
      simp)
    (fun r g f ↦ by
      induction f using Submodule.Quotient.induction_on with | H u =>
      change Submodule.Quotient.mk (freeComp R (r • g) u) =
        r • Submodule.Quotient.mk (freeComp R g u)
      simp)
    (fun g f₁ f₂ ↦ map_add (freeCompLinToFun α n m p g) f₁ f₂)
    (fun r g f ↦ map_smul (freeCompLinToFun α n m p g) r f)
/-- `R`-bilinear composition
`CobAlpha.comp α : CobAlphaHom α m p →ₗ[R] CobAlphaHom α n m →ₗ[R] CobAlphaHom α n p`. -/
noncomputable def comp {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m p : ℕ} :
    CobAlphaHom α m p →ₗ[R] CobAlphaHom α n m →ₗ[R] CobAlphaHom α n p :=
  (homTraceRadical α m p).liftQ (freeCompLin α n m p)
    (fun v hv ↦ LinearMap.ext fun f ↦ by
      induction f using Submodule.Quotient.induction_on with | H u =>
      exact (Submodule.Quotient.mk_eq_zero _).mpr (comp_mem_homTraceRadical_right α hv u))
private lemma comp_mk_free {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m p : ℕ}
    (v : CobOne m p →₀ R) (u : CobOne n m →₀ R) :
    comp α (Submodule.Quotient.mk v) (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (freeComp R v u) := by rfl
@[simp] theorem comp_mk_mk {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m p : ℕ}
    (g : CobOne m p) (f : CobOne n m) :
    comp α (mk α g) (mk α f) = mk α (CobOne.comp g f) := by
  rw [mk_def, mk_def, comp_mk_free]; simp [mk_def]
/-- Left identity law in `CobAlpha`. -/
@[simp] theorem id_comp {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m : ℕ}
    (f : CobAlphaHom α n m) : comp α (id α m) f = f := by
  induction f using Submodule.Quotient.induction_on with | H u =>
  have hfree : freeComp R (Finsupp.single (CobOne.id m) 1) u = u :=
    finsupp_lmap_ext (freeComp R (Finsupp.single (CobOne.id m) 1)) LinearMap.id
      (fun _ ↦ by simp) u
  rw [id_def, mk_def, comp_mk_free, hfree]
/-- Right identity law in `CobAlpha`. -/
@[simp] theorem comp_id {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m : ℕ}
    (f : CobAlphaHom α n m) : comp α f (id α n) = f := by
  induction f using Submodule.Quotient.induction_on with | H u =>
  have hfree : freeComp R u (Finsupp.single (CobOne.id n) 1) = u :=
    finsupp_lmap_ext ((LinearMap.flip (freeComp R)) (Finsupp.single (CobOne.id n) 1)) LinearMap.id
      (fun _ ↦ by simp) u
  rw [id_def, mk_def, comp_mk_free, hfree]
/-- Associativity of composition in `CobAlpha`. -/
theorem comp_assoc {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m p q : ℕ}
    (h : CobAlphaHom α p q) (g : CobAlphaHom α m p) (f : CobAlphaHom α n m) :
    comp α (comp α h g) f = comp α h (comp α g f) := by
  induction h using Submodule.Quotient.induction_on with | H w =>
  induction g using Submodule.Quotient.induction_on with | H v =>
  induction f using Submodule.Quotient.induction_on with | H u =>
  have hfree : freeComp R (freeComp R w v) u = freeComp R w (freeComp R v u) := by
    have h1 : ∀ (w₀ : CobOne p q) (v₀ : CobOne m p) (u : CobOne n m →₀ R),
        freeComp R (freeComp R (Finsupp.single w₀ 1) (Finsupp.single v₀ 1)) u =
          freeComp R (Finsupp.single w₀ 1) (freeComp R (Finsupp.single v₀ 1) u) :=
      fun w₀ v₀ ↦ finsupp_lmap_ext
        (freeComp R (freeComp R (Finsupp.single w₀ 1) (Finsupp.single v₀ 1)))
        (freeComp R (Finsupp.single w₀ 1) ∘ₗ freeComp R (Finsupp.single v₀ 1))
        fun _ ↦ by simp [CobOne.comp_assoc]
    have h2 : ∀ (w₀ : CobOne p q) (v : CobOne m p →₀ R) (u : CobOne n m →₀ R),
        freeComp R (freeComp R (Finsupp.single w₀ 1) v) u =
          freeComp R (Finsupp.single w₀ 1) (freeComp R v u) :=
      fun w₀ v u ↦ finsupp_lmap_ext
        ((LinearMap.flip (freeComp R)) u ∘ₗ freeComp R (Finsupp.single w₀ 1))
        (freeComp R (Finsupp.single w₀ 1) ∘ₗ (LinearMap.flip (freeComp R)) u)
        (fun v₀ ↦ h1 w₀ v₀ u) v
    exact finsupp_lmap_ext
      ((LinearMap.flip (freeComp R)) u ∘ₗ (LinearMap.flip (freeComp R)) v)
      (LinearMap.flip (freeComp R) (freeComp R v u)) (fun w₀ ↦ h2 w₀ v u) w
  simp only [comp_mk_free, hfree]
/-- Free tensor product map into the quotient hom-space `CobAlphaHom α (n₁ + n₂) (m₁ + m₂)`. -/
noncomputable def freeTensorTo {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    {n₁ m₁ n₂ m₂ : ℕ} (u₁ : CobOne n₁ m₁ →₀ R) :
    (CobOne n₂ m₂ →₀ R) →ₗ[R] CobAlphaHom α (n₁ + n₂) (m₁ + m₂) where
  toFun u₂ := Submodule.Quotient.mk (freeTensor R u₁ u₂)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
/-- Descended tensor product map `CobAlphaHom α n₂ m₂ →ₗ[R] CobAlphaHom α (n₁ + n₂) (m₁ + m₂)`. -/
noncomputable def freeTensorLinToFun {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    (n₁ m₁ n₂ m₂ : ℕ) (u₁ : CobOne n₁ m₁ →₀ R) :
    CobAlphaHom α n₂ m₂ →ₗ[R] CobAlphaHom α (n₁ + n₂) (m₁ + m₂) :=
  (homTraceRadical α n₂ m₂).liftQ (freeTensorTo α u₁)
    (fun _ hu₂ ↦ (Submodule.Quotient.mk_eq_zero _).mpr (tensor_mem_homTraceRadical_right α u₁ hu₂))
/-- Bilinear tensor product map before descending in the left argument. -/
noncomputable def freeTensorLin {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    (n₁ m₁ n₂ m₂ : ℕ) :
    (CobOne n₁ m₁ →₀ R) →ₗ[R] CobAlphaHom α n₂ m₂ →ₗ[R] CobAlphaHom α (n₁ + n₂) (m₁ + m₂) :=
  LinearMap.mk₂ R (fun u₁ f₂ ↦ freeTensorLinToFun α n₁ m₁ n₂ m₂ u₁ f₂)
    (fun u₁ u₁' f₂ ↦ by
      induction f₂ using Submodule.Quotient.induction_on with | H u₂ =>
      change Submodule.Quotient.mk (freeTensor R (u₁ + u₁') u₂) =
        Submodule.Quotient.mk (freeTensor R u₁ u₂) + Submodule.Quotient.mk (freeTensor R u₁' u₂)
      simp)
    (fun r u₁ f₂ ↦ by
      induction f₂ using Submodule.Quotient.induction_on with | H u₂ =>
      change Submodule.Quotient.mk (freeTensor R (r • u₁) u₂) =
        r • Submodule.Quotient.mk (freeTensor R u₁ u₂)
      simp)
    (fun u₁ f₂ f₂' ↦ map_add (freeTensorLinToFun α n₁ m₁ n₂ m₂ u₁) f₂ f₂')
    (fun r u₁ f₂ ↦ map_smul (freeTensorLinToFun α n₁ m₁ n₂ m₂ u₁) r f₂)
/-- `R`-bilinear horizontal disjoint union `CobAlpha.tensor α` on `CobAlphaHom`. -/
noncomputable def tensor {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n₁ m₁ n₂ m₂ : ℕ} :
    CobAlphaHom α n₁ m₁ →ₗ[R] CobAlphaHom α n₂ m₂ →ₗ[R] CobAlphaHom α (n₁ + n₂) (m₁ + m₂) :=
  (homTraceRadical α n₁ m₁).liftQ (freeTensorLin α n₁ m₁ n₂ m₂)
    (fun u₁ hu₁ ↦ LinearMap.ext fun f₂ ↦ by
      induction f₂ using Submodule.Quotient.induction_on with | H u₂ =>
      exact (Submodule.Quotient.mk_eq_zero _).mpr (tensor_mem_homTraceRadical_left α hu₁ u₂))
private lemma tensor_mk_free {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n₁ m₁ n₂ m₂ : ℕ}
    (u₁ : CobOne n₁ m₁ →₀ R) (u₂ : CobOne n₂ m₂ →₀ R) :
    tensor α (Submodule.Quotient.mk u₁) (Submodule.Quotient.mk u₂) =
      Submodule.Quotient.mk (freeTensor R u₁ u₂) := by rfl
@[simp] theorem tensor_mk_mk {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n₁ m₁ n₂ m₂ : ℕ}
    (M₁ : CobOne n₁ m₁) (M₂ : CobOne n₂ m₂) :
    tensor α (mk α M₁) (mk α M₂) = mk α (CobOne.tensor M₁ M₂) := by
  rw [mk_def, mk_def, tensor_mk_free]; simp [mk_def]
/-- Tensoring identity morphisms in `CobAlpha` yields `CobAlpha.id α (n₁ + n₂)`. -/
@[simp] theorem id_tensor_id {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n₁ n₂ : ℕ) :
    tensor α (id α n₁) (id α n₂) = id α (n₁ + n₂) := by simp [id]
/-- Right monoidal unit law in `CobAlpha`: `tensor α f (id α 0) = f`. -/
@[simp] theorem tensor_id_zero {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m : ℕ}
    (f : CobAlphaHom α n m) : tensor α f (id α 0) = f := by
  induction f using Submodule.Quotient.induction_on with | H u =>
  have hfree : freeTensor R u (Finsupp.single (CobOne.id 0) 1) = u :=
    finsupp_lmap_ext ((LinearMap.flip (freeTensor R)) (Finsupp.single (CobOne.id 0) 1))
      LinearMap.id (fun M ↦ by rw [LinearMap.flip_apply, freeTensor_single_single,
        CobOne.tensor_id_zero, mul_one]; rfl) u
  rw [id_def, mk_def, tensor_mk_free, hfree]
/-- Monoidal interchange law in `CobAlpha`. -/
theorem tensor_comp_tensor {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    {n₁ m₁ p₁ n₂ m₂ p₂ : ℕ} (g₁ : CobAlphaHom α m₁ p₁) (f₁ : CobAlphaHom α n₁ m₁)
    (g₂ : CobAlphaHom α m₂ p₂) (f₂ : CobAlphaHom α n₂ m₂) :
    comp α (tensor α g₁ g₂) (tensor α f₁ f₂) = tensor α (comp α g₁ f₁) (comp α g₂ f₂) := by
  induction g₁ using Submodule.Quotient.induction_on with | H vg₁ =>
  induction f₁ using Submodule.Quotient.induction_on with | H uf₁ =>
  induction g₂ using Submodule.Quotient.induction_on with | H vg₂ =>
  induction f₂ using Submodule.Quotient.induction_on with | H uf₂ =>
  have hfree : freeComp R (freeTensor R vg₁ vg₂) (freeTensor R uf₁ uf₂) =
      freeTensor R (freeComp R vg₁ uf₁) (freeComp R vg₂ uf₂) := by
    have h1 : ∀ (g₁₀ : CobOne m₁ p₁) (f₁₀ : CobOne n₁ m₁) (g₂₀ : CobOne m₂ p₂)
        (uf₂ : CobOne n₂ m₂ →₀ R),
        freeComp R (freeTensor R (Finsupp.single g₁₀ 1) (Finsupp.single g₂₀ 1))
          (freeTensor R (Finsupp.single f₁₀ 1) uf₂) =
        freeTensor R (freeComp R (Finsupp.single g₁₀ 1) (Finsupp.single f₁₀ 1))
          (freeComp R (Finsupp.single g₂₀ 1) uf₂) := fun g₁₀ f₁₀ g₂₀ ↦ finsupp_lmap_ext
      (freeComp R (freeTensor R (Finsupp.single g₁₀ 1) (Finsupp.single g₂₀ 1)) ∘ₗ
        freeTensor R (Finsupp.single f₁₀ 1))
      (freeTensor R (freeComp R (Finsupp.single g₁₀ 1) (Finsupp.single f₁₀ 1)) ∘ₗ
        freeComp R (Finsupp.single g₂₀ 1)) fun _ ↦ by simp [CobOne.tensor_comp_tensor]
    have h2 : ∀ (g₁₀ : CobOne m₁ p₁) (f₁₀ : CobOne n₁ m₁) (vg₂ : CobOne m₂ p₂ →₀ R)
        (uf₂ : CobOne n₂ m₂ →₀ R),
        freeComp R (freeTensor R (Finsupp.single g₁₀ 1) vg₂)
          (freeTensor R (Finsupp.single f₁₀ 1) uf₂) =
        freeTensor R (freeComp R (Finsupp.single g₁₀ 1) (Finsupp.single f₁₀ 1))
          (freeComp R vg₂ uf₂) := fun g₁₀ f₁₀ vg₂ uf₂ ↦ finsupp_lmap_ext
      ((LinearMap.flip (freeComp R)) (freeTensor R (Finsupp.single f₁₀ 1) uf₂) ∘ₗ
        freeTensor R (Finsupp.single g₁₀ 1))
      (freeTensor R (freeComp R (Finsupp.single g₁₀ 1) (Finsupp.single f₁₀ 1)) ∘ₗ
        (LinearMap.flip (freeComp R)) uf₂) (fun g₂₀ ↦ h1 g₁₀ f₁₀ g₂₀ uf₂) vg₂
    have h3 : ∀ (g₁₀ : CobOne m₁ p₁) (uf₁ : CobOne n₁ m₁ →₀ R) (vg₂ : CobOne m₂ p₂ →₀ R)
        (uf₂ : CobOne n₂ m₂ →₀ R),
        freeComp R (freeTensor R (Finsupp.single g₁₀ 1) vg₂) (freeTensor R uf₁ uf₂) =
          freeTensor R (freeComp R (Finsupp.single g₁₀ 1) uf₁) (freeComp R vg₂ uf₂) :=
      fun g₁₀ uf₁ vg₂ uf₂ ↦ finsupp_lmap_ext
        (freeComp R (freeTensor R (Finsupp.single g₁₀ 1) vg₂) ∘ₗ
          (LinearMap.flip (freeTensor R)) uf₂) ((LinearMap.flip (freeTensor R)) (freeComp R vg₂ uf₂)
        ∘ₗ freeComp R (Finsupp.single g₁₀ 1)) (fun f₁₀ ↦ h2 g₁₀ f₁₀ vg₂ uf₂) uf₁
    exact finsupp_lmap_ext ((LinearMap.flip (freeComp R)) (freeTensor R uf₁ uf₂) ∘ₗ
      (LinearMap.flip (freeTensor R)) vg₂) ((LinearMap.flip (freeTensor R)) (freeComp R vg₂ uf₂) ∘ₗ
      (LinearMap.flip (freeComp R)) uf₁) (fun g₁₀ ↦ h3 g₁₀ uf₁ vg₂ uf₂) vg₁
  simp only [comp_mk_free, tensor_mk_free, hfree]
/-- `R`-linear reflection anti-involution
`CobAlpha.refl α : CobAlphaHom α n m →ₗ[R] CobAlphaHom α m n`. -/
noncomputable def refl {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m : ℕ} :
    CobAlphaHom α n m →ₗ[R] CobAlphaHom α m n :=
  (homTraceRadical α n m).liftQ ((homTraceRadical α m n).mkQ.comp (freeRefl R))
    (fun _ hu ↦ (Submodule.Quotient.mk_eq_zero _).mpr (refl_mem_homTraceRadical α hu))
private lemma refl_mk_free {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m : ℕ}
    (u : CobOne n m →₀ R) :
    refl α (Submodule.Quotient.mk u) = Submodule.Quotient.mk (freeRefl R u) := by rfl
@[simp] theorem refl_mk {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m : ℕ}
    (M : CobOne n m) : refl α (mk α M) = mk α (CobOne.refl M) := by
  rw [mk_def, refl_mk_free]; simp [mk_def]
@[simp] theorem refl_refl {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m : ℕ}
    (f : CobAlphaHom α n m) : refl α (refl α f) = f := by
  induction f using Submodule.Quotient.induction_on with | H u =>
  simp only [refl_mk_free, freeRefl_freeRefl]
@[simp] theorem refl_id {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n : ℕ) :
    refl α (id α n) = id α n := by simp [id]
theorem refl_comp {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n m p : ℕ}
    (g : CobAlphaHom α m p) (f : CobAlphaHom α n m) :
    refl α (comp α g f) = comp α (refl α f) (refl α g) := by
  induction g using Submodule.Quotient.induction_on with | H v =>
  induction f using Submodule.Quotient.induction_on with | H u =>
  have hfree : freeRefl R (freeComp R v u) = freeComp R (freeRefl R u) (freeRefl R v) := by
    have h1 : ∀ (v₀ : CobOne m p) (u : CobOne n m →₀ R),
        freeRefl R (freeComp R (Finsupp.single v₀ 1) u) =
          freeComp R (freeRefl R u) (freeRefl R (Finsupp.single v₀ 1)) :=
      fun v₀ ↦ finsupp_lmap_ext (freeRefl R ∘ₗ freeComp R (Finsupp.single v₀ 1))
        ((LinearMap.flip (freeComp R)) (freeRefl R (Finsupp.single v₀ 1)) ∘ₗ freeRefl R)
        fun _ ↦ by simp [CobOne.refl_comp]
    exact finsupp_lmap_ext (freeRefl R ∘ₗ (LinearMap.flip (freeComp R)) u)
      (freeComp R (freeRefl R u) ∘ₗ freeRefl R) (fun v₀ ↦ h1 v₀ u) v
  simp only [comp_mk_free, refl_mk_free, hfree]
theorem refl_tensor {R : Type*} [CommRing R] (α : PowerSeriesEval R) {n₁ m₁ n₂ m₂ : ℕ}
    (f₁ : CobAlphaHom α n₁ m₁) (f₂ : CobAlphaHom α n₂ m₂) :
    refl α (tensor α f₁ f₂) = tensor α (refl α f₁) (refl α f₂) := by
  induction f₁ using Submodule.Quotient.induction_on with | H u₁ =>
  induction f₂ using Submodule.Quotient.induction_on with | H u₂ =>
  have hfree : freeRefl R (freeTensor R u₁ u₂) = freeTensor R (freeRefl R u₁) (freeRefl R u₂) := by
    have h1 : ∀ (M₁ : CobOne n₁ m₁) (u₂ : CobOne n₂ m₂ →₀ R),
        freeRefl R (freeTensor R (Finsupp.single M₁ 1) u₂) =
          freeTensor R (freeRefl R (Finsupp.single M₁ 1)) (freeRefl R u₂) :=
      fun M₁ ↦ finsupp_lmap_ext (freeRefl R ∘ₗ freeTensor R (Finsupp.single M₁ 1))
        (freeTensor R (freeRefl R (Finsupp.single M₁ 1)) ∘ₗ freeRefl R)
        fun _ ↦ by simp [CobOne.refl_tensor]
    exact finsupp_lmap_ext (freeRefl R ∘ₗ (LinearMap.flip (freeTensor R)) u₂)
      ((LinearMap.flip (freeTensor R)) (freeRefl R u₂) ∘ₗ freeRefl R)
      (fun M₁ ↦ h1 M₁ u₂) u₁
  simp only [tensor_mk_free, refl_mk_free, hfree]
lemma homTracePairing_eq_zero_of_mem_right {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    (n m : ℕ) (u : CobOne n m →₀ R) {w : CobOne n m →₀ R} (hw : w ∈ homTraceRadical α n m) :
    homTracePairing α n m u w = 0 := by
  rw [homTracePairing_symm]; exact (mem_homTraceRadical_iff α n m w).mp hw u
/-- Descended nondegenerate `R`-bilinear hom-space trace pairing
`CobAlphaHom α n m →ₗ[R] CobAlphaHom α n m →ₗ[R] R`. -/
noncomputable def homPairing {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n m : ℕ) :
    CobAlphaHom α n m →ₗ[R] CobAlphaHom α n m →ₗ[R] R :=
  (homTraceRadical α n m).liftQ
    { toFun := fun u ↦ (homTraceRadical α n m).liftQ (homTracePairing α n m u)
        (fun _ hw ↦ homTracePairing_eq_zero_of_mem_right α n m u hw)
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun η ↦ by
        induction η using Submodule.Quotient.induction_on with | H w =>
        change homTracePairing α n m (u₁ + u₂) w =
          homTracePairing α n m u₁ w + homTracePairing α n m u₂ w
        simp
      map_smul' := fun r u ↦ LinearMap.ext fun η ↦ by
        induction η using Submodule.Quotient.induction_on with | H w =>
        change homTracePairing α n m (r • u) w = r * homTracePairing α n m u w
        simp }
    (fun u hu ↦ LinearMap.ext fun η ↦ by
      induction η using Submodule.Quotient.induction_on with | H w =>
      exact (mem_homTraceRadical_iff α n m u).mp hu w)
@[simp] theorem homPairing_mk_mk {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n m : ℕ)
    (u w : CobOne n m →₀ R) :
    homPairing α n m (Submodule.Quotient.mk u) (Submodule.Quotient.mk w) =
      homTracePairing α n m u w := by rfl
theorem homPairing_symm {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n m : ℕ)
    (ξ η : CobAlphaHom α n m) : homPairing α n m ξ η = homPairing α n m η ξ := by
  induction ξ using Submodule.Quotient.induction_on with | H u =>
  induction η using Submodule.Quotient.induction_on with | H w =>
  exact homTracePairing_symm α n m u w
theorem homPairing_refl {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n m : ℕ)
    (ξ η : CobAlphaHom α n m) :
    homPairing α m n (refl α ξ) (refl α η) = homPairing α n m ξ η := by
  induction ξ using Submodule.Quotient.induction_on with | H u =>
  induction η using Submodule.Quotient.induction_on with | H w =>
  exact homTracePairing_refl α n m u w
theorem homPairing_nondegenerate {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n m : ℕ)
    (ξ : CobAlphaHom α n m) (h : ∀ η : CobAlphaHom α n m, homPairing α n m ξ η = 0) : ξ = 0 := by
  induction ξ using Submodule.Quotient.induction_on with | H u =>
  rw [Submodule.Quotient.mk_eq_zero, mem_homTraceRadical_iff]
  exact fun w ↦ h (Submodule.Quotient.mk w)
/-- Free-module `R`-linear equivalence induced by source-to-target bending `CobOne.bend`. -/
noncomputable def freeBendEquiv (R : Type*) [CommRing R] (n m : ℕ) :
    (CobOne n m →₀ R) ≃ₗ[R] (CobOne 0 (n + m) →₀ R) := Finsupp.domLCongr CobOne.bend
private lemma freeBendEquiv_apply (R : Type*) [CommRing R] (n m : ℕ) (u : CobOne n m →₀ R) :
    freeBendEquiv R n m u = Finsupp.lmapDomain R R CobOne.bend u :=
  finsupp_lmap_ext (freeBendEquiv R n m).toLinearMap (Finsupp.lmapDomain R R CobOne.bend)
    (fun _ ↦ by simp [freeBendEquiv, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]) u
lemma map_homTraceRadical_freeBendEquiv {R : Type*} [CommRing R]
    (α : PowerSeriesEval R) (n m : ℕ) :
    (homTraceRadical α n m).map (freeBendEquiv R n m).toLinearMap = stateRadical α (n + m) := by
  ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  refine ⟨?_, fun hv ↦ ⟨(freeBendEquiv R n m).symm v, ?_, (freeBendEquiv R n m).apply_symm_apply v⟩⟩
  · rintro ⟨u, hu, rfl⟩; rw [mem_stateRadical_iff]; intro w
    rw [← (freeBendEquiv R n m).apply_symm_apply w, freeBendEquiv_apply, freeBendEquiv_apply,
      homTracePairing_bend]; exact (mem_homTraceRadical_iff α n m u).mp hu _
  · rw [mem_homTraceRadical_iff]; intro w
    rw [← homTracePairing_bend, ← freeBendEquiv_apply, ← freeBendEquiv_apply,
      (freeBendEquiv R n m).apply_symm_apply]; exact (mem_stateRadical_iff α (n + m) v).mp hv _
/-- Canonical `R`-linear bending isomorphism `CobAlphaHom α n m ≃ₗ[R] stateSpace α (n + m)`. -/
noncomputable def bendIso {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n m : ℕ) :
    CobAlphaHom α n m ≃ₗ[R] stateSpace α (n + m) :=
  Submodule.Quotient.equiv (homTraceRadical α n m) (stateRadical α (n + m))
    (freeBendEquiv R n m) (map_homTraceRadical_freeBendEquiv α n m)
@[simp] theorem bendIso_mk {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n m : ℕ)
    (M : CobOne n m) :
    bendIso α n m (mk α M) = Submodule.Quotient.mk (Finsupp.single (CobOne.bend M) 1) := by
  simp [bendIso, mk, freeBendEquiv_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
/-- `bendIso` intertwines `homPairing` on `CobAlphaHom α n m` with `stateSpacePairing` on
`stateSpace α (n + m)`. -/
theorem stateSpacePairing_bendIso {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n m : ℕ)
    (ξ η : CobAlphaHom α n m) :
    stateSpacePairing α (n + m) (bendIso α n m ξ) (bendIso α n m η) = homPairing α n m ξ η := by
  induction ξ using Submodule.Quotient.induction_on with | H u =>
  induction η using Submodule.Quotient.induction_on with | H w =>
  simp only [bendIso, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_coe,
    stateSpacePairing_mk_mk, homPairing_mk_mk]
  rw [freeBendEquiv_apply, freeBendEquiv_apply, homTracePairing_bend]
private lemma bend_zero_left (n : ℕ) (M : CobOne 0 n) :
    CobOne.recast rfl (Nat.zero_add n) (CobOne.bend M) = M := by
  have hpt : ∀ j : Fin n, ((finCongr rfl).sumCongr (finCongr (Nat.zero_add n))).symm (Sum.inr j) =
      CobOne.bendBoundaryEquiv 0 n (Sum.inr j) := by
    intro j; change Sum.inr ((finCongr (Nat.zero_add n)).symm j) = Sum.inr (Fin.natAdd 0 j)
    congr 1; ext; simp
  ext x
  · rcases x with k | j
    · exact Fin.elim0 k
    · apply (CobOne.bendBoundaryEquiv 0 n).injective
      change CobOne.bendBoundaryEquiv 0 n
        (((finCongr rfl).sumCongr (finCongr (Nat.zero_add n))).permCongr (CobOne.bend M).arc
          (Sum.inr j)) = CobOne.bendBoundaryEquiv 0 n (M.arc (Sum.inr j))
      rw [Equiv.permCongr_apply, hpt, CobOne.bend_arc_apply, Equiv.symm_apply_apply]
      rcases M.arc (Sum.inr j) with k' | j'
      · exact Fin.elim0 k'
      · rw [← hpt j', Equiv.apply_symm_apply]; exact (hpt j').symm
  · rcases x with k | j
    · exact Fin.elim0 k
    · change (CobOne.bend M).dots
        (((finCongr rfl).sumCongr (finCongr (Nat.zero_add n))).symm (Sum.inr j)) =
        M.dots (Sum.inr j)
      rw [hpt, CobOne.bend_dots_apply, Equiv.symm_apply_apply]
  · rfl
  · rfl
/-- Free-module `R`-linear equivalence induced by `CobOne.recast rfl hn`. -/
noncomputable def freeRecastEquiv (R : Type*) [CommRing R] {n₁ n₂ : ℕ} (hn : n₁ = n₂) :
    (CobOne 0 n₁ →₀ R) ≃ₗ[R] (CobOne 0 n₂ →₀ R) := Finsupp.domLCongr (CobOne.recast rfl hn)
lemma map_stateRadical_freeRecastEquiv {R : Type*} [CommRing R]
    (α : PowerSeriesEval R) {n₁ n₂ : ℕ} (hn : n₁ = n₂) :
    (stateRadical α n₁).map (freeRecastEquiv R hn).toLinearMap = stateRadical α n₂ := by
  subst hn; have hid : freeRecastEquiv R rfl = LinearEquiv.refl R (CobOne 0 n₁ →₀ R) :=
    LinearEquiv.ext fun u ↦ finsupp_lmap_ext (freeRecastEquiv R rfl).toLinearMap LinearMap.id
      (fun _ ↦ by simp [freeRecastEquiv]) u
  rw [hid]; exact Submodule.map_id _
/-- Canonical `R`-linear transport equivalence `stateSpace α n₁ ≃ₗ[R] stateSpace α n₂` induced by
`CobOne.recast rfl hn` along an equality `hn : n₁ = n₂`. -/
noncomputable def stateSpaceRecast {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) : stateSpace α n₁ ≃ₗ[R] stateSpace α n₂ :=
  Submodule.Quotient.equiv (stateRadical α n₁) (stateRadical α n₂)
    (freeRecastEquiv R hn) (map_stateRadical_freeRecastEquiv α hn)
/-- On empty source `n = 0`, `bendIso α 0 n` followed by `stateSpaceRecast α (Nat.zero_add n)`
agrees with the canonical quotient identification `Submodule.quotEquivOfEq`. -/
theorem bendIso_zero_left {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n : ℕ) :
    (bendIso α 0 n).trans (stateSpaceRecast α (Nat.zero_add n)) =
      Submodule.quotEquivOfEq (homTraceRadical α 0 n) (stateRadical α n) rfl := by
  refine LinearEquiv.ext fun ξ ↦ ?_
  induction ξ using Submodule.Quotient.induction_on with | H u =>
  simp only [LinearEquiv.trans_apply, bendIso, stateSpaceRecast, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply]; congr 1
  exact finsupp_lmap_ext ((freeRecastEquiv R (Nat.zero_add n)).toLinearMap.comp
    (freeBendEquiv R 0 n).toLinearMap) LinearMap.id
    (fun M ↦ by simp [freeBendEquiv, freeRecastEquiv, bend_zero_left]) u

/-! ### 5. Closed-component scalar factorization and dot-truncation laws -/

private lemma trace_eq_tensor_closedPart {n m : ℕ} (M W : CobOne n m) :
    CobOne.trace M W = CobOne.tensor M.closedPart (CobOne.trace M.openPart W) := by
  apply CobOne.ext_zero
  · change M.closedIntervals + W.closedIntervals + (CobOne.traceGluing M.openPart W).newIntervals =
      M.closedIntervals + (0 + W.closedIntervals + (CobOne.traceGluing M.openPart W).newIntervals)
    simp [add_assoc]
  · change M.closedCircles + W.closedCircles + (CobOne.traceGluing M.openPart W).newCircles =
      M.closedCircles + (0 + W.closedCircles + (CobOne.traceGluing M.openPart W).newCircles)
    simp [add_assoc]
/-- **Closed-component scalar factorization** in `CobAlphaHom`:
`[M] = α(M_closed) • [M_open]`. -/
theorem mk_eq_evalClosed_smul_openPart {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    {n m : ℕ} (M : CobOne n m) : mk α M = α.evalClosed M.closedPart • mk α M.openPart := by
  rw [mk_def, mk_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    mem_homTraceRadical_iff_single]
  intro W; simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    homTracePairing_single_single, smul_eq_mul, one_mul,
    trace_eq_tensor_closedPart M W, α.evalClosed_tensor, sub_self]
end CobAlpha
/-- **Closed-component scalar factorization** in `stateSpace α n`. -/
theorem stateSpace_mk_eq_evalClosed_smul_openPart {R : Type*} [CommRing R]
    (α : PowerSeriesEval R) {n : ℕ} (M : CobOne 0 n) :
    (Submodule.Quotient.mk (Finsupp.single M 1) : stateSpace α n) =
      α.evalClosed M.closedPart • Submodule.Quotient.mk (Finsupp.single M.openPart 1) :=
  CobAlpha.mk_eq_evalClosed_smul_openPart α M
namespace CobAlpha
/-- Open cobordisms (`c₀ = c₁ = 0`) span `CobAlphaHom α n m` over `R`. -/
theorem span_openPart_eq_top {R : Type*} [CommRing R] (α : PowerSeriesEval R) (n m : ℕ) :
    Submodule.span R (Set.range fun M : {M : CobOne n m //
      M.closedIntervals = 0 ∧ M.closedCircles = 0} ↦ mk α M.1) = ⊤ := by
  rw [eq_top_iff]; rintro ξ _
  induction ξ using Submodule.Quotient.induction_on with | H u =>
  induction u using Finsupp.induction with
  | zero => simp
  | single_add M a u _ _ ih =>
    rw [Submodule.Quotient.mk_add]; refine Submodule.add_mem _ ?_ (ih trivial)
    have hM : (Submodule.Quotient.mk (Finsupp.single M a) : CobAlphaHom α n m) =
        (a * α.evalClosed M.closedPart) • mk α M.openPart := by
      rw [← mul_one a, ← smul_eq_mul a 1, ← Finsupp.smul_single, Submodule.Quotient.mk_smul,
        ← mk_def, mk_eq_evalClosed_smul_openPart α M]; simp only [smul_eq_mul, mul_one, mul_smul]
    rw [hM]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨M.openPart, rfl, rfl⟩, rfl⟩)
/-- **Dot-truncation vanishing** in `CobAlphaHom`: if `β_k = γ_k = 0` for all `k ≥ d`, then any
cobordism with a closed component or boundary arc carrying `≥ d` dots vanishes in `CobAlphaHom`. -/
theorem mk_eq_zero_of_exists_dots_ge {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    {d : ℕ} (hβ : ∀ k ≥ d, PowerSeries.coeff k α.intervals = 0)
    (hγ : ∀ k ≥ d, PowerSeries.coeff k α.circles = 0) {n m : ℕ} (M : CobOne n m)
    (hM : (∃ k ≥ d, M.closedIntervals k ≠ 0 ∨ M.closedCircles k ≠ 0) ∨
      (∃ x : Fin n ⊕ Fin m, d ≤ M.dots x)) : mk α M = 0 := by
  rw [mk_def, Submodule.Quotient.mk_eq_zero, mem_homTraceRadical_iff_single]
  intro W; simp only [homTracePairing_single_single, one_mul]
  rcases hM with ⟨k, hk, hclosed⟩ | ⟨x, hdots⟩
  · rcases hclosed with hi | hc
    · rw [PowerSeriesEval.evalClosed_eq_prodFinsuppPow,
        prodFinsuppPow_eq_zero_of_pos (fun k ↦ PowerSeries.coeff k α.intervals)
          (CobOne.trace M W).closedIntervals _ (hβ k hk), zero_mul]
      simp only [CobOne.trace_closedIntervals, Finsupp.add_apply]; omega
    · rw [PowerSeriesEval.evalClosed_eq_prodFinsuppPow,
        prodFinsuppPow_eq_zero_of_pos (fun k ↦ PowerSeries.coeff k α.circles)
          (CobOne.trace M W).closedCircles _ (hγ k hk), mul_zero]
      simp only [CobOne.trace_closedCircles, Finsupp.add_apply]; omega
  · let S := CobOne.traceGluing M W; let xM : (Fin n ⊕ Fin m) ⊕ (Fin n ⊕ Fin m) := Sum.inl x
    let c : S.Comp := Quotient.mk S.compSetoid xM
    have hno_outer : ¬ S.hasOuter c := by
      rw [S.hasOuter_def]; rintro ⟨v, _, hgv⟩; rcases v with u | u <;> cases hgv
    have hsub : ({xM, S.arc xM} : Finset ((Fin n ⊕ Fin m) ⊕ (Fin n ⊕ Fin m))) ⊆ S.compFinset c := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact S.mem_compFinset_mk xM
      · exact S.arc_mem_compFinset (S.mem_compFinset_mk xM)
    have hinv₁ : ∀ v ∈ ({xM, S.arc xM} : Finset ((Fin n ⊕ Fin m) ⊕ (Fin n ⊕ Fin m))),
        S.arc v ∈ ({xM, S.arc xM} : Finset ((Fin n ⊕ Fin m) ⊕ (Fin n ⊕ Fin m))) := by
      rintro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl; exacts [Or.inr rfl, Or.inl (S.arc_apply_arc _)]
    have hinv₂ : ∀ v ∈ S.compFinset c \ {xM, S.arc xM},
        S.arc v ∈ S.compFinset c \ {xM, S.arc xM} := by
      intro v hv; rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv ⊢
      refine ⟨S.arc_mem_compFinset hv.1, fun h1 ↦ hv.2.2 ?_, fun h2 ↦ hv.2.1 (S.arc.injective h2)⟩
      rw [← h1, S.arc_apply_arc]
    have hge : d ≤ S.compDots c := by
      have hunion : S.compDots c =
          S.arcDotSum ({xM, S.arc xM} ∪ (S.compFinset c \ {xM, S.arc xM})) := by
        rw [S.compDots_def, Finset.union_sdiff_of_subset hsub]
      rw [hunion, S.arcDotSum_union Finset.disjoint_sdiff hinv₁ hinv₂, S.arcDotSum_pair]
      have hdots_xM : S.dots xM = M.dots x := rfl; omega
    set k₁ := S.compDots c
    by_cases hinner : S.hasInner c
    · have hci : S.isClosedInterval c := (S.isClosedInterval_def c).mpr ⟨hno_outer, hinner⟩
      have hpos : 1 ≤ S.newIntervals k₁ := by
        rw [S.newIntervals_apply]
        exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci, rfl⟩⟩
      rw [PowerSeriesEval.evalClosed_eq_prodFinsuppPow,
        prodFinsuppPow_eq_zero_of_pos (fun k ↦ PowerSeries.coeff k α.intervals)
          (CobOne.trace M W).closedIntervals _ (hβ k₁ hge), zero_mul]
      change 1 ≤ M.closedIntervals k₁ + W.closedIntervals k₁ + S.newIntervals k₁; omega
    · have hcc : S.isClosedCircle c := (S.isClosedCircle_def c).mpr ⟨hno_outer, hinner⟩
      have hpos : 1 ≤ S.newCircles k₁ := by
        rw [S.newCircles_apply]
        exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcc, rfl⟩⟩
      rw [PowerSeriesEval.evalClosed_eq_prodFinsuppPow,
        prodFinsuppPow_eq_zero_of_pos (fun k ↦ PowerSeries.coeff k α.circles)
          (CobOne.trace M W).closedCircles _ (hγ k₁ hge), mul_zero]
      change 1 ≤ M.closedCircles k₁ + W.closedCircles k₁ + S.newCircles k₁; omega
end CobAlpha
/-- **Dot-truncation vanishing** in `stateSpace α n`. -/
theorem stateSpace_mk_eq_zero_of_exists_dots_ge {R : Type*} [CommRing R]
    (α : PowerSeriesEval R) {d : ℕ} (hβ : ∀ k ≥ d, PowerSeries.coeff k α.intervals = 0)
    (hγ : ∀ k ≥ d, PowerSeries.coeff k α.circles = 0) {n : ℕ} (M : CobOne 0 n)
    (hM : (∃ k ≥ d, M.closedIntervals k ≠ 0 ∨ M.closedCircles k ≠ 0) ∨
      (∃ x : Fin 0 ⊕ Fin n, d ≤ M.dots x)) :
    (Submodule.Quotient.mk (Finsupp.single M 1) : stateSpace α n) = 0 :=
  CobAlpha.mk_eq_zero_of_exists_dots_ge α hβ hγ M hM
namespace CobAlpha
/-- Open cobordisms whose boundary arcs all carry `< d` dots span `CobAlphaHom α n m` over `R`
when `β_k = γ_k = 0` for all `k ≥ d`. -/
theorem span_bounded_openPart_eq_top {R : Type*} [CommRing R] (α : PowerSeriesEval R)
    {d : ℕ} (hβ : ∀ k ≥ d, PowerSeries.coeff k α.intervals = 0)
    (hγ : ∀ k ≥ d, PowerSeries.coeff k α.circles = 0) (n m : ℕ) :
    Submodule.span R (Set.range fun M : {M : CobOne n m //
      M.closedIntervals = 0 ∧ M.closedCircles = 0 ∧ ∀ x, M.dots x < d} ↦ mk α M.1) = ⊤ := by
  rw [eq_top_iff]; rintro ξ _
  have hopen := span_openPart_eq_top α n m; rw [eq_top_iff] at hopen
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy)
    (fun r _ _ hx ↦ Submodule.smul_mem _ r hx) (hopen (Submodule.mem_top : ξ ∈ ⊤))
  rintro _ ⟨⟨M, hci, hcc⟩, rfl⟩; dsimp only
  by_cases hlt : ∀ x : Fin n ⊕ Fin m, M.dots x < d
  · exact Submodule.subset_span ⟨⟨M, hci, hcc, hlt⟩, rfl⟩
  · push Not at hlt
    rw [mk_eq_zero_of_exists_dots_ge α hβ hγ M (Or.inr hlt)]; exact Submodule.zero_mem _

end CobAlpha

/-! ### 6. Polynomial truncation and single-endpoint state spaces -/

section SingleEndpointExample

/-- Linear polynomial evaluation `α = (β₀ + β₁ T, γ₀ + γ₁ T)` over `R`. -/
noncomputable def PowerSeriesEval.linear {R : Type*} [CommRing R] (β₀ β₁ γ₀ γ₁ : R) :
    PowerSeriesEval R where
  intervals := PowerSeries.mk fun k ↦ if k = 0 then β₀ else if k = 1 then β₁ else 0
  circles := PowerSeries.mk fun k ↦ if k = 0 then γ₀ else if k = 1 then γ₁ else 0
@[simp] theorem PowerSeriesEval.linear_intervals_coeff_zero {R : Type*} [CommRing R]
    (β₀ β₁ γ₀ γ₁ : R) :
    PowerSeries.coeff 0 (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁).intervals = β₀ := by
  simp [PowerSeriesEval.linear]
@[simp] theorem PowerSeriesEval.linear_intervals_coeff_one {R : Type*} [CommRing R]
    (β₀ β₁ γ₀ γ₁ : R) :
    PowerSeries.coeff 1 (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁).intervals = β₁ := by
  simp [PowerSeriesEval.linear]
@[simp] theorem PowerSeriesEval.linear_intervals_coeff_of_two_le {R : Type*} [CommRing R]
    (β₀ β₁ γ₀ γ₁ : R) {k : ℕ} (hk : 2 ≤ k) :
    PowerSeries.coeff k (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁).intervals = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  simp [PowerSeriesEval.linear, hk0, hk1]
@[simp] theorem PowerSeriesEval.linear_circles_coeff_zero {R : Type*} [CommRing R]
    (β₀ β₁ γ₀ γ₁ : R) :
    PowerSeries.coeff 0 (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁).circles = γ₀ := by
  simp [PowerSeriesEval.linear]
@[simp] theorem PowerSeriesEval.linear_circles_coeff_one {R : Type*} [CommRing R]
    (β₀ β₁ γ₀ γ₁ : R) :
    PowerSeries.coeff 1 (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁).circles = γ₁ := by
  simp [PowerSeriesEval.linear]
@[simp] theorem PowerSeriesEval.linear_circles_coeff_of_two_le {R : Type*} [CommRing R]
    (β₀ β₁ γ₀ γ₁ : R) {k : ℕ} (hk : 2 ≤ k) :
    PowerSeries.coeff k (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁).circles = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  simp [PowerSeriesEval.linear, hk0, hk1]
/-- Every open closed cobordism in `CobOne 0 0` equals `CobOne.id 0`. -/
theorem CobOne.eq_id_zero_of_open (M : CobOne 0 0) (hci : M.closedIntervals = 0)
    (hcc : M.closedCircles = 0) : M = CobOne.id 0 := CobOne.ext_zero hci hcc
private lemma linearIndependent_singleton_of_ne_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {v : V} (hv : v ≠ 0) : LinearIndependent K ![v] := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_; fin_cases i
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.cons_val_zero] at hc
  by_contra hc0; have hc0' : c 0 ≠ 0 := hc0
  exact hv (by calc v = (c 0)⁻¹ • (c 0 • v) := by rw [inv_smul_smul₀ hc0']
    _ = 0 := by rw [hc, smul_zero])
private lemma finrank_eq_of_linearIndependent_span {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {k : ℕ} (v : Fin k → V) (hli : LinearIndependent K v)
    (hspan : Submodule.span K (Set.range v) = ⊤) : Module.finrank K V = k := by
  let b : Module.Basis (Fin k) K V := Module.Basis.mk hli (le_of_eq hspan.symm)
  simpa [Module.finrank, Cardinal.toNat_lift] using (congrArg Cardinal.toNat b.mk_eq_rank).symm
/-- On `n = 0` over a field `K`, `stateSpace α 0` has dimension `1` with basis `[id 0]`. -/
theorem stateSpace_zero_finrank_linear {K : Type*} [Field K] (α : PowerSeriesEval K) :
    Module.finrank K (stateSpace α 0) = 1 := by
  let e₀ : stateSpace α 0 := Submodule.Quotient.mk (Finsupp.single (CobOne.id 0) 1)
  have htrace : CobOne.trace (CobOne.id 0) (CobOne.id 0) = CobOne.id 0 := by
    rw [CobOne.trace_zero_left, CobOne.refl_id, CobOne.id_comp]
  have hpair : stateSpacePairing α 0 e₀ e₀ = 1 := by simp [e₀, htrace]
  have hne : e₀ ≠ 0 := by intro h0; rw [h0, map_zero] at hpair; exact zero_ne_one hpair
  have hspan : Submodule.span K (Set.range ![e₀]) = ⊤ := by
    rw [eq_top_iff]; rintro ξ _
    have hopen : Submodule.span K
        (Set.range fun M : {M : CobOne 0 0 // M.closedIntervals = 0 ∧ M.closedCircles = 0} ↦
          (Submodule.Quotient.mk (Finsupp.single M.1 1) : stateSpace α 0)) = ⊤ :=
      CobAlpha.span_openPart_eq_top α 0 0
    rw [eq_top_iff] at hopen
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy)
      (fun r _ _ hx ↦ Submodule.smul_mem _ r hx) (hopen (Submodule.mem_top : ξ ∈ ⊤))
    rintro _ ⟨⟨M, hci, hcc⟩, rfl⟩
    have hM : M = CobOne.id 0 := CobOne.eq_id_zero_of_open M hci hcc
    subst hM; exact Submodule.subset_span ⟨0, rfl⟩
  exact finrank_eq_of_linearIndependent_span ![e₀]
    (linearIndependent_singleton_of_ne_zero hne) hspan
/-- Single 1-arc cobordism `CobOne.oneArc k : CobOne 0 1` carrying `k` dots. -/
@[expose] def CobOne.oneArc (k : ℕ) : CobOne 0 1 where
  arc := 1; arc_involutive _ := rfl; dots _ := k; dots_arc _ := rfl
  closedIntervals := 0; closedCircles := 0
/-- Unfolding formula for `CobOne.oneArc`. -/
theorem CobOne.oneArc_def (k : ℕ) :
    CobOne.oneArc k = ⟨1, fun _ ↦ rfl, fun _ ↦ k, fun _ ↦ rfl, 0, 0⟩ := rfl
@[simp] theorem CobOne.oneArc_arc (k : ℕ) : (CobOne.oneArc k).arc = 1 := rfl
@[simp] theorem CobOne.oneArc_dots (k : ℕ) (x : Fin 0 ⊕ Fin 1) :
    (CobOne.oneArc k).dots x = k := rfl
@[simp] theorem CobOne.oneArc_closedIntervals (k : ℕ) :
    (CobOne.oneArc k).closedIntervals = 0 := rfl
@[simp] theorem CobOne.oneArc_closedCircles (k : ℕ) :
    (CobOne.oneArc k).closedCircles = 0 := rfl
/-- Every open cobordism in `CobOne 0 1` is a single dotted 1-arc `CobOne.oneArc k`. -/
theorem CobOne.eq_oneArc_of_open (M : CobOne 0 1) (hci : M.closedIntervals = 0)
    (hcc : M.closedCircles = 0) : M = CobOne.oneArc (M.dots (Sum.inr 0)) := by
  ext x
  · rcases x with k | j
    · exact Fin.elim0 k
    · fin_cases j; rcases h : M.arc (Sum.inr 0) with k' | j'
      · exact Fin.elim0 k'
      · fin_cases j'; exact h
  · rcases x with k | j
    · exact Fin.elim0 k
    · fin_cases j; rfl
  · exact DFunLike.congr_fun hci x
  · exact DFunLike.congr_fun hcc x
/-- Gluing two dotted 1-arcs `CobOne.oneArc i` and `CobOne.oneArc j` produces one `(i + j)`-dotted
closed interval and zero closed circles. -/
theorem CobOne.trace_oneArc_oneArc (i j : ℕ) :
    CobOne.trace (CobOne.oneArc i) (CobOne.oneArc j) =
      ⟨1, fun _ ↦ rfl, 0, fun _ ↦ rfl, Finsupp.single (i + j) 1, 0⟩ := by
  let e : Bool ≃ ((Fin 0 ⊕ Fin 1) ⊕ (Fin 0 ⊕ Fin 1)) :=
    { toFun := fun b ↦ if b then Sum.inr (Sum.inr 0) else Sum.inl (Sum.inr 0)
      invFun := fun v ↦ match v with
        | Sum.inl (Sum.inl k) => Fin.elim0 k | Sum.inl (Sum.inr _) => false
        | Sum.inr (Sum.inl k) => Fin.elim0 k | Sum.inr (Sum.inr _) => true
      left_inv := fun b ↦ by cases b <;> rfl
      right_inv := by
        rintro ((k | a) | (k | a)) <;>
          [exact Fin.elim0 k; fin_cases a; exact Fin.elim0 k; fin_cases a] <;> rfl }
  apply CobOne.ext_zero
  · dsimp only [CobOne.trace_closedIntervals, CobOne.oneArc_closedIntervals]
    rw [← TwoInvGluing.newIntervals_eq_of_equiv (S₁ := TwoInvGluing.gluedOneArcs i j) e
      (by rintro b; cases b <;> rfl) (by rintro b; cases b <;> rfl)
      (by rintro b; cases b <;> rfl), TwoInvGluing.newIntervals_gluedOneArcs]; simp
  · dsimp only [CobOne.trace_closedCircles, CobOne.oneArc_closedCircles]
    rw [← TwoInvGluing.newCircles_eq_of_equiv (S₁ := TwoInvGluing.gluedOneArcs i j) e
      (by rintro b; cases b <;> rfl) (by rintro b; cases b <;> rfl)
      (by rintro b; cases b <;> rfl), TwoInvGluing.newCircles_gluedOneArcs]; simp
/-- Evaluation of the trace pairing between `CobOne.oneArc i` and `CobOne.oneArc j`. -/
@[simp] theorem PowerSeriesEval.evalClosed_trace_oneArc {R : Type*} [CommRing R]
    (α : PowerSeriesEval R) (i j : ℕ) :
    α.evalClosed (CobOne.trace (CobOne.oneArc i) (CobOne.oneArc j)) =
      PowerSeries.coeff (i + j) α.intervals := by
  rw [CobOne.trace_oneArc_oneArc, PowerSeriesEval.evalClosed_eq_prodFinsuppPow,
    prodFinsuppPow_single_one, prodFinsuppPow_zero, mul_one]
/-- Gram matrix entry `(e₀, e₀)_α = β₀` for `α = (β₀ + β₁ T, γ₀ + γ₁ T)`. -/
theorem stateSpace_one_gram_zero_zero {R : Type*} [CommRing R] (β₀ β₁ γ₀ γ₁ : R) :
    stateSpacePairing (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁) 1
      (Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 0) 1))
      (Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 0) 1)) = β₀ := by simp
/-- Gram matrix entry `(e₀, e₁)_α = β₁` for `α = (β₀ + β₁ T, γ₀ + γ₁ T)`. -/
theorem stateSpace_one_gram_zero_one {R : Type*} [CommRing R] (β₀ β₁ γ₀ γ₁ : R) :
    stateSpacePairing (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁) 1
      (Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 0) 1))
      (Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 1) 1)) = β₁ := by simp
/-- Gram matrix entry `(e₁, e₀)_α = β₁` for `α = (β₀ + β₁ T, γ₀ + γ₁ T)`. -/
theorem stateSpace_one_gram_one_zero {R : Type*} [CommRing R] (β₀ β₁ γ₀ γ₁ : R) :
    stateSpacePairing (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁) 1
      (Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 1) 1))
      (Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 0) 1)) = β₁ := by simp
/-- Gram matrix entry `(e₁, e₁)_α = 0` for `α = (β₀ + β₁ T, γ₀ + γ₁ T)`. -/
theorem stateSpace_one_gram_one_one {R : Type*} [CommRing R] (β₀ β₁ γ₀ γ₁ : R) :
    stateSpacePairing (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁) 1
      (Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 1) 1))
      (Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 1) 1)) = 0 := by simp
/-- Spanning of `stateSpace (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁) 1` by `[e₀]` and `[e₁]`. -/
theorem stateSpace_one_span_linear {R : Type*} [CommRing R] (β₀ β₁ γ₀ γ₁ : R) :
    Submodule.span R
      ({(Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 0) 1) :
          stateSpace (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁) 1),
        Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 1) 1)} :
        Set (stateSpace (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁) 1)) = ⊤ := by
  let α := PowerSeriesEval.linear β₀ β₁ γ₀ γ₁; rw [eq_top_iff]; rintro ξ _
  have hbnd : Submodule.span R (Set.range fun M : {M : CobOne 0 1 //
      M.closedIntervals = 0 ∧ M.closedCircles = 0 ∧ ∀ x, M.dots x < 2} ↦
      (Submodule.Quotient.mk (Finsupp.single M.1 1) : stateSpace α 1)) = ⊤ :=
    CobAlpha.span_bounded_openPart_eq_top α
      (fun _ hk ↦ PowerSeriesEval.linear_intervals_coeff_of_two_le β₀ β₁ γ₀ γ₁ hk)
      (fun _ hk ↦ PowerSeriesEval.linear_circles_coeff_of_two_le β₀ β₁ γ₀ γ₁ hk) 0 1
  rw [eq_top_iff] at hbnd; refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy)
    (fun r _ _ hx ↦ Submodule.smul_mem _ r hx) (hbnd (Submodule.mem_top : ξ ∈ ⊤))
  rintro _ ⟨⟨M, hci, hcc, hlt⟩, rfl⟩; dsimp only
  have hM : M = CobOne.oneArc (M.dots (Sum.inr 0)) := CobOne.eq_oneArc_of_open M hci hcc
  have hd : M.dots (Sum.inr 0) < 2 := hlt (Sum.inr 0)
  rw [hM]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hd) with h0 | h1
  · rw [h0]; exact Submodule.subset_span (Set.mem_insert _ _)
  · rw [h1]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
private lemma stateSpace_one_eq_zero_of_pair {R : Type*} [CommRing R] (β₀ β₁ γ₀ γ₁ : R)
    (x : stateSpace (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁) 1)
    (hx₀ : stateSpacePairing (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁) 1 x
      (Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 0) 1)) = 0)
    (hx₁ : stateSpacePairing (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁) 1 x
      (Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 1) 1)) = 0) : x = 0 := by
  let α := PowerSeriesEval.linear β₀ β₁ γ₀ γ₁
  refine stateSpacePairing_nondegenerate α 1 x fun η ↦ ?_
  have hspan := stateSpace_one_span_linear β₀ β₁ γ₀ γ₁; rw [eq_top_iff] at hspan
  refine Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz ↦ by simp [hy, hz])
    (fun r y _ hy ↦ by simp [hy]) (hspan (Submodule.mem_top : η ∈ ⊤))
  rintro z hz; rcases hz with rfl | rfl; exacts [hx₀, hx₁]
/-- Over a field `K`, `([e₀], [e₁])` is `K`-linearly independent in `stateSpace α 1`
(and hence a `K`-basis) if and only if `β₁ ≠ 0`. -/
theorem stateSpace_one_linearIndependent_iff {K : Type*} [Field K] (β₀ β₁ γ₀ γ₁ : K) :
    LinearIndependent K
      ![(Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 0) 1) :
          stateSpace (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁) 1),
        Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 1) 1)] ↔ β₁ ≠ 0 := by
  let α := PowerSeriesEval.linear β₀ β₁ γ₀ γ₁
  let e₀ : stateSpace α 1 := Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 0) 1)
  let e₁ : stateSpace α 1 := Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 1) 1)
  refine ⟨fun hli hβ₁ ↦ ?_, fun hβ₁ ↦ ?_⟩
  · have he₁_zero : e₁ = 0 :=
      stateSpace_one_eq_zero_of_pair β₀ β₁ γ₀ γ₁ e₁ (by simp [e₁, α, hβ₁]) (by simp [e₁, α])
    have hcomb : (![0, 1] : Fin 2 → K) 0 • e₀ + (![0, 1] : Fin 2 → K) 1 • e₁ = 0 := by
      simp [he₁_zero]
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hli ![0, 1]
      (by rw [Fin.sum_univ_two]; exact hcomb) 1)
  · refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    rw [Fin.sum_univ_two] at hc; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    change c 0 • e₀ + c 1 • e₁ = 0 at hc
    have hp₁ : stateSpacePairing α 1 (c 0 • e₀ + c 1 • e₁) e₁ = 0 := by
      rw [hc, map_zero, LinearMap.zero_apply]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      e₀, e₁, α, stateSpace_one_gram_zero_one, stateSpace_one_gram_one_one, mul_zero,
      add_zero] at hp₁
    have hc₀ : c 0 = 0 := (mul_eq_zero.mp hp₁).resolve_right hβ₁
    have hp₀ : stateSpacePairing α 1 (c 0 • e₀ + c 1 • e₁) e₀ = 0 := by
      rw [hc, map_zero, LinearMap.zero_apply]
    simp only [hc₀, zero_smul, zero_add, map_smul, LinearMap.smul_apply, smul_eq_mul,
      e₁, e₀, α, stateSpace_one_gram_one_zero] at hp₀
    have hc₁ : c 1 = 0 := (mul_eq_zero.mp hp₀).resolve_right hβ₁
    intro i; fin_cases i <;> assumption
/-- When `β₁ ≠ 0` over a field `K`, `Module.finrank K (stateSpace α 1) = 2`. -/
theorem stateSpace_one_finrank_of_ne_zero {K : Type*} [Field K] (β₀ β₁ γ₀ γ₁ : K)
    (hβ₁ : β₁ ≠ 0) : Module.finrank K (stateSpace (PowerSeriesEval.linear β₀ β₁ γ₀ γ₁) 1) = 2 := by
  let α := PowerSeriesEval.linear β₀ β₁ γ₀ γ₁
  let v : Fin 2 → stateSpace α 1 :=
    ![Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 0) 1),
      Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 1) 1)]
  have hrange : Set.range v = {v 0, v 1} := by ext x; simp [Fin.exists_fin_two, eq_comm]
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    rw [hrange]; exact stateSpace_one_span_linear β₀ β₁ γ₀ γ₁
  exact finrank_eq_of_linearIndependent_span v
    ((stateSpace_one_linearIndependent_iff β₀ β₁ γ₀ γ₁).mpr hβ₁) hspan
/-- When `β₁ = 0` and `β₀ ≠ 0` over a field `K`, `[e₁] = 0` and
`Module.finrank K (stateSpace α 1) = 1`. -/
theorem stateSpace_one_finrank_of_eq_zero {K : Type*} [Field K] (β₀ γ₀ γ₁ : K)
    (hβ₀ : β₀ ≠ 0) : Module.finrank K (stateSpace (PowerSeriesEval.linear β₀ 0 γ₀ γ₁) 1) = 1 := by
  let α := PowerSeriesEval.linear β₀ 0 γ₀ γ₁
  let e₀ : stateSpace α 1 := Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 0) 1)
  let e₁ : stateSpace α 1 := Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 1) 1)
  have he₁_zero : e₁ = 0 :=
    stateSpace_one_eq_zero_of_pair β₀ (0 : K) γ₀ γ₁ e₁ (by simp [e₁, α]) (by simp [e₁, α])
  have hpair₀ : stateSpacePairing α 1 e₀ e₀ = β₀ := by simp [e₀, α]
  have hne₀ : e₀ ≠ 0 := by intro h0; rw [h0, map_zero] at hpair₀; exact hβ₀ hpair₀.symm
  have hspan : Submodule.span K (Set.range ![e₀]) = ⊤ := by
    rw [eq_top_iff]; rintro ξ _
    have hspan₂ := stateSpace_one_span_linear β₀ (0 : K) γ₀ γ₁; rw [eq_top_iff] at hspan₂
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun x y _ _ hx hy ↦ Submodule.add_mem _ hx hy)
      (fun r x _ hx ↦ Submodule.smul_mem _ r hx) (hspan₂ (Submodule.mem_top : ξ ∈ ⊤))
    rintro z hz; rcases hz with rfl | rfl
    · exact Submodule.subset_span ⟨0, rfl⟩
    · change e₁ ∈ _; rw [he₁_zero]; exact Submodule.zero_mem _
  exact finrank_eq_of_linearIndependent_span ![e₀]
    (linearIndependent_singleton_of_ne_zero hne₀) hspan
/-- When `β₀ = β₁ = 0`, `stateSpace (PowerSeriesEval.linear 0 0 γ₀ γ₁) 1` is trivial. -/
theorem stateSpace_one_subsingleton_of_zero {R : Type*} [CommRing R] (γ₀ γ₁ : R) :
    Subsingleton (stateSpace (PowerSeriesEval.linear 0 0 γ₀ γ₁) 1) := by
  let α := PowerSeriesEval.linear 0 0 γ₀ γ₁
  let e₀ : stateSpace α 1 := Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 0) 1)
  let e₁ : stateSpace α 1 := Submodule.Quotient.mk (Finsupp.single (CobOne.oneArc 1) 1)
  have he₀ : e₀ = 0 :=
    stateSpace_one_eq_zero_of_pair (0 : R) 0 γ₀ γ₁ e₀ (by simp [e₀, α]) (by simp [e₀, α])
  have he₁ : e₁ = 0 :=
    stateSpace_one_eq_zero_of_pair (0 : R) 0 γ₀ γ₁ e₁ (by simp [e₁, α]) (by simp [e₁, α])
  have hspan := stateSpace_one_span_linear (0 : R) 0 γ₀ γ₁
  have hzero : ∀ ζ : stateSpace α 1, ζ = 0 := by
    intro ζ; rw [eq_top_iff] at hspan
    refine Submodule.span_induction ?_ rfl (fun x y _ _ hx hy ↦ by simp [hx, hy])
      (fun r x _ hx ↦ by simp [hx]) (hspan (Submodule.mem_top : ζ ∈ ⊤))
    rintro z hz; rcases hz with rfl | rfl; exacts [he₀, he₁]
  exact ⟨fun ξ η ↦ by rw [hzero ξ, hzero η]⟩

end SingleEndpointExample

end PaperLib.DottedCobordism
