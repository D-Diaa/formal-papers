/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Clifford Actions, Commutant, and the Berline–Getzler–Vergne Clifford Filtration

Under standard Lean axioms, algebraic theory of Clifford module actions on a real vector space
`S`, the Clifford
commutant `End_Cl(S)`, the Berline–Getzler–Vergne Clifford filtration `F^k End(S)`, lifting
skew-adjoint endomorphisms of the tangent space to degree-2 Clifford endomorphisms, equivariance
under intertwining linear equivalences, and closure under interval integration.

## Main declarations

- `TauCeti.IsCliffordAction`, `TauCeti.isCliffordAction_iff_sq`,
  `TauCeti.IsCliffordAction.commutator_mul_right`: Clifford action predicate and commutator identity
  for quadratic Clifford elements.
- `TauCeti.cliffordCommutant`, `TauCeti.cliffordFiltration`, `TauCeti.cliffordFiltration_mono`,
  `TauCeti.mul_mem_cliffordFiltration`: Clifford commutant subalgebra and multiplicative filtration.
- `TauCeti.cliffordEndOfSkew`, `TauCeti.commutator_cliffordEndOfSkew_eq`,
  `TauCeti.mem_cliffordFiltration_two_of_commutator_eq`: canonical lift of skew-adjoint tangent
  endomorphisms into degree `≤ 2` Clifford endomorphisms and characterization of operators with
  curvature-type Clifford commutators.
- `TauCeti.conj_mem_cliffordCommutant`, `TauCeti.conj_mem_cliffordFiltration`: conjugation
  equivariance under intertwining equivalences.
- `TauCeti.intervalIntegral_mem_cliffordFiltration`: closure of each filtration level under
  interval integration in finite dimensions.
- `TauCeti.quaternionCliffordAction`, `TauCeti.isCliffordAction_quaternionCliffordAction`,
  `TauCeti.quaternionCliffordAction_single_zero_notMem_zero`,
  `TauCeti.quaternionCliffordAction_mul_single_notMem_one`: nontriviality and strictness witnesses
  on `Quaternion ℝ`.
-/

public section

noncomputable section

open Finset Module
open scoped InnerProductSpace

namespace TauCeti

/-! ### 1. Clifford action predicate and commutator identities -/

section CliffordAction

variable {T S : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [AddCommGroup S] [Module ℝ S]

/-- A real-linear map `c : T →ₗ[ℝ] Module.End ℝ S` is a Clifford action if it satisfies the
Clifford anticommutation relation `c u * c v + c v * c u = (-2 ⟪u, v⟫) • 1` for all `u, v : T`. -/
def IsCliffordAction (c : T →ₗ[ℝ] Module.End ℝ S) : Prop :=
  ∀ u v : T, c u * c v + c v * c u = (-2 * ⟪u, v⟫_ℝ) • (1 : Module.End ℝ S)

/-- Definitional unfolding of `TauCeti.IsCliffordAction`. -/
theorem isCliffordAction_def (c : T →ₗ[ℝ] Module.End ℝ S) :
    IsCliffordAction c ↔
      ∀ u v : T, c u * c v + c v * c u = (-2 * ⟪u, v⟫_ℝ) • (1 : Module.End ℝ S) := by
  rfl

/-- A linear map `c : T →ₗ[ℝ] Module.End ℝ S` is a Clifford action if and only if
`c v * c v = (-‖v‖^2) • 1` for every `v : T`. -/
theorem isCliffordAction_iff_sq {c : T →ₗ[ℝ] Module.End ℝ S} :
    IsCliffordAction c ↔ ∀ v : T, c v * c v = (-(‖v‖ ^ 2)) • (1 : Module.End ℝ S) := by
  constructor
  · intro hc v
    have hv := hc v v
    rw [real_inner_self_eq_norm_sq] at hv
    have h2 : (2 : ℝ) • (c v * c v) = (2 : ℝ) • ((-(‖v‖ ^ 2)) • (1 : Module.End ℝ S)) := by
      rw [two_smul, hv, smul_smul]
      congr 1
      ring
    exact smul_right_injective _ two_ne_zero h2
  · intro hsq u v
    have huv := hsq (u + v)
    have hu := hsq u
    have hv := hsq v
    have hexpand : c (u + v) * c (u + v) =
        c u * c u + (c u * c v + c v * c u) + c v * c v := by
      rw [map_add, add_mul, mul_add, mul_add]
      abel
    have hsub : c u * c v + c v * c u =
        c (u + v) * c (u + v) - c u * c u - c v * c v := by
      rw [hexpand]
      abel
    rw [hsub, huv, hu, hv, ← sub_smul, ← sub_smul]
    congr 1
    rw [norm_add_sq_real]
    ring

/-- The quadratic identity `c v * c v = (-‖v‖^2) • 1` for a Clifford action. -/
theorem IsCliffordAction.sq {c : T →ₗ[ℝ] Module.End ℝ S} (hc : IsCliffordAction c) (v : T) :
    c v * c v = (-(‖v‖ ^ 2)) • (1 : Module.End ℝ S) :=
  isCliffordAction_iff_sq.mp hc v

/-- Pointwise evaluation of the Clifford square relation `c v (c v s) = (-‖v‖^2) • s`. -/
theorem IsCliffordAction.sq_apply {c : T →ₗ[ℝ] Module.End ℝ S} (hc : IsCliffordAction c)
    (v : T) (s : S) :
    c v (c v s) = (-(‖v‖ ^ 2)) • s := by
  have h := congrArg (fun f : Module.End ℝ S ↦ f s) (hc.sq v)
  simpa using h

/-- Pointwise evaluation of the Clifford anticommutation relation
`c u (c v s) + c v (c u s) = (-2 ⟪u, v⟫) • s`. -/
theorem IsCliffordAction.anticomm_apply {c : T →ₗ[ℝ] Module.End ℝ S} (hc : IsCliffordAction c)
    (u v : T) (s : S) :
    c u (c v s) + c v (c u s) = (-2 * ⟪u, v⟫_ℝ) • s := by
  have h := congrArg (fun f : Module.End ℝ S ↦ f s) (hc u v)
  simpa using h

/-- Commutator of a degree-2 Clifford product `c u * c v` with `c w`:
`[c u * c v, c w] = 2 ⟪u, w⟫ c v - 2 ⟪v, w⟫ c u`. -/
theorem IsCliffordAction.commutator_mul_right {c : T →ₗ[ℝ] Module.End ℝ S}
    (hc : IsCliffordAction c) (u v w : T) :
    (c u * c v) * c w - c w * (c u * c v) =
      (2 * ⟪u, w⟫_ℝ) • c v - (2 * ⟪v, w⟫_ℝ) • c u := by
  have hvw : c v * c w = (-2 * ⟪v, w⟫_ℝ) • (1 : Module.End ℝ S) - c w * c v :=
    eq_sub_of_add_eq (hc v w)
  have huw : c u * c w = (-2 * ⟪u, w⟫_ℝ) • (1 : Module.End ℝ S) - c w * c u :=
    eq_sub_of_add_eq (hc u w)
  calc (c u * c v) * c w - c w * (c u * c v)
      = c u * (c v * c w) - c w * (c u * c v) := by rw [mul_assoc]
    _ = c u * ((-2 * ⟪v, w⟫_ℝ) • (1 : Module.End ℝ S) - c w * c v) - c w * (c u * c v) := by
        rw [hvw]
    _ = (-2 * ⟪v, w⟫_ℝ) • c u - (c u * c w) * c v - c w * (c u * c v) := by
        rw [mul_sub, mul_smul_comm, mul_one, mul_assoc]
    _ = (-2 * ⟪v, w⟫_ℝ) • c u -
          ((-2 * ⟪u, w⟫_ℝ) • (1 : Module.End ℝ S) - c w * c u) * c v - c w * (c u * c v) := by
        rw [huw]
    _ = (-2 * ⟪v, w⟫_ℝ) • c u - (-2 * ⟪u, w⟫_ℝ) • c v := by
        rw [sub_mul, smul_mul_assoc, one_mul, mul_assoc]
        abel
    _ = (2 * ⟪u, w⟫_ℝ) • c v - (2 * ⟪v, w⟫_ℝ) • c u := by
        rw [neg_mul, neg_smul, neg_mul, neg_smul, sub_neg_eq_add, add_comm, sub_eq_add_neg]

end CliffordAction

/-! ### 2. Clifford commutant and Clifford filtration -/

section CliffordFiltration

variable {T S : Type*} [AddCommGroup T] [Module ℝ T] [AddCommGroup S] [Module ℝ S]

/-- The Clifford commutant subalgebra `End_Cl(S)` consisting of all endomorphisms commuting with
every `c v`. -/
def cliffordCommutant (c : T →ₗ[ℝ] Module.End ℝ S) : Subalgebra ℝ (Module.End ℝ S) where
  carrier := {A : Module.End ℝ S | ∀ v : T, A * c v = c v * A}
  mul_mem' {A B} hA hB v := by
    rw [mul_assoc, hB v, ← mul_assoc, hA v, mul_assoc]
  one_mem' v := by rw [one_mul, mul_one]
  add_mem' {A B} hA hB v := by
    rw [add_mul, mul_add, hA v, hB v]
  zero_mem' v := by rw [zero_mul, mul_zero]
  algebraMap_mem' r v := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- Membership characterization for `TauCeti.cliffordCommutant`. -/
@[simp]
theorem mem_cliffordCommutant_iff {c : T →ₗ[ℝ] Module.End ℝ S} {A : Module.End ℝ S} :
    A ∈ cliffordCommutant c ↔ ∀ v : T, A * c v = c v * A := by
  rfl

/-- The Berline–Getzler–Vergne Clifford filtration `F^k End(S)` on `Module.End ℝ S`: degree `0` is
the Clifford commutant, and degree `k + 1` is generated by degree `k` together with left multiples
`c v * A` for `A` in degree `k`. -/
def cliffordFiltration (c : T →ₗ[ℝ] Module.End ℝ S) : ℕ → Submodule ℝ (Module.End ℝ S)
  | 0 => (cliffordCommutant c).toSubmodule
  | k + 1 =>
      cliffordFiltration c k ⊔
        Submodule.span ℝ {B : Module.End ℝ S |
          ∃ (v : T) (A : Module.End ℝ S), A ∈ cliffordFiltration c k ∧ B = c v * A}

/-- Degree-0 equation of `TauCeti.cliffordFiltration`. -/
theorem cliffordFiltration_zero (c : T →ₗ[ℝ] Module.End ℝ S) :
    cliffordFiltration c 0 = (cliffordCommutant c).toSubmodule := by
  rfl

/-- Inductive step equation of `TauCeti.cliffordFiltration`. -/
theorem cliffordFiltration_succ (c : T →ₗ[ℝ] Module.End ℝ S) (k : ℕ) :
    cliffordFiltration c (k + 1) =
      cliffordFiltration c k ⊔
        Submodule.span ℝ {B : Module.End ℝ S |
          ∃ (v : T) (A : Module.End ℝ S), A ∈ cliffordFiltration c k ∧ B = c v * A} := by
  rfl

/-- Membership in degree `0` of `TauCeti.cliffordFiltration` is commutation with every `c v`. -/
@[simp]
theorem mem_cliffordFiltration_zero_iff {c : T →ₗ[ℝ] Module.End ℝ S} {A : Module.End ℝ S} :
    A ∈ cliffordFiltration c 0 ↔ ∀ v : T, A * c v = c v * A := by
  rfl

/-- The Clifford filtration is monotone in the filtration degree. -/
theorem cliffordFiltration_mono (c : T →ₗ[ℝ] Module.End ℝ S) :
    Monotone (cliffordFiltration c) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

/-- The identity endomorphism lies in every level of the Clifford filtration. -/
theorem one_mem_cliffordFiltration (c : T →ₗ[ℝ] Module.End ℝ S) (k : ℕ) :
    (1 : Module.End ℝ S) ∈ cliffordFiltration c k :=
  cliffordFiltration_mono c (Nat.zero_le k) (cliffordCommutant c).one_mem

/-- Left multiplication by `c v` raises Clifford filtration degree by at most `1`. -/
theorem mul_left_mem_cliffordFiltration_succ {c : T →ₗ[ℝ] Module.End ℝ S} {k : ℕ} (v : T)
    {A : Module.End ℝ S} (hA : A ∈ cliffordFiltration c k) :
    c v * A ∈ cliffordFiltration c (k + 1) :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨v, A, hA, rfl⟩)

/-- Every single Clifford action `c v` has filtration degree at most `1`. -/
theorem apply_mem_cliffordFiltration_one (c : T →ₗ[ℝ] Module.End ℝ S) (v : T) :
    c v ∈ cliffordFiltration c 1 := by
  simpa only [mul_one] using mul_left_mem_cliffordFiltration_succ v (one_mem_cliffordFiltration c 0)

/-- Every quadratic Clifford product `c u * c v` has filtration degree at most `2`. -/
theorem mul_mem_cliffordFiltration_two (c : T →ₗ[ℝ] Module.End ℝ S) (u v : T) :
    c u * c v ∈ cliffordFiltration c 2 :=
  mul_left_mem_cliffordFiltration_succ u (apply_mem_cliffordFiltration_one c v)

/-- Left multiplication by an element of the Clifford commutant preserves each filtration level. -/
theorem commutant_mul_mem_cliffordFiltration {c : T →ₗ[ℝ] Module.End ℝ S} {k : ℕ}
    {A B : Module.End ℝ S} (hA : A ∈ cliffordCommutant c) (hB : B ∈ cliffordFiltration c k) :
    A * B ∈ cliffordFiltration c k := by
  induction k generalizing B with
  | zero => exact (cliffordCommutant c).mul_mem hA hB
  | succ k ih =>
    have hle : cliffordFiltration c (k + 1) ≤
        (cliffordFiltration c (k + 1)).comap (LinearMap.mulLeft ℝ A) := by
      rw [cliffordFiltration_succ]
      refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · intro X hX
        exact cliffordFiltration_mono c (Nat.le_succ k) (ih hX)
      · rintro _ ⟨v, X, hX, rfl⟩
        change A * (c v * X) ∈ cliffordFiltration c (k + 1)
        rw [← mul_assoc, hA v, mul_assoc]
        exact mul_left_mem_cliffordFiltration_succ v (ih hX)
    exact hle hB

/-- Multiplicativity of the Clifford filtration: `F^k * F^l ⊆ F^(k + l)`. -/
theorem mul_mem_cliffordFiltration {c : T →ₗ[ℝ] Module.End ℝ S} {k l : ℕ}
    {A B : Module.End ℝ S} (hA : A ∈ cliffordFiltration c k) (hB : B ∈ cliffordFiltration c l) :
    A * B ∈ cliffordFiltration c (k + l) := by
  induction k generalizing A with
  | zero =>
    simpa only [zero_add] using commutant_mul_mem_cliffordFiltration hA hB
  | succ k ih =>
    have hle : cliffordFiltration c (k + 1) ≤
        (cliffordFiltration c (k + 1 + l)).comap (LinearMap.mulRight ℝ B) := by
      rw [cliffordFiltration_succ]
      refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · intro X hX
        exact cliffordFiltration_mono c (by omega) (ih hX)
      · rintro _ ⟨v, X, hX, rfl⟩
        change (c v * X) * B ∈ cliffordFiltration c (k + 1 + l)
        rw [mul_assoc, show k + 1 + l = (k + l) + 1 by omega]
        exact mul_left_mem_cliffordFiltration_succ v (ih hX)
    exact hle hA

/-- Right multiplication by an element of the Clifford commutant preserves each filtration level. -/
theorem mul_commutant_mem_cliffordFiltration {c : T →ₗ[ℝ] Module.End ℝ S} {k : ℕ}
    {A B : Module.End ℝ S} (hA : A ∈ cliffordFiltration c k) (hB : B ∈ cliffordCommutant c) :
    A * B ∈ cliffordFiltration c k :=
  mul_mem_cliffordFiltration (l := 0) hA hB

end CliffordFiltration

/-! ### 3. Curvature lift and degree-2 characterization -/

section CurvatureLift

variable {T S : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [AddCommGroup S] [Module ℝ S]

/-- The canonical degree-2 Clifford endomorphism `(1/4) ∑_{a,b} ⟪R (e a), e b⟫ c(e a) c(e b)`
associated to an endomorphism `R : T →ₗ[ℝ] T` in an orthonormal basis `e`. -/
def cliffordEndOfSkew {n : ℕ} (c : T →ₗ[ℝ] Module.End ℝ S)
    (e : OrthonormalBasis (Fin n) ℝ T) (R : T →ₗ[ℝ] T) : Module.End ℝ S :=
  (1 / 4 : ℝ) • ∑ a : Fin n, ∑ b : Fin n, ⟪R (e a), e b⟫_ℝ • (c (e a) * c (e b))

/-- Definitional unfolding of `TauCeti.cliffordEndOfSkew`. -/
theorem cliffordEndOfSkew_def {n : ℕ} (c : T →ₗ[ℝ] Module.End ℝ S)
    (e : OrthonormalBasis (Fin n) ℝ T) (R : T →ₗ[ℝ] T) :
    cliffordEndOfSkew c e R =
      (1 / 4 : ℝ) • ∑ a : Fin n, ∑ b : Fin n, ⟪R (e a), e b⟫_ℝ • (c (e a) * c (e b)) := by
  rfl

/-- Every `cliffordEndOfSkew c e R` lies in level `2` of the Clifford filtration. -/
theorem cliffordEndOfSkew_mem_cliffordFiltration_two {n : ℕ} (c : T →ₗ[ℝ] Module.End ℝ S)
    (e : OrthonormalBasis (Fin n) ℝ T) (R : T →ₗ[ℝ] T) :
    cliffordEndOfSkew c e R ∈ cliffordFiltration c 2 := by
  rw [cliffordEndOfSkew_def]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_)
  exact Submodule.smul_mem _ _ (mul_mem_cliffordFiltration_two c (e a) (e b))

private lemma sum_inner_mul_clifford_eq {n : ℕ} (c : T →ₗ[ℝ] Module.End ℝ S)
    (e : OrthonormalBasis (Fin n) ℝ T) (R : T →ₗ[ℝ] T) (w : T) :
    ∑ a : Fin n, ∑ b : Fin n, (⟪R (e a), e b⟫_ℝ * (2 * ⟪e a, w⟫_ℝ)) • c (e b) =
      (2 : ℝ) • c (R w) := by
  rw [Finset.sum_comm]
  have hterm : ∀ b : Fin n,
      ∑ a : Fin n, (⟪R (e a), e b⟫_ℝ * (2 * ⟪e a, w⟫_ℝ)) • c (e b) =
        (2 * ⟪e b, R w⟫_ℝ) • c (e b) := by
    intro b
    rw [← Finset.sum_smul]
    congr 1
    have hw : R w = ∑ a : Fin n, ⟪e a, w⟫_ℝ • R (e a) := by
      conv_lhs => rw [← e.sum_repr' w]
      simp only [map_sum, map_smul]
    calc ∑ a : Fin n, ⟪R (e a), e b⟫_ℝ * (2 * ⟪e a, w⟫_ℝ)
        = 2 * ∑ a : Fin n, ⟪e a, w⟫_ℝ * ⟪R (e a), e b⟫_ℝ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring
      _ = 2 * ⟪∑ a : Fin n, ⟪e a, w⟫_ℝ • R (e a), e b⟫_ℝ := by
          simp only [sum_inner, real_inner_smul_left]
      _ = 2 * ⟪R w, e b⟫_ℝ := by rw [← hw]
      _ = 2 * ⟪e b, R w⟫_ℝ := by rw [real_inner_comm]
  simp_rw [hterm, mul_smul, ← Finset.smul_sum]
  congr 1
  conv_rhs => rw [← e.sum_repr' (R w)]
  simp only [map_sum, map_smul]

/-- For a skew-adjoint operator `R` on `T`, the commutator `[cliffordEndOfSkew c e R, c w]` equals
`c (R w)`. -/
theorem commutator_cliffordEndOfSkew_eq {n : ℕ} {c : T →ₗ[ℝ] Module.End ℝ S}
    (hc : IsCliffordAction c) (e : OrthonormalBasis (Fin n) ℝ T)
    {R : T →ₗ[ℝ] T} (hR : ∀ u v : T, ⟪R u, v⟫_ℝ = -⟪u, R v⟫_ℝ) (w : T) :
    cliffordEndOfSkew c e R * c w - c w * cliffordEndOfSkew c e R = c (R w) := by
  rw [cliffordEndOfSkew_def, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hinner : ∀ a : Fin n,
      (∑ b : Fin n, ⟪R (e a), e b⟫_ℝ • (c (e a) * c (e b))) * c w -
        c w * ∑ b : Fin n, ⟪R (e a), e b⟫_ℝ • (c (e a) * c (e b)) =
        ∑ b : Fin n, (⟪R (e a), e b⟫_ℝ * (2 * ⟪e a, w⟫_ℝ)) • c (e b) -
          ∑ b : Fin n, (⟪R (e a), e b⟫_ℝ * (2 * ⟪e b, w⟫_ℝ)) • c (e a) := by
    intro a
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hc.commutator_mul_right, smul_sub, smul_smul,
      smul_smul]
  simp_rw [hinner, Finset.sum_sub_distrib]
  have h1 := sum_inner_mul_clifford_eq c e R w
  have h2 : ∑ a : Fin n, ∑ b : Fin n, (⟪R (e a), e b⟫_ℝ * (2 * ⟪e b, w⟫_ℝ)) • c (e a) =
      -((2 : ℝ) • c (R w)) := by
    have hskew : ∀ a b : Fin n,
        (⟪R (e a), e b⟫_ℝ * (2 * ⟪e b, w⟫_ℝ)) • c (e a) =
          -((⟪R (e b), e a⟫_ℝ * (2 * ⟪e b, w⟫_ℝ)) • c (e a)) := by
      intro a b
      rw [hR (e a) (e b), real_inner_comm (e a) (R (e b)), neg_mul, neg_smul]
    simp_rw [hskew, Finset.sum_neg_distrib]
    rw [Finset.sum_comm, h1]
  rw [h1, h2, sub_neg_eq_add, ← add_smul, smul_smul]
  norm_num

/-- **Degree-2 curvature characterization**: if `[A, c w] = c (R w)` for a skew-adjoint
endomorphism `R` of a finite-dimensional inner product space `T`, then `A` belongs to
`cliffordFiltration c 2`. -/
theorem mem_cliffordFiltration_two_of_commutator_eq [FiniteDimensional ℝ T]
    {c : T →ₗ[ℝ] Module.End ℝ S} (hc : IsCliffordAction c)
    {R : T →ₗ[ℝ] T} (hR : ∀ u v : T, ⟪R u, v⟫_ℝ = -⟪u, R v⟫_ℝ)
    {A : Module.End ℝ S} (hA : ∀ w : T, A * c w - c w * A = c (R w)) :
    A ∈ cliffordFiltration c 2 := by
  let e := stdOrthonormalBasis ℝ T
  let Q := cliffordEndOfSkew c e R
  have hQ : Q ∈ cliffordFiltration c 2 := cliffordEndOfSkew_mem_cliffordFiltration_two c e R
  have hcomm : A - Q ∈ cliffordCommutant c := by
    intro w
    have hdiff : (A - Q) * c w - c w * (A - Q) = 0 := by
      calc (A - Q) * c w - c w * (A - Q)
          = (A * c w - c w * A) - (Q * c w - c w * Q) := by
            rw [sub_mul, mul_sub]
            abel
        _ = c (R w) - c (R w) := by
            rw [hA w, commutator_cliffordEndOfSkew_eq hc e hR w]
        _ = 0 := sub_self _
    exact sub_eq_zero.mp hdiff
  have hsub : A - Q ∈ cliffordFiltration c 2 :=
    cliffordFiltration_mono c (by decide : (0 : ℕ) ≤ 2) hcomm
  simpa only [sub_add_cancel] using Submodule.add_mem _ hsub hQ

end CurvatureLift

/-! ### 4. Conjugation equivariance -/

section Conjugation

variable {T₁ T₂ S₁ S₂ : Type*}
  [AddCommGroup T₁] [Module ℝ T₁] [AddCommGroup T₂] [Module ℝ T₂]
  [AddCommGroup S₁] [Module ℝ S₁] [AddCommGroup S₂] [Module ℝ S₂]

private def conjEndLM (φ : S₁ ≃ₗ[ℝ] S₂) : Module.End ℝ S₂ →ₗ[ℝ] Module.End ℝ S₁ where
  toFun A := φ.symm.toLinearMap.comp (A.comp φ.toLinearMap)
  map_add' A B := by ext s; simp
  map_smul' r A := by ext s; simp

private lemma conjEndLM_mul (φ : S₁ ≃ₗ[ℝ] S₂) (A B : Module.End ℝ S₂) :
    conjEndLM φ (A * B) = conjEndLM φ A * conjEndLM φ B := by
  ext s
  simp [conjEndLM]

private lemma conjEndLM_intertwine {c₁ : T₁ →ₗ[ℝ] Module.End ℝ S₁}
    {c₂ : T₂ →ₗ[ℝ] Module.End ℝ S₂} (φ : S₁ ≃ₗ[ℝ] S₂) (ψ : T₁ ≃ₗ[ℝ] T₂)
    (hinter : ∀ v : T₁, ∀ s : S₁, φ (c₁ v s) = c₂ (ψ v) (φ s)) (v : T₁) :
    conjEndLM φ (c₂ (ψ v)) = c₁ v := by
  ext s
  simp [conjEndLM, ← hinter v s]

/-- Conjugation by an intertwining equivalence maps the Clifford commutant of `c₂` into that of
`c₁`. -/
theorem conj_mem_cliffordCommutant {c₁ : T₁ →ₗ[ℝ] Module.End ℝ S₁}
    {c₂ : T₂ →ₗ[ℝ] Module.End ℝ S₂} (φ : S₁ ≃ₗ[ℝ] S₂) (ψ : T₁ ≃ₗ[ℝ] T₂)
    (hinter : ∀ v : T₁, ∀ s : S₁, φ (c₁ v s) = c₂ (ψ v) (φ s))
    {A : Module.End ℝ S₂} (hA : A ∈ cliffordCommutant c₂) :
    φ.symm.toLinearMap.comp (A.comp φ.toLinearMap) ∈ cliffordCommutant c₁ := by
  change conjEndLM φ A ∈ cliffordCommutant c₁
  intro v
  rw [← conjEndLM_intertwine φ ψ hinter v, ← conjEndLM_mul, hA (ψ v), conjEndLM_mul]

/-- Conjugation by an intertwining equivalence preserves every level of the Clifford filtration. -/
theorem conj_mem_cliffordFiltration {c₁ : T₁ →ₗ[ℝ] Module.End ℝ S₁}
    {c₂ : T₂ →ₗ[ℝ] Module.End ℝ S₂} (φ : S₁ ≃ₗ[ℝ] S₂) (ψ : T₁ ≃ₗ[ℝ] T₂)
    (hinter : ∀ v : T₁, ∀ s : S₁, φ (c₁ v s) = c₂ (ψ v) (φ s))
    {k : ℕ} {A : Module.End ℝ S₂} (hA : A ∈ cliffordFiltration c₂ k) :
    φ.symm.toLinearMap.comp (A.comp φ.toLinearMap) ∈ cliffordFiltration c₁ k := by
  change conjEndLM φ A ∈ cliffordFiltration c₁ k
  induction k generalizing A with
  | zero => exact conj_mem_cliffordCommutant φ ψ hinter hA
  | succ k ih =>
    have hle : cliffordFiltration c₂ (k + 1) ≤
        (cliffordFiltration c₁ (k + 1)).comap (conjEndLM φ) := by
      rw [cliffordFiltration_succ]
      refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · intro X hX
        exact cliffordFiltration_mono c₁ (Nat.le_succ k) (ih hX)
      · rintro _ ⟨w, X, hX, rfl⟩
        change conjEndLM φ (c₂ w * X) ∈ cliffordFiltration c₁ (k + 1)
        rw [conjEndLM_mul, ← ψ.apply_symm_apply w, conjEndLM_intertwine φ ψ hinter]
        exact mul_left_mem_cliffordFiltration_succ (ψ.symm w) (ih hX)
    exact hle hA

end Conjugation

/-! ### 5. Closure under interval integration -/

section IntervalIntegration

variable {T S : Type*} [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- In finite dimensions, every level of the Clifford filtration is closed under interval
integration of operator-valued functions. -/
theorem intervalIntegral_mem_cliffordFiltration {c : T →ₗ[ℝ] Module.End ℝ S} {k : ℕ} {a b : ℝ}
    {f : ℝ → (S →L[ℝ] S)} (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hmem : ∀ t ∈ Set.uIcc a b, (f t).toLinearMap ∈ cliffordFiltration c k) :
    (∫ t in a..b, f t).toLinearMap ∈ cliffordFiltration c k := by
  by_contra hnot
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_notMem hnot
  let L : (S →L[ℝ] S) →L[ℝ] ℝ :=
    (φ.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have hcomm := L.intervalIntegral_comp_comm hf
  have hzero : ∫ t in a..b, L (f t) = 0 := by
    have hcongr : ∀ t ∈ Set.uIcc a b, L (f t) = 0 := fun t ht ↦
      LinearMap.mem_ker.mp (hφ_ker (hmem t ht))
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [hzero] at hcomm
  exact hφ_ne hcomm.symm

end IntervalIntegration

/-! ### 6. Non-vacuity and strictness witnesses on `Quaternion ℝ` -/

section QuaternionWitnesses

/-- The canonical `Cl(ℝ²)` left Clifford action on `Quaternion ℝ`, sending
`v = (v₀, v₁) ∈ EuclideanSpace ℝ (Fin 2)` to left multiplication by `v₀ i + v₁ j`. -/
def quaternionCliffordAction :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Module.End ℝ (Quaternion ℝ) where
  toFun v := LinearMap.mulLeft ℝ (⟨0, v 0, v 1, 0⟩ : Quaternion ℝ)
  map_add' u v := by
    ext q <;> simp <;> ring
  map_smul' r v := by
    ext q <;> simp <;> ring

/-- Definitional unfolding of `TauCeti.quaternionCliffordAction`. -/
theorem quaternionCliffordAction_def (v : EuclideanSpace ℝ (Fin 2)) :
    quaternionCliffordAction v = LinearMap.mulLeft ℝ (⟨0, v 0, v 1, 0⟩ : Quaternion ℝ) := by
  rfl

/-- Evaluation of `TauCeti.quaternionCliffordAction` on a quaternion `q`. -/
@[simp]
theorem quaternionCliffordAction_apply (v : EuclideanSpace ℝ (Fin 2)) (q : Quaternion ℝ) :
    quaternionCliffordAction v q = (⟨0, v 0, v 1, 0⟩ : Quaternion ℝ) * q := by
  rfl

/-- `quaternionCliffordAction` satisfies the Clifford action anticommutation relations. -/
theorem isCliffordAction_quaternionCliffordAction :
    IsCliffordAction quaternionCliffordAction := by
  rw [isCliffordAction_iff_sq]
  intro v
  have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  ext q
  · simp [hnorm]; ring
  · simp [hnorm]; ring
  · simp [hnorm]; ring
  · simp [hnorm]; ring

/-- Non-tautology witness: the zero linear map into `Module.End ℝ (Quaternion ℝ)` is not a
Clifford action. -/
theorem not_isCliffordAction_zero_quaternion :
    ¬ IsCliffordAction (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Module.End ℝ (Quaternion ℝ)) := by
  intro h
  have h0 := h (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  have hnorm : ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)),
      EuclideanSpace.single 0 1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, PiLp.norm_single]
    norm_num
  rw [hnorm] at h0
  have heval := congrArg (fun A : Module.End ℝ (Quaternion ℝ) ↦ (A 1).re) h0
  norm_num at heval

/-- The identity endomorphism lies in degree `0` of the Clifford filtration on `Quaternion ℝ`. -/
theorem one_mem_cliffordFiltration_quaternion_zero :
    (1 : Module.End ℝ (Quaternion ℝ)) ∈ cliffordFiltration quaternionCliffordAction 0 :=
  one_mem_cliffordFiltration quaternionCliffordAction 0

/-- The generator `c(e₀)` lies in degree `1` of the Clifford filtration on `Quaternion ℝ`. -/
theorem quaternionCliffordAction_single_zero_mem_one :
    quaternionCliffordAction (EuclideanSpace.single 0 1) ∈
      cliffordFiltration quaternionCliffordAction 1 :=
  apply_mem_cliffordFiltration_one quaternionCliffordAction (EuclideanSpace.single 0 1)

/-- Strictness between degrees `0` and `1`: `c(e₀)` does not lie in the Clifford commutant on
`Quaternion ℝ`. -/
theorem quaternionCliffordAction_single_zero_notMem_zero :
    quaternionCliffordAction (EuclideanSpace.single 0 1) ∉
      cliffordFiltration quaternionCliffordAction 0 := by
  intro hmem
  have hcomm := hmem (EuclideanSpace.single 1 1)
  have heval := congrArg (fun A : Module.End ℝ (Quaternion ℝ) ↦ (A 1).imK) hcomm
  simp at heval
  linarith

/-- The quadratic generator `c(e₀) c(e₁)` lies in degree `2` of the Clifford filtration on
`Quaternion ℝ`. -/
theorem quaternionCliffordAction_mul_single_mem_two :
    quaternionCliffordAction (EuclideanSpace.single 0 1) *
        quaternionCliffordAction (EuclideanSpace.single 1 1) ∈
      cliffordFiltration quaternionCliffordAction 2 :=
  mul_mem_cliffordFiltration_two quaternionCliffordAction
    (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)

private lemma quaternionCommutant_basis_eq {A : Module.End ℝ (Quaternion ℝ)}
    (hA : A ∈ cliffordCommutant quaternionCliffordAction) :
    A ⟨0, 1, 0, 0⟩ = (⟨0, 1, 0, 0⟩ : Quaternion ℝ) * A 1 ∧
      A ⟨0, 0, 1, 0⟩ = (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * A 1 ∧
      A ⟨0, 0, 0, 1⟩ = (⟨0, 0, 0, 1⟩ : Quaternion ℝ) * A 1 := by
  have hi : A (quaternionCliffordAction (EuclideanSpace.single 0 1) 1) =
      quaternionCliffordAction (EuclideanSpace.single 0 1) (A 1) :=
    congrArg (fun f : Module.End ℝ (Quaternion ℝ) ↦ f 1) (hA (EuclideanSpace.single 0 1))
  have hj : A (quaternionCliffordAction (EuclideanSpace.single 1 1) 1) =
      quaternionCliffordAction (EuclideanSpace.single 1 1) (A 1) :=
    congrArg (fun f : Module.End ℝ (Quaternion ℝ) ↦ f 1) (hA (EuclideanSpace.single 1 1))
  have hqI : quaternionCliffordAction (EuclideanSpace.single 0 1) 1 =
      (⟨0, 1, 0, 0⟩ : Quaternion ℝ) := by
    ext <;> simp
  have hqJ : quaternionCliffordAction (EuclideanSpace.single 1 1) 1 =
      (⟨0, 0, 1, 0⟩ : Quaternion ℝ) := by
    ext <;> simp
  have hi' : A ⟨0, 1, 0, 0⟩ = (⟨0, 1, 0, 0⟩ : Quaternion ℝ) * A 1 := by
    rw [← hqI, hi, quaternionCliffordAction_apply]
    simp
  have hj' : A ⟨0, 0, 1, 0⟩ = (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * A 1 := by
    rw [← hqJ, hj, quaternionCliffordAction_apply]
    simp
  have hk_eq : (⟨0, 0, 0, 1⟩ : Quaternion ℝ) =
      quaternionCliffordAction (EuclideanSpace.single 0 1) ⟨0, 0, 1, 0⟩ := by
    ext <;> simp
  have hk' : A ⟨0, 0, 0, 1⟩ = (⟨0, 0, 0, 1⟩ : Quaternion ℝ) * A 1 := by
    have hcomm := congrArg (fun f : Module.End ℝ (Quaternion ℝ) ↦ f ⟨0, 0, 1, 0⟩)
      (hA (EuclideanSpace.single 0 1))
    rw [hk_eq]
    change (A * quaternionCliffordAction (EuclideanSpace.single 0 1)) ⟨0, 0, 1, 0⟩ = _
    rw [hcomm]
    change quaternionCliffordAction (EuclideanSpace.single 0 1) (A ⟨0, 0, 1, 0⟩) = _
    rw [hj', quaternionCliffordAction_apply]
    ext <;> simp
  exact ⟨hi', hj', hk'⟩

/-- Strictness between degrees `1` and `2`: `c(e₀) c(e₁)` does not lie in degree `1` of the
Clifford filtration on `Quaternion ℝ`. -/
theorem quaternionCliffordAction_mul_single_notMem_one :
    quaternionCliffordAction (EuclideanSpace.single 0 1) *
        quaternionCliffordAction (EuclideanSpace.single 1 1) ∉
      cliffordFiltration quaternionCliffordAction 1 := by
  let qI : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let qK : Quaternion ℝ := ⟨0, 0, 0, 1⟩
  let ℓ : Module.End ℝ (Quaternion ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ (X 1).imK + (X qI).imJ - (X qJ).imI - (X qK).re
      map_add' := fun X Y ↦ by simp; ring
      map_smul' := fun r X ↦ by simp; ring }
  have hle : cliffordFiltration quaternionCliffordAction 1 ≤ LinearMap.ker ℓ := by
    rw [cliffordFiltration_succ]
    refine sup_le ?_ (Submodule.span_le.mpr ?_)
    · intro A hA
      obtain ⟨hi, hj, hk⟩ := quaternionCommutant_basis_eq hA
      change (A 1).imK + (A qI).imJ - (A qJ).imI - (A qK).re = 0
      rw [hi, hj, hk]
      simp
    · rintro _ ⟨v, A, hA, rfl⟩
      obtain ⟨hi, hj, hk⟩ := quaternionCommutant_basis_eq hA
      change (quaternionCliffordAction v (A 1)).imK + (quaternionCliffordAction v (A qI)).imJ -
          (quaternionCliffordAction v (A qJ)).imI - (quaternionCliffordAction v (A qK)).re = 0
      rw [hi, hj, hk]
      simp
  intro hmem
  have hzero : ℓ (quaternionCliffordAction (EuclideanSpace.single 0 1) *
      quaternionCliffordAction (EuclideanSpace.single 1 1)) = 0 :=
    LinearMap.mem_ker.mp (hle hmem)
  have hval : ℓ (quaternionCliffordAction (EuclideanSpace.single 0 1) *
      quaternionCliffordAction (EuclideanSpace.single 1 1)) = 4 := by
    change ((quaternionCliffordAction (EuclideanSpace.single 0 1)
          (quaternionCliffordAction (EuclideanSpace.single 1 1) 1)).imK +
        (quaternionCliffordAction (EuclideanSpace.single 0 1)
          (quaternionCliffordAction (EuclideanSpace.single 1 1) qI)).imJ -
        (quaternionCliffordAction (EuclideanSpace.single 0 1)
          (quaternionCliffordAction (EuclideanSpace.single 1 1) qJ)).imI -
        (quaternionCliffordAction (EuclideanSpace.single 0 1)
          (quaternionCliffordAction (EuclideanSpace.single 1 1) qK)).re) = 4
    simp [qI, qJ, qK]
    norm_num
  linarith

end QuaternionWitnesses

end TauCeti
