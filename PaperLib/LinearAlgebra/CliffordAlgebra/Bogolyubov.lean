/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis

import TauCeti.Algebra.CharP.Invertible
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors

/-!
# Graded Derivations, Bogolyubov Automorphisms, and Bogolyubov Derivations of Clifford Algebras

This module develops general graded derivation and Bogolyubov theory for Clifford algebras
`CliffordAlgebra Q` over commutative rings `R`:

1. **Generator extensionality and $\mathbb{Z}/2\mathbb{Z}$-graded derivations**:
   `CliffordAlgebra.derivation_ext_ι`, `CliffordAlgebra.derivation_ext_basis`,
   `CliffordAlgebra.IsEvenDerivation`, `CliffordAlgebra.IsOddDerivation`, generator
   characterizations `CliffordAlgebra.isEvenDerivation_iff_forall_ι` and
   `CliffordAlgebra.isOddDerivation_iff_forall_ι`, inner-derivation parities, and the canonical
   direct-sum decomposition `CliffordAlgebra.eq_even_add_odd_derivation` when `2` is invertible.
2. **Bogolyubov automorphisms and Bogolyubov derivations**:
   `CliffordAlgebra.bogolyubovAut` extending a `Q`-isometry `V ≃ₗ[R] V` and
   `CliffordAlgebra.bogolyubovDeriv` extending a `QuadraticMap.associated Q`-skew-symmetric
   linear map `ψ : V →ₗ[R] V`, together with uniqueness (`CliffordAlgebra.bogolyubovAut_unique`,
   `CliffordAlgebra.bogolyubovDeriv_unique`, `CliffordAlgebra.existsUnique_derivation_of_isSkew`),
   evenness (`CliffordAlgebra.isEvenDerivation_bogolyubovDeriv`), and innerness on the bivector
   span (`CliffordAlgebra.exists_bogolyubovDeriv_eq_innerDerivation_of_mem_span`).
3. **Orthogonal basis parity and generator (anti-)commutators**:
   `CliffordAlgebra.commute_basis_ι_of_even_of_notMem`,
   `CliffordAlgebra.basis_mul_ι_eq_neg_of_even_of_mem`,
   `CliffordAlgebra.commute_basis_ι_of_odd_of_mem`,
   `CliffordAlgebra.basis_mul_ι_eq_neg_of_odd_of_notMem`,
   `CliffordAlgebra.basis_commutator_ι_of_even`, `CliffordAlgebra.basis_commutator_ι_of_odd`,
   `CliffordAlgebra.basis_anticommutator_ι_of_even`,
   `CliffordAlgebra.basis_anticommutator_ι_of_odd`,
   `CliffordAlgebra.basis_mem_evenOdd_of_even`, and `CliffordAlgebra.basis_mem_evenOdd_of_odd`.

## Main declarations

* `CliffordAlgebra.derivation_ext_ι`, `CliffordAlgebra.derivation_ext_basis`: extensionality for
  derivations of `CliffordAlgebra Q`.
* `CliffordAlgebra.IsEvenDerivation`, `CliffordAlgebra.isEvenDerivation_iff_forall_ι`,
  `CliffordAlgebra.IsOddDerivation`, `CliffordAlgebra.isOddDerivation_iff_forall_ι`,
  `CliffordAlgebra.eq_even_add_odd_derivation`: even/odd derivation predicates and direct sum.
* `CliffordAlgebra.bogolyubovAut`, `CliffordAlgebra.bogolyubovAut_ι`,
  `CliffordAlgebra.bogolyubovAut_unique`: Bogolyubov automorphisms.
* `CliffordAlgebra.bogolyubovDeriv`, `CliffordAlgebra.bogolyubovDeriv_ι`,
  `CliffordAlgebra.isEvenDerivation_bogolyubovDeriv`, `CliffordAlgebra.bogolyubovDeriv_unique`,
  `CliffordAlgebra.existsUnique_derivation_of_isSkew`,
  `CliffordAlgebra.exists_bogolyubovDeriv_eq_innerDerivation_of_mem_span`: Bogolyubov derivations.
* `CliffordAlgebra.commute_basis_ι_of_even_of_notMem`,
  `CliffordAlgebra.basis_mul_ι_eq_neg_of_even_of_mem`,
  `CliffordAlgebra.commute_basis_ι_of_odd_of_mem`,
  `CliffordAlgebra.basis_mul_ι_eq_neg_of_odd_of_notMem`,
  `CliffordAlgebra.basis_mem_evenOdd_of_even`, `CliffordAlgebra.basis_mem_evenOdd_of_odd`:
  orthogonal basis commutation and grading identities.
-/

public section

namespace CliffordAlgebra

section Parity

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {Q : QuadraticForm R V}

/-- Two derivations of `CliffordAlgebra Q` agree if they agree on all generators `ι Q v`. -/
theorem derivation_ext_ι {D E : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)}
    (h : ∀ v : V, (D : Module.End R (CliffordAlgebra Q)) (ι Q v) =
      (E : Module.End R (CliffordAlgebra Q)) (ι Q v)) : D = E := by
  ext x
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v => exact h v
  | mul a b ha hb => simp only [TauCeti.derivationLieAlgebra.leibniz, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Two derivations of `CliffordAlgebra Q` agree if they agree on `ι Q (b i)` for a basis `b`. -/
theorem derivation_ext_basis {I : Type*} (b : Module.Basis I R V)
    {D E : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)}
    (h : ∀ i : I, (D : Module.End R (CliffordAlgebra Q)) (ι Q (b i)) =
      (E : Module.End R (CliffordAlgebra Q)) (ι Q (b i))) : D = E :=
  derivation_ext_ι fun v ↦ LinearMap.congr_fun
    ((b.ext h : (D : Module.End R _).comp (ι Q) = (E : Module.End R _).comp (ι Q))) v

/-- A derivation `D` of `CliffordAlgebra Q` is **even** if it preserves
`CliffordAlgebra.even Q` and `CliffordAlgebra.evenOdd Q 1`. -/
@[expose]
def IsEvenDerivation (D : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)) : Prop :=
  (∀ x ∈ CliffordAlgebra.even Q, (D : Module.End R _) x ∈ CliffordAlgebra.even Q) ∧
    (∀ x ∈ CliffordAlgebra.evenOdd Q 1, (D : Module.End R _) x ∈ CliffordAlgebra.evenOdd Q 1)

/-- Defining formula for `CliffordAlgebra.IsEvenDerivation`. -/
theorem isEvenDerivation_def (D : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)) :
    IsEvenDerivation D ↔
      (∀ x ∈ CliffordAlgebra.even Q, (D : Module.End R _) x ∈ CliffordAlgebra.even Q) ∧
        (∀ x ∈ CliffordAlgebra.evenOdd Q 1,
          (D : Module.End R _) x ∈ CliffordAlgebra.evenOdd Q 1) :=
  Iff.rfl

/-- Characterization of `CliffordAlgebra.IsEvenDerivation`. -/
@[simp, grind =]
theorem isEvenDerivation_iff (D : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)) :
    IsEvenDerivation D ↔
      (∀ x ∈ CliffordAlgebra.even Q, (D : Module.End R _) x ∈ CliffordAlgebra.even Q) ∧
        (∀ x ∈ CliffordAlgebra.evenOdd Q 1,
          (D : Module.End R _) x ∈ CliffordAlgebra.evenOdd Q 1) :=
  Iff.rfl

/-- A derivation `D` of `CliffordAlgebra Q` is even if and only if it maps every generator
`ι Q v` into `CliffordAlgebra.evenOdd Q 1`. -/
theorem isEvenDerivation_iff_forall_ι (D : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)) :
    IsEvenDerivation D ↔
      ∀ v : V, (D : Module.End R (CliffordAlgebra Q)) (ι Q v) ∈ CliffordAlgebra.evenOdd Q 1 := by
  refine ⟨fun hD v ↦ hD.2 (ι Q v) (ι_mem_evenOdd_one Q v), fun hι ↦ ?_⟩
  have heven : ∀ x ∈ CliffordAlgebra.even Q, (D : Module.End R _) x ∈ CliffordAlgebra.even Q := by
    intro x hx
    change x ∈ evenOdd Q 0 at hx
    change (D : Module.End R _) x ∈ evenOdd Q 0
    induction x, hx using even_induction with
    | algebraMap r => rw [TauCeti.derivationLieAlgebra.map_algebraMap]; exact zero_mem _
    | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | ι_mul_ι_mul m₁ m₂ x hx ihx =>
      rw [TauCeti.derivationLieAlgebra.leibniz, TauCeti.derivationLieAlgebra.leibniz]
      have h12 : (D : Module.End R _) (ι Q m₁) * ι Q m₂ +
          ι Q m₁ * (D : Module.End R _) (ι Q m₂) ∈ evenOdd Q 0 := Submodule.add_mem _
        ((by decide : (1 + 1 : ZMod 2) = 0) ▸ SetLike.mul_mem_graded (hι m₁)
          (ι_mem_evenOdd_one Q m₂))
        ((by decide : (1 + 1 : ZMod 2) = 0) ▸ SetLike.mul_mem_graded
          (ι_mem_evenOdd_one Q m₁) (hι m₂))
      exact Submodule.add_mem _ ((zero_add (0 : ZMod 2)) ▸ SetLike.mul_mem_graded h12 hx)
        ((zero_add (0 : ZMod 2)) ▸ SetLike.mul_mem_graded (ι_mul_ι_mem_evenOdd_zero Q m₁ m₂) ihx)
  refine ⟨heven, fun x hx ↦ ?_⟩
  induction x, hx using odd_induction with
  | ι v => exact hι v
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | ι_mul_ι_mul m₁ m₂ x hx ihx =>
    rw [TauCeti.derivationLieAlgebra.leibniz]
    exact Submodule.add_mem _ ((zero_add (1 : ZMod 2)) ▸
      SetLike.mul_mem_graded (heven _ (ι_mul_ι_mem_evenOdd_zero Q m₁ m₂)) hx)
      ((zero_add (1 : ZMod 2)) ▸ SetLike.mul_mem_graded (ι_mul_ι_mem_evenOdd_zero Q m₁ m₂) ihx)

/-- A derivation `D` of `CliffordAlgebra Q` is **odd** if it swaps `CliffordAlgebra.even Q` and
`CliffordAlgebra.evenOdd Q 1`. -/
@[expose]
def IsOddDerivation (D : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)) : Prop :=
  (∀ x ∈ CliffordAlgebra.even Q, (D : Module.End R _) x ∈ CliffordAlgebra.evenOdd Q 1) ∧
    (∀ x ∈ CliffordAlgebra.evenOdd Q 1, (D : Module.End R _) x ∈ CliffordAlgebra.even Q)

/-- Defining formula for `CliffordAlgebra.IsOddDerivation`. -/
theorem isOddDerivation_def (D : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)) :
    IsOddDerivation D ↔
      (∀ x ∈ CliffordAlgebra.even Q, (D : Module.End R _) x ∈ CliffordAlgebra.evenOdd Q 1) ∧
        (∀ x ∈ CliffordAlgebra.evenOdd Q 1,
          (D : Module.End R _) x ∈ CliffordAlgebra.even Q) :=
  Iff.rfl

/-- Characterization of `CliffordAlgebra.IsOddDerivation`. -/
@[simp, grind =]
theorem isOddDerivation_iff (D : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)) :
    IsOddDerivation D ↔
      (∀ x ∈ CliffordAlgebra.even Q, (D : Module.End R _) x ∈ CliffordAlgebra.evenOdd Q 1) ∧
        (∀ x ∈ CliffordAlgebra.evenOdd Q 1,
          (D : Module.End R _) x ∈ CliffordAlgebra.even Q) :=
  Iff.rfl

/-- A derivation `D` of `CliffordAlgebra Q` is odd if and only if it maps every generator `ι Q v`
into `CliffordAlgebra.even Q`. -/
theorem isOddDerivation_iff_forall_ι (D : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)) :
    IsOddDerivation D ↔
      ∀ v : V, (D : Module.End R (CliffordAlgebra Q)) (ι Q v) ∈ CliffordAlgebra.even Q := by
  refine ⟨fun hD v ↦ hD.2 (ι Q v) (ι_mem_evenOdd_one Q v), fun hι ↦ ?_⟩
  have heven : ∀ x ∈ CliffordAlgebra.even Q,
      (D : Module.End R (CliffordAlgebra Q)) x ∈ CliffordAlgebra.evenOdd Q 1 := by
    intro x hx
    change x ∈ evenOdd Q 0 at hx
    induction x, hx using even_induction with
    | algebraMap r => rw [TauCeti.derivationLieAlgebra.map_algebraMap]; exact zero_mem _
    | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | ι_mul_ι_mul m₁ m₂ x hx ihx =>
      rw [TauCeti.derivationLieAlgebra.leibniz, TauCeti.derivationLieAlgebra.leibniz]
      have h12 : (D : Module.End R _) (ι Q m₁) * ι Q m₂ +
          ι Q m₁ * (D : Module.End R _) (ι Q m₂) ∈ evenOdd Q 1 := Submodule.add_mem _
        ((zero_add (1 : ZMod 2)) ▸ SetLike.mul_mem_graded (hι m₁) (ι_mem_evenOdd_one Q m₂))
        ((add_zero (1 : ZMod 2)) ▸ SetLike.mul_mem_graded (ι_mem_evenOdd_one Q m₁) (hι m₂))
      exact Submodule.add_mem _ ((add_zero (1 : ZMod 2)) ▸ SetLike.mul_mem_graded h12 hx)
        ((zero_add (1 : ZMod 2)) ▸ SetLike.mul_mem_graded (ι_mul_ι_mem_evenOdd_zero Q m₁ m₂) ihx)
  refine ⟨heven, fun x hx ↦ ?_⟩
  change (D : Module.End R _) x ∈ evenOdd Q 0
  induction x, hx using odd_induction with
  | ι v => exact hι v
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | ι_mul_ι_mul m₁ m₂ x hx ihx =>
    rw [TauCeti.derivationLieAlgebra.leibniz]
    exact Submodule.add_mem _ ((by decide : (1 + 1 : ZMod 2) = 0) ▸
      SetLike.mul_mem_graded (heven _ (ι_mul_ι_mem_evenOdd_zero Q m₁ m₂)) hx)
      ((zero_add (0 : ZMod 2)) ▸ SetLike.mul_mem_graded (ι_mul_ι_mem_evenOdd_zero Q m₁ m₂) ihx)

/-- An inner derivation induced by an even element is an even derivation. -/
theorem isEvenDerivation_innerDerivation {z : CliffordAlgebra Q}
    (hz : z ∈ CliffordAlgebra.even Q) : IsEvenDerivation (TauCeti.innerDerivation R z) := by
  rw [isEvenDerivation_iff_forall_ι]
  intro v
  rw [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def]
  exact Submodule.sub_mem _ ((zero_add (1 : ZMod 2)) ▸ SetLike.mul_mem_graded hz
    (ι_mem_evenOdd_one Q v)) ((add_zero (1 : ZMod 2)) ▸ SetLike.mul_mem_graded
    (ι_mem_evenOdd_one Q v) hz)

/-- An inner derivation induced by an odd element is an odd derivation. -/
theorem isOddDerivation_innerDerivation {z : CliffordAlgebra Q}
    (hz : z ∈ CliffordAlgebra.evenOdd Q 1) : IsOddDerivation (TauCeti.innerDerivation R z) := by
  rw [isOddDerivation_iff_forall_ι]
  intro v
  rw [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def]
  change z * ι Q v - ι Q v * z ∈ evenOdd Q 0
  exact Submodule.sub_mem _ ((by decide : (1 + 1 : ZMod 2) = 0) ▸ SetLike.mul_mem_graded hz
    (ι_mem_evenOdd_one Q v)) ((by decide : (1 + 1 : ZMod 2) = 0) ▸ SetLike.mul_mem_graded
    (ι_mem_evenOdd_one Q v) hz)

private def involuteConj : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q) ≃ₗ⁅R⁆
    TauCeti.derivationLieAlgebra R (CliffordAlgebra Q) :=
  TauCeti.derivationLieAlgebraCongr involuteEquiv.toLinearEquiv fun x y ↦ map_mul involute x y

@[simp]
private theorem involuteConj_apply
    (D : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)) (x : CliffordAlgebra Q) :
    (involuteConj D : Module.End R (CliffordAlgebra Q)) x =
      involute ((D : Module.End R (CliffordAlgebra Q)) (involute x)) :=
  TauCeti.derivationLieAlgebraCongr_apply involuteEquiv.toLinearEquiv
    (fun a b ↦ map_mul involute a b) D x

section InvertibleTwo

variable [Invertible (2 : R)]

/-- An element fixed by `CliffordAlgebra.involute` (when `2` is invertible) belongs to
`CliffordAlgebra.evenOdd Q 0`. -/
theorem mem_evenOdd_zero_of_involute_eq {x : CliffordAlgebra Q}
    (hx : involute x = x) : x ∈ evenOdd Q 0 := by
  obtain ⟨⟨e, he⟩, ⟨o, ho⟩, heo, _⟩ := Submodule.existsUnique_add_of_isCompl (evenOdd_isCompl Q) x
  have heo' : e + o = x := heo
  have hinv : e - o = e + o := calc e - o
    _ = involute e + involute o := by
          rw [involute_eq_of_mem_even he, involute_eq_of_mem_odd ho, sub_eq_add_neg]
    _ = involute x := by rw [← map_add, heo']
    _ = e + o := hx.trans heo'.symm
  have h2o : (2 : R) • o = 0 := by
    rw [two_smul]
    calc o + o
      _ = (e + o) - (e - o) := by abel
      _ = 0 := by rw [hinv, sub_self]
  rw [← heo', (isUnit_of_invertible (2 : R)).smul_eq_zero.mp h2o, add_zero]
  exact he

/-- An element negated by `CliffordAlgebra.involute` (when `2` is invertible) belongs to
`CliffordAlgebra.evenOdd Q 1`. -/
theorem mem_evenOdd_one_of_involute_eq_neg {x : CliffordAlgebra Q}
    (hx : involute x = -x) : x ∈ evenOdd Q 1 := by
  obtain ⟨⟨e, he⟩, ⟨o, ho⟩, heo, _⟩ := Submodule.existsUnique_add_of_isCompl (evenOdd_isCompl Q) x
  have heo' : e + o = x := heo
  have hinv : e - o = -(e + o) := calc e - o
    _ = involute e + involute o := by
          rw [involute_eq_of_mem_even he, involute_eq_of_mem_odd ho, sub_eq_add_neg]
    _ = involute x := by rw [← map_add, heo']
    _ = -(e + o) := hx.trans (congrArg Neg.neg heo'.symm)
  have h2e : (2 : R) • e = 0 := by
    rw [two_smul]
    calc e + e
      _ = (e + o) + (e - o) := by abel
      _ = 0 := by rw [hinv, add_neg_cancel]
  rw [← heo', (isUnit_of_invertible (2 : R)).smul_eq_zero.mp h2e, zero_add]
  exact ho

/-- Every derivation `D` of `CliffordAlgebra Q` (when `2` is invertible) splits uniquely as
`D = D₀ + D₁` with `IsEvenDerivation D₀` and `IsOddDerivation D₁`. -/
theorem eq_even_add_odd_derivation (D : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q)) :
    ∃! p : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q) ×
      TauCeti.derivationLieAlgebra R (CliffordAlgebra Q),
      IsEvenDerivation p.1 ∧ IsOddDerivation p.2 ∧ D = p.1 + p.2 := by
  let D₀ := (⅟(2 : R)) • (D + involuteConj D)
  let D₁ := (⅟(2 : R)) • (D - involuteConj D)
  have hD₀ : IsEvenDerivation D₀ := (isEvenDerivation_iff_forall_ι _).2 fun v ↦
    mem_evenOdd_one_of_involute_eq_neg (by
      have hval : (D₀ : Module.End R _) (ι Q v) = (⅟(2 : R)) •
          ((D : Module.End R _) (ι Q v) - involute ((D : Module.End R _) (ι Q v))) := by
        simp only [D₀, SetLike.val_smul, AddMemClass.coe_add, LinearMap.smul_apply,
          LinearMap.add_apply, involuteConj_apply, involute_ι, map_neg, sub_eq_add_neg]
      rw [hval, map_smul, map_sub, involute_involute, ← smul_neg, neg_sub])
  have hD₁ : IsOddDerivation D₁ := (isOddDerivation_iff_forall_ι _).2 fun v ↦
    mem_evenOdd_zero_of_involute_eq (by
      have hval : (D₁ : Module.End R _) (ι Q v) = (⅟(2 : R)) •
          ((D : Module.End R _) (ι Q v) + involute ((D : Module.End R _) (ι Q v))) := by
        simp only [D₁, SetLike.val_smul, AddSubgroupClass.coe_sub, LinearMap.smul_apply,
          LinearMap.sub_apply, involuteConj_apply, involute_ι, map_neg, sub_neg_eq_add]
      rw [hval, map_smul, map_add, involute_involute, add_comm])
  have hsum : D = D₀ + D₁ := by
    dsimp [D₀, D₁]
    rw [← smul_add, add_add_sub_cancel, ← two_smul R D, invOf_smul_smul]
  refine ⟨⟨D₀, D₁⟩, ⟨hD₀, hD₁, hsum⟩, fun ⟨E₀, E₁⟩ ⟨hE₀, hE₁, hEsum⟩ ↦ ?_⟩
  have h0 : E₀ = D₀ := derivation_ext_ι fun v ↦ by
    have hveq : (E₁ : Module.End R _) (ι Q v) + (E₀ : Module.End R _) (ι Q v) =
        (D₁ : Module.End R _) (ι Q v) + (D₀ : Module.End R _) (ι Q v) := by
      have h1 := LinearMap.congr_fun (congrArg Subtype.val (hEsum.symm.trans hsum)) (ι Q v)
      simp only [AddMemClass.coe_add, LinearMap.add_apply] at h1
      rw [add_comm ((E₁ : Module.End R _) (ι Q v)), add_comm ((D₁ : Module.End R _) (ι Q v))]
      exact h1
    obtain ⟨_, _, _, hunique⟩ := Submodule.existsUnique_add_of_isCompl (evenOdd_isCompl Q)
      ((D₁ : Module.End R _) (ι Q v) + (D₀ : Module.End R _) (ι Q v))
    exact congrArg Subtype.val
      ((hunique ⟨_, (isOddDerivation_iff_forall_ι E₁).1 hE₁ v⟩
        ⟨_, (isEvenDerivation_iff_forall_ι E₀).1 hE₀ v⟩ hveq).2.trans
        (hunique ⟨_, (isOddDerivation_iff_forall_ι D₁).1 hD₁ v⟩
          ⟨_, (isEvenDerivation_iff_forall_ι D₀).1 hD₀ v⟩ rfl).2.symm)
  exact Prod.ext h0 (add_left_cancel (h0 ▸ hEsum.symm.trans hsum))

end InvertibleTwo

end Parity

section Bogolyubov

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {Q : QuadraticForm R V}

/-- The **Bogolyubov automorphism** of `CliffordAlgebra Q` induced by a `Q`-isometry
`φ : V ≃ₗ[R] V`. -/
@[expose]
def bogolyubovAut (Q : QuadraticForm R V) (φ : V ≃ₗ[R] V)
    (hφ : ∀ v, Q (φ v) = Q v) : CliffordAlgebra Q ≃ₐ[R] CliffordAlgebra Q :=
  equivOfIsometry ⟨φ, hφ⟩

/-- Defining formula for `CliffordAlgebra.bogolyubovAut`. -/
theorem bogolyubovAut_def (Q : QuadraticForm R V) (φ : V ≃ₗ[R] V)
    (hφ : ∀ v, Q (φ v) = Q v) : bogolyubovAut Q φ hφ = equivOfIsometry ⟨φ, hφ⟩ :=
  rfl

/-- Action of a Bogolyubov automorphism on generators `ι Q v`. -/
@[simp]
theorem bogolyubovAut_ι (Q : QuadraticForm R V) (φ : V ≃ₗ[R] V)
    (hφ : ∀ v, Q (φ v) = Q v) (v : V) : bogolyubovAut Q φ hφ (ι Q v) = ι Q (φ v) := by
  rw [bogolyubovAut, equivOfIsometry_apply, map_apply_ι]
  rfl

/-- Uniqueness of the Bogolyubov automorphism extending a `Q`-isometry `φ : V ≃ₗ[R] V`. -/
theorem bogolyubovAut_unique (Q : QuadraticForm R V) (φ : V ≃ₗ[R] V)
    (hφ : ∀ v, Q (φ v) = Q v) (Φ : CliffordAlgebra Q ≃ₐ[R] CliffordAlgebra Q)
    (hΦ : ∀ v, Φ (ι Q v) = ι Q (φ v)) : Φ = bogolyubovAut Q φ hφ :=
  AlgEquiv.coe_toAlgHom_injective (CliffordAlgebra.hom_ext
    (LinearMap.ext fun v ↦ (hΦ v).trans (bogolyubovAut_ι Q φ hφ v).symm))

private def derivationLiftEnd (Q : QuadraticForm R V) (f : V →ₗ[R] CliffordAlgebra Q) :
    V →ₗ[R] Module.End R (CliffordAlgebra Q × CliffordAlgebra Q) where
  toFun v :=
    { toFun := fun xy ↦ (ι Q v * xy.1, f v * xy.1 + ι Q v * xy.2)
      map_add' := fun _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add, mul_add]; abel
      map_smul' := fun _ _ ↦ by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, mul_smul_comm,
          smul_add] }
  map_add' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by simp [map_add, add_mul])
    (by simp [map_add, add_mul]; abel)
  map_smul' _ _ := LinearMap.ext fun _ ↦ Prod.ext (by simp [map_smul])
    (by simp [map_smul, smul_add])

private theorem derivationLiftEnd_sq (Q : QuadraticForm R V) (f : V →ₗ[R] CliffordAlgebra Q)
    (hf : ∀ v, f v * ι Q v + ι Q v * f v = 0) (v : V) :
    derivationLiftEnd Q f v * derivationLiftEnd Q f v =
      algebraMap R (Module.End R (CliffordAlgebra Q × CliffordAlgebra Q)) (Q v) := by
  refine LinearMap.ext fun xy ↦ Prod.ext ?_ ?_
  · change ι Q v * (ι Q v * xy.1) = Q v • xy.1
    rw [← mul_assoc, ι_sq_scalar, Algebra.smul_def]
  · change f v * (ι Q v * xy.1) + ι Q v * (f v * xy.1 + ι Q v * xy.2) = Q v • xy.2
    have hanti : f v * (ι Q v * xy.1) + ι Q v * (f v * xy.1) = 0 := by
      rw [← mul_assoc, ← mul_assoc, ← add_mul, hf v, zero_mul]
    calc f v * (ι Q v * xy.1) + ι Q v * (f v * xy.1 + ι Q v * xy.2)
      _ = (f v * (ι Q v * xy.1) + ι Q v * (f v * xy.1)) + (ι Q v * ι Q v) * xy.2 := by
          rw [mul_add, mul_assoc]; abel
      _ = Q v • xy.2 := by rw [hanti, zero_add, ι_sq_scalar, Algebra.smul_def]

private def derivationOfSkewLinear (Q : QuadraticForm R V) (f : V →ₗ[R] CliffordAlgebra Q)
    (hf : ∀ v, f v * ι Q v + ι Q v * f v = 0) :
    TauCeti.derivationLieAlgebra R (CliffordAlgebra Q) :=
  let Φ := CliffordAlgebra.lift Q ⟨derivationLiftEnd Q f, derivationLiftEnd_sq Q f hf⟩
  let D : Module.End R (CliffordAlgebra Q) :=
    { toFun := fun a ↦ (Φ a (1, 0)).2
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ by simp [map_smul] }
  have hΦ : ∀ a x y : CliffordAlgebra Q, Φ a (x, y) = (a * x, D a * x + a * y) := by
    intro a
    induction a using CliffordAlgebra.induction with
    | algebraMap r =>
      intro x y
      have hDr : D (algebraMap R (CliffordAlgebra Q) r) = 0 := by
        change (Φ (algebraMap R _ r) (1, 0)).2 = 0
        rw [AlgHom.commutes]
        simp
      rw [AlgHom.commutes, hDr, zero_mul, zero_add]
      ext <;> simp [Algebra.smul_def]
    | ι v =>
      intro x y
      have hDv : D (ι Q v) = f v := by
        change (Φ (ι Q v) (1, 0)).2 = f v
        rw [lift_ι_apply]
        simp [derivationLiftEnd]
      rw [lift_ι_apply, hDv]
      rfl
    | mul a b ha hb =>
      intro x y
      have hDab : D (a * b) = D a * b + a * D b := by
        change (Φ (a * b) (1, 0)).2 = D a * b + a * D b
        rw [map_mul, _root_.mul_apply_eq_comp, hb 1 0, mul_one, mul_zero, add_zero]
        exact (congrArg Prod.snd (ha b (D b * 1))).trans (by rw [mul_one])
      rw [map_mul, _root_.mul_apply_eq_comp, hb x y, ha (b * x) (D b * x + b * y), hDab]
      ext <;> dsimp <;> simp only [mul_add, add_mul, mul_assoc]; abel
    | add a b ha hb =>
      intro x y
      rw [map_add, LinearMap.add_apply, ha x y, hb x y, map_add]
      ext <;> simp [add_mul]; abel
  ⟨D, (TauCeti.mem_derivationLieAlgebra).2 fun a b ↦ by
    change (Φ (a * b) (1, 0)).2 = D a * b + a * D b
    rw [map_mul, _root_.mul_apply_eq_comp, hΦ b 1 0, mul_one, mul_zero, add_zero]
    exact (congrArg Prod.snd (hΦ a b (D b * 1))).trans (by rw [mul_one])⟩

private theorem derivationOfSkewLinear_ι (Q : QuadraticForm R V) (f : V →ₗ[R] CliffordAlgebra Q)
    (hf : ∀ v, f v * ι Q v + ι Q v * f v = 0) (v : V) :
    (derivationOfSkewLinear Q f hf : Module.End R (CliffordAlgebra Q)) (ι Q v) = f v := by
  change (CliffordAlgebra.lift Q ⟨derivationLiftEnd Q f, derivationLiftEnd_sq Q f hf⟩
    (ι Q v) (1, 0)).2 = f v
  rw [lift_ι_apply]
  simp [derivationLiftEnd]

variable [Invertible (2 : R)]

private theorem polar_eq_two_mul_associated (Q : QuadraticForm R V) (x y : V) :
    QuadraticMap.polar Q x y = (2 : R) * QuadraticMap.associated Q x y := by
  have h2 := LinearMap.congr_fun (LinearMap.congr_fun (QuadraticMap.two_nsmul_associated R Q) x) y
  rw [← QuadraticMap.polarBilin_apply_apply]
  change QuadraticMap.polarBilin Q x y = (2 : R) * ((QuadraticMap.associatedHom R Q) x y)
  rw [← h2, LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]

private theorem ι_comp_skew_anticomm (Q : QuadraticForm R V) (ψ : V →ₗ[R] V)
    (hψ : ∀ v w, QuadraticMap.associated Q (ψ v) w + QuadraticMap.associated Q v (ψ w) = 0)
    (v : V) : (ι Q ∘ₗ ψ) v * ι Q v + ι Q v * (ι Q ∘ₗ ψ) v = 0 := by
  simp only [LinearMap.comp_apply, ι_mul_ι_add_swap, polar_eq_two_mul_associated]
  have hdiag : QuadraticMap.associated Q (ψ v) v = 0 := by
    have h0 := hψ v v
    rw [QuadraticMap.associated_isSymm R Q v (ψ v), ← two_mul] at h0
    exact (isUnit_of_invertible (2 : R)).mul_left_cancel (h0.trans (mul_zero _).symm)
  rw [hdiag, mul_zero, map_zero]

/-- The **Bogolyubov derivation** of `CliffordAlgebra Q` extending a linear map `ψ : V →ₗ[R] V`
that is skew-symmetric with respect to `QuadraticMap.associated Q`. -/
def bogolyubovDeriv (Q : QuadraticForm R V) (ψ : V →ₗ[R] V)
    (hψ : ∀ v w, QuadraticMap.associated Q (ψ v) w + QuadraticMap.associated Q v (ψ w) = 0) :
    TauCeti.derivationLieAlgebra R (CliffordAlgebra Q) :=
  derivationOfSkewLinear Q (ι Q ∘ₗ ψ) (ι_comp_skew_anticomm Q ψ hψ)

/-- Defining formula for `CliffordAlgebra.bogolyubovDeriv` on generators `ι Q v`. -/
theorem bogolyubovDeriv_def (Q : QuadraticForm R V) (ψ : V →ₗ[R] V)
    (hψ : ∀ v w, QuadraticMap.associated Q (ψ v) w + QuadraticMap.associated Q v (ψ w) = 0) :
    ∀ v : V, (bogolyubovDeriv Q ψ hψ : Module.End R (CliffordAlgebra Q)) (ι Q v) = ι Q (ψ v) :=
  fun v ↦ derivationOfSkewLinear_ι Q (ι Q ∘ₗ ψ) (ι_comp_skew_anticomm Q ψ hψ) v

/-- Action of a Bogolyubov derivation on generators `ι Q v`. -/
@[simp]
theorem bogolyubovDeriv_ι (Q : QuadraticForm R V) (ψ : V →ₗ[R] V)
    (hψ : ∀ v w, QuadraticMap.associated Q (ψ v) w + QuadraticMap.associated Q v (ψ w) = 0)
    (v : V) : (bogolyubovDeriv Q ψ hψ : Module.End R (CliffordAlgebra Q)) (ι Q v) = ι Q (ψ v) :=
  derivationOfSkewLinear_ι Q (ι Q ∘ₗ ψ) (ι_comp_skew_anticomm Q ψ hψ) v

/-- Every Bogolyubov derivation is an even derivation. -/
theorem isEvenDerivation_bogolyubovDeriv (Q : QuadraticForm R V) (ψ : V →ₗ[R] V)
    (hψ : ∀ v w, QuadraticMap.associated Q (ψ v) w + QuadraticMap.associated Q v (ψ w) = 0) :
    IsEvenDerivation (bogolyubovDeriv Q ψ hψ) :=
  (isEvenDerivation_iff_forall_ι _).2 fun v ↦ by
    rw [bogolyubovDeriv_ι]
    exact ι_mem_evenOdd_one Q _

/-- A derivation agreeing with `ι Q ∘ₗ ψ` on all generators equals `bogolyubovDeriv Q ψ hψ`. -/
theorem bogolyubovDeriv_unique (Q : QuadraticForm R V) (ψ : V →ₗ[R] V)
    (hψ : ∀ v w, QuadraticMap.associated Q (ψ v) w + QuadraticMap.associated Q v (ψ w) = 0)
    (D : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q))
    (hD : ∀ v, (D : Module.End R (CliffordAlgebra Q)) (ι Q v) = ι Q (ψ v)) :
    D = bogolyubovDeriv Q ψ hψ :=
  derivation_ext_ι fun v ↦ (hD v).trans (bogolyubovDeriv_ι Q ψ hψ v).symm

/-- Unique extension of a `QuadraticMap.associated Q`-skew-symmetric endomorphism `ψ : V →ₗ[R] V`
to a derivation of `CliffordAlgebra Q`. -/
theorem existsUnique_derivation_of_isSkew (Q : QuadraticForm R V) (ψ : V →ₗ[R] V)
    (hψ : ∀ v w, QuadraticMap.associated Q (ψ v) w + QuadraticMap.associated Q v (ψ w) = 0) :
    ∃! D : TauCeti.derivationLieAlgebra R (CliffordAlgebra Q),
      ∀ v, (D : Module.End R (CliffordAlgebra Q)) (ι Q v) = ι Q (ψ v) :=
  ⟨bogolyubovDeriv Q ψ hψ, bogolyubovDeriv_ι Q ψ hψ, bogolyubovDeriv_unique Q ψ hψ⟩

private noncomputable def bivectorSkewMap (Q : QuadraticForm R V) (u w : V) : V →ₗ[R] V where
  toFun v := QuadraticMap.polar Q w v • u - QuadraticMap.polar Q u v • w
  map_add' _ _ := by simp only [QuadraticMap.polar_add_right, add_smul]; abel
  map_smul' _ _ := by
    simp only [QuadraticMap.polar_smul_right, RingHom.id_apply, smul_eq_mul, smul_sub, smul_smul]

private theorem isSkew_bivectorSkewMap (Q : QuadraticForm R V) (u w v₁ v₂ : V) :
    QuadraticMap.associated Q (bivectorSkewMap Q u w v₁) v₂ +
      QuadraticMap.associated Q v₁ (bivectorSkewMap Q u w v₂) = 0 := by
  simp only [bivectorSkewMap, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, polar_eq_two_mul_associated]
  rw [QuadraticMap.associated_isSymm R Q v₁ u, QuadraticMap.associated_isSymm R Q v₁ w]
  ring

private theorem innerDerivation_ι_mul_ι (Q : QuadraticForm R V) (u w : V) :
    TauCeti.innerDerivation R (ι Q u * ι Q w) =
      bogolyubovDeriv Q (bivectorSkewMap Q u w) (isSkew_bivectorSkewMap Q u w) := by
  refine bogolyubovDeriv_unique Q _ _ _ fun v ↦ ?_
  rw [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def]
  calc (ι Q u * ι Q w) * ι Q v - ι Q v * (ι Q u * ι Q w)
    _ = ι Q u * (algebraMap R _ (QuadraticMap.polar Q w v) - ι Q v * ι Q w) -
        ι Q v * (ι Q u * ι Q w) := by rw [mul_assoc, ι_mul_ι_comm w v]
    _ = QuadraticMap.polar Q w v • ι Q u -
        (algebraMap R _ (QuadraticMap.polar Q u v) - ι Q v * ι Q u) * ι Q w -
        ι Q v * (ι Q u * ι Q w) := by
        rw [mul_sub, ← Algebra.commutes, ← Algebra.smul_def, ← mul_assoc, ι_mul_ι_comm u v]
    _ = QuadraticMap.polar Q w v • ι Q u - QuadraticMap.polar Q u v • ι Q w := by
        rw [sub_mul, ← Algebra.smul_def, mul_assoc]; abel
    _ = ι Q (bivectorSkewMap Q u w v) := by
        simp only [bivectorSkewMap, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul]

/-- An inner derivation induced by an element in the span of products `ι Q u * ι Q w` is a
Bogolyubov derivation. -/
theorem exists_bogolyubovDeriv_eq_innerDerivation_of_mem_span {z : CliffordAlgebra Q}
    (hz : z ∈ Submodule.span R {x : CliffordAlgebra Q | ∃ u w : V, x = ι Q u * ι Q w}) :
    ∃ (ψ : V →ₗ[R] V)
      (hψ : ∀ v w, QuadraticMap.associated Q (ψ v) w + QuadraticMap.associated Q v (ψ w) = 0),
      TauCeti.innerDerivation R z = bogolyubovDeriv Q ψ hψ := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, w, rfl⟩ := hx
    exact ⟨bivectorSkewMap Q u w, isSkew_bivectorSkewMap Q u w, innerDerivation_ι_mul_ι Q u w⟩
  | zero =>
    refine ⟨0, fun u v ↦ by
      change QuadraticMap.associated Q 0 v + QuadraticMap.associated Q u 0 = 0; simp, ?_⟩
    rw [map_zero]
    exact bogolyubovDeriv_unique Q 0 _ 0 fun v ↦ by
      rw [ZeroMemClass.coe_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  | add x y _ _ ihx ihy =>
    obtain ⟨ψ₁, hψ₁, hx⟩ := ihx
    obtain ⟨ψ₂, hψ₂, hy⟩ := ihy
    have hψ : ∀ v w, QuadraticMap.associated Q ((ψ₁ + ψ₂) v) w +
        QuadraticMap.associated Q v ((ψ₁ + ψ₂) w) = 0 := fun v w ↦ by
      simp only [LinearMap.add_apply, map_add]
      calc QuadraticMap.associated Q (ψ₁ v) w + QuadraticMap.associated Q (ψ₂ v) w +
          (QuadraticMap.associated Q v (ψ₁ w) + QuadraticMap.associated Q v (ψ₂ w))
        _ = (QuadraticMap.associated Q (ψ₁ v) w + QuadraticMap.associated Q v (ψ₁ w)) +
            (QuadraticMap.associated Q (ψ₂ v) w + QuadraticMap.associated Q v (ψ₂ w)) := by abel
        _ = 0 := by rw [hψ₁ v w, hψ₂ v w, add_zero]
    refine ⟨ψ₁ + ψ₂, hψ, ?_⟩
    rw [map_add, hx, hy]
    exact bogolyubovDeriv_unique Q (ψ₁ + ψ₂) hψ
      (bogolyubovDeriv Q ψ₁ hψ₁ + bogolyubovDeriv Q ψ₂ hψ₂) fun v ↦ by simp
  | smul r x _ ihx =>
    obtain ⟨ψ, hψ, hx⟩ := ihx
    have hrψ : ∀ v w, QuadraticMap.associated Q ((r • ψ) v) w +
        QuadraticMap.associated Q v ((r • ψ) w) = 0 := fun v w ↦ by
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, ← mul_add, hψ v w, mul_zero]
    refine ⟨r • ψ, hrψ, ?_⟩
    rw [map_smul, hx]
    exact bogolyubovDeriv_unique Q (r • ψ) hrψ (r • bogolyubovDeriv Q ψ hψ) fun v ↦ by simp

end Bogolyubov

section Commutation

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Invertible (2 : R)]
  {Q : QuadraticForm R V} [LinearOrder I] {b : Module.Basis I R V}

/-- An even basis monomial `basis Q b S` commutes with `ι Q (b k)` whenever `k ∉ S`. -/
theorem commute_basis_ι_of_even_of_notMem (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    {S : Finset I} (hS : Even S.card) {k : I} (hk : k ∉ S) : Commute (basis Q b S) (ι Q (b k)) := by
  rw [Commute, SemiconjBy, basis_mul_ι_of_notMem hb hk, hS.neg_one_pow, one_smul]

/-- An even basis monomial `basis Q b S` anticommutes with `ι Q (b k)` whenever `k ∈ S`. -/
theorem basis_mul_ι_eq_neg_of_even_of_mem (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    {S : Finset I} (hS : Even S.card) {k : I} (hk : k ∈ S) :
    basis Q b S * ι Q (b k) = -(ι Q (b k) * basis Q b S) := by
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨k, hk⟩
  have hodd : Odd (S.card - 1) := Nat.odd_iff.mpr (by have := Nat.even_iff.mp hS; omega)
  rw [basis_mul_ι_of_mem hb hk, hodd.neg_one_pow, neg_one_smul]

/-- An odd basis monomial `basis Q b S` commutes with `ι Q (b k)` whenever `k ∈ S`. -/
theorem commute_basis_ι_of_odd_of_mem (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    {S : Finset I} (hS : Odd S.card) {k : I} (hk : k ∈ S) : Commute (basis Q b S) (ι Q (b k)) := by
  have heven : Even (S.card - 1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hS; omega)
  rw [Commute, SemiconjBy, basis_mul_ι_of_mem hb hk, heven.neg_one_pow, one_smul]

/-- An odd basis monomial `basis Q b S` anticommutes with `ι Q (b k)` whenever `k ∉ S`. -/
theorem basis_mul_ι_eq_neg_of_odd_of_notMem (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    {S : Finset I} (hS : Odd S.card) {k : I} (hk : k ∉ S) :
    basis Q b S * ι Q (b k) = -(ι Q (b k) * basis Q b S) := by
  rw [basis_mul_ι_of_notMem hb hk, hS.neg_one_pow, neg_one_smul]

/-- Commutator `[basis Q b S, ι Q (b k)]` for an even-cardinality subset `S`. -/
theorem basis_commutator_ι_of_even
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) {S : Finset I} (hS : Even S.card) (k : I) :
    basis Q b S * ι Q (b k) - ι Q (b k) * basis Q b S =
      if k ∈ S then -(2 : R) • (ι Q (b k) * basis Q b S) else 0 := by
  by_cases hk : k ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, basis_mul_ι_eq_neg_of_even_of_mem hb hS hk,
      neg_smul, two_smul, sub_eq_add_neg, neg_add]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
      sub_eq_zero.mpr (commute_basis_ι_of_even_of_notMem hb hS hk).eq]

/-- Commutator `[basis Q b S, ι Q (b k)]` for an odd-cardinality subset `S`. -/
theorem basis_commutator_ι_of_odd
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) {S : Finset I} (hS : Odd S.card) (k : I) :
    basis Q b S * ι Q (b k) - ι Q (b k) * basis Q b S =
      if k ∉ S then -(2 : R) • (ι Q (b k) * basis Q b S) else 0 := by
  by_cases hk : k ∈ S
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hk h,
      sub_eq_zero.mpr (commute_basis_ι_of_odd_of_mem hb hS hk).eq]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, basis_mul_ι_eq_neg_of_odd_of_notMem hb hS hk,
      neg_smul, two_smul, sub_eq_add_neg, neg_add]

/-- Anticommutator `{basis Q b S, ι Q (b k)}` for an even-cardinality subset `S`. -/
theorem basis_anticommutator_ι_of_even
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) {S : Finset I} (hS : Even S.card) (k : I) :
    basis Q b S * ι Q (b k) + ι Q (b k) * basis Q b S =
      if k ∈ S then 0 else (2 : R) • (ι Q (b k) * basis Q b S) := by
  by_cases hk : k ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, basis_mul_ι_eq_neg_of_even_of_mem hb hS hk,
      neg_add_cancel]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
      (commute_basis_ι_of_even_of_notMem hb hS hk).eq, two_smul]

/-- Anticommutator `{basis Q b S, ι Q (b k)}` for an odd-cardinality subset `S`. -/
theorem basis_anticommutator_ι_of_odd
    (hb : (QuadraticMap.associated Q).IsOrthoᵢ b) {S : Finset I} (hS : Odd S.card) (k : I) :
    basis Q b S * ι Q (b k) + ι Q (b k) * basis Q b S =
      if k ∈ S then (2 : R) • (ι Q (b k) * basis Q b S) else 0 := by
  by_cases hk : k ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, (commute_basis_ι_of_odd_of_mem hb hS hk).eq,
      two_smul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, basis_mul_ι_eq_neg_of_odd_of_notMem hb hS hk,
      neg_add_cancel]

/-- An orthogonal basis monomial `basis Q b S` of even cardinality lies in
`CliffordAlgebra.evenOdd Q 0`. -/
theorem basis_mem_evenOdd_of_even (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    {S : Finset I} (hS : Even S.card) : basis Q b S ∈ evenOdd Q 0 :=
  mem_evenOdd_zero_of_involute_eq (by rw [involute_basis hb, hS.neg_one_pow, one_smul])

/-- An orthogonal basis monomial `basis Q b S` of odd cardinality lies in
`CliffordAlgebra.evenOdd Q 1`. -/
theorem basis_mem_evenOdd_of_odd (hb : (QuadraticMap.associated Q).IsOrthoᵢ b)
    {S : Finset I} (hS : Odd S.card) : basis Q b S ∈ evenOdd Q 1 :=
  mem_evenOdd_one_of_involute_eq_neg (by rw [involute_basis hb, hS.neg_one_pow, neg_one_smul])

end Commutation

end CliffordAlgebra
