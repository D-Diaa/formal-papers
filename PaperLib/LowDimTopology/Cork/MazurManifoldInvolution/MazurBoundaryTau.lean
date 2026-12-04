/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.Seifert.SeifertGroup
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.GroupTheory.TriangleGroup.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Characteristic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Basic.Nontrivial.Defs
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mazur Contractible Four-Manifolds, Brieskorn Boundary Involution, and Cork-Twist Intersection
Forms

This module develops three foundational algebraic and topological components of Akbulut--Mazur cork
theory under standard Lean axioms:

1. **Mazur-type handlebodies and handle chain complex**: `MazurHandlebody` records the twisting,
   framing, and algebraic linking parameters `(n, m, w)` of a one-`0`-, one-`1`-, and
   one-`2`-handle four-manifold `W(n, m)`, together with its handle-index counts `handleCount`,
   total handle count `totalHandles`, and alternating-sum Euler characteristic `eulerChar`. We
   construct the integral handle chain complex `0 → ℤ → ℤ → ℤ → 0` with boundary maps
   `handleBoundaryTwo` (multiplication by `w`) and `handleBoundaryOne = 0`, characterize vanishing
   of `H₂` (`w ≠ 0`) and `H₁` (`w = ±1`), prove `mazurKirbyLink_contractibleHomology` for every
   unit-linking Mazur handlebody (in particular the Akbulut--Mazur cork `akbulutMazurCork`), and
   exhibit negative witnesses for non-unit and zero linking numbers.

2. **Brieskorn homology sphere fundamental group and symmetric link-exchange involution**: we
   specialize the canonical `TauCeti.TriangleGroup` as `BrieskornTriangleGroup p q r` and
   `TauCeti.OrientableSeifertGroup` as `BrieskornBoundaryGroup p q r b₁ b₂ b₃` modeling
   `π₁(Σ(p, q, r))`, prove perfectness for pairwise coprime `(p, q, r)`, prove nontriviality and
   non-abelianness for `(2, 5, 7)` via an explicit representation into `Equiv.Perm (Fin 7)`,
   construct the symmetric Akbulut--Mazur component-exchange involution `mazurTauEquiv` preserving
   the unimodular surgery linking form `mazurLinkForm` while swapping the dotted `1`-handle and
   `0`-framed `2`-handle, and combine these in `akbulutMazurBoundary_involution_nonTriv`.

3. **Cork-twist preservation of ambient intersection forms**: in a universe-polymorphic algebraic
   Mayer--Vietoris excision framework `CorkMayerVietorisExcision`, we derive bijectivity of
   exterior inclusions from exactness with acyclic cork and homology-sphere boundary terms,
   construct the canonical induced isometry `inducedIsometry`, prove
   `corkTwist_preservesIntersectionForm` (preserving equivalence, symmetry, evenness,
   characteristic elements, nondegeneracy, composition functoriality, and involutivity), verify
   unimodularity invariance under integral congruence (`det_congruence_of_isUnit_det` and
   `isUnit_det_congruence_iff`), and supply concrete even hyperbolic and odd indefinite witnesses.
-/

universe u v w

public section

namespace LowDimTopology.MazurTorelliCollar

open LinearMap
open scoped Matrix

/-! ### Section 1: Mazur-Type Contractible Four-Manifolds and Handle Chain Complex -/

/-- Combinatorial Kirby-calculus parameters of a Mazur-type four-manifold `W(n, m)` built from one
`0`-handle, one `1`-handle, and one `2`-handle attached along a curve with algebraic winding /
linking number `linkingNumber` across the `1`-handle. -/
@[ext]
structure MazurHandlebody where
  /-- Twisting parameter `n` of the attaching circle in the `1`-handle. -/
  twisting : ℤ
  /-- Framing integer `m` of the `2`-handle. -/
  framing : ℤ
  /-- Algebraic linking (winding) number `w` between the `2`-handle attaching circle and the
  `1`-handle belt sphere. -/
  linkingNumber : ℤ
  deriving DecidableEq, Repr

/-- The canonical Akbulut--Mazur cork `W⁻(0, 0)` with twisting `0`, framing `0`, and algebraic
linking number `1`. -/
def akbulutMazurCork : MazurHandlebody :=
  ⟨0, 0, 1⟩

@[simp]
theorem akbulutMazurCork_twisting : akbulutMazurCork.twisting = 0 := by
  rfl

@[simp]
theorem akbulutMazurCork_framing : akbulutMazurCork.framing = 0 := by
  rfl

@[simp]
theorem akbulutMazurCork_linkingNumber : akbulutMazurCork.linkingNumber = 1 := by
  rfl

/-- Negative-witness handlebody with algebraic linking number `2` (non-unit `w`, yielding
`H₁ ≅ ℤ/2ℤ`). -/
def nonContractibleDoubleLink : MazurHandlebody :=
  ⟨0, 0, 2⟩

@[simp]
theorem nonContractibleDoubleLink_linkingNumber : nonContractibleDoubleLink.linkingNumber = 2 := by
  rfl

/-- Handle-index counts `(c₀, c₁, c₂, c₃, c₄) = (1, 1, 1, 0, 0)` of a Mazur-type `4`-manifold. -/
def MazurHandlebody.handleCount (_ : MazurHandlebody) : Fin 5 → ℕ :=
  ![1, 1, 1, 0, 0]

theorem MazurHandlebody.handleCount_def (W : MazurHandlebody) :
    W.handleCount = ![1, 1, 1, 0, 0] := by
  rfl

@[simp]
theorem MazurHandlebody.handleCount_zero (W : MazurHandlebody) : W.handleCount 0 = 1 := by
  rfl

@[simp]
theorem MazurHandlebody.handleCount_one (W : MazurHandlebody) : W.handleCount 1 = 1 := by
  rfl

@[simp]
theorem MazurHandlebody.handleCount_two (W : MazurHandlebody) : W.handleCount 2 = 1 := by
  rfl

@[simp]
theorem MazurHandlebody.handleCount_three (W : MazurHandlebody) : W.handleCount 3 = 0 := by
  rfl

@[simp]
theorem MazurHandlebody.handleCount_four (W : MazurHandlebody) : W.handleCount 4 = 0 := by
  rfl

/-- Total number of handles `∑ k, c_k = 3` in a Mazur-type handlebody. -/
def MazurHandlebody.totalHandles (W : MazurHandlebody) : ℕ :=
  ∑ i : Fin 5, W.handleCount i

@[simp]
theorem MazurHandlebody.totalHandles_eq (W : MazurHandlebody) : W.totalHandles = 3 := by
  simp [MazurHandlebody.totalHandles, Fin.sum_univ_five]

/-- Handle Euler characteristic `χ(W) = ∑_{k=0}^4 (-1)^k c_k` of a Mazur-type handlebody. -/
def MazurHandlebody.eulerChar (W : MazurHandlebody) : ℤ :=
  ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) * (W.handleCount i : ℤ)

theorem MazurHandlebody.eulerChar_def (W : MazurHandlebody) :
    W.eulerChar = ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) * (W.handleCount i : ℤ) := by
  rfl

/-- Every Mazur-type handlebody has Euler characteristic `1`. -/
@[simp]
theorem MazurHandlebody.eulerChar_eq_one (W : MazurHandlebody) : W.eulerChar = 1 := by
  simp [MazurHandlebody.eulerChar, Fin.sum_univ_five]

/-- Turning the handle counts upside down (`c_k ↦ c_{4-k}`) preserves the Euler characteristic. -/
theorem MazurHandlebody.eulerChar_upsideDown (W : MazurHandlebody) :
    (∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) * (W.handleCount (Fin.rev i) : ℤ)) = 1 := by
  simp [Fin.sum_univ_five, Fin.rev]

/-- The cellular handle boundary operator `∂₂ : C₂(W) → C₁(W)` on `ℤ →ₗ[ℤ] ℤ`, acting as
multiplication by the algebraic linking number `W.linkingNumber`. -/
def MazurHandlebody.handleBoundaryTwo (W : MazurHandlebody) : ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mulLeft ℤ W.linkingNumber

theorem MazurHandlebody.handleBoundaryTwo_def (W : MazurHandlebody) :
    W.handleBoundaryTwo = LinearMap.mulLeft ℤ W.linkingNumber := by
  rfl

@[simp]
theorem MazurHandlebody.handleBoundaryTwo_apply (W : MazurHandlebody) (x : ℤ) :
    W.handleBoundaryTwo x = W.linkingNumber * x := by
  rfl

/-- The cellular handle boundary operator `∂₁ : C₁(W) → C₀(W)` on `ℤ →ₗ[ℤ] ℤ`, which vanishes
because there is a single `0`-handle. -/
def MazurHandlebody.handleBoundaryOne (_ : MazurHandlebody) : ℤ →ₗ[ℤ] ℤ :=
  0

theorem MazurHandlebody.handleBoundaryOne_def (W : MazurHandlebody) :
    W.handleBoundaryOne = 0 := by
  rfl

@[simp]
theorem MazurHandlebody.handleBoundaryOne_apply (W : MazurHandlebody) (x : ℤ) :
    W.handleBoundaryOne x = 0 := by
  rfl

/-- Chain-complex identity `∂₁ ∘ ∂₂ = 0` for the handle complex of a Mazur handlebody. -/
@[simp]
theorem MazurHandlebody.handleBoundaryOne_comp_two (W : MazurHandlebody) :
    W.handleBoundaryOne.comp W.handleBoundaryTwo = 0 := by
  ext
  simp

/-- Second integral handle homology `H₂(W; ℤ) = ker(∂₂)`. -/
abbrev MazurHandlebody.handleH2 (W : MazurHandlebody) : Type :=
  LinearMap.ker W.handleBoundaryTwo

/-- First integral handle homology `H₁(W; ℤ) = C₁ / im(∂₂)`. -/
abbrev MazurHandlebody.handleH1 (W : MazurHandlebody) : Type :=
  ℤ ⧸ LinearMap.range W.handleBoundaryTwo

/-- Zeroth integral handle homology `H₀(W; ℤ) = C₀ / im(∂₁)`. -/
abbrev MazurHandlebody.handleH0 (W : MazurHandlebody) : Type :=
  ℤ ⧸ LinearMap.range W.handleBoundaryOne

/-- The zeroth handle homology `H₀(W; ℤ)` is canonically isomorphic to `ℤ`. -/
def MazurHandlebody.handleH0EquivInt (W : MazurHandlebody) : W.handleH0 ≃ₗ[ℤ] ℤ :=
  Submodule.quotEquivOfEqBot (LinearMap.range W.handleBoundaryOne) (by
    rw [W.handleBoundaryOne_def, LinearMap.range_zero])

/-- Evaluation of `handleH0EquivInt` on a quotient representative. -/
theorem MazurHandlebody.handleH0EquivInt_mk (W : MazurHandlebody) (x : ℤ) :
    W.handleH0EquivInt (Submodule.Quotient.mk x) = x := by
  rfl

/-- Membership in the range of `∂₂` is divisibility by `W.linkingNumber`. -/
theorem MazurHandlebody.mem_range_handleBoundaryTwo_iff (W : MazurHandlebody) (y : ℤ) :
    y ∈ LinearMap.range W.handleBoundaryTwo ↔ W.linkingNumber ∣ y := by
  simp only [LinearMap.mem_range, handleBoundaryTwo_apply, dvd_iff_exists_eq_mul_right, eq_comm]

/-- `H₂(W; ℤ)` vanishes if and only if the algebraic linking number `W.linkingNumber` is nonzero. -/
theorem MazurHandlebody.subsingleton_handleH2_iff (W : MazurHandlebody) :
    Subsingleton W.handleH2 ↔ W.linkingNumber ≠ 0 := by
  constructor
  · intro hsub hw0
    have h1 : (⟨1, by simp [hw0]⟩ : W.handleH2) = 0 := Subsingleton.elim _ _
    have hval : (1 : ℤ) = 0 := congrArg Subtype.val h1
    norm_num at hval
  · intro hw
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha : W.linkingNumber * a.1 = 0 := a.2
    have hb : W.linkingNumber * b.1 = 0 := b.2
    have ha0 : a.1 = 0 := (mul_eq_zero.mp ha).resolve_left hw
    have hb0 : b.1 = 0 := (mul_eq_zero.mp hb).resolve_left hw
    rw [ha0, hb0]

/-- `H₁(W; ℤ)` vanishes if and only if `W.linkingNumber` is a unit in `ℤ`. -/
theorem MazurHandlebody.subsingleton_handleH1_iff_isUnit (W : MazurHandlebody) :
    Subsingleton W.handleH1 ↔ IsUnit W.linkingNumber := by
  constructor
  · intro hsub
    have h1 : (Submodule.Quotient.mk 1 : W.handleH1) = 0 := Subsingleton.elim _ _
    rw [Submodule.Quotient.mk_eq_zero, W.mem_range_handleBoundaryTwo_iff] at h1
    exact isUnit_of_dvd_one h1
  · intro hu
    refine ⟨fun a b => ?_⟩
    refine Submodule.Quotient.induction_on _ a fun x => ?_
    refine Submodule.Quotient.induction_on _ b fun y => ?_
    rw [Submodule.Quotient.eq, W.mem_range_handleBoundaryTwo_iff]
    exact hu.dvd

/-- `H₁(W; ℤ)` vanishes if and only if `W.linkingNumber = 1 ∨ W.linkingNumber = -1`. -/
theorem MazurHandlebody.subsingleton_handleH1_iff (W : MazurHandlebody) :
    Subsingleton W.handleH1 ↔ W.linkingNumber = 1 ∨ W.linkingNumber = -1 := by
  rw [W.subsingleton_handleH1_iff_isUnit, Int.isUnit_iff]

/-- Every Mazur-type handlebody with algebraic linking number `±1` has the integral homology and
Euler characteristic of a contractible four-manifold: `χ(W) = 1`, `H₂(W) = 0`, `H₁(W) = 0`, and
`H₀(W) ≃ ℤ`. -/
theorem mazurKirbyLink_contractibleHomology (W : MazurHandlebody)
    (hw : W.linkingNumber = 1 ∨ W.linkingNumber = -1) :
    W.eulerChar = 1 ∧
      Subsingleton W.handleH2 ∧
      Subsingleton W.handleH1 ∧
      Nonempty (W.handleH0 ≃ₗ[ℤ] ℤ) := by
  have hne : W.linkingNumber ≠ 0 := by
    rcases hw with h | h <;> linarith
  exact ⟨W.eulerChar_eq_one,
    W.subsingleton_handleH2_iff.mpr hne,
    W.subsingleton_handleH1_iff.mpr hw,
    ⟨W.handleH0EquivInt⟩⟩

/-- Specialization of `mazurKirbyLink_contractibleHomology` to the canonical Akbulut--Mazur cork
`W⁻(0, 0)`. -/
theorem akbulutMazurCork_contractibleHomology :
    akbulutMazurCork.eulerChar = 1 ∧
      Subsingleton akbulutMazurCork.handleH2 ∧
      Subsingleton akbulutMazurCork.handleH1 ∧
      Nonempty (akbulutMazurCork.handleH0 ≃ₗ[ℤ] ℤ) :=
  mazurKirbyLink_contractibleHomology akbulutMazurCork (Or.inl rfl)

/-- Negative witness: for `W = ⟨0, 0, 2⟩`, the class `[1] ∈ H₁(W; ℤ)` is nonzero. -/
theorem nonContractibleDoubleLink_mk_one_ne_zero :
    (Submodule.Quotient.mk 1 : nonContractibleDoubleLink.handleH1) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero, nonContractibleDoubleLink.mem_range_handleBoundaryTwo_iff] at h
  norm_num [nonContractibleDoubleLink] at h

/-- Negative witness: `H₁(W; ℤ)` is nontrivial when the linking number is `2`. -/
theorem nontrivial_handleH1_doubleLink : Nontrivial nonContractibleDoubleLink.handleH1 :=
  ⟨⟨Submodule.Quotient.mk 1, 0, nonContractibleDoubleLink_mk_one_ne_zero⟩⟩

/-- Negative witness: `H₁(W; ℤ)` is not subsingleton when the linking number is `2`. -/
theorem not_subsingleton_handleH1_doubleLink : ¬ Subsingleton nonContractibleDoubleLink.handleH1 :=
  not_subsingleton_iff_nontrivial.mpr nontrivial_handleH1_doubleLink

/-- Negative witness: `H₂(W; ℤ)` is nontrivial when the linking number is `0`. -/
theorem not_subsingleton_handleH2_zeroLink :
    ¬ Subsingleton (MazurHandlebody.mk 0 0 0).handleH2 := by
  rw [(MazurHandlebody.mk 0 0 0).subsingleton_handleH2_iff]
  simp

/-! ### Section 2: Brieskorn Boundary Fundamental Group and Symmetric Link-Exchange Involution -/

/-- The von Dyck triangle group `Δ(p, q, r) = ⟨x, y, z | x^p = y^q = z^r = zyx = 1⟩`, arising as
the orbifold quotient of `π₁(Σ(p, q, r))` by its central Seifert fiber. -/
abbrev BrieskornTriangleGroup (p q r : ℕ) : Type :=
  TauCeti.TriangleGroup p q r

/-- First generator `a` of `BrieskornTriangleGroup p q r`. -/
def brieskornGenA (p q r : ℕ) : BrieskornTriangleGroup p q r :=
  TauCeti.TriangleGroup.x p q r

/-- Second generator `b` of `BrieskornTriangleGroup p q r`. -/
def brieskornGenB (p q r : ℕ) : BrieskornTriangleGroup p q r :=
  TauCeti.TriangleGroup.y p q r

theorem brieskornGenA_def (p q r : ℕ) :
    brieskornGenA p q r = TauCeti.TriangleGroup.x p q r := by
  rfl

theorem brieskornGenB_def (p q r : ℕ) :
    brieskornGenB p q r = TauCeti.TriangleGroup.y p q r := by
  rfl

/-- The generator relation `a^p = 1` in `BrieskornTriangleGroup p q r`. -/
theorem brieskornGenA_pow (p q r : ℕ) : (brieskornGenA p q r) ^ p = 1 :=
  TauCeti.TriangleGroup.x_pow p q r

/-- The generator relation `b^q = 1` in `BrieskornTriangleGroup p q r`. -/
theorem brieskornGenB_pow (p q r : ℕ) : (brieskornGenB p q r) ^ q = 1 :=
  TauCeti.TriangleGroup.y_pow p q r

/-- The generator relation `(ab)^r = 1` in `BrieskornTriangleGroup p q r`. -/
theorem brieskornGenAB_pow (p q r : ℕ) :
    (brieskornGenA p q r * brieskornGenB p q r) ^ r = 1 := by
  have hconj : brieskornGenA p q r * brieskornGenB p q r =
      TauCeti.TriangleGroup.x p q r *
        (TauCeti.TriangleGroup.y p q r * TauCeti.TriangleGroup.x p q r) *
        (TauCeti.TriangleGroup.x p q r)⁻¹ := by
    rw [brieskornGenA_def, brieskornGenB_def]
    group
  rw [hconj, conj_pow, TauCeti.TriangleGroup.y_mul_x_pow]
  group

/-- Universal property for constructing homomorphisms out of `BrieskornTriangleGroup p q r`. -/
def brieskornTriangleLift {G : Type*} [Group G] {p q r : ℕ} (a b : G)
    (ha : a ^ p = 1) (hb : b ^ q = 1) (hab : (a * b) ^ r = 1) :
    BrieskornTriangleGroup p q r →* G :=
  TauCeti.TriangleGroup.lift a b (b * a)⁻¹ ha hb
    (by
      have hba : (b * a) ^ r = 1 := by
        have hconj : b * a = a⁻¹ * (a * b) * (a⁻¹)⁻¹ := by group
        rw [hconj, conj_pow, hab]
        group
      rw [inv_pow, hba, inv_one])
    (by group)

@[simp]
theorem brieskornTriangleLift_genA {G : Type*} [Group G] {p q r : ℕ} (a b : G)
    (ha : a ^ p = 1) (hb : b ^ q = 1) (hab : (a * b) ^ r = 1) :
    brieskornTriangleLift a b ha hb hab (brieskornGenA p q r) = a :=
  TauCeti.TriangleGroup.lift_x a b (b * a)⁻¹ ha hb _ _

@[simp]
theorem brieskornTriangleLift_genB {G : Type*} [Group G] {p q r : ℕ} (a b : G)
    (ha : a ^ p = 1) (hb : b ^ q = 1) (hab : (a * b) ^ r = 1) :
    brieskornTriangleLift a b ha hb hab (brieskornGenB p q r) = b :=
  TauCeti.TriangleGroup.lift_y a b (b * a)⁻¹ ha hb _ _

private theorem eq_one_of_pow_eq_one_of_coprime {G : Type*} [Group G] {g : G} {m n : ℕ}
    (hm : g ^ m = 1) (hn : g ^ n = 1) (hcop : Nat.Coprime m n) : g = 1 := by
  have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n := by
    have hg := Nat.gcd_eq_gcd_ab m n
    rw [hcop.gcd_eq_one] at hg
    simpa using hg
  have hzm : g ^ (m : ℤ) = 1 := by simpa using hm
  have hzn : g ^ (n : ℤ) = 1 := by simpa using hn
  calc
    g = g ^ (1 : ℤ) := (zpow_one g).symm
    _ = g ^ ((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n) := by rw [← hbez]
    _ = (g ^ (m : ℤ)) ^ (Nat.gcdA m n) * (g ^ (n : ℤ)) ^ (Nat.gcdB m n) := by
          rw [zpow_add, zpow_mul, zpow_mul]
    _ = 1 := by rw [hzm, hzn, one_zpow, one_zpow, mul_one]

/-- For pairwise coprime `(p, q, r)`, every homomorphism from `BrieskornTriangleGroup p q r` into
an abelian group is trivial (equivalently, `Δ(p, q, r)` is perfect with trivial abelianization). -/
theorem brieskornTriangleGroup_hom_commGroup_eq_one {p q r : ℕ}
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r)
    {A : Type*} [CommGroup A] (φ : BrieskornTriangleGroup p q r →* A) :
    φ = 1 := by
  set u : A := φ (brieskornGenA p q r)
  set v : A := φ (brieskornGenB p q r)
  have hu_p : u ^ p = 1 := by
    rw [← map_pow, brieskornGenA_pow, map_one]
  have hv_q : v ^ q = 1 := by
    rw [← map_pow, brieskornGenB_pow, map_one]
  have huv_r : (u * v) ^ r = 1 := by
    rw [← map_mul, ← map_pow, brieskornGenAB_pow, map_one]
  have hu_rq : u ^ (r * q) = 1 := by
    calc
      u ^ (r * q) = u ^ (r * q) * (v ^ q) ^ r := by rw [hv_q, one_pow, mul_one]
      _ = (u ^ r) ^ q * (v ^ r) ^ q := by
        rw [pow_mul, ← pow_mul v q r, mul_comm q r, pow_mul]
      _ = (u ^ r * v ^ r) ^ q := by rw [← mul_pow]
      _ = ((u * v) ^ r) ^ q := by rw [← mul_pow]
      _ = 1 := by rw [huv_r, one_pow]
  have hu1 : u = 1 :=
    eq_one_of_pow_eq_one_of_coprime hu_p hu_rq (hpr.mul_right hpq)
  have hv_r : v ^ r = 1 := by
    simpa [hu1] using huv_r
  have hv1 : v = 1 :=
    eq_one_of_pow_eq_one_of_coprime hv_q hv_r hqr
  exact TauCeti.TriangleGroup.hom_ext p q r
    (by rw [← brieskornGenA_def]; exact hu1)
    (by rw [← brieskornGenB_def]; exact hv1)

/-- The Seifert fundamental group presentation `π₁(Σ(p, q, r))` with Seifert parameters
`(b₁, b₂, b₃)`, realized via the canonical genus-`0`, `3`-singular-fiber
`TauCeti.OrientableSeifertGroup`. -/
abbrev BrieskornBoundaryGroup (p q r : ℕ) (b₁ b₂ b₃ : ℤ) : Type :=
  TauCeti.OrientableSeifertGroup 0 3 0 Fin.elim0 Fin.elim0 ![p, q, r] ![b₁, b₂, b₃]

/-- The canonical fundamental group `π₁(Σ(2, 5, 7))` of the Akbulut--Mazur cork boundary, using the
unimodular Seifert parameters `b₁ = 1`, `b₂ = -1`, `b₃ = -2` satisfying
`35·1 + 14·(-1) + 10·(-2) = 1`. -/
abbrev Brieskorn257Group : Type :=
  BrieskornBoundaryGroup 2 5 7 1 (-1) (-2)

/-- Quotient homomorphism `π₁(Σ(p, q, r)) → Δ(p, q, r)` killing the central Seifert fiber `h`. -/
def brieskornBoundaryToTriangle (p q r : ℕ) (b₁ b₂ b₃ : ℤ) :
    BrieskornBoundaryGroup p q r b₁ b₂ b₃ →* BrieskornTriangleGroup p q r :=
  TauCeti.OrientableSeifertGroup.lift Fin.elim0 Fin.elim0
    ![brieskornGenA p q r, brieskornGenB p q r,
      (brieskornGenA p q r * brieskornGenB p q r)⁻¹] 1
    (fun i => i.elim0) (fun i => i.elim0)
    (fun _ => commutatorElement_one_right _)
    (fun j => by
      fin_cases j
      · simp [brieskornGenA_pow]
      · simp [brieskornGenB_pow]
      · change ((brieskornGenA p q r * brieskornGenB p q r)⁻¹) ^ r *
            (1 : BrieskornTriangleGroup p q r) ^ b₃ = 1
        rw [inv_pow, brieskornGenAB_pow, inv_one, one_zpow, mul_one])
    (by
      simp only [List.ofFn_zero, List.ofFn_succ, List.prod_nil, List.prod_cons,
        Matrix.cons_val_zero, Matrix.cons_val_succ, zpow_zero]
      group)

@[simp]
theorem brieskornBoundaryToTriangle_x_zero (p q r : ℕ) (b₁ b₂ b₃ : ℤ) :
    brieskornBoundaryToTriangle p q r b₁ b₂ b₃ (TauCeti.OrientableSeifertGroup.x 0) =
      brieskornGenA p q r :=
  TauCeti.OrientableSeifertGroup.lift_x _ _ _ _ _ _ _ _ _ 0

@[simp]
theorem brieskornBoundaryToTriangle_x_one (p q r : ℕ) (b₁ b₂ b₃ : ℤ) :
    brieskornBoundaryToTriangle p q r b₁ b₂ b₃ (TauCeti.OrientableSeifertGroup.x 1) =
      brieskornGenB p q r :=
  TauCeti.OrientableSeifertGroup.lift_x _ _ _ _ _ _ _ _ _ 1

@[simp]
theorem brieskornBoundaryToTriangle_h (p q r : ℕ) (b₁ b₂ b₃ : ℤ) :
    brieskornBoundaryToTriangle p q r b₁ b₂ b₃ TauCeti.OrientableSeifertGroup.h = 1 :=
  TauCeti.OrientableSeifertGroup.lift_h _ _ _ _ _ _ _ _ _

/-- The Seifert-fiber quotient `π₁(Σ(p, q, r)) → Δ(p, q, r)` is surjective. -/
theorem brieskornBoundaryToTriangle_surjective (p q r : ℕ) (b₁ b₂ b₃ : ℤ) :
    Function.Surjective (brieskornBoundaryToTriangle p q r b₁ b₂ b₃) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff,
    ← TauCeti.TriangleGroup.closure_x_y (a := p) (b := q) (c := r), Subgroup.closure_le]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · exact ⟨TauCeti.OrientableSeifertGroup.x 0, by
      rw [brieskornBoundaryToTriangle_x_zero, brieskornGenA_def]⟩
  · exact ⟨TauCeti.OrientableSeifertGroup.x 1, by
      rw [brieskornBoundaryToTriangle_x_one, brieskornGenB_def]⟩

/-- `π₁(Σ(2, 5, 7))` is perfect: every homomorphism from `Brieskorn257Group` into an abelian group
is trivial, reflecting `H₁(Σ(2, 5, 7); ℤ) = 0`. -/
theorem brieskorn257Group_hom_commGroup_eq_one {A : Type*} [CommGroup A]
    (φ : Brieskorn257Group →* A) : φ = 1 := by
  set x₁ : A := φ (TauCeti.OrientableSeifertGroup.x 0)
  set x₂ : A := φ (TauCeti.OrientableSeifertGroup.x 1)
  set x₃ : A := φ (TauCeti.OrientableSeifertGroup.x 2)
  set h : A := φ TauCeti.OrientableSeifertGroup.h
  have hr1 : x₁ ^ 2 * h = 1 := by
    have hrel := congrArg φ (TauCeti.OrientableSeifertGroup.seifert_rel
      (g := 0) (r := 3) (b := 0) (ε := Fin.elim0) (δ := Fin.elim0)
      (α := ![2, 5, 7]) (β := ![1, -1, -2]) 0)
    simpa [x₁, h] using hrel
  have hr2 : x₂ ^ 5 * h⁻¹ = 1 := by
    have hrel := congrArg φ (TauCeti.OrientableSeifertGroup.seifert_rel
      (g := 0) (r := 3) (b := 0) (ε := Fin.elim0) (δ := Fin.elim0)
      (α := ![2, 5, 7]) (β := ![1, -1, -2]) 1)
    simpa [x₂, h] using hrel
  have hr3 : x₃ ^ 7 * (h ^ (2 : ℤ))⁻¹ = 1 := by
    have hrel := congrArg φ (TauCeti.OrientableSeifertGroup.seifert_rel
      (g := 0) (r := 3) (b := 0) (ε := Fin.elim0) (δ := Fin.elim0)
      (α := ![2, 5, 7]) (β := ![1, -1, -2]) 2)
    simpa [x₃, h] using hrel
  have hprod : x₁ * x₂ * x₃ = 1 := by
    have hsurf := congrArg φ (TauCeti.OrientableSeifertGroup.surface_rel
      (g := 0) (r := 3) (b := 0) (ε := Fin.elim0) (δ := Fin.elim0)
      (α := ![2, 5, 7]) (β := ![1, -1, -2]))
    simp only [List.ofFn_zero, List.ofFn_succ, List.prod_nil, List.prod_cons,
      zpow_zero, one_mul, mul_one, map_mul, map_one, ← mul_assoc] at hsurf
    exact hsurf
  have hx1_sq : x₁ ^ 2 = h⁻¹ := eq_inv_of_mul_eq_one_left hr1
  have hx2_five : x₂ ^ 5 = h := eq_of_mul_inv_eq_one hr2
  have hx3_seven : x₃ ^ 7 = h ^ 2 := by
    have := eq_of_mul_inv_eq_one hr3
    simpa using this
  have hh : h = 1 := by
    have h70 : (x₁ * x₂ * x₃) ^ 70 = 1 := by rw [hprod, one_pow]
    have hcalc : (x₁ * x₂ * x₃) ^ 70 = h⁻¹ := by
      calc
        (x₁ * x₂ * x₃) ^ 70 = (x₁ ^ 2) ^ 35 * (x₂ ^ 5) ^ 14 * (x₃ ^ 7) ^ 10 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        _ = (h⁻¹) ^ 35 * h ^ 14 * (h ^ 2) ^ 10 := by rw [hx1_sq, hx2_five, hx3_seven]
        _ = h⁻¹ := by group
    rw [hcalc] at h70
    exact inv_eq_one.mp h70
  have hx1_2 : x₁ ^ 2 = 1 := by simpa [hh] using hx1_sq
  have hx2_5 : x₂ ^ 5 = 1 := by simpa [hh] using hx2_five
  have hx3_7 : x₃ ^ 7 = 1 := by simpa [hh] using hx3_seven
  have hx1 : x₁ = 1 := by
    have h35 : (x₁ * x₂ * x₃) ^ 35 = 1 := by rw [hprod, one_pow]
    have hcalc : (x₁ * x₂ * x₃) ^ 35 = x₁ := by
      calc
        (x₁ * x₂ * x₃) ^ 35 = (x₁ ^ 2) ^ 17 * x₁ * (x₂ ^ 5) ^ 7 * (x₃ ^ 7) ^ 5 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          group
        _ = x₁ := by rw [hx1_2, hx2_5, hx3_7]; group
    rw [hcalc] at h35
    exact h35
  have hx2 : x₂ = 1 := by
    have h14 : (x₁ * x₂ * x₃) ^ 14 = 1 := by rw [hprod, one_pow]
    have hx2_14 : x₂ ^ 14 = 1 := by
      have hcalc : (x₁ * x₂ * x₃) ^ 14 = x₂ ^ 14 := by
        calc
          (x₁ * x₂ * x₃) ^ 14 = x₁ ^ 14 * x₂ ^ 14 * (x₃ ^ 7) ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul]
          _ = x₂ ^ 14 := by rw [hx1, hx3_7]; group
      rw [hcalc] at h14
      exact h14
    exact eq_one_of_pow_eq_one_of_coprime hx2_5 hx2_14 (by decide)
  have hx3 : x₃ = 1 := by simpa [hx1, hx2] using hprod
  exact TauCeti.OrientableSeifertGroup.hom_ext
    (fun i => i.elim0) (fun i => i.elim0)
    (fun j => by
      fin_cases j
      · exact hx1
      · exact hx2
      · exact hx3)
    hh

/-- Explicit permutation image of generator `a` in `Equiv.Perm (Fin 7)`: `(0 1)(2 3)`. -/
private def brieskornPermA : Equiv.Perm (Fin 7) where
  toFun := ![1, 0, 3, 2, 4, 5, 6]
  invFun := ![1, 0, 3, 2, 4, 5, 6]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Explicit permutation image of generator `b` in `Equiv.Perm (Fin 7)`: `(0 2 4 5 6)`. -/
private def brieskornPermB : Equiv.Perm (Fin 7) where
  toFun := ![2, 1, 4, 3, 5, 6, 0]
  invFun := ![6, 1, 0, 3, 2, 4, 5]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem brieskornPermA_eq_cycle :
    brieskornPermA = c[(0 : Fin 7), 1] * c[(2 : Fin 7), 3] := by
  ext i
  fin_cases i <;> decide

private theorem brieskornPermB_eq_cycle :
    brieskornPermB = c[(0 : Fin 7), 2, 4, 5, 6] := by
  ext i
  fin_cases i <;> decide

private theorem brieskornPermA_sq : brieskornPermA ^ 2 = 1 := by
  ext i
  fin_cases i <;> decide

private theorem brieskornPermB_five : brieskornPermB ^ 5 = 1 := by
  ext i
  fin_cases i <;> decide

private theorem brieskornPermAB_seven : (brieskornPermA * brieskornPermB) ^ 7 = 1 := by
  ext i
  fin_cases i <;> decide

private theorem brieskornPermA_ne_one : brieskornPermA ≠ 1 := by
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 7) => σ 0) h
  revert h0
  decide

private theorem brieskornPerm_not_comm :
    brieskornPermA * brieskornPermB ≠ brieskornPermB * brieskornPermA := by
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 7) => σ 0) h
  revert h0
  decide

/-- Nontrivial permutation representation `Δ(2, 5, 7) →* Perm (Fin 7)` sending `a ↦ (0 1)(2 3)` and
`b ↦ (0 2 4 5 6)` (so `ab = (0 3 2 4 5 6 1)` is a `7`-cycle). -/
def brieskorn257ToPerm : BrieskornTriangleGroup 2 5 7 →* Equiv.Perm (Fin 7) :=
  brieskornTriangleLift brieskornPermA brieskornPermB
    brieskornPermA_sq brieskornPermB_five brieskornPermAB_seven

/-- `BrieskornTriangleGroup 2 5 7` is nontrivial. -/
theorem nontrivial_brieskornTriangleGroup_257 : Nontrivial (BrieskornTriangleGroup 2 5 7) := by
  refine ⟨⟨brieskornGenA 2 5 7, 1, fun h => ?_⟩⟩
  have hmap := congrArg brieskorn257ToPerm h
  simp only [brieskorn257ToPerm, brieskornTriangleLift_genA, map_one] at hmap
  exact brieskornPermA_ne_one hmap

/-- `BrieskornTriangleGroup 2 5 7` is non-abelian. -/
theorem not_comm_brieskornTriangleGroup_257 :
    ¬ ∀ g₁ g₂ : BrieskornTriangleGroup 2 5 7, g₁ * g₂ = g₂ * g₁ := by
  intro hcomm
  have h := congrArg brieskorn257ToPerm (hcomm (brieskornGenA 2 5 7) (brieskornGenB 2 5 7))
  simp only [brieskorn257ToPerm, map_mul, brieskornTriangleLift_genA,
    brieskornTriangleLift_genB] at h
  exact brieskornPerm_not_comm h

/-- `BrieskornTriangleGroup 2 5 7` is perfect: every homomorphism into any abelian group is
trivial. -/
theorem brieskornTriangleGroup_257_perfect {A : Type*} [CommGroup A]
    (φ : BrieskornTriangleGroup 2 5 7 →* A) : φ = 1 :=
  brieskornTriangleGroup_hom_commGroup_eq_one (by decide) (by decide) (by decide) φ

/-- `Brieskorn257Group` (`π₁(Σ(2, 5, 7))`) is also nontrivial and non-abelian. -/
theorem brieskorn257Group_nontrivial_nonAbelian :
    Nontrivial Brieskorn257Group ∧
      ¬ ∀ g₁ g₂ : Brieskorn257Group, g₁ * g₂ = g₂ * g₁ := by
  set ψ := brieskorn257ToPerm.comp (brieskornBoundaryToTriangle 2 5 7 1 (-1) (-2))
  have h0 : ψ (TauCeti.OrientableSeifertGroup.x 0) = brieskornPermA := by
    simp [ψ, brieskorn257ToPerm]
  have h1 : ψ (TauCeti.OrientableSeifertGroup.x 1) = brieskornPermB := by
    simp [ψ, brieskorn257ToPerm]
  refine ⟨⟨⟨TauCeti.OrientableSeifertGroup.x 0, 1, fun h => ?_⟩⟩, fun hcomm => ?_⟩
  · have hm := congrArg ψ h
    rw [h0, map_one] at hm
    exact brieskornPermA_ne_one hm
  · have hm := congrArg ψ
      (hcomm (TauCeti.OrientableSeifertGroup.x 0) (TauCeti.OrientableSeifertGroup.x 1))
    rw [map_mul, map_mul, h0, h1] at hm
    exact brieskornPerm_not_comm hm

/-! #### Symmetric Akbulut--Mazur Link-Exchange Involution `τ` -/

/-- Linking matrix `![![0, 1], ![1, 0]]` of the symmetric `2`-component Akbulut--Mazur boundary
surgery link. -/
def mazurLinkMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![0, 1], ![1, 0]]

/-- Matrix of the symmetric component-exchange involution `τ` swapping the two link components. -/
def mazurTauMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![0, 1], ![1, 0]]

theorem mazurLinkMatrix_def : mazurLinkMatrix = ![![0, 1], ![1, 0]] := by
  rfl

theorem mazurTauMatrix_def : mazurTauMatrix = ![![0, 1], ![1, 0]] := by
  rfl

/-- Unimodularity of the symmetric Akbulut--Mazur surgery linking matrix: `det = -1`. -/
@[simp]
theorem mazurLinkMatrix_det : Matrix.det mazurLinkMatrix = -1 := by
  rw [Matrix.det_fin_two]
  simp [mazurLinkMatrix_def]

/-- `mazurLinkMatrix` is unimodular (`IsUnit det`). -/
theorem mazurLinkMatrix_isUnit_det : IsUnit (Matrix.det mazurLinkMatrix) := by
  rw [mazurLinkMatrix_det]
  exact isUnit_one.neg

/-- `mazurLinkMatrix` is symmetric. -/
theorem mazurLinkMatrix_isSymm : mazurLinkMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The symmetric bilinear linking form on `ℤ²` induced by `mazurLinkMatrix`. -/
def mazurLinkForm : LinearMap.BilinForm ℤ (Fin 2 → ℤ) :=
  Matrix.toBilin' mazurLinkMatrix

theorem mazurLinkForm_def : mazurLinkForm = Matrix.toBilin' mazurLinkMatrix := by
  rfl

/-- Explicit coordinate formula for `mazurLinkForm`: `B(x, y) = x₀ y₁ + x₁ y₀`. -/
@[simp]
theorem mazurLinkForm_apply (x y : Fin 2 → ℤ) :
    mazurLinkForm x y = x 0 * y 1 + x 1 * y 0 := by
  rw [mazurLinkForm_def, Matrix.toBilin'_apply]
  simp [Fin.sum_univ_two, mazurLinkMatrix_def]

/-- `mazurLinkForm` is symmetric. -/
theorem mazurLinkForm_isSymm : mazurLinkForm.IsSymm := by
  rw [mazurLinkForm_def, Matrix.isSymm_toBilin'_iff_isSymm]
  exact mazurLinkMatrix_isSymm

/-- `mazurLinkForm` is even: `B(x, x) = 2 x₀ x₁`. -/
theorem mazurLinkForm_even (x : Fin 2 → ℤ) : Even (mazurLinkForm x x) := by
  refine ⟨x 0 * x 1, ?_⟩
  rw [mazurLinkForm_apply]
  ring

/-- `mazurLinkForm` is nondegenerate. -/
theorem mazurLinkForm_nondegenerate : mazurLinkForm.Nondegenerate := by
  rw [mazurLinkForm_def, LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero,
    mazurLinkMatrix_det]
  norm_num

/-- Coordinate-swapping linear involution `τ : ℤ² ≃ₗ[ℤ] ℤ²` exchanging the meridians of the dotted
`1`-handle and `0`-framed `2`-handle. -/
def mazurTauEquiv : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v := ![v 1, v 0]
  invFun v := ![v 1, v 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' r x := by
    ext i
    fin_cases i <;> simp
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp

@[simp]
theorem mazurTauEquiv_apply_zero (v : Fin 2 → ℤ) : mazurTauEquiv v 0 = v 1 := by
  rfl

@[simp]
theorem mazurTauEquiv_apply_one (v : Fin 2 → ℤ) : mazurTauEquiv v 1 = v 0 := by
  rfl

@[simp]
theorem mazurTauEquiv_involutive (v : Fin 2 → ℤ) : mazurTauEquiv (mazurTauEquiv v) = v := by
  ext i
  fin_cases i <;> rfl

/-- `mazurTauEquiv` is an involution as a linear equivalence: `τ ∘ τ = id`. -/
theorem mazurTauEquiv_trans_self :
    mazurTauEquiv.trans mazurTauEquiv = LinearEquiv.refl ℤ (Fin 2 → ℤ) := by
  ext v i
  fin_cases i <;> rfl

/-- `mazurTauEquiv` is nontrivial: it swaps the two standard basis vectors. -/
theorem mazurTauEquiv_ne_refl : mazurTauEquiv ≠ LinearEquiv.refl ℤ (Fin 2 → ℤ) := by
  intro h
  have hv := congrArg (fun e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) => e ![1, 0] 0) h
  norm_num [mazurTauEquiv] at hv

/-- Left multiplication by `mazurTauMatrix` agrees with the linear involution `mazurTauEquiv`. -/
@[simp]
theorem mazurTauMatrix_mulVec (v : Fin 2 → ℤ) :
    mazurTauMatrix.mulVec v = mazurTauEquiv v := by
  ext i
  fin_cases i <;> simp [mazurTauMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Congruence by `mazurTauMatrix` preserves the Akbulut--Mazur linking matrix `mazurLinkMatrix`. -/
theorem mazurTauMatrix_congr_linkMatrix :
    mazurTauMatrixᵀ * mazurLinkMatrix * mazurTauMatrix = mazurLinkMatrix := by
  rw [mazurTauMatrix_def, mazurLinkMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `mazurTauEquiv` is an isometry of `mazurLinkForm`. -/
def mazurTauIsometry : mazurLinkForm.IsometryEquiv mazurLinkForm where
  toLinearEquiv := mazurTauEquiv
  map_app' x y := by
    change mazurLinkForm (mazurTauEquiv x) (mazurTauEquiv y) = mazurLinkForm x y
    simp only [mazurLinkForm_apply, mazurTauEquiv_apply_zero, mazurTauEquiv_apply_one]
    ring

@[simp]
theorem mazurTauIsometry_toLinearEquiv : mazurTauIsometry.toLinearEquiv = mazurTauEquiv := by
  rfl

/-- Component swap permutation on the `2`-component Akbulut--Mazur Kirby link. -/
def mazurComponentSwap : Equiv.Perm (Fin 2) :=
  Equiv.swap 0 1

/-- Standard dot/`0`-framing labeling of the `2`-component Akbulut--Mazur link: component `0` is
dotted (`true`, `1`-handle) and component `1` is `0`-framed (`false`, `2`-handle). -/
def mazurDotFraming : Fin 2 → Bool :=
  ![true, false]

/-- Induced action of the Akbulut--Mazur symmetry `τ` on dot/`0`-framing labelings of the
`2`-component link. -/
def mazurTauDotAction (f : Fin 2 → Bool) : Fin 2 → Bool :=
  fun i => f (mazurComponentSwap i)

theorem mazurTauDotAction_involutive : Function.Involutive mazurTauDotAction := by
  intro f
  ext i
  simp [mazurTauDotAction, mazurComponentSwap]

/-- The symmetry `τ` genuinely exchanges the dotted `1`-handle and `0`-framed `2`-handle. -/
theorem mazurTauDotAction_ne_self : mazurTauDotAction mazurDotFraming ≠ mazurDotFraming := by
  intro h
  have h0 := congrFun h 0
  simp [mazurTauDotAction, mazurComponentSwap, mazurDotFraming] at h0

/-- The Akbulut--Mazur boundary involution `τ` is a nontrivial involutive isometry of the
unimodular surgery linking form `mazurLinkForm` swapping the dotted `1`-handle and `0`-framed
`2`-handle, while the Brieskorn `(2, 5, 7)` boundary quotient group is nontrivial, non-abelian,
and perfect. -/
theorem akbulutMazurBoundary_involution_nonTriv :
    mazurTauIsometry.toLinearEquiv.trans mazurTauIsometry.toLinearEquiv =
        LinearEquiv.refl ℤ (Fin 2 → ℤ) ∧
      mazurTauIsometry.toLinearEquiv ≠ LinearEquiv.refl ℤ (Fin 2 → ℤ) ∧
      mazurTauDotAction mazurDotFraming ≠ mazurDotFraming ∧
      Matrix.det mazurLinkMatrix = -1 ∧
      Nontrivial (BrieskornTriangleGroup 2 5 7) ∧
      (¬ ∀ g₁ g₂ : BrieskornTriangleGroup 2 5 7, g₁ * g₂ = g₂ * g₁) ∧
      (∀ (A : Type u) [CommGroup A] (φ : BrieskornTriangleGroup 2 5 7 →* A), φ = 1) :=
  ⟨mazurTauEquiv_trans_self,
   mazurTauEquiv_ne_refl,
   mazurTauDotAction_ne_self,
   mazurLinkMatrix_det,
   nontrivial_brieskornTriangleGroup_257,
   not_comm_brieskornTriangleGroup_257,
   fun _ _ φ => brieskornTriangleGroup_257_perfect φ⟩

/-! ### Section 3: Cork-Twist Preservation of Ambient Four-Manifold Intersection Forms -/

/-- Exactness excision lemma: in an exact sequence `M₁ →[d₁] M_E →[i] M_X →[d₂] M₂` of abelian
groups with trivial flanking terms `M₁` and `M₂` (representing vanishing homology of an acyclic
cork and its homology-sphere boundary), the middle map `i` is bijective. -/
theorem bijective_of_exact_subsingleton
    {M₁ : Type*} {M_E : Type u} {M_X : Type v} {M₂ : Type*}
    [AddCommGroup M₁] [AddCommGroup M_E] [AddCommGroup M_X] [AddCommGroup M₂]
    [Subsingleton M₁] [Subsingleton M₂]
    (d₁ : M₁ →ₗ[ℤ] M_E) (i : M_E →ₗ[ℤ] M_X) (d₂ : M_X →ₗ[ℤ] M₂)
    (hex₁ : LinearMap.ker i = LinearMap.range d₁)
    (hex₂ : LinearMap.range i = LinearMap.ker d₂) :
    Function.Bijective i := by
  constructor
  · rw [← LinearMap.ker_eq_bot, hex₁, eq_bot_iff]
    rintro x ⟨a, rfl⟩
    have ha : a = 0 := Subsingleton.elim a 0
    simp [ha]
  · intro y
    have hy : y ∈ LinearMap.ker d₂ := by
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim (d₂ y) 0
    rw [← hex₂] at hy
    exact hy

/-- Algebraic Mayer--Vietoris excision package for a cork twist `X ⇝ X_τ` sharing an exterior
`E = X \ int(W)`. The inclusion-induced maps `inclOrig : H₂(E) → H₂(X)` and
`inclTwist : H₂(E) → H₂(X_τ)` are bijective isometries with respect to the exterior bilinear form
`Q_E` and the ambient intersection forms `Q_X`, `Q_X'`. -/
structure CorkMayerVietorisExcision
    {M_E : Type u} {M_X : Type v} {M_X' : Type w}
    [AddCommGroup M_E] [AddCommGroup M_X] [AddCommGroup M_X']
    (Q_E : LinearMap.BilinForm ℤ M_E)
    (Q_X : LinearMap.BilinForm ℤ M_X)
    (Q_X' : LinearMap.BilinForm ℤ M_X') where
  /-- Inclusion-induced map `H₂(E) → H₂(X)`. -/
  inclOrig : M_E →ₗ[ℤ] M_X
  /-- Inclusion-induced map `H₂(E) → H₂(X_τ)`. -/
  inclTwist : M_E →ₗ[ℤ] M_X'
  /-- Bijectivity of `H₂(E) → H₂(X)` from the Mayer--Vietoris sequence of `X = E ∪_∂W W`. -/
  inclOrig_bijective : Function.Bijective inclOrig
  /-- Bijectivity of `H₂(E) → H₂(X_τ)` from the Mayer--Vietoris sequence of `X_τ = E ∪_τ W`. -/
  inclTwist_bijective : Function.Bijective inclTwist
  /-- Compatibility of `Q_X` with the exterior intersection form `Q_E`. -/
  inclOrig_isometric : ∀ x y : M_E, Q_X (inclOrig x) (inclOrig y) = Q_E x y
  /-- Compatibility of `Q_X'` with the exterior intersection form `Q_E`. -/
  inclTwist_isometric : ∀ x y : M_E, Q_X' (inclTwist x) (inclTwist y) = Q_E x y

/-- Construct a `CorkMayerVietorisExcision` directly from exact Mayer--Vietoris sequences flanked
by trivial (`Subsingleton`) cork and boundary homology groups. -/
def CorkMayerVietorisExcision.ofExact
    {M_E : Type u} {M_X : Type v} {M_X' : Type w}
    {A₁ A₂ B₁ B₂ : Type*}
    [AddCommGroup M_E] [AddCommGroup M_X] [AddCommGroup M_X']
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B₁] [AddCommGroup B₂]
    [Subsingleton A₁] [Subsingleton A₂] [Subsingleton B₁] [Subsingleton B₂]
    {Q_E : LinearMap.BilinForm ℤ M_E}
    {Q_X : LinearMap.BilinForm ℤ M_X}
    {Q_X' : LinearMap.BilinForm ℤ M_X'}
    (d₁ : A₁ →ₗ[ℤ] M_E) (inclOrig : M_E →ₗ[ℤ] M_X) (d₂ : M_X →ₗ[ℤ] A₂)
    (e₁ : B₁ →ₗ[ℤ] M_E) (inclTwist : M_E →ₗ[ℤ] M_X') (e₂ : M_X' →ₗ[ℤ] B₂)
    (hexOrig₁ : LinearMap.ker inclOrig = LinearMap.range d₁)
    (hexOrig₂ : LinearMap.range inclOrig = LinearMap.ker d₂)
    (hexTwist₁ : LinearMap.ker inclTwist = LinearMap.range e₁)
    (hexTwist₂ : LinearMap.range inclTwist = LinearMap.ker e₂)
    (hisoOrig : ∀ x y : M_E, Q_X (inclOrig x) (inclOrig y) = Q_E x y)
    (hisoTwist : ∀ x y : M_E, Q_X' (inclTwist x) (inclTwist y) = Q_E x y) :
    CorkMayerVietorisExcision Q_E Q_X Q_X' where
  inclOrig := inclOrig
  inclTwist := inclTwist
  inclOrig_bijective := bijective_of_exact_subsingleton d₁ inclOrig d₂ hexOrig₁ hexOrig₂
  inclTwist_bijective := bijective_of_exact_subsingleton e₁ inclTwist e₂ hexTwist₁ hexTwist₂
  inclOrig_isometric := hisoOrig
  inclTwist_isometric := hisoTwist

/-- The canonical induced isometry `Q_X.IsometryEquiv Q_X'` given by `inclTwist ∘ inclOrig⁻¹`. -/
noncomputable def CorkMayerVietorisExcision.inducedIsometry
    {M_E : Type u} {M_X : Type v} {M_X' : Type w}
    [AddCommGroup M_E] [AddCommGroup M_X] [AddCommGroup M_X']
    {Q_E : LinearMap.BilinForm ℤ M_E}
    {Q_X : LinearMap.BilinForm ℤ M_X}
    {Q_X' : LinearMap.BilinForm ℤ M_X'}
    (G : CorkMayerVietorisExcision Q_E Q_X Q_X') :
    Q_X.IsometryEquiv Q_X' :=
  let eOrig : M_E ≃ₗ[ℤ] M_X := LinearEquiv.ofBijective G.inclOrig G.inclOrig_bijective
  let eTwist : M_E ≃ₗ[ℤ] M_X' := LinearEquiv.ofBijective G.inclTwist G.inclTwist_bijective
  { toLinearEquiv := eOrig.symm.trans eTwist
    map_app' := fun x y => by
      have hx : G.inclOrig (eOrig.symm x) = x := eOrig.apply_symm_apply x
      have hy : G.inclOrig (eOrig.symm y) = y := eOrig.apply_symm_apply y
      change Q_X' (G.inclTwist (eOrig.symm x)) (G.inclTwist (eOrig.symm y)) = Q_X x y
      rw [G.inclTwist_isometric, ← G.inclOrig_isometric, hx, hy] }

@[simp]
theorem CorkMayerVietorisExcision.inducedIsometry_apply_inclOrig
    {M_E : Type u} {M_X : Type v} {M_X' : Type w}
    [AddCommGroup M_E] [AddCommGroup M_X] [AddCommGroup M_X']
    {Q_E : LinearMap.BilinForm ℤ M_E}
    {Q_X : LinearMap.BilinForm ℤ M_X}
    {Q_X' : LinearMap.BilinForm ℤ M_X'}
    (G : CorkMayerVietorisExcision Q_E Q_X Q_X') (x : M_E) :
    G.inducedIsometry (G.inclOrig x) = G.inclTwist x := by
  let eOrig : M_E ≃ₗ[ℤ] M_X := LinearEquiv.ofBijective G.inclOrig G.inclOrig_bijective
  have hsymm : eOrig.symm (G.inclOrig x) = x := eOrig.symm_apply_apply x
  change G.inclTwist (eOrig.symm (G.inclOrig x)) = G.inclTwist x
  rw [hsymm]

@[simp]
theorem CorkMayerVietorisExcision.inducedIsometry_symm_apply_inclTwist
    {M_E : Type u} {M_X : Type v} {M_X' : Type w}
    [AddCommGroup M_E] [AddCommGroup M_X] [AddCommGroup M_X']
    {Q_E : LinearMap.BilinForm ℤ M_E}
    {Q_X : LinearMap.BilinForm ℤ M_X}
    {Q_X' : LinearMap.BilinForm ℤ M_X'}
    (G : CorkMayerVietorisExcision Q_E Q_X Q_X') (x : M_E) :
    G.inducedIsometry.symm (G.inclTwist x) = G.inclOrig x := by
  rw [← G.inducedIsometry_apply_inclOrig x]
  exact G.inducedIsometry.toLinearEquiv.symm_apply_apply (G.inclOrig x)

/-- Reversing a cork twist swaps the original and twisted manifolds over the same exterior. -/
def CorkMayerVietorisExcision.symm
    {M_E : Type u} {M_X : Type v} {M_X' : Type w}
    [AddCommGroup M_E] [AddCommGroup M_X] [AddCommGroup M_X']
    {Q_E : LinearMap.BilinForm ℤ M_E}
    {Q_X : LinearMap.BilinForm ℤ M_X}
    {Q_X' : LinearMap.BilinForm ℤ M_X'}
    (G : CorkMayerVietorisExcision Q_E Q_X Q_X') :
    CorkMayerVietorisExcision Q_E Q_X' Q_X where
  inclOrig := G.inclTwist
  inclTwist := G.inclOrig
  inclOrig_bijective := G.inclTwist_bijective
  inclTwist_bijective := G.inclOrig_bijective
  inclOrig_isometric := G.inclTwist_isometric
  inclTwist_isometric := G.inclOrig_isometric

/-- Composing two successive cork twists sharing the same exterior `E`. -/
def CorkMayerVietorisExcision.trans
    {M_E : Type u} {M_X : Type v} {M_X' : Type w} {M_X'' : Type*}
    [AddCommGroup M_E] [AddCommGroup M_X] [AddCommGroup M_X'] [AddCommGroup M_X'']
    {Q_E : LinearMap.BilinForm ℤ M_E}
    {Q_X : LinearMap.BilinForm ℤ M_X}
    {Q_X' : LinearMap.BilinForm ℤ M_X'}
    {Q_X'' : LinearMap.BilinForm ℤ M_X''}
    (G₁ : CorkMayerVietorisExcision Q_E Q_X Q_X')
    (G₂ : CorkMayerVietorisExcision Q_E Q_X' Q_X'') :
    CorkMayerVietorisExcision Q_E Q_X Q_X'' where
  inclOrig := G₁.inclOrig
  inclTwist := G₂.inclTwist
  inclOrig_bijective := G₁.inclOrig_bijective
  inclTwist_bijective := G₂.inclTwist_bijective
  inclOrig_isometric := G₁.inclOrig_isometric
  inclTwist_isometric := G₂.inclTwist_isometric

/-- Functoriality of `inducedIsometry` under composition of compatible cork twists. -/
theorem CorkMayerVietorisExcision.inducedIsometry_trans
    {M_E : Type u} {M_X : Type v} {M_X' : Type w} {M_X'' : Type*}
    [AddCommGroup M_E] [AddCommGroup M_X] [AddCommGroup M_X'] [AddCommGroup M_X'']
    {Q_E : LinearMap.BilinForm ℤ M_E}
    {Q_X : LinearMap.BilinForm ℤ M_X}
    {Q_X' : LinearMap.BilinForm ℤ M_X'}
    {Q_X'' : LinearMap.BilinForm ℤ M_X''}
    (G₁ : CorkMayerVietorisExcision Q_E Q_X Q_X')
    (G₂ : CorkMayerVietorisExcision Q_E Q_X' Q_X'')
    (hcompat : G₁.inclTwist = G₂.inclOrig) :
    (G₁.trans G₂).inducedIsometry.toLinearEquiv =
      G₁.inducedIsometry.toLinearEquiv.trans G₂.inducedIsometry.toLinearEquiv := by
  ext y
  obtain ⟨x, rfl⟩ := G₁.inclOrig_bijective.surjective y
  simp only [LinearEquiv.trans_apply, LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv]
  change (G₁.trans G₂).inducedIsometry (G₁.inclOrig x) =
    G₂.inducedIsometry (G₁.inducedIsometry (G₁.inclOrig x))
  rw [G₁.inducedIsometry_apply_inclOrig, hcompat, G₂.inducedIsometry_apply_inclOrig]
  exact (G₁.trans G₂).inducedIsometry_apply_inclOrig x

/-- Applying a cork twist followed by its inverse yields the identity on `H₂(X)`. -/
theorem CorkMayerVietorisExcision.inducedIsometry_symm_trans_self
    {M_E : Type u} {M_X : Type v} {M_X' : Type w}
    [AddCommGroup M_E] [AddCommGroup M_X] [AddCommGroup M_X']
    {Q_E : LinearMap.BilinForm ℤ M_E}
    {Q_X : LinearMap.BilinForm ℤ M_X}
    {Q_X' : LinearMap.BilinForm ℤ M_X'}
    (G : CorkMayerVietorisExcision Q_E Q_X Q_X') :
    G.inducedIsometry.toLinearEquiv.trans G.symm.inducedIsometry.toLinearEquiv =
      LinearEquiv.refl ℤ M_X := by
  ext y
  obtain ⟨x, rfl⟩ := G.inclOrig_bijective.surjective y
  simp only [LinearEquiv.trans_apply, LinearEquiv.refl_apply,
    LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv]
  change G.symm.inducedIsometry (G.inducedIsometry (G.inclOrig x)) = G.inclOrig x
  rw [G.inducedIsometry_apply_inclOrig]
  exact G.symm.inducedIsometry_apply_inclOrig x

/-- An isometry equivalence preserves symmetry of bilinear forms. -/
theorem isSymm_iff_of_isometryEquiv
    {M₁ : Type u} {M₂ : Type v} [AddCommGroup M₁] [AddCommGroup M₂]
    {Q₁ : LinearMap.BilinForm ℤ M₁} {Q₂ : LinearMap.BilinForm ℤ M₂}
    (e : Q₁.IsometryEquiv Q₂) :
    Q₁.IsSymm ↔ Q₂.IsSymm := by
  constructor
  · intro h
    refine ⟨fun x y => ?_⟩
    have hx := e.toLinearEquiv.apply_symm_apply x
    have hy := e.toLinearEquiv.apply_symm_apply y
    rw [← hx, ← hy]
    change Q₂ (e (e.symm x)) (e (e.symm y)) = Q₂ (e (e.symm y)) (e (e.symm x))
    rw [e.map_app, e.map_app]
    exact h.eq (e.symm x) (e.symm y)
  · intro h
    refine ⟨fun x y => ?_⟩
    rw [← e.map_app y x, ← e.map_app x y]
    exact h.eq (e x) (e y)

/-- An isometry equivalence preserves evenness (type II parity) of integral bilinear forms. -/
theorem forall_even_self_iff_of_isometryEquiv
    {M₁ : Type u} {M₂ : Type v} [AddCommGroup M₁] [AddCommGroup M₂]
    {Q₁ : LinearMap.BilinForm ℤ M₁} {Q₂ : LinearMap.BilinForm ℤ M₂}
    (e : Q₁.IsometryEquiv Q₂) :
    (∀ x : M₁, Even (Q₁ x x)) ↔ (∀ y : M₂, Even (Q₂ y y)) := by
  constructor
  · intro h y
    have hy : e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    rw [← hy, e.map_app]
    exact h (e.symm y)
  · intro h x
    rw [← e.map_app x x]
    exact h (e x)

/-- An isometry equivalence preserves characteristic elements of integral bilinear forms. -/
theorem isCharacteristic_iff_of_isometryEquiv
    {M₁ : Type u} {M₂ : Type v} [AddCommGroup M₁] [AddCommGroup M₂]
    {Q₁ : LinearMap.BilinForm ℤ M₁} {Q₂ : LinearMap.BilinForm ℤ M₂}
    (e : Q₁.IsometryEquiv Q₂) (c : M₁) :
    Q₁.IsCharacteristic c ↔ Q₂.IsCharacteristic (e c) :=
  (e.isCharacteristic_apply_iff (w := c)).symm

/-- An isometry equivalence preserves nondegeneracy of bilinear forms. -/
theorem nondegenerate_iff_of_isometryEquiv
    {M₁ : Type u} {M₂ : Type v} [AddCommGroup M₁] [AddCommGroup M₂]
    {Q₁ : LinearMap.BilinForm ℤ M₁} {Q₂ : LinearMap.BilinForm ℤ M₂}
    (e : Q₁.IsometryEquiv Q₂) :
    Q₁.Nondegenerate ↔ Q₂.Nondegenerate := by
  have hcongr : LinearMap.BilinForm.congr e.toLinearEquiv Q₁ = Q₂ := by
    ext x y
    change Q₁ (e.symm x) (e.symm y) = Q₂ x y
    have hx : e (e.symm x) = x := e.toLinearEquiv.apply_symm_apply x
    have hy : e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y
    rw [← e.map_app (e.symm y) (e.symm x), hx, hy]
  rw [← hcongr, LinearMap.BilinForm.nondegenerate_congr_iff]

/-- A cork twist preserves the ambient four-manifold intersection form up to isometry equivalence,
preserving symmetry, evenness, characteristic elements, nondegeneracy, and involutivity under
reversing the twist. -/
theorem corkTwist_preservesIntersectionForm
    {M_E : Type u} {M_X : Type v} {M_X' : Type w}
    [AddCommGroup M_E] [AddCommGroup M_X] [AddCommGroup M_X']
    {Q_E : LinearMap.BilinForm ℤ M_E}
    {Q_X : LinearMap.BilinForm ℤ M_X}
    {Q_X' : LinearMap.BilinForm ℤ M_X'}
    (G : CorkMayerVietorisExcision Q_E Q_X Q_X') :
    Q_X.Equivalent Q_X' ∧
      (Q_X.IsSymm ↔ Q_X'.IsSymm) ∧
      ((∀ x : M_X, Even (Q_X x x)) ↔ (∀ y : M_X', Even (Q_X' y y))) ∧
      (∀ c : M_X, Q_X.IsCharacteristic c ↔ Q_X'.IsCharacteristic (G.inducedIsometry c)) ∧
      (Q_X.Nondegenerate ↔ Q_X'.Nondegenerate) ∧
      G.inducedIsometry.toLinearEquiv.trans G.symm.inducedIsometry.toLinearEquiv =
        LinearEquiv.refl ℤ M_X :=
  ⟨⟨G.inducedIsometry⟩,
   isSymm_iff_of_isometryEquiv G.inducedIsometry,
   forall_even_self_iff_of_isometryEquiv G.inducedIsometry,
   isCharacteristic_iff_of_isometryEquiv G.inducedIsometry,
   nondegenerate_iff_of_isometryEquiv G.inducedIsometry,
   G.inducedIsometry_symm_trans_self⟩

/-- Congruence `Pᵀ M P` by an integral unimodular matrix `P` preserves the determinant of `M`. -/
theorem det_congruence_of_isUnit_det {n : ℕ} (M P : Matrix (Fin n) (Fin n) ℤ)
    (hP : IsUnit (Matrix.det P)) :
    Matrix.det (Pᵀ * M * P) = Matrix.det M := by
  have hsq : Matrix.det P * Matrix.det P = 1 := by
    rcases Int.isUnit_iff.mp hP with h | h <;> rw [h] <;> norm_num
  calc
    Matrix.det (Pᵀ * M * P) = Matrix.det Pᵀ * Matrix.det M * Matrix.det P := by
      rw [Matrix.det_mul, Matrix.det_mul]
    _ = Matrix.det P * Matrix.det M * Matrix.det P := by rw [Matrix.det_transpose]
    _ = Matrix.det M * (Matrix.det P * Matrix.det P) := by ring
    _ = Matrix.det M := by rw [hsq, mul_one]

/-- Unimodularity (`IsUnit det`) of a finite-rank integral intersection matrix is preserved under
congruence by any `P ∈ GL(n, ℤ)`. -/
theorem isUnit_det_congruence_iff {n : ℕ} (M P : Matrix (Fin n) (Fin n) ℤ)
    (hP : IsUnit (Matrix.det P)) :
    IsUnit (Matrix.det (Pᵀ * M * P)) ↔ IsUnit (Matrix.det M) := by
  rw [det_congruence_of_isUnit_det M P hP]

/-- Unit-matrix variant of determinant invariance under congruence by an invertible integral
matrix `P : (Matrix (Fin n) (Fin n) ℤ)ˣ`. -/
theorem det_congruence_units {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (P : (Matrix (Fin n) (Fin n) ℤ)ˣ) :
    Matrix.det ((P : Matrix (Fin n) (Fin n) ℤ)ᵀ * M * (P : Matrix (Fin n) (Fin n) ℤ)) =
      Matrix.det M := by
  apply det_congruence_of_isUnit_det
  exact Matrix.isUnit_det_of_invertible (P : Matrix (Fin n) (Fin n) ℤ)

/-! #### Concrete Even Hyperbolic and Odd Indefinite Intersection-Form Witnesses -/

/-- Concrete hyperbolic cork-twist excision witnessing preservation of the even unimodular
hyperbolic form `H = ![![0, 1], ![1, 0]]` under the nontrivial involution `mazurTauEquiv`. -/
def hyperbolicCorkExcision :
    CorkMayerVietorisExcision mazurLinkForm mazurLinkForm mazurLinkForm where
  inclOrig := LinearMap.id
  inclTwist := mazurTauEquiv.toLinearMap
  inclOrig_bijective := Function.bijective_id
  inclTwist_bijective := mazurTauEquiv.bijective
  inclOrig_isometric _ _ := rfl
  inclTwist_isometric x y := by
    change mazurLinkForm (mazurTauEquiv x) (mazurTauEquiv y) = mazurLinkForm x y
    exact mazurTauIsometry.map_app y x

/-- Non-degenerate even witness: `mazurLinkForm` is symmetric, even, unimodular (`det = -1`),
nondegenerate, has `0` as a characteristic vector, and is preserved by `hyperbolicCorkExcision`. -/
theorem hyperbolic_corkTwist_witness :
    mazurLinkForm.IsSymm ∧
      (∀ x : Fin 2 → ℤ, Even (mazurLinkForm x x)) ∧
      mazurLinkForm.Nondegenerate ∧
      Matrix.det mazurLinkMatrix = -1 ∧
      mazurLinkForm.IsCharacteristic 0 ∧
      hyperbolicCorkExcision.inducedIsometry.toLinearEquiv = mazurTauEquiv := by
  refine ⟨mazurLinkForm_isSymm, mazurLinkForm_even, mazurLinkForm_nondegenerate,
    mazurLinkMatrix_det, ?_, ?_⟩
  · rw [LinearMap.BilinForm.isCharacteristic_zero_iff]
    intro x
    obtain ⟨k, hk⟩ := mazurLinkForm_even x
    exact ⟨k, by linear_combination hk⟩
  · ext x i
    simpa [hyperbolicCorkExcision] using
      congrFun (hyperbolicCorkExcision.inducedIsometry_apply_inclOrig x) i

/-- Odd unimodular indefinite intersection matrix `⟨1⟩ ⊕ ⟨-1⟩ = ![![1, 0], ![0, -1]]`. -/
def oddIndefiniteMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![1, 0], ![0, -1]]

/-- Odd indefinite bilinear form `⟨1⟩ ⊕ ⟨-1⟩` on `ℤ²`. -/
def oddIndefiniteForm : LinearMap.BilinForm ℤ (Fin 2 → ℤ) :=
  Matrix.toBilin' oddIndefiniteMatrix

theorem oddIndefiniteMatrix_def : oddIndefiniteMatrix = ![![1, 0], ![0, -1]] := by
  rfl

theorem oddIndefiniteForm_def : oddIndefiniteForm = Matrix.toBilin' oddIndefiniteMatrix := by
  rfl

@[simp]
theorem oddIndefiniteMatrix_det : Matrix.det oddIndefiniteMatrix = -1 := by
  rw [Matrix.det_fin_two]
  simp [oddIndefiniteMatrix_def]

@[simp]
theorem oddIndefiniteForm_apply (x y : Fin 2 → ℤ) :
    oddIndefiniteForm x y = x 0 * y 0 - x 1 * y 1 := by
  rw [oddIndefiniteForm_def, Matrix.toBilin'_apply]
  simp [Fin.sum_univ_two, oddIndefiniteMatrix_def]
  ring

/-- Negative parity witness: the odd unimodular form `⟨1⟩ ⊕ ⟨-1⟩` is symmetric, unimodular
(`det = -1`), and nondegenerate, yet is not even, has `![1, 1]` as a characteristic vector, and
does not have `0` as a characteristic vector. -/
theorem oddIndefiniteForm_witness :
    oddIndefiniteForm.IsSymm ∧
      oddIndefiniteForm.Nondegenerate ∧
      Matrix.det oddIndefiniteMatrix = -1 ∧
      (¬ ∀ x : Fin 2 → ℤ, Even (oddIndefiniteForm x x)) ∧
      oddIndefiniteForm.IsCharacteristic ![1, 1] ∧
      ¬ oddIndefiniteForm.IsCharacteristic 0 := by
  have hsymm : oddIndefiniteForm.IsSymm := by
    rw [oddIndefiniteForm_def, Matrix.isSymm_toBilin'_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hnd : oddIndefiniteForm.Nondegenerate := by
    rw [oddIndefiniteForm_def, LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero,
      oddIndefiniteMatrix_det]
    norm_num
  have hnotEven : ¬ ∀ x : Fin 2 → ℤ, Even (oddIndefiniteForm x x) := by
    intro h
    have h1 := h ![1, 0]
    simp only [oddIndefiniteForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, sub_zero] at h1
    exact Int.not_even_one h1
  have hchar11 : oddIndefiniteForm.IsCharacteristic ![1, 1] := by
    rw [LinearMap.BilinForm.isCharacteristic_iff]
    intro x
    simp only [oddIndefiniteForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    have h0 : (2 : ℤ) ∣ x 0 - x 0 * x 0 := by
      rcases Int.even_or_odd (x 0) with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨k - 2 * k * k, ?_⟩
        linear_combination hk - (x 0 + 2 * k) * hk
      · refine ⟨-(2 * k * k + k), ?_⟩
        linear_combination hk - (x 0 + (2 * k + 1)) * hk
    have h1 : (2 : ℤ) ∣ -(x 1 - x 1 * x 1) := by
      rcases Int.even_or_odd (x 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨2 * k * k - k, ?_⟩
        linear_combination (x 1 + 2 * k) * hk - hk
      · refine ⟨2 * k * k + k, ?_⟩
        linear_combination (x 1 + (2 * k + 1)) * hk - hk
    convert dvd_add h0 h1 using 1
    ring
  have hnotChar0 : ¬ oddIndefiniteForm.IsCharacteristic 0 := by
    rw [LinearMap.BilinForm.isCharacteristic_zero_iff]
    intro h
    have h1 := h ![1, 0]
    simp only [oddIndefiniteForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, sub_zero] at h1
    norm_num at h1
  exact ⟨hsymm, hnd, oddIndefiniteMatrix_det, hnotEven, hchar11, hnotChar0⟩

end LowDimTopology.MazurTorelliCollar
