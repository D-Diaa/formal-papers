/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Central Cover Commutator Lifts and Matsumoto Splitting over Fields

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), using only
`Mathlib` and `PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality`, the
central-extension commutator lifting and Bruhat–Coxeter–Matsumoto splitting machinery for
inhomogeneous real `2`-cocycles on `SL_N(K)` (`5 ≤ N`):

1. **Normalized Real `2`-Cocycles and the Central Cover Group (`CentralCover G α`)**:
   normalizes any real `2`-cocycle via `normCocycle` (`α(1, 1) = 0`), equips `CentralCover G α`
   with its central extension `Group` structure over `G`, proves centrality of `ker(coverBase)`,
   and establishes `coboundary_of_section` and the central commutator invariance lemma
   `comm_of_base`.
2. **Canonical Transvection Lifts (`liftGen`) and Steinberg Relations (`5 ≤ N`)**:
   constructs `liftGen hN hik r` in `CentralCover (SL_N(R)) α` as an auxiliary elementary
   commutator and proves independence of the auxiliary index together with additivity, disjoint
   commutation, and Chevalley's commutator formula.
3. **Weyl Conjugation and Tits Braid Relations over Fields (`5 ≤ N`)**:
   defines `liftWeyl` and `liftDiag` and proves the seven Weyl conjugation formulas (`weyl_disj`,
   `weyl_right`, `weyl_left`, `weyl_in`, `weyl_out`, `weyl_same`, `weyl_opp`) together with the
   exact Tits braid relation `weyl_braid`.
-/

public noncomputable section

open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality
open scoped BigOperators commutatorElement

namespace PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift

universe u

/-! ### 1. Normalized Real `2`-Cocycles and the Central Extension `CentralCover G α` -/

/-- Normalized inhomogeneous real `2`-cocycle predicate `IsCocycle G α ∧ α (1, 1) = 0`
(`\label{def:gs-scl-cover}`). -/
@[expose]
def NormCocycle (G : Type u) [Group G] (α : G × G → ℝ) : Prop :=
  IsCocycle G α ∧ α (1, 1) = 0

/-- Unfolding characterization of `NormCocycle G α` (`\label{def:gs-scl-cover}`). -/
@[simp]
theorem normCocycle_iff (G : Type u) [Group G] (α : G × G → ℝ) :
    NormCocycle G α ↔ IsCocycle G α ∧ α (1, 1) = 0 :=
  Iff.rfl

/-- Constant-shift normalization `(g, h) ↦ α (g, h) - α (1, 1)` of a real `2`-cocycle
(`\label{def:gs-scl-cover}`). -/
@[expose]
def normCocycle {G : Type u} [Group G] (α : G × G → ℝ) : G × G → ℝ :=
  fun p ↦ α p - α (1, 1)

/-- Pointwise evaluation of `normCocycle α` (`\label{def:gs-scl-cover}`). -/
@[simp]
theorem normCocycle_apply {G : Type u} [Group G] (α : G × G → ℝ) (g h : G) :
    normCocycle α (g, h) = α (g, h) - α (1, 1) :=
  rfl

/-- Every `IsCocycle G α` is cohomologous to `normCocycle α`, which satisfies `NormCocycle G`
(`\label{prop:gs-scl-cover-laws}`). -/
theorem normCocycle_cohom {G : Type u} [Group G] {α : G × G → ℝ} (hα : IsCocycle G α) :
    NormCocycle G (normCocycle α) ∧ Cohomologous G α (normCocycle α) := by
  have hCoh : Cohomologous G α (normCocycle α) :=
    ⟨fun _ ↦ α (1, 1), fun g h ↦ by simp [normCocycle_apply, cobdryPair_apply]⟩
  exact ⟨⟨isCocycle_cohom hα hCoh, sub_self (α (1, 1))⟩, hCoh⟩

private theorem norm_unit_laws {G : Type u} [Group G] {α : G × G → ℝ}
    (hα : NormCocycle G α) (g : G) :
    α (g, 1) = 0 ∧ α (1, g) = 0 ∧ α (g, g⁻¹) = α (g⁻¹, g) := by
  have hu := cocycle_unit_eq hα.1 g
  have h1 : α (g, 1) = 0 := hu.1.trans hα.2
  have h2 : α (1, g) = 0 := hu.2.trans hα.2
  have hu_inv := cocycle_unit_eq hα.1 g⁻¹
  have h1_inv : α (g⁻¹, 1) = 0 := hu_inv.1.trans hα.2
  have h2_inv : α (1, g⁻¹) = 0 := hu_inv.2.trans hα.2
  have hc := hα.1 g⁻¹ g g⁻¹
  rw [inv_mul_cancel, mul_inv_cancel, h2_inv, h1_inv] at hc
  exact ⟨h1, h2, by linarith⟩

/-- Underlying set `G × ℝ` of the central group extension attached to `α : G × G → ℝ`
(`\label{def:gs-scl-cover}`). -/
@[ext]
structure CentralCover (G : Type u) (α : G × G → ℝ) : Type u where
  /-- Base group coordinate in `G`. -/
  base : G
  /-- Central real fiber coordinate in `ℝ`. -/
  fiber : ℝ

/-- Central extension `Group` structure on `CentralCover G α` for `[Fact (NormCocycle G α)]`
(`\label{def:gs-scl-cover}`). -/
instance instGroupCover (G : Type u) [Group G] (α : G × G → ℝ)
    [hα : Fact (NormCocycle G α)] : Group (CentralCover G α) where
  one := ⟨1, 0⟩
  mul x y := ⟨x.base * y.base, x.fiber + y.fiber + α (x.base, y.base)⟩
  inv x := ⟨x.base⁻¹, -x.fiber - α (x.base, x.base⁻¹)⟩
  mul_assoc x y z := by
    ext
    · exact mul_assoc x.base y.base z.base
    · change (x.fiber + y.fiber + α (x.base, y.base)) + z.fiber + α (x.base * y.base, z.base) =
        x.fiber + (y.fiber + z.fiber + α (y.base, z.base)) + α (x.base, y.base * z.base)
      have hc := hα.out.1 x.base y.base z.base
      linarith
  one_mul x := by
    ext
    · exact one_mul x.base
    · change 0 + x.fiber + α (1, x.base) = x.fiber
      rw [(norm_unit_laws hα.out x.base).2.1]
      ring
  mul_one x := by
    ext
    · exact mul_one x.base
    · change x.fiber + 0 + α (x.base, 1) = x.fiber
      rw [(norm_unit_laws hα.out x.base).1]
      ring
  inv_mul_cancel x := by
    ext
    · exact inv_mul_cancel x.base
    · change (-x.fiber - α (x.base, x.base⁻¹)) + x.fiber + α (x.base⁻¹, x.base) = 0
      rw [(norm_unit_laws hα.out x.base).2.2]
      ring

/-- Base projection homomorphism `CentralCover G α →* G` (`\label{def:gs-scl-cover}`). -/
@[expose]
def coverBase {G : Type u} [Group G] {α : G × G → ℝ} [Fact (NormCocycle G α)] :
    CentralCover G α →* G where
  toFun := CentralCover.base
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `coverBase` (`\label{def:gs-scl-cover}`). -/
@[simp]
theorem coverBase_apply {G : Type u} [Group G] {α : G × G → ℝ} [Fact (NormCocycle G α)]
    (x : CentralCover G α) :
    coverBase x = x.base :=
  rfl

/-- Any homomorphic section `σ : G →* CentralCover G α` of `coverBase` witnesses `IsCoboundary G α`
(`\label{prop:gs-scl-cover-laws}`). -/
theorem coboundary_of_section {G : Type u} [Group G] {α : G × G → ℝ}
    [Fact (NormCocycle G α)] (σ : G →* CentralCover G α)
    (hsec : ∀ g : G, (σ g).base = g) :
    IsCoboundary G α := by
  refine ⟨fun g ↦ -(σ g).fiber, ?_⟩
  funext ⟨g, h⟩
  have hm : (σ (g * h)).fiber = (σ g).fiber + (σ h).fiber + α ((σ g).base, (σ h).base) :=
    congrArg CentralCover.fiber (σ.map_mul g h)
  rw [hsec g, hsec h] at hm
  change α (g, h) = -(σ h).fiber - -(σ (g * h)).fiber + -(σ g).fiber
  linarith

/-- Every element of `CentralCover G α` with `z.base = 1` commutes with all elements of
`CentralCover G α` (`\label{prop:gs-scl-cover-laws}`). -/
theorem comm_base_one {G : Type u} [Group G] {α : G × G → ℝ}
    [hα : Fact (NormCocycle G α)] {z : CentralCover G α} (hz : z.base = 1)
    (x : CentralCover G α) :
    Commute z x := by
  rw [commute_iff_eq]
  ext
  · change z.base * x.base = x.base * z.base
    rw [hz, one_mul, mul_one]
  · change z.fiber + x.fiber + α (z.base, x.base) = x.fiber + z.fiber + α (x.base, z.base)
    rw [hz, (norm_unit_laws hα.out x.base).1, (norm_unit_laws hα.out x.base).2.1]
    ring

/-- Canonical commutator lift `⁅⟨g, 0⟩, ⟨h, 0⟩⁆` in `CentralCover G α`
(`\label{def:gs-scl-cover}`). -/
@[expose]
def liftComm {G : Type u} [Group G] {α : G × G → ℝ} [Fact (NormCocycle G α)]
    (g h : G) : CentralCover G α :=
  ⁅(⟨g, 0⟩ : CentralCover G α), ⟨h, 0⟩⁆

/-- Base projection `(liftComm g h).base = ⁅g, h⁆` (`\label{prop:gs-scl-cover-laws}`). -/
@[simp]
theorem liftComm_base {G : Type u} [Group G] {α : G × G → ℝ} [Fact (NormCocycle G α)]
    (g h : G) :
    (liftComm (α := α) g h).base = ⁅g, h⁆ := by
  change coverBase (α := α) ⁅(⟨g, 0⟩ : CentralCover G α), ⟨h, 0⟩⁆ = ⁅g, h⁆
  rw [map_commutatorElement]
  rfl

private theorem decomp_zero_sec {G : Type u} [Group G] {α : G × G → ℝ}
    [hα : Fact (NormCocycle G α)] (x : CentralCover G α) :
    x = (⟨x.base, 0⟩ : CentralCover G α) * ⟨1, x.fiber⟩ := by
  ext
  · exact (mul_one x.base).symm
  · change x.fiber = 0 + x.fiber + α (x.base, 1)
    rw [(norm_unit_laws hα.out x.base).1]
    ring

/-- Commutators in `CentralCover G α` depend solely on base coordinates:
`⁅x, y⁆ = liftComm x.base y.base` (`\label{prop:gs-scl-cover-laws}`). -/
theorem comm_eq_lift {G : Type u} [Group G] {α : G × G → ℝ} [Fact (NormCocycle G α)]
    (x y : CentralCover G α) :
    ⁅x, y⁆ = liftComm x.base y.base := by
  let a : CentralCover G α := ⟨x.base, 0⟩
  let b : CentralCover G α := ⟨y.base, 0⟩
  let cx : CentralCover G α := ⟨1, x.fiber⟩
  let cy : CentralCover G α := ⟨1, y.fiber⟩
  have hx : x = a * cx := decomp_zero_sec x
  have hy : y = b * cy := decomp_zero_sec y
  have hcx_b : Commute cx b := comm_base_one rfl b
  have hcx_cy : Commute cx cy := comm_base_one rfl cy
  have hcy_ai : Commute cy a⁻¹ := comm_base_one rfl a⁻¹
  change x * y * x⁻¹ * y⁻¹ = liftComm x.base y.base
  conv_lhs => rw [hx, hy, mul_inv_rev, mul_inv_rev]
  calc a * cx * (b * cy) * (cx⁻¹ * a⁻¹) * (cy⁻¹ * b⁻¹)
      = a * (cx * b) * (cy * cx⁻¹) * a⁻¹ * cy⁻¹ * b⁻¹ := by group
    _ = a * (b * cx) * (cx⁻¹ * cy) * a⁻¹ * cy⁻¹ * b⁻¹ := by
        rw [hcx_b.eq, (hcx_cy.symm.inv_right).eq]
    _ = a * b * (cy * a⁻¹) * cy⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * cy) * cy⁻¹ * b⁻¹ := by rw [hcy_ai.eq]
    _ = liftComm x.base y.base := by
        dsimp [liftComm, a, b]
        rw [commutatorElement_def]
        group

/-- Central three-element commutation: if `g` and `h` both commute with `z.base` in `G`, then
`liftComm g h` commutes with `z` in `CentralCover G α` (`\label{prop:gs-scl-cover-laws}`). -/
theorem comm_of_base {G : Type u} [Group G] {α : G × G → ℝ} [Fact (NormCocycle G α)]
    {g h : G} {z : CentralCover G α} (hgz : Commute g z.base) (hhz : Commute h z.base) :
    Commute (liftComm (α := α) g h) z := by
  let a : CentralCover G α := ⟨g, 0⟩
  let b : CentralCover G α := ⟨h, 0⟩
  let c1 : CentralCover G α := ⁅a, z⁆
  let c2 : CentralCover G α := ⁅b, z⁆
  have hc1_base : c1.base = 1 := by
    change coverBase (α := α) ⁅a, z⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr hgz
  have hc2_base : c2.base = 1 := by
    change coverBase (α := α) ⁅b, z⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr hhz
  have haz : a * z = z * a * c1 := by
    have h1 : c1 * (z * a) = a * z := by
      change a * z * a⁻¹ * z⁻¹ * (z * a) = a * z
      group
    rw [← h1, (comm_base_one hc1_base (z * a)).eq]
  have hbz : b * z = z * b * c2 := by
    have h1 : c2 * (z * b) = b * z := by
      change b * z * b⁻¹ * z⁻¹ * (z * b) = b * z
      group
    rw [← h1, (comm_base_one hc2_base (z * b)).eq]
  have haiz : a⁻¹ * z = z * a⁻¹ * c1⁻¹ := by
    apply mul_left_cancel (a := a)
    have hc1_ai : c1 * a⁻¹ = a⁻¹ * c1 := (comm_base_one hc1_base a⁻¹).eq
    calc a * (a⁻¹ * z)
        = (z * a) * (a⁻¹ * c1) * c1⁻¹ := by group
      _ = z * a * (c1 * a⁻¹) * c1⁻¹ := by rw [← hc1_ai]
      _ = (z * a * c1) * a⁻¹ * c1⁻¹ := by group
      _ = (a * z) * a⁻¹ * c1⁻¹ := by rw [← haz]
      _ = a * (z * a⁻¹ * c1⁻¹) := by group
  have hbiz : b⁻¹ * z = z * b⁻¹ * c2⁻¹ := by
    apply mul_left_cancel (a := b)
    have hc2_bi : c2 * b⁻¹ = b⁻¹ * c2 := (comm_base_one hc2_base b⁻¹).eq
    calc b * (b⁻¹ * z)
        = (z * b) * (b⁻¹ * c2) * c2⁻¹ := by group
      _ = z * b * (c2 * b⁻¹) * c2⁻¹ := by rw [← hc2_bi]
      _ = (z * b * c2) * b⁻¹ * c2⁻¹ := by group
      _ = (b * z) * b⁻¹ * c2⁻¹ := by rw [← hbz]
      _ = b * (z * b⁻¹ * c2⁻¹) := by group
  rw [commute_iff_eq]
  change a * b * a⁻¹ * b⁻¹ * z = z * (a * b * a⁻¹ * b⁻¹)
  calc a * b * a⁻¹ * b⁻¹ * z
      = a * b * a⁻¹ * (b⁻¹ * z) := by group
    _ = a * b * (a⁻¹ * z) * b⁻¹ * c2⁻¹ := by
          rw [hbiz]
          group
    _ = a * b * (z * a⁻¹ * c1⁻¹) * b⁻¹ * c2⁻¹ := by rw [haiz]
    _ = a * (b * z) * a⁻¹ * b⁻¹ * c1⁻¹ * c2⁻¹ := by
          have hc1_bi : Commute c1⁻¹ b⁻¹ := (comm_base_one hc1_base b⁻¹).inv_left
          calc a * b * (z * a⁻¹ * c1⁻¹) * b⁻¹ * c2⁻¹
              = a * (b * z) * a⁻¹ * (c1⁻¹ * b⁻¹) * c2⁻¹ := by group
            _ = a * (b * z) * a⁻¹ * (b⁻¹ * c1⁻¹) * c2⁻¹ := by rw [hc1_bi.eq]
            _ = a * (b * z) * a⁻¹ * b⁻¹ * c1⁻¹ * c2⁻¹ := by group
    _ = (a * z) * b * a⁻¹ * b⁻¹ * (c2 * c1⁻¹ * c2⁻¹) := by
          rw [hbz]
          have hc2_ai : Commute c2 (a⁻¹ * b⁻¹) := comm_base_one hc2_base _
          calc a * (z * b * c2) * a⁻¹ * b⁻¹ * c1⁻¹ * c2⁻¹
              = (a * z) * b * (c2 * (a⁻¹ * b⁻¹)) * c1⁻¹ * c2⁻¹ := by group
            _ = (a * z) * b * (a⁻¹ * b⁻¹ * c2) * c1⁻¹ * c2⁻¹ := by rw [hc2_ai.eq]
            _ = (a * z) * b * a⁻¹ * b⁻¹ * (c2 * c1⁻¹ * c2⁻¹) := by group
    _ = z * (a * b * a⁻¹ * b⁻¹) := by
          rw [haz]
          have hc1_rest : Commute c1 (b * a⁻¹ * b⁻¹) := comm_base_one hc1_base _
          have hc1_c2 : Commute c1 c2 := comm_base_one hc1_base c2
          calc (z * a * c1) * b * a⁻¹ * b⁻¹ * (c2 * c1⁻¹ * c2⁻¹)
              = z * a * (c1 * (b * a⁻¹ * b⁻¹)) * (c2 * c1⁻¹ * c2⁻¹) := by group
            _ = z * (a * b * a⁻¹ * b⁻¹) * (c1 * c2 * c1⁻¹ * c2⁻¹) := by
                  rw [hc1_rest.eq]
                  group
            _ = z * (a * b * a⁻¹ * b⁻¹) := by
                  rw [hc1_c2.eq]
                  group

/-! ### 2. Canonical Commutator Lifts `liftGen` and Steinberg Relations (`5 ≤ N`) -/

/-- Off-diagonal elementary transvection `I_N + r E_{ij}` in `SL_N(R)`
(`\label{def:gs-scl-gen}`). -/
@[expose]
def slTransvec {N : ℕ} {R : Type u} [CommRing R] {i j : Fin N} (hij : i ≠ j) (r : R) :
    Matrix.SpecialLinearGroup (Fin N) R :=
  transvecSpecial N R (SteinbergGen.mk i j hij r)

/-- Underlying matrix of `slTransvec hij r` (`\label{def:gs-scl-gen}`). -/
@[simp]
theorem slTransvec_coe {N : ℕ} {R : Type u} [CommRing R] {i j : Fin N} (hij : i ≠ j) (r : R) :
    (slTransvec hij r).1 = Matrix.transvection i j r :=
  rfl

private theorem slTransvec_add {N : ℕ} {R : Type u} [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (r s : R) :
    slTransvec hij r * slTransvec hij s = slTransvec hij (r + s) :=
  Subtype.ext (Matrix.transvection_mul_transvection_same i j hij r s)

private theorem slTransvec_zero {N : ℕ} {R : Type u} [CommRing R] {i j : Fin N} (hij : i ≠ j) :
    slTransvec hij (0 : R) = 1 :=
  Subtype.ext (by simp [Matrix.transvection])

private theorem slTransvec_inv {N : ℕ} {R : Type u} [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (r : R) :
    (slTransvec hij r)⁻¹ = slTransvec hij (-r) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [slTransvec_add, add_neg_cancel, slTransvec_zero]

private theorem single_mul_ne {N : ℕ} {R : Type u} [CommRing R]
    {i j k l : Fin N} (hjk : j ≠ k) (r s : R) :
    Matrix.single i j r * Matrix.single k l s = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hjm : j = m
  · have hkm : k ≠ m := fun h ↦ hjk (hjm.trans h.symm)
    simp [hkm]
  · simp [hjm]

private theorem single_mul_eq {N : ℕ} {R : Type u} [CommRing R]
    (i j k : Fin N) (r s : R) :
    Matrix.single i j r * Matrix.single j k s = Matrix.single i k (r * s) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases hia : i = a
    · by_cases hkb : k = b
      · simp [hia, hkb]
      · simp [hia, hkb]
    · simp [hia]
  · intro m _ hmj
    have hjm : j ≠ m := hmj.symm
    simp [hjm]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private theorem slTransvec_comm {N : ℕ} {R : Type u} [CommRing R] {i j k l : Fin N}
    (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) (r s : R) :
    Commute (slTransvec hij r) (slTransvec hkl s) := by
  rw [commute_iff_eq]
  apply Subtype.ext
  change Matrix.transvection i j r * Matrix.transvection k l s =
    Matrix.transvection k l s * Matrix.transvection i j r
  dsimp only [Matrix.transvection]
  rw [add_mul, one_mul, mul_add, mul_one, single_mul_ne hjk r s, add_zero,
    add_mul, one_mul, mul_add, mul_one, single_mul_ne hil.symm s r, add_zero]
  abel

private theorem slTransvec_chain {N : ℕ} {R : Type u} [CommRing R] {i j k : Fin N}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R) :
    ⁅slTransvec hij r, slTransvec hjk s⁆ = slTransvec hik (r * s) := by
  apply eq_of_mul_inv_eq_one
  have hab : slTransvec hij r * slTransvec hjk s =
      slTransvec hik (r * s) * (slTransvec hjk s * slTransvec hij r) := by
    apply Subtype.ext
    change Matrix.transvection i j r * Matrix.transvection j k s =
      Matrix.transvection i k (r * s) * (Matrix.transvection j k s * Matrix.transvection i j r)
    have hba : Matrix.transvection j k s * Matrix.transvection i j r =
        1 + Matrix.single j k s + Matrix.single i j r := by
      dsimp only [Matrix.transvection]
      rw [add_mul, one_mul, mul_add, mul_one, single_mul_ne hik.symm s r, add_zero]
      abel
    have hprod : Matrix.transvection i j r * Matrix.transvection j k s =
        1 + Matrix.single i j r + Matrix.single j k s + Matrix.single i k (r * s) := by
      dsimp only [Matrix.transvection]
      rw [add_mul, one_mul, mul_add, mul_one, single_mul_eq i j k r s]
      abel
    rw [hba, hprod]
    dsimp only [Matrix.transvection]
    rw [add_mul, one_mul, mul_add, mul_add, mul_one,
      single_mul_ne hjk.symm (r * s) s, single_mul_ne hik.symm (r * s) r, add_zero, add_zero]
    abel
  rw [commutatorElement_def, hab]
  group

/-- Canonical distinct third index in `{0, 1, 2}` avoiding `i` and `k` (`3 ≤ N`)
(`\label{def:gs-scl-gen}`). -/
@[expose]
def thirdIdx {N : ℕ} (hN : 3 ≤ N) (i k : Fin N) : Fin N :=
  let c0 : Fin N := ⟨0, by omega⟩
  let c1 : Fin N := ⟨1, by omega⟩
  let c2 : Fin N := ⟨2, by omega⟩
  if c0 ≠ i ∧ c0 ≠ k then c0
  else if c1 ≠ i ∧ c1 ≠ k then c1
  else c2

/-- Distinctness `thirdIdx hN i k ≠ i ∧ thirdIdx hN i k ≠ k` (`\label{def:gs-scl-gen}`). -/
theorem thirdIdx_ne {N : ℕ} (hN : 3 ≤ N) (i k : Fin N) :
    thirdIdx hN i k ≠ i ∧ thirdIdx hN i k ≠ k := by
  dsimp [thirdIdx]
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · rw [not_and] at h0 h1
    refine ⟨fun h2i ↦ ?_, fun h2k ↦ ?_⟩
    · have hi2 : i.1 = 2 := (congrArg Fin.val h2i).symm
      by_cases h0i : (⟨0, by omega⟩ : Fin N) = i
      · have h0val : (0 : ℕ) = i.1 := congrArg Fin.val h0i
        omega
      · have h0k : (⟨0, by omega⟩ : Fin N) = k := Decidable.not_not.mp (h0 h0i)
        have hk0 : k.1 = 0 := (congrArg Fin.val h0k).symm
        by_cases h1i : (⟨1, by omega⟩ : Fin N) = i
        · have h1val : (1 : ℕ) = i.1 := congrArg Fin.val h1i
          omega
        · have h1k : (⟨1, by omega⟩ : Fin N) = k := Decidable.not_not.mp (h1 h1i)
          have hk1 : k.1 = 1 := (congrArg Fin.val h1k).symm
          omega
    · have hk2 : k.1 = 2 := (congrArg Fin.val h2k).symm
      by_cases h0i : (⟨0, by omega⟩ : Fin N) = i
      · have hi0 : i.1 = 0 := (congrArg Fin.val h0i).symm
        by_cases h1i : (⟨1, by omega⟩ : Fin N) = i
        · have h1val : (1 : ℕ) = i.1 := congrArg Fin.val h1i
          omega
        · have h1k : (⟨1, by omega⟩ : Fin N) = k := Decidable.not_not.mp (h1 h1i)
          have hk1 : k.1 = 1 := (congrArg Fin.val h1k).symm
          omega
      · have h0k : (⟨0, by omega⟩ : Fin N) = k := Decidable.not_not.mp (h0 h0i)
        have hk0 : k.1 = 0 := (congrArg Fin.val h0k).symm
        omega

private theorem exists_off_four {N : ℕ} (hN : 5 ≤ N) (a b c d : Fin N) :
    ∃ m : Fin N, m ≠ a ∧ m ≠ b ∧ m ≠ c ∧ m ≠ d := by
  classical
  let S : Finset (Fin N) := {a, b, c, d}
  have hcard : S.card ≤ 4 := by
    calc S.card ≤ ({b, c, d} : Finset (Fin N)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c, d} : Finset (Fin N)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({d} : Finset (Fin N)).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  have hpos : 0 < (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
  have hnot : m ∉ S := (Finset.mem_sdiff.mp hm).2
  dsimp [S] at hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact ⟨m, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2⟩

/-- Canonical commutator lift of `slTransvec hik r` inside `CentralCover (SL_N(R)) α` (`5 ≤ N`)
(`\label{def:gs-scl-gen}`). -/
@[expose]
def liftGen {N : ℕ} (hN : 5 ≤ N) {R : Type u} [CommRing R]
    {α : Matrix.SpecialLinearGroup (Fin N) R × Matrix.SpecialLinearGroup (Fin N) R → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) R) α)]
    {i k : Fin N} (hik : i ≠ k) (r : R) :
    CentralCover (Matrix.SpecialLinearGroup (Fin N) R) α :=
  have hj : thirdIdx (by omega : 3 ≤ N) i k ≠ i ∧
      thirdIdx (by omega : 3 ≤ N) i k ≠ k ∧ i ≠ k :=
    ⟨(thirdIdx_ne (by omega : 3 ≤ N) i k).1, (thirdIdx_ne (by omega : 3 ≤ N) i k).2, hik⟩
  liftComm (slTransvec hj.1.symm 1) (slTransvec hj.2.1 r)

/-- Base projection `(liftGen hN hik r).base = slTransvec hik r`
(`\label{prop:gs-scl-rels}`). -/
@[simp]
theorem liftGen_base {N : ℕ} (hN : 5 ≤ N) {R : Type u} [CommRing R]
    {α : Matrix.SpecialLinearGroup (Fin N) R × Matrix.SpecialLinearGroup (Fin N) R → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) R) α)]
    {i k : Fin N} (hik : i ≠ k) (r : R) :
    (liftGen hN (α := α) hik r).base = slTransvec hik r := by
  dsimp [liftGen]
  rw [liftComm_base, slTransvec_chain _ _ hik, one_mul]

private theorem swap_comm_aux {N : ℕ} (hN : 5 ≤ N) {R : Type u} [CommRing R]
    {α : Matrix.SpecialLinearGroup (Fin N) R × Matrix.SpecialLinearGroup (Fin N) R → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) R) α)]
    {i a b k : Fin N} (hia : i ≠ a) (hib : i ≠ b) (hik : i ≠ k)
    (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) (r s : R) :
    liftComm (α := α) (slTransvec hia 1) (slTransvec hak (r * s)) =
      liftComm (α := α) (slTransvec hib r) (slTransvec hbk s) := by
  obtain ⟨m, hmi, hma, hmb, hmk⟩ := exists_off_four hN i a b k
  let A : CentralCover _ α := ⟨slTransvec hia 1, 0⟩
  let B : CentralCover _ α := ⟨slTransvec hab r, 0⟩
  let C : CentralCover _ α := ⟨slTransvec hbk s, 0⟩
  let U : CentralCover _ α := ⟨slTransvec hib r, 0⟩
  let W : CentralCover _ α := liftComm (slTransvec hma.symm 1) (slTransvec hmk (r * s))
  have hBC_base : ⁅B, C⁆.base = slTransvec hak (r * s) := by
    rw [comm_eq_lift, liftComm_base]
    exact slTransvec_chain hab hbk hak r s
  have hW_base : W.base = slTransvec hak (r * s) := by
    dsimp [W]
    rw [liftComm_base, slTransvec_chain hma.symm hmk hak, one_mul]
  have hBC_diff_one : (⁅B, C⁆ * W⁻¹).base = 1 := by
    change coverBase (α := α) (⁅B, C⁆ * W⁻¹) = 1
    rw [map_mul, map_inv, coverBase_apply, coverBase_apply, hBC_base, hW_base, mul_inv_cancel]
  have hAC_comm : Commute A.base C.base :=
    slTransvec_comm hia hbk hab hik 1 s
  have hACA_base : (A * C * A⁻¹).base = C.base := by
    change A.base * C.base * A.base⁻¹ = C.base
    rw [hAC_comm.eq]
    group
  have hABA_base : (A * B * A⁻¹).base = (U * B).base := by
    change slTransvec hia 1 * slTransvec hab r * (slTransvec hia 1)⁻¹ =
      slTransvec hib r * slTransvec hab r
    have hch := slTransvec_chain hia hab hib 1 r
    rw [one_mul, commutatorElement_def] at hch
    rw [← hch]
    group
  have hLHS : A * ⁅B, C⁆ * A⁻¹ =
      liftComm (slTransvec hia 1) (slTransvec hak (r * s)) * ⁅B, C⁆ := by
    have h1 : ⁅A, ⁅B, C⁆⁆ = liftComm (slTransvec hia 1) (slTransvec hak (r * s)) := by
      rw [comm_eq_lift, hBC_base]
    calc A * ⁅B, C⁆ * A⁻¹
        = ⁅A, ⁅B, C⁆⁆ * ⁅B, C⁆ := by
            rw [commutatorElement_def]
            group
      _ = liftComm (slTransvec hia 1) (slTransvec hak (r * s)) * ⁅B, C⁆ := by rw [h1]
  have hRHS_conj : A * ⁅B, C⁆ * A⁻¹ = ⁅U * B, C⁆ := by
    have hconj : A * ⁅B, C⁆ * A⁻¹ = ⁅A * B * A⁻¹, A * C * A⁻¹⁆ := by
      rw [commutatorElement_def, commutatorElement_def]
      group
    rw [hconj, comm_eq_lift, hABA_base, hACA_base, ← comm_eq_lift]
  have hUW_comm : Commute U W := by
    refine (comm_of_base ?_ ?_).symm
    · exact slTransvec_comm hma.symm hib hmi hab 1 r
    · exact slTransvec_comm hmk hib hik.symm hmb (r * s) r
  have hU_BC_comm : Commute U ⁅B, C⁆ := by
    have hcent : Commute U (⁅B, C⁆ * W⁻¹) := (comm_base_one hBC_diff_one U).symm
    have heq : ⁅B, C⁆ = (⁅B, C⁆ * W⁻¹) * W := by group
    rw [heq]
    exact hcent.mul_right hUW_comm
  have hUC_W_comm : Commute ⁅U, C⁆ W := by
    have hUC_base : ⁅U, C⁆.base = slTransvec hik (r * s) := by
      rw [comm_eq_lift, liftComm_base]
      exact slTransvec_chain hib hbk hik r s
    refine (comm_of_base ?_ ?_).symm
    · rw [hUC_base]
      exact slTransvec_comm hma.symm hik hmi hak 1 (r * s)
    · rw [hUC_base]
      exact slTransvec_comm hmk hik hik.symm hmk (r * s) (r * s)
  have hUC_BC_comm : Commute ⁅U, C⁆ ⁅B, C⁆ := by
    have hcent : Commute ⁅U, C⁆ (⁅B, C⁆ * W⁻¹) := (comm_base_one hBC_diff_one ⁅U, C⁆).symm
    have heq : ⁅B, C⁆ = (⁅B, C⁆ * W⁻¹) * W := by group
    rw [heq]
    exact hcent.mul_right hUC_W_comm
  have hUB_C : ⁅U * B, C⁆ = ⁅U, C⁆ * ⁅B, C⁆ := by
    calc ⁅U * B, C⁆
        = (U * ⁅B, C⁆ * U⁻¹) * ⁅U, C⁆ := by
            rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]
            group
      _ = ⁅B, C⁆ * ⁅U, C⁆ := by
            rw [hU_BC_comm.eq]
            group
      _ = ⁅U, C⁆ * ⁅B, C⁆ := hUC_BC_comm.symm.eq
  have heq_all :
      liftComm (slTransvec hia 1) (slTransvec hak (r * s)) * ⁅B, C⁆ = ⁅U, C⁆ * ⁅B, C⁆ :=
    hLHS.symm.trans (hRHS_conj.trans hUB_C)
  have hcancel := mul_right_cancel heq_all
  rwa [comm_eq_lift] at hcancel

private theorem comm_eq_gen {N : ℕ} (hN : 5 ≤ N) {R : Type u} [CommRing R]
    {α : Matrix.SpecialLinearGroup (Fin N) R × Matrix.SpecialLinearGroup (Fin N) R → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) R) α)]
    {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R) :
    liftComm (α := α) (slTransvec hij r) (slTransvec hjk s) = liftGen hN hik (r * s) := by
  let j0 := thirdIdx (by omega : 3 ≤ N) i k
  have hj0 := thirdIdx_ne (by omega : 3 ≤ N) i k
  by_cases hjj0 : j = j0
  · obtain ⟨a, hai, haj, hak, _⟩ := exists_off_four hN i j k j0
    have haj0 : a ≠ j0 := hjj0 ▸ haj
    have h1 := (swap_comm_aux (α := α) hN hai.symm hij hik haj hak hjk r s).symm
    have h2 := swap_comm_aux (α := α) hN hai.symm hj0.1.symm hik
      haj0 hak hj0.2 1 (r * s)
    rw [one_mul] at h2
    exact h1.trans h2
  · have h1 := (swap_comm_aux (α := α) hN hj0.1.symm hij hik
      (Ne.symm hjj0) hj0.2 hjk r s).symm
    exact h1

/-- Chevalley commutator relation `⁅liftGen hij r, liftGen hjk s⁆ = liftGen hik (r * s)` (`5 ≤ N`)
(`\label{prop:gs-scl-rels}`). -/
theorem liftGen_chain {N : ℕ} (hN : 5 ≤ N) {R : Type u} [CommRing R]
    {α : Matrix.SpecialLinearGroup (Fin N) R × Matrix.SpecialLinearGroup (Fin N) R → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) R) α)]
    {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : R) :
    ⁅liftGen hN (α := α) hij r, liftGen hN (α := α) hjk s⁆ = liftGen hN (α := α) hik (r * s) := by
  rw [comm_eq_lift, liftGen_base, liftGen_base, comm_eq_gen hN hij hjk hik r s]

/-- Non-chained commutation `Commute (liftGen hij r) (liftGen hkl s)` when `j ≠ k` and `i ≠ l`
(`5 ≤ N`) (`\label{prop:gs-scl-rels}`). -/
theorem liftGen_comm {N : ℕ} (hN : 5 ≤ N) {R : Type u} [CommRing R]
    {α : Matrix.SpecialLinearGroup (Fin N) R × Matrix.SpecialLinearGroup (Fin N) R → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) R) α)]
    {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) (r s : R) :
    Commute (liftGen hN (α := α) hij r) (liftGen hN (α := α) hkl s) := by
  obtain ⟨m, hmi, hmj, hmk, hml⟩ := exists_off_four hN i j k l
  have hrep : liftGen hN (α := α) hij r =
      liftComm (slTransvec hmi.symm 1) (slTransvec hmj r) := by
    rw [comm_eq_gen hN hmi.symm hmj hij 1 r, one_mul]
  rw [hrep]
  refine comm_of_base ?_ ?_
  · rw [liftGen_base]
    exact slTransvec_comm hmi.symm hkl hmk hil 1 s
  · rw [liftGen_base]
    exact slTransvec_comm hmj hkl hjk hml r s

/-- Additivity `liftGen hik r * liftGen hik s = liftGen hik (r + s)` (`5 ≤ N`)
(`\label{prop:gs-scl-rels}`). -/
theorem liftGen_add {N : ℕ} (hN : 5 ≤ N) {R : Type u} [CommRing R]
    {α : Matrix.SpecialLinearGroup (Fin N) R × Matrix.SpecialLinearGroup (Fin N) R → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) R) α)]
    {i k : Fin N} (hik : i ≠ k) (r s : R) :
    liftGen hN (α := α) hik r * liftGen hN (α := α) hik s = liftGen hN (α := α) hik (r + s) := by
  let j := thirdIdx (by omega : 3 ≤ N) i k
  have hj := thirdIdx_ne (by omega : 3 ≤ N) i k
  let u := liftGen hN (α := α) hj.1.symm (1 : R)
  let v1 := liftGen hN (α := α) hj.2 r
  let v2 := liftGen hN (α := α) hj.2 s
  have hv_prod : (v1 * v2).base = slTransvec hj.2 (r + s) := by
    change v1.base * v2.base = _
    rw [liftGen_base, liftGen_base, slTransvec_add]
  have hsum : liftGen hN (α := α) hik (r + s) = ⁅u, v1 * v2⁆ := by
    rw [comm_eq_lift, liftGen_base, hv_prod,
      comm_eq_gen hN hj.1.symm hj.2 hik (1 : R) (r + s), one_mul]
  have hr : liftGen hN (α := α) hik r = ⁅u, v1⁆ := by
    dsimp [u, v1]
    rw [liftGen_chain (α := α) hN hj.1.symm hj.2 hik (1 : R) r, one_mul]
  have hs : liftGen hN (α := α) hik s = ⁅u, v2⁆ := by
    dsimp [u, v2]
    rw [liftGen_chain (α := α) hN hj.1.symm hj.2 hik (1 : R) s, one_mul]
  have hcomm_v1 : Commute v1 ⁅u, v2⁆ := by
    rw [← hs]
    exact liftGen_comm hN hj.2 hik hik.symm hj.2 r s
  rw [hsum, hr, hs]
  symm
  calc ⁅u, v1 * v2⁆
      = ⁅u, v1⁆ * (v1 * ⁅u, v2⁆ * v1⁻¹) := by
          rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]
          group
    _ = ⁅u, v1⁆ * ⁅u, v2⁆ := by
          rw [hcomm_v1.eq]
          group

/-- Zero law `liftGen hik 0 = 1` (`\label{prop:gs-scl-rels}`). -/
@[simp]
theorem liftGen_zero {N : ℕ} (hN : 5 ≤ N) {R : Type u} [CommRing R]
    {α : Matrix.SpecialLinearGroup (Fin N) R × Matrix.SpecialLinearGroup (Fin N) R → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) R) α)]
    {i k : Fin N} (hik : i ≠ k) :
    liftGen hN (α := α) hik (0 : R) = 1 := by
  have hidem : liftGen hN (α := α) hik (0 : R) * liftGen hN (α := α) hik 0 =
      liftGen hN (α := α) hik 0 * 1 := by
    rw [liftGen_add, add_zero, mul_one]
  exact mul_left_cancel hidem

/-- Inverse law `(liftGen hik r)⁻¹ = liftGen hik (-r)` (`\label{prop:gs-scl-rels}`). -/
theorem liftGen_inv {N : ℕ} (hN : 5 ≤ N) {R : Type u} [CommRing R]
    {α : Matrix.SpecialLinearGroup (Fin N) R × Matrix.SpecialLinearGroup (Fin N) R → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) R) α)]
    {i k : Fin N} (hik : i ≠ k) (r : R) :
    (liftGen hN (α := α) hik r)⁻¹ = liftGen hN (α := α) hik (-r) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [liftGen_add, add_neg_cancel, liftGen_zero]

/-! ### 3. Weyl Lifts, Diagonal Symbols (`coverSym`), and Steinberg Relations over Fields -/

/-- Weyl element lift `w̃_{ij}(u) = x̃_{ij}(u) x̃_{ji}(-u⁻¹) x̃_{ij}(u)` in `CentralCover`
(`\label{def:gs-scl-weyl}`). -/
@[expose]
def liftWeyl {N : ℕ} (hN : 5 ≤ N) {R : Type u} [CommRing R]
    {α : Matrix.SpecialLinearGroup (Fin N) R × Matrix.SpecialLinearGroup (Fin N) R → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) R) α)]
    {i j : Fin N} (hij : i ≠ j) (u : Rˣ) :
    CentralCover (Matrix.SpecialLinearGroup (Fin N) R) α :=
  liftGen hN hij (u : R) * liftGen hN hij.symm (-((u⁻¹ : Rˣ) : R)) * liftGen hN hij (u : R)

/-- Diagonal torus lift `h̃_{ij}(u) = w̃_{ij}(u) w̃_{ij}(1)⁻¹` in `CentralCover (SL_N(R)) α`
(`\label{def:gs-scl-weyl}`). -/
@[expose]
def liftDiag {N : ℕ} (hN : 5 ≤ N) {R : Type u} [CommRing R]
    {α : Matrix.SpecialLinearGroup (Fin N) R × Matrix.SpecialLinearGroup (Fin N) R → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) R) α)]
    {i j : Fin N} (hij : i ≠ j) (u : Rˣ) :
    CentralCover (Matrix.SpecialLinearGroup (Fin N) R) α :=
  liftWeyl hN hij u * (liftWeyl hN hij 1)⁻¹

/-- Inverse law `(liftWeyl hij u)⁻¹ = liftWeyl hij (-u)` (`\label{prop:gs-scl-weyl}`). -/
theorem weyl_inv {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j : Fin N} (hij : i ≠ j) (u : Kˣ) :
    (liftWeyl hN (α := α) hij u)⁻¹ = liftWeyl hN (α := α) hij (-u) := by
  have hinv_neg : (-((-u)⁻¹ : Kˣ) : K) = (u⁻¹ : Kˣ) := by
    have heq : ((-u)⁻¹ : Kˣ) = -(u⁻¹) := Units.ext (by simp)
    rw [heq, Units.val_neg, neg_neg]
  dsimp only [liftWeyl]
  rw [mul_inv_rev, mul_inv_rev, liftGen_inv, liftGen_inv, neg_neg, Units.val_neg, hinv_neg,
    mul_assoc]

/-- Disjoint Weyl conjugation `w̃_{ij}(u) x̃_{kl}(r) w̃_{ij}(u)⁻¹ = x̃_{kl}(r)`
(`\label{prop:gs-scl-weyl}`). -/
theorem weyl_disj {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (u : Kˣ) (r : K) :
    liftWeyl hN (α := α) hij u * liftGen hN hkl r * (liftWeyl hN (α := α) hij u)⁻¹ =
      liftGen hN hkl r := by
  have hc1 := liftGen_comm (α := α) hN hij hkl hjk hil (u : K) r
  have hc2 := liftGen_comm (α := α) hN hij.symm hkl hik hjl (-((u⁻¹ : Kˣ) : K)) r
  have hc : Commute (liftWeyl hN (α := α) hij u) (liftGen hN hkl r) :=
    (hc1.mul_left hc2).mul_left hc1
  rw [hc.eq, mul_inv_cancel_right]

/-- Chained Weyl conjugation `w̃_{ij}(u) x̃_{jk}(r) w̃_{ij}(u)⁻¹ = x̃_{ik}(u * r)`
(`\label{prop:gs-scl-weyl}`). -/
theorem weyl_right {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (u : Kˣ) (r : K) :
    liftWeyl hN (α := α) hij u * liftGen hN hjk r * (liftWeyl hN (α := α) hij u)⁻¹ =
      liftGen hN hik ((u : K) * r) := by
  let a := liftGen hN (α := α) hij (u : K)
  let b := liftGen hN (α := α) hij.symm (-((u⁻¹ : Kˣ) : K))
  have hc1 : a * liftGen hN hjk r * a⁻¹ =
      liftGen hN hik ((u : K) * r) * liftGen hN hjk r :=
    mul_inv_eq_iff_eq_mul.mp (liftGen_chain hN hij hjk hik (u : K) r)
  have hc2 : b * liftGen hN hik ((u : K) * r) * b⁻¹ =
      liftGen hN hjk (-r) * liftGen hN hik ((u : K) * r) := by
    have h := mul_inv_eq_iff_eq_mul.mp
      (liftGen_chain (α := α) hN hij.symm hik hjk (-((u⁻¹ : Kˣ) : K)) ((u : K) * r))
    have hval : (-((u⁻¹ : Kˣ) : K)) * ((u : K) * r) = -r := by
      rw [Units.val_inv_eq_inv_val, neg_mul, ← mul_assoc, inv_mul_cancel₀ u.ne_zero, one_mul]
    rwa [hval] at h
  have hb_jk := (liftGen_comm (α := α) hN hij.symm hjk hij hjk (-((u⁻¹ : Kˣ) : K)) r).eq
  have hjk_ik := (liftGen_comm (α := α) hN hjk hik hik.symm hjk (-r) ((u : K) * r)).eq
  have ha_ik := (liftGen_comm (α := α) hN hij hik hij.symm hik (u : K) ((u : K) * r)).eq
  change a * b * a * liftGen hN hjk r * (a * b * a)⁻¹ = _
  calc a * b * a * liftGen hN hjk r * (a * b * a)⁻¹
      = a * (b * (a * liftGen hN hjk r * a⁻¹) * b⁻¹) * a⁻¹ := by group
    _ = a * ((b * liftGen hN hik ((u : K) * r) * b⁻¹) *
          (b * liftGen hN hjk r * b⁻¹)) * a⁻¹ := by
          rw [hc1]
          group
    _ = a * (liftGen hN hik ((u : K) * r) *
          (liftGen hN hjk (-r) * liftGen hN hjk r)) * a⁻¹ := by
          rw [hc2, hb_jk, mul_inv_cancel_right, hjk_ik]
          group
    _ = liftGen hN hik ((u : K) * r) := by
          rw [liftGen_add, neg_add_cancel, liftGen_zero, mul_one, ha_ik, mul_inv_cancel_right]

/-- Left Weyl conjugation `w̃_{ij}(u) x̃_{ik}(r) w̃_{ij}(u)⁻¹ = x̃_{jk}(-u⁻¹ * r)`
(`\label{prop:gs-scl-weyl}`). -/
theorem weyl_left {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (u : Kˣ) (r : K) :
    liftWeyl hN (α := α) hij u * liftGen hN hik r * (liftWeyl hN (α := α) hij u)⁻¹ =
      liftGen hN hjk (-((u⁻¹ : Kˣ) : K) * r) := by
  have h1 := weyl_right (α := α) hN hij hjk hik (-u) (-((u⁻¹ : Kˣ) : K) * r)
  have hval : ((-u : Kˣ) : K) * (-((u⁻¹ : Kˣ) : K) * r) = r := by
    rw [Units.val_neg, Units.val_inv_eq_inv_val, ← mul_assoc, neg_mul_neg,
      mul_inv_cancel₀ u.ne_zero, one_mul]
  rw [hval, ← weyl_inv hN hij u] at h1
  calc liftWeyl hN hij u * liftGen hN hik r * (liftWeyl hN hij u)⁻¹
      = liftWeyl hN hij u * ((liftWeyl hN hij u)⁻¹ *
          liftGen hN hjk (-((u⁻¹ : Kˣ) : K) * r) * ((liftWeyl hN hij u)⁻¹)⁻¹) *
          (liftWeyl hN hij u)⁻¹ := by rw [h1]
    _ = liftGen hN hjk (-((u⁻¹ : Kˣ) : K) * r) := by group

/-- Incoming Weyl conjugation `w̃_{ij}(u) x̃_{ki}(r) w̃_{ij}(u)⁻¹ = x̃_{kj}(-r * u)`
(`\label{prop:gs-scl-weyl}`). -/
theorem weyl_in {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j k : Fin N} (hij : i ≠ j) (hkj : k ≠ j) (hki : k ≠ i) (u : Kˣ) (r : K) :
    liftWeyl hN (α := α) hij u * liftGen hN hki r * (liftWeyl hN (α := α) hij u)⁻¹ =
      liftGen hN hkj (-r * (u : K)) := by
  let a := liftGen hN (α := α) hij (u : K)
  let b := liftGen hN (α := α) hij.symm (-((u⁻¹ : Kˣ) : K))
  let gr := liftGen hN (α := α) hki r
  let gkr := liftGen hN (α := α) hkj (-r * (u : K))
  have hc1 : a * gr * a⁻¹ = gkr * gr := by
    have hcomm_inv : a * gr * a⁻¹ = ⁅gr, a⁆⁻¹ * gr := by
      rw [← commutatorElement_inv, commutatorElement_def]
      group
    dsimp [gr, gkr, a] at hcomm_inv ⊢
    rw [hcomm_inv, liftGen_chain (α := α) hN hki hij hkj, liftGen_inv, neg_mul]
  have hc2 : b * gkr * b⁻¹ = liftGen hN (α := α) hki (-r) * gkr := by
    have hcomm_inv : b * gkr * b⁻¹ = ⁅gkr, b⁆⁻¹ * gkr := by
      rw [← commutatorElement_inv, commutatorElement_def]
      group
    have hval : -((-r * (u : K)) * (-((u⁻¹ : Kˣ) : K))) = -r := by
      rw [Units.val_inv_eq_inv_val, mul_neg, neg_neg, mul_assoc, mul_inv_cancel₀ u.ne_zero,
        mul_one]
    dsimp [gkr, b] at hcomm_inv ⊢
    rw [hcomm_inv, liftGen_chain (α := α) hN hkj hij.symm hki, liftGen_inv, hval]
  have hb_ki : b * gr = gr * b := (liftGen_comm (α := α) hN hij.symm hki hki.symm hij.symm
    (-((u⁻¹ : Kˣ) : K)) r).eq
  have hki_kj : liftGen hN (α := α) hki (-r) * gkr = gkr * liftGen hN (α := α) hki (-r) :=
    (liftGen_comm (α := α) hN hki hkj hki.symm hkj (-r) (-r * (u : K))).eq
  have ha_kj : a * gkr = gkr * a :=
    (liftGen_comm (α := α) hN hij hkj hkj.symm hij (u : K) (-r * (u : K))).eq
  change a * b * a * gr * (a * b * a)⁻¹ = gkr
  calc a * b * a * gr * (a * b * a)⁻¹
      = a * (b * (a * gr * a⁻¹) * b⁻¹) * a⁻¹ := by group
    _ = a * ((b * gkr * b⁻¹) * (b * gr * b⁻¹)) * a⁻¹ := by
          rw [hc1]
          group
    _ = a * (gkr * (liftGen hN (α := α) hki (-r) * gr)) * a⁻¹ := by
          rw [hc2, hb_ki, mul_inv_cancel_right, hki_kj]
          group
    _ = gkr := by
          dsimp [gr]
          rw [liftGen_add, neg_add_cancel, liftGen_zero, mul_one, ha_kj, mul_inv_cancel_right]

/-- Outgoing Weyl conjugation `w̃_{ij}(u) x̃_{kj}(r) w̃_{ij}(u)⁻¹ = x̃_{ki}(r * u⁻¹)`
(`\label{prop:gs-scl-weyl}`). -/
theorem weyl_out {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j k : Fin N} (hij : i ≠ j) (hkj : k ≠ j) (hki : k ≠ i) (u : Kˣ) (r : K) :
    liftWeyl hN (α := α) hij u * liftGen hN hkj r * (liftWeyl hN (α := α) hij u)⁻¹ =
      liftGen hN hki (r * ((u⁻¹ : Kˣ) : K)) := by
  have h1 := weyl_in (α := α) hN hij hkj hki (-u) (r * ((u⁻¹ : Kˣ) : K))
  have hval : -(r * ((u⁻¹ : Kˣ) : K)) * ((-u : Kˣ) : K) = r := by
    rw [Units.val_neg, Units.val_inv_eq_inv_val, mul_neg, neg_mul, neg_neg, mul_assoc,
      inv_mul_cancel₀ u.ne_zero, mul_one]
  rw [hval, ← weyl_inv hN hij u] at h1
  calc liftWeyl hN hij u * liftGen hN hkj r * (liftWeyl hN hij u)⁻¹
      = liftWeyl hN hij u * ((liftWeyl hN hij u)⁻¹ *
          liftGen hN hki (r * ((u⁻¹ : Kˣ) : K)) * ((liftWeyl hN hij u)⁻¹)⁻¹) *
          (liftWeyl hN hij u)⁻¹ := by rw [h1]
    _ = liftGen hN hki (r * ((u⁻¹ : Kˣ) : K)) := by group

/-- Same-root Weyl reversal `w̃_{ij}(u) x̃_{ij}(r) w̃_{ij}(u)⁻¹ = x̃_{ji}(-u⁻¹^2 * r)`
(`\label{prop:gs-scl-weyl}`). -/
theorem weyl_same {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j : Fin N} (hij : i ≠ j) (u : Kˣ) (r : K) :
    liftWeyl hN (α := α) hij u * liftGen hN hij r * (liftWeyl hN (α := α) hij u)⁻¹ =
      liftGen hN hij.symm (-((u⁻¹ : Kˣ) : K) ^ 2 * r) := by
  let k := thirdIdx (by omega : 3 ≤ N) i j
  have hk := thirdIdx_ne (by omega : 3 ≤ N) i j
  let w := liftWeyl hN (α := α) hij u
  let g1 := liftGen hN (α := α) hk.1.symm (1 : K)
  let g2 := liftGen hN (α := α) hk.2 r
  have hch : liftGen hN (α := α) hij r = ⁅g1, g2⁆ := by
    dsimp [g1, g2]
    rw [liftGen_chain (α := α) hN hk.1.symm hk.2 hij, one_mul]
  have hconj : w * ⁅g1, g2⁆ * w⁻¹ = ⁅w * g1 * w⁻¹, w * g2 * w⁻¹⁆ := by
    rw [commutatorElement_def, commutatorElement_def]
    group
  rw [hch, hconj]
  dsimp [g1, g2]
  rw [weyl_left (α := α) hN hij hk.2.symm hk.1.symm u 1,
    weyl_out (α := α) hN hij hk.2 hk.1 u r,
    liftGen_chain (α := α) hN hk.2.symm hk.1 hij.symm]
  congr 1
  ring

/-- Opposite-root Weyl reversal `w̃_{ij}(u) x̃_{ji}(r) w̃_{ij}(u)⁻¹ = x̃_{ij}(-u^2 * r)`
(`\label{prop:gs-scl-weyl}`). -/
theorem weyl_opp {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j : Fin N} (hij : i ≠ j) (u : Kˣ) (r : K) :
    liftWeyl hN (α := α) hij u * liftGen hN hij.symm r * (liftWeyl hN (α := α) hij u)⁻¹ =
      liftGen hN hij (-(u : K) ^ 2 * r) := by
  have h1 := weyl_same (α := α) hN hij (-u) (-(u : K) ^ 2 * r)
  have hneg_u : (((-u)⁻¹ : Kˣ) : K) = -(u : K)⁻¹ := by
    have heq : ((-u)⁻¹ : Kˣ) = -(u⁻¹) := Units.ext (by simp)
    rw [heq, Units.val_neg, Units.val_inv_eq_inv_val]
  have hval : -(((-u)⁻¹ : Kˣ) : K) ^ 2 * (-(u : K) ^ 2 * r) = r := by
    rw [hneg_u, neg_sq, ← mul_assoc, neg_mul_neg, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 u.ne_zero), one_mul]
  rw [hval, ← weyl_inv hN hij u] at h1
  calc liftWeyl hN hij u * liftGen hN hij.symm r * (liftWeyl hN hij u)⁻¹
      = liftWeyl hN hij u * ((liftWeyl hN hij u)⁻¹ *
          liftGen hN hij (-(u : K) ^ 2 * r) * ((liftWeyl hN hij u)⁻¹)⁻¹) *
          (liftWeyl hN hij u)⁻¹ := by rw [h1]
    _ = liftGen hN hij (-(u : K) ^ 2 * r) := by group

/-- Tits braid relation `w̃_{ij}(1) w̃_{jk}(1) w̃_{ij}(1) = w̃_{jk}(1) w̃_{ij}(1) w̃_{jk}(1)`
(`\label{prop:gs-scl-weyl}`). -/
theorem weyl_braid {N : ℕ} (hN : 5 ≤ N) {K : Type u} [Field K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    {i j k : Fin N} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    liftWeyl hN (α := α) hij 1 * liftWeyl hN hjk 1 * liftWeyl hN hij 1 =
      liftWeyl hN hjk 1 * liftWeyl hN hij 1 * liftWeyl hN hjk 1 := by
  let A := liftWeyl hN (α := α) hij 1
  let B := liftWeyl hN (α := α) hjk 1
  have hAB : A * B * A⁻¹ = liftWeyl hN (α := α) hik 1 := by
    dsimp [B, liftWeyl]
    calc A * (liftGen hN hjk (1 : K) * liftGen hN hjk.symm (-(((1 : Kˣ)⁻¹ : Kˣ) : K)) *
            liftGen hN hjk 1) * A⁻¹
        = (A * liftGen hN hjk 1 * A⁻¹) *
            (A * liftGen hN hjk.symm (-1) * A⁻¹) *
            (A * liftGen hN hjk 1 * A⁻¹) := by
            simp only [inv_one, Units.val_one]
            group
      _ = liftWeyl hN hik 1 := by
            rw [weyl_right hN hij hjk hik 1 1, weyl_out hN hij hjk.symm hik.symm 1 (-1)]
            simp [liftWeyl]
  have hBA : B⁻¹ * A * B = liftWeyl hN (α := α) hik 1 := by
    have hBi : B⁻¹ = liftWeyl hN (α := α) hjk (-1) := weyl_inv hN hjk 1
    let C := liftWeyl hN (α := α) hjk (-1)
    have hCA : C * A * C⁻¹ = liftWeyl hN (α := α) hik 1 := by
      dsimp [A, liftWeyl]
      calc C * (liftGen hN hij (1 : K) * liftGen hN hij.symm (-(((1 : Kˣ)⁻¹ : Kˣ) : K)) *
              liftGen hN hij 1) * C⁻¹
          = (C * liftGen hN hij 1 * C⁻¹) *
              (C * liftGen hN hij.symm (-1) * C⁻¹) *
              (C * liftGen hN hij 1 * C⁻¹) := by
              simp only [inv_one, Units.val_one]
              group
        _ = liftWeyl hN hik 1 := by
              rw [weyl_in hN hjk hik hij (-1) 1,
                weyl_left hN hjk hik.symm hij.symm (-1) (-1)]
              simp [liftWeyl]
    have hBC : B⁻¹ = C := weyl_inv hN hjk 1
    have hCB : C⁻¹ = B := by
      rw [← hBC, inv_inv]
    calc B⁻¹ * A * B
        = C * A * C⁻¹ := by rw [hBC, hCB]
      _ = liftWeyl hN hik 1 := hCA
  have heq : A * B * A⁻¹ = B⁻¹ * A * B := hAB.trans hBA.symm
  have hmul : B * (A * B * A⁻¹) * A = B * (B⁻¹ * A * B) * A :=
    congrArg (fun x ↦ B * x * A) heq
  calc A * B * A
      = B * (B⁻¹ * A * B) * A := by group
    _ = B * (A * B * A⁻¹) * A := by rw [← hmul]
    _ = B * A * B := by group


/-! ### 4. Ground Realization over `ℚ` at Rank `5` -/

/-- Ground witness exercising `NormCocycle`, `normCocycle`, `CentralCover`, `coverBase`,
`liftComm`, `slTransvec`, `thirdIdx`, `liftGen`, `liftWeyl`, and `liftDiag` over `ℚ` at rank `5`
(`\label{prop:gs-scl-ground}`). -/
theorem ground_cover_lift :
    NormCocycle (Matrix.SpecialLinearGroup (Fin 5) ℚ) (normCocycle 0) ∧
      thirdIdx (N := 5) (by norm_num) 0 1 ≠ 0 ∧
      (have _ : Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin 5) ℚ) 0) :=
        ⟨⟨isCocycle_zero _, rfl⟩⟩
      let h01 : (0 : Fin 5) ≠ 1 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
      liftGen (N := 5) le_rfl (α := 0) h01 (0 : ℚ) = 1 ∧
        liftDiag (N := 5) le_rfl (α := 0) h01 (1 : ℚˣ) = 1) := by
  have hnorm0 : NormCocycle (Matrix.SpecialLinearGroup (Fin 5) ℚ) 0 :=
    ⟨isCocycle_zero _, rfl⟩
  let _ : Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin 5) ℚ) 0) := ⟨hnorm0⟩
  have h01 : (0 : Fin 5) ≠ 1 := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  exact ⟨(normCocycle_cohom (isCocycle_zero _)).1,
    (thirdIdx_ne (N := 5) (by norm_num) 0 1).1,
    liftGen_zero le_rfl h01,
    mul_inv_cancel _⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift

end
