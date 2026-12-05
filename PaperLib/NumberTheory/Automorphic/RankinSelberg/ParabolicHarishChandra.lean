/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.GelfandInvariant.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Abelian
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan
import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic

/-!
# Maximal Parabolic PBW Factorization and Harish-Chandra Projection for `𝔤𝔩ₙ(ℂ)`

For every rank `n : ℕ` and block split `j : ℕ`, we construct the maximal parabolic `(j, n - j)`
abelian upper nilpotent radical `parabolicUpperNil n j`, block-diagonal Levi subalgebra
`parabolicLevi n j`, Levi central Cartan element `parabolicLeviCenter n j`, Gelfand trace-invariant
central subalgebra `gelfandCenterSubalgebra n`, and right enveloping ideal `parabolicRightIdeal n j`
inside `U(𝔤𝔩ₙ(ℂ))`. Combining relative Poincaré–Birkhoff–Witt tensor factorizations with
`ad(parabolicLeviCenter n j)` weight separation on the abelian opposite nilradical, we construct the
parabolic Harish-Chandra `ℂ`-algebra homomorphism `parabolicHCProj n j` from `Z(U(𝔤𝔩ₙ(ℂ)))` into
`Z(U(parabolicLevi n j))` modulo `parabolicRightIdeal n j`.

## Main declarations

* `parabolicUpperNil`
* `parabolicLevi`
* `parabolicLeviCenter`
* `gelfandCenterSubalgebra`
* `gelfandCenterSubalgebra_le_center`
* `parabolicRightIdeal`
* `parabolicHCProj`
* `parabolicLeviCenterInLevi`
-/

public section

namespace PaperLib


namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.ParabolicCapelli

open Finset Matrix
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 1: Maximal Parabolic Subalgebras, Levi Center, and Gelfand Subalgebra -/

/-- Shorthand for complex `n × n` matrices `𝔤𝔩ₙ(ℂ)`. -/
abbrev GlMat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

/-- Shorthand for the universal enveloping algebra `U(𝔤𝔩ₙ(ℂ))`. -/
abbrev GlUEA (n : ℕ) : Type := UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)

/-- Functorial algebra map on universal enveloping algebras over `ℂ`. -/
noncomputable abbrev ueaMap {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (f : L₁ →ₗ⁅ℂ⁆ L₂) :
    UniversalEnvelopingAlgebra ℂ L₁ →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ L₂ :=
  TauCeti.UniversalEnvelopingAlgebra.map ℂ f

/-- Evaluation of `ueaMap f` on a Lie algebra generator `ι x`. -/
theorem ueaMap_ι {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (f : L₁ →ₗ⁅ℂ⁆ L₂) (x : L₁) :
    ueaMap f (UniversalEnvelopingAlgebra.ι ℂ x) = UniversalEnvelopingAlgebra.ι ℂ (f x) :=
  TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ f x

/-- Composition of functorial universal enveloping algebra maps. -/
theorem ueaMap_comp {L₁ L₂ L₃ : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] [LieRing L₃] [LieAlgebra ℂ L₃]
    (g : L₂ →ₗ⁅ℂ⁆ L₃) (f : L₁ →ₗ⁅ℂ⁆ L₂) :
    (ueaMap g).comp (ueaMap f) = ueaMap (g.comp f) :=
  (TauCeti.UniversalEnvelopingAlgebra.map_comp ℂ f g).symm

/-- Underlying algebra homomorphism of `TauCeti.UniversalEnvelopingAlgebra.mapEquiv`. -/
theorem mapEquiv_toAlgHom_eq_ueaMap {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) :
    (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e).toAlgHom = ueaMap e.toLieHom :=
  TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom ℂ e

private theorem upperNil_mul_eq_zero {n j : ℕ} {X Y : GlMat n}
    (hX : ∀ a b : Fin n, ¬ (a.1 < j ∧ j ≤ b.1) → X a b = 0)
    (hY : ∀ a b : Fin n, ¬ (a.1 < j ∧ j ≤ b.1) → Y a b = 0) :
    X * Y = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hc : c.1 < j
  · have h0 : X a c = 0 := hX a c (fun h ↦ Nat.not_lt.mpr h.2 hc)
    rw [h0, zero_mul]
  · have h0 : Y c b = 0 := hY c b (fun h ↦ hc h.1)
    rw [h0, mul_zero]

/-- The abelian upper nilpotent radical of the `(j, n - j)` maximal parabolic subalgebra of
`𝔤𝔩ₙ(ℂ)`, consisting of matrices supported strictly on the upper-right `j × (n - j)` block
`a < j ≤ b`. -/
def parabolicUpperNil (n j : ℕ) : LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := { X | ∀ a b : Fin n, ¬ (a.1 < j ∧ j ≤ b.1) → X a b = 0 }
  add_mem' {X Y} hX hY a b hab := by
    rw [Matrix.add_apply, hX a b hab, hY a b hab, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c {X} hX a b hab := by
    rw [Matrix.smul_apply, hX a b hab, smul_zero]
  lie_mem' {X Y} hX hY a b _ := by
    rw [LieRing.of_associative_ring_bracket, upperNil_mul_eq_zero hX hY,
      upperNil_mul_eq_zero hY hX, sub_self, Matrix.zero_apply]

/-- Membership criterion for `parabolicUpperNil n j`. -/
theorem mem_parabolicUpperNil_iff {n j : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ parabolicUpperNil n j ↔ ∀ a b : Fin n, ¬ (a.1 < j ∧ j ≤ b.1) → X a b = 0 :=
  Iff.rfl

/-- The upper nilpotent radical `parabolicUpperNil n j` is an abelian Lie subalgebra. -/
theorem lie_eq_zero_of_mem_parabolicUpperNil {n j : ℕ} {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ parabolicUpperNil n j) (hY : Y ∈ parabolicUpperNil n j) :
    ⁅X, Y⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, upperNil_mul_eq_zero hX hY,
    upperNil_mul_eq_zero hY hX, sub_self]

/-- Abelian Lie algebra instance on `parabolicUpperNil n j`. -/
instance instIsLieAbelianParabolicUpperNil (n j : ℕ) :
    IsLieAbelian (parabolicUpperNil n j) where
  trivial X Y := Subtype.ext (lie_eq_zero_of_mem_parabolicUpperNil X.2 Y.2)

private theorem levi_mul_mem {n j : ℕ} {X Y : GlMat n}
    (hX : ∀ a b : Fin n, ¬ (a.1 < j ↔ b.1 < j) → X a b = 0)
    (hY : ∀ a b : Fin n, ¬ (a.1 < j ↔ b.1 < j) → Y a b = 0)
    (a b : Fin n) (hab : ¬ (a.1 < j ↔ b.1 < j)) :
    (X * Y) a b = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hac : a.1 < j ↔ c.1 < j
  · have hcb : ¬ (c.1 < j ↔ b.1 < j) := fun h ↦ hab (hac.trans h)
    rw [hY c b hcb, mul_zero]
  · rw [hX a c hac, zero_mul]

/-- The block-diagonal Levi subalgebra `𝔤𝔩ⱼ(ℂ) × 𝔤𝔩_{n - j}(ℂ)` of the `(j, n - j)` maximal
parabolic subalgebra of `𝔤𝔩ₙ(ℂ)`. -/
def parabolicLevi (n j : ℕ) : LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := { X | ∀ a b : Fin n, ¬ (a.1 < j ↔ b.1 < j) → X a b = 0 }
  add_mem' {X Y} hX hY a b hab := by
    rw [Matrix.add_apply, hX a b hab, hY a b hab, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c {X} hX a b hab := by
    rw [Matrix.smul_apply, hX a b hab, smul_zero]
  lie_mem' {X Y} hX hY a b hab := by
    rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply,
      levi_mul_mem hX hY a b hab, levi_mul_mem hY hX a b hab, sub_zero]

/-- Membership criterion for `parabolicLevi n j`. -/
theorem mem_parabolicLevi_iff {n j : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ parabolicLevi n j ↔ ∀ a b : Fin n, ¬ (a.1 < j ↔ b.1 < j) → X a b = 0 :=
  Iff.rfl

/-- The central Cartan element `∑_{a < j} ι(E_{a, a})` of the upper-left `𝔤𝔩ⱼ(ℂ)` Levi block in
`U(𝔤𝔩ₙ(ℂ))`. -/
noncomputable def parabolicLeviCenter (n j : ℕ) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a.1 < j),
    UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a a (1 : ℂ))

/-- Unfolding equation for `parabolicLeviCenter`. -/
theorem parabolicLeviCenter_def (n j : ℕ) :
    parabolicLeviCenter n j =
      ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a.1 < j),
        UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a a (1 : ℂ)) :=
  (rfl)

/-- The `ℂ`-subalgebra of `U(𝔤𝔩ₙ(ℂ))` generated by the Gelfand trace invariants of degrees
`1, …, n`. -/
noncomputable def gelfandCenterSubalgebra (n : ℕ) :
    Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :=
  Algebra.adjoin ℂ { u | ∃ r ∈ Finset.Icc 1 n, TauCeti.gelfandInvariant ℂ (Fin n) r = u }

/-- Unfolding equation for `gelfandCenterSubalgebra`. -/
theorem gelfandCenterSubalgebra_def (n : ℕ) :
    gelfandCenterSubalgebra n =
      Algebra.adjoin ℂ { u | ∃ r ∈ Finset.Icc 1 n, TauCeti.gelfandInvariant ℂ (Fin n) r = u } :=
  (rfl)

/-- Every element of `gelfandCenterSubalgebra n` is central in `U(𝔤𝔩ₙ(ℂ))`. -/
theorem gelfandCenterSubalgebra_le_center (n : ℕ) :
    gelfandCenterSubalgebra n ≤
      Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) := by
  rw [gelfandCenterSubalgebra, Algebra.adjoin_le_iff]
  rintro u ⟨r, _, rfl⟩
  exact TauCeti.gelfandInvariant_mem_center ℂ (Fin n) r

/-- Every Gelfand invariant of degree `r ∈ [1, n]` belongs to `gelfandCenterSubalgebra n`. -/
theorem gelfandInvariant_mem_gelfandCenterSubalgebra {n r : ℕ} (hr : r ∈ Finset.Icc 1 n) :
    TauCeti.gelfandInvariant ℂ (Fin n) r ∈ gelfandCenterSubalgebra n :=
  Algebra.subset_adjoin ⟨r, hr, rfl⟩

/-- Two `ℂ`-algebra homomorphisms out of `gelfandCenterSubalgebra n` agree whenever they agree on
all Gelfand trace invariants of degrees `1, …, n`. -/
theorem gelfandCenterSubalgebra_algHom_ext {n : ℕ} {A : Type*} [Semiring A] [Algebra ℂ A]
    {φ₁ φ₂ : gelfandCenterSubalgebra n →ₐ[ℂ] A}
    (h : ∀ r : ℕ, ∀ hr : r ∈ Finset.Icc 1 n,
      φ₁ ⟨TauCeti.gelfandInvariant ℂ (Fin n) r,
        gelfandInvariant_mem_gelfandCenterSubalgebra hr⟩ =
      φ₂ ⟨TauCeti.gelfandInvariant ℂ (Fin n) r,
        gelfandInvariant_mem_gelfandCenterSubalgebra hr⟩) :
    φ₁ = φ₂ := by
  let eqSub : Subalgebra ℂ (gelfandCenterSubalgebra n) :=
    { carrier := { x | φ₁ x = φ₂ x }
      mul_mem' := fun {a b} ha hb ↦ by
        change φ₁ (a * b) = φ₂ (a * b)
        rw [map_mul, map_mul, ha, hb]
      one_mem' := by
        change φ₁ 1 = φ₂ 1
        rw [map_one, map_one]
      add_mem' := fun {a b} ha hb ↦ by
        change φ₁ (a + b) = φ₂ (a + b)
        rw [map_add, map_add, ha, hb]
      zero_mem' := by
        change φ₁ 0 = φ₂ 0
        rw [map_zero, map_zero]
      algebraMap_mem' := fun c ↦ by
        change φ₁ (algebraMap ℂ _ c) = φ₂ (algebraMap ℂ _ c)
        rw [AlgHom.commutes, AlgHom.commutes] }
  have hle : gelfandCenterSubalgebra n ≤ eqSub.map (gelfandCenterSubalgebra n).val := by
    conv_lhs => rw [gelfandCenterSubalgebra]
    rw [Algebra.adjoin_le_iff]
    rintro u ⟨r, hr, rfl⟩
    exact ⟨⟨TauCeti.gelfandInvariant ℂ (Fin n) r,
      gelfandInvariant_mem_gelfandCenterSubalgebra hr⟩, h r hr, rfl⟩
  ext z
  obtain ⟨z', hz', hval⟩ := hle z.2
  have hzz' : z' = z := Subtype.ext hval
  subst hzz'
  exact hz'

/-- On any nonzero `U(𝔤𝔩ₙ(ℂ))`-module `W` where the Gelfand trace invariants of degrees `1, …, n`
act by scalars `χ r`, there exists a `ℂ`-algebra homomorphism
`φ : gelfandCenterSubalgebra n →ₐ[ℂ] ℂ` taking value `χ r` on each degree-`r` Gelfand invariant
such that every `z ∈ gelfandCenterSubalgebra n` acts on `W` by `φ z`. -/
theorem exists_algHom_gelfandCenterSubalgebra_of_smul {n : ℕ} (χ : ℕ → ℂ)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) W]
    [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) W]
    (hW : ∃ w₀ : W, w₀ ≠ 0)
    (hχ : ∀ r ∈ Finset.Icc 1 n, ∀ w : W,
      TauCeti.gelfandInvariant ℂ (Fin n) r • w = χ r • w) :
    ∃ φ : gelfandCenterSubalgebra n →ₐ[ℂ] ℂ,
      (∀ r : ℕ, ∀ hr : r ∈ Finset.Icc 1 n,
        φ ⟨TauCeti.gelfandInvariant ℂ (Fin n) r,
          gelfandInvariant_mem_gelfandCenterSubalgebra hr⟩ = χ r) ∧
      ∀ (z : gelfandCenterSubalgebra n) (w : W),
        (z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) • w = φ z • w := by
  let S : Subalgebra ℂ (GlUEA n) :=
    { carrier := { u | ∃ c : ℂ, ∀ v : W, u • v = c • v }
      algebraMap_mem' := fun c ↦ ⟨c, fun v ↦ algebraMap_smul (GlUEA n) c v⟩
      zero_mem' := ⟨0, fun v ↦ by rw [zero_smul, zero_smul]⟩
      one_mem' := ⟨1, fun v ↦ by rw [one_smul, one_smul]⟩
      add_mem' := fun {a b} ⟨ca, hca⟩ ⟨cb, hcb⟩ ↦
        ⟨ca + cb, fun v ↦ by rw [add_smul, hca v, hcb v, add_smul]⟩
      mul_mem' := fun {a b} ⟨ca, hca⟩ ⟨cb, hcb⟩ ↦
        ⟨ca * cb, fun v ↦ by rw [mul_smul, hcb v, smul_comm a cb, hca v, smul_smul, mul_comm]⟩ }
  have hle : gelfandCenterSubalgebra n ≤ S := by
    rw [gelfandCenterSubalgebra, Algebra.adjoin_le_iff]
    rintro u ⟨r, hr, rfl⟩
    exact ⟨χ r, fun v ↦ hχ r hr v⟩
  obtain ⟨w₀, hw₀⟩ := hW
  have hsmul_inj : ∀ {c₁ c₂ : ℂ}, c₁ • w₀ = c₂ • w₀ → c₁ = c₂ := by
    intro c₁ c₂ h
    by_contra hne
    have h0 : (c₁ - c₂) • w₀ = 0 := by rw [sub_smul, h, sub_self]
    exact hw₀ ((smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne))
  choose cFn hcFn using fun z : gelfandCenterSubalgebra n ↦ hle z.2
  let φ : gelfandCenterSubalgebra n →ₐ[ℂ] ℂ :=
    { toFun := cFn
      map_one' := hsmul_inj (by rw [← hcFn 1 w₀, Subalgebra.coe_one, one_smul, one_smul])
      map_mul' := fun x y ↦ hsmul_inj (by
        rw [← hcFn (x * y) w₀, Subalgebra.coe_mul, mul_smul, hcFn y w₀,
          smul_comm (x : GlUEA n), hcFn x w₀, smul_smul, mul_comm])
      map_zero' := hsmul_inj (by rw [← hcFn 0 w₀, Subalgebra.coe_zero, zero_smul, zero_smul])
      map_add' := fun x y ↦ hsmul_inj (by
        rw [← hcFn (x + y) w₀, Subalgebra.coe_add, add_smul, hcFn x w₀, hcFn y w₀, add_smul])
      commutes' := fun c ↦ hsmul_inj (by
        rw [← hcFn (algebraMap ℂ _ c) w₀, Subalgebra.coe_algebraMap, algebraMap_smul,
          Algebra.algebraMap_self, RingHom.id_apply]) }
  refine ⟨φ, fun r hr ↦ hsmul_inj ?_, hcFn⟩
  exact (hcFn ⟨_, gelfandInvariant_mem_gelfandCenterSubalgebra hr⟩ w₀).symm.trans (hχ r hr w₀)

/-! ### Section 2: Parabolic Right Ideal and Harish-Chandra Projection -/

/-- The `ℂ`-submodule (and right ideal) of `U(𝔤𝔩ₙ(ℂ))` generated on the left by the upper-right
matrix units `E_{a, b}` with `a < j ≤ b`. -/
def parabolicRightIdeal (n j : ℕ) :
    Submodule ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) where
  carrier := { v | ∃ u : Fin n → Fin n → GlUEA n,
    v = ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a.1 < j),
          ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ j ≤ b.1),
            UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b (1 : ℂ)) * u a b }
  zero_mem' := ⟨fun _ _ ↦ 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
    refine ⟨fun a b ↦ u₁ a b + u₂ a b, ?_⟩
    simp_rw [mul_add, Finset.sum_add_distrib]
  smul_mem' := by
    rintro c _ ⟨u, rfl⟩
    refine ⟨fun a b ↦ c • u a b, ?_⟩
    simp_rw [mul_smul_comm, Finset.smul_sum]

/-- Explicit double-sum membership characterization for `parabolicRightIdeal n j`. -/
theorem mem_parabolicRightIdeal_iff {n j : ℕ}
    {v : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)} :
    v ∈ parabolicRightIdeal n j ↔
      ∃ u : Fin n → Fin n → UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ),
        v = ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a.1 < j),
              ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ j ≤ b.1),
                UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b (1 : ℂ)) * u a b :=
  Iff.rfl

/-- Right multiplication preserves `parabolicRightIdeal n j`. -/
theorem mul_mem_parabolicRightIdeal_right {n j : ℕ}
    {v : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hv : v ∈ parabolicRightIdeal n j)
    (w : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    v * w ∈ parabolicRightIdeal n j := by
  obtain ⟨u, rfl⟩ := hv
  refine ⟨fun a b ↦ u a b * w, ?_⟩
  simp_rw [Finset.sum_mul, mul_assoc]

private theorem ι_mul_mem_parabolicRightIdeal {n j : ℕ} {X : GlMat n}
    (hX : X ∈ parabolicUpperNil n j) (w : GlUEA n) :
    UniversalEnvelopingAlgebra.ι ℂ X * w ∈ parabolicRightIdeal n j := by
  refine ⟨fun a b ↦ X a b • w, ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  rw [map_sum, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with ha
  · rw [map_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with hb
    · have hsmul : Matrix.single a b (X a b) = X a b • Matrix.single a b (1 : ℂ) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, smul_mul_assoc, mul_smul_comm]
    · rw [hX a b (fun h ↦ hb h.2), Matrix.single_zero, map_zero, zero_mul]
  · have hsum0 : ∑ b : Fin n, UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b (X a b)) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [hX a b (fun h ↦ ha h.1), Matrix.single_zero, map_zero]
    rw [map_sum, hsum0, zero_mul]

private theorem lowerNil_mul_eq_zero {n j : ℕ} {X Y : GlMat n}
    (hX : ∀ a b : Fin n, ¬ (b.1 < j ∧ j ≤ a.1) → X a b = 0)
    (hY : ∀ a b : Fin n, ¬ (b.1 < j ∧ j ≤ a.1) → Y a b = 0) :
    X * Y = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hc : c.1 < j
  · have h0 : Y c b = 0 := hY c b (fun h ↦ Nat.not_lt.mpr h.2 hc)
    rw [h0, mul_zero]
  · have h0 : X a c = 0 := hX a c (fun h ↦ hc h.1)
    rw [h0, zero_mul]

private def parabolicLowerNil (n j : ℕ) : LieSubalgebra ℂ (GlMat n) where
  carrier := { X | ∀ a b : Fin n, ¬ (b.1 < j ∧ j ≤ a.1) → X a b = 0 }
  add_mem' {X Y} hX hY a b hab := by
    rw [Matrix.add_apply, hX a b hab, hY a b hab, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c {X} hX a b hab := by
    rw [Matrix.smul_apply, hX a b hab, smul_zero]
  lie_mem' {X Y} hX hY a b _ := by
    rw [LieRing.of_associative_ring_bracket, lowerNil_mul_eq_zero hX hY,
      lowerNil_mul_eq_zero hY hX, sub_self, Matrix.zero_apply]

private instance instIsLieAbelianParabolicLowerNil (n j : ℕ) :
    IsLieAbelian (parabolicLowerNil n j) where
  trivial X Y := Subtype.ext <| by
    change X.1 * Y.1 - Y.1 * X.1 = 0
    rw [lowerNil_mul_eq_zero X.2 Y.2, lowerNil_mul_eq_zero Y.2 X.2, sub_self]

private def parabolicOpp (n j : ℕ) : LieSubalgebra ℂ (GlMat n) where
  carrier := { X | ∀ a b : Fin n, a.1 < j ∧ j ≤ b.1 → X a b = 0 }
  add_mem' {X Y} hX hY a b hab := by
    rw [Matrix.add_apply, hX a b hab, hY a b hab, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c {X} hX a b hab := by
    rw [Matrix.smul_apply, hX a b hab, smul_zero]
  lie_mem' {X Y} hX hY a b hab := by
    have hmul : ∀ {A B : GlMat n},
        (∀ p q : Fin n, p.1 < j ∧ j ≤ q.1 → A p q = 0) →
        (∀ p q : Fin n, p.1 < j ∧ j ≤ q.1 → B p q = 0) →
        (A * B) a b = 0 := by
      intro A B hA hB
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc : c.1 < j
      · rw [hB c b ⟨hc, hab.2⟩, mul_zero]
      · rw [hA a c ⟨hab.1, Nat.not_lt.mp hc⟩, zero_mul]
    rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply,
      hmul hX hY, hmul hY hX, sub_zero]

private theorem parabolicLevi_le_opp (n j : ℕ) :
    parabolicLevi n j ≤ parabolicOpp n j :=
  fun _ hX a b hab ↦ hX a b (fun hiff ↦ Nat.not_lt.mpr hab.2 (hiff.mp hab.1))

private theorem parabolicLowerNil_le_opp (n j : ℕ) :
    parabolicLowerNil n j ≤ parabolicOpp n j :=
  fun _ hX a b hab ↦ hX a b (fun hba ↦ Nat.not_lt.mpr hba.2 hab.1)

private def leviInOpp (n j : ℕ) : LieSubalgebra ℂ (parabolicOpp n j) where
  carrier := { X | X.1 ∈ parabolicLevi n j }
  add_mem' hX hY := (parabolicLevi n j).add_mem hX hY
  zero_mem' := (parabolicLevi n j).zero_mem
  smul_mem' c _ hX := (parabolicLevi n j).smul_mem c hX
  lie_mem' hX hY := (parabolicLevi n j).lie_mem hX hY

private def lowerNilInOpp (n j : ℕ) : LieSubalgebra ℂ (parabolicOpp n j) where
  carrier := { X | X.1 ∈ parabolicLowerNil n j }
  add_mem' hX hY := (parabolicLowerNil n j).add_mem hX hY
  zero_mem' := (parabolicLowerNil n j).zero_mem
  smul_mem' c _ hX := (parabolicLowerNil n j).smul_mem c hX
  lie_mem' hX hY := (parabolicLowerNil n j).lie_mem hX hY

private def leviEquivInOpp (n j : ℕ) :
    parabolicLevi n j ≃ₗ⁅ℂ⁆ leviInOpp n j where
  toFun X := ⟨⟨X.1, parabolicLevi_le_opp n j X.2⟩, X.2⟩
  invFun Y := ⟨Y.1.1, Y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private def lowerNilEquivInOpp (n j : ℕ) :
    parabolicLowerNil n j ≃ₗ⁅ℂ⁆ lowerNilInOpp n j where
  toFun X := ⟨⟨X.1, parabolicLowerNil_le_opp n j X.2⟩, X.2⟩
  invFun Y := ⟨Y.1.1, Y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem isCompl_upperNil_opp (n j : ℕ) :
    IsCompl (parabolicUpperNil n j : Submodule ℂ (GlMat n))
      (parabolicOpp n j : Submodule ℂ (GlMat n)) := by
  refine ⟨Submodule.disjoint_def.mpr fun X hU hO ↦ ?_, codisjoint_iff.mpr ?_⟩
  · ext a b
    by_cases hab : a.1 < j ∧ j ≤ b.1
    · exact hO a b hab
    · exact hU a b hab
  · rw [eq_top_iff]
    intro X _
    let X₁ : GlMat n := Matrix.of fun a b ↦ if a.1 < j ∧ j ≤ b.1 then X a b else 0
    have h₁ : X₁ ∈ parabolicUpperNil n j := fun a b hab ↦ by simp [X₁, hab]
    have h₂ : X - X₁ ∈ parabolicOpp n j := fun a b hab ↦ by simp [X₁, hab]
    exact Submodule.mem_sup.mpr ⟨X₁, h₁, X - X₁, h₂, add_sub_cancel _ _⟩

private theorem isCompl_leviInOpp_lowerNilInOpp (n j : ℕ) :
    IsCompl (leviInOpp n j : Submodule ℂ (parabolicOpp n j))
      (lowerNilInOpp n j : Submodule ℂ (parabolicOpp n j)) := by
  refine ⟨Submodule.disjoint_def.mpr fun X hL hN ↦ ?_, codisjoint_iff.mpr ?_⟩
  · apply Subtype.ext
    ext a b
    by_cases hab : a.1 < j ↔ b.1 < j
    · exact hN a b (fun hba ↦ Nat.not_lt.mpr hba.2 (hab.mpr hba.1))
    · exact hL a b hab
  · rw [eq_top_iff]
    intro X _
    let X_L : GlMat n := Matrix.of fun a b ↦ if a.1 < j ↔ b.1 < j then X.1 a b else 0
    have hXL_mem : X_L ∈ parabolicLevi n j := fun a b hab ↦ by simp [X_L, hab]
    have hXN_mem : X.1 - X_L ∈ parabolicLowerNil n j := by
      intro a b hab
      by_cases hiff : a.1 < j ↔ b.1 < j
      · simp [X_L, hiff]
      · have hne : a.1 < j ∧ j ≤ b.1 := by
          by_cases ha : a.1 < j
          · exact ⟨ha, Nat.not_lt.mp fun hb ↦ hiff ⟨fun _ ↦ hb, fun _ ↦ ha⟩⟩
          · exfalso
            apply hab
            refine ⟨?_, Nat.not_lt.mp ha⟩
            by_contra hb
            exact hiff ⟨fun h ↦ absurd h ha, fun h ↦ absurd h hb⟩
        simp [X_L, hiff, X.2 a b hne]
    refine Submodule.mem_sup.mpr
      ⟨⟨X_L, parabolicLevi_le_opp n j hXL_mem⟩, hXL_mem,
        ⟨X.1 - X_L, parabolicLowerNil_le_opp n j hXN_mem⟩, hXN_mem, ?_⟩
    apply Subtype.ext
    exact add_sub_cancel X_L X.1

private noncomputable def oppMulEquiv (n j : ℕ) :
    UniversalEnvelopingAlgebra ℂ (parabolicLevi n j) ⊗[ℂ]
      UniversalEnvelopingAlgebra ℂ (parabolicLowerNil n j) ≃ₗ[ℂ]
    UniversalEnvelopingAlgebra ℂ (parabolicOpp n j) :=
  (TensorProduct.congr
    (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ (leviEquivInOpp n j)).toLinearEquiv
    (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ (lowerNilEquivInOpp n j)).toLinearEquiv).trans
    (LieSubalgebra.mulEquiv _ _ (isCompl_leviInOpp_lowerNilInOpp n j))

private noncomputable def parabolicMulEquiv (n j : ℕ) :
    UniversalEnvelopingAlgebra ℂ (parabolicUpperNil n j) ⊗[ℂ]
      (UniversalEnvelopingAlgebra ℂ (parabolicLevi n j) ⊗[ℂ]
        UniversalEnvelopingAlgebra ℂ (parabolicLowerNil n j)) ≃ₗ[ℂ]
    GlUEA n :=
  (TensorProduct.congr (LinearEquiv.refl ℂ _) (oppMulEquiv n j)).trans
    (LieSubalgebra.mulEquiv _ _ (isCompl_upperNil_opp n j))

private theorem parabolicMulEquiv_tmul (n j : ℕ)
    (uPos : UniversalEnvelopingAlgebra ℂ (parabolicUpperNil n j))
    (uLevi : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j))
    (uNeg : UniversalEnvelopingAlgebra ℂ (parabolicLowerNil n j)) :
    parabolicMulEquiv n j (uPos ⊗ₜ (uLevi ⊗ₜ uNeg)) =
      ueaMap (parabolicUpperNil n j).incl uPos *
        ueaMap (parabolicLevi n j).incl uLevi *
        ueaMap (parabolicLowerNil n j).incl uNeg := by
  have hcL :
      (ueaMap (parabolicOpp n j).incl).comp
        ((ueaMap (leviInOpp n j).incl).comp
          (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ (leviEquivInOpp n j)).toAlgHom) =
        ueaMap (parabolicLevi n j).incl := by
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom, ueaMap, ueaMap, ueaMap,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp]
    rfl
  have hcN :
      (ueaMap (parabolicOpp n j).incl).comp
        ((ueaMap (lowerNilInOpp n j).incl).comp
          (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ (lowerNilEquivInOpp n j)).toAlgHom) =
        ueaMap (parabolicLowerNil n j).incl := by
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom, ueaMap, ueaMap, ueaMap,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp]
    rfl
  have h1 := AlgHom.congr_fun hcL uLevi
  have h2 := AlgHom.congr_fun hcN uNeg
  simp only [AlgHom.comp_apply] at h1 h2
  simp only [parabolicMulEquiv, oppMulEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, LieSubalgebra.mulEquiv_tmul, AlgEquiv.toLinearEquiv_apply, ueaMap]
  rw [map_mul]
  change TauCeti.UniversalEnvelopingAlgebra.map ℂ (parabolicUpperNil n j).incl uPos *
    (ueaMap (parabolicOpp n j).incl
      (ueaMap (leviInOpp n j).incl
        ((TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ (leviEquivInOpp n j)).toAlgHom uLevi)) *
    ueaMap (parabolicOpp n j).incl
      (ueaMap (lowerNilInOpp n j).incl
        ((TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ (lowerNilEquivInOpp n j)).toAlgHom uNeg))) =
    _
  rw [h1, h2, mul_assoc]

private noncomputable def oppProj (n j : ℕ) :
    GlUEA n →ₗ[ℂ]
      UniversalEnvelopingAlgebra ℂ (parabolicLevi n j) ⊗[ℂ]
        UniversalEnvelopingAlgebra ℂ (parabolicLowerNil n j) :=
  (TensorProduct.lid ℂ _).toLinearMap ∘ₗ
    (Coalgebra.counit (R := ℂ)).rTensor _ ∘ₗ
    (parabolicMulEquiv n j).symm.toLinearMap

private theorem oppProj_tmul (n j : ℕ)
    (uPos : UniversalEnvelopingAlgebra ℂ (parabolicUpperNil n j))
    (uLevi : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j))
    (uNeg : UniversalEnvelopingAlgebra ℂ (parabolicLowerNil n j)) :
    oppProj n j
        (ueaMap (parabolicUpperNil n j).incl uPos *
          ueaMap (parabolicLevi n j).incl uLevi *
          ueaMap (parabolicLowerNil n j).incl uNeg) =
      Coalgebra.counit (R := ℂ) uPos • (uLevi ⊗ₜ uNeg) := by
  rw [← parabolicMulEquiv_tmul]
  simp [oppProj]

/-- The linear parabolic PBW projection `U(𝔤𝔩ₙ(ℂ)) →ₗ[ℂ] U(parabolicLevi n j)` sending an ordered
product `uPos * uLevi * uNeg` to `(ε uPos * ε uNeg) • uLevi`. -/
noncomputable def parabolicProj (n j : ℕ) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ]
      UniversalEnvelopingAlgebra ℂ (parabolicLevi n j) :=
  (TensorProduct.rid ℂ _).toLinearMap ∘ₗ
    (Coalgebra.counit (R := ℂ)).lTensor _ ∘ₗ
    oppProj n j

private theorem parabolicProj_tmul (n j : ℕ)
    (uPos : UniversalEnvelopingAlgebra ℂ (parabolicUpperNil n j))
    (uLevi : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j))
    (uNeg : UniversalEnvelopingAlgebra ℂ (parabolicLowerNil n j)) :
    parabolicProj n j
        (ueaMap (parabolicUpperNil n j).incl uPos *
          ueaMap (parabolicLevi n j).incl uLevi *
          ueaMap (parabolicLowerNil n j).incl uNeg) =
      (Coalgebra.counit (R := ℂ) uPos * Coalgebra.counit (R := ℂ) uNeg) • uLevi := by
  rw [parabolicProj, LinearMap.comp_apply, LinearMap.comp_apply, oppProj_tmul]
  simp [mul_smul]

/-- `parabolicProj n j` restricts to the identity on the embedded Levi enveloping algebra. -/
theorem parabolicProj_map_incl (n j : ℕ)
    (uLevi : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) :
    parabolicProj n j
        (TauCeti.UniversalEnvelopingAlgebra.map ℂ (parabolicLevi n j).incl uLevi) = uLevi := by
  simpa using parabolicProj_tmul n j 1 uLevi 1

private theorem oppProj_ι_mul_of_mem_upperNil {n j : ℕ} {X : GlMat n}
    (hX : X ∈ parabolicUpperNil n j) (w : GlUEA n) :
    oppProj n j (UniversalEnvelopingAlgebra.ι ℂ X * w) = 0 := by
  have hι : UniversalEnvelopingAlgebra.ι ℂ X =
      ueaMap (parabolicUpperNil n j).incl
        (UniversalEnvelopingAlgebra.ι ℂ (⟨X, hX⟩ : parabolicUpperNil n j)) := by
    rw [ueaMap, TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl]
  have hlin : oppProj n j ∘ₗ LinearMap.mulLeft ℂ (UniversalEnvelopingAlgebra.ι ℂ X) = 0 := by
    have hcomp :
        (oppProj n j ∘ₗ LinearMap.mulLeft ℂ (UniversalEnvelopingAlgebra.ι ℂ X)) ∘ₗ
          (parabolicMulEquiv n j).toLinearMap = 0 := by
      refine TensorProduct.ext_threefold' fun uPos uLevi uNeg ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, parabolicMulEquiv_tmul,
        LinearMap.mulLeft_apply, LinearMap.zero_apply]
      rw [← mul_assoc, ← mul_assoc, hι, ← map_mul, oppProj_tmul]
      simp
    refine LinearMap.ext fun u ↦ ?_
    obtain ⟨t, rfl⟩ := (parabolicMulEquiv n j).surjective u
    exact LinearMap.congr_fun hcomp t
  simpa using LinearMap.congr_fun hlin w

private theorem single_mem_parabolicUpperNil {n j : ℕ} {a b : Fin n}
    (ha : a.1 < j) (hb : j ≤ b.1) :
    Matrix.single a b (1 : ℂ) ∈ parabolicUpperNil n j := by
  intro p q hpq
  by_cases hp : a = p
  · subst hp
    by_cases hq : b = q
    · subst hq
      exact absurd ⟨ha, hb⟩ hpq
    · simp [hq]
  · simp [hp]

private theorem oppProj_eq_zero_of_mem_parabolicRightIdeal {n j : ℕ} {v : GlUEA n}
    (hv : v ∈ parabolicRightIdeal n j) :
    oppProj n j v = 0 := by
  obtain ⟨u, rfl⟩ := hv
  rw [map_sum]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [Finset.mem_filter] at ha
  rw [map_sum]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  rw [Finset.mem_filter] at hb
  exact oppProj_ι_mul_of_mem_upperNil (single_mem_parabolicUpperNil ha.2 hb.2) (u a b)

/-- `parabolicProj n j` vanishes identically on `parabolicRightIdeal n j`. -/
theorem parabolicProj_eq_zero_of_mem_parabolicRightIdeal {n j : ℕ}
    {v : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hv : v ∈ parabolicRightIdeal n j) :
    parabolicProj n j v = 0 := by
  rw [parabolicProj, LinearMap.comp_apply, LinearMap.comp_apply,
    oppProj_eq_zero_of_mem_parabolicRightIdeal hv, map_zero, map_zero]

private noncomputable def oppEmbed (n j : ℕ) :
    UniversalEnvelopingAlgebra ℂ (parabolicLevi n j) ⊗[ℂ]
      UniversalEnvelopingAlgebra ℂ (parabolicLowerNil n j) →ₗ[ℂ]
    GlUEA n :=
  TensorProduct.lift
    { toFun := fun uLevi ↦
        LinearMap.mulLeft ℂ (ueaMap (parabolicLevi n j).incl uLevi) ∘ₗ
          (ueaMap (parabolicLowerNil n j).incl).toLinearMap
      map_add' := fun a b ↦ by
        ext x
        simp [add_mul]
      map_smul' := fun c a ↦ by
        ext x
        simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.coe_toLinearMap,
          LinearMap.mulLeft_apply, map_smul, smul_mul_assoc, LinearMap.smul_apply,
          RingHom.id_apply] }

private theorem oppProj_oppEmbed (n j : ℕ)
    (t : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j) ⊗[ℂ]
      UniversalEnvelopingAlgebra ℂ (parabolicLowerNil n j)) :
    oppProj n j (oppEmbed n j t) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul uLevi uNeg =>
      change oppProj n j
        (ueaMap (parabolicLevi n j).incl uLevi *
          ueaMap (parabolicLowerNil n j).incl uNeg) = uLevi ⊗ₜ uNeg
      simpa using oppProj_tmul n j 1 uLevi uNeg
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem sub_oppEmbed_oppProj_mem_parabolicRightIdeal (n j : ℕ) (w : GlUEA n) :
    w - oppEmbed n j (oppProj n j w) ∈ parabolicRightIdeal n j := by
  have hPos : ∀ (uPos : UniversalEnvelopingAlgebra ℂ (parabolicUpperNil n j)) (v : GlUEA n),
      (ueaMap (parabolicUpperNil n j).incl uPos -
          algebraMap ℂ (GlUEA n) (Coalgebra.counit (R := ℂ) uPos)) * v ∈
        parabolicRightIdeal n j := by
    intro uPos
    induction uPos using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | ι x =>
        intro v
        rw [ueaMap, TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl,
          TauCeti.UniversalEnvelopingAlgebra.counit_ι, map_zero, sub_zero]
        exact ι_mul_mem_parabolicRightIdeal x.2 v
    | algebraMap c =>
        intro v
        rw [AlgHom.commutes, ← Bialgebra.counitAlgHom_apply, AlgHom.commutes,
          Algebra.algebraMap_self, RingHom.id_apply, sub_self, zero_mul]
        exact (parabolicRightIdeal n j).zero_mem
    | add a b ha hb =>
        intro v
        have hsplit :
            (ueaMap (parabolicUpperNil n j).incl (a + b) -
                algebraMap ℂ (GlUEA n) (Coalgebra.counit (R := ℂ) (a + b))) * v =
              (ueaMap (parabolicUpperNil n j).incl a -
                  algebraMap ℂ (GlUEA n) (Coalgebra.counit (R := ℂ) a)) * v +
                (ueaMap (parabolicUpperNil n j).incl b -
                  algebraMap ℂ (GlUEA n) (Coalgebra.counit (R := ℂ) b)) * v := by
          simp only [map_add]
          noncomm_ring
        rw [hsplit]
        exact (parabolicRightIdeal n j).add_mem (ha v) (hb v)
    | mul a b ha hb =>
        intro v
        have hsplit :
            (ueaMap (parabolicUpperNil n j).incl (a * b) -
                algebraMap ℂ (GlUEA n) (Coalgebra.counit (R := ℂ) (a * b))) * v =
              (ueaMap (parabolicUpperNil n j).incl a -
                  algebraMap ℂ (GlUEA n) (Coalgebra.counit (R := ℂ) a)) *
                (ueaMap (parabolicUpperNil n j).incl b * v) +
                Coalgebra.counit (R := ℂ) a •
                  ((ueaMap (parabolicUpperNil n j).incl b -
                    algebraMap ℂ (GlUEA n) (Coalgebra.counit (R := ℂ) b)) * v) := by
          rw [Bialgebra.counit_mul, map_mul, map_mul, Algebra.smul_def, sub_mul, sub_mul, sub_mul,
            mul_assoc, mul_assoc, mul_sub]
          abel
        rw [hsplit]
        exact (parabolicRightIdeal n j).add_mem
          (ha _) ((parabolicRightIdeal n j).smul_mem _ (hb v))
  obtain ⟨t, rfl⟩ := (parabolicMulEquiv n j).surjective w
  induction t using TensorProduct.inductionOn with
  | tmul uPos s =>
      induction s using TensorProduct.inductionOn with
      | tmul uLevi uNeg =>
          rw [parabolicMulEquiv_tmul, oppProj_tmul, map_smul]
          change ueaMap (parabolicUpperNil n j).incl uPos *
              ueaMap (parabolicLevi n j).incl uLevi *
              ueaMap (parabolicLowerNil n j).incl uNeg -
              Coalgebra.counit (R := ℂ) uPos •
                (ueaMap (parabolicLevi n j).incl uLevi *
                  ueaMap (parabolicLowerNil n j).incl uNeg) ∈
            parabolicRightIdeal n j
          have heq :
              ueaMap (parabolicUpperNil n j).incl uPos *
                  ueaMap (parabolicLevi n j).incl uLevi *
                  ueaMap (parabolicLowerNil n j).incl uNeg -
                Coalgebra.counit (R := ℂ) uPos •
                  (ueaMap (parabolicLevi n j).incl uLevi *
                    ueaMap (parabolicLowerNil n j).incl uNeg) =
              (ueaMap (parabolicUpperNil n j).incl uPos -
                  algebraMap ℂ (GlUEA n) (Coalgebra.counit (R := ℂ) uPos)) *
                (ueaMap (parabolicLevi n j).incl uLevi *
                  ueaMap (parabolicLowerNil n j).incl uNeg) := by
            rw [Algebra.smul_def, sub_mul, mul_assoc]
          rw [heq]
          exact hPos uPos _
      | add x y hx hy =>
          rw [TensorProduct.tmul_add, map_add, map_add, map_add, add_sub_add_comm]
          exact (parabolicRightIdeal n j).add_mem hx hy
  | add x y hx hy =>
      rw [map_add, map_add, map_add, add_sub_add_comm]
      exact (parabolicRightIdeal n j).add_mem hx hy

private noncomputable def leviCenterMat (n j : ℕ) : GlMat n :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a.1 < j), Matrix.single a a (1 : ℂ)

private theorem leviCenterMat_mem_diagonalCartan (n j : ℕ) :
    leviCenterMat n j ∈ TauCeti.diagonalCartan ℂ (Fin n) :=
  Submodule.sum_mem (TauCeti.diagonalCartan ℂ (Fin n)).toSubmodule
    fun a _ ↦ TauCeti.single_self_mem_diagonalCartan a 1

private theorem leviCenterMat_mem_levi (n j : ℕ) :
    leviCenterMat n j ∈ parabolicLevi n j := by
  intro a b hab
  have hne : a ≠ b := fun h ↦ hab (h ▸ Iff.rfl)
  exact TauCeti.mem_diagonalCartan_iff.mp (leviCenterMat_mem_diagonalCartan n j) a b hne

private theorem leviCenterMat_diag (n j : ℕ) (a : Fin n) :
    leviCenterMat n j a a = if a.1 < j then 1 else 0 := by
  simp [leviCenterMat, Matrix.sum_apply, Matrix.single_apply]

private theorem ι_leviCenterMat_eq (n j : ℕ) :
    UniversalEnvelopingAlgebra.ι ℂ (leviCenterMat n j) = parabolicLeviCenter n j := by
  rw [leviCenterMat, map_sum, parabolicLeviCenter_def]

private theorem lie_leviCenterMat_eq_self_of_mem_upperNil {n j : ℕ} {X : GlMat n}
    (hX : X ∈ parabolicUpperNil n j) :
    ⁅leviCenterMat n j, X⁆ = X := by
  ext a b
  rw [TauCeti.lie_apply_of_mem_diagonalCartan (leviCenterMat_mem_diagonalCartan n j),
    leviCenterMat_diag, leviCenterMat_diag]
  by_cases hab : a.1 < j ∧ j ≤ b.1
  · have hnb : ¬ (b.1 < j) := Nat.not_lt.mpr hab.2
    simp [hab.1, hnb]
  · rw [hX a b hab, mul_zero]

private theorem lie_leviCenterMat_eq_zero_of_mem_levi {n j : ℕ} {X : GlMat n}
    (hX : X ∈ parabolicLevi n j) :
    ⁅leviCenterMat n j, X⁆ = 0 := by
  ext a b
  rw [TauCeti.lie_apply_of_mem_diagonalCartan (leviCenterMat_mem_diagonalCartan n j),
    leviCenterMat_diag, leviCenterMat_diag, Matrix.zero_apply]
  by_cases hab : a.1 < j ↔ b.1 < j
  · by_cases ha : a.1 < j
    · simp [ha, hab.mp ha]
    · have hb : ¬ (b.1 < j) := fun h ↦ ha (hab.mpr h)
      simp [ha, hb]
  · rw [hX a b hab, mul_zero]

private theorem lie_leviCenterMat_eq_neg_of_mem_lowerNil {n j : ℕ} {X : GlMat n}
    (hX : X ∈ parabolicLowerNil n j) :
    ⁅leviCenterMat n j, X⁆ = -X := by
  ext a b
  rw [TauCeti.lie_apply_of_mem_diagonalCartan (leviCenterMat_mem_diagonalCartan n j),
    leviCenterMat_diag, leviCenterMat_diag, Matrix.neg_apply]
  by_cases hab : b.1 < j ∧ j ≤ a.1
  · have hna : ¬ (a.1 < j) := Nat.not_lt.mpr hab.2
    simp [hab.1, hna]
  · rw [hX a b hab, mul_zero, neg_zero]

/-- The central element of `U(parabolicLevi n j)` lifting `parabolicLeviCenter n j`. -/
noncomputable def parabolicLeviCenterInLevi (n j : ℕ) :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) :=
  ⟨UniversalEnvelopingAlgebra.ι ℂ ⟨leviCenterMat n j, leviCenterMat_mem_levi n j⟩, by
    refine (TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι ℂ
      (parabolicLevi n j)).mpr ?_
    intro X
    rw [← LieHom.map_lie]
    have h0 : ⁅(⟨leviCenterMat n j, leviCenterMat_mem_levi n j⟩ : parabolicLevi n j), X⁆ = 0 :=
      Subtype.ext (lie_leviCenterMat_eq_zero_of_mem_levi X.2)
    rw [h0, map_zero]⟩

/-- Mapping `parabolicLeviCenterInLevi n j` into `U(𝔤𝔩ₙ(ℂ))` recovers `parabolicLeviCenter n j`. -/
theorem map_incl_parabolicLeviCenterInLevi (n j : ℕ) :
    TauCeti.UniversalEnvelopingAlgebra.map ℂ (parabolicLevi n j).incl
        (parabolicLeviCenterInLevi n j : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) =
      parabolicLeviCenter n j := by
  change ueaMap (parabolicLevi n j).incl
    (UniversalEnvelopingAlgebra.ι ℂ ⟨leviCenterMat n j, leviCenterMat_mem_levi n j⟩) = _
  rw [ueaMap, TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl, ι_leviCenterMat_eq]

private noncomputable def adLeviCenter (n j : ℕ) : GlUEA n →ₗ[ℂ] GlUEA n where
  toFun w := parabolicLeviCenter n j * w - w * parabolicLeviCenter n j
  map_add' a b := by noncomm_ring
  map_smul' c a := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

private theorem adLeviCenter_mul (n j : ℕ) (a b : GlUEA n) :
    adLeviCenter n j (a * b) = adLeviCenter n j a * b + a * adLeviCenter n j b := by
  change parabolicLeviCenter n j * (a * b) - (a * b) * parabolicLeviCenter n j = _
  dsimp [adLeviCenter]
  noncomm_ring

private theorem adLeviCenter_mem_parabolicRightIdeal {n j : ℕ} {v : GlUEA n}
    (hv : v ∈ parabolicRightIdeal n j) :
    adLeviCenter n j v ∈ parabolicRightIdeal n j := by
  obtain ⟨u, rfl⟩ := hv
  rw [map_sum]
  refine Submodule.sum_mem _ fun a ha ↦ ?_
  rw [Finset.mem_filter] at ha
  rw [map_sum]
  refine Submodule.sum_mem _ fun b hb ↦ ?_
  rw [Finset.mem_filter] at hb
  have hmem := single_mem_parabolicUpperNil ha.2 hb.2
  rw [adLeviCenter_mul]
  have hcomm : adLeviCenter n j (UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b (1 : ℂ))) =
      UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b (1 : ℂ)) := by
    change parabolicLeviCenter n j * UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1) -
        UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b 1) * parabolicLeviCenter n j = _
    rw [← ι_leviCenterMat_eq, ← LieRing.of_associative_ring_bracket, ← LieHom.map_lie,
      lie_leviCenterMat_eq_self_of_mem_upperNil hmem]
  rw [hcomm, ← mul_add]
  exact ι_mul_mem_parabolicRightIdeal hmem _

/-- Left multiplication by `parabolicLeviCenter n j` preserves `parabolicRightIdeal n j`. -/
theorem parabolicLeviCenter_mul_mem_parabolicRightIdeal {n j : ℕ}
    {v : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hv : v ∈ parabolicRightIdeal n j) :
    parabolicLeviCenter n j * v ∈ parabolicRightIdeal n j := by
  have heq : parabolicLeviCenter n j * v = adLeviCenter n j v + v * parabolicLeviCenter n j :=
    (sub_add_cancel _ _).symm
  rw [heq]
  exact (parabolicRightIdeal n j).add_mem
    (adLeviCenter_mem_parabolicRightIdeal hv)
    (mul_mem_parabolicRightIdeal_right hv _)

private theorem adLeviCenter_map_levi_eq_zero (n j : ℕ)
    (uLevi : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) :
    adLeviCenter n j (ueaMap (parabolicLevi n j).incl uLevi) = 0 := by
  induction uLevi using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι x =>
      rw [ueaMap, TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl]
      change parabolicLeviCenter n j * UniversalEnvelopingAlgebra.ι ℂ x.1 -
          UniversalEnvelopingAlgebra.ι ℂ x.1 * parabolicLeviCenter n j = 0
      rw [← ι_leviCenterMat_eq, ← LieRing.of_associative_ring_bracket, ← LieHom.map_lie,
        lie_leviCenterMat_eq_zero_of_mem_levi x.2, map_zero]
  | algebraMap c =>
      change parabolicLeviCenter n j * _ - _ * parabolicLeviCenter n j = 0
      rw [AlgHom.commutes, Algebra.commutes, sub_self]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul a b ha hb => rw [map_mul, adLeviCenter_mul, ha, hb, zero_mul, mul_zero, add_zero]

private theorem adLeviCenter_map_lowerNil_pow {n j : ℕ}
    (x : parabolicLowerNil n j) (k : ℕ) :
    adLeviCenter n j
        ((ueaMap (parabolicLowerNil n j).incl
          (UniversalEnvelopingAlgebra.ι ℂ x)) ^ k) =
      (-(k : ℂ)) •
        (ueaMap (parabolicLowerNil n j).incl
          (UniversalEnvelopingAlgebra.ι ℂ x)) ^ k := by
  induction k with
  | zero => simp [adLeviCenter]
  | succ k ih =>
      rw [pow_succ, adLeviCenter_mul, ih]
      have h1 : adLeviCenter n j
          (ueaMap (parabolicLowerNil n j).incl
            (UniversalEnvelopingAlgebra.ι ℂ x)) =
          -ueaMap (parabolicLowerNil n j).incl
            (UniversalEnvelopingAlgebra.ι ℂ x) := by
        rw [ueaMap, TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl]
        change parabolicLeviCenter n j * UniversalEnvelopingAlgebra.ι ℂ x.1 -
            UniversalEnvelopingAlgebra.ι ℂ x.1 * parabolicLeviCenter n j = _
        rw [← ι_leviCenterMat_eq, ← LieRing.of_associative_ring_bracket, ← LieHom.map_lie,
          lie_leviCenterMat_eq_neg_of_mem_lowerNil x.2, map_neg]
      rw [h1, smul_mul_assoc, mul_neg, ← pow_succ, Nat.cast_succ, neg_add, add_smul, neg_one_smul]

private def expDeg {κ : Type*} (α : κ →₀ ℕ) : ℕ :=
  α.sum fun _ k ↦ k

private theorem expDeg_zero {κ : Type*} : expDeg (0 : κ →₀ ℕ) = 0 :=
  Finsupp.sum_zero_index

private theorem expDeg_single_add {κ : Type*} (i : κ) (k : ℕ) (β : κ →₀ ℕ) :
    expDeg (Finsupp.single i k + β) = k + expDeg β := by
  classical
  unfold expDeg
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]

private theorem expDeg_eq_zero_iff {κ : Type*} {α : κ →₀ ℕ} :
    expDeg α = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ expDeg_zero⟩
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra! hall
    exact hne (Finsupp.ext hall)
  have hle : α i ≤ expDeg α :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
  omega

private theorem sub_map_parabolicProj_mem_parabolicRightIdeal {n j : ℕ}
    (z : Subalgebra.center ℂ (GlUEA n)) :
    (z : GlUEA n) - ueaMap (parabolicLevi n j).incl
      (parabolicProj n j (z : GlUEA n)) ∈ parabolicRightIdeal n j := by
  classical
  have hdiff := sub_oppEmbed_oppProj_mem_parabolicRightIdeal n j (z : GlUEA n)
  suffices hopp : oppEmbed n j (oppProj n j (z : GlUEA n)) =
      ueaMap (parabolicLevi n j).incl (parabolicProj n j (z : GlUEA n)) by
    rwa [← hopp]
  let bNeg := Module.finBasis ℂ (parabolicLowerNil n j)
  let mb := TauCeti.UniversalEnvelopingAlgebra.basisMonomials ℂ (parabolicLowerNil n j) bNeg
  have had_mb : ∀ α : Fin (Module.finrank ℂ (parabolicLowerNil n j)) →₀ ℕ,
      adLeviCenter n j (ueaMap (parabolicLowerNil n j).incl (mb α)) =
        (-((expDeg α : ℕ) : ℂ)) • ueaMap (parabolicLowerNil n j).incl (mb α) := by
    intro α
    induction α using Finsupp.induction with
    | zero =>
        have hm0 : mb 0 = 1 := by simp [mb]
        rw [hm0, expDeg_zero, map_one, Nat.cast_zero, neg_zero, zero_smul]
        simp [adLeviCenter]
    | single_add i k β _ _ ih =>
        have hmul_mb : mb (Finsupp.single i k + β) =
            UniversalEnvelopingAlgebra.ι ℂ (bNeg i) ^ k * mb β := by
          rw [TauCeti.UniversalEnvelopingAlgebra.basisMonomials_apply,
            TauCeti.UniversalEnvelopingAlgebra.basisMonomials_apply,
            Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          exact congrArg (· * _)
            (Finsupp.prod_single_index
              (h := fun x m ↦ UniversalEnvelopingAlgebra.ι ℂ (bNeg x) ^ m) (pow_zero _))
        rw [hmul_mb, map_mul, adLeviCenter_mul, map_pow, adLeviCenter_map_lowerNil_pow, ih,
          smul_mul_assoc, mul_smul_comm, ← add_smul, expDeg_single_add, Nat.cast_add, neg_add]
  let gMap : UniversalEnvelopingAlgebra ℂ (parabolicLowerNil n j) →ₗ[ℂ]
      UniversalEnvelopingAlgebra ℂ (parabolicLowerNil n j) :=
    mb.constr ℂ fun α ↦ (-((expDeg α : ℕ) : ℂ)) • mb α
  let gInv : UniversalEnvelopingAlgebra ℂ (parabolicLowerNil n j) →ₗ[ℂ]
      UniversalEnvelopingAlgebra ℂ (parabolicLowerNil n j) :=
    mb.constr ℂ fun α ↦ if α = 0 then 0 else (-((expDeg α : ℕ) : ℂ))⁻¹ • mb α
  have hg_inv : gInv ∘ₗ gMap =
      LinearMap.id - Algebra.linearMap ℂ _ ∘ₗ Coalgebra.counit (R := ℂ) := by
    apply mb.ext
    intro α
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Algebra.linearMap_apply, gMap, gInv, Module.Basis.constr_basis, map_smul]
    by_cases hα : α = 0
    · subst hα
      have hm0 : mb 0 = 1 := by simp [mb]
      simp only [↓reduceIte, smul_zero, hm0, Bialgebra.counit_one, map_one, sub_self]
    · have hne : (-((expDeg α : ℕ) : ℂ)) ≠ 0 := by
        rw [neg_ne_zero, Nat.cast_ne_zero]
        exact fun h ↦ hα (expDeg_eq_zero_iff.mp h)
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
        by_contra! hall
        exact hα (Finsupp.ext hall)
      have hc0 : Coalgebra.counit (R := ℂ) (mb α) = 0 := by
        rw [← Bialgebra.counitAlgHom_apply,
          TauCeti.UniversalEnvelopingAlgebra.basisMonomials_apply, map_finsuppProd]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) ?_
        dsimp only
        rw [map_pow, Bialgebra.counitAlgHom_apply, TauCeti.UniversalEnvelopingAlgebra.counit_ι,
          zero_pow hi]
      simp only [hα, ↓reduceIte]
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul, hc0, map_zero, sub_zero]
  have had_opp : ∀ s,
      adLeviCenter n j (oppEmbed n j s) =
        oppEmbed n j ((TensorProduct.map LinearMap.id gMap) s) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul uLevi uNeg =>
        have hlin :
            (adLeviCenter n j ∘ₗ oppEmbed n j ∘ₗ TensorProduct.mk ℂ _ _ uLevi) =
              (oppEmbed n j ∘ₗ TensorProduct.mk ℂ _ _ uLevi ∘ₗ gMap) := by
          apply mb.ext
          intro α
          simp only [LinearMap.comp_apply, TensorProduct.mk_apply, gMap,
            Module.Basis.constr_basis, map_smul]
          change adLeviCenter n j
              (ueaMap (parabolicLevi n j).incl uLevi *
                ueaMap (parabolicLowerNil n j).incl (mb α)) =
            (-((expDeg α : ℕ) : ℂ)) •
              (ueaMap (parabolicLevi n j).incl uLevi *
                ueaMap (parabolicLowerNil n j).incl (mb α))
          rw [adLeviCenter_mul, adLeviCenter_map_levi_eq_zero, zero_mul, zero_add, had_mb,
            mul_smul_comm]
        exact LinearMap.congr_fun hlin uNeg
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have had_z : adLeviCenter n j (z : GlUEA n) = 0 := by
    change parabolicLeviCenter n j * (z : GlUEA n) - (z : GlUEA n) * parabolicLeviCenter n j = 0
    rw [(Subalgebra.mem_center_iff.mp z.2) (parabolicLeviCenter n j), sub_self]
  have hmem_ad : adLeviCenter n j (oppEmbed n j (oppProj n j (z : GlUEA n))) ∈
      parabolicRightIdeal n j := by
    have h := adLeviCenter_mem_parabolicRightIdeal hdiff
    rw [map_sub, had_z, zero_sub] at h
    simpa using (parabolicRightIdeal n j).neg_mem h
  have hopp_zero :
      (TensorProduct.map LinearMap.id gMap) (oppProj n j (z : GlUEA n)) = 0 := by
    rw [had_opp] at hmem_ad
    have hproj := oppProj_eq_zero_of_mem_parabolicRightIdeal hmem_ad
    rwa [oppProj_oppEmbed] at hproj
  have hinv_zero :
      (TensorProduct.map LinearMap.id (gInv ∘ₗ gMap)) (oppProj n j (z : GlUEA n)) = 0 := by
    have hcomp :
        TensorProduct.map
          (LinearMap.id : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j) →ₗ[ℂ] _)
          (gInv ∘ₗ gMap) =
        TensorProduct.map LinearMap.id gInv ∘ₗ TensorProduct.map LinearMap.id gMap := by
      rw [← TensorProduct.map_comp, LinearMap.id_comp]
    rw [hcomp, LinearMap.comp_apply, hopp_zero, map_zero]
  rw [hg_inv] at hinv_zero
  have ht_id : ∀ t : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j) ⊗[ℂ]
      UniversalEnvelopingAlgebra ℂ (parabolicLowerNil n j),
      (TensorProduct.map LinearMap.id
        (LinearMap.id - Algebra.linearMap ℂ _ ∘ₗ Coalgebra.counit (R := ℂ))) t =
      t - (TensorProduct.rid ℂ _ ((Coalgebra.counit (R := ℂ)).lTensor _ t)) ⊗ₜ 1 := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul uLevi uNeg =>
        simp [TensorProduct.tmul_sub, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    | add x y hx hy =>
        rw [map_add, hx, hy, map_add, map_add, TensorProduct.add_tmul, add_sub_add_comm]
  rw [ht_id, sub_eq_zero] at hinv_zero
  have hreconstruct : oppProj n j (z : GlUEA n) =
      parabolicProj n j (z : GlUEA n) ⊗ₜ 1 := hinv_zero
  rw [hreconstruct]
  change ueaMap (parabolicLevi n j).incl (parabolicProj n j (z : GlUEA n)) *
    ueaMap (parabolicLowerNil n j).incl 1 = _
  rw [map_one, mul_one]

private theorem lie_mem_upperNil_of_mem_levi_upperNil {n j : ℕ} {X Y : GlMat n}
    (hX : X ∈ parabolicLevi n j) (hY : Y ∈ parabolicUpperNil n j) :
    ⁅X, Y⁆ ∈ parabolicUpperNil n j := by
  intro a b hab
  rw [LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∑ c : Fin n, X a c * Y c b = 0 := by
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hac : a.1 < j ↔ c.1 < j
    · have hcb : ¬ (c.1 < j ∧ j ≤ b.1) := fun h ↦ hab ⟨hac.mpr h.1, h.2⟩
      rw [hY c b hcb, mul_zero]
    · rw [hX a c hac, zero_mul]
  have h2 : ∑ c : Fin n, Y a c * X c b = 0 := by
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hcb : c.1 < j ↔ b.1 < j
    · have hac : ¬ (a.1 < j ∧ j ≤ c.1) := by
        rintro ⟨ha, hc⟩
        apply hab
        refine ⟨ha, ?_⟩
        by_contra hb
        exact Nat.not_lt.mpr hc (hcb.mpr (Nat.lt_of_not_ge hb))
      rw [hY a c hac, zero_mul]
    · rw [hX c b hcb, mul_zero]
  rw [h1, h2, sub_zero]

private theorem lie_ι_mem_parabolicRightIdeal {n j : ℕ} {X : GlMat n}
    (hX : X ∈ parabolicLevi n j) {v : GlUEA n} (hv : v ∈ parabolicRightIdeal n j) :
    ⁅UniversalEnvelopingAlgebra.ι ℂ X, v⁆ ∈ parabolicRightIdeal n j := by
  obtain ⟨u, rfl⟩ := hv
  rw [lie_sum]
  refine Submodule.sum_mem _ fun a ha ↦ ?_
  rw [Finset.mem_filter] at ha
  rw [lie_sum]
  refine Submodule.sum_mem _ fun b hb ↦ ?_
  rw [Finset.mem_filter] at hb
  have hmem := single_mem_parabolicUpperNil ha.2 hb.2
  have hleib :
      ⁅UniversalEnvelopingAlgebra.ι ℂ X,
          UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b (1 : ℂ)) * u a b⁆ =
        UniversalEnvelopingAlgebra.ι ℂ ⁅X, Matrix.single a b (1 : ℂ)⁆ * u a b +
          UniversalEnvelopingAlgebra.ι ℂ (Matrix.single a b (1 : ℂ)) *
            ⁅UniversalEnvelopingAlgebra.ι ℂ X, u a b⁆ := by
    rw [LieHom.map_lie]
    simp only [LieRing.of_associative_ring_bracket]
    noncomm_ring
  rw [hleib]
  exact (parabolicRightIdeal n j).add_mem
    (ι_mul_mem_parabolicRightIdeal (lie_mem_upperNil_of_mem_levi_upperNil hX hmem) _)
    (ι_mul_mem_parabolicRightIdeal hmem _)

private theorem parabolicProj_mem_center (n j : ℕ) (z : Subalgebra.center ℂ (GlUEA n)) :
    parabolicProj n j (z : GlUEA n) ∈
      Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) := by
  refine (TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι ℂ
    (parabolicLevi n j)).mpr ?_
  intro X
  have hcomm : ⁅UniversalEnvelopingAlgebra.ι ℂ (X : GlMat n), (z : GlUEA n)⁆ = 0 := by
    rw [← lie_skew,
      (TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι ℂ (GlMat n)).mp z.2 X.1,
      neg_zero]
  have hmap :
      ueaMap (parabolicLevi n j).incl
        ⁅UniversalEnvelopingAlgebra.ι ℂ X, parabolicProj n j (z : GlUEA n)⁆ =
      -⁅UniversalEnvelopingAlgebra.ι ℂ (X : GlMat n),
        (z : GlUEA n) - ueaMap (parabolicLevi n j).incl
          (parabolicProj n j (z : GlUEA n))⁆ := by
    rw [lie_sub, hcomm, zero_sub, neg_neg]
    simp only [LieRing.of_associative_ring_bracket, ueaMap, map_sub, map_mul,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl]
  have hmem : ueaMap (parabolicLevi n j).incl
      ⁅UniversalEnvelopingAlgebra.ι ℂ X, parabolicProj n j (z : GlUEA n)⁆ ∈
      parabolicRightIdeal n j := by
    rw [hmap]
    exact (parabolicRightIdeal n j).neg_mem
      (lie_ι_mem_parabolicRightIdeal X.2 (sub_map_parabolicProj_mem_parabolicRightIdeal z))
  rw [← lie_skew, neg_eq_zero, ← parabolicProj_map_incl n j ⁅UniversalEnvelopingAlgebra.ι ℂ X, _⁆]
  exact parabolicProj_eq_zero_of_mem_parabolicRightIdeal hmem

/-- **Parabolic Harish-Chandra Projection.** Restriction of `parabolicProj n j` to the center of
`U(𝔤𝔩ₙ(ℂ))` defines a `ℂ`-algebra homomorphism into the center of `U(parabolicLevi n j)`. -/
noncomputable def parabolicHCProj (n j : ℕ) :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) →ₐ[ℂ]
      Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) where
  toFun z := ⟨parabolicProj n j (z : GlUEA n), parabolicProj_mem_center n j z⟩
  map_one' := Subtype.ext <| by
    simpa using parabolicProj_map_incl n j 1
  map_mul' z₁ z₂ := Subtype.ext <| by
    set p₁ := parabolicProj n j (z₁ : GlUEA n)
    set p₂ := parabolicProj n j (z₂ : GlUEA n)
    have hr₁ := sub_map_parabolicProj_mem_parabolicRightIdeal (n := n) (j := j) z₁
    have hr₂ := sub_map_parabolicProj_mem_parabolicRightIdeal (n := n) (j := j) z₂
    have hp₁_cent := parabolicProj_mem_center n j z₁
    have hmul_id :
        ((z₁ * z₂ : Subalgebra.center ℂ (GlUEA n)) : GlUEA n) -
          ueaMap (parabolicLevi n j).incl (p₁ * p₂) =
        ((z₁ : GlUEA n) - ueaMap (parabolicLevi n j).incl p₁) *
          (z₂ : GlUEA n) +
        ((z₂ : GlUEA n) - ueaMap (parabolicLevi n j).incl p₂) *
          ueaMap (parabolicLevi n j).incl p₁ := by
      have hz₂_comm : ueaMap (parabolicLevi n j).incl p₁ * (z₂ : GlUEA n) =
          (z₂ : GlUEA n) * ueaMap (parabolicLevi n j).incl p₁ :=
        Subalgebra.mem_center_iff.mp z₂.2 _
      have hp₁_comm : p₂ * p₁ = p₁ * p₂ := Subalgebra.mem_center_iff.mp hp₁_cent p₂
      rw [Subalgebra.coe_mul, ← hp₁_comm, map_mul]
      calc
        (z₁ : GlUEA n) * (z₂ : GlUEA n) -
            ueaMap (parabolicLevi n j).incl p₂ * ueaMap (parabolicLevi n j).incl p₁ =
          ((z₁ : GlUEA n) - ueaMap (parabolicLevi n j).incl p₁) * (z₂ : GlUEA n) +
            ueaMap (parabolicLevi n j).incl p₁ * (z₂ : GlUEA n) -
            ueaMap (parabolicLevi n j).incl p₂ * ueaMap (parabolicLevi n j).incl p₁ := by
          noncomm_ring
        _ = _ := by
          rw [hz₂_comm]
          noncomm_ring
    have hmem : ((z₁ * z₂ : Subalgebra.center ℂ (GlUEA n)) : GlUEA n) -
        ueaMap (parabolicLevi n j).incl (p₁ * p₂) ∈
        parabolicRightIdeal n j := by
      rw [hmul_id]
      exact (parabolicRightIdeal n j).add_mem
        (mul_mem_parabolicRightIdeal_right hr₁ _)
        (mul_mem_parabolicRightIdeal_right hr₂ _)
    have hproj := parabolicProj_eq_zero_of_mem_parabolicRightIdeal hmem
    rw [map_sub, parabolicProj_map_incl, sub_eq_zero] at hproj
    exact hproj
  map_zero' := Subtype.ext (by simp)
  map_add' z₁ z₂ := Subtype.ext (by simp)
  commutes' c := Subtype.ext <| by
    change parabolicProj n j (algebraMap ℂ (GlUEA n) c) =
      algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, ← map_one (ueaMap (parabolicLevi n j).incl),
      parabolicProj_map_incl, ← Algebra.algebraMap_eq_smul_one]

/-- Coercion of `parabolicHCProj n j z` to `U(parabolicLevi n j)` is `parabolicProj n j z`. -/
@[simp]
theorem coe_parabolicHCProj (n j : ℕ)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ))) :
    ((parabolicHCProj n j z :
      Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (parabolicLevi n j))) :
        UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) =
      parabolicProj n j (z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) :=
  (rfl)

/-- Every central element `z` of `U(𝔤𝔩ₙ(ℂ))` is congruent to `parabolicHCProj n j z` modulo
`parabolicRightIdeal n j`. -/
theorem sub_map_parabolicHCProj_mem_parabolicRightIdeal (n j : ℕ)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ))) :
    (z : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) -
      TauCeti.UniversalEnvelopingAlgebra.map ℂ (parabolicLevi n j).incl
        (parabolicHCProj n j z : UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) ∈
      parabolicRightIdeal n j :=
  sub_map_parabolicProj_mem_parabolicRightIdeal z

/-- Evaluating any polynomial over `Z(U(𝔤𝔩ₙ(ℂ)))` at `parabolicLeviCenter n j` is congruent modulo
`parabolicRightIdeal n j` to mapping its `parabolicHCProj n j` image evaluated at
`parabolicLeviCenterInLevi n j`. -/
theorem eval_parabolicLeviCenter_sub_map_parabolicHCProj_mem (n j : ℕ)
    (p : Polynomial (Subalgebra.center ℂ
      (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)))) :
    Polynomial.eval (parabolicLeviCenter n j)
        (p.map (Subalgebra.center ℂ
          (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ))).val.toRingHom) -
      TauCeti.UniversalEnvelopingAlgebra.map ℂ (parabolicLevi n j).incl
        ((Polynomial.eval (parabolicLeviCenterInLevi n j)
          (p.map (parabolicHCProj n j).toRingHom) :
          Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (parabolicLevi n j))) :
            UniversalEnvelopingAlgebra ℂ (parabolicLevi n j)) ∈
      parabolicRightIdeal n j := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
      rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.map_add, Polynomial.eval_add,
        Subalgebra.coe_add, map_add, add_sub_add_comm]
      exact (parabolicRightIdeal n j).add_mem hp₁ hp₂
  | monomial m c =>
      rw [Polynomial.map_monomial, Polynomial.map_monomial,
        Polynomial.eval_monomial, Polynomial.eval_monomial,
        Subalgebra.coe_mul, Subalgebra.coe_pow,
        map_mul, map_pow, map_incl_parabolicLeviCenterInLevi]
      have hpow_mem : ∀ k : ℕ, ∀ v ∈ parabolicRightIdeal n j,
          (parabolicLeviCenter n j) ^ k * v ∈ parabolicRightIdeal n j := by
        intro k
        induction k with
        | zero =>
            intro v hv
            rwa [pow_zero, one_mul]
        | succ k ih =>
            intro v hv
            rw [pow_succ', mul_assoc]
            exact parabolicLeviCenter_mul_mem_parabolicRightIdeal (ih v hv)
      have hcomm1 : (c : GlUEA n) * (parabolicLeviCenter n j) ^ m =
          (parabolicLeviCenter n j) ^ m * (c : GlUEA n) :=
        (Subalgebra.mem_center_iff.mp c.2 _).symm
      have hcomm2 :
          TauCeti.UniversalEnvelopingAlgebra.map ℂ (parabolicLevi n j).incl
              (parabolicHCProj n j c : _) *
            (parabolicLeviCenter n j) ^ m =
          (parabolicLeviCenter n j) ^ m *
            TauCeti.UniversalEnvelopingAlgebra.map ℂ (parabolicLevi n j).incl
              (parabolicHCProj n j c : _) := by
        rw [← map_incl_parabolicLeviCenterInLevi, ← map_pow, ← map_mul,
          (Subalgebra.mem_center_iff.mp (parabolicHCProj n j c).2 _).symm, map_mul, map_pow,
          map_incl_parabolicLeviCenterInLevi]
      change (c : GlUEA n) * parabolicLeviCenter n j ^ m -
          TauCeti.UniversalEnvelopingAlgebra.map ℂ (parabolicLevi n j).incl
              (parabolicHCProj n j c : _) *
            parabolicLeviCenter n j ^ m ∈
        parabolicRightIdeal n j
      rw [hcomm1, hcomm2, ← mul_sub]
      exact hpow_mem m _ (sub_map_parabolicHCProj_mem_parabolicRightIdeal n j c)

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.ParabolicCapelli

end PaperLib
