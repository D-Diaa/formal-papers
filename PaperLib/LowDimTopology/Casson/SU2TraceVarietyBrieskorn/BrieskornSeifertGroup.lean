/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.Seifert.SeifertGroup
public import Mathlib.GroupTheory.Abelianization.Defs

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Brieskorn Seifert Group Presentations and Integer Homology 3-Spheres

This module develops the orientable genus-`0`, three-singular-fiber Seifert group presentation of
Brieskorn homology 3-spheres `Σ(p, q, r)` under standard Lean axioms.

## Main definitions

- `PaperLib.LowDimTopology.Casson.BrieskornGen`,
  `PaperLib.LowDimTopology.Casson.BrieskornRelIdx`,
  `PaperLib.LowDimTopology.Casson.brieskornRelWord`: generators `x 0, x 1, x 2, h` and defining
  relators `⁅x j, h⁆ = 1`, `x j ^ aⱼ * h ^ qⱼ = 1`, `x 0 * x 1 * x 2 = h ^ b`.
- `PaperLib.LowDimTopology.Casson.brieskornGroup`: the fundamental group of `Σ(p, q, r)` realized
  as a `PresentedGroup`, with generators `brieskornGenX`, `brieskornGenH` and universal property
  `brieskornLift`.
- `PaperLib.LowDimTopology.Casson.brieskornGroupEquivOrientableSeifertGroup`: explicit `MulEquiv`
  identifying `brieskornGroup p q r b q₁ q₂ q₃` with
  `TauCeti.OrientableSeifertGroup 0 3 b Fin.elim0 Fin.elim0 ![p, q, r] ![q₁, q₂, q₃]`.
- `PaperLib.LowDimTopology.Casson.BrieskornSeifertNormalized`: Seifert normalization relation
  `b p q r + q₁ q r + q₂ p r + q₃ p q = -1`.

## Main results

- `PaperLib.LowDimTopology.Casson.brieskorn_h_mem_center`: centrality of the regular fiber `h`.
- `PaperLib.LowDimTopology.Casson.brieskorn_exists_seifertNormalized`: existence of normalized
  Seifert invariants for pairwise coprime `p, q, r ≥ 2`.
- `PaperLib.LowDimTopology.Casson.brieskornSphere_pqr_isIntegerHomSph`: triviality of first
  integral homology `Subsingleton (Group.Abelianization (brieskornGroup p q r b q₁ q₂ q₃))`,
  specialized to `Σ(2, 3, 5)`, `Σ(2, 3, 7)`, `Σ(2, 3, 6k - 1)`, and `Σ(2, 3, 6k + 1)`.

## References

- N. Saveliev (1999), *Lectures on the Topology of 3-Manifolds: An Introduction to the Casson
  Invariant*, Ch. 11–16, Walter de Gruyter, Berlin. DOI: `10.1515/9783110806359`.
- R. Fintushel and R. J. Stern (1990), *Instanton homology of Seifert fibred homology three
  spheres*, Proc. London Math. Soc. (3) 61, 109–137. DOI: `10.1112/plms/s3-61.1.109`.
- P. Orlik (1972), *Seifert Manifolds*, Lecture Notes in Mathematics 291, Springer-Verlag.
- W. D. Neumann and F. Raymond (1978), *Seifert manifolds, plumbing, μ-invariant and orientation
  reversing maps*, Lecture Notes in Mathematics 664, 163–196. DOI: `10.1007/bfb0061699`.
-/

public section

namespace PaperLib.LowDimTopology.Casson

open scoped Matrix commutatorElement

/-! ## Section 1: Brieskorn Homology 3-Spheres -/

/-- Generators `x 0, x 1, x 2` (exceptional meridians) and `h` (regular fiber) of the orientable
genus-`0` Seifert presentation of a Brieskorn manifold `Σ(p, q, r)`. -/
inductive BrieskornGen : Type
  /-- Meridian loop `x j` around the `j`-th exceptional fiber (`j : Fin 3`). -/
  | x (j : Fin 3) : BrieskornGen
  /-- Regular Seifert fiber generator `h`. -/
  | h : BrieskornGen
  deriving DecidableEq

/-- Relator index type for the Brieskorn Seifert group presentation. -/
inductive BrieskornRelIdx : Type
  /-- Commutation relation `⁅x j, h⁆ = 1`. -/
  | commX (j : Fin 3) : BrieskornRelIdx
  /-- Exceptional fiber relation `x j ^ aⱼ * h ^ qⱼ = 1`. -/
  | seifert (j : Fin 3) : BrieskornRelIdx
  /-- Base orbifold sphere relation `x 0 * x 1 * x 2 * (h ^ b)⁻¹ = 1`. -/
  | surface : BrieskornRelIdx
  deriving DecidableEq

/-- Explicit relator words of the orientable Seifert presentation of `Σ(p, q, r)`. -/
def brieskornRelWord (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) :
    BrieskornRelIdx → FreeGroup BrieskornGen
  | .commX j => ⁅FreeGroup.of (BrieskornGen.x j), FreeGroup.of BrieskornGen.h⁆
  | .seifert j => FreeGroup.of (.x j) ^ (![p, q, r] j) * FreeGroup.of .h ^ (![q₁, q₂, q₃] j)
  | .surface =>
      FreeGroup.of (.x 0) * FreeGroup.of (.x 1) * FreeGroup.of (.x 2) * (FreeGroup.of .h ^ b)⁻¹

/-- The fundamental group of the Brieskorn manifold `Σ(p, q, r)` realized as a `PresentedGroup`
with the canonical orientable genus-`0`, three-singular-fiber Seifert presentation. -/
abbrev brieskornGroup (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) : Type :=
  PresentedGroup (Set.range (brieskornRelWord p q r b q₁ q₂ q₃))

/-- Exceptional meridian generator `x j` of `brieskornGroup`. -/
def brieskornGenX {p q r : ℕ} {b q₁ q₂ q₃ : ℤ} (j : Fin 3) :
    brieskornGroup p q r b q₁ q₂ q₃ :=
  PresentedGroup.of (.x j)

/-- Regular fiber generator `h` of `brieskornGroup`. -/
def brieskornGenH {p q r : ℕ} {b q₁ q₂ q₃ : ℤ} :
    brieskornGroup p q r b q₁ q₂ q₃ :=
  PresentedGroup.of .h

/-- Definitional formula for `brieskornGenX`. -/
theorem brieskornGenX_def {p q r : ℕ} {b q₁ q₂ q₃ : ℤ} (j : Fin 3) :
    (brieskornGenX j : brieskornGroup p q r b q₁ q₂ q₃) = PresentedGroup.of (.x j) := by rfl

/-- Definitional formula for `brieskornGenH`. -/
theorem brieskornGenH_def {p q r : ℕ} {b q₁ q₂ q₃ : ℤ} :
    (brieskornGenH : brieskornGroup p q r b q₁ q₂ q₃) = PresentedGroup.of .h := by rfl

/-- Defining commutation relation `⁅x j, h⁆ = 1` in `brieskornGroup`. -/
theorem brieskorn_comm_x_h {p q r : ℕ} {b q₁ q₂ q₃ : ℤ} (j : Fin 3) :
    ⁅(brieskornGenX j : brieskornGroup p q r b q₁ q₂ q₃),
      (brieskornGenH : brieskornGroup p q r b q₁ q₂ q₃)⁆ = 1 := by
  simp only [brieskornGenX_def, brieskornGenH_def, PresentedGroup.of, commutatorElement_def,
    ← _root_.map_inv, ← _root_.map_mul]
  exact PresentedGroup.one_of_mem ⟨.commX j, rfl⟩

/-- Defining exceptional fiber relation `x j ^ aⱼ * h ^ qⱼ = 1` in `brieskornGroup`. -/
theorem brieskorn_seifert_rel {p q r : ℕ} {b q₁ q₂ q₃ : ℤ} (j : Fin 3) :
    (brieskornGenX j : brieskornGroup p q r b q₁ q₂ q₃) ^ (![p, q, r] j) *
      brieskornGenH ^ (![q₁, q₂, q₃] j) = 1 := by
  simp only [brieskornGenX_def, brieskornGenH_def, PresentedGroup.of,
    ← _root_.map_pow, ← _root_.map_zpow, ← _root_.map_mul]
  exact PresentedGroup.one_of_mem ⟨.seifert j, rfl⟩

/-- Defining base orbifold relation `x 0 * x 1 * x 2 = h ^ b` in `brieskornGroup`. -/
theorem brieskorn_surface_rel {p q r : ℕ} {b q₁ q₂ q₃ : ℤ} :
    (brieskornGenX 0 : brieskornGroup p q r b q₁ q₂ q₃) *
      brieskornGenX 1 * brieskornGenX 2 = brieskornGenH ^ b := by
  refine eq_of_mul_inv_eq_one ?_
  simp only [brieskornGenX_def, brieskornGenH_def, PresentedGroup.of,
    ← _root_.map_zpow, ← _root_.map_inv, ← _root_.map_mul]
  exact PresentedGroup.one_of_mem ⟨.surface, rfl⟩

/-- Universal property of `brieskornGroup p q r b q₁ q₂ q₃`. -/
def brieskornLift {G : Type*} [Group G] {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    (fx : Fin 3 → G) (fh : G)
    (hx_comm : ∀ j, ⁅fx j, fh⁆ = 1)
    (hx_rel : ∀ j, fx j ^ (![p, q, r] j) * fh ^ (![q₁, q₂, q₃] j) = 1)
    (hsurf : fx 0 * fx 1 * fx 2 = fh ^ b) :
    brieskornGroup p q r b q₁ q₂ q₃ →* G :=
  PresentedGroup.toGroup (f := fun g ↦ match g with | .x j => fx j | .h => fh) <| by
    rintro _ ⟨idx, rfl⟩
    cases idx with
    | commX j => simpa [brieskornRelWord, commutatorElement_def] using hx_comm j
    | seifert j => simp [brieskornRelWord, hx_rel j]
    | surface => simpa [brieskornRelWord] using mul_inv_eq_one.mpr hsurf

/-- Evaluation of `brieskornLift` on `brieskornGenX j`. -/
@[simp]
theorem brieskornLift_x {G : Type*} [Group G] {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    (fx : Fin 3 → G) (fh : G) (hx_comm hx_rel hsurf) (j : Fin 3) :
    brieskornLift (p := p) (q := q) (r := r) (b := b) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃)
      fx fh hx_comm hx_rel hsurf (brieskornGenX j) = fx j := by
  exact PresentedGroup.toGroup.of _

/-- Evaluation of `brieskornLift` on `brieskornGenH`. -/
@[simp]
theorem brieskornLift_h {G : Type*} [Group G] {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    (fx : Fin 3 → G) (fh : G) (hx_comm hx_rel hsurf) :
    brieskornLift (p := p) (q := q) (r := r) (b := b) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃)
      fx fh hx_comm hx_rel hsurf brieskornGenH = fh := by
  exact PresentedGroup.toGroup.of _

/-- Extensionality for homomorphisms out of `brieskornGroup`. -/
theorem brieskorn_hom_ext {G : Type*} [Group G] {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    {φ ψ : brieskornGroup p q r b q₁ q₂ q₃ →* G}
    (hx : ∀ j, φ (brieskornGenX j) = ψ (brieskornGenX j))
    (hh : φ brieskornGenH = ψ brieskornGenH) : φ = ψ :=
  PresentedGroup.ext fun g ↦ match g with | .x j => hx j | .h => hh

/-- The regular fiber `h` is central in `brieskornGroup`. -/
theorem brieskorn_h_mem_center {p q r : ℕ} {b q₁ q₂ q₃ : ℤ} :
    (brieskornGenH : brieskornGroup p q r b q₁ q₂ q₃) ∈
      Subgroup.center (brieskornGroup p q r b q₁ q₂ q₃) := by
  rw [Subgroup.mem_center_iff]
  intro g
  let mk : FreeGroup BrieskornGen →* brieskornGroup p q r b q₁ q₂ q₃ := PresentedGroup.mk _
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective g
  change mk w * (brieskornGenH : brieskornGroup p q r b q₁ q₂ q₃) = brieskornGenH * mk w
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp
  · intro gen
    cases gen with
    | x j =>
      have hcomm := brieskorn_comm_x_h (p := p) (q := q) (r := r) (b := b)
        (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) j
      exact commutatorElement_eq_one_iff_mul_comm.mp hcomm
    | h => rfl
  · intro gen ih
    rw [map_inv]
    calc
      (mk (FreeGroup.of gen))⁻¹ * (brieskornGenH : brieskornGroup p q r b q₁ q₂ q₃)
          = (mk (FreeGroup.of gen))⁻¹ * (brieskornGenH * mk (FreeGroup.of gen)) *
              (mk (FreeGroup.of gen))⁻¹ := by group
      _ = (mk (FreeGroup.of gen))⁻¹ * (mk (FreeGroup.of gen) * brieskornGenH) *
            (mk (FreeGroup.of gen))⁻¹ := by rw [ih]
      _ = (brieskornGenH : brieskornGroup p q r b q₁ q₂ q₃) * (mk (FreeGroup.of gen))⁻¹ := by
          group
  · intro w₁ w₂ ih₁ ih₂
    rw [map_mul, mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]

/-- Canonical group isomorphism identifying `brieskornGroup p q r b q₁ q₂ q₃` with the
genus-`0`, three-singular-fiber orientable Seifert group
`TauCeti.OrientableSeifertGroup 0 3 b Fin.elim0 Fin.elim0 ![p, q, r] ![q₁, q₂, q₃]`. -/
def brieskornGroupEquivOrientableSeifertGroup (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) :
    brieskornGroup p q r b q₁ q₂ q₃ ≃*
      TauCeti.OrientableSeifertGroup 0 3 b Fin.elim0 Fin.elim0 ![p, q, r] ![q₁, q₂, q₃] :=
  let toHom :
      brieskornGroup p q r b q₁ q₂ q₃ →*
        TauCeti.OrientableSeifertGroup 0 3 b Fin.elim0 Fin.elim0 ![p, q, r] ![q₁, q₂, q₃] :=
    brieskornLift
      (fun j ↦ TauCeti.OrientableSeifertGroup.x j)
      TauCeti.OrientableSeifertGroup.h
      (fun j ↦ TauCeti.OrientableSeifertGroup.comm_x_h j)
      (fun j ↦ TauCeti.OrientableSeifertGroup.seifert_rel j)
      (by
        have hs := TauCeti.OrientableSeifertGroup.surface_rel
          (g := 0) (r := 3) (b := b) (ε := Fin.elim0) (δ := Fin.elim0)
          (α := ![p, q, r]) (β := ![q₁, q₂, q₃])
        simpa [List.ofFn_succ, mul_assoc] using hs)
  let invHom :
      TauCeti.OrientableSeifertGroup 0 3 b Fin.elim0 Fin.elim0 ![p, q, r] ![q₁, q₂, q₃] →*
        brieskornGroup p q r b q₁ q₂ q₃ :=
    TauCeti.OrientableSeifertGroup.lift Fin.elim0 Fin.elim0
      (fun j ↦ brieskornGenX j) brieskornGenH
      (fun i ↦ Fin.elim0 i)
      (fun i ↦ Fin.elim0 i)
      (fun j ↦ brieskorn_comm_x_h j)
      (fun j ↦ brieskorn_seifert_rel j)
      (by
        simpa [List.ofFn_succ, mul_assoc] using
          (brieskorn_surface_rel (p := p) (q := q) (r := r) (b := b)
            (q₁ := q₁) (q₂ := q₂) (q₃ := q₃)))
  { toFun := toHom
    invFun := invHom
    left_inv := fun g ↦ by
      change (invHom.comp toHom) g = (MonoidHom.id _) g
      congr 1
      apply brieskorn_hom_ext
      · intro j; simp [toHom, invHom]
      · simp [toHom, invHom]
    right_inv := fun g ↦ by
      change (toHom.comp invHom) g = (MonoidHom.id _) g
      congr 1
      apply TauCeti.OrientableSeifertGroup.hom_ext
      · intro i; exact Fin.elim0 i
      · intro i; exact Fin.elim0 i
      · intro j; simp [toHom, invHom]
      · simp [toHom, invHom]
    map_mul' := toHom.map_mul }

/-- Forward evaluation of `brieskornGroupEquivOrientableSeifertGroup` on `brieskornGenX j`. -/
@[simp]
theorem brieskornGroupEquivOrientableSeifertGroup_x (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) (j : Fin 3) :
    brieskornGroupEquivOrientableSeifertGroup p q r b q₁ q₂ q₃ (brieskornGenX j) =
      TauCeti.OrientableSeifertGroup.x j := by
  dsimp [brieskornGroupEquivOrientableSeifertGroup]
  exact brieskornLift_x _ _ _ _ _ j

/-- Forward evaluation of `brieskornGroupEquivOrientableSeifertGroup` on `brieskornGenH`. -/
@[simp]
theorem brieskornGroupEquivOrientableSeifertGroup_h (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) :
    brieskornGroupEquivOrientableSeifertGroup p q r b q₁ q₂ q₃ brieskornGenH =
      TauCeti.OrientableSeifertGroup.h := by
  dsimp [brieskornGroupEquivOrientableSeifertGroup]
  exact brieskornLift_h _ _ _ _ _

/-- Inverse evaluation of `brieskornGroupEquivOrientableSeifertGroup` on
`TauCeti.OrientableSeifertGroup.x j`. -/
@[simp]
theorem brieskornGroupEquivOrientableSeifertGroup_symm_x (p q r : ℕ) (b q₁ q₂ q₃ : ℤ)
    (j : Fin 3) :
    (brieskornGroupEquivOrientableSeifertGroup p q r b q₁ q₂ q₃).symm
        (TauCeti.OrientableSeifertGroup.x j) =
      brieskornGenX j := by
  dsimp [brieskornGroupEquivOrientableSeifertGroup]
  exact TauCeti.OrientableSeifertGroup.lift_x _ _ _ _ _ _ _ _ _ j

/-- Inverse evaluation of `brieskornGroupEquivOrientableSeifertGroup` on
`TauCeti.OrientableSeifertGroup.h`. -/
@[simp]
theorem brieskornGroupEquivOrientableSeifertGroup_symm_h (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) :
    (brieskornGroupEquivOrientableSeifertGroup p q r b q₁ q₂ q₃).symm
        TauCeti.OrientableSeifertGroup.h =
      brieskornGenH := by
  dsimp [brieskornGroupEquivOrientableSeifertGroup]
  exact TauCeti.OrientableSeifertGroup.lift_h _ _ _ _ _ _ _ _ _

/-- Normalization condition `b p q r + q₁ q r + q₂ p r + q₃ p q = -1` for the Seifert invariants
of a Brieskorn integer homology 3-sphere `Σ(p, q, r)`. -/
def BrieskornSeifertNormalized (p q r : ℕ) (b q₁ q₂ q₃ : ℤ) : Prop :=
  b * (p * q * r : ℤ) + q₁ * (q * r : ℤ) + q₂ * (p * r : ℤ) + q₃ * (p * q : ℤ) = -1

/-- Unfolding lemma for `BrieskornSeifertNormalized`. -/
@[simp]
theorem brieskornSeifertNormalized_iff {p q r : ℕ} {b q₁ q₂ q₃ : ℤ} :
    BrieskornSeifertNormalized p q r b q₁ q₂ q₃ ↔
      b * (p * q * r : ℤ) + q₁ * (q * r : ℤ) + q₂ * (p * r : ℤ) + q₃ * (p * q : ℤ) = -1 := by
  rfl

private lemma isCoprime_int_of_nat_coprime {m n : ℕ} (h : m.Coprime n) :
    IsCoprime (m : ℤ) (n : ℤ) := by
  refine ⟨Nat.gcdA m n, Nat.gcdB m n, ?_⟩
  have hbez := Nat.gcd_eq_gcd_ab m n
  rw [h.gcd_eq_one] at hbez
  push_cast at hbez
  linarith

private lemma exists_mod_neg_one_pos_lt {a m : ℕ} (ha : 2 ≤ a) (hcop : a.Coprime m) :
    ∃ q : ℤ, 0 < q ∧ q < a ∧ (a : ℤ) ∣ q * (m : ℤ) + 1 := by
  have ha0 : 0 < (a : ℤ) := by omega
  have hbez := Nat.gcd_eq_gcd_ab a m
  rw [hcop.gcd_eq_one] at hbez
  let q₀ : ℤ := (-Nat.gcdB a m) % (a : ℤ)
  have hq₀_nonneg : 0 ≤ q₀ := Int.emod_nonneg _ (ne_of_gt ha0)
  have hq₀_lt : q₀ < a := Int.emod_lt_of_pos _ ha0
  have hdvd : (a : ℤ) ∣ q₀ * (m : ℤ) + 1 := by
    have hmod : q₀ ≡ -Nat.gcdB a m [ZMOD (a : ℤ)] := Int.mod_modEq _ _
    have hmul : q₀ * (m : ℤ) + 1 ≡ (-Nat.gcdB a m) * (m : ℤ) + 1 [ZMOD (a : ℤ)] :=
      (hmod.mul_right (m : ℤ)).add_right 1
    have hval : (-Nat.gcdB a m) * (m : ℤ) + 1 = (a : ℤ) * Nat.gcdA a m := by
      push_cast at hbez; linarith
    rw [hval] at hmul
    have h0 : (a : ℤ) * Nat.gcdA a m ≡ 0 [ZMOD (a : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]; exact dvd_mul_right _ _
    exact Int.modEq_zero_iff_dvd.mp (hmul.trans h0)
  have hq₀_pos : 0 < q₀ := by
    by_contra hle
    have hzero : q₀ = 0 := by omega
    rw [hzero, zero_mul, zero_add] at hdvd
    have ha_le : (a : ℤ) ≤ 1 := Int.le_of_dvd (by decide) hdvd
    omega
  exact ⟨q₀, hq₀_pos, hq₀_lt, hdvd⟩

/-- Every triple of pairwise coprime integers `p, q, r ≥ 2` admits normalized Seifert invariants
`(b, q₁, q₂, q₃)` with `0 < q₁ < p`, `0 < q₂ < q`, `0 < q₃ < r`, and
`b p q r + q₁ q r + q₂ p r + q₃ p q = -1`. -/
theorem brieskorn_exists_seifertNormalized {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    ∃ b q₁ q₂ q₃ : ℤ,
      0 < q₁ ∧ q₁ < p ∧ 0 < q₂ ∧ q₂ < q ∧ 0 < q₃ ∧ q₃ < r ∧
        BrieskornSeifertNormalized p q r b q₁ q₂ q₃ := by
  obtain ⟨q₁, hq₁_pos, hq₁_lt, h1⟩ := exists_mod_neg_one_pos_lt hp (hpq.mul_right hpr)
  obtain ⟨q₂, hq₂_pos, hq₂_lt, h2⟩ := exists_mod_neg_one_pos_lt hq (hpq.symm.mul_right hqr)
  obtain ⟨q₃, hq₃_pos, hq₃_lt, h3⟩ := exists_mod_neg_one_pos_lt hr (hpr.symm.mul_right hqr.symm)
  set S : ℤ := q₁ * (q * r : ℤ) + q₂ * (p * r : ℤ) + q₃ * (p * q : ℤ) + 1
  have hpS : (p : ℤ) ∣ S := by
    have : S = (q₁ * (q * r : ℤ) + 1) + (p : ℤ) * (q₂ * r + q₃ * q) := by ring
    rw [this]
    refine dvd_add ?_ (dvd_mul_right _ _)
    simpa [Nat.cast_mul, mul_assoc] using h1
  have hqS : (q : ℤ) ∣ S := by
    have : S = (q₂ * (p * r : ℤ) + 1) + (q : ℤ) * (q₁ * r + q₃ * p) := by ring
    rw [this]
    refine dvd_add ?_ (dvd_mul_right _ _)
    simpa [Nat.cast_mul, mul_assoc] using h2
  have hrS : (r : ℤ) ∣ S := by
    have : S = (q₃ * (p * q : ℤ) + 1) + (r : ℤ) * (q₁ * q + q₂ * p) := by ring
    rw [this]
    refine dvd_add ?_ (dvd_mul_right _ _)
    simpa [Nat.cast_mul, mul_assoc] using h3
  have hpqS : ((p : ℤ) * (q : ℤ)) ∣ S :=
    (isCoprime_int_of_nat_coprime hpq).mul_dvd hpS hqS
  have hpqrS : ((p : ℤ) * (q : ℤ) * (r : ℤ)) ∣ S := by
    have hcop_pqr : IsCoprime ((p : ℤ) * (q : ℤ)) (r : ℤ) := by
      rw [← Nat.cast_mul]
      exact isCoprime_int_of_nat_coprime (hpr.mul_left hqr)
    exact hcop_pqr.mul_dvd hpqS hrS
  rcases hpqrS with ⟨c, hc⟩
  refine ⟨-c, q₁, q₂, q₃, hq₁_pos, hq₁_lt, hq₂_pos, hq₂_lt, hq₃_pos, hq₃_lt, ?_⟩
  rw [brieskornSeifertNormalized_iff]
  have hS : S = (p : ℤ) * (q : ℤ) * (r : ℤ) * c := hc
  dsimp only [S] at hS
  linarith

private lemma abelianization_eq_one_of_coprime_pows {A : Type*} [CommGroup A] {x : A}
    {m n : ℕ} (hcop : m.Coprime n) (hm : x ^ m = 1) (hn : x ^ n = 1) : x = 1 := by
  have hbez := Nat.gcd_eq_gcd_ab m n
  rw [hcop.gcd_eq_one] at hbez
  push_cast at hbez
  have hmz : x ^ (m : ℤ) = 1 := by simpa [zpow_natCast] using hm
  have hnz : x ^ (n : ℤ) = 1 := by simpa [zpow_natCast] using hn
  calc
    x = x ^ (1 : ℤ) := (zpow_one x).symm
    _ = x ^ ((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n) := by
      rw [← hbez]
    _ = (x ^ (m : ℤ)) ^ Nat.gcdA m n * (x ^ (n : ℤ)) ^ Nat.gcdB m n := by
      rw [zpow_add, zpow_mul, zpow_mul]
    _ = 1 := by rw [hmz, hnz, one_zpow, one_zpow, mul_one]

/-- Every Brieskorn manifold `Σ(p, q, r)` with pairwise coprime `p, q, r` and normalized Seifert
invariants has trivial first integral homology `H₁(Σ(p, q, r); ℤ) = 0`, expressed as
`Subsingleton (Group.Abelianization (brieskornGroup p q r b q₁ q₂ q₃))`. -/
theorem brieskornSphere_pqr_isIntegerHomSph {p q r : ℕ} {b q₁ q₂ q₃ : ℤ}
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (hnorm : BrieskornSeifertNormalized p q r b q₁ q₂ q₃) :
    Subsingleton (Group.Abelianization (brieskornGroup p q r b q₁ q₂ q₃)) := by
  let ab : brieskornGroup p q r b q₁ q₂ q₃ →*
      Group.Abelianization (brieskornGroup p q r b q₁ q₂ q₃) :=
    Group.Abelianization.of
  let X₀ := ab (brieskornGenX 0)
  let X₁ := ab (brieskornGenX 1)
  let X₂ := ab (brieskornGenX 2)
  let H := ab brieskornGenH
  have hrel0 : X₀ ^ p * H ^ q₁ = 1 := by
    have h0 := congrArg ab (brieskorn_seifert_rel (p := p) (q := q) (r := r)
      (b := b) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) 0)
    simpa [X₀, H, map_mul, map_pow, map_zpow, map_one] using h0
  have hrel1 : X₁ ^ q * H ^ q₂ = 1 := by
    have h1 := congrArg ab (brieskorn_seifert_rel (p := p) (q := q) (r := r)
      (b := b) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) 1)
    simpa [X₁, H, map_mul, map_pow, map_zpow, map_one] using h1
  have hrel2 : X₂ ^ r * H ^ q₃ = 1 := by
    have h2 := congrArg ab (brieskorn_seifert_rel (p := p) (q := q) (r := r)
      (b := b) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) 2)
    simpa [X₂, H, map_mul, map_pow, map_zpow, map_one] using h2
  have hsurf : X₀ * X₁ * X₂ = H ^ b := by
    have hs := congrArg ab (brieskorn_surface_rel (p := p) (q := q) (r := r)
      (b := b) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃))
    simpa [X₀, X₁, X₂, H, map_mul, map_zpow] using hs
  have hX0_p : X₀ ^ (p : ℤ) = H ^ (-q₁) := by
    rw [zpow_natCast, zpow_neg]; exact eq_inv_of_mul_eq_one_left hrel0
  have hX1_q : X₁ ^ (q : ℤ) = H ^ (-q₂) := by
    rw [zpow_natCast, zpow_neg]; exact eq_inv_of_mul_eq_one_left hrel1
  have hX2_r : X₂ ^ (r : ℤ) = H ^ (-q₃) := by
    rw [zpow_natCast, zpow_neg]; exact eq_inv_of_mul_eq_one_left hrel2
  have hH_pow : H ^ (b * (p * q * r : ℤ) + q₁ * (q * r : ℤ) +
      q₂ * (p * r : ℤ) + q₃ * (p * q : ℤ)) = 1 := by
    have hpqr := congrArg (fun g ↦ g ^ (p * q * r : ℤ)) hsurf
    simp only [mul_zpow] at hpqr
    have h0' : X₀ ^ (p * q * r : ℤ) = H ^ (-(q₁ * (q * r : ℤ))) := by
      have : (p * q * r : ℤ) = (p : ℤ) * (q * r : ℤ) := by ring
      rw [this, zpow_mul, hX0_p, ← zpow_mul]; congr 1; ring
    have h1' : X₁ ^ (p * q * r : ℤ) = H ^ (-(q₂ * (p * r : ℤ))) := by
      have : (p * q * r : ℤ) = (q : ℤ) * (p * r : ℤ) := by ring
      rw [this, zpow_mul, hX1_q, ← zpow_mul]; congr 1; ring
    have h2' : X₂ ^ (p * q * r : ℤ) = H ^ (-(q₃ * (p * q : ℤ))) := by
      have : (p * q * r : ℤ) = (r : ℤ) * (p * q : ℤ) := by ring
      rw [this, zpow_mul, hX2_r, ← zpow_mul]; congr 1; ring
    rw [h0', h1', h2', ← zpow_mul] at hpqr
    have hcomb : H ^ (b * (p * q * r : ℤ)) *
        (H ^ (-(q₁ * (q * r : ℤ))) * H ^ (-(q₂ * (p * r : ℤ))) *
          H ^ (-(q₃ * (p * q : ℤ))))⁻¹ = 1 := by
      rw [hpqr, mul_inv_cancel]
    have hsimp : H ^ (b * (p * q * r : ℤ)) *
        (H ^ (-(q₁ * (q * r : ℤ))) * H ^ (-(q₂ * (p * r : ℤ))) *
          H ^ (-(q₃ * (p * q : ℤ))))⁻¹ =
        H ^ (b * (p * q * r : ℤ) + q₁ * (q * r : ℤ) + q₂ * (p * r : ℤ) +
          q₃ * (p * q : ℤ)) := by
      simp only [← zpow_neg, ← zpow_add]
      congr 1; ring
    rw [← hsimp]
    exact hcomb
  rw [brieskornSeifertNormalized_iff] at hnorm
  rw [hnorm, zpow_neg_one, inv_eq_one] at hH_pow
  have hX0p : X₀ ^ p = 1 := by simpa [hH_pow] using hrel0
  have hX1q : X₁ ^ q = 1 := by simpa [hH_pow] using hrel1
  have hX2r : X₂ ^ r = 1 := by simpa [hH_pow] using hrel2
  have hsurf1 : X₀ * X₁ * X₂ = 1 := by simpa [hH_pow] using hsurf
  have hX0qr : X₀ ^ (q * r) = 1 := by
    have h := congrArg (fun g ↦ g ^ (q * r)) hsurf1
    simp only [mul_pow, one_pow] at h
    have h1 : X₁ ^ (q * r) = 1 := by rw [pow_mul, hX1q, one_pow]
    have h2 : X₂ ^ (q * r) = 1 := by rw [mul_comm, pow_mul, hX2r, one_pow]
    simpa [h1, h2] using h
  have hX1pr : X₁ ^ (p * r) = 1 := by
    have h := congrArg (fun g ↦ g ^ (p * r)) hsurf1
    simp only [mul_pow, one_pow] at h
    have h0 : X₀ ^ (p * r) = 1 := by rw [pow_mul, hX0p, one_pow]
    have h2 : X₂ ^ (p * r) = 1 := by rw [mul_comm, pow_mul, hX2r, one_pow]
    simpa [h0, h2] using h
  have hX2pq : X₂ ^ (p * q) = 1 := by
    have h := congrArg (fun g ↦ g ^ (p * q)) hsurf1
    simp only [mul_pow, one_pow] at h
    have h0 : X₀ ^ (p * q) = 1 := by rw [pow_mul, hX0p, one_pow]
    have h1 : X₁ ^ (p * q) = 1 := by rw [mul_comm, pow_mul, hX1q, one_pow]
    simpa [h0, h1] using h
  have hX0_eq : X₀ = 1 := abelianization_eq_one_of_coprime_pows (hpq.mul_right hpr) hX0p hX0qr
  have hX1_eq : X₁ = 1 := abelianization_eq_one_of_coprime_pows (hpq.symm.mul_right hqr) hX1q hX1pr
  have hX2_eq : X₂ = 1 :=
    abelianization_eq_one_of_coprime_pows (hpr.symm.mul_right hqr.symm) hX2r hX2pq
  have hab_eq_one : ab = 1 := by
    apply brieskorn_hom_ext
    · intro j; fin_cases j <;> assumption
    · exact hH_pow
  refine subsingleton_iff.mpr fun u v ↦ ?_
  have htriv : ∀ z : Group.Abelianization (brieskornGroup p q r b q₁ q₂ q₃), z = 1 := by
    intro z
    have hlift : Group.Abelianization.lift ab =
        MonoidHom.id (Group.Abelianization (brieskornGroup p q r b q₁ q₂ q₃)) :=
      Group.Abelianization.lift_of
    have h1 : Group.Abelianization.lift ab z = z := by rw [hlift]; rfl
    rw [← h1, hab_eq_one]
    have hzero : Group.Abelianization.lift
        (1 : brieskornGroup p q r b q₁ q₂ q₃ →*
          Group.Abelianization (brieskornGroup p q r b q₁ q₂ q₃)) = 1 := by
      apply Group.Abelianization.hom_ext
      ext _
      simp [Group.Abelianization.lift_apply_of]
    rw [hzero]
    rfl
  rw [htriv u, htriv v]

/-- Normalized Seifert invariants `(-2, 1, 2, 4)` for the Poincaré homology sphere `Σ(2, 3, 5)`. -/
theorem brieskorn_poincare235_normalized :
    BrieskornSeifertNormalized 2 3 5 (-2) 1 2 4 := by
  rw [brieskornSeifertNormalized_iff]; norm_num

/-- Normalized Seifert invariants `(-1, 1, 1, 1)` for `Σ(2, 3, 7)`. -/
theorem brieskorn_237_normalized :
    BrieskornSeifertNormalized 2 3 7 (-1) 1 1 1 := by
  rw [brieskornSeifertNormalized_iff]; norm_num

/-- Normalized Seifert invariants `(-2, 1, 2, 5k - 1)` for `Σ(2, 3, 6k - 1)` (`k ≥ 1`). -/
theorem brieskorn_23_sixSubOne_normalized {k : ℕ} (hk : 1 ≤ k) :
    BrieskornSeifertNormalized 2 3 (6 * k - 1) (-2) 1 2 (5 * (k : ℤ) - 1) := by
  rw [brieskornSeifertNormalized_iff]
  have hcast : ((6 * k - 1 : ℕ) : ℤ) = 6 * (k : ℤ) - 1 := by omega
  rw [hcast]; ring

/-- Normalized Seifert invariants `(-1, 1, 1, k)` for the family `Σ(2, 3, 6k + 1)`. -/
theorem brieskorn_23_sixAddOne_normalized (k : ℕ) :
    BrieskornSeifertNormalized 2 3 (6 * k + 1) (-1) 1 1 (k : ℤ) := by
  rw [brieskornSeifertNormalized_iff]; push_cast; ring

/-- Witness: the Poincaré homology sphere `Σ(2, 3, 5)` is an integer homology 3-sphere. -/
theorem brieskornSphere_235_isIntegerHomSph :
    Subsingleton (Group.Abelianization (brieskornGroup 2 3 5 (-2) 1 2 4)) :=
  brieskornSphere_pqr_isIntegerHomSph (by decide) (by decide) (by decide)
    brieskorn_poincare235_normalized

/-- Witness: `Σ(2, 3, 7)` is an integer homology 3-sphere. -/
theorem brieskornSphere_237_isIntegerHomSph :
    Subsingleton (Group.Abelianization (brieskornGroup 2 3 7 (-1) 1 1 1)) :=
  brieskornSphere_pqr_isIntegerHomSph (by decide) (by decide) (by decide)
    brieskorn_237_normalized

/-- Witness: every `Σ(2, 3, 6k - 1)` (`k ≥ 1`) is an integer homology 3-sphere. -/
theorem brieskornSphere_23_sixSubOne_isIntegerHomSph {k : ℕ} (hk : 1 ≤ k) :
    Subsingleton
      (Group.Abelianization (brieskornGroup 2 3 (6 * k - 1) (-2) 1 2 (5 * (k : ℤ) - 1))) := by
  have h2 : Nat.Coprime 2 (6 * k - 1) := by
    rw [Nat.coprime_two_left]; exact ⟨3 * k - 1, by omega⟩
  have h3 : Nat.Coprime 3 (6 * k - 1) := by
    have : Nat.gcd (6 * k - 1) 3 = 1 := by
      have hmod : (6 * k - 1) % 3 = 2 := by omega
      rw [Nat.gcd_comm, Nat.gcd_rec, hmod]; decide
    exact Nat.coprime_comm.mp this
  exact brieskornSphere_pqr_isIntegerHomSph (by decide) h2 h3
    (brieskorn_23_sixSubOne_normalized hk)

/-- Witness: every `Σ(2, 3, 6k + 1)` is an integer homology 3-sphere. -/
theorem brieskornSphere_23_sixAddOne_isIntegerHomSph (k : ℕ) :
    Subsingleton (Group.Abelianization (brieskornGroup 2 3 (6 * k + 1) (-1) 1 1 (k : ℤ))) := by
  have h2 : Nat.Coprime 2 (6 * k + 1) := by
    rw [Nat.coprime_two_left]; exact ⟨3 * k, by omega⟩
  have h3 : Nat.Coprime 3 (6 * k + 1) := by
    have : Nat.gcd (6 * k + 1) 3 = 1 := by
      have hmod : (6 * k + 1) % 3 = 1 := by omega
      rw [Nat.gcd_comm, Nat.gcd_rec, hmod]; decide
    exact Nat.coprime_comm.mp this
  exact brieskornSphere_pqr_isIntegerHomSph (by decide) h2 h3
    (brieskorn_23_sixAddOne_normalized k)

end PaperLib.LowDimTopology.Casson
