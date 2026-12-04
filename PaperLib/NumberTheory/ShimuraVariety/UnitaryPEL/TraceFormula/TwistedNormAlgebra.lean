/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Cyclic Twisted Conjugacy, Shintani Norm Fibers, and Unitary Involutions

This module develops the canonical group-theoretic foundations of cyclic twisted conjugacy and the
algebraic Shintani norm map, together with its specializations to cyclic shifts, split-place
unitary involutions, and conjugate-transpose unitary involutions:

1. **Abstract cyclic twisted conjugacy and Shintani norm fibers**: for any group `G` and
   finite-order automorphism `θ` (`θ ^ r = 1`), defines `twistedConj`, `TwistedConjClasses`,
   `twistedCentralizer`, `twistedFixed`, and `cyclicNorm θ r g = g · θ(g) · … · θ^{r - 1}(g)`.
   Establishes the twisted orbit-stabilizer identity, descent `cyclicNormMap` to `ConjClasses G`,
   the canonical fiber decomposition `cyclicNormFiberEquiv`, the weighted Shintani mass formula
   `sum_inv_card_twistedCentralizer_fiber`, and the `H¹` cocycle-coboundary injectivity criterion
   via `innerTwistedAut`.
2. **Concrete cyclic and unitary specializations**: proves exact Shintani norm bijections and
   twisted-centralizer isomorphisms for the cyclic shift `cyclicShiftAut` on `Fin r → G` and the
   split-place unitary involution `splitUnitaryAut` on `GL n R × GL n R`. Constructs the
   conjugate-transpose involution `conjInvTransposeAut` on `GL n R`, identifies its fixed subgroup
   with `{g | gᴴ · g = 1}`, proves twisted-conjugacy invariance of `Matrix.charpoly` on cyclic
   norms, and establishes rank-1 complex Hermitian sharpness (`1` and `-1` share norm `1` yet are
   not twisted-conjugate).

## Main definitions

* `PaperLib.ArithmeticGeometry.TwistedOrbital.twistedConj`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.twistedConjSetoid`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.TwistedConjClasses`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.twistedCentralizer`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.twistedFixed`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.twistedOrbitEquiv`.
* `PaperLib.ArithmeticGeometry.TwistedOrbital.cyclicNorm`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.cyclicNormMap`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.fiberTwistedConjSetoid`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.cyclicNormFiberEquiv`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.innerTwistedAut`.
* `PaperLib.ArithmeticGeometry.TwistedOrbital.cyclicShiftAut`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.cyclicShiftProd`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.cyclicShiftNormEquiv`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.twistedCentralizerCyclicShiftEquiv`.
* `PaperLib.ArithmeticGeometry.TwistedOrbital.splitUnitaryAut`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.splitUnitaryFixedEquiv`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.splitNormFst`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.splitUnitaryNormEquiv`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.twistedCentralizerSplitUnitaryEquiv`,
  `PaperLib.ArithmeticGeometry.TwistedOrbital.conjInvTransposeAut`.

## Main results

* `TwistedOrbital.card_twistedOrbit_mul_card_twistedCentralizer`,
  `TwistedOrbital.cyclicNorm_twistedConj`,
  `TwistedOrbital.twistedCentralizer_le_centralizer_cyclicNorm`,
  `TwistedOrbital.sum_inv_card_twistedCentralizer_fiber`,
  `TwistedOrbital.cyclicNorm_innerTwistedAut_eq_one`,
  `TwistedOrbital.twistedConj_iff_exists_coboundary`,
  `TwistedOrbital.cyclicNormMap_injective_on_fiber_of_trivial_cocycle`.
* `TwistedOrbital.mem_twistedFixed_conjInvTransposeAut_iff`,
  `TwistedOrbital.charpoly_cyclicNorm_twistedConj`,
  `TwistedOrbital.exists_not_twistedConj_same_conjInvTransposeNorm_complex`.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan **28** (1976), no. 2, 396–414, DOI: 10.2969/jmsj/02820396.
* R. E. Kottwitz, *Shimura varieties and twisted orbital integrals*, Math. Ann. **269** (1984),
  no. 3, 287–300, DOI: 10.1007/BF01450694.
* J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies **120**, Princeton University Press, 1989,
  DOI: 10.1515/9781400882403.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque **257**,
  Société Mathématique de France, Paris, 1999.
-/

public section

noncomputable section

namespace PaperLib.ArithmeticGeometry.TwistedOrbital

open PaperLib

/-! ## Section 1: Abstract cyclic twisted conjugacy, centralizers, and Shintani norm fibers -/

section AbstractTwistedNorm

variable {G : Type*} [Group G]

private lemma commute_of_conj_eq {a b : G} (h : a * b * a⁻¹ = b) : Commute a b := by
  rw [Commute, SemiconjBy]
  calc a * b = (a * b * a⁻¹) * a := by group
    _ = b * a := by rw [h]

/-- The `θ`-twisted conjugation action `h · g · θ(h)⁻¹` of `h` on `g`. -/
def twistedConj (θ : MulAut G) (h g : G) : G :=
  h * g * (θ h)⁻¹

@[simp]
lemma twistedConj_one (θ : MulAut G) (g : G) : twistedConj θ 1 g = g := by
  simp [twistedConj]

lemma twistedConj_mul (θ : MulAut G) (h₁ h₂ g : G) :
    twistedConj θ (h₁ * h₂) g = twistedConj θ h₁ (twistedConj θ h₂ g) := by
  simp only [twistedConj, map_mul, mul_inv_rev]; group

lemma twistedConj_inv_left (θ : MulAut G) (h g : G) :
    twistedConj θ h⁻¹ (twistedConj θ h g) = g := by
  rw [← twistedConj_mul, inv_mul_cancel, twistedConj_one]

/-- The setoid of `θ`-twisted conjugacy on `G`. -/
def twistedConjSetoid (θ : MulAut G) : Setoid G where
  r g₁ g₂ := ∃ h : G, twistedConj θ h g₁ = g₂
  iseqv :=
    { refl := fun g ↦ ⟨1, twistedConj_one θ g⟩
      symm := fun ⟨h, hh⟩ ↦ ⟨h⁻¹, by rw [← hh, twistedConj_inv_left]⟩
      trans := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₂ * h₁, by rw [twistedConj_mul, hh₁, hh₂]⟩ }

/-- The quotient of `G` by `θ`-twisted conjugacy classes. -/
abbrev TwistedConjClasses (θ : MulAut G) : Type _ :=
  Quotient (twistedConjSetoid θ)

/-- The `θ`-twisted centralizer `{h ∈ G | h · g · θ(h)⁻¹ = g}` of `g`. -/
def twistedCentralizer (θ : MulAut G) (g : G) : Subgroup G where
  carrier := {h : G | twistedConj θ h g = g}
  mul_mem' {a b} ha hb := by change twistedConj θ (a * b) g = g; rw [twistedConj_mul, hb, ha]
  one_mem' := twistedConj_one θ g
  inv_mem' {a} ha := by
    change twistedConj θ a⁻¹ g = g
    conv_lhs => rw [← ha]
    exact twistedConj_inv_left θ a g

lemma mem_twistedCentralizer_iff (θ : MulAut G) (g h : G) :
    h ∈ twistedCentralizer θ g ↔ h * g = g * θ h :=
  mul_inv_eq_iff_eq_mul

/-- The fixed-point subgroup `G^θ = {h ∈ G | θ(h) = h}` realized as `twistedCentralizer θ 1`. -/
def twistedFixed (θ : MulAut G) : Subgroup G :=
  twistedCentralizer θ 1

lemma mem_twistedFixed_iff (θ : MulAut G) (h : G) :
    h ∈ twistedFixed θ ↔ θ h = h := by
  rw [twistedFixed, mem_twistedCentralizer_iff, mul_one, one_mul, eq_comm]

/-- Twisted centralizers of `θ`-twisted-conjugate elements are conjugate in `G`. -/
lemma twistedCentralizer_twistedConj (θ : MulAut G) (h g : G) :
    twistedCentralizer θ (twistedConj θ h g) =
      (twistedCentralizer θ g).map (MulAut.conj h).toMonoidHom := by
  ext x
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hx
    refine ⟨h⁻¹ * x * h, ?_, by group⟩
    have hx' : twistedConj θ x (twistedConj θ h g) = twistedConj θ h g := hx
    change twistedConj θ (h⁻¹ * x * h) g = g
    rw [twistedConj_mul, twistedConj_mul, hx', twistedConj_inv_left]
  · rintro ⟨y, hy, rfl⟩
    have hy' : twistedConj θ y g = g := hy
    change twistedConj θ (h * y * h⁻¹) (twistedConj θ h g) = twistedConj θ h g
    rw [twistedConj_mul, twistedConj_mul, twistedConj_inv_left, hy']

/-- Canonical twisted orbit-stabilizer bijection
`G ⧸ twistedCentralizer θ g ≃ {x // ∃ h, twistedConj θ h g = x}`. -/
def twistedOrbitEquiv (θ : MulAut G) (g : G) :
    G ⧸ twistedCentralizer θ g ≃ {x : G // ∃ h : G, twistedConj θ h g = x} :=
  Equiv.ofBijective
    (fun q ↦ Quotient.liftOn' q
      (fun h : G ↦ (⟨twistedConj θ h g, ⟨h, rfl⟩⟩ : {x : G // ∃ h : G, twistedConj θ h g = x}))
      fun h₁ h₂ hrel ↦ by
        have hmem : twistedConj θ (h₁⁻¹ * h₂) g = g :=
          (QuotientGroup.leftRel_apply (s := twistedCentralizer θ g)).mp hrel
        have h_eq : h₂ = h₁ * (h₁⁻¹ * h₂) := by group
        have hval : twistedConj θ h₁ g = twistedConj θ h₂ g := by
          rw [h_eq, twistedConj_mul, hmem]
        exact Subtype.ext hval)
    ⟨fun q₁ q₂ hEq ↦ Quotient.inductionOn₂' q₁ q₂ (fun h₁ h₂ hEq ↦ by
        have hval : twistedConj θ h₁ g = twistedConj θ h₂ g := congrArg Subtype.val hEq
        refine QuotientGroup.eq.mpr ?_
        change twistedConj θ (h₁⁻¹ * h₂) g = g
        rw [twistedConj_mul, ← hval, twistedConj_inv_left]) hEq,
      fun ⟨_, h, rfl⟩ ↦ ⟨QuotientGroup.mk h, rfl⟩⟩

/-- Exact twisted orbit-stabilizer cardinality formula via `Nat.card`. -/
theorem card_twistedOrbit_mul_card_twistedCentralizer (θ : MulAut G) (g : G) :
    Nat.card {x : G // ∃ h : G, twistedConj θ h g = x} * Nat.card (twistedCentralizer θ g) =
      Nat.card G := by
  rw [← Nat.card_congr (twistedOrbitEquiv θ g), mul_comm]
  exact Subgroup.card_mul_index (twistedCentralizer θ g)

/-- The cyclic Shintani norm map `N_{θ, r}(g) = g · θ(g) · … · θ^{r - 1}(g)`. -/
def cyclicNorm (θ : MulAut G) : ℕ → G → G
  | 0, _ => 1
  | r + 1, g => cyclicNorm θ r g * (θ ^ r) g

@[simp]
lemma cyclicNorm_zero (θ : MulAut G) (g : G) : cyclicNorm θ 0 g = 1 := by
  rw [cyclicNorm]

@[simp]
lemma cyclicNorm_one (θ : MulAut G) (g : G) : cyclicNorm θ 1 g = g := by
  simp [cyclicNorm]

lemma cyclicNorm_two (θ : MulAut G) (g : G) : cyclicNorm θ 2 g = g * θ g := by
  simp [cyclicNorm]

lemma cyclicNorm_succ_left (θ : MulAut G) (r : ℕ) (g : G) :
    cyclicNorm θ (r + 1) g = g * θ (cyclicNorm θ r g) := by
  induction r with
  | zero => simp [cyclicNorm]
  | succ k ih =>
    have hθ : (θ ^ (k + 1)) g = θ ((θ ^ k) g) := by rw [pow_succ']; rfl
    conv_lhs => rw [cyclicNorm, ih, mul_assoc, hθ, ← map_mul, ← cyclicNorm]

lemma cyclicNorm_twistedConj_step (θ : MulAut G) (r : ℕ) (h g : G) :
    cyclicNorm θ r (twistedConj θ h g) = h * cyclicNorm θ r g * ((θ ^ r) h)⁻¹ := by
  induction r with
  | zero => simp [cyclicNorm]
  | succ k ih =>
    have hθ : (θ ^ k) (θ h) = (θ ^ (k + 1)) h := by rw [pow_succ]; rfl
    rw [cyclicNorm, ih, cyclicNorm]
    simp only [twistedConj, map_mul, map_inv, hθ]; group

/-- When `θ ^ r = 1`, the cyclic Shintani norm intertwines `θ`-twisted conjugation with ordinary
conjugation in `G`. -/
theorem cyclicNorm_twistedConj {θ : MulAut G} {r : ℕ} (hr : θ ^ r = 1) (h g : G) :
    cyclicNorm θ r (twistedConj θ h g) = h * cyclicNorm θ r g * h⁻¹ := by
  simpa [hr] using cyclicNorm_twistedConj_step θ r h g

lemma apply_cyclicNorm_eq_conj {θ : MulAut G} {r : ℕ} (hr : θ ^ r = 1) (g : G) :
    θ (cyclicNorm θ r g) = g⁻¹ * cyclicNorm θ r g * g := by
  have h1 : g * θ (cyclicNorm θ r g) = cyclicNorm θ r g * g := by
    rw [← cyclicNorm_succ_left, cyclicNorm, hr]; rfl
  calc θ (cyclicNorm θ r g) = g⁻¹ * (g * θ (cyclicNorm θ r g)) := by group
    _ = g⁻¹ * cyclicNorm θ r g * g := by rw [h1]; group

/-- For `θ ^ r = 1`, every `θ`-twisted centralizer lies inside the ordinary centralizer of the
norm `cyclicNorm θ r g`. -/
theorem twistedCentralizer_le_centralizer_cyclicNorm {θ : MulAut G} {r : ℕ}
    (hr : θ ^ r = 1) (g : G) :
    twistedCentralizer θ g ≤ Subgroup.centralizer {cyclicNorm θ r g} := fun h hh ↦ by
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact commute_of_conj_eq (by rw [← cyclicNorm_twistedConj hr h g]; exact congrArg _ hh)

/-- Descent of `cyclicNorm θ r` to a well-defined norm map `TwistedConjClasses θ → ConjClasses G`.
-/
def cyclicNormMap (θ : MulAut G) (r : ℕ) (hr : θ ^ r = 1) :
    TwistedConjClasses θ → ConjClasses G :=
  fun c ↦ Quotient.liftOn' c (fun g : G ↦ ConjClasses.mk (cyclicNorm θ r g))
    fun g₁ g₂ ⟨h, hh⟩ ↦ by
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      exact ⟨h, by rw [← hh, cyclicNorm_twistedConj hr h g₁]⟩

@[simp]
lemma cyclicNormMap_mk (θ : MulAut G) (r : ℕ) (hr : θ ^ r = 1) (g : G) :
    cyclicNormMap θ r hr (Quotient.mk (twistedConjSetoid θ) g) =
      ConjClasses.mk (cyclicNorm θ r g) := by
  rw [cyclicNormMap]; rfl

/-- The `Z_γ`-twisted-conjugacy equivalence relation on the exact norm fiber
`{x : G // cyclicNorm θ r x = γ}`. -/
def fiberTwistedConjSetoid (θ : MulAut G) (r : ℕ) (γ : G) :
    Setoid {x : G // cyclicNorm θ r x = γ} where
  r x₁ x₂ := ∃ z ∈ Subgroup.centralizer {γ}, twistedConj θ z x₁.1 = x₂.1
  iseqv :=
    { refl := fun x ↦ ⟨1, one_mem _, twistedConj_one θ x.1⟩
      symm := fun ⟨z, hz, hzx⟩ ↦ ⟨z⁻¹, inv_mem hz, by rw [← hzx, twistedConj_inv_left]⟩
      trans := fun ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩ ↦
        ⟨z₂ * z₁, mul_mem hz₂ hz₁, by rw [twistedConj_mul, h₁, h₂]⟩ }

/-- Canonical fiber bijection: the fiber of `cyclicNormMap θ r hr` over the conjugacy class `[γ]`
is in bijection with `Z_γ`-twisted-conjugacy classes inside `{x : G // cyclicNorm θ r x = γ}`. -/
def cyclicNormFiberEquiv (θ : MulAut G) {r : ℕ} (hr : θ ^ r = 1) (γ : G) :
    {c : TwistedConjClasses θ // cyclicNormMap θ r hr c = ConjClasses.mk γ} ≃
      Quotient (fiberTwistedConjSetoid θ r γ) where
  toFun c :=
    let hconj : IsConj (cyclicNorm θ r c.1.out) γ :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (by
        have h := c.2; rwa [← Quotient.out_eq c.1, cyclicNormMap_mk] at h)
    Quotient.mk (fiberTwistedConjSetoid θ r γ)
      ⟨twistedConj θ (isConj_iff.mp hconj).choose c.1.out, by
        rw [cyclicNorm_twistedConj hr _ c.1.out, (isConj_iff.mp hconj).choose_spec]⟩
  invFun q :=
    Quotient.liftOn' q
      (fun x : {x : G // cyclicNorm θ r x = γ} ↦
        (⟨Quotient.mk (twistedConjSetoid θ) x.1, by simp [x.2]⟩ :
          {c : TwistedConjClasses θ // cyclicNormMap θ r hr c = ConjClasses.mk γ}))
      fun _ _ ⟨z, _, hzx⟩ ↦ Subtype.ext (Quotient.sound (s := twistedConjSetoid θ) ⟨z, hzx⟩)
  left_inv c := Subtype.ext (by
    dsimp only
    exact (Quotient.sound (s := twistedConjSetoid θ)
      ⟨_, twistedConj_inv_left θ _ c.1.out⟩).trans (Quotient.out_eq c.1))
  right_inv q := by
    induction q using Quotient.inductionOn' with | h x =>
    dsimp only
    set c : TwistedConjClasses θ := Quotient.mk (twistedConjSetoid θ) x.1
    obtain ⟨k, hk⟩ : ∃ k : G, twistedConj θ k c.out = x.1 :=
      Quotient.exact (s := twistedConjSetoid θ) (Quotient.out_eq c)
    let hconj : IsConj (cyclicNorm θ r c.out) γ :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (by
        have h : cyclicNormMap θ r hr c = ConjClasses.mk γ := by simp [c, x.2]
        rwa [← Quotient.out_eq c, cyclicNormMap_mk] at h)
    let h : G := (isConj_iff.mp hconj).choose
    have hh : h * cyclicNorm θ r c.out * h⁻¹ = γ := (isConj_iff.mp hconj).choose_spec
    refine Quotient.sound (s := fiberTwistedConjSetoid θ r γ) ⟨k * h⁻¹, ?_, ?_⟩
    · rw [Subgroup.mem_centralizer_singleton_iff]
      have h_norm_k : k * cyclicNorm θ r c.out * k⁻¹ = γ := by
        rw [← cyclicNorm_twistedConj hr k c.out, hk, x.2]
      exact commute_of_conj_eq (by
        calc (k * h⁻¹) * γ * (k * h⁻¹)⁻¹
            = (k * h⁻¹) * (h * cyclicNorm θ r c.out * h⁻¹) * (k * h⁻¹)⁻¹ := by rw [hh]
          _ = k * cyclicNorm θ r c.out * k⁻¹ := by group
          _ = γ := h_norm_k)
    · change twistedConj θ (k * h⁻¹) (twistedConj θ h c.out) = x.1
      rw [twistedConj_mul, twistedConj_inv_left, hk]

private lemma card_fiberOrbit_eq_relIndex (θ : MulAut G) {r : ℕ} (hr : θ ^ r = 1) {γ : G}
    (x : {x : G // cyclicNorm θ r x = γ}) :
    Nat.card {y : {x : G // cyclicNorm θ r x = γ} // (fiberTwistedConjSetoid θ r γ).r x y} =
      (twistedCentralizer θ x.1).relIndex (Subgroup.centralizer {γ}) := by
  let Z := Subgroup.centralizer ({γ} : Set G)
  let H := (twistedCentralizer θ x.1).subgroupOf Z
  let e : Z ⧸ H ≃
      {y : {x : G // cyclicNorm θ r x = γ} // (fiberTwistedConjSetoid θ r γ).r x y} :=
    Equiv.ofBijective
      (fun q ↦ Quotient.liftOn' q (fun z : Z ↦
        (⟨⟨twistedConj θ z.1 x.1, by
            rw [cyclicNorm_twistedConj hr z.1 x.1, x.2]
            have hz : z.1 * γ = γ * z.1 := (Subgroup.mem_centralizer_singleton_iff.mp z.2).eq
            rw [hz]; group⟩,
          ⟨z.1, z.2, rfl⟩⟩ : {y : {x : G // cyclicNorm θ r x = γ} //
            (fiberTwistedConjSetoid θ r γ).r x y})) fun z₁ z₂ hrel ↦ by
        have hmem : twistedConj θ (z₁.1⁻¹ * z₂.1) x.1 = x.1 :=
          (QuotientGroup.leftRel_apply (s := H)).mp hrel
        have h_eq : z₂.1 = z₁.1 * (z₁.1⁻¹ * z₂.1) := by group
        have hval : twistedConj θ z₁.1 x.1 = twistedConj θ z₂.1 x.1 := by
          rw [h_eq, twistedConj_mul, hmem]
        exact Subtype.ext (Subtype.ext hval))
      ⟨fun q₁ q₂ hEq ↦ Quotient.inductionOn₂' q₁ q₂ (fun z₁ z₂ hEq ↦ by
          have hval : twistedConj θ z₁.1 x.1 = twistedConj θ z₂.1 x.1 :=
            congrArg (fun y ↦ y.1.1) hEq
          refine QuotientGroup.eq.mpr ?_
          change twistedConj θ (z₁.1⁻¹ * z₂.1) x.1 = x.1
          rw [twistedConj_mul, ← hval, twistedConj_inv_left]) hEq,
        fun ⟨⟨_, _⟩, z, hz, hzx⟩ ↦ ⟨QuotientGroup.mk ⟨z, hz⟩, Subtype.ext (Subtype.ext hzx)⟩⟩
  rw [← Nat.card_congr e]; rfl

/-- **Weighted Shintani mass formula**: for a finite group `G` and `θ ^ r = 1`, the sum of inverse
twisted-centralizer orders over all twisted conjugacy classes in the norm fiber of `[γ]` equals
`|{x | N_{θ, r}(x) = γ}| / |Z_G(γ)|`. -/
theorem sum_inv_card_twistedCentralizer_fiber [Finite G]
    (θ : MulAut G) {r : ℕ} (hr : θ ^ r = 1) (γ : G) :
    let _ : Fintype {c : TwistedConjClasses θ // cyclicNormMap θ r hr c = ConjClasses.mk γ} :=
      Fintype.ofFinite _
    ∑ c : {c : TwistedConjClasses θ // cyclicNormMap θ r hr c = ConjClasses.mk γ},
        (Nat.card (twistedCentralizer θ c.1.out) : ℚ)⁻¹ =
      (Nat.card {x : G // cyclicNorm θ r x = γ} : ℚ) /
        (Nat.card (Subgroup.centralizer ({γ} : Set G)) : ℚ) := by
  classical
  let _ : Fintype {c : TwistedConjClasses θ // cyclicNormMap θ r hr c = ConjClasses.mk γ} :=
    Fintype.ofFinite _
  let Q := Quotient (fiberTwistedConjSetoid θ r γ)
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype {x : G // cyclicNorm θ r x = γ} := Fintype.ofFinite _
  let Z := Subgroup.centralizer ({γ} : Set G)
  rw [eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Finset.sum_mul]
  have h_reidx :
      ∑ c : {c : TwistedConjClasses θ // cyclicNormMap θ r hr c = ConjClasses.mk γ},
          (Nat.card (twistedCentralizer θ c.1.out) : ℚ)⁻¹ * (Nat.card Z : ℚ) =
        ∑ q : Q, (Nat.card (twistedCentralizer θ q.out.1) : ℚ)⁻¹ * (Nat.card Z : ℚ) := by
    refine Fintype.sum_equiv (cyclicNormFiberEquiv θ hr γ) _ _ fun c ↦ ?_
    congr 2
    have h_mk : Quotient.mk (twistedConjSetoid θ) (cyclicNormFiberEquiv θ hr γ c).out.1 = c.1 := by
      have h1 := congrArg Subtype.val ((cyclicNormFiberEquiv θ hr γ).symm_apply_apply c)
      rwa [← Quotient.out_eq (cyclicNormFiberEquiv θ hr γ c)] at h1
    obtain ⟨h, hh⟩ := Quotient.exact (s := twistedConjSetoid θ) ((Quotient.out_eq c.1).trans
      h_mk.symm)
    rw [← hh, twistedCentralizer_twistedConj]
    exact congrArg Nat.cast
      (Nat.card_congr (Subgroup.equivMapOfInjective (twistedCentralizer θ c.1.out)
        (MulAut.conj h).toMonoidHom (MulAut.conj h).injective).toEquiv)
  rw [h_reidx]
  have h_term (q : Q) :
      (Nat.card (twistedCentralizer θ q.out.1) : ℚ)⁻¹ * (Nat.card Z : ℚ) =
        ((Finset.univ.filter fun y : {x : G // cyclicNorm θ r x = γ} ↦
          Quotient.mk (fiberTwistedConjSetoid θ r γ) y = q).card : ℚ) := by
    have h_le : twistedCentralizer θ q.out.1 ≤ Z := by
      have := twistedCentralizer_le_centralizer_cyclicNorm hr q.out.1
      rwa [q.out.2] at this
    have h_card_Z :
        Nat.card (twistedCentralizer θ q.out.1) *
          (twistedCentralizer θ q.out.1).relIndex Z = Nat.card Z := by
      have h_sub_eq : Nat.card ((twistedCentralizer θ q.out.1).subgroupOf Z) =
          Nat.card (twistedCentralizer θ q.out.1) :=
        Nat.card_congr ⟨fun a ↦ ⟨a.1.1, a.2⟩, fun a ↦ ⟨⟨a.1, h_le a.2⟩, a.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← h_sub_eq]
      exact Subgroup.card_mul_index ((twistedCentralizer θ q.out.1).subgroupOf Z)
    have h_orb_card :
        (Finset.univ.filter fun y : {x : G // cyclicNorm θ r x = γ} ↦
          Quotient.mk (fiberTwistedConjSetoid θ r γ) y = q).card =
        (twistedCentralizer θ q.out.1).relIndex Z := by
      rw [← card_fiberOrbit_eq_relIndex θ hr q.out, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hy ↦ Quotient.exact (s := fiberTwistedConjSetoid θ r γ)
          ((Quotient.out_eq q).trans hy.symm),
        fun hy ↦ (Quotient.sound (s := fiberTwistedConjSetoid θ r γ) hy).symm.trans
          (Quotient.out_eq q)⟩
    have hC_pos : (Nat.card (twistedCentralizer θ q.out.1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [h_orb_card, ← h_card_Z, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hC_pos, one_mul]
  simp_rw [h_term, ← Nat.cast_sum]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [Nat.card_eq_fintype_card]

/-- Elements in the same cyclic norm fiber differ by an element of the norm's centralizer. -/
lemma mul_inv_mem_centralizer_of_cyclicNorm_eq {θ : MulAut G} {r : ℕ} (hr : θ ^ r = 1)
    {g₁ g₂ : G} (h_eq : cyclicNorm θ r g₁ = cyclicNorm θ r g₂) :
    g₂ * g₁⁻¹ ∈ Subgroup.centralizer {cyclicNorm θ r g₁} := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  have h12 : g₁⁻¹ * cyclicNorm θ r g₁ * g₁ = g₂⁻¹ * cyclicNorm θ r g₁ * g₂ := by
    have h2 := apply_cyclicNorm_eq_conj hr g₂; rw [← h_eq] at h2
    exact (apply_cyclicNorm_eq_conj hr g₁).symm.trans h2
  exact commute_of_conj_eq (by
    calc (g₂ * g₁⁻¹) * cyclicNorm θ r g₁ * (g₂ * g₁⁻¹)⁻¹
        = g₂ * (g₁⁻¹ * cyclicNorm θ r g₁ * g₁) * g₂⁻¹ := by group
      _ = g₂ * (g₂⁻¹ * cyclicNorm θ r g₁ * g₂) * g₂⁻¹ := by rw [h12]
      _ = cyclicNorm θ r g₁ := by group)

/-- The inner-twisted automorphism `z ↦ g · θ(z) · g⁻¹` on the centralizer `Z_G(N_{θ, r}(g))`. -/
def innerTwistedAut (θ : MulAut G) {r : ℕ} (hr : θ ^ r = 1) (g : G) :
    MulAut (Subgroup.centralizer {cyclicNorm θ r g}) where
  toFun z := ⟨g * θ z.1 * g⁻¹, by
    rw [Subgroup.mem_centralizer_singleton_iff, Commute, SemiconjBy]
    have hz : z.1 * cyclicNorm θ r g = cyclicNorm θ r g * z.1 :=
      (Subgroup.mem_centralizer_singleton_iff.mp z.2).eq
    have hθγ := apply_cyclicNorm_eq_conj hr g
    calc (g * θ z.1 * g⁻¹) * cyclicNorm θ r g
        = g * (θ z.1 * θ (cyclicNorm θ r g)) * g⁻¹ := by rw [hθγ]; group
      _ = g * θ (cyclicNorm θ r g * z.1) * g⁻¹ := by rw [← map_mul, hz]
      _ = cyclicNorm θ r g * (g * θ z.1 * g⁻¹) := by rw [map_mul, hθγ]; group⟩
  invFun z := ⟨θ.symm (g⁻¹ * z.1 * g), by
    rw [Subgroup.mem_centralizer_singleton_iff, Commute, SemiconjBy]
    have hz : z.1 * cyclicNorm θ r g = cyclicNorm θ r g * z.1 :=
      (Subgroup.mem_centralizer_singleton_iff.mp z.2).eq
    apply θ.injective
    simp only [map_mul, MulEquiv.apply_symm_apply, apply_cyclicNorm_eq_conj hr g]
    calc (g⁻¹ * z.1 * g) * (g⁻¹ * cyclicNorm θ r g * g)
        = g⁻¹ * (z.1 * cyclicNorm θ r g) * g := by group
      _ = (g⁻¹ * cyclicNorm θ r g * g) * (g⁻¹ * z.1 * g) := by rw [hz]; group⟩
  left_inv z := Subtype.ext (by
    change θ.symm (g⁻¹ * (g * θ z.1 * g⁻¹) * g) = z.1
    have h1 : g⁻¹ * (g * θ z.1 * g⁻¹) * g = θ z.1 := by group
    rw [h1, MulEquiv.symm_apply_apply])
  right_inv z := Subtype.ext (by
    change g * θ (θ.symm (g⁻¹ * z.1 * g)) * g⁻¹ = z.1
    rw [MulEquiv.apply_symm_apply]; group)
  map_mul' z₁ z₂ := Subtype.ext (by
    change g * θ (z₁.1 * z₂.1) * g⁻¹ = (g * θ z₁.1 * g⁻¹) * (g * θ z₂.1 * g⁻¹)
    rw [map_mul]; group)

lemma innerTwistedAut_pow_apply (θ : MulAut G) {r : ℕ} (hr : θ ^ r = 1) (g : G) (k : ℕ)
    (z : Subgroup.centralizer {cyclicNorm θ r g}) :
    ((innerTwistedAut θ hr g ^ k) z).1 =
      cyclicNorm θ k g * (θ ^ k) z.1 * (cyclicNorm θ k g)⁻¹ := by
  induction k with
  | zero => simp [cyclicNorm]
  | succ m ih =>
    have hstep : ((innerTwistedAut θ hr g ^ (m + 1)) z).1 =
        g * θ (((innerTwistedAut θ hr g ^ m) z).1) * g⁻¹ := by rw [pow_succ']; rfl
    have hθ : θ ((θ ^ m) z.1) = (θ ^ (m + 1)) z.1 := by rw [pow_succ']; rfl
    rw [hstep, ih, map_mul, map_mul, map_inv, cyclicNorm_succ_left, hθ]; group

lemma innerTwistedAut_pow_eq_one (θ : MulAut G) {r : ℕ} (hr : θ ^ r = 1) (g : G) :
    innerTwistedAut θ hr g ^ r = 1 := by
  ext z
  rw [innerTwistedAut_pow_apply, hr]
  have hz : z.1 * cyclicNorm θ r g = cyclicNorm θ r g * z.1 :=
    (Subgroup.mem_centralizer_singleton_iff.mp z.2).eq
  change cyclicNorm θ r g * z.1 * (cyclicNorm θ r g)⁻¹ = z.1
  rw [← hz]; group

/-- The ratio `u = g₂ · g₁⁻¹ ∈ Z_G(N_{θ, r}(g₁))` is a 1-cocycle for `innerTwistedAut θ hr g₁`. -/
theorem cyclicNorm_innerTwistedAut_eq_one {θ : MulAut G} {r : ℕ} (hr : θ ^ r = 1)
    {g₁ g₂ : G} (h_eq : cyclicNorm θ r g₁ = cyclicNorm θ r g₂) :
    cyclicNorm (innerTwistedAut θ hr g₁) r
      ⟨g₂ * g₁⁻¹, mul_inv_mem_centralizer_of_cyclicNorm_eq hr h_eq⟩ = 1 := by
  set u : Subgroup.centralizer {cyclicNorm θ r g₁} :=
    ⟨g₂ * g₁⁻¹, mul_inv_mem_centralizer_of_cyclicNorm_eq hr h_eq⟩
  have h_ind : ∀ k : ℕ, (cyclicNorm (innerTwistedAut θ hr g₁) k u).1 * cyclicNorm θ k g₁ =
      cyclicNorm θ k g₂ := fun k ↦ by
    induction k with
    | zero => simp [cyclicNorm]
    | succ m ih =>
      rw [cyclicNorm, Subgroup.coe_mul, innerTwistedAut_pow_apply, cyclicNorm, cyclicNorm]
      have hu : u.1 = g₂ * g₁⁻¹ := rfl
      calc (cyclicNorm (innerTwistedAut θ hr g₁) m u).1 *
              (cyclicNorm θ m g₁ * (θ ^ m) u.1 * (cyclicNorm θ m g₁)⁻¹) *
              (cyclicNorm θ m g₁ * (θ ^ m) g₁)
          = ((cyclicNorm (innerTwistedAut θ hr g₁) m u).1 * cyclicNorm θ m g₁) *
              ((θ ^ m) u.1 * (θ ^ m) g₁) := by group
        _ = cyclicNorm θ m g₂ * (θ ^ m) g₂ := by rw [ih, hu, map_mul, map_inv]; group
  apply Subtype.ext
  have h_r := h_ind r; rw [← h_eq] at h_r
  exact mul_right_cancel (h_r.trans (one_mul _).symm)

/-- **Exact `H¹` coboundary characterization**: two elements `g₁, g₂` with the same cyclic norm
`γ` are `θ`-twisted-conjugate in `G` if and only if `g₂ · g₁⁻¹` is a coboundary
`h · τ_{g₁}(h)⁻¹` in `Z_G(γ)`. -/
theorem twistedConj_iff_exists_coboundary {θ : MulAut G} {r : ℕ} (hr : θ ^ r = 1)
    {g₁ g₂ : G} (h_eq : cyclicNorm θ r g₁ = cyclicNorm θ r g₂) :
    (∃ h : G, twistedConj θ h g₁ = g₂) ↔
      ∃ h : Subgroup.centralizer {cyclicNorm θ r g₁},
        (⟨g₂ * g₁⁻¹, mul_inv_mem_centralizer_of_cyclicNorm_eq hr h_eq⟩ :
          Subgroup.centralizer {cyclicNorm θ r g₁}) =
          h * (innerTwistedAut θ hr g₁ h)⁻¹ := by
  constructor
  · rintro ⟨h, hh⟩
    have hhZ : h ∈ Subgroup.centralizer {cyclicNorm θ r g₁} := by
      rw [Subgroup.mem_centralizer_singleton_iff]
      have hconj := cyclicNorm_twistedConj hr h g₁
      rw [hh, ← h_eq] at hconj
      exact commute_of_conj_eq hconj.symm
    refine ⟨⟨h, hhZ⟩, Subtype.ext ?_⟩
    change g₂ * g₁⁻¹ = h * (g₁ * θ h * g₁⁻¹)⁻¹
    rw [← hh]; simp only [twistedConj]; group
  · rintro ⟨h, hh⟩
    refine ⟨h.1, ?_⟩
    have hval : g₂ * g₁⁻¹ = h.1 * (g₁ * θ h.1 * g₁⁻¹)⁻¹ := congrArg Subtype.val hh
    calc twistedConj θ h.1 g₁ = h.1 * (g₁ * θ h.1 * g₁⁻¹)⁻¹ * g₁ := by
          simp only [twistedConj]; group
      _ = g₂ := by rw [← hval]; group

/-- **Norm-injectivity criterion**: if every `1`-cocycle in `Z_G(γ)` for `innerTwistedAut θ hr g₀`
is a coboundary, then `cyclicNormMap θ r hr` is injective on the fiber over `[γ]`. -/
theorem cyclicNormMap_injective_on_fiber_of_trivial_cocycle {θ : MulAut G} {r : ℕ}
    (hr : θ ^ r = 1) {g₀ : G}
    (h_triv : ∀ u : Subgroup.centralizer {cyclicNorm θ r g₀},
      cyclicNorm (innerTwistedAut θ hr g₀) r u = 1 →
      ∃ h : Subgroup.centralizer {cyclicNorm θ r g₀},
        u = h * (innerTwistedAut θ hr g₀ h)⁻¹)
    {c : TwistedConjClasses θ}
    (hc : cyclicNormMap θ r hr c = ConjClasses.mk (cyclicNorm θ r g₀)) :
    c = Quotient.mk (twistedConjSetoid θ) g₀ := by
  have hconj : IsConj (cyclicNorm θ r c.out) (cyclicNorm θ r g₀) :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (by rwa [← Quotient.out_eq c, cyclicNormMap_mk] at hc)
  obtain ⟨k, hk⟩ := isConj_iff.mp hconj
  set g₂ : G := twistedConj θ k c.out with hg₂_def
  have hnorm : cyclicNorm θ r g₀ = cyclicNorm θ r g₂ := by
    rw [hg₂_def, cyclicNorm_twistedConj hr k c.out, hk]
  obtain ⟨h, hh⟩ := (twistedConj_iff_exists_coboundary hr hnorm).mpr
    (h_triv _ (cyclicNorm_innerTwistedAut_eq_one hr hnorm))
  rw [← Quotient.out_eq c]
  exact Quotient.sound (s := twistedConjSetoid θ)
    ⟨h⁻¹ * k, by rw [twistedConj_mul, ← hg₂_def, ← hh, twistedConj_inv_left]⟩

end AbstractTwistedNorm

/-! ## Section 2: Cyclic shift, split-place unitary, and conjugate-transpose specializations -/

section ConcreteTwistedGroups

open scoped Matrix

/-- Cyclic coordinate shift `i ↦ i + 1` on `Fin r → G`. -/
def cyclicShiftAut (G : Type*) [Group G] (r : ℕ) [NeZero r] : MulAut (Fin r → G) where
  toFun f i := f (i + 1)
  invFun f i := f (i - 1)
  left_inv f := funext fun i ↦ by simp
  right_inv f := funext fun i ↦ by simp
  map_mul' _ _ := rfl

lemma cyclicShiftAut_pow_apply {G : Type*} [Group G] {r : ℕ} [NeZero r] (k : ℕ)
    (f : Fin r → G) (i : Fin r) :
    ((cyclicShiftAut G r ^ k) f) i = f (i + Fin.ofNat r k) := by
  induction k generalizing f with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, MulAut.mul_apply, ih]
    change f (i + Fin.ofNat r m + 1) = f (i + Fin.ofNat r (m + 1))
    rw [add_assoc]; congr 1
    exact Fin.ext (by simp [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod])

lemma cyclicShiftAut_pow_eq_one (G : Type*) [Group G] (r : ℕ) [NeZero r] :
    cyclicShiftAut G r ^ r = 1 := by
  ext f i
  have hr : Fin.ofNat r r = 0 := Fin.ext (by simp)
  rw [cyclicShiftAut_pow_apply, hr, add_zero]; rfl

/-- The cyclic ordered product `f 0 * f 1 * … * f (r - 1)`. -/
def cyclicShiftProd {G : Type*} [Group G] {r : ℕ} (f : Fin r → G) : G :=
  (List.ofFn f).prod

/-- A monoid homomorphism maps `cyclicShiftProd f` to the ordered product
`(List.ofFn (φ ∘ f)).prod`. -/
lemma map_cyclicShiftProd {G H : Type*} [Group G] [Monoid H] {r : ℕ} (φ : G →* H)
    (f : Fin r → G) :
    φ (cyclicShiftProd f) = (List.ofFn fun k : Fin r ↦ φ (f k)).prod := by
  rw [cyclicShiftProd, map_list_prod, List.map_ofFn]; rfl

@[simp]
lemma cyclicShiftProd_two {G : Type*} [Group G] (g₁ g₂ : G) :
    cyclicShiftProd ![g₁, g₂] = g₁ * g₂ := by
  simp [cyclicShiftProd]

lemma cyclicNorm_cyclicShiftAut_zero {G : Type*} [Group G] {r : ℕ} [NeZero r]
    (f : Fin r → G) :
    cyclicNorm (cyclicShiftAut G r) r f 0 = cyclicShiftProd f := by
  have h_take : ∀ m : ℕ, m ≤ r →
      cyclicNorm (cyclicShiftAut G r) m f 0 = ((List.ofFn f).take m).prod := fun m hm ↦ by
    induction m with
    | zero => simp [cyclicNorm]
    | succ k ih =>
      rw [cyclicNorm, Pi.mul_apply, ih (Nat.le_of_succ_le hm), cyclicShiftAut_pow_apply, zero_add]
      have hk : k < r := hm
      have hcast : Fin.ofNat r k = ⟨k, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
      rw [hcast, List.take_succ_eq_append_getElem (by simpa using hk), List.prod_append,
        List.prod_singleton, List.getElem_ofFn]
  have hlen : (List.ofFn f).length ≤ r := by simp
  simpa [cyclicShiftProd, List.take_of_length_le hlen] using h_take r le_rfl

private def embedAtZero {G : Type*} [Group G] {r : ℕ} [NeZero r] (g : G) : Fin r → G :=
  fun i ↦ if i = 0 then g else 1

private lemma cyclicShiftProd_embedAtZero {G : Type*} [Group G] {r : ℕ} [NeZero r] (g : G) :
    cyclicShiftProd (embedAtZero (r := r) g) = g := by
  rw [cyclicShiftProd]
  cases r with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [List.ofFn_succ, List.prod_cons]
    have htail : (List.ofFn fun i : Fin m ↦ embedAtZero (r := m + 1) g i.succ).prod = 1 :=
      List.prod_eq_one fun _ hx ↦ by
        obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx
        simp [embedAtZero]
    rw [htail, mul_one]; simp [embedAtZero]

private lemma twistedConj_embedAtZero_eq {G : Type*} [Group G] {r : ℕ} [NeZero r]
    (f : Fin r → G) :
    ∃ h : Fin r → G, twistedConj (cyclicShiftAut G r) h (embedAtZero (cyclicShiftProd f)) = f := by
  let h : Fin r → G := fun i ↦ if i = 0 then 1 else ((List.ofFn f).drop i.val).prod
  refine ⟨h, funext fun i ↦ ?_⟩
  change h i * embedAtZero (cyclicShiftProd f) i * (h (i + 1))⁻¹ = f i
  have hr : 0 < r := NeZero.pos r
  by_cases hr1 : r = 1
  · subst hr1; have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
    simp [h, embedAtZero, cyclicShiftProd, List.ofFn_succ]
  · have hr2 : 1 < r := by omega
    have h1 : (1 : Fin r).val = 1 := Nat.mod_eq_of_lt hr2
    have h_drop (k : ℕ) (hk : k < r) :
        ((List.ofFn f).drop k).prod = f ⟨k, hk⟩ * ((List.ofFn f).drop (k + 1)).prod := by
      rw [List.drop_eq_getElem_cons (by simpa using hk), List.prod_cons, List.getElem_ofFn]
    by_cases hi0 : i = 0
    · subst hi0
      have h01_val : ((0 : Fin r) + 1).val = 1 := by rw [zero_add, h1]
      have h01_ne : (0 : Fin r) + 1 ≠ 0 := fun h0 ↦ by rw [h0] at h01_val; simp at h01_val
      have hprod : cyclicShiftProd f = f 0 * ((List.ofFn f).drop 1).prod := by
        simpa [cyclicShiftProd] using h_drop 0 hr
      simp only [h, embedAtZero, ↓reduceIte, h01_ne, h01_val, hprod]; group
    · simp only [h, embedAtZero, hi0, ↓reduceIte, mul_one]
      by_cases hlast : i.val + 1 = r
      · have hwrap : i + 1 = 0 := Fin.ext (by rw [Fin.val_add, h1, hlast, Nat.mod_self]; rfl)
        have hdrop : ((List.ofFn f).drop i.val).prod = f i := by
          have hnil : (List.ofFn f).drop (i.val + 1) = [] :=
            List.drop_eq_nil_of_le (by simp [hlast])
          simpa [hnil] using h_drop i.val i.isLt
        simp [hwrap, hdrop]
      · have hlt : i.val + 1 < r := by omega
        have hsucc : (i + 1).val = i.val + 1 := by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
        have hsucc_ne : i + 1 ≠ 0 := fun h0 ↦ by rw [h0] at hsucc; simp at hsucc
        simp only [hsucc_ne, ↓reduceIte, hsucc]
        rw [h_drop i.val i.isLt]; simp

/-- **Cyclic-shift Shintani norm bijection**: for any group `G` and `r ≥ 1`, twisted conjugacy
classes under the cyclic shift on `Fin r → G` are in canonical bijection with ordinary conjugacy
classes of `G` via `f ↦ [f 0 * … * f (r - 1)]`. -/
def cyclicShiftNormEquiv (G : Type*) [Group G] (r : ℕ) [NeZero r] :
    TwistedConjClasses (cyclicShiftAut G r) ≃ ConjClasses G where
  toFun c := Quotient.liftOn' c (fun f : Fin r → G ↦ ConjClasses.mk (cyclicShiftProd f))
    fun f₁ f₂ ⟨h, hh⟩ ↦ by
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      refine ⟨h 0, ?_⟩
      have h0 := congrFun (cyclicNorm_twistedConj (cyclicShiftAut_pow_eq_one G r) h f₁) 0
      simp only [hh, Pi.mul_apply, Pi.inv_apply, cyclicNorm_cyclicShiftAut_zero] at h0
      exact h0.symm
  invFun c := Quotient.liftOn' c
    (fun g : G ↦ Quotient.mk (twistedConjSetoid (cyclicShiftAut G r)) (embedAtZero g))
    fun g₁ g₂ hconj ↦ by
      obtain ⟨k, hk⟩ := isConj_iff.mp hconj
      refine Quotient.sound (s := twistedConjSetoid (cyclicShiftAut G r))
        ⟨fun _ ↦ k, funext fun i ↦ ?_⟩
      change k * embedAtZero g₁ i * k⁻¹ = embedAtZero g₂ i
      by_cases hi : i = 0 <;> simp [embedAtZero, hi, hk]
  left_inv c := by
    induction c using Quotient.inductionOn' with | h f =>
    exact Quotient.sound (s := twistedConjSetoid (cyclicShiftAut G r))
      (twistedConj_embedAtZero_eq f)
  right_inv c := by
    induction c using Quotient.inductionOn' with | h g =>
    exact congrArg ConjClasses.mk (cyclicShiftProd_embedAtZero g)

/-- Exact centralizer isomorphism for cyclic-shift twisted conjugacy: the twisted centralizer of
`f : Fin r → G` is isomorphic to the ordinary centralizer of `cyclicShiftProd f`. -/
def twistedCentralizerCyclicShiftEquiv {G : Type*} [Group G] {r : ℕ} [NeZero r]
    (f : Fin r → G) :
    twistedCentralizer (cyclicShiftAut G r) f ≃* Subgroup.centralizer {cyclicShiftProd f} :=
  let h : Fin r → G := (twistedConj_embedAtZero_eq f).choose
  have hh : twistedConj (cyclicShiftAut G r) h (embedAtZero (cyclicShiftProd f)) = f :=
    (twistedConj_embedAtZero_eq f).choose_spec
  let e_conj : twistedCentralizer (cyclicShiftAut G r) f ≃*
      twistedCentralizer (cyclicShiftAut G r) (embedAtZero (cyclicShiftProd f)) :=
    { toFun := fun z ↦ ⟨h⁻¹ * z.1 * h, by
        have hmem : z.1 ∈ (twistedCentralizer (cyclicShiftAut G r)
            (embedAtZero (cyclicShiftProd f))).map (MulAut.conj h).toMonoidHom := by
          rw [← twistedCentralizer_twistedConj, hh]; exact z.2
        obtain ⟨w, hw, hweq⟩ := Subgroup.mem_map.mp hmem
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hweq
        have h_eq : h⁻¹ * z.1 * h = w := by rw [← hweq]; group
        rwa [h_eq]⟩
      invFun := fun w ↦ ⟨h * w.1 * h⁻¹, by
        have hmem : h * w.1 * h⁻¹ ∈ twistedCentralizer (cyclicShiftAut G r)
            (twistedConj (cyclicShiftAut G r) h (embedAtZero (cyclicShiftProd f))) := by
          rw [twistedCentralizer_twistedConj]; exact Subgroup.mem_map.mpr ⟨w.1, w.2, rfl⟩
        rwa [hh] at hmem⟩
      left_inv := fun z ↦ Subtype.ext (by group)
      right_inv := fun w ↦ Subtype.ext (by group)
      map_mul' := fun _ _ ↦ Subtype.ext (by simp; group) }
  let e_base : twistedCentralizer (cyclicShiftAut G r) (embedAtZero (cyclicShiftProd f)) ≃*
      Subgroup.centralizer {cyclicShiftProd f} :=
    { toFun := fun w ↦ ⟨w.1 0, by
        have h0 := congrFun (cyclicNorm_twistedConj (cyclicShiftAut_pow_eq_one G r) w.1
          (embedAtZero (cyclicShiftProd f))) 0
        have hw : twistedConj (cyclicShiftAut G r) w.1 (embedAtZero (cyclicShiftProd f)) =
            embedAtZero (cyclicShiftProd f) := w.2
        simp only [hw, Pi.mul_apply, Pi.inv_apply, cyclicNorm_cyclicShiftAut_zero,
          cyclicShiftProd_embedAtZero] at h0
        exact Subgroup.mem_centralizer_singleton_iff.mpr (commute_of_conj_eq h0.symm)⟩
      invFun := fun z ↦ ⟨fun _ ↦ z.1, funext fun i ↦ by
        change z.1 * embedAtZero (cyclicShiftProd f) i * z.1⁻¹ = embedAtZero (cyclicShiftProd f) i
        by_cases hi : i = 0
        · simp only [embedAtZero, hi, ↓reduceIte]
          rw [(Subgroup.mem_centralizer_singleton_iff.mp z.2).eq]; group
        · simp [embedAtZero, hi]⟩
      left_inv := fun w ↦ by
        apply Subtype.ext; funext i
        have hw : ∀ j : Fin r, w.1 j * embedAtZero (cyclicShiftProd f) j * (w.1 (j + 1))⁻¹ =
            embedAtZero (cyclicShiftProd f) j := fun j ↦ congrFun w.2 j
        have hstep : ∀ k : ℕ, (hk : k < r) → w.1 ⟨k, hk⟩ = w.1 0 := fun k ↦ by
          induction hrem : r - k generalizing k with
          | zero => intro hk; omega
          | succ d ih =>
            intro hk
            by_cases hk0 : k = 0
            · subst hk0; rfl
            · have hr2 : 1 < r := by omega
              have h1 : (1 : Fin r).val = 1 := Nat.mod_eq_of_lt hr2
              have hk_ne : (⟨k, hk⟩ : Fin r) ≠ 0 := fun h0 ↦ hk0 (congrArg Fin.val h0)
              have hwi : w.1 ⟨k, hk⟩ = w.1 (⟨k, hk⟩ + 1) := by
                have hj := hw ⟨k, hk⟩
                simp only [embedAtZero, hk_ne, ↓reduceIte, mul_one] at hj
                exact eq_of_mul_inv_eq_one hj
              by_cases hlast : k + 1 = r
              · have hwrap : (⟨k, hk⟩ + (1 : Fin r)) = 0 :=
                  Fin.ext (by rw [Fin.val_add, h1, hlast, Nat.mod_self]; rfl)
                rwa [hwrap] at hwi
              · have hlt : k + 1 < r := by omega
                have hsucc : (⟨k, hk⟩ + (1 : Fin r)) = ⟨k + 1, hlt⟩ :=
                  Fin.ext (by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt])
                rw [hwi, hsucc]
                exact ih (k + 1) (by omega) hlt
        exact (hstep i.val i.isLt).symm
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  e_conj.trans e_base


end ConcreteTwistedGroups

end PaperLib.ArithmeticGeometry.TwistedOrbital

end
