/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Localization.CentralOre
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.RingTheory.Ideal.OneAddLocalisation

import PaperLib.RingTheory.Localization.OneAdd
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The Right Artin–Rees Property and `1 + I` Ore Localizations

Given an ideal `I` of an associative unital ring `A`, `TauCeti.RingTheory.Ideal.OneAddLocalisation`
defines the multiplicative submonoid `Ideal.oneAdd I` (`1 + I = {1 + a | a ∈ I}`),
`PaperLib.RingTheory.Localization.OneAdd` establishes properness `0 ∉ Ideal.oneAdd I` when
`I ≠ ⊤`, and `PaperLib.RingTheory.Localization.CentralOre` constructs canonical left
`OreLocalization.OreSet` structures on central submonoids (`OreLocalization.oreSetOfLeCenter`) and
`algebraMap` images (`OreLocalization.oreSetMapAlgebraMap`).

This module develops the right Artin–Rees containment (`PaperLib.Ideal.HasRightArtinReesAt`) and
the right Artin–Rees property (`PaperLib.Ideal.HasRightArtinReesProperty`) for left ideals of a
ring `A`, proves that every ideal of a commutative Noetherian ring satisfies
`PaperLib.Ideal.HasRightArtinReesProperty`, exhibits a noncommutative upper-triangular subring
`PaperLib.Module.End.upperTriangularSubring` of `Module.End ℤ (ℤ × ℤ)` whose two-sided ideal
`PaperLib.Module.End.firstRowIdeal` fails `PaperLib.Ideal.HasRightArtinReesProperty`, and links
`PaperLib.Ideal.HasRightArtinReesProperty` to annihilators, right Ore cancellation, and Ore
localization at `Ideal.oneAdd I`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Ideal.HasRightArtinReesAt`, `PaperLib.Ideal.HasRightArtinReesProperty`: right
  Artin–Rees containment `J ⊓ I ^ n ≤ I * J` at exponent `n` and the right Artin–Rees property
  across all left ideals `J` of `A`.
- `PaperLib.Module.End.upperTriangularSubring`, `PaperLib.Module.End.firstRowIdeal`,
  `PaperLib.Module.End.strictUpperIdeal`: noncommutative upper-triangular subring of
  `Module.End ℤ (ℤ × ℤ)` and its canonical ideals refuting the Artin–Rees property in general
  rings.
- `PaperLib.OreLocalization.oreSetOneAddOfCentral`,
  `PaperLib.OreLocalization.oreSetOpOneAddOfCentral`,
  `PaperLib.OreLocalization.oreSetOpMapAlgebraMap`,
  `PaperLib.OreLocalization.instOreSetOneAdd`, `PaperLib.OreLocalization.instOreSetOpOneAdd`:
  central and commutative `OreSet` structures on `Ideal.oneAdd I`, `(Ideal.oneAdd I).op`, and
  `algebraMap` images of submonoids.
- `PaperLib.OreLocalization.oreLocalizationOneAddAlgEquiv`,
  `PaperLib.OreLocalization.oreLocalizationOneAddRingEquiv`: canonical `A`-algebra and ring
  equivalences `A[(Ideal.oneAdd I)⁻¹] ≃ₐ[A] Localization (Ideal.oneAdd I)` over a commutative
  ring `A`.

## Main results

- `PaperLib.Ideal.exists_pow_inf_le_mul`,
  `PaperLib.Ideal.hasRightArtinReesProperty_of_isNoetherianRing`,
  `PaperLib.Ideal.mem_mul_of_hasRightArtinReesProperty_of_mem_iInf_pow`: right Artin–Rees property
  over commutative Noetherian rings and intersection stabilization for `⨅ n : ℕ, I ^ n` over
  arbitrary semirings.
- `PaperLib.Ideal.not_hasRightArtinReesProperty_firstRowIdeal`: failure of
  `PaperLib.Ideal.HasRightArtinReesProperty` for the two-sided ideal
  `PaperLib.Module.End.firstRowIdeal` in `PaperLib.Module.End.upperTriangularSubring`.
- `PaperLib.Ideal.coe_oneAdd_eq_one_sub`,
  `PaperLib.Ideal.exists_oneAdd_mul_eq_zero_of_hasRightArtinReesProperty`,
  `PaperLib.Ideal.mem_iInf_pow_of_mul_oneAdd_eq_zero`,
  `PaperLib.Ideal.ore_right_cancel_oneAdd_of_hasRightArtinReesProperty`: equality of
  `Ideal.oneAdd I` with `{s | ∃ x ∈ I, 1 - x = s}`, Artin–Rees left annihilators in
  `Ideal.oneAdd I`, right-annihilator containment in `⨅ n : ℕ, I ^ n`, and right Ore cancellation
  for `Ideal.oneAdd I`.
- `PaperLib.Submonoid.op_le_center_of_le_center`: opposite-submonoid preservation of centrality.
- `PaperLib.OreLocalization.oreDiv_eq_zero_of_hasRightArtinReesProperty`,
  `PaperLib.OreLocalization.numeratorRingHom_eq_zero_of_hasRightArtinReesProperty`,
  `PaperLib.OreLocalization.isUnit_numeratorRingHom_one_add_of_mem`,
  `PaperLib.OreLocalization.isLocalization_oneAdd`,
  `PaperLib.OreLocalization.nontrivial_oneAdd_of_ne_top`: vanishing of `⨅ n : ℕ, I ^ n` in
  `A[(Ideal.oneAdd I)⁻¹]`, unit property of `1 + x`, `IsLocalization` characterization, and
  nontriviality when `I ≠ ⊤`.

## References

* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley, Ch. 10 (Theorem 10.10, Artin--Rees lemma), MR242802.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Section 8 (Theorem 8.5), doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* K. R. Goodearl and R. B. Warfield, *An Introduction to Noncommutative Noetherian Rings* (2004),
  London Mathematical Society Student Texts 61, Ch. 10 & Ch. 13 (Artin--Rees property and
  localization at 1 + I), ISBN 0-521-54537-4.

## Tags

Artin–Rees property, Ore localization, multiplicative submonoid, upper triangular ring,
Noetherian ring
-/

public section

namespace PaperLib

/-! ### The right Artin–Rees property and commutative Noetherian theorem -/

namespace Ideal

section Semiring

variable {A : Type*} [Semiring A]

/-- The right Artin–Rees containment at exponent `n : ℕ` for left ideals `I` and `J` of a semiring
`A`: `J ⊓ I ^ n ≤ I * J`. -/
def HasRightArtinReesAt (I J : _root_.Ideal A) (n : ℕ) : Prop :=
  J ⊓ I ^ n ≤ I * J

/-- Characterization of `PaperLib.Ideal.HasRightArtinReesAt` as `J ⊓ I ^ n ≤ I * J`. -/
@[grind =]
theorem hasRightArtinReesAt_iff {I J : _root_.Ideal A} {n : ℕ} :
    HasRightArtinReesAt I J n ↔ J ⊓ I ^ n ≤ I * J :=
  Iff.rfl

/-- Extracts the containment `J ⊓ I ^ n ≤ I * J` from `PaperLib.Ideal.HasRightArtinReesAt`. -/
theorem HasRightArtinReesAt.inf_pow_le_mul {I J : _root_.Ideal A} {n : ℕ}
    (h : HasRightArtinReesAt I J n) :
    J ⊓ I ^ n ≤ I * J :=
  h

/-- The zero ideal `⊥` trivially satisfies `PaperLib.Ideal.HasRightArtinReesAt` at every
exponent `n : ℕ`. -/
@[simp]
theorem hasRightArtinReesAt_bot (I : _root_.Ideal A) (n : ℕ) :
    HasRightArtinReesAt I ⊥ n := by
  rw [hasRightArtinReesAt_iff, bot_inf_eq]
  exact bot_le

/-- At exponent `0`, `PaperLib.Ideal.HasRightArtinReesAt I J 0` holds if and only if `J ≤ I * J`.
-/
theorem hasRightArtinReesAt_zero_iff {I J : _root_.Ideal A} :
    HasRightArtinReesAt I J 0 ↔ J ≤ I * J := by
  rw [hasRightArtinReesAt_iff, Submodule.pow_zero, _root_.Ideal.one_eq_top, inf_top_eq]

/-- Monotonicity of `PaperLib.Ideal.HasRightArtinReesAt` in the exponent: if `m ≤ n`, then
`HasRightArtinReesAt I J m` implies `HasRightArtinReesAt I J n`. -/
theorem HasRightArtinReesAt.mono_pow {I J : _root_.Ideal A} {m n : ℕ}
    (h : HasRightArtinReesAt I J m) (hmn : m ≤ n) :
    HasRightArtinReesAt I J n :=
  (inf_le_inf_left J (_root_.Ideal.pow_le_pow_right hmn)).trans h.inf_pow_le_mul

/-- The right Artin–Rees property for a left ideal `I` of a semiring `A`: for every left ideal `J`
of `A`, there exists `n ≥ 1` such that `J ⊓ I ^ n ≤ I * J`. -/
def HasRightArtinReesProperty (I : _root_.Ideal A) : Prop :=
  ∀ J : _root_.Ideal A, ∃ n : ℕ, 1 ≤ n ∧ HasRightArtinReesAt I J n

/-- Characterization of `PaperLib.Ideal.HasRightArtinReesProperty` across all left ideals `J` of
`A`. -/
@[grind =]
theorem hasRightArtinReesProperty_iff {I : _root_.Ideal A} :
    HasRightArtinReesProperty I ↔
      ∀ J : _root_.Ideal A, ∃ n : ℕ, 1 ≤ n ∧ J ⊓ I ^ n ≤ I * J :=
  Iff.rfl

/-- Extracts an exponent `n ≥ 1` witnessing `PaperLib.Ideal.HasRightArtinReesAt I J n` from
`PaperLib.Ideal.HasRightArtinReesProperty I`. -/
theorem HasRightArtinReesProperty.exists_hasRightArtinReesAt {I : _root_.Ideal A}
    (hAR : HasRightArtinReesProperty I) (J : _root_.Ideal A) :
    ∃ n : ℕ, 1 ≤ n ∧ HasRightArtinReesAt I J n :=
  hAR J

/-- The zero ideal `⊥` satisfies `PaperLib.Ideal.HasRightArtinReesProperty` over any semiring `A`.
-/
@[simp]
theorem hasRightArtinReesProperty_bot :
    HasRightArtinReesProperty (⊥ : _root_.Ideal A) := fun J ↦ by
  refine ⟨1, le_rfl, ?_⟩
  rw [hasRightArtinReesAt_iff, Submodule.pow_one, inf_bot_eq]
  exact bot_le

/-- The unit ideal `⊤` satisfies `PaperLib.Ideal.HasRightArtinReesProperty` over any semiring `A`.
-/
@[simp]
theorem hasRightArtinReesProperty_top :
    HasRightArtinReesProperty (⊤ : _root_.Ideal A) := fun J ↦ by
  refine ⟨1, le_rfl, ?_⟩
  rw [hasRightArtinReesAt_iff, Submodule.pow_one, inf_top_eq, _root_.Ideal.top_mul]

/-- Artin–Rees intersection stabilization over any semiring `A`: if `I` satisfies
`PaperLib.Ideal.HasRightArtinReesProperty`, then any element `x ∈ J` lying in `⨅ n : ℕ, I ^ n`
belongs to `I * J`. -/
theorem mem_mul_of_hasRightArtinReesProperty_of_mem_iInf_pow {I : _root_.Ideal A}
    (hAR : HasRightArtinReesProperty I) (J : _root_.Ideal A) {x : A} (hxJ : x ∈ J)
    (hxI : x ∈ ⨅ n : ℕ, I ^ n) :
    x ∈ I * J := by
  obtain ⟨n, _, hn⟩ := hAR.exists_hasRightArtinReesAt J
  exact hn.inf_pow_le_mul ⟨hxJ, (Submodule.mem_iInf _).mp hxI n⟩

end Semiring

section CommNoetherian

variable {A : Type*} [CommRing A] [IsNoetherianRing A]

/-- Artin–Rees containment for ideals in a commutative Noetherian ring `A`: for any ideals `I` and
`J` of `A`, there exists `n ≥ 1` such that `J ⊓ I ^ n ≤ I * J`. -/
theorem exists_pow_inf_le_mul (I J : _root_.Ideal A) :
    ∃ n : ℕ, 1 ≤ n ∧ J ⊓ I ^ n ≤ I * J := by
  obtain ⟨k, hk⟩ := _root_.Ideal.exists_pow_inf_eq_pow_smul I J
  refine ⟨k + 1, Nat.le_add_left 1 k, fun x hx ↦ ?_⟩
  have h1 : I ^ (k + 1) • (⊤ : Submodule A A) ⊓ J =
      I ^ (k + 1 - k) • (I ^ k • (⊤ : Submodule A A) ⊓ J) := hk (k + 1) (Nat.le_succ k)
  rw [Nat.add_sub_cancel_left, pow_one] at h1
  have hx' : x ∈ I ^ (k + 1) • (⊤ : Submodule A A) ⊓ J := by
    simpa [_root_.Ideal.mul_top] using And.symm hx
  rw [h1] at hx'
  exact Submodule.smul_mono le_rfl inf_le_right hx'

/-- Every ideal of a commutative Noetherian ring satisfies
`PaperLib.Ideal.HasRightArtinReesProperty`. -/
theorem hasRightArtinReesProperty_of_isNoetherianRing (I : _root_.Ideal A) :
    HasRightArtinReesProperty I :=
  (hasRightArtinReesProperty_iff).mpr (exists_pow_inf_le_mul I)

end CommNoetherian

-- Sanity witnesses on `ℤ` for `PaperLib.Ideal.HasRightArtinReesAt` and
-- `PaperLib.Ideal.HasRightArtinReesProperty`.
example : ¬ HasRightArtinReesAt (_root_.Ideal.span ({(2 : ℤ)} : Set ℤ)) (⊤ : _root_.Ideal ℤ) 0 := by
  rw [hasRightArtinReesAt_zero_iff, _root_.Ideal.mul_top]
  intro htop
  have h1 : (1 : ℤ) ∈ _root_.Ideal.span ({(2 : ℤ)} : Set ℤ) := htop Submodule.mem_top
  rw [_root_.Ideal.mem_span_singleton] at h1
  rcases h1 with ⟨k, hk⟩
  omega

example : HasRightArtinReesProperty (_root_.Ideal.span ({(2 : ℤ)} : Set ℤ)) :=
  hasRightArtinReesProperty_of_isNoetherianRing (_root_.Ideal.span ({(2 : ℤ)} : Set ℤ))

example : HasRightArtinReesAt (_root_.Ideal.span ({(2 : ℤ)} : Set ℤ)) (⊤ : _root_.Ideal ℤ) 1 := by
  rw [hasRightArtinReesAt_iff, Submodule.pow_one, top_inf_eq, _root_.Ideal.mul_top]

end Ideal

/-! ### Noncommutative upper-triangular counterexample in `Module.End ℤ (ℤ × ℤ)` -/

namespace Module.End

private lemma prod_eq_fst_smul_of_snd_eq_zero {p : ℤ × ℤ} (hp : p.2 = 0) :
    p = p.1 • (1, 0) :=
  Prod.ext (by simp only [Prod.smul_fst, smul_eq_mul, mul_one])
    (by simp only [Prod.smul_snd, smul_zero, hp])

/-- The subring of upper-triangular `ℤ`-linear endomorphisms of `ℤ × ℤ` preserving `ℤ × {0}`. -/
@[expose]
def upperTriangularSubring : Subring (_root_.Module.End ℤ (ℤ × ℤ)) where
  carrier := {f | (f (1, 0)).2 = 0}
  mul_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, mul_apply_eq_comp] at hf hg ⊢
    rw [prod_eq_fst_smul_of_snd_eq_zero hg, map_smul, Prod.smul_snd, hf, smul_zero]
  one_mem' := rfl
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply, Prod.snd_add] at hf hg ⊢
    rw [hf, hg, add_zero]
  zero_mem' := rfl
  neg_mem' {f} hf := by
    simp only [Set.mem_ofPred_eq, LinearMap.neg_apply, Prod.snd_neg] at hf ⊢
    rw [hf, neg_zero]

/-- Membership in `PaperLib.Module.End.upperTriangularSubring` holds iff `(f (1, 0)).2 = 0`. -/
@[simp, grind =]
theorem mem_upperTriangularSubring_iff {f : _root_.Module.End ℤ (ℤ × ℤ)} :
    f ∈ upperTriangularSubring ↔ (f (1, 0)).2 = 0 :=
  Iff.rfl

/-- `PaperLib.Module.End.upperTriangularSubring` is a nontrivial ring (`0 ≠ 1`). -/
instance instNontrivialUpperTriangularSubring : Nontrivial upperTriangularSubring :=
  ⟨⟨0, 1, fun h ↦
    one_ne_zero (congrArg (fun f : upperTriangularSubring ↦ (f.val (1, 0)).1) h.symm)⟩⟩

/-- The two-sided ideal of `PaperLib.Module.End.upperTriangularSubring` consisting of
endomorphisms vanishing on `(1, 0)`. -/
@[expose]
def firstRowIdeal : _root_.Ideal upperTriangularSubring where
  carrier := {f | f.val (1, 0) = 0}
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add, LinearMap.add_apply] at hf hg ⊢
    rw [hf, hg, add_zero]
  zero_mem' := rfl
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, mul_apply_eq_comp] at hf ⊢
    rw [hf, map_zero]

/-- Membership in `PaperLib.Module.End.firstRowIdeal` holds iff `f.val (1, 0) = 0`. -/
@[simp, grind =]
theorem mem_firstRowIdeal_iff {f : upperTriangularSubring} :
    f ∈ firstRowIdeal ↔ f.val (1, 0) = 0 :=
  Iff.rfl

/-- In `PaperLib.Module.End.upperTriangularSubring`, the left ideal
`PaperLib.Module.End.firstRowIdeal` is a two-sided ideal. -/
instance instIsTwoSidedFirstRowIdeal : firstRowIdeal.IsTwoSided :=
  ⟨fun {f} g hf ↦ by
    rw [mem_firstRowIdeal_iff] at hf ⊢
    simp only [Subring.coe_mul, mul_apply_eq_comp]
    rw [prod_eq_fst_smul_of_snd_eq_zero g.prop, map_smul, hf, smul_zero]⟩

/-- The strictly upper-triangular left ideal of `PaperLib.Module.End.upperTriangularSubring`
consisting of endomorphisms vanishing on `(1, 0)` with image contained in `ℤ × {0}`. -/
@[expose]
def strictUpperIdeal : _root_.Ideal upperTriangularSubring where
  carrier := {f | f.val (1, 0) = 0 ∧ ∀ p : ℤ × ℤ, (f.val p).2 = 0}
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add, LinearMap.add_apply, Prod.snd_add] at hf hg ⊢
    exact ⟨by rw [hf.1, hg.1, add_zero], fun p ↦ by rw [hf.2 p, hg.2 p, add_zero]⟩
  zero_mem' := ⟨rfl, fun _ ↦ rfl⟩
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, mul_apply_eq_comp] at hf ⊢
    refine ⟨by rw [hf.1, map_zero], fun p ↦ ?_⟩
    rw [prod_eq_fst_smul_of_snd_eq_zero (hf.2 p), map_smul, Prod.smul_snd, c.prop, smul_zero]

/-- Membership in `PaperLib.Module.End.strictUpperIdeal` holds iff `f.val (1, 0) = 0` and
`(f.val p).2 = 0`. -/
@[grind =]
theorem mem_strictUpperIdeal_iff {f : upperTriangularSubring} :
    f ∈ strictUpperIdeal ↔ f.val (1, 0) = 0 ∧ ∀ p : ℤ × ℤ, (f.val p).2 = 0 :=
  Iff.rfl

/-- In `PaperLib.Module.End.upperTriangularSubring`, the product
`firstRowIdeal * strictUpperIdeal` vanishes. -/
theorem firstRowIdeal_mul_strictUpperIdeal_eq_bot :
    firstRowIdeal * strictUpperIdeal = ⊥ := by
  rw [eq_bot_iff, Submodule.mul_le]
  intro g hg f hf
  rw [Submodule.mem_bot]
  apply Subtype.ext
  apply LinearMap.ext
  intro p
  rw [Subring.coe_mul, mul_apply_eq_comp,
    prod_eq_fst_smul_of_snd_eq_zero ((mem_strictUpperIdeal_iff.mp hf).2 p), map_smul,
    mem_firstRowIdeal_iff.mp hg, smul_zero]
  rfl

/-- In `PaperLib.Module.End.upperTriangularSubring`, for every `n : ℕ` the intersection
`strictUpperIdeal ⊓ firstRowIdeal ^ n` is nonzero. -/
theorem strictUpperIdeal_inf_firstRowIdeal_pow_ne_bot (n : ℕ) :
    strictUpperIdeal ⊓ firstRowIdeal ^ n ≠ ⊥ := by
  intro hbot
  let e₂ : upperTriangularSubring := ⟨(LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ), rfl⟩
  let u : upperTriangularSubring := ⟨(LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ), rfl⟩
  have he₂ : e₂ ∈ firstRowIdeal := rfl
  have hue₂ : u * e₂ = u := by
    apply Subtype.ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    rfl
  have hu_pow : ∀ k : ℕ, u ∈ firstRowIdeal ^ k := by
    intro k
    induction k with
    | zero =>
      rw [Submodule.pow_zero, _root_.Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ k ih =>
      rw [← hue₂]
      exact Submodule.mul_mem_mul ih he₂
  have hu_mem : u ∈ (⊥ : _root_.Ideal upperTriangularSubring) := by
    rw [← hbot]
    exact ⟨⟨rfl, fun _ ↦ rfl⟩, hu_pow n⟩
  have hu0 : u = 0 := (Submodule.mem_bot _).mp hu_mem
  exact one_ne_zero (congrArg (fun f : upperTriangularSubring ↦ (f.val (0, 1)).1) hu0)

end Module.End

/-- Counterexample refuting `PaperLib.Ideal.HasRightArtinReesProperty` in general rings: in the
nontrivial noncommutative ring `PaperLib.Module.End.upperTriangularSubring`, the two-sided ideal
`PaperLib.Module.End.firstRowIdeal` does not satisfy `PaperLib.Ideal.HasRightArtinReesProperty`. -/
theorem Ideal.not_hasRightArtinReesProperty_firstRowIdeal :
    ¬ Ideal.HasRightArtinReesProperty Module.End.firstRowIdeal := by
  intro hAR
  obtain ⟨n, _, hn⟩ := hAR.exists_hasRightArtinReesAt Module.End.strictUpperIdeal
  rw [Ideal.hasRightArtinReesAt_iff, Module.End.firstRowIdeal_mul_strictUpperIdeal_eq_bot,
    le_bot_iff] at hn
  exact Module.End.strictUpperIdeal_inf_firstRowIdeal_pow_ne_bot n hn

/-! ### Multiplicative submonoid `Ideal.oneAdd I` and Artin–Rees Ore cancellation -/

namespace Submonoid

/-- If a submonoid `S` of a monoid `M` is contained in `Submonoid.center M`, then `S.op` is
contained in `Submonoid.center Mᵐᵒᵖ`. -/
theorem op_le_center_of_le_center {M : Type*} [Monoid M] {S : _root_.Submonoid M}
    (hS : S ≤ _root_.Submonoid.center M) :
    S.op ≤ _root_.Submonoid.center Mᵐᵒᵖ := fun s hs ↦
  _root_.Submonoid.mem_center_iff.mpr fun a ↦ MulOpposite.unop_injective <| by
    change s.unop * a.unop = a.unop * s.unop
    exact (_root_.Submonoid.mem_center_iff.mp (hS (_root_.Submonoid.mem_op.mp hs)) a.unop).symm

end Submonoid

namespace Ideal

section Semiring

variable {B : Type*} [Semiring B]

/-- For any element `x ∈ I`, `1 + x` belongs to `Ideal.oneAdd I`. -/
theorem one_add_mem_oneAdd (I : _root_.Ideal B) {x : B} (hx : x ∈ I) :
    1 + x ∈ I.oneAdd :=
  (_root_.Ideal.mem_oneAdd I).mpr ⟨x, hx, rfl⟩

/-- Inclusion of ideals `I ≤ J` over any semiring `B` induces inclusion of `Ideal.oneAdd`
submonoids. -/
@[scoped gcongr]
theorem oneAdd_mono {I J : _root_.Ideal B} (hIJ : I ≤ J) :
    I.oneAdd ≤ J.oneAdd := by
  intro s hs
  rcases (_root_.Ideal.mem_oneAdd I).mp hs with ⟨x, hx, rfl⟩
  exact (_root_.Ideal.mem_oneAdd J).mpr ⟨x, hIJ hx, rfl⟩

/-- The `1 + I` submonoid attached to `⊥` is the trivial submonoid `⊥`. -/
@[scoped simp, scoped grind =]
theorem oneAdd_bot :
    (⊥ : _root_.Ideal B).oneAdd = ⊥ := by
  ext s
  simp [_root_.Submonoid.mem_bot]

end Semiring

section Ring

variable {A : Type*} [Ring A]

/-- Because an ideal `I` of a ring `A` is closed under negation, the underlying set of
`Ideal.oneAdd I` equals `{s : A | ∃ x ∈ I, 1 - x = s}`. -/
theorem coe_oneAdd_eq_one_sub (I : _root_.Ideal A) :
    (I.oneAdd : Set A) = {s : A | ∃ x ∈ I, 1 - x = s} := by
  ext s
  simp only [SetLike.mem_coe, _root_.Ideal.mem_oneAdd, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-x, I.neg_mem hx, by abel⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-x, I.neg_mem hx, by abel⟩

/-- For any element `x ∈ I` in a ring `A`, `1 - x` belongs to `Ideal.oneAdd I`. -/
theorem one_sub_mem_oneAdd (I : _root_.Ideal A) {x : A} (hx : x ∈ I) :
    1 - x ∈ I.oneAdd :=
  (_root_.Ideal.mem_oneAdd I).mpr ⟨-x, I.neg_mem hx, sub_eq_add_neg 1 x⟩

/-- For any `x ∈ I` and `a : A` in a ring `A`, `1 - a * x` belongs to `Ideal.oneAdd I`. -/
theorem one_sub_mul_mem_oneAdd (I : _root_.Ideal A) {x : A} (hx : x ∈ I) (a : A) :
    1 - a * x ∈ I.oneAdd :=
  one_sub_mem_oneAdd I (I.mul_mem_left a hx)

/-- In a ring `A`, the `1 + I` submonoid attached to `⊤` is the whole submonoid `⊤`. -/
@[scoped simp, scoped grind =]
theorem oneAdd_top :
    (⊤ : _root_.Ideal A).oneAdd = ⊤ := by
  ext s
  rw [_root_.Ideal.mem_oneAdd_iff_sub_one_mem]
  simp only [Submodule.mem_top, _root_.Submonoid.mem_top]

/-- Over any ring `A` and ideal `I`, if `d * s = 0` for some `s ∈ Ideal.oneAdd I`, then
`d ∈ ⨅ n : ℕ, I ^ n`. -/
theorem mem_iInf_pow_of_mul_oneAdd_eq_zero {I : _root_.Ideal A} {d s : A} (hs : s ∈ I.oneAdd)
    (hds : d * s = 0) :
    d ∈ ⨅ n : ℕ, I ^ n := by
  rcases (_root_.Ideal.mem_oneAdd I).mp hs with ⟨x, hx, rfl⟩
  have h1 : d + d * x = 0 := by
    calc d + d * x = d * 1 + d * x := by rw [mul_one]
      _ = d * (1 + x) := (mul_add d 1 x).symm
      _ = 0 := hds
  have hdx : d = d * (-x) := by
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left h1
  have hpow : ∀ k : ℕ, d = d * (-x) ^ k := by
    intro k
    induction k with
    | zero => simp only [pow_zero, mul_one]
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ← ih]
      exact hdx
  refine (Submodule.mem_iInf _).mpr fun n ↦ ?_
  cases n with
  | zero =>
    rw [Submodule.pow_zero, _root_.Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ n =>
    rw [hpow (n + 1)]
    exact (I ^ (n + 1)).mul_mem_left d (_root_.Ideal.pow_mem_pow (I.neg_mem hx) (n + 1))

/-- Artin–Rees left annihilator in `Ideal.oneAdd I`: over any ring `A` and two-sided ideal `I`
satisfying `PaperLib.Ideal.HasRightArtinReesProperty`, if `x ∈ ⨅ n : ℕ, I ^ n`, then there exists
`s ∈ Ideal.oneAdd I` such that `s * x = 0`. -/
theorem exists_oneAdd_mul_eq_zero_of_hasRightArtinReesProperty {I : _root_.Ideal A} [I.IsTwoSided]
    (hAR : HasRightArtinReesProperty I) {x : A} (hxI : x ∈ ⨅ n : ℕ, I ^ n) :
    ∃ s ∈ I.oneAdd, s * x = 0 := by
  have hx : x ∈ I * _root_.Ideal.span ({x} : Set A) :=
    mem_mul_of_hasRightArtinReesProperty_of_mem_iInf_pow hAR (_root_.Ideal.span ({x} : Set A))
      (_root_.Ideal.subset_span (Set.mem_singleton x)) hxI
  let K : _root_.Ideal A :=
    { carrier := {y : A | ∃ r ∈ I, y = r * x}
      add_mem' := by
        rintro a b ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
        exact ⟨r₁ + r₂, I.add_mem hr₁ hr₂, (add_mul r₁ r₂ x).symm⟩
      zero_mem' := ⟨0, I.zero_mem, (zero_mul x).symm⟩
      smul_mem' := by
        rintro c a ⟨r, hr, rfl⟩
        exact ⟨c * r, I.mul_mem_left c hr, (mul_assoc c r x).symm⟩ }
  have hle : I * _root_.Ideal.span ({x} : Set A) ≤ K := by
    rw [Submodule.mul_le]
    intro b hb a ha
    rw [Submodule.mem_span_singleton] at ha
    rcases ha with ⟨c, rfl⟩
    refine ⟨b * c, I.mul_mem_right c hb, ?_⟩
    rw [smul_eq_mul, mul_assoc]
  rcases hle hx with ⟨r, hr, hrx⟩
  refine ⟨1 - r, one_sub_mem_oneAdd I hr, ?_⟩
  calc (1 - r) * x = x - r * x := by rw [sub_mul, one_mul]
    _ = 0 := sub_eq_zero.mpr hrx

/-- Right Ore cancellation for `Ideal.oneAdd I` over any ring `A` and two-sided ideal `I`
satisfying `PaperLib.Ideal.HasRightArtinReesProperty`: whenever `r₁ * s = r₂ * s` with
`s : Ideal.oneAdd I`, there exists `s' : Ideal.oneAdd I` such that `s' * r₁ = s' * r₂`. -/
theorem ore_right_cancel_oneAdd_of_hasRightArtinReesProperty {I : _root_.Ideal A} [I.IsTwoSided]
    (hAR : HasRightArtinReesProperty I) {r₁ r₂ : A} (s : I.oneAdd)
    (h : r₁ * (s : A) = r₂ * (s : A)) :
    ∃ s' : I.oneAdd, (s' : A) * r₁ = (s' : A) * r₂ := by
  have hds : (r₁ - r₂) * (s : A) = 0 := by rw [sub_mul, sub_eq_zero, h]
  obtain ⟨s', hs', hs'0⟩ :=
    exists_oneAdd_mul_eq_zero_of_hasRightArtinReesProperty hAR
      (mem_iInf_pow_of_mul_oneAdd_eq_zero s.prop hds)
  exact ⟨⟨s', hs'⟩, sub_eq_zero.mp (by rw [← mul_sub, hs'0])⟩

end Ring

section Central

variable {A : Type*} [Semiring A]

/-- If every element of an ideal `I` of a semiring `A` commutes with all elements of `A`, then
`Ideal.oneAdd I` is contained in `Submonoid.center A`. -/
theorem oneAdd_le_center_of_central {I : _root_.Ideal A}
    (hcentral : ∀ x ∈ I, ∀ a : A, x * a = a * x) :
    I.oneAdd ≤ _root_.Submonoid.center A := by
  intro s hs
  rcases (_root_.Ideal.mem_oneAdd I).mp hs with ⟨x, hx, rfl⟩
  refine _root_.Submonoid.mem_center_iff.mpr fun a ↦ ?_
  rw [mul_add, mul_one, add_mul, one_mul, hcentral x hx a]

/-- If every element of an ideal `I` of a semiring `A` commutes with all elements of `A`, then
`(Ideal.oneAdd I).op` is contained in `Submonoid.center Aᵐᵒᵖ`. -/
theorem op_oneAdd_le_center_of_central {I : _root_.Ideal A}
    (hcentral : ∀ x ∈ I, ∀ a : A, x * a = a * x) :
    I.oneAdd.op ≤ _root_.Submonoid.center Aᵐᵒᵖ :=
  Submonoid.op_le_center_of_le_center (oneAdd_le_center_of_central hcentral)

end Central

end Ideal

/-! ### Central and commutative `OreSet` structures and `1 + I` Ore localizations -/

namespace OreLocalization

section Central

variable {A : Type*} [Semiring A]

/-- Constructive left `OreLocalization.OreSet` structure on `Ideal.oneAdd I` for a central ideal
`I` of a semiring `A`, built via `OreLocalization.oreSetOfLeCenter`. -/
@[expose, instance_reducible]
def oreSetOneAddOfCentral (I : _root_.Ideal A) (hcentral : ∀ x ∈ I, ∀ a : A, x * a = a * x) :
    _root_.OreLocalization.OreSet I.oneAdd :=
  _root_.OreLocalization.oreSetOfLeCenter (Ideal.oneAdd_le_center_of_central hcentral)

/-- Constructive left `OreLocalization.OreSet` structure on `(Ideal.oneAdd I).op` in `Aᵐᵒᵖ` for a
central ideal `I` of a semiring `A`, witnessing the right Ore denominator set condition for
`Ideal.oneAdd I` via `OreLocalization.oreSetOfLeCenter`. -/
@[expose, instance_reducible]
def oreSetOpOneAddOfCentral (I : _root_.Ideal A) (hcentral : ∀ x ∈ I, ∀ a : A, x * a = a * x) :
    _root_.OreLocalization.OreSet I.oneAdd.op :=
  _root_.OreLocalization.oreSetOfLeCenter (Ideal.op_oneAdd_le_center_of_central hcentral)

/-- Constructive left `OreLocalization.OreSet` structure on `(S.map (algebraMap R A)).op` in
`Aᵐᵒᵖ` for any submonoid `S` of a commutative semiring `R` (in particular `S = Ideal.oneAdd I₀`). -/
@[expose, instance_reducible]
def oreSetOpMapAlgebraMap {R : Type*} [CommSemiring R] [Algebra R A] (S : _root_.Submonoid R) :
    _root_.OreLocalization.OreSet (S.map (algebraMap R A).toMonoidHom).op :=
  _root_.OreLocalization.oreSetOfLeCenter
    (Submonoid.op_le_center_of_le_center (_root_.Submonoid.map_algebraMap_le_center S))

end Central

section Ring

variable {A : Type*} [Ring A]

/-- In `A[(Ideal.oneAdd I)⁻¹]` over any ring `A` and two-sided ideal `I` satisfying
`PaperLib.Ideal.HasRightArtinReesProperty`, every element `x ∈ ⨅ n : ℕ, I ^ n` satisfies
`x /ₒ s = 0` for every denominator `s : Ideal.oneAdd I`. -/
theorem oreDiv_eq_zero_of_hasRightArtinReesProperty {I : _root_.Ideal A} [I.IsTwoSided]
    [_root_.OreLocalization.OreSet I.oneAdd] (hAR : Ideal.HasRightArtinReesProperty I) {x : A}
    (hxI : x ∈ ⨅ n : ℕ, I ^ n) (s : I.oneAdd) :
    (x /ₒ s : A[I.oneAdd⁻¹]) = 0 := by
  obtain ⟨u, hu, hux⟩ := Ideal.exists_oneAdd_mul_eq_zero_of_hasRightArtinReesProperty hAR hxI
  rw [_root_.OreLocalization.zero_def, _root_.OreLocalization.oreDiv_eq_iff]
  refine ⟨⟨u, hu⟩ * s, u, ?_, by simp only [_root_.Submonoid.coe_mul, _root_.Submonoid.coe_one,
    mul_one]⟩
  simp only [_root_.Submonoid.smul_def, smul_eq_mul, _root_.Submonoid.coe_mul, mul_zero, hux]

/-- In `A[(Ideal.oneAdd I)⁻¹]` over any ring `A` and two-sided ideal `I` satisfying
`PaperLib.Ideal.HasRightArtinReesProperty`, every element `x ∈ ⨅ n : ℕ, I ^ n` maps to `0` under
`OreLocalization.numeratorRingHom`. -/
theorem numeratorRingHom_eq_zero_of_hasRightArtinReesProperty {I : _root_.Ideal A} [I.IsTwoSided]
    [_root_.OreLocalization.OreSet I.oneAdd] (hAR : Ideal.HasRightArtinReesProperty I) {x : A}
    (hxI : x ∈ ⨅ n : ℕ, I ^ n) :
    (_root_.OreLocalization.numeratorRingHom x : A[I.oneAdd⁻¹]) = 0 :=
  oreDiv_eq_zero_of_hasRightArtinReesProperty hAR hxI 1

/-- In `A[(Ideal.oneAdd I)⁻¹]` over any semiring `B`, for every `x ∈ I`, the image of `1 + x`
under `OreLocalization.numeratorRingHom` is a unit. -/
theorem isUnit_numeratorRingHom_one_add_of_mem {B : Type*} [Semiring B] (I : _root_.Ideal B)
    [_root_.OreLocalization.OreSet I.oneAdd] {x : B} (hx : x ∈ I) :
    IsUnit (_root_.OreLocalization.numeratorRingHom (1 + x) : B[I.oneAdd⁻¹]) :=
  ⟨_root_.OreLocalization.numeratorUnit ⟨1 + x, Ideal.one_add_mem_oneAdd I hx⟩, rfl⟩

/-- Over any ring `A`, if `I ≠ ⊤` is a proper ideal with an `OreLocalization.OreSet` instance on
`Ideal.oneAdd I`, then `A[(Ideal.oneAdd I)⁻¹]` is nontrivial. -/
theorem nontrivial_oneAdd_of_ne_top {I : _root_.Ideal A} [_root_.OreLocalization.OreSet I.oneAdd]
    (hI : I ≠ ⊤) :
    Nontrivial (A[I.oneAdd⁻¹]) :=
  _root_.OreLocalization.nontrivial_iff.mpr (_root_.Ideal.zero_notMem_oneAdd_of_ne_top hI)

end Ring

section CommRing

variable {A : Type*} [CommRing A]

/- Scoped instances `instOreSetOneAdd` and `instOreSetOpOneAdd` are indexed by the concrete
submonoids `Ideal.oneAdd I` and `(Ideal.oneAdd I).op` over `[CommRing A]`, and agree
definitionally in `oreNum`/`oreDenom` with `OreLocalization.oreSetComm`. -/
/-- Left `OreLocalization.OreSet` instance for `Ideal.oneAdd I` over a commutative ring `A`
(scoped in `PaperLib.OreLocalization`). -/
@[instance_reducible]
scoped instance instOreSetOneAdd (I : _root_.Ideal A) : _root_.OreLocalization.OreSet I.oneAdd :=
  oreSetOneAddOfCentral I fun x _ a ↦ mul_comm x a

/-- Right Ore denominator set instance (`OreLocalization.OreSet` on `(Ideal.oneAdd I).op` in
`Aᵐᵒᵖ`) for `Ideal.oneAdd I` over a commutative ring `A` (scoped in `PaperLib.OreLocalization`). -/
@[instance_reducible]
scoped instance instOreSetOpOneAdd (I : _root_.Ideal A) :
    _root_.OreLocalization.OreSet I.oneAdd.op :=
  oreSetOpOneAddOfCentral I fun x _ a ↦ mul_comm x a

/-- `IsLocalization` structure on `A[(Ideal.oneAdd I)⁻¹]` at `Ideal.oneAdd I` over a commutative
ring `A` with respect to any `OreLocalization.OreSet I.oneAdd` instance. -/
theorem isLocalization_oneAdd (I : _root_.Ideal A) [_root_.OreLocalization.OreSet I.oneAdd] :
    IsLocalization I.oneAdd (A[I.oneAdd⁻¹]) := by
  rw [isLocalization_iff]
  refine ⟨fun s ↦ ⟨_root_.OreLocalization.numeratorUnit s, rfl⟩, fun z ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · induction z using _root_.OreLocalization.ind with | _ r s =>
    refine ⟨⟨r, s⟩, ?_⟩
    change (r /ₒ s) * ((s : A) /ₒ (1 : I.oneAdd)) = r /ₒ (1 : I.oneAdd)
    rw [mul_comm, ← _root_.OreLocalization.numeratorRingHom_apply,
      _root_.OreLocalization.numeratorRingHom_apply, _root_.OreLocalization.mul_cancel]
  · change (x /ₒ (1 : I.oneAdd)) = (y /ₒ (1 : I.oneAdd)) at hxy
    rw [_root_.OreLocalization.oreDiv_eq_iff] at hxy
    rcases hxy with ⟨u, v, hr, hs⟩
    simp only [_root_.Submonoid.smul_def, smul_eq_mul, _root_.Submonoid.coe_one,
      mul_one] at hr hs
    exact ⟨u, by rw [← hs] at hr; exact hr.symm⟩

/-- Canonical `A`-algebra equivalence `A[(Ideal.oneAdd I)⁻¹] ≃ₐ[A] Localization (Ideal.oneAdd I)`
over a commutative ring `A`. -/
noncomputable def oreLocalizationOneAddAlgEquiv (I : _root_.Ideal A)
    [_root_.OreLocalization.OreSet I.oneAdd] :
    A[I.oneAdd⁻¹] ≃ₐ[A] Localization I.oneAdd :=
  have : IsLocalization I.oneAdd (A[I.oneAdd⁻¹]) := isLocalization_oneAdd I
  IsLocalization.algEquiv I.oneAdd (A[I.oneAdd⁻¹]) (Localization I.oneAdd)

/-- Evaluation of `PaperLib.OreLocalization.oreLocalizationOneAddAlgEquiv` on an Ore fraction
`r /ₒ s`. -/
@[simp, grind =]
theorem oreLocalizationOneAddAlgEquiv_apply (I : _root_.Ideal A)
    [_root_.OreLocalization.OreSet I.oneAdd] (r : A) (s : I.oneAdd) :
    oreLocalizationOneAddAlgEquiv I (r /ₒ s) = Localization.mk r s := by
  have : IsLocalization I.oneAdd (A[I.oneAdd⁻¹]) := isLocalization_oneAdd I
  refine (IsLocalization.map_units (Localization I.oneAdd) s).mul_right_inj.mp ?_
  have h1 : algebraMap A (A[I.oneAdd⁻¹]) (s : A) * (r /ₒ s) = algebraMap A (A[I.oneAdd⁻¹]) r :=
    _root_.OreLocalization.mul_cancel
  calc algebraMap A (Localization I.oneAdd) (s : A) * oreLocalizationOneAddAlgEquiv I (r /ₒ s)
      = oreLocalizationOneAddAlgEquiv I (algebraMap A (A[I.oneAdd⁻¹]) (s : A) * (r /ₒ s)) := by
          rw [map_mul, AlgEquiv.commutes]
    _ = algebraMap A (Localization I.oneAdd) r := by
          rw [h1, AlgEquiv.commutes]
    _ = algebraMap A (Localization I.oneAdd) (s : A) * Localization.mk r s := by
          rw [Localization.mk_eq_mk', IsLocalization.mk'_spec']

/-- Inverse evaluation of `PaperLib.OreLocalization.oreLocalizationOneAddAlgEquiv` on
`Localization.mk`. -/
@[simp, grind =]
theorem oreLocalizationOneAddAlgEquiv_symm_apply (I : _root_.Ideal A)
    [_root_.OreLocalization.OreSet I.oneAdd] (r : A) (s : I.oneAdd) :
    (oreLocalizationOneAddAlgEquiv I).symm (Localization.mk r s) = r /ₒ s :=
  (oreLocalizationOneAddAlgEquiv I).injective <| by
    rw [AlgEquiv.apply_symm_apply, oreLocalizationOneAddAlgEquiv_apply]

/-- Canonical ring equivalence `A[(Ideal.oneAdd I)⁻¹] ≃+* Localization (Ideal.oneAdd I)` over a
commutative ring `A`. -/
noncomputable def oreLocalizationOneAddRingEquiv (I : _root_.Ideal A)
    [_root_.OreLocalization.OreSet I.oneAdd] :
    A[I.oneAdd⁻¹] ≃+* Localization I.oneAdd :=
  (oreLocalizationOneAddAlgEquiv I).toRingEquiv

/-- Evaluation of `PaperLib.OreLocalization.oreLocalizationOneAddRingEquiv` on `r /ₒ s`. -/
@[simp, grind =]
theorem oreLocalizationOneAddRingEquiv_apply (I : _root_.Ideal A)
    [_root_.OreLocalization.OreSet I.oneAdd] (r : A) (s : I.oneAdd) :
    oreLocalizationOneAddRingEquiv I (r /ₒ s) = Localization.mk r s :=
  oreLocalizationOneAddAlgEquiv_apply I r s

/-- Inverse evaluation of `PaperLib.OreLocalization.oreLocalizationOneAddRingEquiv` on
`Localization.mk`. -/
@[simp, grind =]
theorem oreLocalizationOneAddRingEquiv_symm_apply (I : _root_.Ideal A)
    [_root_.OreLocalization.OreSet I.oneAdd] (r : A) (s : I.oneAdd) :
    (oreLocalizationOneAddRingEquiv I).symm (Localization.mk r s) = r /ₒ s :=
  oreLocalizationOneAddAlgEquiv_symm_apply I r s

/-- Compatibility of `PaperLib.OreLocalization.oreLocalizationOneAddRingEquiv` with `algebraMap`. -/
theorem oreLocalizationOneAddRingEquiv_algebraMap (I : _root_.Ideal A)
    [_root_.OreLocalization.OreSet I.oneAdd] (a : A) :
    oreLocalizationOneAddRingEquiv I (algebraMap A (A[I.oneAdd⁻¹]) a) =
      algebraMap A (Localization I.oneAdd) a :=
  (oreLocalizationOneAddAlgEquiv I).commutes a

/-- Compatibility of `(PaperLib.OreLocalization.oreLocalizationOneAddRingEquiv I).symm` with
`algebraMap`. -/
theorem oreLocalizationOneAddRingEquiv_symm_algebraMap (I : _root_.Ideal A)
    [_root_.OreLocalization.OreSet I.oneAdd] (a : A) :
    (oreLocalizationOneAddRingEquiv I).symm (algebraMap A (Localization I.oneAdd) a) =
      algebraMap A (A[I.oneAdd⁻¹]) a :=
  (oreLocalizationOneAddAlgEquiv I).symm.commutes a

end CommRing

end OreLocalization

end PaperLib
