module

public import PaperLib.SetTheory.Game.SurrealOmegaExp
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.RingTheory.HahnSeries.Lex
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.Algebra.Order.Group.Synonym

import Mathlib.Tactic.Linarith

/-!
# Universe-Bounded Surreal Hahn Series

This module defines the universe-`u` small-support Hahn field `SurrealHahnSeries.{u}` with real
coefficients and reverse-well-ordered exponents in `SetTheory.Surreal.{u}`, equips it with its
linearly ordered field structure, and develops its coefficient, upper-exponent truncation, and
ordinal support order-type API.

## Main definitions

* `PaperLib.SetTheory.Surreal.SurrealHahnSeries`: universe-`u` small-support surreal Hahn series.
* `PaperLib.SetTheory.Surreal.SurrealHahnSeries.single`: monomial surreal Hahn series.
* `PaperLib.SetTheory.Surreal.SurrealHahnSeries.coeff`: real coefficient at a surreal exponent.
* `PaperLib.SetTheory.Surreal.SurrealHahnSeries.truncGT`: truncation above `y`.
* `PaperLib.SetTheory.Surreal.SurrealHahnSeries.ordType`: ordinal order-type of the support.

## Main results

* `PaperLib.SetTheory.Surreal.SurrealHahnSeries.instField`,
  `PaperLib.SetTheory.Surreal.SurrealHahnSeries.instLinearOrder`,
  `PaperLib.SetTheory.Surreal.SurrealHahnSeries.instIsStrictOrderedRing`: ordered field instances.
* `PaperLib.SetTheory.Surreal.SurrealHahnSeries.ordType_truncGT_lt`: strict decrease of support
  order-type under truncation at a support element.

## References

* [J. H. Conway, *On Numbers and Games*][conway2001]
* [H. Gonshor, *An Introduction to the Theory of Surreal Numbers*][gonshor1986]
* [L. van den Dries and P. Ehrlich, *Fields of surreal numbers and exponentiation*][vandendries2001]
-/

public section

open Order Set
open scoped Ordinal

universe u

namespace PaperLib.SetTheory.Surreal

/-! ### 1. Smallness Closure for Hahn Series Supports -/

private theorem small_of_subset {α : Type*} {s t : Set α} (hst : s ⊆ t) [Small.{u} t] :
    Small.{u} s :=
  small_of_injective (Set.inclusion_injective hst)

private theorem small_empty_set {α : Type*} : Small.{u} (∅ : Set α) :=
  small_of_injective (f := fun (x : ↥(∅ : Set α)) ↦ (False.elim x.2 : PEmpty.{u + 1}))
    (fun x ↦ False.elim x.2)

private theorem small_singleton_set {α : Type*} (a : α) : Small.{u} ({a} : Set α) :=
  small_of_injective (f := fun (_ : ↥({a} : Set α)) ↦ ULift.up.{u} ())
    (fun x y _ ↦ Subtype.ext (x.2.trans y.2.symm))

private theorem small_union_set {α : Type*} {s t : Set α} [Small.{u} s] [Small.{u} t] :
    Small.{u} (s ∪ t : Set α) := by
  classical
  refine small_of_injective
    (f := fun x : ↥(s ∪ t : Set α) ↦
      if hs : x.1 ∈ s then Sum.inl (equivShrink s ⟨x.1, hs⟩)
      else Sum.inr (equivShrink t ⟨x.1, x.2.resolve_left hs⟩)) ?_
  intro x y hxy
  dsimp only at hxy
  by_cases hx : x.1 ∈ s <;> by_cases hy : y.1 ∈ s <;>
    simp only [hx, hy, ↓reduceDIte] at hxy
  · have h := (equivShrink s).injective (Sum.inl.inj hxy)
    exact Subtype.ext (Subtype.mk.inj h)
  · cases hxy
  · cases hxy
  · have h := (equivShrink t).injective (Sum.inr.inj hxy)
    exact Subtype.ext (Subtype.mk.inj h)

private theorem small_iUnion_nat {α : Type*} (S : ℕ → Set α) (hS : ∀ n, Small.{u} (S n)) :
    Small.{u} (⋃ n : ℕ, S n) := by
  have := hS
  let T : Set α := Set.range
    (fun p : Σ n : ULift.{u} ℕ, Shrink.{u} (S n.down) ↦
      ((equivShrink (S p.1.down)).symm p.2).1)
  have : Small.{u} T := small_range _
  refine small_of_subset (t := T) ?_
  intro a ha
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
  exact ⟨⟨ULift.up n, equivShrink (S n) ⟨a, hn⟩⟩, by simp⟩

private theorem hahn_small_zero :
    Small.{u} (0 : HahnSeries (OrderDual _root_.SetTheory.Surreal.{u}) ℝ).support := by
  rw [HahnSeries.support_zero]; exact small_empty_set

private theorem hahn_small_single (a : OrderDual _root_.SetTheory.Surreal.{u}) (r : ℝ) :
    Small.{u} (HahnSeries.single a r).support := by
  have : Small.{u} ({a} : Set _) := small_singleton_set a
  exact small_of_subset HahnSeries.support_single_subset

private theorem hahn_small_one :
    Small.{u} (1 : HahnSeries (OrderDual _root_.SetTheory.Surreal.{u}) ℝ).support :=
  hahn_small_single 0 1

private theorem hahn_small_add {x y : HahnSeries (OrderDual _root_.SetTheory.Surreal.{u}) ℝ}
    (hx : Small.{u} x.support) (hy : Small.{u} y.support) :
    Small.{u} (x + y).support := by
  have := hx; have := hy
  have : Small.{u} (x.support ∪ y.support : Set _) := small_union_set
  exact small_of_subset (HahnSeries.support_add_subset x y)

private theorem hahn_small_neg {x : HahnSeries (OrderDual _root_.SetTheory.Surreal.{u}) ℝ}
    (hx : Small.{u} x.support) : Small.{u} (-x).support := by
  have := hx
  exact small_of_subset (HahnSeries.support_neg_subset x)

private theorem hahn_small_sub {x y : HahnSeries (OrderDual _root_.SetTheory.Surreal.{u}) ℝ}
    (hx : Small.{u} x.support) (hy : Small.{u} y.support) :
    Small.{u} (x - y).support := by
  have := hx; have := hy
  have : Small.{u} (x.support ∪ y.support : Set _) := small_union_set
  exact small_of_subset (HahnSeries.support_sub_subset x y)

private theorem hahn_small_smul {M : Type*} [SMulZeroClass M ℝ] (m : M)
    {x : HahnSeries (OrderDual _root_.SetTheory.Surreal.{u}) ℝ}
    (hx : Small.{u} x.support) : Small.{u} (m • x).support := by
  have := hx
  exact small_of_subset (HahnSeries.support_smul_subset m x)

private theorem hahn_small_mul {x y : HahnSeries (OrderDual _root_.SetTheory.Surreal.{u}) ℝ}
    (hx : Small.{u} x.support) (hy : Small.{u} y.support) :
    Small.{u} (x * y).support := by
  have := hx; have := hy
  let T : Set (OrderDual _root_.SetTheory.Surreal.{u}) := Set.range
    (fun p : Shrink.{u} x.support × Shrink.{u} y.support ↦
      ((equivShrink x.support).symm p.1).1 + ((equivShrink y.support).symm p.2).1)
  have : Small.{u} T := small_range _
  refine small_of_subset (t := T) fun g hg ↦ ?_
  obtain ⟨i, hi, j, hj, rfl⟩ := HahnSeries.support_mul_subset hg
  exact ⟨(equivShrink x.support ⟨i, hi⟩, equivShrink y.support ⟨j, hj⟩), by simp⟩

private theorem hahn_small_pow {x : HahnSeries (OrderDual _root_.SetTheory.Surreal.{u}) ℝ}
    (hx : Small.{u} x.support) : ∀ n : ℕ, Small.{u} (x ^ n).support
  | 0 => by rw [pow_zero]; exact hahn_small_one
  | n + 1 => by rw [pow_succ]; exact hahn_small_mul (hahn_small_pow hx n) hx

private theorem hahn_small_inv {x : HahnSeries (OrderDual _root_.SetTheory.Surreal.{u}) ℝ}
    (hx : Small.{u} x.support) : Small.{u} x⁻¹.support := by
  rw [HahnSeries.inv_def]
  let z := 1 - HahnSeries.single (-x.order) x.leadingCoeff⁻¹ * x
  have hz : Small.{u} z.support :=
    hahn_small_sub hahn_small_one (hahn_small_mul (hahn_small_single _ _) hx)
  have hpow : ∀ n : ℕ, Small.{u} (HahnSeries.SummableFamily.powers z n).support := fun n ↦ by
    change Small.{u} ((if 0 < z.orderTop then z else 0) ^ n).support
    split_ifs
    · exact hahn_small_pow hz n
    · exact hahn_small_pow hahn_small_zero n
  have : Small.{u} (⋃ n : ℕ, (HahnSeries.SummableFamily.powers z n).support) :=
    small_iUnion_nat _ hpow
  have hhsum : Small.{u} (HahnSeries.SummableFamily.powers z).hsum.support :=
    small_of_subset HahnSeries.SummableFamily.support_hsum_subset
  exact hahn_small_mul (hahn_small_single _ _) hhsum

private theorem hahn_small_zpow {x : HahnSeries (OrderDual _root_.SetTheory.Surreal.{u}) ℝ}
    (hx : Small.{u} x.support) : ∀ z : ℤ, Small.{u} (x ^ z).support
  | Int.ofNat n => by
    change Small.{u} (x ^ (n : ℤ)).support
    rw [zpow_natCast]; exact hahn_small_pow hx n
  | Int.negSucc n => by rw [zpow_negSucc]; exact hahn_small_inv (hahn_small_pow hx (n + 1))

/-! ### 2. Carrier, Ordered Field Instances, and Truncation / Order-Type API -/

/-- A universe-`u` surreal Hahn series with real coefficients and `u`-small reverse-well-ordered
support in `SetTheory.Surreal.{u}` (represented as well-founded support in `(Surreal.{u})ᵒᵈ`). -/
@[ext]
structure SurrealHahnSeries : Type (u + 1) where
  /-- Underlying lexicographically ordered Hahn series over `(SetTheory.Surreal.{u})ᵒᵈ`. -/
  toLex : Lex (HahnSeries (OrderDual _root_.SetTheory.Surreal.{u}) ℝ)
  /-- Universe `u`-smallness of the support. -/
  small_support : Small.{u} (ofLex toLex).support

namespace SurrealHahnSeries

/-- Monomial surreal Hahn series `single y r` with real coefficient `r` at surreal exponent `y`. -/
noncomputable def single (y : _root_.SetTheory.Surreal.{u}) (r : ℝ) :
    SurrealHahnSeries.{u} where
  toLex := _root_.toLex (HahnSeries.single (OrderDual.toDual y) r)
  small_support := by exact hahn_small_single (OrderDual.toDual y) r

/-- Projection of `single y r` to the ambient lexicographic Hahn series. -/
@[simp]
theorem toLex_single (y : _root_.SetTheory.Surreal.{u}) (r : ℝ) :
    (single y r).toLex = _root_.toLex (HahnSeries.single (OrderDual.toDual y) r) := by rfl

/-- Real scalar multiplication on universe-small surreal Hahn series. -/
noncomputable instance instSMulReal : SMul ℝ SurrealHahnSeries.{u} :=
  ⟨fun r f ↦ ⟨_root_.toLex (r • ofLex f.toLex), by exact hahn_small_smul r f.small_support⟩⟩

/-- Field structure on universe-small surreal Hahn series. -/
noncomputable instance instField : Field SurrealHahnSeries.{u} :=
  let D := SurrealHahnSeries.{u}
  let _ : Zero D := ⟨⟨0, by exact hahn_small_zero⟩⟩
  let _ : One D := ⟨⟨1, by exact hahn_small_one⟩⟩
  let _ : Add D :=
    ⟨fun f g ↦ ⟨f.toLex + g.toLex, by exact hahn_small_add f.small_support g.small_support⟩⟩
  let _ : Neg D := ⟨fun f ↦ ⟨-f.toLex, by exact hahn_small_neg f.small_support⟩⟩
  let _ : Sub D :=
    ⟨fun f g ↦ ⟨f.toLex - g.toLex, by exact hahn_small_sub f.small_support g.small_support⟩⟩
  let _ : Mul D :=
    ⟨fun f g ↦ ⟨f.toLex * g.toLex, by exact hahn_small_mul f.small_support g.small_support⟩⟩
  let _ : Inv D := ⟨fun f ↦ ⟨f.toLex⁻¹, by exact hahn_small_inv f.small_support⟩⟩
  let _ : Div D := ⟨fun f g ↦ ⟨f.toLex / g.toLex, by
    change Small.{u} (ofLex f.toLex / ofLex g.toLex).support
    rw [div_eq_mul_inv]
    exact hahn_small_mul f.small_support (hahn_small_inv g.small_support)⟩⟩
  let _ : SMul ℕ D := ⟨fun n f ↦ ⟨n • f.toLex, by exact hahn_small_smul n f.small_support⟩⟩
  let _ : SMul ℤ D := ⟨fun z f ↦ ⟨z • f.toLex, by exact hahn_small_smul z f.small_support⟩⟩
  let _ : SMul ℚ≥0 D := ⟨fun q f ↦ ⟨q • f.toLex, by exact hahn_small_smul q f.small_support⟩⟩
  let _ : SMul ℚ D := ⟨fun q f ↦ ⟨q • f.toLex, by exact hahn_small_smul q f.small_support⟩⟩
  let _ : Pow D ℕ := ⟨fun f n ↦ ⟨f.toLex ^ n, by exact hahn_small_pow f.small_support n⟩⟩
  let _ : Pow D ℤ := ⟨fun f z ↦ ⟨f.toLex ^ z, by exact hahn_small_zpow f.small_support z⟩⟩
  let _ : NatCast D := ⟨fun n ↦ ⟨n, by
    change Small.{u} (Nat.cast n : HahnSeries _ ℝ).support
    rw [← HahnSeries.single_zero_natCast]; exact hahn_small_single 0 n⟩⟩
  let _ : IntCast D := ⟨fun z ↦ ⟨z, by
    change Small.{u} (Int.cast z : HahnSeries _ ℝ).support
    rw [← HahnSeries.single_zero_intCast]; exact hahn_small_single 0 z⟩⟩
  let _ : NNRatCast D := ⟨fun q ↦ ⟨q, by
    change Small.{u} (NNRat.cast q : HahnSeries _ ℝ).support
    rw [← HahnSeries.single_zero_nnratCast]; exact hahn_small_single 0 q⟩⟩
  let _ : RatCast D := ⟨fun q ↦ ⟨q, by
    change Small.{u} (Rat.cast q : HahnSeries _ ℝ).support
    rw [← HahnSeries.single_zero_ratCast]; exact hahn_small_single 0 q⟩⟩
  Function.Injective.field SurrealHahnSeries.toLex (fun _ _ ↦ SurrealHahnSeries.ext)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Lexicographic linear order on universe-small surreal Hahn series. -/
noncomputable instance instLinearOrder : LinearOrder SurrealHahnSeries.{u} :=
  LinearOrder.lift' SurrealHahnSeries.toLex (fun _ _ ↦ SurrealHahnSeries.ext)

/-- Strictly ordered ring structure on universe-small surreal Hahn series. -/
noncomputable instance instIsStrictOrderedRing :
    IsStrictOrderedRing SurrealHahnSeries.{u} := by
  exact Function.Injective.isStrictOrderedRing SurrealHahnSeries.toLex
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl)

/-- Projection of `0` to `toLex`. -/
@[simp] theorem toLex_zero : (0 : SurrealHahnSeries.{u}).toLex = 0 := by rfl

/-- Projection of `1` to `toLex`. -/
@[simp] theorem toLex_one : (1 : SurrealHahnSeries.{u}).toLex = 1 := by rfl

/-- Projection of `+` to `toLex`. -/
@[simp] theorem toLex_add (f g : SurrealHahnSeries.{u}) :
    (f + g).toLex = f.toLex + g.toLex := by rfl

/-- Projection of `-` to `toLex`. -/
@[simp] theorem toLex_neg (f : SurrealHahnSeries.{u}) : (-f).toLex = -f.toLex := by rfl

/-- Projection of binary `-` to `toLex`. -/
@[simp] theorem toLex_sub (f g : SurrealHahnSeries.{u}) :
    (f - g).toLex = f.toLex - g.toLex := by rfl

/-- Projection of `*` to `toLex`. -/
@[simp] theorem toLex_mul (f g : SurrealHahnSeries.{u}) :
    (f * g).toLex = f.toLex * g.toLex := by rfl

/-- Projection of `⁻¹` to `toLex`. -/
@[simp] theorem toLex_inv (f : SurrealHahnSeries.{u}) :
    f⁻¹.toLex = f.toLex⁻¹ := by rfl

/-- Projection of `/` to `toLex`. -/
@[simp] theorem toLex_div (f g : SurrealHahnSeries.{u}) :
    (f / g).toLex = f.toLex / g.toLex := by rfl

/-- Projection of `^` to `toLex`. -/
@[simp] theorem toLex_pow (f : SurrealHahnSeries.{u}) (n : ℕ) :
    (f ^ n).toLex = f.toLex ^ n := by rfl

/-- Projection of real scalar multiplication to `toLex`. -/
@[simp] theorem toLex_smul (r : ℝ) (f : SurrealHahnSeries.{u}) :
    (r • f).toLex = _root_.toLex (r • ofLex f.toLex) := by rfl

/-- Real vector space structure on universe-small surreal Hahn series. -/
noncomputable instance instModuleReal : Module ℝ SurrealHahnSeries.{u} := by
  exact Function.Injective.module ℝ
    ⟨⟨SurrealHahnSeries.toLex, toLex_zero⟩, toLex_add⟩
    (fun _ _ ↦ SurrealHahnSeries.ext) toLex_smul

/-- Order characterization `<` via `toLex`. -/
theorem toLex_lt_toLex_iff {f g : SurrealHahnSeries.{u}} :
    f.toLex < g.toLex ↔ f < g := Iff.rfl

/-- Order characterization `≤` via `toLex`. -/
theorem toLex_le_toLex_iff {f g : SurrealHahnSeries.{u}} :
    f.toLex ≤ g.toLex ↔ f ≤ g := Iff.rfl

/-- Real coefficient `f.coeff y` of a surreal Hahn series `f` at surreal exponent `y`. -/
@[expose] noncomputable def coeff (f : SurrealHahnSeries.{u})
    (y : _root_.SetTheory.Surreal.{u}) : ℝ :=
  (ofLex f.toLex).coeff (OrderDual.toDual y)

/-- Extensionality of surreal Hahn series by real coefficients across all surreal exponents. -/
theorem ext_coeff {f g : SurrealHahnSeries.{u}}
    (h : ∀ y : _root_.SetTheory.Surreal.{u}, f.coeff y = g.coeff y) : f = g := by
  ext1; refine ofLex.injective (HahnSeries.ext ?_)
  funext w; exact h (OrderDual.ofDual w)

/-- Coefficient of `0` is `0`. -/
@[simp] theorem coeff_zero (y : _root_.SetTheory.Surreal.{u}) :
    (0 : SurrealHahnSeries.{u}).coeff y = 0 := by rfl

/-- Coefficient of `f + g`. -/
@[simp] theorem coeff_add (f g : SurrealHahnSeries.{u})
    (y : _root_.SetTheory.Surreal.{u}) :
    (f + g).coeff y = f.coeff y + g.coeff y := by rfl

/-- Coefficient of `-f`. -/
@[simp] theorem coeff_neg (f : SurrealHahnSeries.{u})
    (y : _root_.SetTheory.Surreal.{u}) :
    (-f).coeff y = -f.coeff y := by rfl

/-- Coefficient of `f - g`. -/
@[simp] theorem coeff_sub (f g : SurrealHahnSeries.{u})
    (y : _root_.SetTheory.Surreal.{u}) :
    (f - g).coeff y = f.coeff y - g.coeff y := by rfl

/-- Coefficient of `r • f`. -/
@[simp] theorem coeff_smul (r : ℝ) (f : SurrealHahnSeries.{u})
    (y : _root_.SetTheory.Surreal.{u}) :
    (r • f).coeff y = r * f.coeff y := by rfl

/-- Coefficient formula for `single y r`. -/
theorem coeff_single (y z : _root_.SetTheory.Surreal.{u}) (r : ℝ) :
    (single y r).coeff z = if z = y then r else 0 := by
  change (HahnSeries.single (OrderDual.toDual y) r).coeff (OrderDual.toDual z) = _
  rw [HahnSeries.coeff_single]
  simp only [OrderDual.toDual.injective.eq_iff]

/-- Coefficient of `single y r` at `y` is `r`. -/
@[simp] theorem coeff_single_same (y : _root_.SetTheory.Surreal.{u}) (r : ℝ) :
    (single y r).coeff y = r := by
  rw [coeff_single]; simp

/-- Coefficient of `single y r` at `z ≠ y` is `0`. -/
theorem coeff_single_of_ne {y z : _root_.SetTheory.Surreal.{u}} (h : z ≠ y) (r : ℝ) :
    (single y r).coeff z = 0 := by
  rw [coeff_single]; simp [h]

/-- `single 0 1 = 1`. -/
@[simp] theorem single_zero_one :
    single (0 : _root_.SetTheory.Surreal.{u}) 1 = 1 := by
  refine ext_coeff fun z ↦ ?_
  rw [coeff_single]
  change (if z = 0 then (1 : ℝ) else 0) = (1 : HahnSeries _ ℝ).coeff (OrderDual.toDual z)
  rw [HahnSeries.coeff_one]
  simp

/-- `single y 0 = 0`. -/
@[simp] theorem single_zero_right (y : _root_.SetTheory.Surreal.{u}) :
    single y 0 = 0 := by
  refine ext_coeff fun z ↦ ?_
  rw [coeff_single]; split_ifs <;> rfl

/-- Additivity of `single y` in the real coefficient. -/
theorem single_add_single (y : _root_.SetTheory.Surreal.{u}) (r s : ℝ) :
    single y (r + s) = single y r + single y s := by
  refine ext_coeff fun z ↦ ?_
  rw [coeff_add, coeff_single, coeff_single, coeff_single]
  split_ifs <;> simp

/-- Negation of `single y r`. -/
theorem single_neg (y : _root_.SetTheory.Surreal.{u}) (r : ℝ) :
    single y (-r) = -single y r := by
  refine ext_coeff fun z ↦ ?_
  rw [coeff_neg, coeff_single, coeff_single]
  split_ifs <;> simp

/-- Real scalar multiplication on `single y s`. -/
theorem smul_single_eq (r : ℝ) (y : _root_.SetTheory.Surreal.{u}) (s : ℝ) :
    r • single y s = single y (r * s) := by
  refine ext_coeff fun z ↦ ?_
  rw [coeff_smul, coeff_single, coeff_single]
  split_ifs <;> simp

/-- Multiplication by `single 0 r` agrees with real scalar multiplication `r • f`. -/
theorem single_zero_mul_eq_smul (r : ℝ) (f : SurrealHahnSeries.{u}) :
    single 0 r * f = r • f := by
  ext1; exact ofLex.injective HahnSeries.single_zero_mul_eq_smul

/-- Product of two monomials `single a r * single b s = single (a + b) (r * s)`. -/
theorem single_mul_single_eq (a b : _root_.SetTheory.Surreal.{u}) (r s : ℝ) :
    single a r * single b s = single (a + b) (r * s) := by
  ext1; exact ofLex.injective HahnSeries.single_mul_single

/-- A monomial `single a r` with `0 < r` is strictly positive. -/
theorem single_pos_of_pos (a : _root_.SetTheory.Surreal.{u}) {r : ℝ} (hr : 0 < r) :
    0 < single a r := by
  rw [← toLex_lt_toLex_iff, toLex_zero, HahnSeries.lt_iff]
  refine ⟨OrderDual.toDual a, fun j hj ↦ ?_, ?_⟩
  · exact (coeff_single_of_ne (show a < OrderDual.ofDual j from hj).ne' r).symm
  · change (0 : ℝ) < (single a r).coeff a
    rw [coeff_single_same]; exact hr

/-- A monomial `single a r` with `r < 0` is strictly negative. -/
theorem single_neg_of_neg (a : _root_.SetTheory.Surreal.{u}) {r : ℝ} (hr : r < 0) :
    single a r < 0 := by
  rw [← neg_pos, ← single_neg]
  exact single_pos_of_pos a (neg_pos.mpr hr)

/-- Truncation `truncGT y f` retaining coefficients of `f` at surreal exponents `z > y`. -/
noncomputable def truncGT (y : _root_.SetTheory.Surreal.{u})
    (f : SurrealHahnSeries.{u}) : SurrealHahnSeries.{u} := by
  classical
  exact
    { toLex := _root_.toLex (HahnSeries.truncLT (OrderDual.toDual y) (ofLex f.toLex))
      small_support := by
        have := f.small_support
        exact small_of_subset (HahnSeries.support_truncLT_subset _ _) }

/-- Coefficient formula for `truncGT y f`. -/
theorem coeff_truncGT (y z : _root_.SetTheory.Surreal.{u}) (f : SurrealHahnSeries.{u}) :
    (truncGT y f).coeff z = if y < z then f.coeff z else 0 := by
  classical
  change (HahnSeries.truncLT (OrderDual.toDual y) (ofLex f.toLex)).coeff (OrderDual.toDual z) = _
  rw [HahnSeries.coeff_truncLT]
  rfl

/-- `truncGT y` is additive. -/
theorem truncGT_add (y : _root_.SetTheory.Surreal.{u}) (f g : SurrealHahnSeries.{u}) :
    truncGT y (f + g) = truncGT y f + truncGT y g := by
  refine ext_coeff fun z ↦ ?_
  rw [coeff_add, coeff_truncGT, coeff_truncGT, coeff_truncGT, coeff_add]
  split_ifs <;> simp

/-- Iterated upper truncation absorbs smaller thresholds `y₁ ≤ y₂`. -/
theorem truncGT_truncGT_of_le {y₁ y₂ : _root_.SetTheory.Surreal.{u}} (h : y₁ ≤ y₂)
    (f : SurrealHahnSeries.{u}) : truncGT y₂ (truncGT y₁ f) = truncGT y₂ f := by
  refine ext_coeff fun z ↦ ?_
  rw [coeff_truncGT, coeff_truncGT, coeff_truncGT]
  split_ifs with h2 h1
  · rfl
  · exact (h1 (h.trans_lt h2)).elim
  · rfl

/-- `truncGT y (single y r) = 0`. -/
@[simp] theorem truncGT_single_self (y : _root_.SetTheory.Surreal.{u}) (r : ℝ) :
    truncGT y (single y r) = 0 := by
  refine ext_coeff fun z ↦ ?_
  rw [coeff_truncGT, coeff_zero]
  split_ifs with hz
  · exact coeff_single_of_ne hz.ne' r
  · rfl

/-- Decomposition `f = truncGT y f + single y (f.coeff y)` when `y` is a lower bound for all
nonzero surreal exponents of `f`. -/
theorem eq_truncGT_add_single_of_min {f : SurrealHahnSeries.{u}}
    {y : _root_.SetTheory.Surreal.{u}} (hmin : ∀ z, f.coeff z ≠ 0 → y ≤ z) :
    f = truncGT y f + single y (f.coeff y) := by
  refine ext_coeff fun z ↦ ?_
  rw [coeff_add, coeff_truncGT, coeff_single]
  rcases lt_trichotomy y z with hlt | rfl | hgt
  · simp [hlt, hlt.ne']
  · simp
  · have hcz : f.coeff z = 0 := by
      by_contra hne; exact hgt.not_ge (hmin z hne)
    simp [hgt.not_gt, hgt.ne, hcz]

/-- Ordinal order-type of the support of `f` in `(SetTheory.Surreal.{u})ᵒᵈ`. -/
@[expose] noncomputable def ordType (f : SurrealHahnSeries.{u}) : Ordinal.{u + 1} :=
  have : WellFoundedLT ↥(ofLex f.toLex).support := (ofLex f.toLex).isWF_support
  Ordinal.type ((· < ·) : ↥(ofLex f.toLex).support → ↥(ofLex f.toLex).support → Prop)

/-- Monotonicity of `ordType` under support inclusion. -/
theorem ordType_le_of_support_subset {f g : SurrealHahnSeries.{u}}
    (h : (ofLex f.toLex).support ⊆ (ofLex g.toLex).support) : ordType f ≤ ordType g := by
  let Sf := (ofLex f.toLex).support
  let Sg := (ofLex g.toLex).support
  have : WellFoundedLT ↥Sf := (ofLex f.toLex).isWF_support
  have : WellFoundedLT ↥Sg := (ofLex g.toLex).isWF_support
  let e : ((· < ·) : ↥Sf → ↥Sf → Prop) ↪r ((· < ·) : ↥Sg → ↥Sg → Prop) :=
    ⟨⟨Set.inclusion h, Set.inclusion_injective h⟩, Iff.rfl⟩
  exact e.ordinal_type_le

/-- `ordType (truncGT y f) ≤ ordType f`. -/
theorem ordType_truncGT_le (y : _root_.SetTheory.Surreal.{u})
    (f : SurrealHahnSeries.{u}) : ordType (truncGT y f) ≤ ordType f := by
  classical
  exact ordType_le_of_support_subset (HahnSeries.support_truncLT_subset _ _)

/-- Strict decrease `ordType (truncGT y f) < ordType f` whenever `f.coeff y ≠ 0`. -/
theorem ordType_truncGT_lt {f : SurrealHahnSeries.{u}}
    {y : _root_.SetTheory.Surreal.{u}} (hy : f.coeff y ≠ 0) :
    ordType (truncGT y f) < ordType f := by
  classical
  let Sf := (ofLex f.toLex).support
  let St := (ofLex (truncGT y f).toLex).support
  have : WellFoundedLT ↥Sf := (ofLex f.toLex).isWF_support
  have : WellFoundedLT ↥St := (ofLex (truncGT y f).toLex).isWF_support
  let a : ↥Sf := ⟨OrderDual.toDual y, hy⟩
  have hlt := Ordinal.typein_lt_type ((· < ·) : ↥Sf → ↥Sf → Prop) a
  have hst : St = {z ∈ Sf | z < OrderDual.toDual y} := HahnSeries.support_truncLT _ _
  let e : ((· < ·) : ↥St → ↥St → Prop) ↪r
      Subrel ((· < ·) : ↥Sf → ↥Sf → Prop) (· < a) :=
    { toFun := fun z ↦
        have hz : z.1 ∈ {w ∈ Sf | w < OrderDual.toDual y} := hst ▸ z.2
        ⟨⟨z.1, hz.1⟩, hz.2⟩
      inj' := fun z₁ z₂ h ↦ Subtype.ext (congrArg (Subtype.val ∘ Subtype.val) h)
      map_rel_iff' := Iff.rfl }
  exact e.ordinal_type_le.trans_lt hlt

/-- Strict decrease `ordType (truncGT b g + single b q) < ordType g` whenever `g` has a support
element `y₂ < b` strictly below `b`. -/
theorem ordType_opt_lt_of_exists_lt {g : SurrealHahnSeries.{u}}
    {b y₂ : _root_.SetTheory.Surreal.{u}} (hb : g.coeff b ≠ 0) (hy₂ : g.coeff y₂ ≠ 0)
    (hby : y₂ < b) (q : ℝ) :
    ordType (truncGT b g + single b q) < ordType g := by
  refine (ordType_le_of_support_subset (g := truncGT y₂ g) ?_).trans_lt (ordType_truncGT_lt hy₂)
  intro w hw
  change (truncGT y₂ g).coeff (OrderDual.ofDual w) ≠ 0
  rw [coeff_truncGT]
  rcases HahnSeries.support_add_subset _ _ hw with hw1 | hw2
  · change (truncGT b g).coeff (OrderDual.ofDual w) ≠ 0 at hw1
    rw [coeff_truncGT] at hw1
    split_ifs at hw1 with hbw
    · simp [hby.trans hbw, hw1]
    · exact (hw1 rfl).elim
  · have hwb : w = OrderDual.toDual b := HahnSeries.support_single_subset hw2
    rw [hwb]
    change (if y₂ < b then g.coeff b else 0) ≠ 0
    simp [hby, hb]

/-! ### 3. Perturbation Options and Transfinite Monomial Families -/

/-- Perturbed truncation `optSeries f y q = truncGT y f + single y q`. -/
@[expose] noncomputable def optSeries (f : SurrealHahnSeries.{u})
    (y : _root_.SetTheory.Surreal.{u}) (q : ℝ) : SurrealHahnSeries.{u} :=
  truncGT y f + single y q

/-- `f - optSeries f y q` vanishes at all surreal exponents `z > y`. -/
theorem coeff_sub_optSeries_of_gt (f : SurrealHahnSeries.{u})
    {y z : _root_.SetTheory.Surreal.{u}} (q : ℝ) (hz : y < z) :
    (f - optSeries f y q).coeff z = 0 := by
  rw [optSeries, coeff_sub, coeff_add, coeff_truncGT, coeff_single_of_ne hz.ne']
  simp [hz]

/-- Coefficient of `f - optSeries f y q` at `y` is `f.coeff y - q`. -/
theorem coeff_sub_optSeries_same (f : SurrealHahnSeries.{u})
    (y : _root_.SetTheory.Surreal.{u}) (q : ℝ) :
    (f - optSeries f y q).coeff y = f.coeff y - q := by
  rw [optSeries, coeff_sub, coeff_add, coeff_truncGT, coeff_single_same]
  simp

/-- Positivity `0 < f - optSeries f y q` when `q < f.coeff y`. -/
theorem sub_optSeries_pos (f : SurrealHahnSeries.{u})
    {y : _root_.SetTheory.Surreal.{u}} {q : ℝ} (hq : q < f.coeff y) :
    0 < f - optSeries f y q := by
  rw [← toLex_lt_toLex_iff, toLex_zero, HahnSeries.lt_iff]
  refine ⟨OrderDual.toDual y, fun j hj ↦ ?_, ?_⟩
  · exact (coeff_sub_optSeries_of_gt f q hj).symm
  · change (0 : ℝ) < (f - optSeries f y q).coeff y
    rw [coeff_sub_optSeries_same]; linarith

/-- Negativity `f - optSeries f y q < 0` when `f.coeff y < q`. -/
theorem sub_optSeries_neg (f : SurrealHahnSeries.{u})
    {y : _root_.SetTheory.Surreal.{u}} {q : ℝ} (hq : f.coeff y < q) :
    f - optSeries f y q < 0 := by
  rw [← toLex_lt_toLex_iff, toLex_zero, HahnSeries.lt_iff]
  refine ⟨OrderDual.toDual y, fun j hj ↦ ?_, ?_⟩
  · exact coeff_sub_optSeries_of_gt f q hj
  · change (f - optSeries f y q).coeff y < 0
    rw [coeff_sub_optSeries_same]; linarith

/-- Cauchy product vanishing above `y₁ + y₂` for bounded-above series. -/
theorem coeff_mul_eq_zero_of_gt {h₁ h₂ : SurrealHahnSeries.{u}}
    {y₁ y₂ z : _root_.SetTheory.Surreal.{u}}
    (hh₁ : ∀ w, y₁ < w → h₁.coeff w = 0) (hh₂ : ∀ w, y₂ < w → h₂.coeff w = 0)
    (hz : y₁ + y₂ < z) : (h₁ * h₂).coeff z = 0 := by
  by_contra hne
  have hmem : OrderDual.toDual z ∈ (ofLex (h₁ * h₂).toLex).support := hne
  obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := HahnSeries.support_mul_subset hmem
  have hw₁ : OrderDual.ofDual u₁ ≤ y₁ := not_lt.mp fun hgt ↦ hu₁ (hh₁ _ hgt)
  have hw₂ : OrderDual.ofDual u₂ ≤ y₂ := not_lt.mp fun hgt ↦ hu₂ (hh₂ _ hgt)
  have hsum : OrderDual.ofDual u₁ + OrderDual.ofDual u₂ = z :=
    congrArg OrderDual.ofDual heq
  exact hz.not_ge (hsum ▸ add_le_add hw₁ hw₂)

/-- Upper truncation invariance under subtracting a series supported on `(-∞, w]`. -/
theorem truncGT_sub_eq_of_coeff_zero (f d : SurrealHahnSeries.{u})
    {w : _root_.SetTheory.Surreal.{u}} (hd : ∀ z, w < z → d.coeff z = 0) :
    truncGT w (f - d) = truncGT w f := by
  refine ext_coeff fun z ↦ ?_
  rw [coeff_truncGT, coeff_truncGT]
  split_ifs with hwz
  · rw [coeff_sub, hd z hwz, sub_zero]
  · rfl

/-- Dichotomy: either `g` has a least nonzero surreal exponent, or every support exponent has a
strictly smaller support exponent. -/
theorem exists_min_or_forall_exists_lt (g : SurrealHahnSeries.{u}) :
    (∃ bₘ : _root_.SetTheory.Surreal.{u},
      g.coeff bₘ ≠ 0 ∧ ∀ z, g.coeff z ≠ 0 → bₘ ≤ z) ∨
    (∀ b₀ : _root_.SetTheory.Surreal.{u}, g.coeff b₀ ≠ 0 →
      ∃ y₂ : _root_.SetTheory.Surreal.{u}, g.coeff y₂ ≠ 0 ∧ y₂ < b₀) := by
  by_cases h : ∀ b₀ : _root_.SetTheory.Surreal.{u}, g.coeff b₀ ≠ 0 →
      ∃ y₂ : _root_.SetTheory.Surreal.{u}, g.coeff y₂ ≠ 0 ∧ y₂ < b₀
  · exact Or.inr h
  · push Not at h
    obtain ⟨bₘ, hbₘ, hmin⟩ := h
    exact Or.inl ⟨bₘ, hbₘ, hmin⟩

/-- Predicate that a partial ordinal-indexed family of surreal monomials has strictly decreasing
exponents. -/
@[expose] def IsStrictAntiSeq (α : Ordinal.{u})
    (seq : ∀ β : Ordinal.{u}, β < α → _root_.SetTheory.Surreal.{u} × ℝ) : Prop :=
  ∀ (β₁ : Ordinal.{u}) (h₁ : β₁ < α) (β₂ : Ordinal.{u}) (h₂ : β₂ < α),
    β₁ < β₂ → (seq β₂ h₂).1 < (seq β₁ h₁).1

private noncomputable def seriesOfSeqCoeff (α : Ordinal.{u})
    (seq : ∀ β : Ordinal.{u}, β < α → _root_.SetTheory.Surreal.{u} × ℝ)
    (w : OrderDual _root_.SetTheory.Surreal.{u}) : ℝ := by
  classical
  exact if hw : ∃ b : {β : Ordinal.{u} // β < α}, OrderDual.toDual (seq b.1 b.2).1 = w then
    (seq hw.choose.1 hw.choose.2).2
  else 0

private theorem support_seriesOfSeqCoeff_subset (α : Ordinal.{u})
    (seq : ∀ β : Ordinal.{u}, β < α → _root_.SetTheory.Surreal.{u} × ℝ) :
    Function.support (seriesOfSeqCoeff α seq) ⊆
      Set.range (fun b : {β : Ordinal.{u} // β < α} ↦ OrderDual.toDual (seq b.1 b.2).1) := by
  intro w hw
  rw [Function.mem_support] at hw
  unfold seriesOfSeqCoeff at hw
  split_ifs at hw with hex
  · exact hex
  · exact (hw rfl).elim

/-- Surreal Hahn series assembled from a strictly decreasing `α`-indexed family of monomials. -/
noncomputable def seriesOfSeq (α : Ordinal.{u})
    (seq : ∀ β : Ordinal.{u}, β < α → _root_.SetTheory.Surreal.{u} × ℝ)
    (hanti : IsStrictAntiSeq α seq) : SurrealHahnSeries.{u} where
  toLex := _root_.toLex
    { coeff := seriesOfSeqCoeff α seq
      isPWO_support' := by
        let I := {β : Ordinal.{u} // β < α}
        let e : I → OrderDual _root_.SetTheory.Surreal.{u} :=
          fun b ↦ OrderDual.toDual (seq b.1 b.2).1
        have he_strictMono : StrictMono e := fun b₁ b₂ hlt ↦ hanti b₁.1 b₁.2 b₂.1 b₂.2 hlt
        have hpwo_univ : (Set.univ : Set I).IsPWO :=
          (Set.isWF_univ_iff.mpr inferInstance).isPWO
        have hpwo_range : (Set.range e).IsPWO := by
          rw [← Set.image_univ]
          exact hpwo_univ.image_of_monotone he_strictMono.monotone
        exact hpwo_range.mono (support_seriesOfSeqCoeff_subset α seq) }
  small_support := by
    let I := {β : Ordinal.{u} // β < α}
    let e : I → OrderDual _root_.SetTheory.Surreal.{u} :=
      fun b ↦ OrderDual.toDual (seq b.1 b.2).1
    have : Small.{u} I := small_of_injective (f := Ordinal.ToType.mk) Ordinal.ToType.mk.injective
    have : Small.{u} (Set.range e) := by
      let T := Set.range (fun k : Shrink.{u} I ↦ e ((equivShrink I).symm k))
      have : Small.{u} T := small_range _
      refine small_of_subset (t := T) ?_
      rintro _ ⟨b, rfl⟩; exact ⟨equivShrink I b, by simp⟩
    exact small_of_subset (support_seriesOfSeqCoeff_subset α seq)

/-- Coefficient of `seriesOfSeq α seq hanti` at an indexed exponent `(seq β hβ).1`. -/
theorem coeff_seriesOfSeq_at (α : Ordinal.{u})
    (seq : ∀ β : Ordinal.{u}, β < α → _root_.SetTheory.Surreal.{u} × ℝ)
    (hanti : IsStrictAntiSeq α seq) {β : Ordinal.{u}} (hβ : β < α) :
    (seriesOfSeq α seq hanti).coeff (seq β hβ).1 = (seq β hβ).2 := by
  change seriesOfSeqCoeff α seq (OrderDual.toDual (seq β hβ).1) = (seq β hβ).2
  unfold seriesOfSeqCoeff
  have hex : ∃ b : {γ : Ordinal.{u} // γ < α},
      OrderDual.toDual (seq b.1 b.2).1 = OrderDual.toDual (seq β hβ).1 :=
    ⟨⟨β, hβ⟩, rfl⟩
  split_ifs with hw
  · let b := hw.choose
    have hsp : OrderDual.toDual (seq b.1 b.2).1 =
        OrderDual.toDual (seq β hβ).1 := hw.choose_spec
    have hb_eq : b = ⟨β, hβ⟩ := by
      ext
      rcases lt_trichotomy b.1 β with hlt | heq | hgt
      · exact ((hanti b.1 b.2 β hβ hlt).ne (OrderDual.toDual.injective hsp).symm).elim
      · exact heq
      · exact ((hanti β hβ b.1 b.2 hgt).ne (OrderDual.toDual.injective hsp)).elim
    change (seq b.1 b.2).2 = (seq β hβ).2
    rw [hb_eq]
  · exact (hw hex).elim

/-- Coefficient of `seriesOfSeq α seq hanti` outside the indexed exponents is `0`. -/
theorem coeff_seriesOfSeq_eq_zero (α : Ordinal.{u})
    (seq : ∀ β : Ordinal.{u}, β < α → _root_.SetTheory.Surreal.{u} × ℝ)
    (hanti : IsStrictAntiSeq α seq) {z : _root_.SetTheory.Surreal.{u}}
    (hz : ∀ (β : Ordinal.{u}) (hβ : β < α), (seq β hβ).1 ≠ z) :
    (seriesOfSeq α seq hanti).coeff z = 0 := by
  change seriesOfSeqCoeff α seq (OrderDual.toDual z) = 0
  unfold seriesOfSeqCoeff
  split_ifs with hw
  · exact (hz hw.choose.1 hw.choose.2 (OrderDual.toDual.injective hw.choose_spec)).elim
  · rfl

/-- Successor step `seriesOfSeq (β + 1) = seriesOfSeq β + single (tseq β).1 (tseq β).2`. -/
theorem seriesOfSeq_succ_eq (tseq : Ordinal.{u} → _root_.SetTheory.Surreal.{u} × ℝ)
    {β : Ordinal.{u}} (hanti₁ : IsStrictAntiSeq β (fun γ _ ↦ tseq γ))
    (hanti₂ : IsStrictAntiSeq (β + 1) (fun γ _ ↦ tseq γ)) :
    seriesOfSeq (β + 1) (fun γ _ ↦ tseq γ) hanti₂ =
      seriesOfSeq β (fun γ _ ↦ tseq γ) hanti₁ + single (tseq β).1 (tseq β).2 := by
  refine ext_coeff fun z ↦ ?_
  rw [coeff_add]
  by_cases hex : ∃ γ < β + 1, (tseq γ).1 = z
  · obtain ⟨γ, hγ, rfl⟩ := hex
    rw [coeff_seriesOfSeq_at (β + 1) _ hanti₂ hγ]
    have hγ_le : γ ≤ β := Order.lt_succ_iff.mp (by rwa [Order.succ_eq_add_one])
    rcases hγ_le.eq_or_lt with hγeq | hlt
    · subst hγeq
      rw [coeff_single_same, coeff_seriesOfSeq_eq_zero γ _ hanti₁
        (fun δ hδ ↦ (hanti₂ δ (hδ.trans (lt_add_one γ)) γ (lt_add_one γ) hδ).ne'), zero_add]
    · rw [coeff_seriesOfSeq_at β _ hanti₁ hlt,
        coeff_single_of_ne (hanti₂ γ hγ β (lt_add_one β) hlt).ne', add_zero]
  · push Not at hex
    rw [coeff_seriesOfSeq_eq_zero (β + 1) _ hanti₂ hex,
      coeff_seriesOfSeq_eq_zero β _ hanti₁ (fun δ hδ ↦ hex δ (hδ.trans (lt_add_one β))),
      coeff_single_of_ne (hex β (lt_add_one β)).symm, add_zero]

/-- Support of the tail difference `seriesOfSeq α₂ - seriesOfSeq α₁` (`α₁ ≤ α₂`) consists of
`(tseq γ).1` with `α₁ ≤ γ < α₂`. -/
theorem exists_of_coeff_sub_seriesOfSeq_ne_zero
    (tseq : Ordinal.{u} → _root_.SetTheory.Surreal.{u} × ℝ)
    {α₁ α₂ : Ordinal.{u}} (h12 : α₁ ≤ α₂)
    (hanti₁ : IsStrictAntiSeq α₁ (fun γ _ ↦ tseq γ))
    (hanti₂ : IsStrictAntiSeq α₂ (fun γ _ ↦ tseq γ))
    {z : _root_.SetTheory.Surreal.{u}}
    (hz : (seriesOfSeq α₂ (fun γ _ ↦ tseq γ) hanti₂ -
      seriesOfSeq α₁ (fun γ _ ↦ tseq γ) hanti₁).coeff z ≠ 0) :
    ∃ γ < α₂, α₁ ≤ γ ∧ (tseq γ).1 = z := by
  rw [coeff_sub] at hz
  by_cases hex : ∃ γ < α₂, (tseq γ).1 = z
  · obtain ⟨γ, hγ, rfl⟩ := hex
    by_cases hlt : γ < α₁
    · rw [coeff_seriesOfSeq_at α₂ _ hanti₂ hγ, coeff_seriesOfSeq_at α₁ _ hanti₁ hlt,
        sub_self] at hz
      exact (hz rfl).elim
    · exact ⟨γ, hγ, not_lt.mp hlt, rfl⟩
  · push Not at hex
    rw [coeff_seriesOfSeq_eq_zero α₂ _ hanti₂ hex,
      coeff_seriesOfSeq_eq_zero α₁ _ hanti₁ (fun δ hδ ↦ hex δ (hδ.trans_le h12)),
      sub_self] at hz
    exact (hz rfl).elim

end SurrealHahnSeries

end PaperLib.SetTheory.Surreal
