/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice

import TauCeti.Analysis.Normed.Order.PositiveLinearMap

/-!
# Bounded Real Functions Without Topology and Compact Positive Operator Norms

Banach-lattice commutative algebra `BoundedFun Y` of all bounded real-valued functions on an
arbitrary type `Y` without topological hypotheses, canonical isometric positive embeddings from
`Y →ᵇ ℝ` and `C(X, ℝ)` (for compact `X`), and automatic boundedness with exact operator norm
`‖L 1‖` for positive linear operators out of `C(X, ℝ)`.

## Main declarations

* `BoundedFun`, `BoundedFun.ofBounded`, `BoundedFun.ofBounded_def`,
  `BoundedFun.ofBoundedContinuousFunction`, `BoundedFun.ofContinuousMapComp`,
  `BoundedFun.ofContinuousMap`, `BoundedFun.evalPosLinearMap`: bounded real functions on `Y`
  with uniform supremum norm, completeness, solid Banach-lattice order, and positive embeddings.
* `PositiveLinearMap.abs_apply_le_apply_one_mul_norm`, `PositiveLinearMap.norm_apply_le_norm_one`,
  `PositiveLinearMap.toCLMBoundedFun`, `PositiveLinearMap.opNorm_toCLMBoundedFun`,
  `PositiveLinearMap.opNorm_toCLMBoundedFun_eq_sSup_unitSphere`: automatic continuity and exact
  operator norm `‖L 1‖` for positive linear operators `C(X, ℝ) →ₚ[ℝ] BoundedFun Y`.
* `PositiveLinearMap.norm_apply_le_norm_one_continuous`,
  `PositiveLinearMap.toContinuousLinearMapOfCompact`,
  `PositiveLinearMap.opNorm_toContinuousLinearMapOfCompact`,
  `PositiveLinearMap.opNorm_toContinuousLinearMapOfCompact_eq_sSup_unitSphere`: automatic
  continuity and exact operator norm `‖L 1‖` for positive linear operators
  `C(X, ℝ) →ₚ[ℝ] C(Z, ℝ)` over compact spaces `X` and `Z`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal BoundedContinuousFunction

/-! ### 1. Bounded Real Functions Without Topology (`BoundedFun Y`) -/

/-- Bounded real-valued functions on an arbitrary type `Y`, equipped with the supremum norm and
pointwise Banach-lattice commutative algebra structure independent of any topology on `Y`. -/
structure BoundedFun (Y : Type*) where
  /-- Underlying function `Y → ℝ`. -/
  toFun : Y → ℝ
  /-- Global uniform bound witness. -/
  bdd' : ∃ C : ℝ, ∀ y : Y, |toFun y| ≤ C

namespace BoundedFun

section AlgebraAndOrder

variable {Y : Type*}

/-- Coercion from `BoundedFun Y` to `Y → ℝ`. -/
instance instFunLike : FunLike (BoundedFun Y) Y ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for `BoundedFun Y`. -/
@[ext]
theorem ext {f g : BoundedFun Y} (h : ∀ y : Y, f y = g y) : f = g :=
  DFunLike.ext f g h

/-- Equational characterization of the underlying function of a `BoundedFun`. -/
theorem toFun_eq_coe (f : BoundedFun Y) : f.toFun = f := rfl

/-- Boundedness property of a `BoundedFun`. -/
protected theorem bounded (f : BoundedFun Y) : ∃ C : ℝ, ∀ y : Y, |f y| ≤ C := f.bdd'

/-- Construct a `BoundedFun Y` from a function and an explicit uniform bound. -/
def ofBounded (f : Y → ℝ) (C : ℝ) (hC : ∀ y : Y, |f y| ≤ C) : BoundedFun Y :=
  ⟨f, ⟨C, hC⟩⟩

/-- Definitional equation for `BoundedFun.ofBounded`. -/
theorem ofBounded_def (f : Y → ℝ) (C : ℝ) (hC : ∀ y : Y, |f y| ≤ C) :
    (ofBounded f C hC : Y → ℝ) = f := rfl

@[simp, grind =]
theorem ofBounded_apply (f : Y → ℝ) (C : ℝ) (hC : ∀ y : Y, |f y| ≤ C) (y : Y) :
    ofBounded f C hC y = f y := rfl

instance instZero : Zero (BoundedFun Y) where
  zero := ⟨0, ⟨0, fun _ ↦ by simp⟩⟩

instance instOne : One (BoundedFun Y) where
  one := ⟨1, ⟨1, fun _ ↦ by simp⟩⟩

instance instNeg : Neg (BoundedFun Y) where
  neg f := ⟨-f.toFun, by
    obtain ⟨C, hC⟩ := f.bdd'
    exact ⟨C, fun y ↦ by simpa only [Pi.neg_apply, abs_neg] using hC y⟩⟩

instance instAdd : Add (BoundedFun Y) where
  add f g := ⟨f.toFun + g.toFun, by
    obtain ⟨Cf, hCf⟩ := f.bdd'
    obtain ⟨Cg, hCg⟩ := g.bdd'
    exact ⟨Cf + Cg, fun y ↦ (abs_add_le _ _).trans (add_le_add (hCf y) (hCg y))⟩⟩

instance instSub : Sub (BoundedFun Y) where
  sub f g := ⟨f.toFun - g.toFun, by
    obtain ⟨Cf, hCf⟩ := f.bdd'
    obtain ⟨Cg, hCg⟩ := g.bdd'
    exact ⟨Cf + Cg, fun y ↦ (abs_sub _ _).trans (add_le_add (hCf y) (hCg y))⟩⟩

instance instSMulNat : SMul ℕ (BoundedFun Y) where
  smul n f := ⟨n • f.toFun, by
    obtain ⟨C, hC⟩ := f.bdd'
    exact ⟨(n : ℝ) * C, fun y ↦ by
      simpa only [Pi.smul_apply, nsmul_eq_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using
        mul_le_mul_of_nonneg_left (hC y) (Nat.cast_nonneg (α := ℝ) n)⟩⟩

instance instSMulInt : SMul ℤ (BoundedFun Y) where
  smul n f := ⟨n • f.toFun, by
    obtain ⟨C, hC⟩ := f.bdd'
    exact ⟨|(n : ℝ)| * C, fun y ↦ by
      simpa only [Pi.smul_apply, zsmul_eq_mul, abs_mul] using
        mul_le_mul_of_nonneg_left (hC y) (abs_nonneg (n : ℝ))⟩⟩

instance instSMulReal : SMul ℝ (BoundedFun Y) where
  smul c f := ⟨c • f.toFun, by
    obtain ⟨C, hC⟩ := f.bdd'
    exact ⟨|c| * C, fun y ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul, abs_mul] using
        mul_le_mul_of_nonneg_left (hC y) (abs_nonneg c)⟩⟩

instance instMul : Mul (BoundedFun Y) where
  mul f g := ⟨f.toFun * g.toFun, by
    obtain ⟨Cf, hCf⟩ := f.bdd'
    obtain ⟨Cg, hCg⟩ := g.bdd'
    exact ⟨max 0 Cf * max 0 Cg, fun y ↦ by
      simpa only [Pi.mul_apply, abs_mul] using mul_le_mul
        ((hCf y).trans (le_max_right 0 Cf)) ((hCg y).trans (le_max_right 0 Cg))
        (abs_nonneg _) (le_max_left 0 Cf)⟩⟩

instance instPowNat : Pow (BoundedFun Y) ℕ where
  pow f n := ⟨f.toFun ^ n, by
    obtain ⟨C, hC⟩ := f.bdd'
    exact ⟨(max 0 C) ^ n, fun y ↦ by
      simpa only [Pi.pow_apply, abs_pow] using
        pow_le_pow_left₀ (abs_nonneg _) ((hC y).trans (le_max_right 0 C)) n⟩⟩

instance instNatCast : NatCast (BoundedFun Y) where
  natCast n := ⟨fun _ ↦ n, ⟨n, fun _ ↦ by simp⟩⟩

instance instIntCast : IntCast (BoundedFun Y) where
  intCast n := ⟨fun _ ↦ n, ⟨|(n : ℝ)|, fun _ ↦ le_rfl⟩⟩

instance instSup : Max (BoundedFun Y) where
  max f g := ⟨f.toFun ⊔ g.toFun, by
    obtain ⟨Cf, hCf⟩ := f.bdd'
    obtain ⟨Cg, hCg⟩ := g.bdd'
    refine ⟨max Cf Cg, fun y ↦ ?_⟩
    simp only [Pi.sup_apply]
    rcases le_total (f.toFun y) (g.toFun y) with h | h
    · rw [sup_eq_right.mpr h]; exact (hCg y).trans (le_max_right _ _)
    · rw [sup_eq_left.mpr h]; exact (hCf y).trans (le_max_left _ _)⟩

instance instInf : Min (BoundedFun Y) where
  min f g := ⟨f.toFun ⊓ g.toFun, by
    obtain ⟨Cf, hCf⟩ := f.bdd'
    obtain ⟨Cg, hCg⟩ := g.bdd'
    refine ⟨max Cf Cg, fun y ↦ ?_⟩
    simp only [Pi.inf_apply]
    rcases le_total (f.toFun y) (g.toFun y) with h | h
    · rw [inf_eq_left.mpr h]; exact (hCf y).trans (le_max_left _ _)
    · rw [inf_eq_right.mpr h]; exact (hCg y).trans (le_max_right _ _)⟩

@[simp, grind =] theorem coe_zero (y : Y) : ((0 : BoundedFun Y) : Y → ℝ) y = 0 := rfl

@[simp, grind =] theorem coe_one (y : Y) : ((1 : BoundedFun Y) : Y → ℝ) y = 1 := rfl

@[simp, grind =] theorem coe_neg (f : BoundedFun Y) (y : Y) : (-f : BoundedFun Y) y = -f y := rfl

@[simp, grind =] theorem coe_add (f g : BoundedFun Y) (y : Y) :
    (f + g : BoundedFun Y) y = f y + g y := rfl

@[simp, grind =] theorem coe_sub (f g : BoundedFun Y) (y : Y) :
    (f - g : BoundedFun Y) y = f y - g y := rfl

@[simp, grind =] theorem coe_smul (c : ℝ) (f : BoundedFun Y) (y : Y) :
    (c • f : BoundedFun Y) y = c * f y := rfl

@[simp, grind =] theorem coe_mul (f g : BoundedFun Y) (y : Y) :
    (f * g : BoundedFun Y) y = f y * g y := rfl

@[simp, grind =] theorem coe_sup (f g : BoundedFun Y) (y : Y) :
    (f ⊔ g : BoundedFun Y) y = f y ⊔ g y := rfl

@[simp, grind =] theorem coe_inf (f g : BoundedFun Y) (y : Y) :
    (f ⊓ g : BoundedFun Y) y = f y ⊓ g y := rfl

instance instCommRing : CommRing (BoundedFun Y) := fast_instance%
  DFunLike.coe_injective.commRing _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp, grind =]
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → BoundedFun Y) (y : Y) :
    (∑ i ∈ s, f i : BoundedFun Y) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance instModule : Module ℝ (BoundedFun Y) := fast_instance%
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

instance instAlgebra : Algebra ℝ (BoundedFun Y) :=
  Algebra.ofModule (fun r x y ↦ ext fun t ↦ mul_assoc r (x t) (y t))
    (fun r x y ↦ ext fun t ↦ by simp only [coe_smul, coe_mul, mul_left_comm])

instance instPartialOrder : PartialOrder (BoundedFun Y) := fast_instance%
  PartialOrder.lift (DFunLike.coe : BoundedFun Y → Y → ℝ) DFunLike.coe_injective

theorem le_def {f g : BoundedFun Y} : f ≤ g ↔ ∀ y : Y, f y ≤ g y := Iff.rfl

instance instLattice : Lattice (BoundedFun Y) := fast_instance%
  DFunLike.coe_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BoundedFun Y) where
  add_le_add_left a b h c y := by
    change (a + c : BoundedFun Y) y ≤ (b + c : BoundedFun Y) y
    rw [coe_add, coe_add]
    exact add_le_add (h y) le_rfl

instance instPosSMulMono : PosSMulMono ℝ (BoundedFun Y) :=
  PosSMulMono.lift DFunLike.coe .rfl (fun _ _ ↦ rfl)

@[simp, grind =]
theorem coe_abs (f : BoundedFun Y) (y : Y) : (|f| : BoundedFun Y) y = |f y| := by
  rw [abs, abs, coe_sup, coe_neg]

end AlgebraAndOrder

section NormAndCompleteness

variable {Y : Type*}

/-- Supremum norm on `BoundedFun Y`: `‖f‖ = sInf {C : ℝ | 0 ≤ C ∧ ∀ y : Y, |f y| ≤ C}`. -/
noncomputable instance instNorm : Norm (BoundedFun Y) where
  norm f := sInf {C : ℝ | 0 ≤ C ∧ ∀ y : Y, |f y| ≤ C}

theorem norm_def (f : BoundedFun Y) :
    ‖f‖ = sInf {C : ℝ | 0 ≤ C ∧ ∀ y : Y, |f y| ≤ C} := rfl

noncomputable instance instDist : Dist (BoundedFun Y) where
  dist f g := ‖f - g‖

private theorem norm_set_nonempty (f : BoundedFun Y) :
    {C : ℝ | 0 ≤ C ∧ ∀ y : Y, |f y| ≤ C}.Nonempty :=
  let ⟨C, hC⟩ := f.bounded
  ⟨max 0 C, le_max_left 0 C, fun y ↦ (hC y).trans (le_max_right 0 C)⟩

theorem norm_nonneg' (f : BoundedFun Y) : 0 ≤ ‖f‖ :=
  Real.sInf_nonneg fun _ h ↦ h.1

theorem norm_coe_le_norm (f : BoundedFun Y) (y : Y) : |f y| ≤ ‖f‖ :=
  le_csInf (norm_set_nonempty f) fun _ h ↦ h.2 y

theorem apply_le_norm (f : BoundedFun Y) (y : Y) : f y ≤ ‖f‖ :=
  (le_abs_self (f y)).trans (f.norm_coe_le_norm y)

theorem neg_norm_le_apply (f : BoundedFun Y) (y : Y) : -‖f‖ ≤ f y :=
  neg_le.mp ((neg_le_abs (f y)).trans (f.norm_coe_le_norm y))

theorem norm_le {f : BoundedFun Y} {C : ℝ} (hC : 0 ≤ C) : ‖f‖ ≤ C ↔ ∀ y : Y, |f y| ≤ C :=
  ⟨fun h y ↦ (f.norm_coe_le_norm y).trans h,
    fun h ↦ csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hC, h⟩⟩

theorem norm_le_of_nonempty [Nonempty Y] {f : BoundedFun Y} {C : ℝ} :
    ‖f‖ ≤ C ↔ ∀ y : Y, |f y| ≤ C :=
  ⟨fun h y ↦ (f.norm_coe_le_norm y).trans h,
    fun h ↦ (norm_le ((abs_nonneg (f (Classical.arbitrary Y))).trans (h _))).mpr h⟩

@[simp]
theorem norm_zero_of_isEmpty [IsEmpty Y] (f : BoundedFun Y) : ‖f‖ = 0 :=
  le_antisymm ((norm_le le_rfl).mpr fun y ↦ isEmptyElim y) (norm_nonneg' f)

theorem le_norm_smul_one (f : BoundedFun Y) : f ≤ ‖f‖ • (1 : BoundedFun Y) := fun y ↦ by
  change f y ≤ (‖f‖ • (1 : BoundedFun Y)) y
  simpa [coe_smul, coe_one] using f.apply_le_norm y

theorem norm_zero_eq : ‖(0 : BoundedFun Y)‖ = 0 :=
  le_antisymm ((norm_le le_rfl).mpr fun _ ↦ by simp) (norm_nonneg' 0)

theorem norm_smul_eq (c : ℝ) (f : BoundedFun Y) : ‖c • f‖ = |c| * ‖f‖ := by
  refine le_antisymm ?_ ?_
  · refine (norm_le (mul_nonneg (abs_nonneg c) (norm_nonneg' f))).mpr fun y ↦ ?_
    rw [coe_smul, abs_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, norm_zero_eq]
    · have hc0 : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hc0]
      refine (norm_le (div_nonneg (norm_nonneg' (c • f)) hc0.le)).mpr fun y ↦ ?_
      rw [le_div_iff₀' hc0, ← abs_mul]
      simpa [coe_smul] using (c • f).norm_coe_le_norm y

theorem norm_add_le_add (f g : BoundedFun Y) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ :=
  (norm_le (add_nonneg (norm_nonneg' f) (norm_nonneg' g))).mpr fun y ↦
    (abs_add_le (f y) (g y)).trans (add_le_add (f.norm_coe_le_norm y) (g.norm_coe_le_norm y))

theorem eq_zero_of_norm_eq_zero {f : BoundedFun Y} (hf : ‖f‖ = 0) : f = 0 :=
  ext fun y ↦ abs_nonpos_iff.mp (hf ▸ f.norm_coe_le_norm y)

noncomputable instance instSeminormedAddCommGroup : SeminormedAddCommGroup (BoundedFun Y) where
  __ := instCommRing.toAddCommGroup
  dist := dist
  norm := norm
  dist_self f := by change ‖f - f‖ = 0; rw [sub_self]; exact norm_zero_eq
  dist_comm f g := by
    change ‖f - g‖ = ‖g - f‖
    have h1 : f - g = (-1 : ℝ) • (g - f) := ext fun y ↦ by simp [sub_eq_add_neg, add_comm]
    rw [h1, norm_smul_eq, abs_neg, abs_one, one_mul]
  dist_triangle f g h := by
    change ‖f - h‖ ≤ ‖f - g‖ + ‖g - h‖
    rw [show f - h = (f - g) + (g - h) by abel]
    exact norm_add_le_add _ _
  dist_eq f g := by
    change ‖f - g‖ = ‖-f + g‖
    have h1 : f - g = (-1 : ℝ) • (-f + g) := ext fun y ↦ by simp [sub_eq_add_neg, add_comm]
    rw [h1, norm_smul_eq, abs_neg, abs_one, one_mul]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BoundedFun Y) where
  __ := instSeminormedAddCommGroup
  eq_of_dist_eq_zero hfg := sub_eq_zero.mp (eq_zero_of_norm_eq_zero hfg)

noncomputable instance instNormedSpace : NormedSpace ℝ (BoundedFun Y) where
  __ := instModule
  norm_smul_le c f := (norm_smul_eq c f).le.trans_eq (by rw [Real.norm_eq_abs])

noncomputable instance instSeminormedCommRing : SeminormedCommRing (BoundedFun Y) where
  __ := instCommRing
  __ := instSeminormedAddCommGroup
  norm_mul_le f g := (norm_le (mul_nonneg (norm_nonneg f) (norm_nonneg g))).mpr fun y ↦ by
    rw [coe_mul, abs_mul]
    exact mul_le_mul (f.norm_coe_le_norm y) (g.norm_coe_le_norm y) (abs_nonneg _) (norm_nonneg _)

noncomputable instance instNormedCommRing : NormedCommRing (BoundedFun Y) where
  __ := instSeminormedCommRing
  __ := instNormedAddCommGroup

instance instNormOneClass [Nonempty Y] : NormOneClass (BoundedFun Y) where
  norm_one := le_antisymm ((norm_le zero_le_one).mpr fun _ ↦ by simp) <| by
    simpa using (1 : BoundedFun Y).apply_le_norm (Classical.arbitrary Y)

instance instHasSolidNorm : HasSolidNorm (BoundedFun Y) where
  solid f g h := (norm_le (norm_nonneg g)).mpr fun y ↦ by
    have hy : |f y| ≤ |g y| := by simpa [coe_abs] using h y
    exact hy.trans (g.norm_coe_le_norm y)

theorem norm_eq_iSup (f : BoundedFun Y) : ‖f‖ = ⨆ y : Y, |f y| := by
  by_cases hY : Nonempty Y
  · refine le_antisymm ?_ (ciSup_le fun y ↦ f.norm_coe_le_norm y)
    have hbdd : BddAbove (Set.range fun y : Y ↦ |f y|) :=
      ⟨‖f‖, by rintro _ ⟨y, rfl⟩; exact f.norm_coe_le_norm y⟩
    exact norm_le_of_nonempty.mpr fun y ↦ le_ciSup hbdd y
  · rw [not_nonempty_iff] at hY
    rw [norm_zero_of_isEmpty, iSup_of_empty', Real.sSup_empty]

/-- Completeness of `BoundedFun Y` under the uniform supremum norm. -/
noncomputable instance instCompleteSpace : CompleteSpace (BoundedFun Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ y : Y, CauchySeq fun n ↦ u n y := fun y ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn : dist (u m) (u n) < ε := hN m hm n hn
    rw [dist_eq_norm] at hmn
    exact ((u m - u n).norm_coe_le_norm y).trans_lt hmn
  choose g hg using fun y ↦ cauchySeq_tendsto_of_complete (hpt y)
  have hbdd : ∃ C : ℝ, ∀ y : Y, |g y| ≤ C := by
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu 1 zero_lt_one
    refine ⟨‖u N‖ + 1, fun y ↦ ?_⟩
    refine le_of_tendsto ((continuous_abs.continuousAt.tendsto).comp (hg y)) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlt : dist (u n) (u N) < 1 := hN n hn N le_rfl
    rw [dist_eq_norm] at hlt
    have hdiff : |u n y - u N y| ≤ 1 := ((u n - u N).norm_coe_le_norm y).trans hlt.le
    have htri : |u n y| ≤ |u N y| + |u n y - u N y| := by
      simpa [add_sub_cancel] using abs_add_le (u N y) (u n y - u N y)
    have hNu : |u N y| ≤ ‖u N‖ := (u N).norm_coe_le_norm y
    change |u n y| ≤ ‖u N‖ + 1
    linarith
  let f : BoundedFun Y := ⟨g, hbdd⟩
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u n - f‖ ≤ ε / 2 := (norm_le (half_pos hε).le).mpr fun y ↦ by
    have hlim : Tendsto (fun m ↦ |u n y - u m y|) atTop (𝓝 |u n y - g y|) :=
      continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hg y))
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have hlt : dist (u n) (u m) < ε / 2 := hN n hn m hm
    rw [dist_eq_norm] at hlt
    exact ((u n - u m).norm_coe_le_norm y).trans hlt.le
  linarith

end NormAndCompleteness

section Bridges

/-- Isometric real linear embedding `(Y →ᵇ ℝ) →ₗᵢ[ℝ] BoundedFun Y`. -/
noncomputable def ofBoundedContinuousFunction {Y : Type*} [TopologicalSpace Y] :
    (Y →ᵇ ℝ) →ₗᵢ[ℝ] BoundedFun Y where
  toFun f := ofBounded f ‖f‖ fun y ↦ f.norm_coe_le_norm y
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl
  norm_map' f := le_antisymm
    ((norm_le (norm_nonneg f)).mpr fun y ↦ f.norm_coe_le_norm y)
    ((BoundedContinuousFunction.norm_le (norm_nonneg' _)).mpr fun y ↦
      (ofBounded f ‖f‖ fun y ↦ f.norm_coe_le_norm y).norm_coe_le_norm y)

@[simp, grind =]
theorem ofBoundedContinuousFunction_apply {Y : Type*} [TopologicalSpace Y] (f : Y →ᵇ ℝ) (y : Y) :
    ofBoundedContinuousFunction f y = f y := rfl

theorem ofBoundedContinuousFunction_le_iff {Y : Type*} [TopologicalSpace Y] {f g : Y →ᵇ ℝ} :
    ofBoundedContinuousFunction f ≤ ofBoundedContinuousFunction g ↔ f ≤ g := Iff.rfl

/-- Canonical positive linear map `C(X, ℝ) →ₚ[ℝ] BoundedFun Y` induced by precomposition along
`π : Y → X` when `X` is compact. -/
noncomputable def ofContinuousMapComp {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    (π : Y → X) : C(X, ℝ) →ₚ[ℝ] BoundedFun Y where
  toFun f := ofBounded (fun y ↦ f (π y)) ‖f‖ fun y ↦ f.norm_coe_le_norm (π y)
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl
  monotone' _ _ h y := h (π y)

@[simp, grind =]
theorem ofContinuousMapComp_apply {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    (π : Y → X) (f : C(X, ℝ)) (y : Y) :
    ofContinuousMapComp π f y = f (π y) := rfl

@[simp, grind =]
theorem ofContinuousMapComp_one {X Y : Type*} [TopologicalSpace X] [CompactSpace X] (π : Y → X) :
    ofContinuousMapComp π (1 : C(X, ℝ)) = 1 := ext fun _ ↦ rfl

theorem norm_ofContinuousMapComp_le {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    (π : Y → X) (f : C(X, ℝ)) : ‖ofContinuousMapComp π f‖ ≤ ‖f‖ :=
  (norm_le (norm_nonneg f)).mpr fun y ↦ f.norm_coe_le_norm (π y)

/-- Canonical isometric positive linear embedding `C(X, ℝ) →ₚ[ℝ] BoundedFun X` for compact `X`. -/
noncomputable def ofContinuousMap (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    C(X, ℝ) →ₚ[ℝ] BoundedFun X := ofContinuousMapComp id

@[simp, grind =]
theorem ofContinuousMap_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℝ)) (x : X) : ofContinuousMap X f x = f x := rfl

@[simp, grind =]
theorem ofContinuousMap_one {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    ofContinuousMap X (1 : C(X, ℝ)) = 1 := ext fun _ ↦ rfl

@[simp, grind =]
theorem norm_ofContinuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : C(X, ℝ)) :
    ‖ofContinuousMap X f‖ = ‖f‖ :=
  le_antisymm (norm_ofContinuousMapComp_le id f)
    ((ContinuousMap.norm_le f (norm_nonneg _)).mpr fun x ↦ (ofContinuousMap X f).norm_coe_le_norm x)

theorem ofContinuousMap_le_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f g : C(X, ℝ)} : ofContinuousMap X f ≤ ofContinuousMap X g ↔ f ≤ g :=
  Iff.rfl

/-- Positive linear evaluation functional `f ↦ f y` on `BoundedFun Y`. -/
def evalPosLinearMap {Y : Type*} (y : Y) : BoundedFun Y →ₚ[ℝ] ℝ where
  toFun f := f y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  monotone' _ _ h := h y

@[simp, grind =]
theorem evalPosLinearMap_apply {Y : Type*} (y : Y) (f : BoundedFun Y) :
    evalPosLinearMap y f = f y := rfl

@[simp, grind =]
theorem evalPosLinearMap_one {Y : Type*} (y : Y) :
    evalPosLinearMap y (1 : BoundedFun Y) = 1 := rfl

end Bridges

end BoundedFun

/-! ### 2. Positive Linear Operator Norms on Compact Domains -/

namespace PositiveLinearMap

section OperatorNorm

variable {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]

private lemma continuousMap_le_norm_smul_one (f : C(X, ℝ)) : f ≤ ‖f‖ • (1 : C(X, ℝ)) :=
  ContinuousMap.le_def.mpr fun t ↦ by simpa using f.apply_le_norm t

/-- Pointwise norm bound `|L f y| ≤ L 1 y * ‖f‖` for `L : C(X, ℝ) →ₚ[ℝ] BoundedFun Y`. -/
theorem abs_apply_le_apply_one_mul_norm (L : C(X, ℝ) →ₚ[ℝ] BoundedFun Y) (f : C(X, ℝ)) (y : Y) :
    |L f y| ≤ L 1 y * ‖f‖ :=
  PositiveLinearMap.abs_apply_le_mul_norm
    ((BoundedFun.evalPosLinearMap y).comp L) continuousMap_le_norm_smul_one f

/-- Operator norm bound `‖L f‖ ≤ ‖L 1‖ * ‖f‖` for `L : C(X, ℝ) →ₚ[ℝ] BoundedFun Y`. -/
theorem norm_apply_le_norm_one (L : C(X, ℝ) →ₚ[ℝ] BoundedFun Y) (f : C(X, ℝ)) :
    ‖L f‖ ≤ ‖L 1‖ * ‖f‖ :=
  (BoundedFun.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun y ↦
    (abs_apply_le_apply_one_mul_norm L f y).trans
      (mul_le_mul_of_nonneg_right ((L 1).apply_le_norm y) (norm_nonneg _))

/-- Automatic promotion of `L : C(X, ℝ) →ₚ[ℝ] BoundedFun Y` to a `ContinuousLinearMap`. -/
noncomputable def toCLMBoundedFun (L : C(X, ℝ) →ₚ[ℝ] BoundedFun Y) :
    C(X, ℝ) →L[ℝ] BoundedFun Y :=
  L.toLinearMap.mkContinuous ‖L 1‖ fun f ↦ norm_apply_le_norm_one L f

@[simp, grind =]
theorem toCLMBoundedFun_apply (L : C(X, ℝ) →ₚ[ℝ] BoundedFun Y) (f : C(X, ℝ)) :
    L.toCLMBoundedFun f = L f := rfl

/-- Exact operator norm `‖L.toCLMBoundedFun‖ = ‖L 1‖` for every compact domain `X`. -/
@[simp]
theorem opNorm_toCLMBoundedFun (L : C(X, ℝ) →ₚ[ℝ] BoundedFun Y) :
    ‖L.toCLMBoundedFun‖ = ‖L 1‖ := by
  refine le_antisymm (L.toLinearMap.mkContinuous_norm_le (norm_nonneg (L 1)) _) ?_
  by_cases hX : Nonempty X
  · simpa [norm_one] using L.toCLMBoundedFun.le_opNorm (1 : C(X, ℝ))
  · have hzero : L 1 = 0 := by
      have h1 : (1 : C(X, ℝ)) = 0 := ContinuousMap.ext (not_nonempty_iff.mp hX).elim
      rw [h1, map_zero]
    simp [hzero]

/-- Unit-sphere supremum representation of `‖L.toCLMBoundedFun‖` for nonempty compact `X`. -/
theorem opNorm_toCLMBoundedFun_eq_sSup_unitSphere [Nonempty X]
    (L : C(X, ℝ) →ₚ[ℝ] BoundedFun Y) :
    ‖L.toCLMBoundedFun‖ = sSup {r : ℝ | ∃ ψ : C(X, ℝ), ‖ψ‖ = 1 ∧ r = ‖L ψ‖} := by
  refine le_antisymm ?_ ?_
  · rw [opNorm_toCLMBoundedFun]
    exact le_csSup ⟨‖L.toCLMBoundedFun‖, by
      rintro _ ⟨ψ, hψ, rfl⟩
      exact (L.toCLMBoundedFun.le_opNorm ψ).trans_eq (by simp [hψ])⟩ ⟨1, norm_one, rfl⟩
  · exact Real.sSup_le (by
      rintro _ ⟨ψ, hψ, rfl⟩
      exact (L.toCLMBoundedFun.le_opNorm ψ).trans_eq (by simp [hψ])) (norm_nonneg _)

/-- Operator norm bound `‖L f‖ ≤ ‖L 1‖ * ‖f‖` for `L : C(X, ℝ) →ₚ[ℝ] C(Z, ℝ)`. -/
theorem norm_apply_le_norm_one_continuous [TopologicalSpace Z] [CompactSpace Z]
    (L : C(X, ℝ) →ₚ[ℝ] C(Z, ℝ)) (f : C(X, ℝ)) : ‖L f‖ ≤ ‖L 1‖ * ‖f‖ := by
  have h := norm_apply_le_norm_one ((BoundedFun.ofContinuousMap Z).comp L) f
  change ‖BoundedFun.ofContinuousMap Z (L f)‖ ≤ ‖BoundedFun.ofContinuousMap Z (L 1)‖ * ‖f‖ at h
  simpa only [BoundedFun.norm_ofContinuousMap] using h

/-- Promotion of `L : C(X, ℝ) →ₚ[ℝ] C(Z, ℝ)` to a `ContinuousLinearMap` over compact spaces. -/
noncomputable def toContinuousLinearMapOfCompact [TopologicalSpace Z] [CompactSpace Z]
    (L : C(X, ℝ) →ₚ[ℝ] C(Z, ℝ)) : C(X, ℝ) →L[ℝ] C(Z, ℝ) :=
  L.toLinearMap.mkContinuous ‖L 1‖ fun f ↦ norm_apply_le_norm_one_continuous L f

@[simp, grind =]
theorem toContinuousLinearMapOfCompact_apply [TopologicalSpace Z] [CompactSpace Z]
    (L : C(X, ℝ) →ₚ[ℝ] C(Z, ℝ)) (f : C(X, ℝ)) :
    L.toContinuousLinearMapOfCompact f = L f := rfl

/-- Exact operator norm `‖L.toContinuousLinearMapOfCompact‖ = ‖L 1‖`. -/
@[simp]
theorem opNorm_toContinuousLinearMapOfCompact [TopologicalSpace Z] [CompactSpace Z]
    (L : C(X, ℝ) →ₚ[ℝ] C(Z, ℝ)) : ‖L.toContinuousLinearMapOfCompact‖ = ‖L 1‖ := by
  refine le_antisymm (L.toLinearMap.mkContinuous_norm_le (norm_nonneg (L 1)) _) ?_
  by_cases hX : Nonempty X
  · simpa [norm_one] using L.toContinuousLinearMapOfCompact.le_opNorm (1 : C(X, ℝ))
  · have hzero : L 1 = 0 := by
      have h1 : (1 : C(X, ℝ)) = 0 := ContinuousMap.ext (not_nonempty_iff.mp hX).elim
      rw [h1, map_zero]
    simp [hzero]

/-- Unit-sphere supremum representation of `‖L.toContinuousLinearMapOfCompact‖`. -/
theorem opNorm_toContinuousLinearMapOfCompact_eq_sSup_unitSphere [Nonempty X]
    [TopologicalSpace Z] [CompactSpace Z] (L : C(X, ℝ) →ₚ[ℝ] C(Z, ℝ)) :
    ‖L.toContinuousLinearMapOfCompact‖ = sSup {r : ℝ | ∃ ψ : C(X, ℝ), ‖ψ‖ = 1 ∧ r = ‖L ψ‖} := by
  refine le_antisymm ?_ ?_
  · rw [opNorm_toContinuousLinearMapOfCompact]
    exact le_csSup ⟨‖L.toContinuousLinearMapOfCompact‖, by
      rintro _ ⟨ψ, hψ, rfl⟩
      exact (L.toContinuousLinearMapOfCompact.le_opNorm ψ).trans_eq (by simp [hψ])⟩
      ⟨1, norm_one, rfl⟩
  · exact Real.sSup_le (by
      rintro _ ⟨ψ, hψ, rfl⟩
      exact (L.toContinuousLinearMapOfCompact.le_opNorm ψ).trans_eq (by simp [hψ]))
      (norm_nonneg _)

end OperatorNorm

end PositiveLinearMap
