/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Analysis.LocallyConvex.NuclearKernel
public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import Mathlib.Topology.Algebra.UniformFilterBasis

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Rapidly Decreasing Vector-Valued Sequences on `ℤ^r`

This module develops the locally convex space `LocallyConvex.RapidSeqValued r E` of rapidly
decreasing `E`-valued sequences indexed by `Fin r → ℤ` (equipped with the sup norm) and its scalar
specialization `LocallyConvex.RapidSeq r := RapidSeqValued r ℂ`.

## Main declarations

- `LocallyConvex.RapidSeqValued`, `LocallyConvex.RapidSeq`: carrier structure of rapidly decreasing
  sequences on `Fin r → ℤ` with `FunLike`, `AddCommGroup`, `Module ℂ`, `Module ℝ`, and
  `IsScalarTower ℝ ℂ` instances.
- `LocallyConvex.RapidSeqValued.seminorm`, `LocallyConvex.RapidSeqValued.seminormFamily`,
  `LocallyConvex.RapidSeqValued.withSeminorms`,
  `LocallyConvex.RapidSeqValued.withSeminorms_of_withSeminorms`,
  `LocallyConvex.RapidSeqValued.instT2Space`, `LocallyConvex.RapidSeqValued.instCompleteSpace`,
  `LocallyConvex.RapidSeqValued.instIsFrechetSpace`: weighted sup-seminorms, locally convex
  topology, uniformity, Hausdorff separation, completeness, and Fréchet structure.
- `LocallyConvex.RapidSeqValued.evalCLM`, `LocallyConvex.RapidSeqValued.singleCLM`,
  `LocallyConvex.RapidSeqValued.hasSum_single`: continuous coordinate evaluations, delta sequences,
  and unconditional coordinate expansion.
- `LocallyConvex.RapidSeq.seminorm`, `LocallyConvex.RapidSeq.withSeminorms`,
  `LocallyConvex.RapidSeq.isFrechetSpace`, `LocallyConvex.RapidSeq.isNuclearSpace`: scalar sequence
  seminorms, Fréchet structure, and nuclearity of `RapidSeq r`.
- `LocallyConvex.RapidSeqValued.mapCLM`, `LocallyConvex.RapidSeqValued.congrCLE`,
  `LocallyConvex.RapidSeqValued.zeroCLE`, `LocallyConvex.RapidSeq.zeroCLE`,
  `LocallyConvex.RapidSeqValued.addCLE`: functoriality and canonical zero/splitting isomorphisms.
- `LocallyConvex.RapidSeqValued.completedProjectiveTensorCLE`,
  `LocallyConvex.RapidSeqValued.completedProjectiveTensorLeftCLE`,
  `LocallyConvex.RapidSeq.completedProjectiveTensorCLE`: canonical completed projective tensor
  product isomorphisms `E ⊗̂_π s(ℤ^r) ≃L[ℂ] s(ℤ^r, E)`, `s(ℤ^r) ⊗̂_π E ≃L[ℂ] s(ℤ^r, E)`, and
  `s(ℤ^{r₁}) ⊗̂_π s(ℤ^{r₂}) ≃L[ℂ] s(ℤ^{r₁ + r₂})`.
-/

open Filter Set Topology UniformSpace
open scoped BigOperators ComplexOrder NNReal TensorProduct Uniformity

@[expose] public section

namespace LocallyConvex

/-! ### Private helper lemmas -/

private theorem polynormableSpace_of_locallyConvexSpace
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] [LocallyConvexSpace ℝ E] :
    PolynormableSpace ℂ E := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have : LocallyConvexSpace ℂ E :=
    LocallyConvexSpace.ofBasisZero ℂ E _ _ (LocallyConvexSpace.convex_basis_zero ℝ E)
      fun _ hs ↦ convex_RCLike_iff_convex_real.mpr hs.2
  exact LocallyConvexSpace.toPolynormableSpace

private theorem finite_norm_le (r : ℕ) (R : ℝ) :
    {z : Fin r → ℤ | ‖z‖ ≤ R}.Finite := by
  let B : ℤ := ⌈R⌉
  refine (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (-B) B).finite_toSet.subset fun z hz ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have h1 : |(z i : ℝ)| ≤ (B : ℝ) := by
    calc |(z i : ℝ)| = ‖z i‖ := (Int.norm_eq_abs (z i)).symm
      _ ≤ ‖z‖ := norm_le_pi_norm z i
      _ ≤ R := hz
      _ ≤ (B : ℝ) := Int.le_ceil R
  rw [Finset.mem_Icc]
  exact ⟨by exact_mod_cast (abs_le.1 h1).1, by exact_mod_cast (abs_le.1 h1).2⟩

private theorem norm_append {r₁ r₂ : ℕ} (z₁ : Fin r₁ → ℤ) (z₂ : Fin r₂ → ℤ) :
    ‖Fin.append z₁ z₂‖ = max ‖z₁‖ ‖z₂‖ := by
  simp only [Pi.norm_def, ← NNReal.coe_max]
  congr 1
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (max_le ?_ ?_)
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.append_left]
      exact le_max_of_le_left (Finset.le_sup (f := fun i ↦ ‖z₁ i‖₊) (Finset.mem_univ i))
    · rw [Fin.append_right]
      exact le_max_of_le_right (Finset.le_sup (f := fun j ↦ ‖z₂ j‖₊) (Finset.mem_univ j))
  · refine Finset.sup_le fun i _ ↦ ?_
    have h := Finset.le_sup (f := fun k ↦ ‖Fin.append z₁ z₂ k‖₊)
      (Finset.mem_univ (Fin.castAdd r₂ i))
    simpa only [Fin.append_left] using h
  · refine Finset.sup_le fun j _ ↦ ?_
    have h := Finset.le_sup (f := fun k ↦ ‖Fin.append z₁ z₂ k‖₊)
      (Finset.mem_univ (Fin.natAdd r₁ j))
    simpa only [Fin.append_right] using h

private theorem one_add_norm_pos {r : ℕ} (z : Fin r → ℤ) : 0 < 1 + ‖z‖ := by
  linarith [norm_nonneg z]

private theorem one_le_one_add_norm {r : ℕ} (z : Fin r → ℤ) : 1 ≤ 1 + ‖z‖ := by
  linarith [norm_nonneg z]

/-! ### Carrier and algebraic structure -/

/-- Rapidly decreasing `E`-valued sequences indexed by `Fin r → ℤ`: functions
`a : (Fin r → ℤ) → E` such that `(1 + ‖z‖) ^ k * p (a z)` is uniformly bounded on `Fin r → ℤ`
for every continuous `ℂ`-seminorm `p` on `E` and every `k : ℕ`, where `Fin r → ℤ` carries the
sup norm. -/
structure RapidSeqValued (r : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] where
  /-- The underlying `E`-valued sequence on `Fin r → ℤ`. -/
  toFun : (Fin r → ℤ) → E
  /-- Rapid decay: `(1 + ‖z‖) ^ k * p (toFun z)` is uniformly bounded for every continuous
  seminorm `p` and exponent `k`. -/
  decay' : ∀ (p : Seminorm ℂ E), Continuous p → ∀ k : ℕ,
    ∃ C : ℝ, ∀ z : Fin r → ℤ, (1 + ‖z‖) ^ k * p (toFun z) ≤ C

/-- Rapidly decreasing complex sequences on `Fin r → ℤ`, specialized as `RapidSeqValued r ℂ`. -/
abbrev RapidSeq (r : ℕ) := RapidSeqValued r ℂ

namespace RapidSeqValued

section Algebra

variable {r : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- Coercion of a rapidly decreasing sequence to its underlying function `(Fin r → ℤ) → E`. -/
instance instFunLike : FunLike (RapidSeqValued r E) (Fin r → ℤ) E where
  coe := toFun
  coe_injective a b h := by cases a; cases b; congr

@[ext]
theorem ext {a b : RapidSeqValued r E} (h : ∀ z : Fin r → ℤ, a z = b z) : a = b :=
  DFunLike.ext a b h

@[simp, grind =]
theorem coe_mk (f : (Fin r → ℤ) → E)
    (hf : ∀ (p : Seminorm ℂ E), Continuous p → ∀ k : ℕ,
      ∃ C : ℝ, ∀ z : Fin r → ℤ, (1 + ‖z‖) ^ k * p (f z) ≤ C) :
    ⇑(⟨f, hf⟩ : RapidSeqValued r E) = f := rfl

/-- Rapid decay bound for an element of `RapidSeqValued r E`. -/
theorem decay (a : RapidSeqValued r E) {p : Seminorm ℂ E} (hp : Continuous p) (k : ℕ) :
    ∃ C : ℝ, ∀ z : Fin r → ℤ, (1 + ‖z‖) ^ k * p (a z) ≤ C :=
  a.decay' p hp k

/-- Zero rapidly decreasing sequence. -/
instance instZero : Zero (RapidSeqValued r E) :=
  ⟨⟨0, fun p _ k ↦ ⟨0, fun z ↦ by simp⟩⟩⟩

/-- Inhabited instance via `0`. -/
instance instInhabited : Inhabited (RapidSeqValued r E) := ⟨0⟩

/-- Pointwise addition of rapidly decreasing sequences. -/
instance instAdd : Add (RapidSeqValued r E) :=
  ⟨fun a b ↦ ⟨fun z ↦ a z + b z, fun p hp k ↦ by
    obtain ⟨C₁, hC₁⟩ := a.decay hp k
    obtain ⟨C₂, hC₂⟩ := b.decay hp k
    refine ⟨C₁ + C₂, fun z ↦ ?_⟩
    calc (1 + ‖z‖) ^ k * p (a z + b z)
        ≤ (1 + ‖z‖) ^ k * (p (a z) + p (b z)) :=
          mul_le_mul_of_nonneg_left (map_add_le_add p _ _) (pow_nonneg (one_add_norm_pos z).le k)
      _ = (1 + ‖z‖) ^ k * p (a z) + (1 + ‖z‖) ^ k * p (b z) := mul_add _ _ _
      _ ≤ C₁ + C₂ := add_le_add (hC₁ z) (hC₂ z)⟩⟩

/-- Pointwise negation of rapidly decreasing sequences. -/
instance instNeg : Neg (RapidSeqValued r E) :=
  ⟨fun a ↦ ⟨fun z ↦ -a z, fun p hp k ↦ by
    obtain ⟨C, hC⟩ := a.decay hp k
    exact ⟨C, fun z ↦ by simpa only [map_neg_eq_map] using hC z⟩⟩⟩

/-- Pointwise subtraction of rapidly decreasing sequences. -/
instance instSub : Sub (RapidSeqValued r E) :=
  ⟨fun a b ↦ ⟨fun z ↦ a z - b z, fun p hp k ↦ by
    obtain ⟨C₁, hC₁⟩ := a.decay hp k
    obtain ⟨C₂, hC₂⟩ := b.decay hp k
    refine ⟨C₁ + C₂, fun z ↦ ?_⟩
    calc (1 + ‖z‖) ^ k * p (a z - b z)
        ≤ (1 + ‖z‖) ^ k * (p (a z) + p (b z)) :=
          mul_le_mul_of_nonneg_left (map_sub_le_add p _ _) (pow_nonneg (one_add_norm_pos z).le k)
      _ = (1 + ‖z‖) ^ k * p (a z) + (1 + ‖z‖) ^ k * p (b z) := mul_add _ _ _
      _ ≤ C₁ + C₂ := add_le_add (hC₁ z) (hC₂ z)⟩⟩

/-- Pointwise `ℂ`-scalar multiplication on `RapidSeqValued r E`. -/
instance instSMul : SMul ℂ (RapidSeqValued r E) :=
  ⟨fun c a ↦ ⟨fun z ↦ c • a z, fun p hp k ↦ by
    obtain ⟨C, hC⟩ := a.decay hp k
    refine ⟨‖c‖ * C, fun z ↦ ?_⟩
    calc (1 + ‖z‖) ^ k * p (c • a z)
        = ‖c‖ * ((1 + ‖z‖) ^ k * p (a z)) := by rw [map_smul_eq_mul]; ring
      _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC z) (norm_nonneg c)⟩⟩

/-- Pointwise `ℝ`-scalar multiplication on `RapidSeqValued r E` via `ℝ → ℂ`. -/
instance instSMulReal : SMul ℝ (RapidSeqValued r E) :=
  ⟨fun c a ↦ (c : ℂ) • a⟩

/-- Pointwise `ℕ`-scalar multiplication on `RapidSeqValued r E`. -/
instance instNSMul : SMul ℕ (RapidSeqValued r E) :=
  ⟨fun n a ↦ ⟨fun z ↦ n • a z, fun p hp k ↦ by
    obtain ⟨C, hC⟩ := ((n : ℂ) • a).decay hp k
    exact ⟨C, fun z ↦ by
      have hz : (1 + ‖z‖) ^ k * p ((n : ℂ) • a z) ≤ C := hC z
      rwa [Nat.cast_smul_eq_nsmul] at hz⟩⟩⟩

/-- Pointwise `ℤ`-scalar multiplication on `RapidSeqValued r E`. -/
instance instZSMul : SMul ℤ (RapidSeqValued r E) :=
  ⟨fun n a ↦ ⟨fun z ↦ n • a z, fun p hp k ↦ by
    obtain ⟨C, hC⟩ := ((n : ℂ) • a).decay hp k
    exact ⟨C, fun z ↦ by
      have hz : (1 + ‖z‖) ^ k * p ((n : ℂ) • a z) ≤ C := hC z
      rwa [Int.cast_smul_eq_zsmul] at hz⟩⟩⟩

instance : IsZeroApply (RapidSeqValued r E) where

instance : IsAddApply (RapidSeqValued r E) where

instance : IsNegApply (RapidSeqValued r E) where

instance : IsSubApply (RapidSeqValued r E) where

instance : IsSMulApply ℂ (RapidSeqValued r E) where

instance : IsSMulApply ℕ (RapidSeqValued r E) where

instance : IsSMulApply ℤ (RapidSeqValued r E) where

@[simp, grind =]
theorem coe_zero (z : Fin r → ℤ) : (0 : RapidSeqValued r E) z = 0 := rfl

@[simp, grind =]
theorem coe_add (a b : RapidSeqValued r E) (z : Fin r → ℤ) : (a + b) z = a z + b z := rfl

@[simp, grind =]
theorem coe_neg (a : RapidSeqValued r E) (z : Fin r → ℤ) : (-a) z = -a z := rfl

@[simp, grind =]
theorem coe_sub (a b : RapidSeqValued r E) (z : Fin r → ℤ) : (a - b) z = a z - b z := rfl

@[simp, grind =]
theorem coe_smul (c : ℂ) (a : RapidSeqValued r E) (z : Fin r → ℤ) : (c • a) z = c • a z := rfl

/-- Additive commutative group structure on `RapidSeqValued r E`. -/
instance instAddCommGroup : AddCommGroup (RapidSeqValued r E) := fast_instance% FunLike.addCommGroup

/-- `ℂ`-module structure on `RapidSeqValued r E`. -/
instance instModule : Module ℂ (RapidSeqValued r E) := fast_instance% FunLike.module

/-- `ℝ`-module structure on `RapidSeqValued r E` obtained by restriction of scalars from `ℂ`. -/
instance instModuleReal : Module ℝ (RapidSeqValued r E) where
  one_smul a := ext fun z ↦ by change ((1 : ℝ) : ℂ) • a z = a z; simp
  mul_smul c₁ c₂ a := ext fun z ↦ by
    change ((c₁ * c₂ : ℝ) : ℂ) • a z = (c₁ : ℂ) • ((c₂ : ℂ) • a z)
    rw [Complex.ofReal_mul, mul_smul]
  smul_zero c := ext fun z ↦ by change (c : ℂ) • (0 : E) = 0; simp
  smul_add c a b := ext fun z ↦ by change (c : ℂ) • (a z + b z) = (c : ℂ) • a z + (c : ℂ) • b z
                                   exact smul_add _ _ _
  add_smul c₁ c₂ a := ext fun z ↦ by
    change ((c₁ + c₂ : ℝ) : ℂ) • a z = (c₁ : ℂ) • a z + (c₂ : ℂ) • a z
    rw [Complex.ofReal_add, add_smul]
  zero_smul a := ext fun z ↦ by change ((0 : ℝ) : ℂ) • a z = 0; simp

/-- Scalar tower `ℝ → ℂ → RapidSeqValued r E`. -/
instance instIsScalarTowerReal : IsScalarTower ℝ ℂ (RapidSeqValued r E) :=
  ⟨fun c₁ c₂ a ↦ ext fun z ↦ by
    change ((c₁ • c₂ : ℂ)) • a z = (c₁ : ℂ) • (c₂ • a z)
    rw [Complex.real_smul, mul_smul]⟩

/-- Evaluation of a finite sum of rapidly decreasing sequences is the pointwise sum. -/
@[grind =]
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → RapidSeqValued r E) (z : Fin r → ℤ) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => simp [his, ih]

end Algebra

/-! ### Seminorms, topology, uniformity, completeness, and Fréchet structure -/

section SeminormsAndTopology

variable {r : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

private lemma bddAbove_range_weighted (a : RapidSeqValued r E)
    {p : Seminorm ℂ E} (hp : Continuous p) (k : ℕ) :
    BddAbove (Set.range fun z : Fin r → ℤ ↦ (1 + ‖z‖) ^ k * p (a z)) := by
  obtain ⟨C, hC⟩ := a.decay hp k
  exact ⟨C, Set.forall_mem_range.2 hC⟩

/-- Weighted sup-seminorm `a ↦ sup_{z : Fin r → ℤ} (1 + ‖z‖) ^ k * p (a z)` on
`RapidSeqValued r E` associated to a continuous seminorm `p` on `E` and exponent `k : ℕ`. -/
noncomputable def seminorm {p : Seminorm ℂ E} (hp : Continuous p) (k : ℕ) :
    Seminorm ℂ (RapidSeqValued r E) where
  toFun a := sSup (Set.range fun z : Fin r → ℤ ↦ (1 + ‖z‖) ^ k * p (a z))
  map_zero' := by
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
    · rintro _ ⟨z, rfl⟩; simp
    · exact le_csSup (bddAbove_range_weighted (0 : RapidSeqValued r E) hp k) ⟨0, by simp⟩
  add_le' a b := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨z, rfl⟩
    calc (1 + ‖z‖) ^ k * p ((a + b) z)
        ≤ (1 + ‖z‖) ^ k * (p (a z) + p (b z)) :=
          mul_le_mul_of_nonneg_left (map_add_le_add p _ _) (pow_nonneg (one_add_norm_pos z).le k)
      _ = (1 + ‖z‖) ^ k * p (a z) + (1 + ‖z‖) ^ k * p (b z) := mul_add _ _ _
      _ ≤ sSup (Set.range fun w ↦ (1 + ‖w‖) ^ k * p (a w)) +
            sSup (Set.range fun w ↦ (1 + ‖w‖) ^ k * p (b w)) :=
          add_le_add (le_csSup (bddAbove_range_weighted a hp k) ⟨z, rfl⟩)
            (le_csSup (bddAbove_range_weighted b hp k) ⟨z, rfl⟩)
  neg' a := by
    congr 1; apply congrArg Set.range; funext z; simp only [coe_neg, map_neg_eq_map]
  smul' c a := by
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
    · rintro _ ⟨z, rfl⟩
      dsimp only
      rw [coe_smul, map_smul_eq_mul]
      calc (1 + ‖z‖) ^ k * (‖c‖ * p (a z))
          = ‖c‖ * ((1 + ‖z‖) ^ k * p (a z)) := by ring
        _ ≤ ‖c‖ * sSup (Set.range fun w ↦ (1 + ‖w‖) ^ k * p (a w)) :=
          mul_le_mul_of_nonneg_left (le_csSup (bddAbove_range_weighted a hp k) ⟨z, rfl⟩)
            (norm_nonneg c)
    · by_cases hc : ‖c‖ = 0
      · rw [hc, zero_mul]
        exact le_trans (by positivity)
          (le_csSup (bddAbove_range_weighted (c • a) hp k) ⟨0, rfl⟩)
      · have hcpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
        rw [← le_div_iff₀' hcpos]
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨z, rfl⟩
        dsimp only
        rw [le_div_iff₀' hcpos]
        have hle := le_csSup (bddAbove_range_weighted (c • a) hp k) ⟨z, rfl⟩
        dsimp only at hle
        rw [coe_smul, map_smul_eq_mul] at hle
        linarith

/-- Definitional formula for `RapidSeqValued.seminorm`. -/
theorem seminorm_apply {p : Seminorm ℂ E} (hp : Continuous p) (k : ℕ) (a : RapidSeqValued r E) :
    seminorm hp k a = sSup (Set.range fun z : Fin r → ℤ ↦ (1 + ‖z‖) ^ k * p (a z)) := rfl

/-- Each weighted coordinate seminorm `(1 + ‖z‖) ^ k * p (a z)` is bounded by `seminorm hp k a`. -/
theorem pow_mul_seminorm_le_seminorm {p : Seminorm ℂ E} (hp : Continuous p) (k : ℕ)
    (a : RapidSeqValued r E) (z : Fin r → ℤ) :
    (1 + ‖z‖) ^ k * p (a z) ≤ seminorm hp k a :=
  le_csSup (bddAbove_range_weighted a hp k) ⟨z, rfl⟩

/-- Upper-bound characterization of `RapidSeqValued.seminorm`. -/
theorem seminorm_le_iff {p : Seminorm ℂ E} (hp : Continuous p) (k : ℕ)
    (a : RapidSeqValued r E) {C : ℝ} :
    seminorm hp k a ≤ C ↔ ∀ z : Fin r → ℤ, (1 + ‖z‖) ^ k * p (a z) ≤ C := by
  rw [seminorm_apply, csSup_le_iff (bddAbove_range_weighted a hp k) (Set.range_nonempty _)]
  exact ⟨fun h z ↦ h _ ⟨z, rfl⟩, fun h _ ⟨z, hz⟩ ↦ hz ▸ h z⟩

/-- Monotonicity of `RapidSeqValued.seminorm` in both the target seminorm `p` and exponent `k`. -/
theorem seminorm_mono {p q : Seminorm ℂ E} (hp : Continuous p) (hq : Continuous q)
    (hpq : p ≤ q) {k l : ℕ} (hkl : k ≤ l) :
    seminorm (r := r) hp k ≤ seminorm (r := r) hq l := fun a ↦
  (seminorm_le_iff hp k a).2 fun z ↦
    calc (1 + ‖z‖) ^ k * p (a z)
        ≤ (1 + ‖z‖) ^ l * q (a z) :=
          mul_le_mul (pow_le_pow_right₀ (one_le_one_add_norm z) hkl) (hpq (a z))
            (apply_nonneg p _) (pow_nonneg (one_add_norm_pos z).le l)
      _ ≤ seminorm hq l a := pow_mul_seminorm_le_seminorm hq l a z

variable (r E) in
/-- The defining family of weighted sup-seminorms on `RapidSeqValued r E`. -/
noncomputable def seminormFamily :
    SeminormFamily ℂ (RapidSeqValued r E) ({p : Seminorm ℂ E // Continuous p} × ℕ) :=
  fun pk ↦ seminorm pk.1.2 pk.2

@[simp]
theorem seminormFamily_apply (pk : {p : Seminorm ℂ E // Continuous p} × ℕ)
    (a : RapidSeqValued r E) :
    seminormFamily r E pk a = seminorm pk.1.2 pk.2 a := rfl

/-- The locally convex topology on `RapidSeqValued r E` generated by `seminormFamily r E`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (RapidSeqValued r E) :=
  (seminormFamily r E).moduleFilterBasis.topology

/-- The topology of `RapidSeqValued r E` is generated by `seminormFamily r E`. -/
theorem withSeminorms : WithSeminorms (seminormFamily r E) := ⟨rfl⟩

/-- `RapidSeqValued r E` is a topological additive group. -/
noncomputable instance instIsTopologicalAddGroup : IsTopologicalAddGroup (RapidSeqValued r E) :=
  withSeminorms.isTopologicalAddGroup

/-- Translation-invariant uniformity on `RapidSeqValued r E`. -/
noncomputable instance instUniformSpace : UniformSpace (RapidSeqValued r E) :=
  IsTopologicalAddGroup.rightUniformSpace (RapidSeqValued r E)

/-- `RapidSeqValued r E` is a uniform additive group. -/
noncomputable instance instIsUniformAddGroup : IsUniformAddGroup (RapidSeqValued r E) :=
  isUniformAddGroup_of_addCommGroup

/-- Joint continuity of `ℂ`-scalar multiplication on `RapidSeqValued r E`. -/
noncomputable instance instContinuousSMul : ContinuousSMul ℂ (RapidSeqValued r E) :=
  withSeminorms.continuousSMul

/-- Joint continuity of `ℝ`-scalar multiplication on `RapidSeqValued r E`. -/
noncomputable instance instContinuousSMulReal : ContinuousSMul ℝ (RapidSeqValued r E) :=
  IsScalarTower.continuousSMul ℂ

/-- `RapidSeqValued r E` is polynormable over `ℂ`. -/
noncomputable instance instPolynormableSpace : PolynormableSpace ℂ (RapidSeqValued r E) :=
  withSeminorms.toPolynormableSpace

/-- `RapidSeqValued r E` is locally convex over `ℝ`. -/
noncomputable instance instLocallyConvexSpace : LocallyConvexSpace ℝ (RapidSeqValued r E) :=
  withSeminorms.toLocallyConvexSpace

/-- Every defining weighted seminorm `RapidSeqValued.seminorm hp k` is continuous. -/
@[fun_prop]
theorem continuous_seminorm {p : Seminorm ℂ E} (hp : Continuous p) (k : ℕ) :
    Continuous (seminorm (r := r) hp k) :=
  withSeminorms.continuous_seminorm (⟨p, hp⟩, k)

/-- If `E` has topology generated by a `ℂ`-seminorm family `f`, then `RapidSeqValued r E` has
topology generated by `(i, k) ↦ RapidSeqValued.seminorm (hf.continuous_seminorm i) k`. -/
theorem withSeminorms_of_withSeminorms {ι : Type*} {f : SeminormFamily ℂ E ι}
    (hf : WithSeminorms f) :
    WithSeminorms (fun ik : ι × ℕ ↦
      seminorm (r := r) (hf.continuous_seminorm ik.1) ik.2) := by
  classical
  refine withSeminorms.congr ?_ ?_
  · intro ik
    refine ⟨{(⟨f ik.1, hf.continuous_seminorm ik.1⟩, ik.2)}, 1, fun a ↦ ?_⟩
    simp
  · intro ⟨⟨p, hp⟩, k⟩
    obtain ⟨s, C, -, hs⟩ := Seminorm.bound_of_continuous hf p hp
    let g : SeminormFamily ℂ (RapidSeqValued r E) (ι × ℕ) :=
      fun ik ↦ seminorm (r := r) (hf.continuous_seminorm ik.1) ik.2
    let emb : ι → ι × ℕ := fun i ↦ (i, k)
    let t : Finset (ι × ℕ) := s.image emb
    refine ⟨t, C, fun a ↦ ?_⟩
    change seminorm hp k a ≤ (C : ℝ) * (t.sup g) a
    rw [seminorm_le_iff]
    intro z
    have hpos : 0 < (1 + ‖z‖) ^ k := pow_pos (one_add_norm_pos z) k
    have hsup : (s.sup f) (a z) ≤ (t.sup g) a / (1 + ‖z‖) ^ k :=
      Seminorm.finset_sup_apply_le (div_nonneg (apply_nonneg _ a) hpos.le) fun i hi ↦ by
        rw [le_div_iff₀' hpos]
        exact (pow_mul_seminorm_le_seminorm (hf.continuous_seminorm i) k a z).trans
          ((Finset.le_sup (f := g) (Finset.mem_image_of_mem emb hi)) a)
    calc (1 + ‖z‖) ^ k * p (a z)
        ≤ (1 + ‖z‖) ^ k * ((C : ℝ) * (s.sup f) (a z)) :=
          mul_le_mul_of_nonneg_left (hs (a z)) hpos.le
      _ ≤ (1 + ‖z‖) ^ k * ((C : ℝ) * ((t.sup g) a / (1 + ‖z‖) ^ k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsup C.coe_nonneg) hpos.le
      _ = (C : ℝ) * (t.sup g) a := by field_simp [hpos.ne']

private theorem t2Space_of_polynormableSpace [T2Space E] [PolynormableSpace ℂ E] :
    T2Space (RapidSeqValued r E) := by
  have : T1Space (RapidSeqValued r E) := withSeminorms.T1_of_separating fun a ha ↦ by
    have hne : ∃ z : Fin r → ℤ, a z ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha (ext fun z ↦ by simpa using hall z)
    obtain ⟨z, hz⟩ := hne
    obtain ⟨⟨p, hp⟩, hpz⟩ := (PolynormableSpace.withSeminorms ℂ E).separating_of_T1 (a z) hz
    refine ⟨(⟨p, hp⟩, 0), fun h0 ↦ hpz ?_⟩
    have hle : p (a z) ≤ 0 := by
      have h := pow_mul_seminorm_le_seminorm hp 0 a z
      rw [pow_zero, one_mul] at h
      exact h.trans_eq (by simpa [seminormFamily_apply] using h0)
    exact le_antisymm hle (apply_nonneg p _)
  infer_instance

/-- `RapidSeqValued r E` is Hausdorff whenever `E` is a Hausdorff locally convex complex TVS. -/
instance instT2Space [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [LocallyConvexSpace ℝ E] :
    T2Space (RapidSeqValued r E) :=
  have : PolynormableSpace ℂ E := polynormableSpace_of_locallyConvexSpace
  t2Space_of_polynormableSpace

end SeminormsAndTopology

section CompletenessAndFrechet

private theorem continuous_eval_of_polynormableSpace {r : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [PolynormableSpace ℂ E]
    (z : Fin r → ℤ) : Continuous fun a : RapidSeqValued r E ↦ a z := by
  let L : RapidSeqValued r E →ₗ[ℂ] E :=
    { toFun := fun a ↦ a z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact WithSeminorms.continuous_of_isBounded RapidSeqValued.withSeminorms
    (PolynormableSpace.withSeminorms ℂ E) L fun ⟨p, hp⟩ ↦
      ⟨{(⟨p, hp⟩, 0)}, 1, fun a ↦ by
        simpa only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, L, LinearMap.coe_mk,
          AddHom.coe_mk, seminormFamily_apply, pow_zero, one_mul] using
            pow_mul_seminorm_le_seminorm hp 0 a z⟩

private theorem completeSpace_of_polynormableSpace {r : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
    [PolynormableSpace ℂ E] : CompleteSpace (RapidSeqValued r E) := by
  refine ⟨fun {F} hF ↦ ?_⟩
  have : F.NeBot := hF.1
  have hcau_eval : ∀ z : Fin r → ℤ, Cauchy (F.map fun a : RapidSeqValued r E ↦ a z) := fun z ↦ by
    let g : RapidSeqValued r E →+ E :=
      { toFun := fun a ↦ a z, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have huc : UniformContinuous g :=
      uniformContinuous_of_continuousAt_zero g (continuous_eval_of_polynormableSpace z).continuousAt
    exact hF.map huc
  choose lim hlim using fun z : Fin r → ℤ ↦ CompleteSpace.complete (α := E) (hcau_eval z)
  have hbound : ∀ (p : Seminorm ℂ E) (hp : Continuous p) (k : ℕ) {ε : ℝ}, 0 < ε →
      ∃ S ∈ F, ∀ a ∈ S, ∀ z : Fin r → ℤ, (1 + ‖z‖) ^ k * p (lim z - a z) ≤ ε := by
    intro p hp k ε hε
    have hball : {c : RapidSeqValued r E | seminorm hp k c < ε} ∈ 𝓝 (0 : RapidSeqValued r E) :=
      (isOpen_lt (continuous_seminorm hp k) continuous_const).mem_nhds (by simpa using hε)
    have hent : {ab : RapidSeqValued r E × RapidSeqValued r E |
        seminorm hp k (ab.2 - ab.1) < ε} ∈ 𝓤 (RapidSeqValued r E) := by
      rw [uniformity_eq_comap_nhds_zero]
      exact Filter.preimage_mem_comap hball
    obtain ⟨S, hSF, hSS⟩ := Filter.mem_prod_self_iff.1 (hF.2 hent)
    refine ⟨S, hSF, fun a ha z ↦ ?_⟩
    have hlim_z : Tendsto (fun b : RapidSeqValued r E ↦ b z) F (𝓝 (lim z)) := hlim z
    have htend : Tendsto (fun b : RapidSeqValued r E ↦ (1 + ‖z‖) ^ k * p (b z - a z)) F
        (𝓝 ((1 + ‖z‖) ^ k * p (lim z - a z))) :=
      tendsto_const_nhds.mul ((hp.tendsto _).comp (hlim_z.sub tendsto_const_nhds))
    refine le_of_tendsto htend (Filter.mem_of_superset hSF fun b hb ↦ ?_)
    have hba : seminorm hp k (b - a) < ε := hSS (Set.mk_mem_prod ha hb)
    exact (pow_mul_seminorm_le_seminorm hp k (b - a) z).trans hba.le
  have hdecay : ∀ (p : Seminorm ℂ E), Continuous p → ∀ k : ℕ,
      ∃ C : ℝ, ∀ z : Fin r → ℤ, (1 + ‖z‖) ^ k * p (lim z) ≤ C := fun p hp k ↦ by
    obtain ⟨S, hSF, hS⟩ := hbound p hp k one_pos
    obtain ⟨a₀, ha₀⟩ := hF.1.nonempty_of_mem hSF
    refine ⟨1 + seminorm hp k a₀, fun z ↦ ?_⟩
    have h1 : p (lim z) ≤ p (lim z - a₀ z) + p (a₀ z) := by
      simpa only [sub_add_cancel] using map_add_le_add p (lim z - a₀ z) (a₀ z)
    calc (1 + ‖z‖) ^ k * p (lim z)
        ≤ (1 + ‖z‖) ^ k * (p (lim z - a₀ z) + p (a₀ z)) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg (one_add_norm_pos z).le k)
      _ = (1 + ‖z‖) ^ k * p (lim z - a₀ z) + (1 + ‖z‖) ^ k * p (a₀ z) := mul_add _ _ _
      _ ≤ 1 + seminorm hp k a₀ :=
          add_le_add (hS a₀ ha₀ z) (pow_mul_seminorm_le_seminorm hp k a₀ z)
  let aLim : RapidSeqValued r E := ⟨lim, hdecay⟩
  refine ⟨aLim, ?_⟩
  change Tendsto id F (𝓝 aLim)
  rw [withSeminorms.tendsto_nhds]
  intro ⟨⟨p, hp⟩, k⟩ ε hε
  obtain ⟨S, hSF, hS⟩ := hbound p hp k (half_pos hε)
  refine Filter.mem_of_superset hSF fun a ha ↦ ?_
  have hle : seminorm hp k (a - aLim) ≤ ε / 2 := (seminorm_le_iff hp k (a - aLim)).2 fun z ↦ by
    have heq : p ((a - aLim) z) = p (lim z - a z) := by
      rw [coe_sub, ← map_neg_eq_map, neg_sub]; rfl
    rw [heq]
    exact hS a ha z
  exact lt_of_le_of_lt hle (half_lt_self hε)

/-- `RapidSeqValued r E` is complete whenever `E` is a complete locally convex complex
uniform vector space. -/
instance instCompleteSpace {r : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
    [ContinuousSMul ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] [LocallyConvexSpace ℝ E] :
    CompleteSpace (RapidSeqValued r E) :=
  have : PolynormableSpace ℂ E := polynormableSpace_of_locallyConvexSpace
  completeSpace_of_polynormableSpace

/-- `RapidSeqValued r E` is a Fréchet space whenever `E` is a complex Fréchet space. -/
instance instIsFrechetSpace {r : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    [UniformSpace E] [hE : IsFrechetSpace ℂ E] :
    IsFrechetSpace ℂ (RapidSeqValued r E) := by
  have := hE.isUniformAddGroup
  have := hE.t2Space
  have := hE.completeSpace
  obtain ⟨f, -, hf⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := ℂ) (E := E)
  have hws := withSeminorms_of_withSeminorms (r := r) hf
  have : T2Space (RapidSeqValued r E) := t2Space_of_polynormableSpace
  have : CompleteSpace (RapidSeqValued r E) := completeSpace_of_polynormableSpace
  exact IsFrechetSpace.of_withSeminorms hws

end CompletenessAndFrechet

/-! ### Coordinate functionals, delta sequences, and unconditional basis expansion -/

section CoordAndSingle

variable {r : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- Continuous coordinate evaluation functional `a ↦ a z` on `RapidSeqValued r E`. -/
noncomputable def evalCLM [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [LocallyConvexSpace ℝ E] (z : Fin r → ℤ) :
    RapidSeqValued r E →L[ℂ] E where
  toFun a := a z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    have : PolynormableSpace ℂ E := polynormableSpace_of_locallyConvexSpace
    exact continuous_eval_of_polynormableSpace z

@[simp]
theorem evalCLM_apply [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [LocallyConvexSpace ℝ E]
    (z : Fin r → ℤ) (a : RapidSeqValued r E) :
    evalCLM z a = a z := rfl

/-- Continuous delta-sequence inclusion `E →L[ℂ] RapidSeqValued r E` supported at `z`. -/
noncomputable def singleCLM [ContinuousSub E] (z : Fin r → ℤ) :
    E →L[ℂ] RapidSeqValued r E where
  toFun x := ⟨fun w ↦ if w = z then x else 0, fun p _ k ↦
    ⟨(1 + ‖z‖) ^ k * p x, fun w ↦ by
      split_ifs with hw
      · subst hw; exact le_rfl
      · simp only [map_zero, mul_zero]
        exact mul_nonneg (pow_nonneg (one_add_norm_pos z).le k) (apply_nonneg p x)⟩⟩
  map_add' x y := ext fun w ↦ by dsimp only [coe_mk, coe_add]; split_ifs <;> simp
  map_smul' c x := ext fun w ↦ by
    dsimp only [coe_mk, coe_smul, RingHom.id_apply]; split_ifs <;> simp
  cont := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, withSeminorms.tendsto_nhds]
    intro ⟨⟨p, hp⟩, k⟩ ε hε
    have hcont : Continuous fun x : E ↦ (1 + ‖z‖) ^ k * p (x - x₀) :=
      continuous_const.mul (hp.comp (continuous_id.sub continuous_const))
    have hval : (1 + ‖z‖) ^ k * p (x₀ - x₀) < ε := by simpa using hε
    filter_upwards [(hcont.tendsto x₀).eventually_lt_const hval] with x hx
    refine lt_of_le_of_lt ((seminorm_le_iff hp k _).2 fun w ↦ ?_) hx
    rw [coe_sub, coe_mk, coe_mk]
    split_ifs with hw
    · subst hw; exact le_rfl
    · simp only [sub_self, map_zero, mul_zero]
      exact mul_nonneg (pow_nonneg (one_add_norm_pos z).le k) (apply_nonneg p _)

theorem singleCLM_apply [ContinuousSub E] (z : Fin r → ℤ) (x : E) (w : Fin r → ℤ) :
    singleCLM z x w = if w = z then x else 0 := rfl

@[simp, grind =]
theorem singleCLM_apply_self [ContinuousSub E] (z : Fin r → ℤ) (x : E) :
    singleCLM z x z = x := by
  simp [singleCLM_apply]

@[simp, grind =]
theorem singleCLM_apply_ne [ContinuousSub E] {z w : Fin r → ℤ} (h : w ≠ z) (x : E) :
    singleCLM z x w = 0 := by
  simp [singleCLM_apply, h]

@[simp, grind =]
theorem seminorm_singleCLM [ContinuousSub E] {p : Seminorm ℂ E} (hp : Continuous p) (k : ℕ)
    (z : Fin r → ℤ) (x : E) :
    seminorm hp k (singleCLM z x) = (1 + ‖z‖) ^ k * p x := by
  refine le_antisymm ((seminorm_le_iff hp k _).2 fun w ↦ ?_) ?_
  · rw [singleCLM_apply]
    split_ifs with hw
    · subst hw; exact le_rfl
    · simp only [map_zero, mul_zero]
      exact mul_nonneg (pow_nonneg (one_add_norm_pos z).le k) (apply_nonneg p x)
  · simpa only [singleCLM_apply_self] using pow_mul_seminorm_le_seminorm hp k (singleCLM z x) z

/-- Unconditional coordinate expansion: every `a : RapidSeqValued r E` is the unconditional sum
`∑' z, singleCLM z (a z)` in `RapidSeqValued r E`. -/
theorem hasSum_single [ContinuousSub E] (a : RapidSeqValued r E) :
    HasSum (fun z : Fin r → ℤ ↦ singleCLM z (a z)) a := by
  rw [HasSum, withSeminorms.tendsto_nhds]
  intro ⟨⟨p, hp⟩, k⟩ ε hε
  obtain ⟨C, hC⟩ := a.decay hp (k + 1)
  let R : ℝ := max (2 * C / ε) 0
  let s₀ : Finset (Fin r → ℤ) := (finite_norm_le r R).toFinset
  change ∀ᶠ s : Finset (Fin r → ℤ) in atTop,
    seminormFamily r E (⟨p, hp⟩, k) ((∑ z ∈ s, singleCLM z (a z)) - a) < ε
  rw [Filter.eventually_atTop]
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hle : seminorm hp k ((∑ z ∈ s, singleCLM z (a z)) - a) ≤ ε / 2 := by
    rw [seminorm_le_iff]
    intro w
    have hcoord : ((∑ z ∈ s, singleCLM z (a z)) - a) w = if w ∈ s then 0 else -a w := by
      rw [coe_sub, coe_sum]
      have hsum : ∑ z ∈ s, singleCLM z (a z) w = if w ∈ s then a w else 0 := by
        simp only [singleCLM_apply, Finset.sum_ite_eq]
      rw [hsum]
      split_ifs <;> simp
    rw [hcoord]
    split_ifs with hws
    · simp only [map_zero, mul_zero]; exact (half_pos hε).le
    · rw [map_neg_eq_map]
      have hw0 : w ∉ s₀ := fun h ↦ hws (hs h)
      have hR : R < ‖w‖ := by
        simpa only [s₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] using hw0
      have h1w : 2 * C / ε < 1 + ‖w‖ := by linarith [le_max_left (2 * C / ε) 0]
      have hpos : 0 < 1 + ‖w‖ := one_add_norm_pos w
      have hCw : (1 + ‖w‖) ^ k * p (a w) * (1 + ‖w‖) ≤ C := by
        simpa only [pow_succ, mul_assoc, mul_comm (1 + ‖w‖) (p (a w))] using hC w
      have hbound : (1 + ‖w‖) ^ k * p (a w) ≤ C / (1 + ‖w‖) := (le_div_iff₀ hpos).2 hCw
      refine hbound.trans ?_
      rw [div_le_iff₀ hpos]
      have hmul := mul_lt_mul_of_pos_right h1w (half_pos hε)
      have hlhs : 2 * C / ε * (ε / 2) = C := by field_simp [hε.ne']
      linarith
  exact lt_of_le_of_lt hle (half_lt_self hε)

end CoordAndSingle

end RapidSeqValued

/-! ### Functoriality and zero / addition isomorphisms -/

namespace RapidSeqValued

section Functoriality

variable {r : ℕ} {E F : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

/-- Functorial pushforward `RapidSeqValued r E →L[ℂ] RapidSeqValued r F` induced by a continuous
linear map `f : E →L[ℂ] F`. -/
noncomputable def mapCLM (f : E →L[ℂ] F) : RapidSeqValued r E →L[ℂ] RapidSeqValued r F where
  toFun a :=
    { toFun := fun z ↦ f (a z)
      decay' := fun q hq k ↦ by
        obtain ⟨C, hC⟩ := a.decay (p := q.comp f.toLinearMap) (hq.comp f.continuous) k
        exact ⟨C, fun z ↦ hC z⟩ }
  map_add' a b := ext fun z ↦ map_add f (a z) (b z)
  map_smul' c a := ext fun z ↦ map_smul f c (a z)
  cont := by
    let L : RapidSeqValued r E →ₗ[ℂ] RapidSeqValued r F :=
      { toFun := fun a ↦
          ⟨fun z ↦ f (a z),
            fun q hq k ↦ a.decay (p := q.comp f.toLinearMap) (hq.comp f.continuous) k⟩
        map_add' := fun a b ↦ ext fun z ↦ map_add f (a z) (b z)
        map_smul' := fun c a ↦ ext fun z ↦ map_smul f c (a z) }
    exact WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms L fun ⟨⟨q, hq⟩, k⟩ ↦
      ⟨{(⟨q.comp f.toLinearMap, hq.comp f.continuous⟩, k)}, 1, fun a ↦ by
        simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, seminormFamily_apply]
        exact (seminorm_le_iff hq k _).2 fun z ↦
          pow_mul_seminorm_le_seminorm (p := q.comp f.toLinearMap) (hq.comp f.continuous) k a z⟩

@[simp]
theorem mapCLM_apply (f : E →L[ℂ] F) (a : RapidSeqValued r E) (z : Fin r → ℤ) :
    mapCLM f a z = f (a z) := rfl

/-- Continuous linear equivalence `RapidSeqValued r E ≃L[ℂ] RapidSeqValued r F` induced by
`e : E ≃L[ℂ] F`. -/
noncomputable def congrCLE (e : E ≃L[ℂ] F) : RapidSeqValued r E ≃L[ℂ] RapidSeqValued r F :=
  ContinuousLinearEquiv.equivOfInverse
    (mapCLM e.toContinuousLinearMap) (mapCLM e.symm.toContinuousLinearMap)
    (fun a ↦ ext fun z ↦ e.symm_apply_apply (a z))
    (fun b ↦ ext fun z ↦ e.apply_symm_apply (b z))

@[simp]
theorem congrCLE_apply (e : E ≃L[ℂ] F) (a : RapidSeqValued r E) (z : Fin r → ℤ) :
    congrCLE e a z = e (a z) := rfl

@[simp]
theorem congrCLE_symm_apply (e : E ≃L[ℂ] F) (b : RapidSeqValued r F) (z : Fin r → ℤ) :
    (congrCLE e).symm b z = e.symm (b z) := rfl

end Functoriality

section ZeroAndAddCLE

/-- Canonical topological linear isomorphism `RapidSeqValued 0 E ≃L[ℂ] E`. -/
noncomputable def zeroCLE {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [LocallyConvexSpace ℝ E] : RapidSeqValued 0 E ≃L[ℂ] E :=
  ContinuousLinearEquiv.equivOfInverse (evalCLM (0 : Fin 0 → ℤ)) (singleCLM (0 : Fin 0 → ℤ))
    (fun a ↦ ext fun z ↦ by rw [Subsingleton.elim z 0]; simp)
    (fun x ↦ by simp)

@[simp]
theorem zeroCLE_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [LocallyConvexSpace ℝ E] (a : RapidSeqValued 0 E) :
    zeroCLE a = a 0 := rfl

@[simp]
theorem zeroCLE_symm_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [LocallyConvexSpace ℝ E] (x : E) (z : Fin 0 → ℤ) :
    zeroCLE.symm x z = x := by
  change singleCLM (0 : Fin 0 → ℤ) x z = x
  rw [Subsingleton.elim z 0, singleCLM_apply_self]

section AddCLE

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

private theorem norm_le_mul_split {r₁ r₂ : ℕ} (z : Fin (r₁ + r₂) → ℤ) :
    1 + ‖z‖ ≤ (1 + ‖fun i : Fin r₁ ↦ z (Fin.castAdd r₂ i)‖) *
      (1 + ‖fun j : Fin r₂ ↦ z (Fin.natAdd r₁ j)‖) := by
  let splitL : Fin r₁ → ℤ := fun i ↦ z (Fin.castAdd r₂ i)
  let splitR : Fin r₂ → ℤ := fun j ↦ z (Fin.natAdd r₁ j)
  have happ : Fin.append splitL splitR = z := by
    ext k; exact Fin.addCases (fun i ↦ by simp [splitL]) (fun j ↦ by simp [splitR]) k
  have hnorm : ‖z‖ = max ‖splitL‖ ‖splitR‖ := by
    conv_lhs => rw [← happ]
    exact norm_append splitL splitR
  rw [hnorm]
  have h1 := norm_nonneg splitL
  have h2 := norm_nonneg splitR
  rcases max_cases ‖splitL‖ ‖splitR‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

private theorem addForward_bound {r₁ r₂ : ℕ} (a : RapidSeqValued r₁ (RapidSeqValued r₂ E))
    {p : Seminorm ℂ E} (hp : Continuous p) (k : ℕ) (z : Fin (r₁ + r₂) → ℤ) :
    (1 + ‖z‖) ^ k * p (a (fun i ↦ z (Fin.castAdd r₂ i)) (fun j ↦ z (Fin.natAdd r₁ j))) ≤
      seminorm (continuous_seminorm (r := r₂) hp k) k a :=
  calc (1 + ‖z‖) ^ k * p (a (fun i ↦ z (Fin.castAdd r₂ i)) (fun j ↦ z (Fin.natAdd r₁ j)))
      ≤ ((1 + ‖fun i : Fin r₁ ↦ z (Fin.castAdd r₂ i)‖) *
          (1 + ‖fun j : Fin r₂ ↦ z (Fin.natAdd r₁ j)‖)) ^ k *
          p (a (fun i ↦ z (Fin.castAdd r₂ i)) (fun j ↦ z (Fin.natAdd r₁ j))) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (one_add_norm_pos z).le (norm_le_mul_split z) k) (apply_nonneg p _)
    _ = (1 + ‖fun i : Fin r₁ ↦ z (Fin.castAdd r₂ i)‖) ^ k *
          ((1 + ‖fun j : Fin r₂ ↦ z (Fin.natAdd r₁ j)‖) ^ k *
            p (a (fun i ↦ z (Fin.castAdd r₂ i)) (fun j ↦ z (Fin.natAdd r₁ j)))) := by
        rw [mul_pow, mul_assoc]
    _ ≤ (1 + ‖fun i : Fin r₁ ↦ z (Fin.castAdd r₂ i)‖) ^ k *
          seminorm hp k (a (fun i ↦ z (Fin.castAdd r₂ i))) :=
        mul_le_mul_of_nonneg_left
          (pow_mul_seminorm_le_seminorm hp k (a (fun i ↦ z (Fin.castAdd r₂ i))) _)
          (pow_nonneg (one_add_norm_pos _).le k)
    _ ≤ seminorm (continuous_seminorm hp k) k a :=
        pow_mul_seminorm_le_seminorm (continuous_seminorm hp k) k a _

private theorem addBackward_slice_decay {r₁ r₂ : ℕ} (b : RapidSeqValued (r₁ + r₂) E)
    (z₁ : Fin r₁ → ℤ) (p : Seminorm ℂ E) (hp : Continuous p) (k : ℕ) :
    ∃ C : ℝ, ∀ z₂ : Fin r₂ → ℤ, (1 + ‖z₂‖) ^ k * p (b (Fin.append z₁ z₂)) ≤ C :=
  ⟨seminorm hp k b, fun z₂ ↦ by
    have hle : 1 + ‖z₂‖ ≤ 1 + ‖Fin.append z₁ z₂‖ := by
      rw [norm_append]; linarith [le_max_right ‖z₁‖ ‖z₂‖]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (one_add_norm_pos z₂).le hle k) (apply_nonneg p _)).trans
      (pow_mul_seminorm_le_seminorm hp k b (Fin.append z₁ z₂))⟩

private theorem addBackward_bound {r₁ r₂ : ℕ} (Q : Seminorm ℂ (RapidSeqValued r₂ E))
    (hQ : Continuous Q) (k₁ : ℕ) :
    ∃ (t : Finset ({p : Seminorm ℂ E // Continuous p} × ℕ)) (C : ℝ≥0),
      ∀ (b : RapidSeqValued (r₁ + r₂) E) (z₁ : Fin r₁ → ℤ),
        (1 + ‖z₁‖) ^ k₁ * Q ⟨fun z₂ ↦ b (Fin.append z₁ z₂), addBackward_slice_decay b z₁⟩ ≤
          (C : ℝ) * (t.sup (seminormFamily (r₁ + r₂) E)) b := by
  classical
  obtain ⟨s, C, -, hs⟩ := Seminorm.bound_of_continuous (withSeminorms (r := r₂) (E := E)) Q hQ
  let φ : ({p : Seminorm ℂ E // Continuous p} × ℕ) →
      ({p : Seminorm ℂ E // Continuous p} × ℕ) := fun pk ↦ (pk.1, k₁ + pk.2)
  let t : Finset ({p : Seminorm ℂ E // Continuous p} × ℕ) := s.image φ
  refine ⟨t, C, fun b z₁ ↦ ?_⟩
  let sl : RapidSeqValued r₂ E := ⟨fun z₂ ↦ b (Fin.append z₁ z₂), addBackward_slice_decay b z₁⟩
  set M : ℝ := (t.sup (seminormFamily (r₁ + r₂) E)) b
  have hpos₁ : 0 < (1 + ‖z₁‖) ^ k₁ := pow_pos (one_add_norm_pos z₁) k₁
  have hsup : (s.sup (seminormFamily r₂ E)) sl ≤ M / (1 + ‖z₁‖) ^ k₁ :=
    Seminorm.finset_sup_apply_le (div_nonneg (apply_nonneg _ b) hpos₁.le) fun pk hpk ↦ by
      rw [seminormFamily_apply, seminorm_le_iff]
      intro z₂
      rw [le_div_iff₀' hpos₁]
      have hle₁ : 1 + ‖z₁‖ ≤ 1 + ‖Fin.append z₁ z₂‖ := by
        rw [norm_append]; linarith [le_max_left ‖z₁‖ ‖z₂‖]
      have hle₂ : 1 + ‖z₂‖ ≤ 1 + ‖Fin.append z₁ z₂‖ := by
        rw [norm_append]; linarith [le_max_right ‖z₁‖ ‖z₂‖]
      calc (1 + ‖z₁‖) ^ k₁ * ((1 + ‖z₂‖) ^ pk.2 * pk.1.1 (b (Fin.append z₁ z₂)))
          = ((1 + ‖z₁‖) ^ k₁ * (1 + ‖z₂‖) ^ pk.2) * pk.1.1 (b (Fin.append z₁ z₂)) := by ring
        _ ≤ ((1 + ‖Fin.append z₁ z₂‖) ^ k₁ * (1 + ‖Fin.append z₁ z₂‖) ^ pk.2) *
              pk.1.1 (b (Fin.append z₁ z₂)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (pow_le_pow_left₀ (one_add_norm_pos z₁).le hle₁ k₁)
                (pow_le_pow_left₀ (one_add_norm_pos z₂).le hle₂ pk.2)
                (pow_nonneg (one_add_norm_pos z₂).le _)
                (pow_nonneg (one_add_norm_pos _).le _))
              (apply_nonneg _ _)
        _ = (1 + ‖Fin.append z₁ z₂‖) ^ (k₁ + pk.2) * pk.1.1 (b (Fin.append z₁ z₂)) := by
            rw [pow_add]
        _ ≤ seminorm pk.1.2 (k₁ + pk.2) b :=
            pow_mul_seminorm_le_seminorm pk.1.2 (k₁ + pk.2) b (Fin.append z₁ z₂)
        _ ≤ M := (Finset.le_sup (f := seminormFamily (r₁ + r₂) E)
            (Finset.mem_image_of_mem φ hpk)) b
  calc (1 + ‖z₁‖) ^ k₁ * Q sl
      ≤ (1 + ‖z₁‖) ^ k₁ * ((C : ℝ) * (s.sup (seminormFamily r₂ E)) sl) :=
        mul_le_mul_of_nonneg_left (hs sl) hpos₁.le
    _ ≤ (1 + ‖z₁‖) ^ k₁ * ((C : ℝ) * (M / (1 + ‖z₁‖) ^ k₁)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsup C.coe_nonneg) hpos₁.le
    _ = (C : ℝ) * M := by field_simp [hpos₁.ne']

/-- Canonical topological linear isomorphism
`RapidSeqValued r₁ (RapidSeqValued r₂ E) ≃L[ℂ] RapidSeqValued (r₁ + r₂) E` via `Fin.append`. -/
noncomputable def addCLE (r₁ r₂ : ℕ) :
    RapidSeqValued r₁ (RapidSeqValued r₂ E) ≃L[ℂ] RapidSeqValued (r₁ + r₂) E where
  toFun a :=
    ⟨fun z ↦ a (fun i ↦ z (Fin.castAdd r₂ i)) (fun j ↦ z (Fin.natAdd r₁ j)),
      fun p hp k ↦ by
        exact ⟨seminorm (continuous_seminorm hp k) k a, fun z ↦ addForward_bound a hp k z⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun b :=
    ⟨fun z₁ ↦ ⟨fun z₂ ↦ b (Fin.append z₁ z₂), fun p hp k ↦ by
        exact addBackward_slice_decay b z₁ p hp k⟩,
      fun Q hQ k₁ ↦ by
        obtain ⟨t, C, htc⟩ := addBackward_bound (r₁ := r₁) (r₂ := r₂) Q hQ k₁
        exact ⟨(C : ℝ) * (t.sup (seminormFamily (r₁ + r₂) E)) b, fun z₁ ↦ htc b z₁⟩⟩
  left_inv a := ext fun z₁ ↦ ext fun z₂ ↦ by
    change a (fun i ↦ Fin.append z₁ z₂ (Fin.castAdd r₂ i))
        (fun j ↦ Fin.append z₁ z₂ (Fin.natAdd r₁ j)) = a z₁ z₂
    simp only [Fin.append_left, Fin.append_right]
  right_inv b := ext fun z ↦ by
    change b (Fin.append (fun i ↦ z (Fin.castAdd r₂ i)) (fun j ↦ z (Fin.natAdd r₁ j))) = b z
    congr 1; ext k
    exact Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) k
  continuous_toFun := by
    let L : RapidSeqValued r₁ (RapidSeqValued r₂ E) →ₗ[ℂ] RapidSeqValued (r₁ + r₂) E :=
      { toFun := fun a ↦
          ⟨fun z ↦ a (fun i ↦ z (Fin.castAdd r₂ i)) (fun j ↦ z (Fin.natAdd r₁ j)),
            fun p hp k ↦
              ⟨seminorm (continuous_seminorm hp k) k a, fun z ↦ addForward_bound a hp k z⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms L fun ⟨⟨p, hp⟩, k⟩ ↦ ?_
    refine ⟨{(⟨seminorm hp k, continuous_seminorm hp k⟩, k)}, 1, fun a ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul, Seminorm.comp_apply, seminormFamily_apply,
      seminormFamily_apply]
    exact (seminorm_le_iff hp k _).2 fun z ↦ addForward_bound a hp k z
  continuous_invFun := by
    let L : RapidSeqValued (r₁ + r₂) E →ₗ[ℂ] RapidSeqValued r₁ (RapidSeqValued r₂ E) :=
      { toFun := fun b ↦
          ⟨fun z₁ ↦ ⟨fun z₂ ↦ b (Fin.append z₁ z₂), addBackward_slice_decay b z₁⟩,
            fun Q hQ k₁ ↦ by
              obtain ⟨t, C, htc⟩ := addBackward_bound (r₁ := r₁) (r₂ := r₂) Q hQ k₁
              exact ⟨(C : ℝ) * (t.sup (seminormFamily (r₁ + r₂) E)) b, fun z₁ ↦ htc b z₁⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms L
      fun ⟨⟨Q, hQ⟩, k₁⟩ ↦ ?_
    obtain ⟨t, C, htc⟩ := addBackward_bound (r₁ := r₁) (r₂ := r₂) Q hQ k₁
    refine ⟨t, C, fun b ↦ ?_⟩
    rw [Seminorm.comp_apply, seminormFamily_apply]
    exact (seminorm_le_iff hQ k₁ _).2 fun z₁ ↦ htc b z₁

@[simp]
theorem addCLE_apply (r₁ r₂ : ℕ) (a : RapidSeqValued r₁ (RapidSeqValued r₂ E))
    (z : Fin (r₁ + r₂) → ℤ) :
    addCLE r₁ r₂ a z = a (fun i ↦ z (Fin.castAdd r₂ i)) (fun j ↦ z (Fin.natAdd r₁ j)) := rfl

theorem addCLE_apply_append (r₁ r₂ : ℕ) (a : RapidSeqValued r₁ (RapidSeqValued r₂ E))
    (z₁ : Fin r₁ → ℤ) (z₂ : Fin r₂ → ℤ) :
    addCLE r₁ r₂ a (Fin.append z₁ z₂) = a z₁ z₂ := by
  simp only [addCLE_apply, Fin.append_left, Fin.append_right]

@[simp]
theorem addCLE_symm_apply (r₁ r₂ : ℕ) (b : RapidSeqValued (r₁ + r₂) E)
    (z₁ : Fin r₁ → ℤ) (z₂ : Fin r₂ → ℤ) :
    (addCLE r₁ r₂).symm b z₁ z₂ = b (Fin.append z₁ z₂) := rfl

end AddCLE

end ZeroAndAddCLE

end RapidSeqValued

/-! ### Scalar rapidly decreasing sequences `RapidSeq r` and nuclearity -/

namespace RapidSeq

section ScalarSeminorms

/-- Weighted sup-seminorm `a ↦ sup_{z : Fin r → ℤ} (1 + ‖z‖) ^ k * ‖a z‖` on `RapidSeq r`. -/
noncomputable def seminorm {r : ℕ} (k : ℕ) : Seminorm ℂ (RapidSeq r) :=
  RapidSeqValued.seminorm (p := normSeminorm ℂ ℂ) continuous_norm k

/-- Definitional formula for `RapidSeq.seminorm`. -/
theorem seminorm_apply {r : ℕ} (k : ℕ) (a : RapidSeq r) :
    seminorm k a = sSup (Set.range fun z : Fin r → ℤ ↦ (1 + ‖z‖) ^ k * ‖a z‖) := rfl

/-- Each weighted coordinate norm `(1 + ‖z‖) ^ k * ‖a z‖` is bounded by `RapidSeq.seminorm k a`. -/
theorem pow_mul_norm_le_seminorm {r : ℕ} (k : ℕ) (a : RapidSeq r) (z : Fin r → ℤ) :
    (1 + ‖z‖) ^ k * ‖a z‖ ≤ seminorm k a :=
  RapidSeqValued.pow_mul_seminorm_le_seminorm (p := normSeminorm ℂ ℂ) continuous_norm k a z

/-- Upper-bound characterization of `RapidSeq.seminorm`. -/
theorem seminorm_le_iff {r : ℕ} (k : ℕ) (a : RapidSeq r) {C : ℝ} :
    seminorm k a ≤ C ↔ ∀ z : Fin r → ℤ, (1 + ‖z‖) ^ k * ‖a z‖ ≤ C :=
  RapidSeqValued.seminorm_le_iff (p := normSeminorm ℂ ℂ) continuous_norm k a

/-- `RapidSeq.seminorm` is monotone nondecreasing in the weight exponent `k`. -/
theorem seminorm_mono {r : ℕ} : Monotone (seminorm (r := r)) :=
  fun _ _ hkl ↦ RapidSeqValued.seminorm_mono continuous_norm continuous_norm le_rfl hkl

@[simp]
theorem seminorm_singleCLM {r : ℕ} (k : ℕ) (z : Fin r → ℤ) (c : ℂ) :
    seminorm k (RapidSeqValued.singleCLM z c) = (1 + ‖z‖) ^ k * ‖c‖ :=
  RapidSeqValued.seminorm_singleCLM (p := normSeminorm ℂ ℂ) continuous_norm k z c

/-- The topology of `RapidSeq r` is generated by the `ℕ`-indexed seminorm family
`RapidSeq.seminorm`. -/
theorem withSeminorms {r : ℕ} : WithSeminorms (seminorm (r := r)) := by
  have h := RapidSeqValued.withSeminorms_of_withSeminorms (r := r) (norm_withSeminorms ℂ ℂ)
  exact h.congr_equiv (Equiv.punitProd ℕ).symm

/-- Canonical topological linear isomorphism `RapidSeq 0 ≃L[ℂ] ℂ`. -/
noncomputable def zeroCLE : RapidSeq 0 ≃L[ℂ] ℂ := RapidSeqValued.zeroCLE

@[simp]
theorem zeroCLE_apply (a : RapidSeq 0) : zeroCLE a = a 0 := rfl

@[simp]
theorem zeroCLE_symm_apply (c : ℂ) (z : Fin 0 → ℤ) : zeroCLE.symm c z = c :=
  RapidSeqValued.zeroCLE_symm_apply c z

/-- `RapidSeq r` is a complex Fréchet space for every `r : ℕ`. -/
instance isFrechetSpace {r : ℕ} : IsFrechetSpace ℂ (RapidSeq r) :=
  have : IsFrechetSpace ℂ ℂ := IsFrechetSpace.of_normed
  RapidSeqValued.instIsFrechetSpace

/-- **Nuclearity of `RapidSeq r`**: the space of rapidly decreasing complex sequences on
`Fin r → ℤ` is nuclear for every `r : ℕ`. -/
instance isNuclearSpace {r : ℕ} : IsNuclearSpace ℂ (RapidSeq r) := by
  rcases r with _ | d
  · have : IsNuclearSpace ℂ ℂ := IsNuclearSpace.of_finiteDimensional
    exact IsNuclearSpace.of_continuousLinearEquiv zeroCLE
  · refine IsNuclearSpace.of_withSeminorms (withSeminorms (r := d + 1))
      seminorm_mono.directed_le fun k ↦ ?_
    let m : ℕ := k + (d + 2)
    have hkm : seminorm (r := d + 1) k ≤ (1 : ℝ≥0) • seminorm (r := d + 1) m := by
      rw [one_smul]; exact seminorm_mono (Nat.le_add_right k (d + 2))
    refine ⟨m, 1, hkm, ?_⟩
    have : Infinite (Fin (d + 1) → ℤ) :=
      Infinite.of_injective (fun n : ℕ ↦ fun _ : Fin (d + 1) ↦ (n : ℤ))
        fun _ _ h ↦ Int.ofNat.inj (congrFun h 0)
    obtain ⟨e⟩ : Nonempty (ℕ ≃ (Fin (d + 1) → ℤ)) :=
      ⟨(Denumerable.ofEncodableOfInfinite _).eqv.symm⟩
    have hbound : ∀ (z : Fin (d + 1) → ℤ) (a : RapidSeq (d + 1)),
        ‖RapidSeqValued.evalCLM z a‖ ≤ ((1 + ‖z‖) ^ m)⁻¹ * seminorm m a := fun z a ↦ by
      rw [RapidSeqValued.evalCLM_apply, ← div_eq_inv_mul,
        le_div_iff₀' (pow_pos (one_add_norm_pos z) m)]
      exact pow_mul_norm_le_seminorm m a z
    let φ : ℕ → StrongDual ℂ (seminorm (r := d + 1) m).LocalCompletion := fun n ↦
      (seminorm (r := d + 1) m).localCompletionLift
        (RapidSeqValued.evalCLM (e n)).toLinearMap ((1 + ‖e n‖) ^ m)⁻¹ (hbound (e n))
    let y : ℕ → (seminorm (r := d + 1) k).LocalCompletion := fun n ↦
      (seminorm (r := d + 1) k).toLocalCompletion (RapidSeqValued.singleCLM (e n) 1)
    have hsum_φy : Summable fun n : ℕ ↦ ‖φ n‖ * ‖y n‖ := by
      have hlat : Summable fun z : Fin (d + 1) → ℤ ↦ ((1 + ‖z‖) ^ (d + 2))⁻¹ := by
        simpa only [Fintype.card_fin] using
          TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin (d + 1))
      refine (hlat.comp_injective e.injective).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      have hWpos : 0 < 1 + ‖e n‖ := one_add_norm_pos (e n)
      have hφn : ‖φ n‖ ≤ ((1 + ‖e n‖) ^ m)⁻¹ :=
        (seminorm (r := d + 1) m).norm_localCompletionLift_le
          (RapidSeqValued.evalCLM (e n)).toLinearMap ((1 + ‖e n‖) ^ m)⁻¹ (by positivity)
          (hbound (e n))
      have hyn : ‖y n‖ = (1 + ‖e n‖) ^ k := by
        simp [y, seminorm_singleCLM]
      calc ‖φ n‖ * ‖y n‖
          ≤ ((1 + ‖e n‖) ^ m)⁻¹ * (1 + ‖e n‖) ^ k := by
            rw [hyn]; exact mul_le_mul_of_nonneg_right hφn (pow_nonneg hWpos.le k)
        _ = ((1 + ‖e n‖) ^ (d + 2))⁻¹ := by
            dsimp only [m]
            rw [pow_add, mul_inv]
            have hWk : (1 + ‖e n‖) ^ k ≠ 0 := (pow_pos hWpos k).ne'
            field_simp [hWk]
    rw [TauCeti.mem_nuclearOperators_iff_exists_hasSum]
    refine ⟨φ, y, hsum_φy, fun u ↦ ?_⟩
    let op : ℕ → (seminorm (r := d + 1) m).LocalCompletion →L[ℂ]
        (seminorm (r := d + 1) k).LocalCompletion := fun n ↦ (φ n).smulRight (y n)
    have hop_sum : Summable fun n ↦ ‖op n‖ :=
      hsum_φy.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
        simp [op, ContinuousLinearMap.norm_smulRight_apply]
    have hhas : ∀ v, HasSum (fun n ↦ φ n v • y n) ((∑' n, op n) v) := fun v ↦ by
      simpa only [ContinuousLinearMap.apply_apply, op, ContinuousLinearMap.smulRight_apply] using
        (ContinuousLinearMap.apply ℂ (seminorm (r := d + 1) k).LocalCompletion v).hasSum
          hop_sum.of_norm.hasSum
    have hT_eq : ∑' n, op n = Seminorm.localLinking hkm := by
      ext v
      induction v using (seminorm (r := d + 1) m).localCompletionInduction with
      | hclosed =>
        exact isClosed_eq (∑' n, op n).continuous (Seminorm.localLinking hkm).continuous
      | ih a =>
        let toLoc : RapidSeq (d + 1) →L[ℂ] (seminorm (r := d + 1) k).LocalCompletion :=
          ⟨(seminorm (r := d + 1) k).toLocalCompletion,
            Seminorm.continuous_toLocalCompletion (withSeminorms.continuous_seminorm k)⟩
        have hhas_a : HasSum (fun n ↦ φ n ((seminorm (r := d + 1) m).toLocalCompletion a) • y n)
            ((seminorm (r := d + 1) k).toLocalCompletion a) :=
          ((e.hasSum_iff).2 (toLoc.hasSum (RapidSeqValued.hasSum_single a))).congr_fun fun n ↦ by
            have hsc : RapidSeqValued.singleCLM (e n) (a (e n)) =
                a (e n) • RapidSeqValued.singleCLM (e n) (1 : ℂ) := by
              rw [← map_smul, smul_eq_mul, mul_one]
            simp only [Function.comp_apply, toLoc, ContinuousLinearMap.coe_mk', hsc, map_smul, φ, y,
              Seminorm.localCompletionLift_apply_toLocalCompletion, ContinuousLinearMap.coe_coe,
              RapidSeqValued.evalCLM_apply]
        rw [Seminorm.localLinking_apply_toLocalCompletion]
        exact (hhas ((seminorm (r := d + 1) m).toLocalCompletion a)).unique hhas_a
    exact hT_eq ▸ hhas u

end ScalarSeminorms

end RapidSeq

end LocallyConvex

end

public section

namespace LocallyConvex

/-! ### Completed projective tensor product isomorphisms -/

namespace RapidSeqValued

section CompletedProjectiveTensor

variable (r : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [hE : IsFrechetSpace ℂ E]

private noncomputable def tensorBilin : E →ₗ[ℂ] RapidSeq r →ₗ[ℂ] RapidSeqValued r E where
  toFun x :=
    { toFun := fun a ↦
        ⟨fun z ↦ a z • x, fun p hp k ↦
          ⟨RapidSeq.seminorm k a * p x, fun z ↦ by
            rw [map_smul_eq_mul, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (RapidSeq.pow_mul_norm_le_seminorm k a z)
              (apply_nonneg p x)⟩⟩
      map_add' := fun _ _ ↦ ext fun _ ↦ add_smul _ _ _
      map_smul' := fun _ _ ↦ ext fun _ ↦ mul_smul _ _ _ }
  map_add' _ _ := LinearMap.ext fun _ ↦ ext fun _ ↦ smul_add _ _ _
  map_smul' _ _ := LinearMap.ext fun _ ↦ ext fun _ ↦ smul_comm _ _ _

private noncomputable def tensorForward :
    CompletedProjectiveTensor ℂ E (RapidSeq r) →L[ℂ] RapidSeqValued r E := by
  have := hE.isUniformAddGroup
  have := hE.t2Space
  have := hE.completeSpace
  have : T2Space (RapidSeqValued r E) := t2Space_of_polynormableSpace
  have : CompleteSpace (RapidSeqValued r E) := completeSpace_of_polynormableSpace
  have := uniformContinuousConstSMul_of_continuousConstSMul ℂ (RapidSeqValued r E)
  let B := tensorBilin r E
  let f₀ : ProjectiveTensor ℂ E (RapidSeq r) →ₗ[ℂ] RapidSeqValued r E :=
    (TensorProduct.lift B).comp (ProjectiveTensor.equiv ℂ E (RapidSeq r)).toLinearMap
  have hcont₀ : Continuous f₀ := by
    refine WithSeminorms.continuous_of_isBounded
      (ProjectiveTensor.withSeminorms (𝕜 := ℂ) (E := E) (F := RapidSeq r))
      withSeminorms f₀ fun ⟨⟨p, hp⟩, k⟩ ↦ ?_
    have hqk : Continuous (RapidSeq.seminorm (r := r) k) :=
      RapidSeq.withSeminorms.continuous_seminorm k
    refine ⟨{(⟨p, hp⟩, ⟨RapidSeq.seminorm k, hqk⟩)}, 1, ?_⟩
    rw [Finset.sup_singleton, one_smul]
    refine Seminorm.le_def.2 fun u ↦ ?_
    change seminorm hp k (TensorProduct.lift B u.toTensorProduct) ≤
      (p.projectiveTensor (RapidSeq.seminorm k)) u.toTensorProduct
    simpa only [one_mul] using
      Seminorm.apply_lift_le_mul_projectiveTensor p (RapidSeq.seminorm k) (seminorm hp k) B (C := 1)
        (fun x a ↦ by
          rw [one_mul, seminorm_le_iff]
          intro z
          change (1 + ‖z‖) ^ k * p (a z • x) ≤ p x * RapidSeq.seminorm k a
          rw [map_smul_eq_mul, mul_comm (p x), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (RapidSeq.pow_mul_norm_le_seminorm k a z)
            (apply_nonneg p x))
        u.toTensorProduct
  exact (ContinuousLinearMap.mk f₀ hcont₀).fromCompletion

private theorem tensorForward_tmul (x : E) (a : RapidSeq r) (z : Fin r → ℤ) :
    tensorForward r E (CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) x a) z = a z • x := by
  have := hE.isUniformAddGroup
  have := hE.t2Space
  have := hE.completeSpace
  have : T2Space (RapidSeqValued r E) := t2Space_of_polynormableSpace
  have : CompleteSpace (RapidSeqValued r E) := completeSpace_of_polynormableSpace
  have := uniformContinuousConstSMul_of_continuousConstSMul ℂ (RapidSeqValued r E)
  simp [tensorForward, tensorBilin, CompletedProjectiveTensor.tmul_apply,
    ContinuousLinearMap.fromCompletion_apply_coe]

omit hE in
private theorem tensorTerm_seminorm_bound
    {p : Seminorm ℂ E} {q : Seminorm ℂ (RapidSeq r)} (hp : Continuous p) (hq : Continuous q) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (u : RapidSeqValued r E) (z : Fin r → ℤ),
        CompletedProjectiveTensor.seminorm hp hq
            (CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) (u z) (singleCLM z (1 : ℂ))) ≤
          (C * seminorm hp (N + (r + 1)) u) * ((1 + ‖z‖) ^ (r + 1))⁻¹ := by
  obtain ⟨s, C, -, hs⟩ := Seminorm.bound_of_continuous (RapidSeq.withSeminorms (r := r)) q hq
  let N : ℕ := s.sup id
  have hqN : q ≤ C • RapidSeq.seminorm (r := r) N :=
    hs.trans (IsOrderedSMul.smul_le_smul_left _ _
      (Finset.sup_le fun k hk ↦ RapidSeq.seminorm_mono (Finset.le_sup (f := id) hk)) C)
  refine ⟨N, (C : ℝ), C.coe_nonneg, fun u z ↦ ?_⟩
  have hWpos : 0 < 1 + ‖z‖ := one_add_norm_pos z
  have h1 : CompletedProjectiveTensor.seminorm hp hq
      (CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) (u z) (singleCLM z (1 : ℂ))) ≤
      p (u z) * q (singleCLM z (1 : ℂ)) :=
    CompletedProjectiveTensor.seminorm_tmul_le hp hq _ _
  have h2 : q (singleCLM z (1 : ℂ)) ≤ (C : ℝ) * (1 + ‖z‖) ^ N := by
    simpa only [smul_apply, NNReal.smul_def, smul_eq_mul,
      RapidSeq.seminorm_singleCLM, norm_one, mul_one] using hqN (singleCLM z (1 : ℂ))
  have h3 : (1 + ‖z‖) ^ N * p (u z) ≤
      seminorm hp (N + (r + 1)) u * ((1 + ‖z‖) ^ (r + 1))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hWpos (r + 1))]
    have heq : (1 + ‖z‖) ^ N * p (u z) * (1 + ‖z‖) ^ (r + 1) =
        (1 + ‖z‖) ^ (N + (r + 1)) * p (u z) := by rw [pow_add]; ring
    rw [heq]
    exact pow_mul_seminorm_le_seminorm hp (N + (r + 1)) u z
  calc CompletedProjectiveTensor.seminorm hp hq
        (CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) (u z) (singleCLM z (1 : ℂ)))
      ≤ p (u z) * ((C : ℝ) * (1 + ‖z‖) ^ N) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (apply_nonneg p _))
    _ = (C : ℝ) * ((1 + ‖z‖) ^ N * p (u z)) := by ring
    _ ≤ (C : ℝ) * (seminorm hp (N + (r + 1)) u * ((1 + ‖z‖) ^ (r + 1))⁻¹) :=
        mul_le_mul_of_nonneg_left h3 C.coe_nonneg
    _ = ((C : ℝ) * seminorm hp (N + (r + 1)) u) * ((1 + ‖z‖) ^ (r + 1))⁻¹ := by ring

omit hE in
private theorem summable_tensorTerm (u : RapidSeqValued r E) :
    Summable fun z : Fin r → ℤ ↦
      CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) (u z) (singleCLM z (1 : ℂ)) := by
  have hlat : Summable fun z : Fin r → ℤ ↦ ((1 + ‖z‖) ^ (r + 1))⁻¹ := by
    simpa only [Fintype.card_fin] using TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin r)
  refine WithSeminorms.summable_of_summable_seminorm
    (ProjectiveTensor.withSeminorms (𝕜 := ℂ) (E := E) (F := RapidSeq r)).completion
    fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_
  obtain ⟨N, C, hC, hbd⟩ := tensorTerm_seminorm_bound r E hp hq
  exact (hlat.mul_left (C * seminorm hp (N + (r + 1)) u)).of_nonneg_of_le
    (fun _ ↦ apply_nonneg _ _) (fun z ↦ hbd u z)

omit hE in
private noncomputable def tensorBackwardLinear :
    RapidSeqValued r E →ₗ[ℂ] CompletedProjectiveTensor ℂ E (RapidSeq r) where
  toFun u := ∑' z : Fin r → ℤ,
    CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) (u z) (singleCLM z (1 : ℂ))
  map_add' u v := by
    simp only [coe_add, map_add, LinearMap.add_apply]
    exact (summable_tensorTerm r E u).tsum_add (summable_tensorTerm r E v)
  map_smul' c u := by
    simp only [coe_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply]
    exact ((summable_tensorTerm r E u).hasSum.const_smul c).tsum_eq

omit hE in
private theorem continuous_tensorBackwardLinear : Continuous (tensorBackwardLinear r E) := by
  have hlat : Summable fun z : Fin r → ℤ ↦ ((1 + ‖z‖) ^ (r + 1))⁻¹ := by
    simpa only [Fintype.card_fin] using TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin r)
  refine WithSeminorms.continuous_of_isBounded withSeminorms
    (ProjectiveTensor.withSeminorms (𝕜 := ℂ) (E := E) (F := RapidSeq r)).completion
    (tensorBackwardLinear r E) fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_
  obtain ⟨N, C, hC, hbd⟩ := tensorTerm_seminorm_bound r E hp hq
  let S : ℝ := ∑' z : Fin r → ℤ, ((1 + ‖z‖) ^ (r + 1))⁻¹
  have hS : 0 ≤ S := tsum_nonneg fun z ↦ inv_nonneg.2 (pow_nonneg (one_add_norm_pos z).le _)
  let CS : ℝ≥0 := ⟨C * S, mul_nonneg hC hS⟩
  refine ⟨{(⟨p, hp⟩, N + (r + 1))}, CS, fun u ↦ ?_⟩
  change CompletedProjectiveTensor.seminorm hp hq (tensorBackwardLinear r E u) ≤
    (CS • ({(⟨p, hp⟩, N + (r + 1))} : Finset _).sup (seminormFamily r E)) u
  rw [Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul, seminormFamily_apply]
  have hsum_sem : Summable fun z : Fin r → ℤ ↦
      CompletedProjectiveTensor.seminorm hp hq
        (CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) (u z) (singleCLM z (1 : ℂ))) :=
    (hlat.mul_left (C * seminorm hp (N + (r + 1)) u)).of_nonneg_of_le
      (fun _ ↦ apply_nonneg _ _) (fun z ↦ hbd u z)
  calc CompletedProjectiveTensor.seminorm hp hq (tensorBackwardLinear r E u)
      ≤ ∑' z : Fin r → ℤ, CompletedProjectiveTensor.seminorm hp hq
          (CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) (u z) (singleCLM z (1 : ℂ))) :=
        Seminorm.map_tsum_le (CompletedProjectiveTensor.continuous_seminorm hp hq) hsum_sem
    _ ≤ ∑' z : Fin r → ℤ, (C * seminorm hp (N + (r + 1)) u) * ((1 + ‖z‖) ^ (r + 1))⁻¹ :=
        hsum_sem.tsum_le_tsum (fun z ↦ hbd u z) (hlat.mul_left _)
    _ = (CS : ℝ) * seminorm hp (N + (r + 1)) u := by
        rw [tsum_mul_left]
        change (C * seminorm hp (N + (r + 1)) u) * S = (C * S) * seminorm hp (N + (r + 1)) u
        ring

omit hE in
private noncomputable def tensorBackward :
    RapidSeqValued r E →L[ℂ] CompletedProjectiveTensor ℂ E (RapidSeq r) :=
  ContinuousLinearMap.mk (tensorBackwardLinear r E) (continuous_tensorBackwardLinear r E)

omit hE in
private theorem tensorBackward_apply (u : RapidSeqValued r E) :
    tensorBackward r E u = ∑' z : Fin r → ℤ,
      CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) (u z) (singleCLM z (1 : ℂ)) := rfl

private theorem tensorBackward_comp_forward_tmul (x : E) (a : RapidSeq r) :
    tensorBackward r E (tensorForward r E
      (CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) x a)) =
      CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) x a := by
  have := hE.isUniformAddGroup
  have := hE.t2Space
  rw [tensorBackward_apply]
  have hcont_tmul : Continuous (CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) x) :=
    (UniformSpace.Completion.continuous_coe _).comp
      (ProjectiveTensor.continuous_tmul_right (𝕜 := ℂ) (E := E) (F := RapidSeq r) x)
  let tmulL : RapidSeq r →L[ℂ] CompletedProjectiveTensor ℂ E (RapidSeq r) :=
    ⟨CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) x, hcont_tmul⟩
  have hhas : HasSum
      (fun z : Fin r → ℤ ↦ CompletedProjectiveTensor.tmul ℂ E (RapidSeq r)
        (tensorForward r E (CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) x a) z)
        (singleCLM z (1 : ℂ)))
      (CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) x a) :=
    (tmulL.hasSum (hasSum_single a)).congr_fun fun z ↦ by
      rw [tensorForward_tmul]
      have hsc : singleCLM z (a z) = a z • singleCLM z (1 : ℂ) := by
        rw [← map_smul, smul_eq_mul, mul_one]
      change CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) (a z • x) (singleCLM z (1 : ℂ)) =
        CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) x (singleCLM z (a z))
      rw [hsc, map_smul, map_smul, LinearMap.smul_apply]
  exact hhas.tsum_eq

private theorem tensorBackward_comp_forward :
    (tensorBackward r E).comp (tensorForward r E) = ContinuousLinearMap.id ℂ _ := by
  refine CompletedProjectiveTensor.continuousLinearMap_ext fun x a ↦ ?_
  exact tensorBackward_comp_forward_tmul r E x a

private theorem tensorForward_comp_backward (u : RapidSeqValued r E) :
    tensorForward r E (tensorBackward r E u) = u := by
  have := hE.isUniformAddGroup
  have := hE.t2Space
  have : T2Space (RapidSeqValued r E) := t2Space_of_polynormableSpace
  have hhas : HasSum (fun z : Fin r → ℤ ↦ singleCLM z (u z))
      (tensorForward r E (tensorBackward r E u)) := by
    rw [tensorBackward_apply]
    exact ((tensorForward r E).hasSum (summable_tensorTerm r E u).hasSum).congr_fun fun z ↦
      ext fun w ↦ by
        rw [tensorForward_tmul, singleCLM_apply, singleCLM_apply]
        split_ifs <;> simp
  exact hhas.unique (hasSum_single u)

/-- Canonical topological linear isomorphism
`CompletedProjectiveTensor ℂ E (RapidSeq r) ≃L[ℂ] RapidSeqValued r E` for any complex Fréchet
space `E`, sending pure tensors `x ⊗ a` to the sequence `z ↦ a z • x`. -/
noncomputable def completedProjectiveTensorCLE :
    CompletedProjectiveTensor ℂ E (RapidSeq r) ≃L[ℂ] RapidSeqValued r E :=
  ContinuousLinearEquiv.equivOfInverse (tensorForward r E) (tensorBackward r E)
    (fun w ↦ DFunLike.congr_fun (tensorBackward_comp_forward r E) w)
    (tensorForward_comp_backward r E)

/-- `completedProjectiveTensorCLE` sends a pure tensor `x ⊗ a` to `z ↦ a z • x`. -/
@[grind =]
theorem completedProjectiveTensorCLE_tmul (x : E) (a : RapidSeq r) (z : Fin r → ℤ) :
    completedProjectiveTensorCLE r E
      (CompletedProjectiveTensor.tmul ℂ E (RapidSeq r) x a) z = a z • x :=
  tensorForward_tmul r E x a z

/-- Canonical topological linear isomorphism
`CompletedProjectiveTensor ℂ (RapidSeq r) E ≃L[ℂ] RapidSeqValued r E` obtained by composing
`CompletedProjectiveTensor.commCLE` with `completedProjectiveTensorCLE`. -/
noncomputable def completedProjectiveTensorLeftCLE :
    CompletedProjectiveTensor ℂ (RapidSeq r) E ≃L[ℂ] RapidSeqValued r E :=
  (CompletedProjectiveTensor.commCLE ℂ (RapidSeq r) E).trans (completedProjectiveTensorCLE r E)

/-- `completedProjectiveTensorLeftCLE` sends a pure tensor `a ⊗ x` to `z ↦ a z • x`. -/
@[grind =]
theorem completedProjectiveTensorLeftCLE_tmul (a : RapidSeq r) (x : E) (z : Fin r → ℤ) :
    completedProjectiveTensorLeftCLE r E
      (CompletedProjectiveTensor.tmul ℂ (RapidSeq r) E a x) z = a z • x := by
  change completedProjectiveTensorCLE r E
    (CompletedProjectiveTensor.commCLE ℂ (RapidSeq r) E
      (CompletedProjectiveTensor.tmul ℂ (RapidSeq r) E a x)) z = a z • x
  rw [CompletedProjectiveTensor.commCLE_tmul, completedProjectiveTensorCLE_tmul]

end CompletedProjectiveTensor

end RapidSeqValued

namespace RapidSeq

/-- Canonical topological linear isomorphism
`CompletedProjectiveTensor ℂ (RapidSeq r₁) (RapidSeq r₂) ≃L[ℂ] RapidSeq (r₁ + r₂)`,
sending pure tensors `a ⊗ b` to `Fin.append z₁ z₂ ↦ a z₁ * b z₂`. -/
noncomputable def completedProjectiveTensorCLE (r₁ r₂ : ℕ) :
    CompletedProjectiveTensor ℂ (RapidSeq r₁) (RapidSeq r₂) ≃L[ℂ] RapidSeq (r₁ + r₂) :=
  (RapidSeqValued.completedProjectiveTensorLeftCLE r₁ (RapidSeq r₂)).trans
    (RapidSeqValued.addCLE r₁ r₂)

/-- `RapidSeq.completedProjectiveTensorCLE` sends `a ⊗ b` to `Fin.append z₁ z₂ ↦ a z₁ * b z₂`. -/
@[grind =]
theorem completedProjectiveTensorCLE_tmul (r₁ r₂ : ℕ) (a : RapidSeq r₁) (b : RapidSeq r₂)
    (z₁ : Fin r₁ → ℤ) (z₂ : Fin r₂ → ℤ) :
    completedProjectiveTensorCLE r₁ r₂
      (CompletedProjectiveTensor.tmul ℂ (RapidSeq r₁) (RapidSeq r₂) a b)
      (Fin.append z₁ z₂) = a z₁ * b z₂ := by
  change RapidSeqValued.addCLE r₁ r₂
      (RapidSeqValued.completedProjectiveTensorLeftCLE r₁ (RapidSeq r₂)
        (CompletedProjectiveTensor.tmul ℂ (RapidSeq r₁) (RapidSeq r₂) a b))
      (Fin.append z₁ z₂) = a z₁ * b z₂
  rw [RapidSeqValued.addCLE_apply_append, RapidSeqValued.completedProjectiveTensorLeftCLE_tmul,
    RapidSeqValued.coe_smul, smul_eq_mul]

end RapidSeq

end LocallyConvex
