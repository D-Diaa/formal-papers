/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.VertexModel.SixVertexAlgebra
public import PaperLib.Combinatorics.SymmetricFunction.SixVertexSummability
public import PaperLib.Combinatorics.SymmetricFunction.SixVertexRational
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Cauchy Summation Identities for the Six-Vertex Rational Symmetric Functions

This module proves the dotted and undotted Cauchy summation identities for the stochastic
six-vertex rational symmetric functions `Combinatorics.sixVertexF`, `Combinatorics.sixVertexG`,
and `Combinatorics.sixVertexGDot` over `ℂ`.

Our proofs operate under tail geometric decay of `Combinatorics.sixVertexCauchyConvAt` from an
arbitrary column index `K₀ : ℕ` onward (`_of_tail` theorems), and deduce the paper-standard
all-column versions (`K₀ = 0`) as immediate corollaries.

## Main declarations

* `Combinatorics.sixVertex_singleC_multiDDot_hasSum_of_tail`,
  `Combinatorics.sixVertex_multiC_multiDDot_hasSum_of_tail`: infinite-volume exchange of creation
  and dotted dual transfer blocks.
* `Combinatorics.sixVertex_cauchy_dot_hasSum_of_tail`, `Combinatorics.sixVertex_cauchy_dot_of_tail`,
  `Combinatorics.sixVertex_cauchy_dot_hasSum`, `Combinatorics.sixVertex_cauchy_dot`: the dotted
  Cauchy summation identity.
* `Combinatorics.sixVertex_cauchy_hasSum_of_tail`, `Combinatorics.sixVertex_cauchy_of_tail`,
  `Combinatorics.sixVertex_cauchy_hasSum`, `Combinatorics.sixVertex_cauchy`: the undotted Cauchy
  summation identity deduced via `Combinatorics.sixVertexGDot_flip_sym`.
* `Combinatorics.sixVertex_cauchy_witness`: a concrete non-degenerate `N = 1, M = 1` witness.

All declarations depend only on standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Combinatorics

open VertexModel

/-! ### 1. Finite-row boundary helpers -/

section Helpers

private theorem multiRowPartitionFn_fin0 {n : ℕ} {K : Type*} [CommSemiring K]
    (w : VertexWeights (n + 1) K) (I : Fin 0 → Fin (n + 1)) (x : Fin 0 → K) (z : ℕ → K)
    (bot top : BoundedString n) :
    w.multiRowPartitionFn I x z bot top = if bot = top then 1 else 0 :=
  VertexWeights.multiRowPartitionFn_zero w I x z bot top

private theorem multiRowDualPartitionFn_fin0 {n : ℕ} {K : Type*} [CommSemiring K]
    (w : VertexWeights (n + 1) K) (J : Fin 0 → Fin (n + 1)) (y : Fin 0 → K) (z : ℕ → K)
    (bot top : BoundedString n) :
    w.multiRowDualPartitionFn J y z bot top = if bot = top then 1 else 0 :=
  VertexWeights.multiRowDualPartitionFn_zero w J y z bot top

private theorem boundedString_eq_zero_of_supportBound_le_zero {n : ℕ} {S : BoundedString n}
    (hS : S.supportBound ≤ 0) : S = 0 := by
  ext k
  simpa using BoundedString.apply_eq_zero_of_supportBound_le (le_trans hS (Nat.zero_le k))

private theorem inv_sub_eq_div {a b : ℂ} (hb : b ≠ 0) : b⁻¹ - a = (1 - a * b) / b := by
  field_simp [hb]

end Helpers

/-! ### 2. Infinite-volume operator exchange and Cauchy summation identities -/

section CauchyIdentities

private theorem sixVertex_DDot_C_elementary_hasSum_of_tail (q x₀ y₀ : ℂ) (z : ℕ → ℂ)
    (bot₀ top₀ : BoundedString 1)
    (hx : ∀ k : ℕ, x₀ - q * z k ≠ 0)
    (hy : y₀ ≠ 0)
    (hyz : ∀ k : ℕ, 1 - y₀ * z k ≠ 0)
    (hqyz : ∀ k : ℕ, 1 - q * y₀ * z k ≠ 0)
    (hxy : 1 - x₀ * y₀ ≠ 0)
    (hqxy : 1 - q * x₀ * y₀ ≠ 0)
    (htail : ∃ K₀ : ℕ, ∃ ε : ℝ, ε < 1 ∧
      ∀ k : ℕ, K₀ ≤ k → ‖sixVertexCauchyConvAt q x₀ y₀ (z k)‖ < ε) :
    HasSum
      (fun S : BoundedString 1 ↦
        (sixVertexWeights q).infRowElem 1 0 x₀ z bot₀ S *
        (sixVertexDotWeights q).infRowElem 1 1 y₀⁻¹ z S top₀)
      (((1 - q * x₀ * y₀) / (1 - x₀ * y₀)) *
        ∑ U : { U : BoundedString 1 // U.supportBound ≤ max bot₀.supportBound top₀.supportBound },
          (sixVertexDotWeights q).infRowElem 1 1 y₀⁻¹ z bot₀ U.1 *
          (sixVertexWeights q).infRowElem 1 0 x₀ z U.1 top₀) := by
  have hxy_alg : y₀⁻¹ - q * x₀ ≠ 0 := by
    rw [inv_sub_eq_div hy]
    refine div_ne_zero (fun h ↦ hqxy ?_) hy
    linear_combination h
  have hx_alg : ∀ k : ℕ, y₀⁻¹ - z k ≠ 0 := fun k ↦ by
    rw [inv_sub_eq_div hy]
    refine div_ne_zero (fun h ↦ hyz k ?_) hy
    linear_combination h
  have hqx_alg : ∀ k : ℕ, y₀⁻¹ - q * z k ≠ 0 := fun k ↦ by
    rw [inv_sub_eq_div hy]
    refine div_ne_zero (fun h ↦ hqyz k ?_) hy
    linear_combination h
  obtain ⟨K₀, ε, hε1, hε⟩ := htail
  have htail_alg : ∃ K₀' : ℕ, ∃ ε' : ℝ, ε' < 1 ∧
      ∀ k ≥ K₀', ‖sixVertexConvFactor q y₀⁻¹ x₀ (z k)‖ < ε' :=
    ⟨K₀, ε, hε1, fun k hk ↦ by
      rw [← sixVertexCauchyConvAt_eq_convFactor hy]; exact hε k hk⟩
  have hraw := sixVertex_DDot_C_hasSum_of_tail q y₀⁻¹ x₀ z bot₀ top₀ hxy_alg hx_alg hqx_alg hx
    htail_alg
  simp only [sixVertexCOp_apply_single, sixVertexDDotOp_apply_single] at hraw
  have hmul := hraw.mul_left ((1 - q * x₀ * y₀) / (1 - x₀ * y₀))
  refine hmul.congr_fun fun S ↦ ?_
  have hfac : ((1 - q * x₀ * y₀) / (1 - x₀ * y₀)) * ((y₀⁻¹ - x₀) / (y₀⁻¹ - q * x₀)) = 1 := by
    field_simp [hy, hxy, hqxy]
  rw [← mul_assoc, hfac, one_mul]

/-- Infinite-volume exchange of a single creation row operator `C(x₀; z)` past a finite stack
of `M` dotted dual row operators `Ḋ(y_1⁻¹; z) ⋯ Ḋ(y_M⁻¹; z)` over `ℂ`. -/
theorem sixVertex_singleC_multiDDot_hasSum_of_tail {M : ℕ} (q : ℂ) (x₀ : ℂ)
    (y : Fin M → ℂ) (z : ℕ → ℂ) (bot₀ top₀ : BoundedString 1)
    (hx : ∀ k : ℕ, x₀ - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hqyz : ∀ (s : Fin M) (k : ℕ), 1 - q * y s * z k ≠ 0)
    (hxy : ∀ s : Fin M, 1 - x₀ * y s ≠ 0)
    (hqxy : ∀ s : Fin M, 1 - q * x₀ * y s ≠ 0)
    (htail : ∃ K₀ : ℕ, ∃ ε : ℝ, ε < 1 ∧
      ∀ (s : Fin M) (k : ℕ), K₀ ≤ k → ‖sixVertexCauchyConvAt q x₀ (y s) (z k)‖ < ε) :
    HasSum
      (fun S : BoundedString 1 ↦
        (sixVertexWeights q).infRowElem 1 0 x₀ z bot₀ S *
        (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
          (fun s ↦ (y s)⁻¹) z S top₀)
      ((∏ s : Fin M, (1 - q * x₀ * y s) / (1 - x₀ * y s)) *
        ∑ U : { U : BoundedString 1 // U.supportBound ≤ max bot₀.supportBound top₀.supportBound },
          (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
            (fun s ↦ (y s)⁻¹) z bot₀ U.1 *
          (sixVertexWeights q).infRowElem 1 0 x₀ z U.1 top₀) := by
  induction M generalizing bot₀ top₀ with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, multiRowDualPartitionFn_fin0,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    have hrhs : (∑ U : { U : BoundedString 1 //
          U.supportBound ≤ max bot₀.supportBound top₀.supportBound },
          if bot₀ = U.1 then
            (sixVertexWeights q).infRowElem 1 0 x₀ z U.1 top₀ else 0) =
        (sixVertexWeights q).infRowElem 1 0 x₀ z bot₀ top₀ := by
      by_cases hbt : bot₀.supportBound ≤ top₀.supportBound
      · rw [Finset.sum_eq_single ⟨bot₀, le_max_left _ _⟩]
        · simp
        · intro U _ hne
          have hU : bot₀ ≠ U.1 := fun h ↦ hne (Subtype.ext h.symm)
          simp [hU]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hgt : top₀.supportBound < bot₀.supportBound := Nat.lt_of_not_ge hbt
        rw [VertexWeights.infRowElem_eq_zero_of_rightZero_gt
          (sixVertexWeights_isConserving q) 1 x₀ z hgt]
        refine Finset.sum_eq_zero fun U _ ↦ ?_
        by_cases hU : bot₀ = U.1
        · rw [← hU, VertexWeights.infRowElem_eq_zero_of_rightZero_gt
            (sixVertexWeights_isConserving q) 1 x₀ z hgt, ite_self]
        · simp [hU]
    rw [hrhs]
    refine (hasSum_ite_eq top₀ _).congr_fun fun S ↦ ?_
    split_ifs with h <;> simp [h]
  | succ M ih =>
    obtain ⟨K₀, ε, hε1, hε⟩ := htail
    let G : BoundedString 1 × BoundedString 1 → ℂ := fun p ↦
      (sixVertexWeights q).infRowElem 1 0 x₀ z bot₀ p.1 *
      (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
        (fun s ↦ (y s.succ)⁻¹) z p.1 p.2 *
      (sixVertexDotWeights q).infRowElem 1 1 (y 0)⁻¹ z p.2 top₀
    have hG_summ : Summable G :=
      sixVertex_singleC_multiDDot_prod_summable_of_tail q x₀ (y 0) (y ∘ Fin.succ) z bot₀ top₀
        hx (hy 0) (fun s ↦ hy s.succ) (hyz 0) (fun s k ↦ hyz s.succ k) (hxy 0)
        (fun s ↦ hxy s.succ) ⟨K₀, ε, hε1, hε 0, fun s k hk ↦ hε s.succ k hk⟩
    have hrow1_pt : ∀ a : BoundedString 1, (∑' b : BoundedString 1, G (a, b)) =
        (sixVertexWeights q).infRowElem 1 0 x₀ z bot₀ a *
        (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin (M + 1) ↦ 1)
          (fun s ↦ (y s)⁻¹) z a top₀ := fun a ↦ by
      let F_a : Finset (BoundedString 1) := Finset.univ.image
        (Subtype.val : { V : BoundedString 1 // V.supportBound ≤ a.supportBound } → BoundedString 1)
      have hts : (∑' b : BoundedString 1, G (a, b)) = ∑ b ∈ F_a, G (a, b) := by
        refine tsum_eq_sum fun b hb ↦ ?_
        have hgt : a.supportBound < b.supportBound := by
          by_contra hle
          exact hb (Finset.mem_image.mpr ⟨⟨b, Nat.le_of_not_gt hle⟩, Finset.mem_univ _, rfl⟩)
        simp only [G, VertexWeights.multiRowDualPartitionFn_eq_zero_of_gt
          (sixVertexDotWeights q) _ _ z hgt, mul_zero, zero_mul]
      rw [hts]
      dsimp only [F_a]
      rw [Finset.sum_image (fun u₁ _ u₂ _ h ↦ Subtype.ext h),
        VertexWeights.multiRowDualPartitionFn_succ (sixVertexDotWeights_isConserving q),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun V _ ↦ ?_
      dsimp only [G]
      rw [mul_assoc]
      rfl
    have hsumm : Summable fun S : BoundedString 1 ↦
        (sixVertexWeights q).infRowElem 1 0 x₀ z bot₀ S *
        (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin (M + 1) ↦ 1)
          (fun s ↦ (y s)⁻¹) z S top₀ :=
      hG_summ.prod.congr hrow1_pt
    have hcomm : (∑' a : BoundedString 1, ∑' b : BoundedString 1, G (a, b)) =
        ∑' b : BoundedString 1, ∑' a : BoundedString 1, G (a, b) :=
      (Summable.tsum_comm (f := fun a b ↦ G (a, b)) hG_summ).symm
    have hrow1 : (∑' a : BoundedString 1, ∑' b : BoundedString 1, G (a, b)) =
        ∑' S : BoundedString 1,
          (sixVertexWeights q).infRowElem 1 0 x₀ z bot₀ S *
          (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin (M + 1) ↦ 1)
            (fun s ↦ (y s)⁻¹) z S top₀ :=
      tsum_congr hrow1_pt
    have hrow2 : (∑' b : BoundedString 1, ∑' a : BoundedString 1, G (a, b)) =
        ((∏ s : Fin (M + 1), (1 - q * x₀ * y s) / (1 - x₀ * y s)) *
          ∑ U : { U : BoundedString 1 // U.supportBound ≤ max bot₀.supportBound top₀.supportBound },
            (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin (M + 1) ↦ 1)
              (fun s ↦ (y s)⁻¹) z bot₀ U.1 *
            (sixVertexWeights q).infRowElem 1 0 x₀ z U.1 top₀) := by
      let Ubot := { U : BoundedString 1 // U.supportBound ≤ bot₀.supportBound }
      let c_init : ℂ := ∏ s : Fin M, (1 - q * x₀ * y s.succ) / (1 - x₀ * y s.succ)
      let c_zero : ℂ := (1 - q * x₀ * y 0) / (1 - x₀ * y 0)
      have hinner_a : ∀ b : BoundedString 1,
          (∑' a : BoundedString 1, G (a, b)) =
            c_init *
              ((∑ U : Ubot,
                (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                  (fun s ↦ (y s.succ)⁻¹) z bot₀ U.1 *
                (sixVertexWeights q).infRowElem 1 0 x₀ z U.1 b) *
              (sixVertexDotWeights q).infRowElem 1 1 (y 0)⁻¹ z b top₀) := fun b ↦ by
        have hih := ih (fun s ↦ y s.succ) bot₀ b (fun s ↦ hy s.succ) (fun s k ↦ hyz s.succ k)
          (fun s k ↦ hqyz s.succ k) (fun s ↦ hxy s.succ) (fun s ↦ hqxy s.succ)
          ⟨K₀, ε, hε1, fun s k hk ↦ hε s.succ k hk⟩
        have hih' := hih.mul_right ((sixVertexDotWeights q).infRowElem 1 1 (y 0)⁻¹ z b top₀)
        rw [hih'.tsum_eq]
        have hU_eq : (∑ U : { U : BoundedString 1 //
              U.supportBound ≤ max bot₀.supportBound b.supportBound },
              (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                (fun s ↦ (y s.succ)⁻¹) z bot₀ U.1 *
              (sixVertexWeights q).infRowElem 1 0 x₀ z U.1 b) =
            ∑ U : Ubot,
              (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                (fun s ↦ (y s.succ)⁻¹) z bot₀ U.1 *
              (sixVertexWeights q).infRowElem 1 0 x₀ z U.1 b := by
          symm
          refine Finset.sum_bij_ne_zero (fun U _ _ ↦ ⟨U.1, le_trans U.2 (le_max_left _ _)⟩)
            (fun _ _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ _ _ h ↦ Subtype.ext (by simpa using h)) ?_ (fun _ _ _ ↦ rfl)
          intro U _ hU
          have hle : U.1.supportBound ≤ bot₀.supportBound := by
            by_contra hgt
            rw [VertexWeights.multiRowDualPartitionFn_eq_zero_of_gt
              (sixVertexDotWeights q) _ _ z (Nat.lt_of_not_ge hgt), zero_mul] at hU
            exact hU rfl
          exact ⟨⟨U.1, hle⟩, Finset.mem_univ _, hU, rfl⟩
        rw [hU_eq]
        ring
      have hswap : (∑' b : BoundedString 1, ∑' a : BoundedString 1, G (a, b)) =
          c_init * ∑' b : BoundedString 1, ∑ U : Ubot,
            (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
              (fun s ↦ (y s.succ)⁻¹) z bot₀ U.1 *
            ((sixVertexWeights q).infRowElem 1 0 x₀ z U.1 b *
              (sixVertexDotWeights q).infRowElem 1 1 (y 0)⁻¹ z b top₀) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun b ↦ ?_
        rw [hinner_a b, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ ↦ by ring
      rw [hswap]
      have hhas_U : ∀ U : Ubot, HasSum
          (fun b : BoundedString 1 ↦
            (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
              (fun s ↦ (y s.succ)⁻¹) z bot₀ U.1 *
            ((sixVertexWeights q).infRowElem 1 0 x₀ z U.1 b *
              (sixVertexDotWeights q).infRowElem 1 1 (y 0)⁻¹ z b top₀))
          ((sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
              (fun s ↦ (y s.succ)⁻¹) z bot₀ U.1 *
            (c_zero *
              ∑ V : { V : BoundedString 1 // V.supportBound ≤
                max U.1.supportBound top₀.supportBound },
                (sixVertexDotWeights q).infRowElem 1 1 (y 0)⁻¹ z U.1 V.1 *
                (sixVertexWeights q).infRowElem 1 0 x₀ z V.1 top₀)) := fun U ↦
        (sixVertex_DDot_C_elementary_hasSum_of_tail q x₀ (y 0) z U.1 top₀ hx (hy 0)
          (hyz 0) (hqyz 0) (hxy 0) (hqxy 0) ⟨K₀, ε, hε1, hε 0⟩).mul_left _
      have hhas_sum := hasSum_sum (s := Finset.univ) fun U _ ↦ hhas_U U
      rw [hhas_sum.tsum_eq]
      let Umax := { V : BoundedString 1 // V.supportBound ≤
        max bot₀.supportBound top₀.supportBound }
      have hdouble : (∑ U : Ubot,
          (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
            (fun s ↦ (y s.succ)⁻¹) z bot₀ U.1 *
          (c_zero *
            ∑ V : { V : BoundedString 1 // V.supportBound ≤
              max U.1.supportBound top₀.supportBound },
              (sixVertexDotWeights q).infRowElem 1 1 (y 0)⁻¹ z U.1 V.1 *
              (sixVertexWeights q).infRowElem 1 0 x₀ z V.1 top₀)) =
          c_zero * ∑ V : Umax,
            (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin (M + 1) ↦ 1)
              (fun s ↦ (y s)⁻¹) z bot₀ V.1 *
            (sixVertexWeights q).infRowElem 1 0 x₀ z V.1 top₀ := by
        have hinner_V : ∀ U : Ubot,
            (∑ V : { V : BoundedString 1 // V.supportBound ≤
              max U.1.supportBound top₀.supportBound },
              (sixVertexDotWeights q).infRowElem 1 1 (y 0)⁻¹ z U.1 V.1 *
              (sixVertexWeights q).infRowElem 1 0 x₀ z V.1 top₀) =
            ∑ V : Umax,
              (sixVertexDotWeights q).infRowElem 1 1 (y 0)⁻¹ z U.1 V.1 *
              (sixVertexWeights q).infRowElem 1 0 x₀ z V.1 top₀ := fun U ↦ by
          refine Finset.sum_bij_ne_zero (fun V _ _ ↦ ⟨V.1, le_trans V.2 (max_le_max_right _ U.2)⟩)
            (fun _ _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)) ?_ (fun _ _ _ ↦ rfl)
          intro V _ hV
          have hle : V.1.supportBound ≤ U.1.supportBound := by
            by_contra hgt
            have hz0 : (sixVertexDotWeights q).infRowElem 1 1 (y 0)⁻¹ z U.1 V.1 = 0 :=
              VertexWeights.infRowElem_eq_zero_of_rightTop_gt
                (sixVertexDotWeights_isConserving q) 1 (y 0)⁻¹ z (Nat.lt_of_not_ge hgt)
            exact hV (by rw [hz0, zero_mul])
          exact ⟨⟨V.1, le_trans hle (le_max_left _ _)⟩, Finset.mem_univ _, hV, rfl⟩
        have hstep : ∀ U : Ubot,
            (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
              (fun s ↦ (y s.succ)⁻¹) z bot₀ U.1 *
            (c_zero *
              ∑ V : Umax,
                (sixVertexDotWeights q).infRowElem 1 1 (y 0)⁻¹ z U.1 V.1 *
                (sixVertexWeights q).infRowElem 1 0 x₀ z V.1 top₀) =
            c_zero *
              ∑ V : Umax,
                ((sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                  (fun s ↦ (y s.succ)⁻¹) z bot₀ U.1 *
                (sixVertexDotWeights q).infRowElem 1 1 (y 0)⁻¹ z U.1 V.1) *
                (sixVertexWeights q).infRowElem 1 0 x₀ z V.1 top₀ := fun U ↦ by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun V _ ↦ by ring
        simp_rw [hinner_V, hstep]
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun V _ ↦ ?_
        have hV_succ : (∑ U : Ubot,
            (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
              (fun s ↦ (y s.succ)⁻¹) z bot₀ U.1 *
            (sixVertexDotWeights q).infRowElem 1 1 (y 0)⁻¹ z U.1 V.1) =
            (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin (M + 1) ↦ 1)
              (fun s ↦ (y s)⁻¹) z bot₀ V.1 := by
          symm
          exact VertexWeights.multiRowDualPartitionFn_succ (sixVertexDotWeights_isConserving q)
            (fun _ : Fin (M + 1) ↦ 1) (fun s ↦ (y s)⁻¹) z bot₀ V.1
        rw [← Finset.sum_mul, hV_succ]
      have hprod : c_zero * c_init =
          ∏ s : Fin (M + 1), (1 - q * x₀ * y s) / (1 - x₀ * y s) :=
        (Fin.prod_univ_succ (fun s : Fin (M + 1) ↦ (1 - q * x₀ * y s) / (1 - x₀ * y s))).symm
      rw [hdouble, ← mul_assoc, mul_comm c_init c_zero, hprod]
    exact (hsumm.hasSum.tsum_eq ▸ (hrow1.symm.trans (hcomm.trans hrow2))) ▸ hsumm.hasSum

/-- Infinite-volume exchange of `N` stochastic creation row operators `C(x_1; z) ⋯ C(x_N; z)` past
`M` dotted dual row operators `Ḋ(y_1⁻¹; z) ⋯ Ḋ(y_M⁻¹; z)` over `ℂ`. -/
theorem sixVertex_multiC_multiDDot_hasSum_of_tail {N M : ℕ} (q : ℂ)
    (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ) (bot₀ top₀ : BoundedString 1)
    (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hqyz : ∀ (s : Fin M) (k : ℕ), 1 - q * y s * z k ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (hqxy : ∀ (r : Fin N) (s : Fin M), 1 - q * x r * y s ≠ 0)
    (htail : ∃ K₀ : ℕ, ∃ ε : ℝ, ε < 1 ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), K₀ ≤ k → ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    HasSum
      (fun S : BoundedString 1 ↦
        (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1) x z bot₀ S *
        (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
          (fun s ↦ (y s)⁻¹) z S top₀)
      ((∏ r : Fin N, ∏ s : Fin M, (1 - q * x r * y s) / (1 - x r * y s)) *
        ∑ U : { U : BoundedString 1 // U.supportBound ≤ max bot₀.supportBound top₀.supportBound },
          (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
            (fun s ↦ (y s)⁻¹) z bot₀ U.1 *
          (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1) x z U.1 top₀) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one, one_mul,
      multiRowDualPartitionFn_fin0, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    have hrhs : (∑ U : { U : BoundedString 1 //
          U.supportBound ≤ max bot₀.supportBound top₀.supportBound },
          if bot₀ = U.1 then
            (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1) x z U.1 top₀ else 0) =
        (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1) x z bot₀ top₀ := by
      by_cases hbt : bot₀.supportBound ≤ top₀.supportBound
      · rw [Finset.sum_eq_single ⟨bot₀, le_max_left _ _⟩]
        · simp
        · intro U _ hne
          have hU : bot₀ ≠ U.1 := fun h ↦ hne (Subtype.ext h.symm)
          simp [hU]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hgt : top₀.supportBound < bot₀.supportBound := Nat.lt_of_not_ge hbt
        rw [VertexWeights.multiRowPartitionFn_eq_zero_of_gt (sixVertexWeights q) _ x z hgt]
        refine Finset.sum_eq_zero fun U _ ↦ ?_
        by_cases hU : bot₀ = U.1
        · rw [← hU, VertexWeights.multiRowPartitionFn_eq_zero_of_gt (sixVertexWeights q) _ x z hgt,
            ite_self]
        · simp [hU]
    rw [hrhs]
    refine (hasSum_ite_eq top₀ _).congr_fun fun S ↦ ?_
    split_ifs with h <;> simp [h]
  · induction N generalizing bot₀ top₀ with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, multiRowPartitionFn_fin0,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
      have hrhs : (∑ U : { U : BoundedString 1 //
            U.supportBound ≤ max bot₀.supportBound top₀.supportBound },
            if U.1 = top₀ then
              (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                (fun s ↦ (y s)⁻¹) z bot₀ U.1 else 0) =
          (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
            (fun s ↦ (y s)⁻¹) z bot₀ top₀ := by
        by_cases htb : top₀.supportBound ≤ bot₀.supportBound
        · rw [Finset.sum_eq_single ⟨top₀, le_max_right _ _⟩]
          · simp
          · intro U _ hne
            have hU : U.1 ≠ top₀ := fun h ↦ hne (Subtype.ext h)
            simp [hU]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hgt : bot₀.supportBound < top₀.supportBound := Nat.lt_of_not_ge htb
          rw [VertexWeights.multiRowDualPartitionFn_eq_zero_of_gt
            (sixVertexDotWeights q) _ _ z hgt]
          refine Finset.sum_eq_zero fun U _ ↦ ?_
          by_cases hU : U.1 = top₀
          · have hz0 : (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                (fun s ↦ (y s)⁻¹) z bot₀ U.1 = 0 := by
              rw [hU]
              exact VertexWeights.multiRowDualPartitionFn_eq_zero_of_gt
                (sixVertexDotWeights q) _ _ z hgt
            simp [hz0]
          · simp [hU]
      rw [hrhs]
      refine (hasSum_ite_eq bot₀ _).congr_fun fun S ↦ ?_
      by_cases h : S = bot₀
      · subst h; simp
      · have h' : bot₀ ≠ S := fun h'' ↦ h h''.symm
        simp [h, h']
    | succ N ih =>
      obtain ⟨K₀, ε, hε1, hε⟩ := htail
      let H : BoundedString 1 × BoundedString 1 → ℂ := fun p ↦
        (sixVertexWeights q).infRowElem 1 0 (x 0) z bot₀ p.1 *
        (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1) (x ∘ Fin.succ) z p.1 p.2 *
        (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
          (fun s ↦ (y s)⁻¹) z p.2 top₀
      have hH_summ : Summable H :=
        sixVertex_multiC_multiDDot_prod_summable_of_tail hM q (x 0) (x ∘ Fin.succ) y z bot₀ top₀
          (hx 0) (fun r k ↦ hx r.succ k) hy hyz (hxy 0) (fun r s ↦ hxy r.succ s)
          ⟨K₀, ε, hε1, hε 0, fun r s k hk ↦ hε r.succ s k hk⟩
      have hcol1_pt : ∀ b : BoundedString 1, (∑' a : BoundedString 1, H (a, b)) =
          (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin (N + 1) ↦ 1) x z bot₀ b *
          (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
            (fun s ↦ (y s)⁻¹) z b top₀ := fun b ↦ by
        let F_b : Finset (BoundedString 1) := Finset.univ.image
          (Subtype.val : { V : BoundedString 1 // V.supportBound ≤ b.supportBound } →
            BoundedString 1)
        have hts : (∑' a : BoundedString 1, H (a, b)) = ∑ a ∈ F_b, H (a, b) := by
          refine tsum_eq_sum fun a ha ↦ ?_
          have hgt : b.supportBound < a.supportBound := by
            by_contra hle
            exact ha (Finset.mem_image.mpr ⟨⟨a, Nat.le_of_not_gt hle⟩, Finset.mem_univ _, rfl⟩)
          simp only [H, VertexWeights.multiRowPartitionFn_eq_zero_of_gt
            (sixVertexWeights q) _ _ z hgt, mul_zero, zero_mul]
        rw [hts]
        dsimp only [F_b]
        rw [Finset.sum_image (fun u₁ _ u₂ _ h ↦ Subtype.ext h),
          VertexWeights.multiRowPartitionFn_succ (sixVertexWeights_isConserving q),
          Finset.sum_mul]
        rfl
      have hsumm : Summable fun S : BoundedString 1 ↦
          (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin (N + 1) ↦ 1) x z bot₀ S *
          (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
            (fun s ↦ (y s)⁻¹) z S top₀ :=
        hH_summ.prod_symm.prod.congr hcol1_pt
      have hcomm : (∑' a : BoundedString 1, ∑' b : BoundedString 1, H (a, b)) =
          ∑' b : BoundedString 1, ∑' a : BoundedString 1, H (a, b) :=
        (Summable.tsum_comm (f := fun a b ↦ H (a, b)) hH_summ).symm
      have hcol1 : (∑' b : BoundedString 1, ∑' a : BoundedString 1, H (a, b)) =
          ∑' S : BoundedString 1,
            (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin (N + 1) ↦ 1) x z bot₀ S *
            (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
              (fun s ↦ (y s)⁻¹) z S top₀ :=
        tsum_congr hcol1_pt
      have hcol2 : (∑' a : BoundedString 1, ∑' b : BoundedString 1, H (a, b)) =
          ((∏ r : Fin (N + 1), ∏ s : Fin M, (1 - q * x r * y s) / (1 - x r * y s)) *
            ∑ U : { U : BoundedString 1 // U.supportBound ≤
              max bot₀.supportBound top₀.supportBound },
              (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                (fun s ↦ (y s)⁻¹) z bot₀ U.1 *
              (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin (N + 1) ↦ 1) x z U.1 top₀) := by
        let Utop := { U : BoundedString 1 // U.supportBound ≤ top₀.supportBound }
        let c_tail : ℂ := ∏ r : Fin N, ∏ s : Fin M, (1 - q * x r.succ * y s) / (1 - x r.succ * y s)
        let c_head : ℂ := ∏ s : Fin M, (1 - q * x 0 * y s) / (1 - x 0 * y s)
        have hinner_b : ∀ a : BoundedString 1,
            (∑' b : BoundedString 1, H (a, b)) =
              c_tail *
                ((sixVertexWeights q).infRowElem 1 0 (x 0) z bot₀ a *
                  ∑ U : Utop,
                    (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                      (fun s ↦ (y s)⁻¹) z a U.1 *
                    (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1)
                      (x ∘ Fin.succ) z U.1 top₀) := fun a ↦ by
          have hih := ih (x ∘ Fin.succ) a top₀ (fun r k ↦ hx r.succ k)
            (fun r s ↦ hxy r.succ s) (fun r s ↦ hqxy r.succ s)
            ⟨K₀, ε, hε1, fun r s k hk ↦ hε r.succ s k hk⟩
          have hih' := (hih.mul_left ((sixVertexWeights q).infRowElem 1 0 (x 0) z bot₀ a)).congr_fun
            fun b ↦ mul_assoc _ _ _
          rw [hih'.tsum_eq]
          have hU_eq : (∑ U : { U : BoundedString 1 //
                U.supportBound ≤ max a.supportBound top₀.supportBound },
                (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                  (fun s ↦ (y s)⁻¹) z a U.1 *
                (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1)
                  (x ∘ Fin.succ) z U.1 top₀) =
              ∑ U : Utop,
                (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                  (fun s ↦ (y s)⁻¹) z a U.1 *
                (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1)
                  (x ∘ Fin.succ) z U.1 top₀ := by
            symm
            refine Finset.sum_bij_ne_zero (fun U _ _ ↦ ⟨U.1, le_trans U.2 (le_max_right _ _)⟩)
              (fun _ _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ _ _ h ↦ Subtype.ext (by simpa using h)) ?_ (fun _ _ _ ↦ rfl)
            intro U _ hU
            have hle : U.1.supportBound ≤ top₀.supportBound := by
              by_contra hgt
              rw [VertexWeights.multiRowPartitionFn_eq_zero_of_gt
                (sixVertexWeights q) _ _ z (Nat.lt_of_not_ge hgt), mul_zero] at hU
              exact hU rfl
            exact ⟨⟨U.1, hle⟩, Finset.mem_univ _, hU, rfl⟩
          rw [hU_eq]
          dsimp only [c_tail, Function.comp_apply]
          ring
        have hswap : (∑' a : BoundedString 1, ∑' b : BoundedString 1, H (a, b)) =
            c_tail * ∑' a : BoundedString 1, ∑ U : Utop,
              ((sixVertexWeights q).infRowElem 1 0 (x 0) z bot₀ a *
                (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                  (fun s ↦ (y s)⁻¹) z a U.1) *
              (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1)
                (x ∘ Fin.succ) z U.1 top₀ := by
          rw [← tsum_mul_left]
          refine tsum_congr fun a ↦ ?_
          rw [hinner_b a, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun U _ ↦ by ring
        rw [hswap]
        have hhas_U : ∀ U : Utop, HasSum
            (fun a : BoundedString 1 ↦
              ((sixVertexWeights q).infRowElem 1 0 (x 0) z bot₀ a *
                (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                  (fun s ↦ (y s)⁻¹) z a U.1) *
              (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1)
                (x ∘ Fin.succ) z U.1 top₀)
            ((c_head *
              ∑ V : { V : BoundedString 1 // V.supportBound ≤
                max bot₀.supportBound U.1.supportBound },
                (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                  (fun s ↦ (y s)⁻¹) z bot₀ V.1 *
                (sixVertexWeights q).infRowElem 1 0 (x 0) z V.1 U.1) *
              (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1)
                (x ∘ Fin.succ) z U.1 top₀) := fun U ↦
          (sixVertex_singleC_multiDDot_hasSum_of_tail q (x 0) y z bot₀ U.1 (hx 0) hy hyz hqyz
            (hxy 0) (hqxy 0) ⟨K₀, ε, hε1, hε 0⟩).mul_right _
        have hhas_sum := hasSum_sum (s := Finset.univ) fun U _ ↦ hhas_U U
        rw [hhas_sum.tsum_eq]
        let Vmax := { V : BoundedString 1 // V.supportBound ≤
          max bot₀.supportBound top₀.supportBound }
        have hdouble : (∑ U : Utop,
            (c_head *
              ∑ V : { V : BoundedString 1 // V.supportBound ≤
                max bot₀.supportBound U.1.supportBound },
                (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                  (fun s ↦ (y s)⁻¹) z bot₀ V.1 *
                (sixVertexWeights q).infRowElem 1 0 (x 0) z V.1 U.1) *
            (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1)
              (x ∘ Fin.succ) z U.1 top₀) =
            c_head * ∑ V : Vmax,
              (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                (fun s ↦ (y s)⁻¹) z bot₀ V.1 *
              (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin (N + 1) ↦ 1) x z V.1 top₀ := by
          have hinner_V : ∀ U : Utop,
              (∑ V : { V : BoundedString 1 // V.supportBound ≤
                max bot₀.supportBound U.1.supportBound },
                (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                  (fun s ↦ (y s)⁻¹) z bot₀ V.1 *
                (sixVertexWeights q).infRowElem 1 0 (x 0) z V.1 U.1) =
              ∑ V : Vmax,
                (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                  (fun s ↦ (y s)⁻¹) z bot₀ V.1 *
                (sixVertexWeights q).infRowElem 1 0 (x 0) z V.1 U.1 := fun U ↦ by
            refine Finset.sum_bij_ne_zero (fun V _ _ ↦ ⟨V.1, le_trans V.2 (max_le_max_left _ U.2)⟩)
              (fun _ _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)) ?_ (fun _ _ _ ↦ rfl)
            intro V _ hV
            have hle : V.1.supportBound ≤ U.1.supportBound := by
              by_contra hgt
              rw [VertexWeights.infRowElem_eq_zero_of_rightZero_gt
                (sixVertexWeights_isConserving q) 1 (x 0) z (Nat.lt_of_not_ge hgt), mul_zero] at hV
              exact hV rfl
            exact ⟨⟨V.1, le_trans hle (le_max_right _ _)⟩, Finset.mem_univ _, hV, rfl⟩
          have hstep : ∀ U : Utop,
              (c_head *
                ∑ V : Vmax,
                  (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                    (fun s ↦ (y s)⁻¹) z bot₀ V.1 *
                  (sixVertexWeights q).infRowElem 1 0 (x 0) z V.1 U.1) *
              (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1)
                (x ∘ Fin.succ) z U.1 top₀ =
              c_head *
                ∑ V : Vmax,
                  (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
                    (fun s ↦ (y s)⁻¹) z bot₀ V.1 *
                  ((sixVertexWeights q).infRowElem 1 0 (x 0) z V.1 U.1 *
                    (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1)
                      (x ∘ Fin.succ) z U.1 top₀) := fun U ↦ by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun V _ ↦ by ring
          simp_rw [hinner_V, hstep]
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun V _ ↦ ?_
          have hV_succ : (∑ U : Utop,
              (sixVertexWeights q).infRowElem 1 0 (x 0) z V.1 U.1 *
              (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1)
                (x ∘ Fin.succ) z U.1 top₀) =
              (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin (N + 1) ↦ 1)
                x z V.1 top₀ := by
            symm
            exact VertexWeights.multiRowPartitionFn_succ (sixVertexWeights_isConserving q)
              (fun _ : Fin (N + 1) ↦ 1) x z V.1 top₀
          rw [← Finset.mul_sum, hV_succ]
        have hprod : c_head * c_tail =
            ∏ r : Fin (N + 1), ∏ s : Fin M, (1 - q * x r * y s) / (1 - x r * y s) :=
          (Fin.prod_univ_succ
            (fun r : Fin (N + 1) ↦ ∏ s : Fin M, (1 - q * x r * y s) / (1 - x r * y s))).symm
        rw [hdouble, ← mul_assoc, mul_comm c_tail c_head, hprod]
      exact (hsumm.hasSum.tsum_eq ▸ (hcol1.symm.trans (hcomm.symm.trans hcol2))) ▸ hsumm.hasSum

private theorem multiRowDualPartitionFn_sixVertexDot_zero_zero {M : ℕ} (q : ℂ)
    (y : Fin M → ℂ) (z : ℕ → ℂ) :
    (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
      (fun s ↦ (y s)⁻¹) z 0 0 = 1 := by
  induction M with
  | zero => simp only [multiRowDualPartitionFn_fin0, ↓reduceIte]
  | succ M ih =>
    rw [VertexWeights.multiRowDualPartitionFn_succ (sixVertexDotWeights_isConserving q)]
    rw [Finset.sum_eq_single (⟨0, le_rfl⟩ : { U : BoundedString 1 //
        U.supportBound ≤ (0 : BoundedString 1).supportBound })]
    · dsimp only
      rw [show ((fun _ : Fin (M + 1) ↦ (1 : Fin 2)) ∘ Fin.succ) = fun _ ↦ 1 from rfl,
        show ((fun s ↦ (y s)⁻¹) ∘ Fin.succ) = fun s ↦ ((y ∘ Fin.succ) s)⁻¹ from rfl,
        ih (y ∘ Fin.succ), one_mul]
      have happ := sixVertexDDotOp_apply_single q (y 0)⁻¹ z 0 0
      rw [sixVertexDDotOp_single_zero] at happ
      simpa using happ.symm
    · intro U _ hne
      exfalso
      apply hne
      ext1
      exact boundedString_eq_zero_of_supportBound_le_zero (by simpa using U.2)
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Dotted Cauchy summation identity (`HasSum` form) under tail geometric decay from column `K₀`
onward:
`∑_{S ∈ s(1)} F_S(x_1, …, x_N; z) Ġ_S(y_1⁻¹, …, y_M⁻¹; z) =
  F_{(1^N)}(x_1, …, x_N; z) ∏_{i=1}^N ∏_{j=1}^M (1 - q x_i y_j) / (1 - x_i y_j)`. -/
theorem sixVertex_cauchy_dot_hasSum_of_tail {N M : ℕ} (q : ℂ)
    (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ)
    (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hqyz : ∀ (s : Fin M) (k : ℕ), 1 - q * y s * z k ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (hqxy : ∀ (r : Fin N) (s : Fin M), 1 - q * x r * y s ≠ 0)
    (htail : ∃ K₀ : ℕ, ∃ ε : ℝ, ε < 1 ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), K₀ ≤ k → ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    HasSum
      (fun S : BoundedString 1 ↦
        sixVertexF q x z S * sixVertexGDot q N (fun s ↦ (y s)⁻¹) z S)
      (sixVertexF q x z (BoundedString.constPrefix 1 N 1 (le_refl 1)) *
        ∏ r : Fin N, ∏ s : Fin M, (1 - q * x r * y s) / (1 - x r * y s)) := by
  let top₀ : BoundedString 1 := BoundedString.constPrefix 1 N 1 (le_refl 1)
  have hmc := sixVertex_multiC_multiDDot_hasSum_of_tail q x y z 0 top₀ hx hy hyz hqyz hxy hqxy htail
  have hrhs : (∑ U : { U : BoundedString 1 //
        U.supportBound ≤ max (0 : BoundedString 1).supportBound top₀.supportBound },
        (sixVertexDotWeights q).multiRowDualPartitionFn (fun _ : Fin M ↦ 1)
          (fun s ↦ (y s)⁻¹) z 0 U.1 *
        (sixVertexWeights q).multiRowPartitionFn (fun _ : Fin N ↦ 1) x z U.1 top₀) =
      sixVertexF q x z top₀ := by
    rw [Finset.sum_eq_single (⟨0, le_max_left _ _⟩ : { U : BoundedString 1 //
        U.supportBound ≤ max (0 : BoundedString 1).supportBound top₀.supportBound })]
    · rw [multiRowDualPartitionFn_sixVertexDot_zero_zero, one_mul,
      sixVertexF_eq_multiRowPartitionFn]
    · intro U _ hne
      have hgt : (0 : BoundedString 1).supportBound < U.1.supportBound := by
        by_contra hle
        exact hne (Subtype.ext (boundedString_eq_zero_of_supportBound_le_zero (by simpa using hle)))
      rw [VertexWeights.multiRowDualPartitionFn_eq_zero_of_gt (sixVertexDotWeights q) _ _ z hgt,
        zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrhs, mul_comm] at hmc
  refine hmc.congr_fun fun S ↦ ?_
  rw [sixVertexF_eq_multiRowPartitionFn, sixVertexGDot_def]

/-- Dotted Cauchy summation identity (`tsum` form) under tail geometric decay from column `K₀`
onward. -/
theorem sixVertex_cauchy_dot_of_tail {N M : ℕ} (q : ℂ)
    (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ)
    (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hqyz : ∀ (s : Fin M) (k : ℕ), 1 - q * y s * z k ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (hqxy : ∀ (r : Fin N) (s : Fin M), 1 - q * x r * y s ≠ 0)
    (htail : ∃ K₀ : ℕ, ∃ ε : ℝ, ε < 1 ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), K₀ ≤ k → ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    (∑' S : BoundedString 1,
        sixVertexF q x z S * sixVertexGDot q N (fun s ↦ (y s)⁻¹) z S) =
      sixVertexF q x z (BoundedString.constPrefix 1 N 1 (le_refl 1)) *
        ∏ r : Fin N, ∏ s : Fin M, (1 - q * x r * y s) / (1 - x r * y s) :=
  (sixVertex_cauchy_dot_hasSum_of_tail q x y z hx hy hyz hqyz hxy hqxy htail).tsum_eq

/-- Dotted Cauchy summation identity (`HasSum` form) under all-column geometric decay of
`sixVertexCauchyConvAt`. -/
theorem sixVertex_cauchy_dot_hasSum {N M : ℕ} (q : ℂ)
    (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ)
    (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hqyz : ∀ (s : Fin M) (k : ℕ), 1 - q * y s * z k ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (hqxy : ∀ (r : Fin N) (s : Fin M), 1 - q * x r * y s ≠ 0)
    (hbound : ∃ ε : ℝ, ε < 1 ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    HasSum
      (fun S : BoundedString 1 ↦
        sixVertexF q x z S * sixVertexGDot q N (fun s ↦ (y s)⁻¹) z S)
      (sixVertexF q x z (BoundedString.constPrefix 1 N 1 (le_refl 1)) *
        ∏ r : Fin N, ∏ s : Fin M, (1 - q * x r * y s) / (1 - x r * y s)) :=
  let ⟨ε, hε1, hε⟩ := hbound
  sixVertex_cauchy_dot_hasSum_of_tail q x y z hx hy hyz hqyz hxy hqxy
    ⟨0, ε, hε1, fun r s k _ ↦ hε r s k⟩

/-- Dotted Cauchy summation identity (`tsum` form) under all-column geometric decay of
`sixVertexCauchyConvAt`. -/
theorem sixVertex_cauchy_dot {N M : ℕ} (q : ℂ)
    (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ)
    (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hqyz : ∀ (s : Fin M) (k : ℕ), 1 - q * y s * z k ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (hqxy : ∀ (r : Fin N) (s : Fin M), 1 - q * x r * y s ≠ 0)
    (hbound : ∃ ε : ℝ, ε < 1 ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    (∑' S : BoundedString 1,
        sixVertexF q x z S * sixVertexGDot q N (fun s ↦ (y s)⁻¹) z S) =
      sixVertexF q x z (BoundedString.constPrefix 1 N 1 (le_refl 1)) *
        ∏ r : Fin N, ∏ s : Fin M, (1 - q * x r * y s) / (1 - x r * y s) :=
  (sixVertex_cauchy_dot_hasSum q x y z hx hy hyz hqyz hxy hqxy hbound).tsum_eq

/-- Undotted Cauchy summation identity (`HasSum` form) under tail geometric decay from column `K₀`
onward, deduced from `sixVertex_cauchy_dot_hasSum_of_tail` via `sixVertexGDot_flip_sym`. -/
theorem sixVertex_cauchy_hasSum_of_tail {N M : ℕ} {q : ℂ} (hq : q ≠ 0)
    (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ≠ 0)
    (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hqyz : ∀ (s : Fin M) (k : ℕ), 1 - q * y s * z k ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (hqxy : ∀ (r : Fin N) (s : Fin M), 1 - q * x r * y s ≠ 0)
    (htail : ∃ K₀ : ℕ, ∃ ε : ℝ, ε < 1 ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), K₀ ≤ k → ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    HasSum
      (fun S : BoundedString 1 ↦
        sixVertexCS q S * sixVertexF q x z S *
          sixVertexG q N y (fun k ↦ (q * z k)⁻¹) S)
      (q ^ (N * (N + 1) / 2) *
        sixVertexF q x z (BoundedString.constPrefix 1 N 1 (le_refl 1)) *
        ∏ r : Fin N, ∏ s : Fin M, (1 - q * x r * y s) / (1 - x r * y s)) := by
  have hyz' : ∀ (s : Fin M) (k : ℕ), (y s)⁻¹ - z k ≠ 0 := fun s k ↦ by
    rw [inv_sub_eq_div (hy s)]
    refine div_ne_zero (fun h ↦ hyz s k ?_) (hy s)
    linear_combination h
  have hdot := (sixVertex_cauchy_dot_hasSum_of_tail q x y z hx hy hyz hqyz hxy hqxy htail).mul_left
    (q ^ (N * (N + 1) / 2))
  rw [← mul_assoc] at hdot
  refine hdot.congr_fun fun S ↦ ?_
  have hflip := sixVertexGDot_flip_sym hq N y hy z hz hyz' S
  have hpow_ne : q ^ (N * (N + 1) / 2) ≠ 0 := pow_ne_zero _ hq
  have hz_eq : (fun k : ℕ ↦ q⁻¹ * (z k)⁻¹) = fun k : ℕ ↦ (q * z k)⁻¹ := by
    funext k; ring
  rw [hz_eq] at hflip
  calc sixVertexCS q S * sixVertexF q x z S *
        sixVertexG q N y (fun k ↦ (q * z k)⁻¹) S
      = (q ^ (N * (N + 1) / 2) * (q ^ (N * (N + 1) / 2))⁻¹) *
          (sixVertexCS q S * sixVertexF q x z S *
            sixVertexG q N y (fun k ↦ (q * z k)⁻¹) S) := by rw [mul_inv_cancel₀ hpow_ne, one_mul]
    _ = q ^ (N * (N + 1) / 2) *
          (sixVertexF q x z S * ((q ^ (N * (N + 1) / 2))⁻¹ * sixVertexCS q S *
            sixVertexG q N y (fun k ↦ (q * z k)⁻¹) S)) := by ring
    _ = q ^ (N * (N + 1) / 2) *
          (sixVertexF q x z S * sixVertexGDot q N (fun s ↦ (y s)⁻¹) z S) := by rw [hflip]

/-- Undotted Cauchy summation identity (`tsum` form) under tail geometric decay from column `K₀`
onward. -/
theorem sixVertex_cauchy_of_tail {N M : ℕ} {q : ℂ} (hq : q ≠ 0)
    (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ≠ 0)
    (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hqyz : ∀ (s : Fin M) (k : ℕ), 1 - q * y s * z k ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (hqxy : ∀ (r : Fin N) (s : Fin M), 1 - q * x r * y s ≠ 0)
    (htail : ∃ K₀ : ℕ, ∃ ε : ℝ, ε < 1 ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), K₀ ≤ k → ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    (∑' S : BoundedString 1,
        sixVertexCS q S * sixVertexF q x z S *
          sixVertexG q N y (fun k ↦ (q * z k)⁻¹) S) =
      q ^ (N * (N + 1) / 2) *
        sixVertexF q x z (BoundedString.constPrefix 1 N 1 (le_refl 1)) *
        ∏ r : Fin N, ∏ s : Fin M, (1 - q * x r * y s) / (1 - x r * y s) :=
  (sixVertex_cauchy_hasSum_of_tail hq x y z hz hx hy hyz hqyz hxy hqxy htail).tsum_eq

/-- Undotted Cauchy summation identity (`HasSum` form) under all-column geometric decay of
`sixVertexCauchyConvAt`. -/
theorem sixVertex_cauchy_hasSum {N M : ℕ} {q : ℂ} (hq : q ≠ 0)
    (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ≠ 0)
    (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hqyz : ∀ (s : Fin M) (k : ℕ), 1 - q * y s * z k ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (hqxy : ∀ (r : Fin N) (s : Fin M), 1 - q * x r * y s ≠ 0)
    (hbound : ∃ ε : ℝ, ε < 1 ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    HasSum
      (fun S : BoundedString 1 ↦
        sixVertexCS q S * sixVertexF q x z S *
          sixVertexG q N y (fun k ↦ (q * z k)⁻¹) S)
      (q ^ (N * (N + 1) / 2) *
        sixVertexF q x z (BoundedString.constPrefix 1 N 1 (le_refl 1)) *
        ∏ r : Fin N, ∏ s : Fin M, (1 - q * x r * y s) / (1 - x r * y s)) :=
  let ⟨ε, hε1, hε⟩ := hbound
  sixVertex_cauchy_hasSum_of_tail hq x y z hz hx hy hyz hqyz hxy hqxy
    ⟨0, ε, hε1, fun r s k _ ↦ hε r s k⟩

/-- Undotted Cauchy summation identity (`tsum` form) under all-column geometric decay of
`sixVertexCauchyConvAt`. -/
theorem sixVertex_cauchy {N M : ℕ} {q : ℂ} (hq : q ≠ 0)
    (x : Fin N → ℂ) (y : Fin M → ℂ) (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ≠ 0)
    (hx : ∀ (r : Fin N) (k : ℕ), x r - q * z k ≠ 0)
    (hy : ∀ s : Fin M, y s ≠ 0)
    (hyz : ∀ (s : Fin M) (k : ℕ), 1 - y s * z k ≠ 0)
    (hqyz : ∀ (s : Fin M) (k : ℕ), 1 - q * y s * z k ≠ 0)
    (hxy : ∀ (r : Fin N) (s : Fin M), 1 - x r * y s ≠ 0)
    (hqxy : ∀ (r : Fin N) (s : Fin M), 1 - q * x r * y s ≠ 0)
    (hbound : ∃ ε : ℝ, ε < 1 ∧
      ∀ (r : Fin N) (s : Fin M) (k : ℕ), ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε) :
    (∑' S : BoundedString 1,
        sixVertexCS q S * sixVertexF q x z S *
          sixVertexG q N y (fun k ↦ (q * z k)⁻¹) S) =
      q ^ (N * (N + 1) / 2) *
        sixVertexF q x z (BoundedString.constPrefix 1 N 1 (le_refl 1)) *
        ∏ r : Fin N, ∏ s : Fin M, (1 - q * x r * y s) / (1 - x r * y s) :=
  (sixVertex_cauchy_hasSum hq x y z hz hx hy hyz hqyz hxy hqxy hbound).tsum_eq

end CauchyIdentities

/-! ### 3. Concrete non-degenerate complex witness -/

section Witness

/-- Non-degenerate `N = 1, M = 1` complex witness instantiating all hypotheses of
`sixVertex_cauchy` with a nonzero closed-form sum `3 / 8`. -/
theorem sixVertex_cauchy_witness :
    let q : ℂ := 1 / 2
    let x : Fin 1 → ℂ := ![3 / 2]
    let y : Fin 1 → ℂ := ![1 / 3]
    let z : ℕ → ℂ := fun _ ↦ 1
    (∑' S : BoundedString 1,
        sixVertexCS q S * sixVertexF q x z S *
          sixVertexG q 1 y (fun k ↦ (q * z k)⁻¹) S) = 3 / 8 := by
  dsimp only
  have hc := sixVertex_cauchy (N := 1) (M := 1) (q := (1 / 2 : ℂ)) (by norm_num)
    ![3 / 2] ![1 / 3] (fun _ ↦ 1) (fun _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) ⟨3 / 4, by norm_num, fun r s _ ↦ ?_⟩
  · rw [hc, sixVertexF_constOne_one]
    norm_num
  · fin_cases r; fin_cases s; dsimp only
    rw [sixVertexCauchyConvAt_def]
    have hx0 : (![3 / 2] : Fin 1 → ℂ) ⟨0, Nat.zero_lt_one⟩ = 3 / 2 := rfl
    have hy0 : (![1 / 3] : Fin 1 → ℂ) ⟨0, Nat.zero_lt_one⟩ = 1 / 3 := rfl
    rw [hx0, hy0, show ((1 - (1 / 2 : ℂ) * (1 / 3 : ℂ) * 1) / (1 - (1 / 3 : ℂ) * 1)) *
        (((3 / 2 : ℂ) - 1) / ((3 / 2 : ℂ) - (1 / 2 : ℂ) * 1)) = ((5 / 8 : ℝ) : ℂ) from by norm_num,
      Complex.norm_real]
    norm_num

end Witness

end Combinatorics
