/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SchauderFrame.Besselian

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Normed.Module.BoundedCoefficients
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Unconditional Schauder Frame Families, Multipliers, and Reflexive Duality

* General-index unconditional Schauder frames (`NormedSpace.IsUnconditionalSchauderFrameFamily`),
  finite subsum/multiplier operators (`schauderFrameFinsetSum`, `schauderFrameFinsetMul`),
  constants (`unconditionalFrameConst`, `IsUnconditionalSchauderFrameWith`), and Besselian TFAE.
* Continuous bilinear `ℓ^∞(ι, 𝕜)`-multiplier operator (`unconditionalFrameMultiplier`), Banach
  and weakly sequentially complete TFAE theorems, and reflexive dual role-swapping (`.dual`).

## Main declarations

* `NormedSpace.IsUnconditionalSchauderFrameFamily`, `NormedSpace.schauderFrameFinsetSum`,
  `NormedSpace.schauderFrameFinsetMul`, `NormedSpace.unconditionalFrameConst`,
  `NormedSpace.IsUnconditionalSchauderFrameWith`: general-index unconditional Schauder frames and
  their finite-subset operators and unconditional frame constants.
* `NormedSpace.unconditionalFrameMultiplier`,
  `NormedSpace.isUnconditionalSchauderFrame_tfae_of_isSchauderFrame`,
  `NormedSpace.isUnconditionalSchauderFrame_tfae_of_isWeaklySeqComplete`: bounded `ℓ^∞`-multiplier
  operators and characterizations of unconditional Schauder frames.
* `NormedSpace.IsUnconditionalSchauderFrameFamily.dual`,
  `NormedSpace.IsUnconditionalSchauderFrameFamily.dual_via_equiv`,
  `NormedSpace.unconditionalFrameConst_dual`: reflexive dual role-swapping with exact constant
  preservation.
-/

public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal lp

namespace NormedSpace

/-! ### General-index unconditional Schauder frames and finite subsum operators -/

section Family

variable (𝕜 : Type*) {ι κ E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A family `(a, bDual)` indexed by `ι` in `E × StrongDual 𝕜 E` is an *unconditional Schauder
frame family* of `E` if every `x : E` satisfies `HasSum (fun i ↦ bDual i x • a i) x`. -/
def IsUnconditionalSchauderFrameFamily (a : ι → E) (bDual : ι → StrongDual 𝕜 E) : Prop :=
  ∀ x : E, HasSum (fun i ↦ bDual i x • a i) x

/-- The finite-subset partial sum operator `∑ k ∈ F, (bDual k).smulRight (a k)`. -/
def schauderFrameFinsetSum (a : ι → E) (bDual : ι → StrongDual 𝕜 E) (F : Finset ι) :
    E →L[𝕜] E := ∑ k ∈ F, (bDual k).smulRight (a k)

/-- The finite-subset multiplier operator `∑ k ∈ F, c k • (bDual k).smulRight (a k)`. -/
def schauderFrameFinsetMul (a : ι → E) (bDual : ι → StrongDual 𝕜 E) (F : Finset ι)
    (c : ι → 𝕜) : E →L[𝕜] E := ∑ k ∈ F, c k • (bDual k).smulRight (a k)

/-- The unconditional Schauder frame constant
`K_u = ⨆ F : Finset ι, ‖schauderFrameFinsetSum 𝕜 a bDual F‖`. -/
noncomputable def unconditionalFrameConst (a : ι → E) (bDual : ι → StrongDual 𝕜 E) : ℝ :=
  ⨆ F : Finset ι, ‖schauderFrameFinsetSum 𝕜 a bDual F‖

variable {𝕜} {a : ι → E} {bDual : ι → StrongDual 𝕜 E}

lemma isUnconditionalSchauderFrameFamily_def :
    IsUnconditionalSchauderFrameFamily 𝕜 a bDual ↔
      ∀ x : E, HasSum (fun i ↦ bDual i x • a i) x := Iff.rfl

@[simp, grind =] lemma isUnconditionalSchauderFrameFamily_iff :
    IsUnconditionalSchauderFrameFamily 𝕜 a bDual ↔
      ∀ x : E, HasSum (fun i ↦ bDual i x • a i) x := Iff.rfl

lemma schauderFrameFinsetSum_def (a : ι → E) (bDual : ι → StrongDual 𝕜 E) (F : Finset ι) :
    schauderFrameFinsetSum 𝕜 a bDual F = ∑ k ∈ F, (bDual k).smulRight (a k) := by rfl

lemma schauderFrameFinsetMul_def (a : ι → E) (bDual : ι → StrongDual 𝕜 E) (F : Finset ι)
    (c : ι → 𝕜) :
    schauderFrameFinsetMul 𝕜 a bDual F c = ∑ k ∈ F, c k • (bDual k).smulRight (a k) := by rfl

lemma unconditionalFrameConst_def (a : ι → E) (bDual : ι → StrongDual 𝕜 E) :
    unconditionalFrameConst 𝕜 a bDual = ⨆ F : Finset ι, ‖schauderFrameFinsetSum 𝕜 a bDual F‖ :=
  by rfl

@[simp, grind =] lemma schauderFrameFinsetSum_empty : schauderFrameFinsetSum 𝕜 a bDual ∅ = 0 := by
  simp [schauderFrameFinsetSum_def]

@[simp, grind =] lemma schauderFrameFinsetMul_empty (c : ι → 𝕜) :
    schauderFrameFinsetMul 𝕜 a bDual ∅ c = 0 := by simp [schauderFrameFinsetMul_def]

@[simp, grind =] lemma schauderFrameFinsetSum_apply (F : Finset ι) (x : E) :
    schauderFrameFinsetSum 𝕜 a bDual F x = ∑ k ∈ F, bDual k x • a k := by
  simp [schauderFrameFinsetSum_def]

@[simp, grind =] lemma schauderFrameFinsetMul_apply (F : Finset ι) (c : ι → 𝕜) (x : E) :
    schauderFrameFinsetMul 𝕜 a bDual F c x = ∑ k ∈ F, c k • bDual k x • a k := by
  simp [schauderFrameFinsetMul_def]

@[simp] lemma schauderFrameFinsetMul_one (F : Finset ι) :
    schauderFrameFinsetMul 𝕜 a bDual F 1 = schauderFrameFinsetSum 𝕜 a bDual F := by ext x; simp

@[simp] lemma schauderFrameFinsetSum_range {a₀ : ℕ → E} {b₀ : ℕ → StrongDual 𝕜 E} (n : ℕ) :
    schauderFrameFinsetSum 𝕜 a₀ b₀ (Finset.range n) = schauderFramePartialSum 𝕜 a₀ b₀ n := by
  ext x; simp [schauderFramePartialSum_apply]

lemma IsUnconditionalSchauderFrameFamily.hasSum (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual)
    (x : E) : HasSum (fun i ↦ bDual i x • a i) x := hf x

lemma IsUnconditionalSchauderFrameFamily.summable
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) (x : E) :
    Summable fun i ↦ bDual i x • a i := ⟨x, hf x⟩

lemma IsUnconditionalSchauderFrameFamily.tsum_eq [T2Space E]
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) (x : E) :
    ∑' i, bDual i x • a i = x := (hf x).tsum_eq

theorem isUnconditionalSchauderFrameFamily_nat_iff {a₀ : ℕ → E} {b₀ : ℕ → StrongDual 𝕜 E} :
    IsUnconditionalSchauderFrameFamily 𝕜 a₀ b₀ ↔ IsUnconditionalSchauderFrame 𝕜 a₀ b₀ := by
  rw [isUnconditionalSchauderFrameFamily_iff, isUnconditionalSchauderFrame_iff]

alias ⟨IsUnconditionalSchauderFrameFamily.toNat, IsUnconditionalSchauderFrame.toFamily⟩ :=
  isUnconditionalSchauderFrameFamily_nat_iff

theorem isUnconditionalSchauderFrameFamily_comp_equiv_iff (e : κ ≃ ι) :
    IsUnconditionalSchauderFrameFamily 𝕜 (a ∘ e) (bDual ∘ e) ↔
      IsUnconditionalSchauderFrameFamily 𝕜 a bDual := by
  rw [isUnconditionalSchauderFrameFamily_iff, isUnconditionalSchauderFrameFamily_iff]
  exact forall_congr' fun x ↦ Equiv.hasSum_iff (f := fun i ↦ bDual i x • a i) e

lemma IsUnconditionalSchauderFrameFamily.comp_equiv
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) (e : κ ≃ ι) :
    IsUnconditionalSchauderFrameFamily 𝕜 (a ∘ e) (bDual ∘ e) :=
  (isUnconditionalSchauderFrameFamily_comp_equiv_iff e).2 hf

lemma IsUnconditionalSchauderFrameFamily.reindex
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) (e : ι ≃ κ) :
    IsUnconditionalSchauderFrameFamily 𝕜 (a ∘ e.symm) (bDual ∘ e.symm) := hf.comp_equiv e.symm

lemma IsUnconditionalSchauderFrameFamily.toSchauderFrame_of_equiv
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) (e : ℕ ≃ ι) :
    IsUnconditionalSchauderFrame 𝕜 (a ∘ e) (bDual ∘ e) := (hf.comp_equiv e).toNat

lemma isUnconditionalSchauderFrameFamily_of_equiv {e : ℕ ≃ ι}
    (hf : IsUnconditionalSchauderFrame 𝕜 (a ∘ e) (bDual ∘ e)) :
    IsUnconditionalSchauderFrameFamily 𝕜 a bDual :=
  (isUnconditionalSchauderFrameFamily_comp_equiv_iff e).1 hf.toFamily

theorem IsUnconditionalSchauderFrameFamily.map
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) (T : E ≃L[𝕜] F) :
    IsUnconditionalSchauderFrameFamily 𝕜 (T ∘ a)
      (fun i ↦ (bDual i).comp T.symm.toContinuousLinearMap) := fun y ↦ by
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, map_smul, T.apply_symm_apply] using
    (hf (T.symm y)).mapL (T : E →L[𝕜] F)

theorem IsUnconditionalSchauderFrameFamily.map_retract
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) {U : F →L[𝕜] E} {V : E →L[𝕜] F}
    (hVU : V.comp U = ContinuousLinearMap.id 𝕜 F) :
    IsUnconditionalSchauderFrameFamily 𝕜 (V ∘ a) (fun i ↦ (bDual i).comp U) := fun y ↦ by
  have hy : V (U y) = y := congrArg (fun L : F →L[𝕜] F ↦ L y) hVU
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_smul, hy] using
    (hf (U y)).mapL V

@[simp] lemma schauderFrameFinsetSum_comp_equiv (e : κ ≃ ι) (F : Finset κ) :
    schauderFrameFinsetSum 𝕜 (a ∘ e) (bDual ∘ e) F =
      schauderFrameFinsetSum 𝕜 a bDual (F.map e.toEmbedding) := by ext x; simp [Finset.sum_map]

@[simp] lemma unconditionalFrameConst_comp_equiv (e : κ ≃ ι) :
    unconditionalFrameConst 𝕜 (a ∘ e) (bDual ∘ e) = unconditionalFrameConst 𝕜 a bDual := by
  simp only [unconditionalFrameConst_def, schauderFrameFinsetSum_comp_equiv]
  have hG (G : Finset ι) : (G.map e.symm.toEmbedding).map e.toEmbedding = G := by ext i; simp
  have hbdd :
      BddAbove (Set.range fun F : Finset κ ↦
        ‖schauderFrameFinsetSum 𝕜 a bDual (F.map e.toEmbedding)‖) ↔
      BddAbove (Set.range fun G : Finset ι ↦ ‖schauderFrameFinsetSum 𝕜 a bDual G‖) :=
    ⟨fun ⟨C, hC⟩ ↦ ⟨C, Set.forall_mem_range.2 fun G ↦ by
        simpa [hG G] using hC (Set.mem_range_self (G.map e.symm.toEmbedding))⟩,
     fun ⟨C, hC⟩ ↦ ⟨C, Set.forall_mem_range.2 fun F ↦ hC (Set.mem_range_self _)⟩⟩
  by_cases hb : BddAbove (Set.range fun G : Finset ι ↦ ‖schauderFrameFinsetSum 𝕜 a bDual G‖)
  · exact le_antisymm (ciSup_le fun F ↦ le_ciSup hb (F.map e.toEmbedding))
      (ciSup_le fun G ↦ by simpa [hG G] using le_ciSup (hbdd.2 hb) (G.map e.symm.toEmbedding))
  · rw [Real.iSup_of_not_bddAbove (mt hbdd.1 hb), Real.iSup_of_not_bddAbove hb]

theorem unconditionalFrameConst_nonneg (a : ι → E) (bDual : ι → StrongDual 𝕜 E) :
    0 ≤ unconditionalFrameConst 𝕜 a bDual := Real.iSup_nonneg fun _ ↦ norm_nonneg _

theorem opNorm_schauderFrameFinsetSum_le_const
    (hb : BddAbove (Set.range fun F : Finset ι ↦ ‖schauderFrameFinsetSum 𝕜 a bDual F‖))
    (F : Finset ι) : ‖schauderFrameFinsetSum 𝕜 a bDual F‖ ≤ unconditionalFrameConst 𝕜 a bDual :=
  le_ciSup hb F

theorem schauderFrameConst_le_unconditionalFrameConst {a₀ : ℕ → E} {b₀ : ℕ → StrongDual 𝕜 E}
    (hb : BddAbove (Set.range fun F : Finset ℕ ↦ ‖schauderFrameFinsetSum 𝕜 a₀ b₀ F‖)) :
    schauderFrameConst 𝕜 a₀ b₀ ≤ unconditionalFrameConst 𝕜 a₀ b₀ := by
  rw [schauderFrameConst_def]
  exact ciSup_le fun n ↦ by
    simpa [schauderFrameFinsetSum_range] using
      opNorm_schauderFrameFinsetSum_le_const hb (Finset.range n)

theorem bddAbove_opNorm_finsetSum_of_forall_summable [CompleteSpace E]
    (hs : ∀ x : E, Summable fun i ↦ bDual i x • a i) :
    BddAbove (Set.range fun F : Finset ι ↦ ‖schauderFrameFinsetSum 𝕜 a bDual F‖) := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := schauderFrameFinsetSum 𝕜 a bDual) fun x ↦ by
    classical
    obtain ⟨F₀, hF₀⟩ := summable_iff_vanishing_norm.1 (hs x) 1 zero_lt_one
    refine ⟨(∑ k ∈ F₀, ‖bDual k x • a k‖) + 1, fun F ↦ ?_⟩
    have hdecomp : schauderFrameFinsetSum 𝕜 a bDual F x =
        schauderFrameFinsetSum 𝕜 a bDual (F ∩ F₀) x +
          schauderFrameFinsetSum 𝕜 a bDual (F \ F₀) x := by
      simp only [schauderFrameFinsetSum_apply]
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter F F₀).symm, Finset.union_comm,
        Finset.sdiff_union_inter]
    have hhead : ‖schauderFrameFinsetSum 𝕜 a bDual (F ∩ F₀) x‖ ≤ ∑ k ∈ F₀, ‖bDual k x • a k‖ := by
      rw [schauderFrameFinsetSum_apply]
      exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ norm_nonneg _)
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add hhead
      (by rw [schauderFrameFinsetSum_apply]; exact (hF₀ (F \ F₀) Finset.sdiff_disjoint).le))
  exact ⟨C, Set.forall_mem_range.mpr hC⟩

theorem IsUnconditionalSchauderFrameFamily.bddAbove_opNorm_finsetSum [CompleteSpace E]
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) :
    BddAbove (Set.range fun F : Finset ι ↦ ‖schauderFrameFinsetSum 𝕜 a bDual F‖) :=
  bddAbove_opNorm_finsetSum_of_forall_summable fun x ↦ hf.summable x

theorem IsUnconditionalSchauderFrameFamily.opNorm_finsetSum_le_const [CompleteSpace E]
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) (F : Finset ι) :
    ‖schauderFrameFinsetSum 𝕜 a bDual F‖ ≤ unconditionalFrameConst 𝕜 a bDual :=
  opNorm_schauderFrameFinsetSum_le_const hf.bddAbove_opNorm_finsetSum F

theorem IsUnconditionalSchauderFrameFamily.one_le_unconditionalFrameConst
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G] [Nontrivial G]
    {aG : ι → G} {bG : ι → StrongDual 𝕜 G} (hf : IsUnconditionalSchauderFrameFamily 𝕜 aG bG) :
    1 ≤ unconditionalFrameConst 𝕜 aG bG := by
  obtain ⟨x, hx⟩ := exists_ne (0 : G)
  have hle : ‖x‖ ≤ unconditionalFrameConst 𝕜 aG bG * ‖x‖ :=
    le_of_tendsto (hf x).norm <| Eventually.of_forall fun F ↦ by
      simpa only [schauderFrameFinsetSum_apply] using
        (schauderFrameFinsetSum 𝕜 aG bG F).le_of_opNorm_le (hf.opNorm_finsetSum_le_const F) x
  exact le_of_mul_le_mul_right (by simpa using hle) (norm_pos_iff.2 hx)

theorem IsUnconditionalSchauderFrame.bddAbove_opNorm_finsetSum [CompleteSpace E]
    {a₀ : ℕ → E} {b₀ : ℕ → StrongDual 𝕜 E} (hf : IsUnconditionalSchauderFrame 𝕜 a₀ b₀) :
    BddAbove (Set.range fun F : Finset ℕ ↦ ‖schauderFrameFinsetSum 𝕜 a₀ b₀ F‖) :=
  hf.toFamily.bddAbove_opNorm_finsetSum

theorem IsUnconditionalSchauderFrame.opNorm_finsetSum_le_const [CompleteSpace E]
    {a₀ : ℕ → E} {b₀ : ℕ → StrongDual 𝕜 E} (hf : IsUnconditionalSchauderFrame 𝕜 a₀ b₀)
    (F : Finset ℕ) : ‖schauderFrameFinsetSum 𝕜 a₀ b₀ F‖ ≤ unconditionalFrameConst 𝕜 a₀ b₀ :=
  hf.toFamily.opNorm_finsetSum_le_const F

theorem IsUnconditionalSchauderFrame.one_le_unconditionalFrameConst
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G] [Nontrivial G]
    {a₀ : ℕ → G} {b₀ : ℕ → StrongDual 𝕜 G} (hf : IsUnconditionalSchauderFrame 𝕜 a₀ b₀) :
    1 ≤ unconditionalFrameConst 𝕜 a₀ b₀ := hf.toFamily.one_le_unconditionalFrameConst

end Family

section UnconditionalFrameWith

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- An `ℕ`-indexed pair `(a, bDual)` is an *unconditional Schauder frame with constant `C`* if it
is an unconditional Schauder frame and every finite-subset partial-sum operator has norm `≤ C`. -/
def IsUnconditionalSchauderFrameWith (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) (C : ℝ) : Prop :=
  IsUnconditionalSchauderFrame 𝕜 a bDual ∧
    ∀ F : Finset ℕ, ‖schauderFrameFinsetSum 𝕜 a bDual F‖ ≤ C

variable {𝕜} {a₀ : ℕ → E} {b₀ : ℕ → StrongDual 𝕜 E} {C : ℝ}

lemma isUnconditionalSchauderFrameWith_def :
    IsUnconditionalSchauderFrameWith 𝕜 a₀ b₀ C ↔
      IsUnconditionalSchauderFrame 𝕜 a₀ b₀ ∧
        ∀ F : Finset ℕ, ‖schauderFrameFinsetSum 𝕜 a₀ b₀ F‖ ≤ C := Iff.rfl

@[simp, grind =] lemma isUnconditionalSchauderFrameWith_iff :
    IsUnconditionalSchauderFrameWith 𝕜 a₀ b₀ C ↔
      IsUnconditionalSchauderFrame 𝕜 a₀ b₀ ∧
        ∀ F : Finset ℕ, ‖schauderFrameFinsetSum 𝕜 a₀ b₀ F‖ ≤ C := Iff.rfl

lemma IsUnconditionalSchauderFrameWith.isUnconditionalSchauderFrame
    (h : IsUnconditionalSchauderFrameWith 𝕜 a₀ b₀ C) : IsUnconditionalSchauderFrame 𝕜 a₀ b₀ := h.1

lemma IsUnconditionalSchauderFrameWith.opNorm_finsetSum_le
    (h : IsUnconditionalSchauderFrameWith 𝕜 a₀ b₀ C) (F : Finset ℕ) :
    ‖schauderFrameFinsetSum 𝕜 a₀ b₀ F‖ ≤ C := h.2 F

theorem IsUnconditionalSchauderFrame.isUnconditionalSchauderFrameWith [CompleteSpace E]
    (hf : IsUnconditionalSchauderFrame 𝕜 a₀ b₀) :
    IsUnconditionalSchauderFrameWith 𝕜 a₀ b₀ (unconditionalFrameConst 𝕜 a₀ b₀) :=
  ⟨hf, hf.opNorm_finsetSum_le_const⟩

theorem isUnconditionalSchauderFrame_iff_exists_with [CompleteSpace E] :
    IsUnconditionalSchauderFrame 𝕜 a₀ b₀ ↔ ∃ C : ℝ, IsUnconditionalSchauderFrameWith 𝕜 a₀ b₀ C :=
  ⟨fun hf ↦ ⟨unconditionalFrameConst 𝕜 a₀ b₀, hf.isUnconditionalSchauderFrameWith⟩,
   fun ⟨_, h⟩ ↦ h.isUnconditionalSchauderFrame⟩

end UnconditionalFrameWith

/-! ### Uniform sign, bounded-coefficient, and Besselian estimates -/

section UniformBounds

variable {𝕜 ι E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {a : ι → E} {bDual : ι → StrongDual 𝕜 E} {C : ℝ}

theorem norm_schauderFrameFinsetMul_ofReal_apply_le
    (hC : ∀ F : Finset ι, ‖schauderFrameFinsetSum 𝕜 a bDual F‖ ≤ C)
    (F : Finset ι) {r : ι → ℝ} {t : ℝ} (ht : 0 ≤ t) (hr : ∀ k ∈ F, |r k| ≤ t) (x : E) :
    ‖schauderFrameFinsetMul 𝕜 a bDual F (fun k ↦ (r k : 𝕜)) x‖ ≤ 2 * t * C * ‖x‖ := by
  rw [schauderFrameFinsetMul_apply, mul_assoc (2 * t) C ‖x‖]
  refine TauCeti.norm_sum_ofReal_smul_le_two_mul (fun u _ ↦ ?_) ht hr
  simpa only [schauderFrameFinsetSum_apply] using
    (schauderFrameFinsetSum 𝕜 a bDual u).le_of_opNorm_le (hC u) x

theorem opNorm_schauderFrameFinsetMul_ofReal_le
    (hC : ∀ F : Finset ι, ‖schauderFrameFinsetSum 𝕜 a bDual F‖ ≤ C)
    (F : Finset ι) {r : ι → ℝ} {t : ℝ} (ht : 0 ≤ t) (hr : ∀ k ∈ F, |r k| ≤ t) :
    ‖schauderFrameFinsetMul 𝕜 a bDual F (fun k ↦ (r k : 𝕜))‖ ≤ 2 * t * C :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg two_pos.le ht) (by simpa [schauderFrameFinsetSum_empty] using hC ∅))
    (norm_schauderFrameFinsetMul_ofReal_apply_le hC F ht hr)

theorem opNorm_schauderFrameFinsetMul_units_le
    (hC : ∀ F : Finset ι, ‖schauderFrameFinsetSum 𝕜 a bDual F‖ ≤ C)
    (F : Finset ι) (ε : ι → ℤˣ) :
    ‖schauderFrameFinsetMul 𝕜 a bDual F (fun k ↦ ((ε k : ℤ) : 𝕜))‖ ≤ 2 * C := by
  simpa [mul_one, RCLike.ofReal_intCast] using
    opNorm_schauderFrameFinsetMul_ofReal_le hC F zero_le_one (r := fun k ↦ (ε k : ℝ))
      fun k _ ↦ by rcases Int.units_eq_one_or (ε k) with hk | hk <;> simp [hk]

theorem norm_schauderFrameFinsetMul_apply_le
    (hC : ∀ F : Finset ι, ‖schauderFrameFinsetSum 𝕜 a bDual F‖ ≤ C)
    (F : Finset ι) {c : ι → 𝕜} {t : ℝ} (ht : 0 ≤ t) (hc : ∀ k ∈ F, ‖c k‖ ≤ t) (x : E) :
    ‖schauderFrameFinsetMul 𝕜 a bDual F c x‖ ≤ 4 * t * C * ‖x‖ := by
  rw [schauderFrameFinsetMul_apply, mul_assoc (4 * t) C ‖x‖]
  refine TauCeti.norm_sum_smul_le_four_mul (fun u _ ↦ ?_) ht hc
  simpa only [schauderFrameFinsetSum_apply] using
    (schauderFrameFinsetSum 𝕜 a bDual u).le_of_opNorm_le (hC u) x

theorem opNorm_schauderFrameFinsetMul_le
    (hC : ∀ F : Finset ι, ‖schauderFrameFinsetSum 𝕜 a bDual F‖ ≤ C)
    (F : Finset ι) {c : ι → 𝕜} {t : ℝ} (ht : 0 ≤ t) (hc : ∀ k ∈ F, ‖c k‖ ≤ t) :
    ‖schauderFrameFinsetMul 𝕜 a bDual F c‖ ≤ 4 * t * C :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (by positivity) ht)
      (by simpa [schauderFrameFinsetSum_empty] using hC ∅))
    (norm_schauderFrameFinsetMul_apply_le hC F ht hc)

section NatBounds

variable {a₀ : ℕ → E} {b₀ : ℕ → StrongDual 𝕜 E}

theorem isBesselianPairWith_of_forall_opNorm_finsetSum_le
    (hC : ∀ F : Finset ℕ, ‖schauderFrameFinsetSum 𝕜 a₀ b₀ F‖ ≤ C) :
    IsBesselianPairWith 𝕜 a₀ b₀ (4 * C) := by
  have hC0 : 0 ≤ C := by simpa [schauderFrameFinsetSum_empty] using hC ∅
  rw [isBesselianPairWith_iff_norm_apply_smul]; intro x yDual
  have hfin (F : Finset ℕ) : ∑ k ∈ F, ‖yDual (b₀ k x • a₀ k)‖ ≤ (4 * C) * ‖x‖ * ‖yDual‖ := by
    choose u hu_norm hu_mul using fun k : ℕ ↦ RCLike.exists_norm_eq_mul_self (b₀ k x * yDual (a₀ k))
    have hsum_eq : ((∑ k ∈ F, ‖yDual (b₀ k x • a₀ k)‖ : ℝ) : 𝕜) =
        yDual (schauderFrameFinsetMul 𝕜 a₀ b₀ F u x) := by
      have hcast : ((∑ k ∈ F, ‖yDual (b₀ k x • a₀ k)‖ : ℝ) : 𝕜) =
          ∑ k ∈ F, ((‖yDual (b₀ k x • a₀ k)‖ : ℝ) : 𝕜) := by push_cast; rfl
      rw [hcast]; simp only [schauderFrameFinsetMul_apply, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hu_mul k]
    have hnorm_sum : ∑ k ∈ F, ‖yDual (b₀ k x • a₀ k)‖ =
        ‖yDual (schauderFrameFinsetMul 𝕜 a₀ b₀ F u x)‖ := by
      rw [← hsum_eq, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    calc ∑ k ∈ F, ‖yDual (b₀ k x • a₀ k)‖
        = ‖yDual (schauderFrameFinsetMul 𝕜 a₀ b₀ F u x)‖ := hnorm_sum
      _ ≤ ‖yDual‖ * ‖schauderFrameFinsetMul 𝕜 a₀ b₀ F u x‖ := yDual.le_opNorm _
      _ ≤ ‖yDual‖ * (4 * 1 * C * ‖x‖) := by
          gcongr
          exact norm_schauderFrameFinsetMul_apply_le hC F zero_le_one (fun k _ ↦ (hu_norm k).le) x
      _ = (4 * C) * ‖x‖ * ‖yDual‖ := by ring
  have hsum := summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

theorem IsUnconditionalSchauderFrameWith.isBesselianPairWith
    (h : IsUnconditionalSchauderFrameWith 𝕜 a₀ b₀ C) : IsBesselianPairWith 𝕜 a₀ b₀ (4 * C) :=
  isBesselianPairWith_of_forall_opNorm_finsetSum_le h.opNorm_finsetSum_le

theorem opNorm_finsetSum_le_of_forall_range_units_le
    (hsign : ∀ (n : ℕ) (ε : ℕ → ℤˣ),
      ‖schauderFrameFinsetMul 𝕜 a₀ b₀ (Finset.range n) (fun k ↦ ((ε k : ℤ) : 𝕜))‖ ≤ C)
    (F : Finset ℕ) : ‖schauderFrameFinsetSum 𝕜 a₀ b₀ F‖ ≤ C := by
  classical
  let n : ℕ := F.sup id + 1
  have hFn : F ⊆ Finset.range n := fun k hk ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  let ε : ℕ → ℤˣ := fun k ↦ if k ∈ F then 1 else -1
  have hsplit : (2 : 𝕜) • schauderFrameFinsetSum 𝕜 a₀ b₀ F =
      schauderFrameFinsetMul 𝕜 a₀ b₀ (Finset.range n) (fun _ ↦ ((1 : ℤ) : 𝕜)) +
        schauderFrameFinsetMul 𝕜 a₀ b₀ (Finset.range n) (fun k ↦ ((ε k : ℤ) : 𝕜)) := by
    ext x; simp only [smul_apply, add_apply, schauderFrameFinsetSum_apply,
      schauderFrameFinsetMul_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
    have hsum : ∑ k ∈ Finset.range n,
        (((1 : ℤ) : 𝕜) • b₀ k x • a₀ k + ((ε k : ℤ) : 𝕜) • b₀ k x • a₀ k) =
        ∑ k ∈ Finset.range n, (if k ∈ F then (2 : 𝕜) • b₀ k x • a₀ k else 0) :=
      Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k ∈ F <;> simp [ε, hk, two_smul]
    rw [hsum, ← Finset.sum_filter]
    exact Finset.sum_congr (Finset.ext fun k ↦
      ⟨fun h ↦ Finset.mem_filter.2 ⟨hFn h, h⟩, fun h ↦ (Finset.mem_filter.1 h).2⟩) fun _ _ ↦ rfl
  have h2 : 2 * ‖schauderFrameFinsetSum 𝕜 a₀ b₀ F‖ ≤ C + C := by
    rw [← RCLike.norm_two (K := 𝕜), ← norm_smul (2 : 𝕜), hsplit]
    exact (norm_add_le _ _).trans (add_le_add (hsign n 1) (hsign n ε))
  linarith

theorem opNorm_schauderFrameFinsetMul_le_of_isBesselianPairWith {A : ℝ}
    (hB : IsBesselianPairWith 𝕜 a₀ b₀ A) (hA : 0 ≤ A) (F : Finset ℕ) {c : ℕ → 𝕜}
    (hc : ∀ k ∈ F, ‖c k‖ ≤ 1) : ‖schauderFrameFinsetMul 𝕜 a₀ b₀ F c‖ ≤ A := by
  refine ContinuousLinearMap.opNorm_le_bound _ hA fun x ↦
    norm_le_dual_bound 𝕜 _ (mul_nonneg hA (norm_nonneg x)) fun yDual ↦ ?_
  have hbound : ‖yDual (schauderFrameFinsetMul 𝕜 a₀ b₀ F c x)‖ ≤ (A * ‖x‖) * ‖yDual‖ := by
    rw [schauderFrameFinsetMul_apply, map_sum]
    calc ‖∑ k ∈ F, yDual (c k • b₀ k x • a₀ k)‖
        ≤ ∑ k ∈ F, ‖yDual (c k • b₀ k x • a₀ k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ F, ‖b₀ k x‖ * ‖yDual (a₀ k)‖ := Finset.sum_le_sum fun k hk ↦ by
          rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul]
          exact (mul_le_mul_of_nonneg_right (hc k hk)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (one_mul _)
      _ ≤ ∑' n, ‖b₀ n x‖ * ‖yDual (a₀ n)‖ :=
          (hB.summable x yDual).sum_le_tsum F fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      _ ≤ A * ‖x‖ * ‖yDual‖ := hB.tsum_le x yDual
  simpa only [mul_comm ‖yDual‖] using hbound

/-- **Uniform-boundedness TFAE for pairs `(a₀, b₀)`** (no completeness assumption). -/
theorem isBesselianPair_tfae :
    List.TFAE
      [ IsBesselianPair 𝕜 a₀ b₀,
        BddAbove (Set.range fun F : Finset ℕ ↦ ‖schauderFrameFinsetSum 𝕜 a₀ b₀ F‖),
        ∃ C : ℝ, ∀ (n : ℕ) (ε : ℕ → ℤˣ),
          ‖schauderFrameFinsetMul 𝕜 a₀ b₀ (Finset.range n) (fun k ↦ ((ε k : ℤ) : 𝕜))‖ ≤ C,
        ∃ C : ℝ, ∀ (F : Finset ℕ) (ε : ℕ → ℤˣ),
          ‖schauderFrameFinsetMul 𝕜 a₀ b₀ F (fun k ↦ ((ε k : ℤ) : 𝕜))‖ ≤ C,
        ∃ C : ℝ, ∀ (F : Finset ℕ) (c : ℕ → 𝕜), (∀ k ∈ F, ‖c k‖ ≤ 1) →
          ‖schauderFrameFinsetMul 𝕜 a₀ b₀ F c‖ ≤ C ] := by
  tfae_have 1 → 5 := fun hB ↦ let ⟨A, hA, hBw⟩ := isBesselianPair_def.1 hB
    ⟨A, fun F _ hc ↦ opNorm_schauderFrameFinsetMul_le_of_isBesselianPairWith hBw hA.le F hc⟩
  tfae_have 5 → 2 := fun ⟨C, hC⟩ ↦ ⟨C, Set.forall_mem_range.2 fun F ↦ by
    simpa [schauderFrameFinsetMul_one] using hC F 1 fun _ _ ↦ by simp⟩
  tfae_have 2 → 4 := fun ⟨C, hC⟩ ↦ ⟨2 * C, fun F ε ↦
    opNorm_schauderFrameFinsetMul_units_le (fun G ↦ hC (Set.mem_range_self G)) F ε⟩
  tfae_have 4 → 3 := fun ⟨C, hC⟩ ↦ ⟨C, fun n ε ↦ hC (Finset.range n) ε⟩
  tfae_have 3 → 2 := fun ⟨C, hC⟩ ↦
    ⟨C, Set.forall_mem_range.2 fun F ↦ opNorm_finsetSum_le_of_forall_range_units_le hC F⟩
  tfae_have 2 → 1 := fun ⟨C, hC⟩ ↦
    (isBesselianPairWith_of_forall_opNorm_finsetSum_le
      fun F ↦ hC (Set.mem_range_self F)).isBesselianPair
  tfae_finish

theorem isBesselianPair_iff_bddAbove_opNorm_finsetSum :
    IsBesselianPair 𝕜 a₀ b₀ ↔
      BddAbove (Set.range fun F : Finset ℕ ↦ ‖schauderFrameFinsetSum 𝕜 a₀ b₀ F‖) :=
  (isBesselianPair_tfae (𝕜 := 𝕜) (a₀ := a₀) (b₀ := b₀)).out 1 2

theorem isBesselianPair_iff_exists_opNorm_range_units_le :
    IsBesselianPair 𝕜 a₀ b₀ ↔
      ∃ C : ℝ, ∀ (n : ℕ) (ε : ℕ → ℤˣ),
        ‖schauderFrameFinsetMul 𝕜 a₀ b₀ (Finset.range n) (fun k ↦ ((ε k : ℤ) : 𝕜))‖ ≤ C :=
  (isBesselianPair_tfae (𝕜 := 𝕜) (a₀ := a₀) (b₀ := b₀)).out 1 3

theorem IsUnconditionalSchauderFrame.isBesselianPairWith [CompleteSpace E]
    (hf : IsUnconditionalSchauderFrame 𝕜 a₀ b₀) :
    IsBesselianPairWith 𝕜 a₀ b₀ (4 * unconditionalFrameConst 𝕜 a₀ b₀) :=
  hf.isUnconditionalSchauderFrameWith.isBesselianPairWith

private lemma isBesselianSchauderFrame_of_isUnconditionalSchauderFrame [CompleteSpace E]
    (hf : IsUnconditionalSchauderFrame 𝕜 a₀ b₀) : IsBesselianSchauderFrame 𝕜 a₀ b₀ :=
  isBesselianSchauderFrame_iff.2 ⟨hf.isSchauderFrame, hf.isBesselianPairWith.isBesselianPair⟩

end NatBounds

end UniformBounds

/-! ### Bounded `ℓ^∞`-multiplier operators and unconditional frame equivalences -/

private theorem summable_iff_forall_units_tendsto (𝕜 : Type*) [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {u : ℕ → E} :
    Summable u ↔
      ∀ ε : ℕ → ℤˣ, ∃ s : E, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ε k • u k) atTop (𝓝 s) := by
  classical
  constructor
  · intro hu ε
    have hsum : Summable (fun n ↦ ε n • u n) := by
      refine summable_iff_vanishing_norm.2 fun δ hδ ↦ ?_
      obtain ⟨F₀, hF₀⟩ := summable_iff_vanishing_norm.1 hu (δ / 2) (half_pos hδ)
      refine ⟨F₀, fun B hB ↦ ?_⟩
      let Bpos := B.filter fun k ↦ ε k = 1; let Bneg := B.filter fun k ↦ ε k = -1
      have hsplit : ∑ k ∈ B, ε k • u k = ∑ k ∈ Bpos, u k - ∑ k ∈ Bneg, u k := by
        rw [← Finset.sum_filter_add_sum_filter_not B (fun k ↦ ε k = 1)]
        have h1 : ∑ k ∈ Bpos, ε k • u k = ∑ k ∈ Bpos, u k :=
          Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_filter.1 hk).2]
        have hf : B.filter (fun k ↦ ε k ≠ 1) = Bneg := by
          ext k; simp only [Finset.mem_filter, Bneg, and_congr_right_iff]
          intro _; rcases Int.units_eq_one_or (ε k) with h | h <;> simp [h]
        have h2 : ∑ k ∈ B.filter (fun k ↦ ε k ≠ 1), ε k • u k = -∑ k ∈ Bneg, u k := by
          rw [hf, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_filter.1 hk).2]
        rw [h1, h2, sub_eq_add_neg]
      rw [hsplit]
      exact (norm_sub_le _ _).trans_lt <| (add_lt_add
        (hF₀ Bpos (hB.mono_left (Finset.filter_subset _ _)))
        (hF₀ Bneg (hB.mono_left (Finset.filter_subset _ _)))).trans_eq (add_halves δ)
    exact ⟨∑' n, ε n • u n, hsum.hasSum.tendsto_sum_nat⟩
  · intro hsign
    refine IsSubseriesWeaklyConvergent.summable (𝕜 := 𝕜)
      (isSubseriesWeaklyConvergent_def.2 fun A ↦ ?_)
    obtain ⟨s₁, hs₁⟩ := hsign 1; let εA : ℕ → ℤˣ := fun k ↦ if k ∈ A then 1 else -1
    obtain ⟨s₂, hs₂⟩ := hsign εA; refine ⟨(2 : 𝕜)⁻¹ • (s₁ + s₂), fun f ↦ ?_⟩
    have hlim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, A.indicator u k)
        atTop (𝓝 ((2 : 𝕜)⁻¹ • (s₁ + s₂))) := by
      have heq : (fun N ↦ ∑ k ∈ Finset.range N, A.indicator u k) =
          fun N ↦ (2 : 𝕜)⁻¹ • ((∑ k ∈ Finset.range N, (1 : ℕ → ℤˣ) k • u k) +
            ∑ k ∈ Finset.range N, εA k • u k) := by
        ext N; rw [← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k ∈ A
        · rw [Set.indicator_of_mem hk]; simp only [εA, hk, ↓reduceIte, Pi.one_apply, one_smul]
          rw [← two_smul 𝕜 (u k), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
        · simp [εA, hk]
      rw [heq]; exact (hs₁.add hs₂).const_smul (2 : 𝕜)⁻¹
    refine ((f.continuous.tendsto _).comp hlim).congr fun N ↦ ?_
    change f (∑ k ∈ Finset.range N, A.indicator u k) = _; rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k ∈ A <;> simp [hk]

section Multiplier

variable {𝕜 ι E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {a : ι → E} {bDual : ι → StrongDual 𝕜 E}

theorem IsUnconditionalSchauderFrameFamily.summable_smul
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) (c : ℓ^∞(ι, 𝕜)) (x : E) :
    Summable fun i ↦ c i • bDual i x • a i := by
  classical
  refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
  obtain ⟨F₀, hF₀⟩ := summable_iff_vanishing_norm.1 (hf.summable x) _
    (by positivity : 0 < ε / (4 * (‖c‖ + 1)))
  refine ⟨F₀, fun B hB ↦ ?_⟩
  calc ‖∑ i ∈ B, c i • bDual i x • a i‖
      ≤ 4 * ‖c‖ * (ε / (4 * (‖c‖ + 1))) :=
        TauCeti.norm_sum_smul_le_four_mul (fun u hu ↦ (hF₀ u (hB.mono_left hu)).le)
          (norm_nonneg c) fun i _ ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero c i
    _ = ε * (‖c‖ / (‖c‖ + 1)) := by field_simp
    _ < ε * 1 := by gcongr; exact (div_lt_one (by positivity)).2 (lt_add_one _)
    _ = ε := mul_one ε

theorem IsUnconditionalSchauderFrameFamily.summable_ofReal_smul
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) {r : ι → ℝ} {t : ℝ}
    (hr : ∀ i, |r i| ≤ t) (x : E) : Summable fun i ↦ (r i : 𝕜) • bDual i x • a i :=
  hf.summable_smul ⟨fun i ↦ (r i : 𝕜), memℓp_infty ⟨max t 0, Set.forall_mem_range.2 fun i ↦
    le_trans (by simpa [RCLike.norm_ofReal] using hr i) (le_max_left t 0)⟩⟩ x

private theorem norm_tsum_smul_family_le (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual)
    (c : ℓ^∞(ι, 𝕜)) (x : E) :
    ‖∑' i, c i • bDual i x • a i‖ ≤ 4 * unconditionalFrameConst 𝕜 a bDual * ‖c‖ * ‖x‖ := by
  refine le_of_tendsto' (hf.summable_smul c x).hasSum.norm fun F ↦ ?_
  rw [← schauderFrameFinsetMul_apply]
  exact (norm_schauderFrameFinsetMul_apply_le hf.opNorm_finsetSum_le_const F (norm_nonneg c)
    (fun i _ ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero c i) x).trans_eq (by ring)

/-- The continuous bilinear `ℓ^∞(ι, 𝕜)`-multiplier operator associated to an unconditional
Schauder frame family on a Banach space: `(c, x) ↦ ∑' i, c i • bDual i x • a i`. -/
noncomputable def unconditionalFrameMultiplier
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) : ℓ^∞(ι, 𝕜) →L[𝕜] E →L[𝕜] E :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun c x ↦ ∑' i, c i • bDual i x • a i)
      (fun c c' x ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (hf.summable_smul c x).tsum_add (hf.summable_smul c' x))
      (fun t c x ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
        exact (hf.summable_smul c x).tsum_const_smul t)
      (fun c x y ↦ by
        simp only [map_add, add_smul, smul_add]
        exact (hf.summable_smul c x).tsum_add (hf.summable_smul c y))
      (fun t c x ↦ by
        simp only [map_smul, smul_eq_mul, mul_smul, smul_comm (c _) t]
        exact (hf.summable_smul c x).tsum_const_smul t))
    (4 * unconditionalFrameConst 𝕜 a bDual) (norm_tsum_smul_family_le hf)

lemma unconditionalFrameMultiplier_def (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual)
    (c : ℓ^∞(ι, 𝕜)) (x : E) :
    unconditionalFrameMultiplier hf c x = ∑' i, c i • bDual i x • a i := by rfl

@[simp, grind =] lemma unconditionalFrameMultiplier_apply
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) (c : ℓ^∞(ι, 𝕜)) (x : E) :
    unconditionalFrameMultiplier hf c x = ∑' i, c i • bDual i x • a i := by rfl

theorem hasSum_unconditionalFrameMultiplier (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual)
    (c : ℓ^∞(ι, 𝕜)) (x : E) :
    HasSum (fun i ↦ c i • bDual i x • a i) (unconditionalFrameMultiplier hf c x) :=
  (hf.summable_smul c x).hasSum

theorem norm_unconditionalFrameMultiplier_apply_le
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) (c : ℓ^∞(ι, 𝕜)) :
    ‖unconditionalFrameMultiplier hf c‖ ≤ 4 * unconditionalFrameConst 𝕜 a bDual * ‖c‖ :=
  (unconditionalFrameMultiplier hf c).opNorm_le_bound
    (mul_nonneg (mul_nonneg (by positivity) (unconditionalFrameConst_nonneg a bDual))
      (norm_nonneg c)) (norm_tsum_smul_family_le hf c)

@[simp] theorem unconditionalFrameMultiplier_one
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) :
    unconditionalFrameMultiplier hf 1 = ContinuousLinearMap.id 𝕜 E := by
  ext x; simpa [lp.infty_coeFn_one] using (hf.hasSum x).tsum_eq

theorem norm_tsum_ofReal_smul_le (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual)
    {r : ι → ℝ} {t : ℝ} (ht : 0 ≤ t) (hr : ∀ i, |r i| ≤ t) (x : E) :
    ‖∑' i, (r i : 𝕜) • bDual i x • a i‖ ≤ 2 * t * unconditionalFrameConst 𝕜 a bDual * ‖x‖ := by
  refine le_of_tendsto' (hf.summable_ofReal_smul hr x).hasSum.norm fun F ↦ ?_
  simpa only [schauderFrameFinsetMul_apply] using
    norm_schauderFrameFinsetMul_ofReal_apply_le hf.opNorm_finsetSum_le_const F ht (fun k _ ↦ hr k) x

theorem norm_tsum_units_smul_le (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual)
    (ε : ι → ℤˣ) (x : E) :
    ‖∑' i, ε i • bDual i x • a i‖ ≤ 2 * unconditionalFrameConst 𝕜 a bDual * ‖x‖ := by
  have h := norm_tsum_ofReal_smul_le hf zero_le_one (r := fun i ↦ (ε i : ℝ))
    (fun i ↦ by rcases Int.units_eq_one_or (ε i) with hi | hi <;> simp [hi]) x
  simpa [mul_one, RCLike.ofReal_intCast, Units.smul_def, Int.cast_smul_eq_zsmul] using h

omit [CompleteSpace E] in
theorem IsUnconditionalSchauderFrame.diag_smul {a₀ : ℕ → E} {b₀ : ℕ → StrongDual 𝕜 E}
    (hf : IsUnconditionalSchauderFrame 𝕜 a₀ b₀) {c : ℕ → 𝕜} (hc : ∀ n, c n ≠ 0) :
    IsUnconditionalSchauderFrame 𝕜 (fun n ↦ c n • a₀ n) (fun n ↦ (c n)⁻¹ • b₀ n) := by
  rw [isUnconditionalSchauderFrame_iff]; intro x
  have hterm : (fun n ↦ ((c n)⁻¹ • b₀ n) x • (c n • a₀ n)) = fun n ↦ b₀ n x • a₀ n := by
    ext n; simp only [smul_apply, smul_eq_mul, smul_smul]
    rw [mul_right_comm, inv_mul_cancel₀ (hc n), one_mul]
  rw [hterm]; exact hf.hasSum x

theorem IsUnconditionalSchauderFrameFamily.isUnit_multiplier_of_norm_sub_one_lt
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) {c : ℓ^∞(ι, 𝕜)}
    (hc : 4 * unconditionalFrameConst 𝕜 a bDual * ‖c - 1‖ < 1) :
    IsUnit (unconditionalFrameMultiplier hf c) := by
  have hsub : ‖1 - unconditionalFrameMultiplier hf c‖ < 1 := by
    have h1 : (1 : E →L[𝕜] E) - unconditionalFrameMultiplier hf c =
        unconditionalFrameMultiplier hf (1 - c) := by ext x; simp
    rw [h1]
    exact (norm_unconditionalFrameMultiplier_apply_le hf (1 - c)).trans_lt (by rwa [norm_sub_rev])
  simpa using (Units.oneSub (1 - unconditionalFrameMultiplier hf c) hsub).isUnit

section NatTFAE

variable {a₀ : ℕ → E} {b₀ : ℕ → StrongDual 𝕜 E}

/-- **Banach unconditional-frame TFAE** characterizing when a Schauder frame is unconditional. -/
theorem isUnconditionalSchauderFrame_tfae_of_isSchauderFrame (hf : IsSchauderFrame 𝕜 a₀ b₀) :
    List.TFAE
      [ IsUnconditionalSchauderFrame 𝕜 a₀ b₀,
        ∀ (c : ℓ^∞(ℕ, 𝕜)) (x : E), Summable fun n ↦ c n • b₀ n x • a₀ n,
        ∃ M : ℓ^∞(ℕ, 𝕜) →L[𝕜] E →L[𝕜] E,
          ∀ (c : ℓ^∞(ℕ, 𝕜)) (x : E), HasSum (fun n ↦ c n • b₀ n x • a₀ n) (M c x),
        ∀ (ε : ℕ → ℤˣ) (x : E), ∃ s : E,
          Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ε k • b₀ k x • a₀ k) atTop (𝓝 s),
        ∀ x : E, IsSubseriesWeaklyConvergent 𝕜 (fun n ↦ b₀ n x • a₀ n) ] := by
  have hlim (x : E) : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, b₀ k x • a₀ k) atTop (𝓝 x) := by
    simpa only [schauderFramePartialSum_apply] using hf.tendsto_partialSum x
  have mkHas (x : E) (hs : Summable fun n ↦ b₀ n x • a₀ n) :
      HasSum (fun n ↦ b₀ n x • a₀ n) x :=
    Eq.subst (motive := fun y ↦ HasSum (fun n ↦ b₀ n x • a₀ n) y)
      (tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (hlim x)) hs.hasSum
  tfae_have 1 → 3 := fun hu ↦
    ⟨unconditionalFrameMultiplier hu.toFamily, hasSum_unconditionalFrameMultiplier hu.toFamily⟩
  tfae_have 3 → 2 := fun ⟨M, hM⟩ c x ↦ ⟨M c x, hM c x⟩
  tfae_have 2 → 1 := fun hsum ↦ isUnconditionalSchauderFrame_iff.2 fun x ↦
    mkHas x (by simpa [lp.infty_coeFn_one] using hsum 1 x)
  tfae_have 1 → 4 := fun hu ε x ↦ (summable_iff_forall_units_tendsto 𝕜).1 (hu.summable x) ε
  tfae_have 4 → 1 := fun hsign ↦ isUnconditionalSchauderFrame_iff.2 fun x ↦
    mkHas x ((summable_iff_forall_units_tendsto 𝕜).2 fun ε ↦ hsign ε x)
  tfae_have 1 → 5 := fun hu x ↦ isSubseriesWeaklyConvergent_def.2 fun A ↦ by
    classical
    have hA : Summable (A.indicator fun n ↦ b₀ n x • a₀ n) := (hu.summable x).indicator A
    refine ⟨∑' n, A.indicator (fun n ↦ b₀ n x • a₀ n) n, fun f ↦
      ((f.continuous.tendsto _).comp hA.hasSum.tendsto_sum_nat).congr fun N ↦ ?_⟩
    change f (∑ n ∈ Finset.range N, A.indicator (fun n ↦ b₀ n x • a₀ n) n) = _; rw [map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by by_cases hn : n ∈ A <;> simp [hn]
  tfae_have 5 → 1 := fun hsub ↦ isUnconditionalSchauderFrame_iff.2 fun x ↦ mkHas x (hsub x).summable
  tfae_finish

theorem isUnconditionalSchauderFrame_iff_exists_multiplier (hf : IsSchauderFrame 𝕜 a₀ b₀) :
    IsUnconditionalSchauderFrame 𝕜 a₀ b₀ ↔
      ∃ M : ℓ^∞(ℕ, 𝕜) →L[𝕜] E →L[𝕜] E,
        ∀ (c : ℓ^∞(ℕ, 𝕜)) (x : E), HasSum (fun n ↦ c n • b₀ n x • a₀ n) (M c x) :=
  (isUnconditionalSchauderFrame_tfae_of_isSchauderFrame hf).out 1 3

theorem isUnconditionalSchauderFrame_iff_forall_units_tendsto (hf : IsSchauderFrame 𝕜 a₀ b₀) :
    IsUnconditionalSchauderFrame 𝕜 a₀ b₀ ↔
      ∀ (ε : ℕ → ℤˣ) (x : E), ∃ s : E,
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ε k • b₀ k x • a₀ k) atTop (𝓝 s) :=
  (isUnconditionalSchauderFrame_tfae_of_isSchauderFrame hf).out 1 4

/-- **Weakly sequentially complete unconditional/Besselian TFAE** for Schauder frames. -/
theorem isUnconditionalSchauderFrame_tfae_of_isWeaklySeqComplete
    (hwsc : IsWeaklySeqComplete 𝕜 E) (hf : IsSchauderFrame 𝕜 a₀ b₀) :
    List.TFAE
      [ IsUnconditionalSchauderFrame 𝕜 a₀ b₀,
        IsBesselianSchauderFrame 𝕜 a₀ b₀,
        IsBesselianPair 𝕜 a₀ b₀,
        BddAbove (Set.range fun F : Finset ℕ ↦ ‖schauderFrameFinsetSum 𝕜 a₀ b₀ F‖),
        ∃ C : ℝ, ∀ (n : ℕ) (ε : ℕ → ℤˣ),
          ‖schauderFrameFinsetMul 𝕜 a₀ b₀ (Finset.range n) (fun k ↦ ((ε k : ℤ) : 𝕜))‖ ≤ C,
        ∃ M : ℓ^∞(ℕ, 𝕜) →L[𝕜] E →L[𝕜] E,
          ∀ (c : ℓ^∞(ℕ, 𝕜)) (x : E), HasSum (fun n ↦ c n • b₀ n x • a₀ n) (M c x) ] := by
  tfae_have 1 → 2 := fun hu ↦ isBesselianSchauderFrame_of_isUnconditionalSchauderFrame hu
  tfae_have 2 → 3 := fun hbf ↦ hbf.isBesselianPair
  tfae_have 3 → 2 := fun hbp ↦ isBesselianSchauderFrame_iff.2 ⟨hf, hbp⟩
  tfae_have 2 → 1 := fun hbf ↦ hbf.isUnconditionalSchauderFrame_of_isWeaklySeqComplete hwsc
  tfae_have 3 ↔ 4 := isBesselianPair_iff_bddAbove_opNorm_finsetSum
  tfae_have 3 ↔ 5 := isBesselianPair_iff_exists_opNorm_range_units_le
  tfae_have 1 ↔ 6 := isUnconditionalSchauderFrame_iff_exists_multiplier hf
  tfae_finish

theorem isUnconditionalSchauderFrame_iff_isBesselianSchauderFrame_of_isWeaklySeqComplete
    (hwsc : IsWeaklySeqComplete 𝕜 E) :
    IsUnconditionalSchauderFrame 𝕜 a₀ b₀ ↔ IsBesselianSchauderFrame 𝕜 a₀ b₀ :=
  ⟨fun hu ↦ isBesselianSchauderFrame_of_isUnconditionalSchauderFrame hu,
   fun hbf ↦ hbf.isUnconditionalSchauderFrame_of_isWeaklySeqComplete hwsc⟩

end NatTFAE

end Multiplier

/-! ### Reflexive dual role-swapping with exact constant preservation -/

section ReflexiveDuality

variable {𝕜 ι E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {a : ι → E} {bDual : ι → StrongDual 𝕜 E}

theorem opNorm_schauderFrameFinsetMul_dual (F : Finset ι) (c : ι → 𝕜) :
    ‖schauderFrameFinsetMul 𝕜 bDual (fun i ↦ inclusionInDoubleDual 𝕜 E (a i)) F c‖ =
      ‖schauderFrameFinsetMul 𝕜 a bDual F c‖ := by
  let S : E →L[𝕜] E := schauderFrameFinsetMul 𝕜 a bDual F c
  let S' : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E :=
    schauderFrameFinsetMul 𝕜 bDual (fun i ↦ inclusionInDoubleDual 𝕜 E (a i)) F c
  have hpair (yDual : StrongDual 𝕜 E) (x : E) : (S' yDual) x = yDual (S x) := by
    simp only [S', S, schauderFrameFinsetMul_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_sum, map_smul, dual_def]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine le_antisymm ?_ ?_
  · refine S'.opNorm_le_bound (norm_nonneg S) fun yDual ↦
      (S' yDual).opNorm_le_bound (mul_nonneg (norm_nonneg S) (norm_nonneg yDual)) fun x ↦ ?_
    rw [hpair]
    exact (yDual.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (S.le_opNorm x) (norm_nonneg yDual)).trans_eq (by ring))
  · refine S.opNorm_le_bound (norm_nonneg S') fun x ↦
      norm_le_dual_bound 𝕜 (S x) (mul_nonneg (norm_nonneg S') (norm_nonneg x)) fun yDual ↦ ?_
    rw [← hpair]
    exact ((S' yDual).le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right (S'.le_opNorm yDual) (norm_nonneg x)).trans_eq (by ring))

theorem opNorm_schauderFrameFinsetSum_dual (F : Finset ι) :
    ‖schauderFrameFinsetSum 𝕜 bDual (fun i ↦ inclusionInDoubleDual 𝕜 E (a i)) F‖ =
      ‖schauderFrameFinsetSum 𝕜 a bDual F‖ := by
  simpa only [schauderFrameFinsetMul_one] using
    opNorm_schauderFrameFinsetMul_dual (a := a) (bDual := bDual) F 1

theorem unconditionalFrameConst_dual :
    unconditionalFrameConst 𝕜 bDual (fun i ↦ inclusionInDoubleDual 𝕜 E (a i)) =
      unconditionalFrameConst 𝕜 a bDual := by
  simp only [unconditionalFrameConst_def, opNorm_schauderFrameFinsetSum_dual]

/-- **Reflexive dual role-swapping**: if `(a, bDual)` is an unconditional Schauder frame family in
a reflexive Banach space `E` over `ℝ` or `ℂ`, then `(bDual, inclusionInDoubleDual 𝕜 E ∘ a)` is an
unconditional Schauder frame family in `StrongDual 𝕜 E` with the exact same
`unconditionalFrameConst`. -/
theorem IsUnconditionalSchauderFrameFamily.dual [CompleteSpace E]
    (hRefl : Function.Surjective (inclusionInDoubleDual 𝕜 E))
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) :
    IsUnconditionalSchauderFrameFamily 𝕜 bDual (fun i ↦ inclusionInDoubleDual 𝕜 E (a i)) := by
  classical
  intro yDual
  let v : ι → StrongDual 𝕜 E := fun i ↦ (inclusionInDoubleDual 𝕜 E (a i)) yDual • bDual i
  have hv_sum : Summable v := by
    by_contra hnot; rw [summable_iff_vanishing_norm] at hnot; push Not at hnot
    obtain ⟨ε, hε, hstep⟩ := hnot
    let acc : ℕ → Finset ι := Nat.rec ∅ fun _ s ↦ s ∪ (hstep s).choose
    let block : ℕ → Finset ι := fun k ↦ (hstep (acc k)).choose
    have hacc_sub : ∀ {j k : ℕ}, j < k → block j ⊆ acc k := fun {j k} hjk ↦ by
      induction k with
      | zero => omega
      | succ k ih => rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with hlt | rfl
                     · exact (ih hlt).trans Finset.subset_union_left
                     · exact Finset.subset_union_right
    have hblock_norm (k : ℕ) : ε ≤ ‖∑ i ∈ block k, v i‖ := (hstep (acc k)).choose_spec.2
    have hblock_disj : Pairwise (Function.onFun Disjoint block) := by
      intro j k hjk; wlog hlt : j < k generalizing j k
      · exact (this (Ne.symm hjk) (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hjk))).symm
      exact ((hstep (acc k)).choose_spec.1.mono_right (hacc_sub hlt)).symm
    let u : ℕ → StrongDual 𝕜 E := fun k ↦ ∑ i ∈ block k, v i
    have hwuc : IsWeaklyUnconditionallyCauchy 𝕜 u := by
      rw [isWeaklyUnconditionallyCauchy_def]; intro Φ; obtain ⟨x, hxΦ⟩ := hRefl Φ
      refine summable_of_sum_le
        (c := ‖yDual‖ * (4 * unconditionalFrameConst 𝕜 a bDual * ‖x‖))
        (fun _ ↦ norm_nonneg _) fun G ↦ ?_
      choose c hc_norm hc_mul using fun k : ℕ ↦ RCLike.exists_norm_eq_mul_self (Φ (u k))
      let θ : ι → 𝕜 := fun i ↦ ∑ k ∈ G, if i ∈ block k then c k else 0
      have hθ (i : ι) : ‖θ i‖ ≤ 1 := by
        by_cases hmem : ∃ k ∈ G, i ∈ block k
        · obtain ⟨k₀, hk₀G, hk₀B⟩ := hmem
          have hsingle : θ i = c k₀ := by
            dsimp [θ]; rw [Finset.sum_eq_single k₀ (fun k _ hkk₀ ↦
              by simp [Finset.disjoint_left.1 (hblock_disj hkk₀).symm hk₀B])
              (fun hk₀ ↦ absurd hk₀G hk₀)]; simp [hk₀B]
          rw [hsingle]; exact (hc_norm k₀).le
        · rw [show θ i = 0 from Finset.sum_eq_zero fun k hk ↦
            by simp [show i ∉ block k from fun hi ↦ hmem ⟨k, hk, hi⟩], norm_zero]; exact zero_le_one
      have hsum_eq : ((∑ k ∈ G, ‖Φ (u k)‖ : ℝ) : 𝕜) =
          yDual (schauderFrameFinsetMul 𝕜 a bDual (G.biUnion block) θ x) := by
        have hu_eval (k : ℕ) : Φ (u k) = yDual (∑ i ∈ block k, bDual i x • a i) := by
          rw [← hxΦ]; simp only [u, v, smul_eq_mul, map_sum, map_smul, dual_def]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        have hcast : ((∑ k ∈ G, ‖Φ (u k)‖ : ℝ) : 𝕜) =
            ∑ k ∈ G, ((‖Φ (u k)‖ : ℝ) : 𝕜) := by push_cast; rfl
        rw [hcast, Finset.sum_congr rfl (fun k _ ↦ by rw [hc_mul k, hu_eval k]),
          schauderFrameFinsetMul_apply, map_sum,
          Finset.sum_biUnion (fun i _ j _ hij ↦ hblock_disj hij)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hθi : θ i = c k := by
          dsimp [θ]; rw [Finset.sum_eq_single k (fun k' _ hk'k ↦
            by simp [Finset.disjoint_left.1 (hblock_disj hk'k.symm) hi])
            (fun hk' ↦ absurd hk hk')]; simp [hi]
        simp only [hθi, map_smul, smul_eq_mul]
      have hnorm_eq : ∑ k ∈ G, ‖Φ (u k)‖ =
          ‖yDual (schauderFrameFinsetMul 𝕜 a bDual (G.biUnion block) θ x)‖ := by
        rw [← hsum_eq, RCLike.norm_ofReal,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      rw [hnorm_eq]
      exact (yDual.le_opNorm _).trans <| (mul_le_mul_of_nonneg_left
        (norm_schauderFrameFinsetMul_apply_le hf.opNorm_finsetSum_le_const (G.biUnion block)
          zero_le_one (fun i _ ↦ hθ i) x) (norm_nonneg _)).trans_eq (by ring)
    have hwsc : IsWeaklySeqComplete 𝕜 (StrongDual 𝕜 E) :=
      isWeaklySeqComplete_of_surjective_inclusionInDoubleDual
        (TauCeti.surjective_inclusionInDoubleDual_strongDual hRefl)
    obtain ⟨k, hk⟩ :=
      ((hwuc.summable_of_isWeaklySeqComplete hwsc).tendsto_atTop_zero.norm.eventually
        (Iio_mem_nhds (by simpa only [norm_zero] using hε))).exists
    exact (hblock_norm k).not_gt hk
  have htsum : ∑' i, v i = yDual := by
    ext x
    have hterm : (fun i ↦ v i x) = fun i ↦ yDual (bDual i x • a i) := by
      ext i; simp only [v, smul_apply, smul_eq_mul, map_smul, dual_def]; ring
    have heq : ∑' i, v i x = yDual x := (hterm ▸ (hf x).mapL yDual).tsum_eq
    rw [← heq]
    exact ((hv_sum.hasSum.mapL (inclusionInDoubleDual 𝕜 E x)).tsum_eq).symm
  exact Eq.subst (motive := fun g ↦ HasSum v g) htsum hv_sum.hasSum

theorem IsUnconditionalSchauderFrameFamily.dual_via_equiv [CompleteSpace E]
    (hRefl : Function.Surjective (inclusionInDoubleDual 𝕜 E))
    (hf : IsUnconditionalSchauderFrameFamily 𝕜 a bDual) (e : StrongDual 𝕜 E ≃L[𝕜] F) :
    IsUnconditionalSchauderFrameFamily 𝕜 (fun i ↦ e (bDual i))
      (fun i ↦ (inclusionInDoubleDual 𝕜 E (a i)).comp e.symm.toContinuousLinearMap) :=
  (hf.dual hRefl).map e

end ReflexiveDuality


end NormedSpace
