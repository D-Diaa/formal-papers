/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BallCovering.BasisConstants
public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Analysis.Normed.Operator.DunfordPettis.Dual

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Weak Sequential Completeness, Generalized `ℒ_p`-Spaces, and Local Unconditional Structure

This file develops Banach-geometric local structure properties and weak-topology permanence results
under standard Lean axioms:

1. **Weak sequential completeness** (`NormedSpace.IsWeaklySequentiallyComplete`): weak-topology
   characterization, retract and closed-subspace heredity, reflexivity and finite-dimensional
   instances, and failure on `C₀(ℕ, 𝕜)`.
2. **Dunford–Pettis permanence** (`TauCeti.HasDunfordPettisProperty`): retract heredity and
   finite-dimensionality of reflexive Dunford–Pettis spaces.
3. **Generalized `ℒ_{p,C}^g`-spaces** (`NormedSpace.IsGeneralizedLpSpaceWith`,
   `NormedSpace.IsGeneralizedLpSpace`): coordinate unconditional bases on finite `PiLp p`, lower
   bound `1 ≤ C` on nontrivial spaces, finite-dimensional instances, and quantitative `c`-retract
   stability (`c * C`).
4. **Local unconditional structure** (`NormedSpace.basisUnconditionalConstant`,
   `NormedSpace.HasLocalUnconditionalStructureWith`, `NormedSpace.lustConstant`,
   `NormedSpace.HasLocalUnconditionalStructure`): domination by unconditional bases and by
   `ℒ_{p,C}^g` constants, exact evaluation `= 1` on `ℓ^p` and `C₀`, and quantitative `c`-retract
   stability (`lustConstant 𝕜 E₁ ≤ ENNReal.ofReal c * lustConstant 𝕜 E`).

## Main declarations

* `NormedSpace.IsWeaklySequentiallyComplete`,
  `NormedSpace.IsWeaklySequentiallyComplete.of_retraction`,
  `NormedSpace.IsWeaklySequentiallyComplete.submodule`,
  `NormedSpace.isWeaklySequentiallyComplete_of_surjective_inclusionInDoubleDual`,
  `ZeroAtInftyContinuousMap.not_isWeaklySequentiallyComplete_nat`.
* `TauCeti.HasDunfordPettisProperty.of_retraction`,
  `TauCeti.HasDunfordPettisProperty.finiteDimensional_of_surjective_inclusionInDoubleDual`.
* `PiLp.unconditionalBasis`, `NormedSpace.IsGeneralizedLpSpaceWith`,
  `NormedSpace.IsGeneralizedLpSpace`, `PiLp.isGeneralizedLpSpaceWith_one`,
  `NormedSpace.isGeneralizedLpSpace_of_finiteDimensional`,
  `NormedSpace.IsGeneralizedLpSpaceWith.of_retraction`.
* `NormedSpace.basisUnconditionalConstant`, `NormedSpace.HasLocalUnconditionalStructureWith`,
  `NormedSpace.lustConstant`, `NormedSpace.HasLocalUnconditionalStructure`,
  `NormedSpace.lustConstant_le_of_unconditionalBasis`,
  `NormedSpace.lustConstant_le_basisUnconditionalConstant`,
  `NormedSpace.IsGeneralizedLpSpaceWith.lustConstant_le`,
  `NormedSpace.lustConstant_le_mul_of_retraction`.
-/

public section

noncomputable section

open Filter Function Metric NormedSpace Set Topology
open scoped ENNReal NNReal lp ZeroAtInfty

private lemma completeSpace_of_linearIsometryEquiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃ₗᵢ[𝕜] F) : CompleteSpace F :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨a, ha⟩ :=
      cauchySeq_tendsto_of_complete (e.symm.lipschitzWith.uniformContinuous.comp_cauchySeq hu)
    exact ⟨e a, ((e.continuous.tendsto a).comp ha).congr fun n ↦ by simp⟩

/-! ### 1. Weak sequential completeness -/

namespace NormedSpace

section WeakSeqCompleteDef

variable (𝕜 E : Type*) [SeminormedCommRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- A seminormed module `E` over `𝕜` is **weakly sequentially complete** if every weakly Cauchy
sequence `x : ℕ → E` (i.e., `n ↦ f (x n)` is Cauchy in `𝕜` for every `f : StrongDual 𝕜 E`)
converges weakly to some `a : E`. -/
def IsWeaklySequentiallyComplete : Prop :=
  ∀ x : ℕ → E, (∀ f : StrongDual 𝕜 E, CauchySeq (fun n ↦ f (x n))) →
    ∃ a : E, ∀ f : StrongDual 𝕜 E, Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f a))

/-- Definitional unfolding of `NormedSpace.IsWeaklySequentiallyComplete`. -/
theorem isWeaklySequentiallyComplete_def :
    IsWeaklySequentiallyComplete 𝕜 E ↔
      ∀ x : ℕ → E, (∀ f : StrongDual 𝕜 E, CauchySeq (fun n ↦ f (x n))) →
        ∃ a : E, ∀ f : StrongDual 𝕜 E, Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f a)) :=
  Iff.rfl

/-- Characterization of weak sequential completeness via convergence in `WeakSpace 𝕜 E`. -/
theorem isWeaklySequentiallyComplete_iff_tendsto_toWeakSpace :
    IsWeaklySequentiallyComplete 𝕜 E ↔
      ∀ x : ℕ → E, (∀ f : StrongDual 𝕜 E, CauchySeq (fun n ↦ f (x n))) →
        ∃ a : E, Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E a)) := by
  simp only [isWeaklySequentiallyComplete_def, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]

end WeakSeqCompleteDef

section WeakSeqCompleteRetract

variable {𝕜 E F : Type*} [SeminormedCommRing 𝕜]
  [SeminormedAddCommGroup E] [Module 𝕜 E]
  [SeminormedAddCommGroup F] [Module 𝕜 F]

/-- Weak sequential completeness passes to continuous linear retracts (`P ∘L I = id`). -/
theorem IsWeaklySequentiallyComplete.of_retraction
    (hE : IsWeaklySequentiallyComplete 𝕜 E) {P : E →L[𝕜] F} {I : F →L[𝕜] E}
    (hPI : P.comp I = ContinuousLinearMap.id 𝕜 F) :
    IsWeaklySequentiallyComplete 𝕜 F := by
  intro y hy
  obtain ⟨a, ha⟩ := hE (fun n ↦ I (y n)) fun g ↦ hy (g.comp I)
  refine ⟨P a, fun f ↦ ?_⟩
  have hIy : ∀ n, P (I (y n)) = y n := fun n ↦ congr($hPI (y n))
  simpa [hIy] using ha (f.comp P)

/-- Continuous linear equivalences preserve weak sequential completeness. -/
theorem _root_.ContinuousLinearEquiv.isWeaklySequentiallyComplete_iff (e : E ≃L[𝕜] F) :
    IsWeaklySequentiallyComplete 𝕜 E ↔ IsWeaklySequentiallyComplete 𝕜 F :=
  ⟨fun h ↦ h.of_retraction (P := (e : E →L[𝕜] F)) (I := (e.symm : F →L[𝕜] E)) (by ext; simp),
   fun h ↦ h.of_retraction (P := (e.symm : F →L[𝕜] E)) (I := (e : E →L[𝕜] F)) (by ext; simp)⟩

end WeakSeqCompleteRetract

section WeakSeqCompleteRCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Over `ℝ` or `ℂ`, weak sequential completeness passes to closed subspaces. -/
theorem IsWeaklySequentiallyComplete.submodule (hE : IsWeaklySequentiallyComplete 𝕜 E)
    (F : Submodule 𝕜 E) [IsClosed (F : Set E)] :
    IsWeaklySequentiallyComplete 𝕜 F := by
  intro y hy
  obtain ⟨a, ha⟩ := hE (fun n ↦ (y n : E)) fun g ↦ hy (g.comp F.subtypeL)
  have haF : a ∈ F := by
    by_contra ha_not
    have hq_ne : F.mkQ a ≠ 0 :=
      fun h0 ↦ ha_not ((Submodule.Quotient.mk_eq_zero F).mp h0)
    obtain ⟨g₀, -, hg₀⟩ := exists_dual_vector'' 𝕜 (F.mkQ a)
    let g : StrongDual 𝕜 E := g₀.comp F.mkQL
    have hg0 : ∀ n, g (y n : E) = 0 := fun n ↦ by
      have hmk : F.mkQ (y n : E) = 0 := (Submodule.Quotient.mk_eq_zero F).mpr (y n).2
      change g₀ (F.mkQ (y n : E)) = 0
      rw [hmk, map_zero]
    have hlim0 : Tendsto (fun n ↦ g (y n : E)) atTop (𝓝 0) := by
      simp [hg0]
    have hga : g a = 0 := tendsto_nhds_unique (ha g) hlim0
    have hga' : g a = (‖F.mkQ a‖ : 𝕜) := hg₀
    rw [hga', RCLike.ofReal_eq_zero, norm_eq_zero] at hga
    exact hq_ne hga
  refine ⟨⟨a, haF⟩, fun f ↦ ?_⟩
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq F f
  have hgy : ∀ n, g (y n : E) = f (y n) := fun n ↦ hg (y n)
  have hga : g a = f ⟨a, haF⟩ := hg ⟨a, haF⟩
  simpa [hgy, hga] using ha g

/-- Every reflexive normed space over `ℝ` or `ℂ` (characterized by surjectivity of
`inclusionInDoubleDual 𝕜 E`) is weakly sequentially complete. -/
theorem isWeaklySequentiallyComplete_of_surjective_inclusionInDoubleDual
    (hsurj : Function.Surjective (inclusionInDoubleDual 𝕜 E)) :
    IsWeaklySequentiallyComplete 𝕜 E := by
  intro x hx
  have hconv : ∀ f : StrongDual 𝕜 E, ∃ z : 𝕜, Tendsto (fun n ↦ f (x n)) atTop (𝓝 z) :=
    fun f ↦ cauchySeq_tendsto_of_complete (hx f)
  choose L hL using hconv
  have hb : Bornology.IsBounded (range x) := by
    rw [TauCeti.NormedSpace.isBounded_iff_forall_dual_isBounded 𝕜]
    intro f
    have hfr : f '' range x = range (fun n ↦ f (x n)) := by ext; simp
    rw [hfr]
    exact Metric.isBounded_range_of_tendsto _ (hL f)
  obtain ⟨C, -, hC⟩ := hb.exists_pos_norm_le
  let Φlin : StrongDual 𝕜 E →ₗ[𝕜] 𝕜 :=
    { toFun := L
      map_add' f g := tendsto_nhds_unique (hL (f + g)) ((hL f).add (hL g))
      map_smul' c f := tendsto_nhds_unique (hL (c • f)) ((hL f).const_smul c) }
  let Φ : StrongDual 𝕜 (StrongDual 𝕜 E) := Φlin.mkContinuous C fun f ↦ by
    refine le_of_tendsto (hL f).norm (Eventually.of_forall fun n ↦ ?_)
    calc ‖f (x n)‖ ≤ ‖f‖ * ‖x n‖ := f.le_opNorm (x n)
      _ ≤ ‖f‖ * C := mul_le_mul_of_nonneg_left (hC _ (mem_range_self n)) (norm_nonneg f)
      _ = C * ‖f‖ := mul_comm _ _
  obtain ⟨a, ha⟩ := hsurj Φ
  refine ⟨a, fun f ↦ ?_⟩
  have hLfa : L f = f a := by
    change Φ f = f a
    rw [← ha]
    rfl
  exact hLfa ▸ hL f

/-- Every finite-dimensional normed space over `ℝ` or `ℂ` is weakly sequentially complete. -/
theorem isWeaklySequentiallyComplete_of_finiteDimensional [FiniteDimensional 𝕜 E] :
    IsWeaklySequentiallyComplete 𝕜 E := by
  let n := Module.finrank 𝕜 E
  let e : E ≃L[𝕜] (Fin n → 𝕜) := (Module.finBasis 𝕜 E).equivFun.toContinuousLinearEquiv
  refine e.symm.isWeaklySequentiallyComplete_iff.mp fun y hy ↦ ?_
  have hcoord : ∀ i : Fin n, ∃ z : 𝕜, Tendsto (fun k ↦ y k i) atTop (𝓝 z) := fun i ↦
    cauchySeq_tendsto_of_complete (hy (ContinuousLinearMap.proj i))
  choose a ha using hcoord
  have hlim : Tendsto y atTop (𝓝 a) := tendsto_pi_nhds.mpr ha
  exact ⟨a, fun f ↦ (f.continuous.tendsto a).comp hlim⟩

end WeakSeqCompleteRCLike

end NormedSpace

namespace ZeroAtInftyContinuousMap

/-- The sequence space `C₀(ℕ, 𝕜)` (`c₀(ℕ)`) over `ℝ` or `ℂ` is **not** weakly sequentially
complete, witnessed by the partial-sum sequence `x_n = ∑_{k < n} e_k`. -/
theorem not_isWeaklySequentiallyComplete_nat (𝕜 : Type*) [RCLike 𝕜] :
    ¬ NormedSpace.IsWeaklySequentiallyComplete 𝕜 C₀(ℕ, 𝕜) := by
  intro hwsc
  let x : ℕ → C₀(ℕ, 𝕜) := fun n ↦ ∑ k ∈ Finset.range n, single k (1 : 𝕜)
  have hwc : ∀ Λ : StrongDual 𝕜 C₀(ℕ, 𝕜), CauchySeq (fun n ↦ Λ (x n)) := fun Λ ↦ by
    have hs : Summable (fun k ↦ Λ (single k (1 : 𝕜))) :=
      (summable_norm_apply_single_one Λ).of_norm
    have hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, Λ (single k (1 : 𝕜))) atTop
        (𝓝 (∑' k, Λ (single k (1 : 𝕜)))) :=
      hs.hasSum.tendsto_sum_nat
    simpa [x, map_sum] using hsum.cauchySeq
  obtain ⟨a, ha⟩ := hwsc x hwc
  have ha_eq : ∀ m : ℕ, a m = 1 := fun m ↦ by
    have hlim : Tendsto (fun n ↦ evalCLM 𝕜 m (x n)) atTop (𝓝 (a m)) := by
      simpa using ha (evalCLM 𝕜 m)
    have hev : (fun _ : ℕ ↦ (1 : 𝕜)) =ᶠ[atTop] fun n ↦ evalCLM 𝕜 m (x n) := by
      filter_upwards [eventually_gt_atTop m] with n hn
      simp [x, Finset.mem_range.mpr hn, Pi.single_apply]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev)
  have h0 : Tendsto a atTop (𝓝 (0 : 𝕜)) := by
    simpa [Nat.cofinite_eq_atTop] using a.tendsto_cofinite
  have h1 : Tendsto a atTop (𝓝 (1 : 𝕜)) :=
    tendsto_const_nhds.congr fun m ↦ (ha_eq m).symm
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

end ZeroAtInftyContinuousMap

/-! ### 2. Dunford–Pettis permanence and reflexivity -/

namespace TauCeti.HasDunfordPettisProperty

open TauCeti

section DunfordPettisPermanence

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The Dunford–Pettis property passes to continuous linear retracts (`P ∘L I = id`). -/
theorem of_retraction (hE : HasDunfordPettisProperty 𝕜 E)
    {P : E →L[𝕜] F} {I : F →L[𝕜] E} (hPI : P.comp I = ContinuousLinearMap.id 𝕜 F) :
    HasDunfordPettisProperty 𝕜 F := by
  rw [hasDunfordPettisProperty_iff]
  intro y g hy hg
  have hIy : Tendsto (fun n ↦ toWeakSpace 𝕜 E (I (y n))) atTop (𝓝 0) :=
    ((WeakSpace.map I).continuous.tendsto' 0 0 (map_zero _)).comp hy
  let Pstar : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E := ContinuousLinearMap.precomp 𝕜 P
  have hgP : Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (g n ∘L P)) atTop (𝓝 0) :=
    ((WeakSpace.map Pstar).continuous.tendsto' 0 0 (map_zero _)).comp hg
  have hlim := hE.tendsto_apply hIy hgP
  have hPIy : ∀ n, (g n ∘L P) (I (y n)) = g n (y n) := fun n ↦ by
    change g n ((P.comp I) (y n)) = g n (y n)
    rw [hPI]; rfl
  simpa [hPIy] using hlim

/-- Every reflexive normed space (surjective `inclusionInDoubleDual 𝕜 E`) with the Dunford–Pettis
property is finite-dimensional. -/
theorem finiteDimensional_of_surjective_inclusionInDoubleDual
    (hDP : HasDunfordPettisProperty 𝕜 E)
    (hsurj : Function.Surjective (inclusionInDoubleDual 𝕜 E)) :
    FiniteDimensional 𝕜 E := by
  have hW_comp : IsCompact (closure (toWeakSpace 𝕜 E '' closedBall (0 : E) 1)) :=
    isCompact_closure_toWeakSpace_of_isBounded hsurj isBounded_closedBall
  have hid_wc : (ContinuousLinearMap.id 𝕜 E).IsWeaklyCompact := by
    simpa [ContinuousLinearMap.isWeaklyCompact_def] using hW_comp
  have hid_dp : (ContinuousLinearMap.id 𝕜 E).IsDunfordPettis := hDP.isDunfordPettis hid_wc
  let K : Set E := toWeakSpace 𝕜 E ⁻¹' closure (toWeakSpace 𝕜 E '' closedBall (0 : E) 1)
  have himgK : toWeakSpace 𝕜 E '' K = closure (toWeakSpace 𝕜 E '' closedBall (0 : E) 1) :=
    (toWeakSpace 𝕜 E).surjective.image_preimage _
  have hKW : IsCompact (toWeakSpace 𝕜 E '' K) := by
    rw [himgK]
    exact hW_comp
  have hK_comp₀ : IsCompact ((ContinuousLinearMap.id 𝕜 E) '' K) :=
    (ContinuousLinearMap.isDunfordPettis_iff_forall_isCompact_image.mp hid_dp) K hKW
  have hK_comp : IsCompact K := by
    convert hK_comp₀ using 1
    ext x
    simp
  have hsub : closedBall (0 : E) 1 ⊆ K :=
    fun x hx ↦ mem_preimage.mpr (subset_closure (mem_image_of_mem (toWeakSpace 𝕜 E) hx))
  exact FiniteDimensional.of_isCompact_closedBall₀ (𝕜 := 𝕜) zero_lt_one
    (hK_comp.of_isClosed_subset isClosed_closedBall hsub)

end DunfordPettisPermanence

end TauCeti.HasDunfordPettisProperty

/-! ### 3. Coordinate unconditional basis on `PiLp` and generalized `ℒ_{p,C}^g`-spaces -/

namespace PiLp

section UnconditionalBasis

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Pointwise norm domination implies norm domination in `PiLp p` for every `1 ≤ p ≤ ∞`. -/
theorem norm_le_norm_of_forall_le {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, SeminormedAddCommGroup (β i)] {x y : PiLp p β} (h : ∀ i, ‖x i‖ ≤ ‖y i‖) :
    ‖x‖ ≤ ‖y‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [← PiLp.norm_ofLp x, ← PiLp.norm_ofLp y]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.ofLp y))).mpr fun i ↦
      (h i).trans (norm_le_pi_norm (WithLp.ofLp y) i)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [norm_eq_sum hp_pos, norm_eq_sum hp_pos]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_le_sum fun i _ ↦
        Real.rpow_le_rpow (norm_nonneg _) (h i) hp_pos.le)
      (one_div_nonneg.mpr hp_pos.le)

/-- The canonical coordinate unconditional Schauder basis of `PiLp p (fun _ : ι ↦ 𝕜)` on a finite
index type `ι`. -/
def unconditionalBasis (𝕜 ι : Type*) [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι] :
    UnconditionalSchauderBasis ι 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) where
  basis i := WithLp.toLp p (Pi.single i (1 : 𝕜))
  coord i := PiLp.proj p (fun _ : ι ↦ 𝕜) i
  ortho i j := by simp [Pi.single_apply]
  expansion x := by
    convert hasSum_fintype (fun i : ι ↦ (PiLp.proj p (fun _ : ι ↦ 𝕜) i x) •
      WithLp.toLp p (Pi.single i (1 : 𝕜)))
    ext j
    simp [Pi.single_apply]

/-- On a finite index type `ι`, the coordinate unconditional basis of `PiLp p (fun _ : ι ↦ 𝕜)` has
unconditional constant at most `1`. -/
theorem unconditionalConstant_unconditionalBasis_le_one (𝕜 ι : Type*) [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] :
    (unconditionalBasis p 𝕜 ι).unconditionalConstant ≤ 1 := by
  rw [UnconditionalSchauderBasis.unconditionalConstant_le_iff]
  refine ⟨zero_le_one, fun s a c hac ↦ ?_⟩
  rw [one_mul]
  refine norm_le_norm_of_forall_le p fun j ↦ ?_
  have hsum (f : ι → 𝕜) :
      (∑ i ∈ s, f i • unconditionalBasis p 𝕜 ι i).ofLp j = if j ∈ s then f j else 0 := by
    change (∑ i ∈ s, f i • WithLp.toLp p (Pi.single i (1 : 𝕜))).ofLp j =
      if j ∈ s then f j else 0
    simp [Pi.single_apply]
  rw [hsum a, hsum c]
  split_ifs with hj
  · exact hac j hj
  · exact le_rfl

/-- On a nonempty finite index type `ι`, `(PiLp.unconditionalBasis p 𝕜 ι).unconditionalConstant`
equals `1`. -/
@[simp]
theorem unconditionalConstant_unconditionalBasis (𝕜 ι : Type*) [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (unconditionalBasis p 𝕜 ι).unconditionalConstant = 1 :=
  le_antisymm (unconditionalConstant_unconditionalBasis_le_one p 𝕜 ι)
    (unconditionalBasis p 𝕜 ι).one_le_unconditionalConstant

end UnconditionalBasis

end PiLp

namespace NormedSpace

section GeneralizedLp

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (C : ℝ) (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A normed space `E` over `𝕜` is a **generalized `ℒ_{p,C}^g`-space** (Defant–Floret, Def. 23.1)
if `0 ≤ C` and for every `ε > 0` and every finite-dimensional subspace `F : Submodule 𝕜 E`, the
inclusion `F.subtypeL : F →L[𝕜] E` factors through `PiLp p (fun _ : Fin n ↦ 𝕜)` via bounded linear
operators `S` and `T` with `T ∘L S = F.subtypeL` and `‖T‖ * ‖S‖ ≤ C + ε`. -/
def IsGeneralizedLpSpaceWith : Prop :=
  0 ≤ C ∧ ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ (F : Submodule 𝕜 E) [FiniteDimensional 𝕜 F],
    ∃ (n : ℕ) (S : F →L[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜))
      (T : PiLp p (fun _ : Fin n ↦ 𝕜) →L[𝕜] E),
      T.comp S = F.subtypeL ∧ ‖T‖ * ‖S‖ ≤ C + ε

/-- A normed space `E` over `𝕜` is a **generalized `ℒ_p^g`-space** if it is an `ℒ_{p,C}^g`-space
for some constant `C ≥ 1`. -/
def IsGeneralizedLpSpace : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ IsGeneralizedLpSpaceWith p C 𝕜 E

variable {p C 𝕜 E}

/-- Monotonicity of `IsGeneralizedLpSpaceWith` in the constant `C`. -/
theorem IsGeneralizedLpSpaceWith.mono (h : IsGeneralizedLpSpaceWith p C 𝕜 E) {C' : ℝ}
    (hCC' : C ≤ C') : IsGeneralizedLpSpaceWith p C' 𝕜 E :=
  ⟨h.1.trans hCC', fun _ hε F _ ↦ by
    obtain ⟨n, S, T, hTS, hnorm⟩ := h.2 hε F
    exact ⟨n, S, T, hTS, hnorm.trans (by linarith)⟩⟩

/-- Every nontrivial generalized `ℒ_{p,C}^g`-space satisfies `1 ≤ C`. -/
theorem IsGeneralizedLpSpaceWith.one_le [Nontrivial E] (h : IsGeneralizedLpSpaceWith p C 𝕜 E) :
    1 ≤ C := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let F : Submodule 𝕜 E := 𝕜 ∙ x
  let xF : F := ⟨x, Submodule.mem_span_singleton_self x⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, S, T, hTS, hnorm⟩ := h.2 hε F
  have hxTS : T (S xF) = x := congr($hTS xF)
  have h1 : 1 * ‖x‖ ≤ (‖T‖ * ‖S‖) * ‖x‖ := by
    calc 1 * ‖x‖ = ‖T (S xF)‖ := by rw [one_mul, hxTS]
      _ ≤ ‖T‖ * ‖S xF‖ := T.le_opNorm (S xF)
      _ ≤ ‖T‖ * (‖S‖ * ‖xF‖) := mul_le_mul_of_nonneg_left (S.le_opNorm xF) (norm_nonneg T)
      _ = (‖T‖ * ‖S‖) * ‖x‖ := by rw [mul_assoc]; rfl
  exact le_of_mul_le_mul_right
    (h1.trans (mul_le_mul_of_nonneg_right hnorm hx_pos.le)) hx_pos

/-- An `ℒ_{p,C}^g`-space with `1 ≤ C` is an `ℒ_p^g`-space. -/
theorem IsGeneralizedLpSpaceWith.isGeneralizedLpSpace (h : IsGeneralizedLpSpaceWith p C 𝕜 E)
    (hC : 1 ≤ C) : IsGeneralizedLpSpace p 𝕜 E :=
  ⟨C, hC, h⟩

/-- Quantitative retract stability of `ℒ_{p,C}^g`-spaces: if `P : E →L[𝕜] E₁` and `I : E₁ →L[𝕜] E`
satisfy `P ∘L I = id` and `‖P‖ * ‖I‖ ≤ c`, and `E` is an `ℒ_{p,C}^g`-space, then `E₁` is an
`ℒ_{p, c * C}^g`-space. -/
theorem IsGeneralizedLpSpaceWith.of_retraction {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace 𝕜 E₁] (hE : IsGeneralizedLpSpaceWith p C 𝕜 E)
    {P : E →L[𝕜] E₁} {I : E₁ →L[𝕜] E} {c : ℝ}
    (hPI : P.comp I = ContinuousLinearMap.id 𝕜 E₁) (hc : ‖P‖ * ‖I‖ ≤ c) :
    IsGeneralizedLpSpaceWith p (c * C) 𝕜 E₁ := by
  have hc0 : 0 ≤ c := (mul_nonneg (norm_nonneg P) (norm_nonneg I)).trans hc
  refine ⟨mul_nonneg hc0 hE.1, fun ε hε F₁ _ ↦ ?_⟩
  let F : Submodule 𝕜 E := F₁.map I.toLinearMap
  have : FiniteDimensional 𝕜 F := Module.Finite.map F₁ I.toLinearMap
  let IFlin : F₁ →ₗ[𝕜] F :=
    { toFun y := ⟨I y, ⟨y, y.2, rfl⟩⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  let IF : F₁ →L[𝕜] F := IFlin.mkContinuous ‖I‖ fun y ↦ I.le_opNorm y
  have hIF_norm : ‖IF‖ ≤ ‖I‖ := LinearMap.mkContinuous_norm_le IFlin (norm_nonneg I) _
  have hδ : 0 < ε / (c + 1) := div_pos hε (by linarith)
  obtain ⟨n, S, T, hTS, hnorm⟩ := hE.2 hδ F
  refine ⟨n, S.comp IF, P.comp T, ?_, ?_⟩
  · ext y
    have hTSy : T (S (IF y)) = I y := congr($hTS (IF y))
    change P (T (S (IF y))) = y
    rw [hTSy]
    exact congr($hPI y)
  · have h1 : ‖P.comp T‖ * ‖S.comp IF‖ ≤ (‖P‖ * ‖I‖) * (‖T‖ * ‖S‖) := by
      calc ‖P.comp T‖ * ‖S.comp IF‖
          ≤ (‖P‖ * ‖T‖) * (‖S‖ * ‖IF‖) :=
            mul_le_mul (P.opNorm_comp_le T) (S.opNorm_comp_le IF) (by positivity) (by positivity)
        _ ≤ (‖P‖ * ‖T‖) * (‖S‖ * ‖I‖) := by gcongr
        _ = (‖P‖ * ‖I‖) * (‖T‖ * ‖S‖) := by ring
    have hc1 : c / (c + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hcδ : c * (ε / (c + 1)) ≤ ε := by
      calc c * (ε / (c + 1)) = (c / (c + 1)) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hc1 hε.le
        _ = ε := one_mul ε
    calc ‖P.comp T‖ * ‖S.comp IF‖
        ≤ c * (C + ε / (c + 1)) :=
          h1.trans (mul_le_mul hc hnorm (by positivity) hc0)
      _ = c * C + c * (ε / (c + 1)) := mul_add c C _
      _ ≤ c * C + ε := by linarith

/-- Complemented / retract stability of qualitative `ℒ_p^g`-spaces. -/
theorem IsGeneralizedLpSpace.of_retraction {E₁ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace 𝕜 E₁] (hE : IsGeneralizedLpSpace p 𝕜 E)
    {P : E →L[𝕜] E₁} {I : E₁ →L[𝕜] E} (hPI : P.comp I = ContinuousLinearMap.id 𝕜 E₁) :
    IsGeneralizedLpSpace p 𝕜 E₁ := by
  obtain ⟨C, hC1, hC⟩ := hE
  let c : ℝ := max 1 (‖P‖ * ‖I‖)
  have hc1 : 1 ≤ c := le_max_left _ _
  exact ⟨c * C, one_le_mul_of_one_le_of_one_le hc1 hC1,
    hC.of_retraction hPI (le_max_right _ _)⟩

/-- Linear isometric equivalences preserve `IsGeneralizedLpSpaceWith p C`. -/
theorem _root_.LinearIsometryEquiv.isGeneralizedLpSpaceWith_iff {E₁ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] (e : E ≃ₗᵢ[𝕜] E₁) :
    IsGeneralizedLpSpaceWith p C 𝕜 E ↔ IsGeneralizedLpSpaceWith p C 𝕜 E₁ := by
  constructor <;> intro h
  · simpa [one_mul] using h.of_retraction (P := e.toLinearIsometry.toContinuousLinearMap)
      (I := e.symm.toLinearIsometry.toContinuousLinearMap) (c := 1) (by ext; simp)
      (by
        calc ‖e.toLinearIsometry.toContinuousLinearMap‖ *
              ‖e.symm.toLinearIsometry.toContinuousLinearMap‖
            ≤ 1 * 1 := mul_le_mul e.toLinearIsometry.norm_toContinuousLinearMap_le
              e.symm.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
  · simpa [one_mul] using h.of_retraction (P := e.symm.toLinearIsometry.toContinuousLinearMap)
      (I := e.toLinearIsometry.toContinuousLinearMap) (c := 1) (by ext; simp)
      (by
        calc ‖e.symm.toLinearIsometry.toContinuousLinearMap‖ *
              ‖e.toLinearIsometry.toContinuousLinearMap‖
            ≤ 1 * 1 := mul_le_mul e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
              e.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1)

/-- Continuous linear equivalences preserve `IsGeneralizedLpSpace p`. -/
theorem _root_.ContinuousLinearEquiv.isGeneralizedLpSpace_iff {E₁ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] (e : E ≃L[𝕜] E₁) :
    IsGeneralizedLpSpace p 𝕜 E ↔ IsGeneralizedLpSpace p 𝕜 E₁ :=
  ⟨fun h ↦ h.of_retraction (P := (e : E →L[𝕜] E₁)) (I := (e.symm : E₁ →L[𝕜] E)) (by ext; simp),
   fun h ↦ h.of_retraction (P := (e.symm : E₁ →L[𝕜] E)) (I := (e : E →L[𝕜] E₁)) (by ext; simp)⟩

end GeneralizedLp

end NormedSpace

namespace PiLp

/-- Every finite-dimensional coordinate space `PiLp p (fun _ : ι ↦ 𝕜)` is a generalized
`ℒ_{p,1}^g`-space. -/
theorem isGeneralizedLpSpaceWith_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 ι : Type*)
    [NontriviallyNormedField 𝕜] [Fintype ι] :
    NormedSpace.IsGeneralizedLpSpaceWith p 1 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) := by
  refine ⟨zero_le_one, fun ε hε F _ ↦ ?_⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let L : PiLp p (fun _ : ι ↦ 𝕜) ≃ₗᵢ[𝕜] PiLp p (fun _ : Fin (Fintype.card ι) ↦ 𝕜) :=
    LinearIsometryEquiv.piLpCongrLeft p 𝕜 𝕜 e
  let Lmap := L.toLinearIsometry.toContinuousLinearMap
  let Rmap := L.symm.toLinearIsometry.toContinuousLinearMap
  refine ⟨Fintype.card ι, Lmap.comp F.subtypeL, Rmap, ?_, ?_⟩
  · ext x; simp [Lmap, Rmap]
  · calc ‖Rmap‖ * ‖Lmap.comp F.subtypeL‖
        ≤ 1 * (1 * 1) := by
          refine mul_le_mul L.symm.toLinearIsometry.norm_toContinuousLinearMap_le ?_
            (norm_nonneg _) zero_le_one
          exact (Lmap.opNorm_comp_le F.subtypeL).trans
            (mul_le_mul L.toLinearIsometry.norm_toContinuousLinearMap_le F.norm_subtypeL_le
              (norm_nonneg _) zero_le_one)
      _ ≤ 1 + ε := by linarith

end PiLp

namespace NormedSpace

/-- Every finite-dimensional normed space over `ℝ` or `ℂ` is a generalized `ℒ_p^g`-space for all
`1 ≤ p ≤ ∞`. -/
theorem isGeneralizedLpSpace_of_finiteDimensional (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 E : Type*)
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    IsGeneralizedLpSpace p 𝕜 E := by
  let n := Module.finrank 𝕜 E
  let b := Module.finBasis 𝕜 E
  let elin : E ≃ₗ[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜) :=
    b.equivFun.trans (WithLp.linearEquiv p 𝕜 (Fin n → 𝕜)).symm
  let e : E ≃L[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜) := elin.toContinuousLinearEquiv
  exact e.isGeneralizedLpSpace_iff.mpr
    ⟨1, le_rfl, PiLp.isGeneralizedLpSpaceWith_one p 𝕜 (Fin n)⟩

end NormedSpace

/-! ### 4. Local unconditional constant and local unconditional structure -/

namespace UnconditionalSchauderBasis

section TransportInvariance

variable {β γ 𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Reindexing an unconditional Schauder basis along an equivalence preserves its unconditional
constant. -/
@[simp]
theorem unconditionalConstant_reindex (b : UnconditionalSchauderBasis β 𝕜 E) (e : β ≃ γ) :
    (b.reindex e).unconditionalConstant = b.unconditionalConstant := by
  rw [unconditionalConstant_def, unconditionalConstant_def]
  congr 1; ext r; constructor
  · rintro ⟨s, a, c, hac, hc1, rfl⟩
    refine ⟨s.map e.symm.toEmbedding, a ∘ e, c ∘ e, fun i hi ↦ ?_, ?_, ?_⟩
    · rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
      simpa using hac j hj
    · simpa [Finset.sum_map] using hc1
    · simp [Finset.sum_map]
  · rintro ⟨s, a, c, hac, hc1, rfl⟩
    refine ⟨s.map e.toEmbedding, a ∘ e.symm, c ∘ e.symm, fun j hj ↦ ?_, ?_, ?_⟩
    · rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
      simpa using hac i hi
    · simpa [Finset.sum_map] using hc1
    · simp [Finset.sum_map]

/-- Transporting an unconditional Schauder basis along a linear isometric equivalence preserves its
unconditional constant. -/
@[simp]
theorem unconditionalConstant_map_isometry (b : UnconditionalSchauderBasis β 𝕜 E)
    (e : E ≃ₗᵢ[𝕜] F) :
    unconditionalConstant (b.map e.toContinuousLinearEquiv) = b.unconditionalConstant := by
  rw [unconditionalConstant_def, unconditionalConstant_def]
  congr 1; ext r; constructor
  · rintro ⟨s, a, c, hac, hc1, rfl⟩
    refine ⟨s, a, c, hac, ?_, ?_⟩
    · have hmap : ∑ i ∈ s, c i • (b.map e.toContinuousLinearEquiv) i =
          e (∑ i ∈ s, c i • b i) := by simp [map_sum, map_smul]
      rwa [hmap, e.norm_map] at hc1
    · have hmap : ∑ i ∈ s, a i • (b.map e.toContinuousLinearEquiv) i =
          e (∑ i ∈ s, a i • b i) := by simp [map_sum, map_smul]
      rw [hmap, e.norm_map]
  · rintro ⟨s, a, c, hac, hc1, rfl⟩
    refine ⟨s, a, c, hac, ?_, ?_⟩
    · have hmap : ∑ i ∈ s, c i • (b.map e.toContinuousLinearEquiv) i =
          e (∑ i ∈ s, c i • b i) := by simp [map_sum, map_smul]
      rwa [hmap, e.norm_map]
    · have hmap : ∑ i ∈ s, a i • (b.map e.toContinuousLinearEquiv) i =
          e (∑ i ∈ s, a i • b i) := by simp [map_sum, map_smul]
      rw [hmap, e.norm_map]

end TransportInvariance

end UnconditionalSchauderBasis

namespace NormedSpace

section LocalUnconditionalStructure

universe u v

/-- The **basis unconditional constant** `κ(E) ∈ ℝ≥0∞` of a normed space `E` over `𝕜`: the infimum
of `ENNReal.ofReal b.unconditionalConstant` over all unconditional Schauder bases `b` of `E`
(taking the value `⊤` when `E` admits no unconditional Schauder basis). -/
def basisUnconditionalConstant (𝕜 : Type u) (E : Type v) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ (β : Type (max u v)) (b : UnconditionalSchauderBasis β 𝕜 E),
    r = ENNReal.ofReal b.unconditionalConstant}

/-- A normed space `E` over `𝕜` has **`c`-local unconditional structure** if `0 ≤ c` and every
finite-dimensional subspace `F : Submodule 𝕜 E` factors as `F →[S] G →[T] E` (`T ∘L S = F.subtypeL`)
through a Banach space `G` admitting an unconditional Schauder basis `b` with
`‖T‖ * ‖S‖ * b.unconditionalConstant ≤ c`. -/
def HasLocalUnconditionalStructureWith (c : ℝ) (𝕜 : Type u) (E : Type v)
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  0 ≤ c ∧ ∀ (F : Submodule 𝕜 E) [FiniteDimensional 𝕜 F],
    ∃ (G : Type (max u v)) (_ : NormedAddCommGroup G) (_ : NormedSpace 𝕜 G) (_ : CompleteSpace G)
      (β : Type (max u v)) (b : UnconditionalSchauderBasis β 𝕜 G)
      (S : F →L[𝕜] G) (T : G →L[𝕜] E),
      T.comp S = F.subtypeL ∧ ‖T‖ * ‖S‖ * b.unconditionalConstant ≤ c

/-- The **local unconditional constant** `κ_u(E) ∈ ℝ≥0∞` of a normed space `E` over `𝕜`: the
infimum of `ENNReal.ofReal c` over all `c : ℝ` such that `HasLocalUnconditionalStructureWith c 𝕜 E`
holds (taking `⊤` when no such finite constant exists). -/
def lustConstant (𝕜 : Type u) (E : Type v) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ c : ℝ, HasLocalUnconditionalStructureWith c 𝕜 E ∧ r = ENNReal.ofReal c}

/-- A normed space `E` over `𝕜` has **local unconditional structure** (the l.u.st. property) if its
local unconditional constant `lustConstant 𝕜 E` is finite (`< ⊤`). -/
def HasLocalUnconditionalStructure (𝕜 : Type u) (E : Type v) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  lustConstant 𝕜 E < ⊤

/-- `HasLocalUnconditionalStructure 𝕜 E` holds if and only if `HasLocalUnconditionalStructureWith`
holds for some real constant `c`. -/
theorem hasLocalUnconditionalStructure_iff_exists {𝕜 : Type u} {E : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    HasLocalUnconditionalStructure 𝕜 E ↔
      ∃ c : ℝ, HasLocalUnconditionalStructureWith c 𝕜 E := by
  rw [HasLocalUnconditionalStructure, lustConstant, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, -⟩; exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩; exact ⟨ENNReal.ofReal c, ⟨c, hc, rfl⟩, ENNReal.ofReal_lt_top⟩

/-- Monotonicity of `HasLocalUnconditionalStructureWith` in the constant `c`. -/
theorem HasLocalUnconditionalStructureWith.mono {c c' : ℝ} {𝕜 : Type u} {E : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (h : HasLocalUnconditionalStructureWith c 𝕜 E) (hcc' : c ≤ c') :
    HasLocalUnconditionalStructureWith c' 𝕜 E :=
  ⟨h.1.trans hcc', fun F _ ↦ by
    obtain ⟨G, i1, i2, i3, β, b, S, T, hTS, hnorm⟩ := h.2 F
    exact ⟨G, i1, i2, i3, β, b, S, T, hTS, hnorm.trans hcc'⟩⟩

/-- On any nontrivial normed space `E` over `ℝ` or `ℂ`, `1 ≤ lustConstant 𝕜 E`. -/
theorem one_le_lustConstant {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] :
    1 ≤ lustConstant 𝕜 E := by
  refine le_sInf ?_
  rintro _ ⟨c, hc, rfl⟩
  rw [ENNReal.one_le_ofReal]
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let F : Submodule 𝕜 E := 𝕜 ∙ x
  let xF : F := ⟨x, Submodule.mem_span_singleton_self x⟩
  obtain ⟨G, i1, i2, i3, β, b, S, T, hTS, hnorm⟩ := hc.2 F
  let _ := i1; let _ := i2; let _ := i3
  have hxTS : T (S xF) = x := congr($hTS xF)
  have hSx_ne : S xF ≠ 0 := fun h0 ↦ hx (by rw [← hxTS, h0, map_zero])
  have hβ : Nonempty β := by
    by_contra hβ0
    rw [not_nonempty_iff] at hβ0
    have hexp := b.expansion (S xF)
    have h0 : HasSum (fun i : β ↦ b.coord i (S xF) • b i) 0 (SummationFilter.unconditional β) :=
      hasSum_empty
    exact hSx_ne (hexp.unique h0)
  have hb1 : 1 ≤ b.unconditionalConstant := b.one_le_unconditionalConstant
  have hTS1 : 1 ≤ ‖T‖ * ‖S‖ := by
    have h1 : 1 * ‖x‖ ≤ (‖T‖ * ‖S‖) * ‖x‖ := by
      calc 1 * ‖x‖ = ‖T (S xF)‖ := by rw [one_mul, hxTS]
        _ ≤ ‖T‖ * ‖S xF‖ := T.le_opNorm (S xF)
        _ ≤ ‖T‖ * (‖S‖ * ‖xF‖) := mul_le_mul_of_nonneg_left (S.le_opNorm xF) (norm_nonneg T)
        _ = (‖T‖ * ‖S‖) * ‖x‖ := by rw [mul_assoc]; rfl
    exact le_of_mul_le_mul_right h1 hx_pos
  exact (one_le_mul_of_one_le_of_one_le hTS1 hb1).trans hnorm

/-- Every Banach space `E` admitting an unconditional Schauder basis `b` (indexed by any universe)
satisfies `lustConstant 𝕜 E ≤ ENNReal.ofReal b.unconditionalConstant`. -/
theorem lustConstant_le_of_unconditionalBasis {𝕜 : Type u} {E : Type v} {β₀ : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (b : UnconditionalSchauderBasis β₀ 𝕜 E) :
    lustConstant 𝕜 E ≤ ENNReal.ofReal b.unconditionalConstant := by
  have hc : HasLocalUnconditionalStructureWith b.unconditionalConstant 𝕜 E := by
    refine ⟨b.unconditionalConstant_nonneg, fun F _ ↦ ?_⟩
    let eIdx : β₀ ≃ ULift.{u} (Set.range b) :=
      (Equiv.ofInjective b b.linearIndependent.injective).trans Equiv.ulift.symm
    let eSp : E ≃ₗᵢ[𝕜] ULift.{u} E := (LinearIsometryEquiv.ulift (R := 𝕜) (E := E)).symm
    have hcomp : CompleteSpace (ULift.{u} E) := completeSpace_of_linearIsometryEquiv eSp
    let b' : UnconditionalSchauderBasis (ULift.{u} (Set.range b)) 𝕜 (ULift.{u} E) :=
      (b.reindex eIdx).map eSp.toContinuousLinearEquiv
    have hb' : b'.unconditionalConstant = b.unconditionalConstant := by
      change UnconditionalSchauderBasis.unconditionalConstant
        ((b.reindex eIdx).map eSp.toContinuousLinearEquiv) = b.unconditionalConstant
      rw [UnconditionalSchauderBasis.unconditionalConstant_map_isometry,
        UnconditionalSchauderBasis.unconditionalConstant_reindex]
    let Lmap := eSp.toLinearIsometry.toContinuousLinearMap
    let Rmap := eSp.symm.toLinearIsometry.toContinuousLinearMap
    refine ⟨ULift.{u} E, inferInstance, inferInstance, hcomp,
      ULift.{u} (Set.range b), b', Lmap.comp F.subtypeL, Rmap, ?_, ?_⟩
    · ext x; simp [Lmap, Rmap]
    · rw [hb']
      have h1 : ‖Rmap‖ * ‖Lmap.comp F.subtypeL‖ ≤ 1 := by
        calc ‖Rmap‖ * ‖Lmap.comp F.subtypeL‖
            ≤ 1 * (1 * 1) := by
              refine mul_le_mul eSp.symm.toLinearIsometry.norm_toContinuousLinearMap_le ?_
                (norm_nonneg _) zero_le_one
              exact (Lmap.opNorm_comp_le F.subtypeL).trans
                (mul_le_mul eSp.toLinearIsometry.norm_toContinuousLinearMap_le F.norm_subtypeL_le
                  (norm_nonneg _) zero_le_one)
          _ = 1 := by ring
      calc ‖Rmap‖ * ‖Lmap.comp F.subtypeL‖ * b.unconditionalConstant
          ≤ 1 * b.unconditionalConstant :=
            mul_le_mul_of_nonneg_right h1 b.unconditionalConstant_nonneg
        _ = b.unconditionalConstant := one_mul _
  exact sInf_le ⟨b.unconditionalConstant, hc, rfl⟩

/-- On a Banach space `E`, `lustConstant 𝕜 E ≤ basisUnconditionalConstant 𝕜 E` (`κ_u(E) ≤ κ(E)`). -/
theorem lustConstant_le_basisUnconditionalConstant {𝕜 : Type u} {E : Type v}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    lustConstant 𝕜 E ≤ basisUnconditionalConstant 𝕜 E := by
  refine le_sInf ?_
  rintro _ ⟨β, b, rfl⟩
  exact lustConstant_le_of_unconditionalBasis b

/-- Every Banach space over `ℝ` or `ℂ` admitting an unconditional Schauder basis has local
unconditional structure. -/
theorem hasLocalUnconditionalStructure_of_unconditionalBasis {𝕜 : Type u} {E : Type v}
    {β₀ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (b : UnconditionalSchauderBasis β₀ 𝕜 E) :
    HasLocalUnconditionalStructure 𝕜 E :=
  (lustConstant_le_of_unconditionalBasis b).trans_lt ENNReal.ofReal_lt_top

/-- Any nontrivial Banach space over `ℝ` or `ℂ` admitting an unconditional Schauder basis with
unconditional constant at most `1` has exact local unconditional constant `lustConstant 𝕜 E = 1`. -/
theorem lustConstant_eq_one_of_unconditionalBasis_one {𝕜 : Type u} {E : Type v} {β₀ : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [Nontrivial E] (b : UnconditionalSchauderBasis β₀ 𝕜 E) (hb : b.unconditionalConstant ≤ 1) :
    lustConstant 𝕜 E = 1 :=
  le_antisymm
    ((lustConstant_le_of_unconditionalBasis b).trans (by simpa using ENNReal.ofReal_le_one.mpr hb))
    one_le_lustConstant

/-- Every generalized `ℒ_{p,C}^g`-space over `ℝ` or `ℂ` (`1 ≤ p ≤ ∞`) satisfies
`lustConstant 𝕜 E ≤ ENNReal.ofReal C`. -/
theorem IsGeneralizedLpSpaceWith.lustConstant_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ}
    {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (h : IsGeneralizedLpSpaceWith p C 𝕜 E) :
    lustConstant 𝕜 E ≤ ENNReal.ofReal C := by
  have hε_all : ∀ ε : ℝ, 0 < ε → HasLocalUnconditionalStructureWith (C + ε) 𝕜 E := by
    intro ε hε
    refine ⟨by linarith [h.1], fun F _ ↦ ?_⟩
    obtain ⟨n, S, T, hTS, hnorm⟩ := h.2 hε F
    let G₀ := PiLp p (fun _ : Fin n ↦ 𝕜)
    let eSp : G₀ ≃ₗᵢ[𝕜] ULift.{v} G₀ := (LinearIsometryEquiv.ulift (R := 𝕜) (E := G₀)).symm
    have hcomp : CompleteSpace (ULift.{v} G₀) := completeSpace_of_linearIsometryEquiv eSp
    let eIdx : Fin n ≃ ULift.{max u v} (Fin n) := Equiv.ulift.symm
    let b' : UnconditionalSchauderBasis (ULift.{max u v} (Fin n)) 𝕜 (ULift.{v} G₀) :=
      ((PiLp.unconditionalBasis p 𝕜 (Fin n)).reindex eIdx).map eSp.toContinuousLinearEquiv
    have hb' : b'.unconditionalConstant ≤ 1 := by
      have hbeq : b'.unconditionalConstant =
          (PiLp.unconditionalBasis p 𝕜 (Fin n)).unconditionalConstant := by
        change UnconditionalSchauderBasis.unconditionalConstant
          (((PiLp.unconditionalBasis p 𝕜 (Fin n)).reindex eIdx).map eSp.toContinuousLinearEquiv) =
          (PiLp.unconditionalBasis p 𝕜 (Fin n)).unconditionalConstant
        rw [UnconditionalSchauderBasis.unconditionalConstant_map_isometry,
          UnconditionalSchauderBasis.unconditionalConstant_reindex]
      rw [hbeq]
      exact PiLp.unconditionalConstant_unconditionalBasis_le_one p 𝕜 (Fin n)
    let S' : F →L[𝕜] ULift.{v} G₀ := eSp.toLinearIsometry.toContinuousLinearMap.comp S
    let T' : ULift.{v} G₀ →L[𝕜] E := T.comp eSp.symm.toLinearIsometry.toContinuousLinearMap
    refine ⟨ULift.{v} G₀, inferInstance, inferInstance, hcomp,
      ULift.{max u v} (Fin n), b', S', T', ?_, ?_⟩
    · ext x
      change T (eSp.symm (eSp (S x))) = x
      rw [eSp.symm_apply_apply]
      exact congr($hTS x)
    · have hTS' : ‖T'‖ * ‖S'‖ ≤ ‖T‖ * ‖S‖ := by
        have hT' : ‖T'‖ ≤ ‖T‖ := by
          calc ‖T'‖ ≤ ‖T‖ * ‖eSp.symm.toLinearIsometry.toContinuousLinearMap‖ := T.opNorm_comp_le _
            _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left
              eSp.symm.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg T)
            _ = ‖T‖ := mul_one _
        have hS' : ‖S'‖ ≤ ‖S‖ := by
          calc ‖S'‖ ≤ ‖eSp.toLinearIsometry.toContinuousLinearMap‖ * ‖S‖ :=
                eSp.toLinearIsometry.toContinuousLinearMap.opNorm_comp_le S
            _ ≤ 1 * ‖S‖ := mul_le_mul_of_nonneg_right
              eSp.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg S)
            _ = ‖S‖ := one_mul _
        exact mul_le_mul hT' hS' (norm_nonneg _) (norm_nonneg _)
      calc ‖T'‖ * ‖S'‖ * b'.unconditionalConstant
          ≤ (‖T‖ * ‖S‖) * 1 :=
            mul_le_mul hTS' hb' b'.unconditionalConstant_nonneg (by positivity)
        _ = ‖T‖ * ‖S‖ := mul_one _
        _ ≤ C + ε := hnorm
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hlust : lustConstant 𝕜 E ≤ ENNReal.ofReal (C + (δ : ℝ)) :=
    sInf_le ⟨C + (δ : ℝ), hε_all (δ : ℝ) (by exact_mod_cast hδ), rfl⟩
  refine hlust.trans ?_
  rw [ENNReal.ofReal_add h.1 (NNReal.coe_nonneg δ), ENNReal.ofReal_coe_nnreal]

/-- Every generalized `ℒ_p^g`-space over `ℝ` or `ℂ` (`1 ≤ p ≤ ∞`) has local unconditional
structure. -/
theorem IsGeneralizedLpSpace.hasLocalUnconditionalStructure {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (h : IsGeneralizedLpSpace p 𝕜 E) :
    HasLocalUnconditionalStructure 𝕜 E := by
  obtain ⟨C, -, hC⟩ := h
  exact hC.lustConstant_le.trans_lt ENNReal.ofReal_lt_top

/-- Every finite-dimensional normed space over `ℝ` or `ℂ` has local unconditional structure. -/
theorem hasLocalUnconditionalStructure_of_finiteDimensional (𝕜 : Type u) (E : Type v)
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    HasLocalUnconditionalStructure 𝕜 E :=
  (isGeneralizedLpSpace_of_finiteDimensional 2 𝕜 E).hasLocalUnconditionalStructure

/-- Quantitative retract stability of `HasLocalUnconditionalStructureWith`: if `P : E →L[𝕜] E₁` and
`I : E₁ →L[𝕜] E` satisfy `P ∘L I = id` and `‖P‖ * ‖I‖ ≤ c`, then `c * K` bounds the local
unconditional structure of `E₁` whenever `K` bounds that of `E` (within the same universe). -/
theorem HasLocalUnconditionalStructureWith.of_retraction {K c : ℝ} {𝕜 : Type u}
    {E E₁ : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    (hE : HasLocalUnconditionalStructureWith K 𝕜 E)
    {P : E →L[𝕜] E₁} {I : E₁ →L[𝕜] E}
    (hPI : P.comp I = ContinuousLinearMap.id 𝕜 E₁) (hc : ‖P‖ * ‖I‖ ≤ c) :
    HasLocalUnconditionalStructureWith (c * K) 𝕜 E₁ := by
  have hc0 : 0 ≤ c := (mul_nonneg (norm_nonneg P) (norm_nonneg I)).trans hc
  refine ⟨mul_nonneg hc0 hE.1, fun F₁ _ ↦ ?_⟩
  let F : Submodule 𝕜 E := F₁.map I.toLinearMap
  have : FiniteDimensional 𝕜 F := Module.Finite.map F₁ I.toLinearMap
  let IFlin : F₁ →ₗ[𝕜] F :=
    { toFun y := ⟨I y, ⟨y, y.2, rfl⟩⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  let IF : F₁ →L[𝕜] F := IFlin.mkContinuous ‖I‖ fun y ↦ I.le_opNorm y
  have hIF_norm : ‖IF‖ ≤ ‖I‖ := LinearMap.mkContinuous_norm_le IFlin (norm_nonneg I) _
  obtain ⟨G, i1, i2, i3, β, b, S, T, hTS, hnorm⟩ := hE.2 F
  let _ := i1; let _ := i2; let _ := i3
  refine ⟨G, i1, i2, i3, β, b, S.comp IF, P.comp T, ?_, ?_⟩
  · ext y
    have hTSy : T (S (IF y)) = I y := congr($hTS (IF y))
    change P (T (S (IF y))) = y
    rw [hTSy]
    exact congr($hPI y)
  · have h1 : ‖P.comp T‖ * ‖S.comp IF‖ ≤ (‖P‖ * ‖I‖) * (‖T‖ * ‖S‖) := by
      calc ‖P.comp T‖ * ‖S.comp IF‖
          ≤ (‖P‖ * ‖T‖) * (‖S‖ * ‖IF‖) :=
            mul_le_mul (P.opNorm_comp_le T) (S.opNorm_comp_le IF) (by positivity) (by positivity)
        _ ≤ (‖P‖ * ‖T‖) * (‖S‖ * ‖I‖) := by gcongr
        _ = (‖P‖ * ‖I‖) * (‖T‖ * ‖S‖) := by ring
    calc ‖P.comp T‖ * ‖S.comp IF‖ * b.unconditionalConstant
        ≤ ((‖P‖ * ‖I‖) * (‖T‖ * ‖S‖)) * b.unconditionalConstant :=
          mul_le_mul_of_nonneg_right h1 b.unconditionalConstant_nonneg
      _ ≤ (c * (‖T‖ * ‖S‖)) * b.unconditionalConstant := by
          refine mul_le_mul_of_nonneg_right ?_ b.unconditionalConstant_nonneg
          exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = c * (‖T‖ * ‖S‖ * b.unconditionalConstant) := by ring
      _ ≤ c * K := mul_le_mul_of_nonneg_left hnorm hc0

/-- Quantitative `c`-retract inequality for `lustConstant`: if `P : E →L[𝕜] E₁` and
`I : E₁ →L[𝕜] E` satisfy `P ∘L I = id` and `‖P‖ * ‖I‖ ≤ c`, then
`lustConstant 𝕜 E₁ ≤ ENNReal.ofReal c * lustConstant 𝕜 E` (`κ_u(E₁) ≤ c κ_u(E)`). -/
theorem lustConstant_le_mul_of_retraction {c : ℝ} {𝕜 : Type u} {E E₁ : Type v}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    {P : E →L[𝕜] E₁} {I : E₁ →L[𝕜] E}
    (hPI : P.comp I = ContinuousLinearMap.id 𝕜 E₁) (hc : ‖P‖ * ‖I‖ ≤ c) :
    lustConstant 𝕜 E₁ ≤ ENNReal.ofReal c * lustConstant 𝕜 E := by
  have hc0 : 0 ≤ c := (mul_nonneg (norm_nonneg P) (norm_nonneg I)).trans hc
  by_cases hc_zero : ENNReal.ofReal c = 0
  · have hc_eq : c = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hc_zero) hc0
    have hPI0 : ‖P‖ * ‖I‖ = 0 := le_antisymm (hc_eq ▸ hc) (by positivity)
    have hsub : Subsingleton E₁ := ⟨fun x y ↦ by
      have hz0 : ∀ z : E₁, z = 0 := fun z ↦ by
        have hPz : P (I z) = z := congr($hPI z)
        have hnorm : ‖z‖ ≤ (‖P‖ * ‖I‖) * ‖z‖ := by
          calc ‖z‖ = ‖P (I z)‖ := by rw [hPz]
            _ ≤ ‖P‖ * ‖I z‖ := P.le_opNorm (I z)
            _ ≤ ‖P‖ * (‖I‖ * ‖z‖) := mul_le_mul_of_nonneg_left (I.le_opNorm z) (norm_nonneg P)
            _ = (‖P‖ * ‖I‖) * ‖z‖ := by ring
        exact norm_le_zero_iff.mp (by simpa [hPI0] using hnorm)
      rw [hz0 x, hz0 y]⟩
    have h0 : HasLocalUnconditionalStructureWith 0 𝕜 E₁ := by
      refine ⟨le_rfl, fun F₁ _ ↦ ?_⟩
      let G := PUnit.{max u v + 1}
      let b0 : UnconditionalSchauderBasis PEmpty.{max u v + 1} 𝕜 G :=
        { basis := PEmpty.elim
          coord := PEmpty.elim
          ortho i := i.elim
          expansion x := by
            rw [Subsingleton.elim x 0]
            exact hasSum_empty }
      have hb0 : b0.unconditionalConstant = 0 := by
        rw [UnconditionalSchauderBasis.unconditionalConstant_def]
        have hset : {r : ℝ | ∃ (s : Finset PEmpty) (a a' : PEmpty → 𝕜),
            (∀ i ∈ s, ‖a i‖ ≤ ‖a' i‖) ∧ ‖∑ i ∈ s, a' i • b0 i‖ ≤ 1 ∧
            r = ‖∑ i ∈ s, a i • b0 i‖} = {0} := by
          ext r; constructor
          · rintro ⟨s, _, _, _, _, rfl⟩
            have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
            simp [hs]
          · rintro rfl
            exact ⟨∅, PEmpty.elim, PEmpty.elim, fun i ↦ i.elim, by simp, by simp⟩
        rw [hset, csSup_singleton]
      exact ⟨G, inferInstance, inferInstance, inferInstance, PEmpty, b0, 0, 0,
        by ext x; exact Subsingleton.elim _ _, by simp [hb0]⟩
    have hl0 : lustConstant 𝕜 E₁ ≤ ENNReal.ofReal 0 := sInf_le ⟨0, h0, rfl⟩
    exact hl0.trans (by simp)
  · have hatop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [mul_comm (ENNReal.ofReal c),
      ← ENNReal.div_le_iff_le_mul (Or.inl hc_zero) (Or.inl hatop), lustConstant]
    refine le_sInf ?_
    rintro _ ⟨K, hK, rfl⟩
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc_zero) (Or.inl hatop), mul_comm _ (ENNReal.ofReal c),
      ← ENNReal.ofReal_mul hc0]
    exact sInf_le ⟨c * K, hK.of_retraction hPI hc, rfl⟩

/-- Local unconditional structure passes to continuous linear retracts within the same universe. -/
theorem HasLocalUnconditionalStructure.of_retraction {𝕜 : Type u} {E E₁ : Type v}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    (hE : HasLocalUnconditionalStructure 𝕜 E)
    {P : E →L[𝕜] E₁} {I : E₁ →L[𝕜] E}
    (hPI : P.comp I = ContinuousLinearMap.id 𝕜 E₁) :
    HasLocalUnconditionalStructure 𝕜 E₁ := by
  obtain ⟨K, hK⟩ := hasLocalUnconditionalStructure_iff_exists.mp hE
  exact hasLocalUnconditionalStructure_iff_exists.mpr
    ⟨(‖P‖ * ‖I‖) * K, hK.of_retraction hPI le_rfl⟩

/-- Linear isometric equivalences preserve `lustConstant`. -/
theorem _root_.LinearIsometryEquiv.lustConstant_eq {𝕜 : Type u} {E E₁ : Type v}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    (e : E ≃ₗᵢ[𝕜] E₁) :
    lustConstant 𝕜 E = lustConstant 𝕜 E₁ := by
  apply le_antisymm
  · simpa using lustConstant_le_mul_of_retraction (c := 1)
      (P := e.symm.toLinearIsometry.toContinuousLinearMap)
      (I := e.toLinearIsometry.toContinuousLinearMap) (by ext; simp)
      (by
        calc ‖e.symm.toLinearIsometry.toContinuousLinearMap‖ *
              ‖e.toLinearIsometry.toContinuousLinearMap‖
            ≤ 1 * 1 := mul_le_mul e.symm.toLinearIsometry.norm_toContinuousLinearMap_le
              e.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1)
  · simpa using lustConstant_le_mul_of_retraction (c := 1)
      (P := e.toLinearIsometry.toContinuousLinearMap)
      (I := e.symm.toLinearIsometry.toContinuousLinearMap) (by ext; simp)
      (by
        calc ‖e.toLinearIsometry.toContinuousLinearMap‖ *
              ‖e.symm.toLinearIsometry.toContinuousLinearMap‖
            ≤ 1 * 1 := mul_le_mul e.toLinearIsometry.norm_toContinuousLinearMap_le
              e.symm.toLinearIsometry.norm_toContinuousLinearMap_le (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1)

/-- Continuous linear equivalences preserve `HasLocalUnconditionalStructure`. -/
theorem _root_.ContinuousLinearEquiv.hasLocalUnconditionalStructure_iff {𝕜 : Type u}
    {E E₁ : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    (e : E ≃L[𝕜] E₁) :
    HasLocalUnconditionalStructure 𝕜 E ↔ HasLocalUnconditionalStructure 𝕜 E₁ :=
  ⟨fun h ↦ h.of_retraction (P := (e : E →L[𝕜] E₁)) (I := (e.symm : E₁ →L[𝕜] E)) (by ext; simp),
   fun h ↦ h.of_retraction (P := (e.symm : E₁ →L[𝕜] E)) (I := (e : E →L[𝕜] E₁)) (by ext; simp)⟩

end LocalUnconditionalStructure

end NormedSpace

namespace lp

/-- On a nonempty index type `ι` and `1 ≤ p < ∞`, `lustConstant 𝕜 ℓ^p(ι, 𝕜) = 1`. -/
@[simp]
theorem lustConstant_eq_one (𝕜 ι : Type*) [RCLike 𝕜] [Nonempty ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) :
    NormedSpace.lustConstant 𝕜 (lp (fun _ : ι ↦ 𝕜) p) = 1 := by
  classical
  have : Nontrivial (lp (fun _ : ι ↦ 𝕜) p) :=
    (lp.unconditionalBasis (ι := ι) (𝕜 := 𝕜) hp).nontrivial_of_nonempty
  exact NormedSpace.lustConstant_eq_one_of_unconditionalBasis_one
    (lp.unconditionalBasis (ι := ι) (𝕜 := 𝕜) hp)
    (lp.unconditionalConstant_unconditionalBasis (ι := ι) (𝕜 := 𝕜) hp).le

end lp

namespace ZeroAtInftyContinuousMap

/-- On a nonempty discrete index type `ι`, `lustConstant 𝕜 C₀(ι, 𝕜) = 1`. -/
@[simp]
theorem lustConstant_eq_one (𝕜 ι : Type*) [RCLike 𝕜] [TopologicalSpace ι] [DiscreteTopology ι]
    [Nonempty ι] :
    NormedSpace.lustConstant 𝕜 C₀(ι, 𝕜) = 1 := by
  classical
  have : Nontrivial C₀(ι, 𝕜) :=
    (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ι) (𝕜 := 𝕜)).nontrivial_of_nonempty
  exact NormedSpace.lustConstant_eq_one_of_unconditionalBasis_one
    (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ι) (𝕜 := 𝕜))
    (ZeroAtInftyContinuousMap.unconditionalConstant_unconditionalBasis (ι := ι) (𝕜 := 𝕜)).le

end ZeroAtInftyContinuousMap
