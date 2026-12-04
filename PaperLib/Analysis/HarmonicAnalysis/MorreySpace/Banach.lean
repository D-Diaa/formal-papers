module

public import PaperLib.Analysis.HarmonicAnalysis.MorreySpace.Basic

import PaperLib.Analysis.HarmonicAnalysis.MorreySpace.ChiarenzaFrasca

/-!
# Open-Ball Characterization and Banach Space of Morrey Equivalence Classes

This module proves the exact open-ball characterization of the Morrey extended seminorms
(`MeasureTheory.eMorreySeminormPow_eq_iSup_openBall` and
`MeasureTheory.eMorreySeminorm_eq_iSup_openBall`) on general pseudometric measure spaces, builds
the quotient Morrey space `MeasureTheory.MorreySpace G μ p lam` of `μ`-almost everywhere
equivalence classes in `X →ₘ[μ] G` with finite Morrey seminorm, establishes its normed module and
Riesz–Fischer completeness (`CompleteSpace`) for `1 ≤ p` without extra assumptions on `X` or `μ`,
proves local integrability on finite-dimensional real normed spaces with additive Haar measure, and
records the `p = 1` open-ball norm criterion alongside the constant-function non-`L^p` witness on
`(ℝ, volume)`.

## Main declarations

* `MeasureTheory.eMorreySeminormPow_eq_iSup_openBall`,
  `MeasureTheory.eMorreySeminorm_eq_iSup_openBall`: exact equality between closed-ball and
  open-ball Morrey extended seminorms on any pseudometric measure space.
* `MeasureTheory.MorreySpace`, `MeasureTheory.MemMorrey.toMorreySpace`: type of `AEEqFun`
  equivalence classes with finite `eMorreySeminorm`, coercion to `X →ₘ[μ] G` and `X → G`,
  extensionality, normed group/space instances for `1 ≤ p`, and Riesz–Fischer completeness
  `MeasureTheory.MorreySpace.instCompleteSpace`.
* `MeasureTheory.MorreySpace.norm_le_iff_of_one`: `p = 1` open-ball Bochner integral bound
  characterization of `‖f‖ ≤ C`.
* `MeasureTheory.MemMorrey.locallyIntegrable`, `MeasureTheory.MorreySpace.locallyIntegrable`:
  local integrability on finite-dimensional real normed spaces with additive Haar measure.
* `MeasureTheory.eMorreySeminorm_const_one_real`, `MeasureTheory.memMorrey_const_one_real`,
  `MeasureTheory.memMorrey_const_one_real_and_norm_eq_two`: constant witness `fun _ : ℝ ↦ (1 : ℂ)`
  in `ℳ^{1, 1}(ℝ, ℂ; volume)` outside `L^1(ℝ)` and `L^2(ℝ)` with Morrey norm `2`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Exact Open-Ball Equality for Morrey Extended Seminorms -/

section OpenBall

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F]

/-- On any pseudometric measure space, the `p`-th power Morrey functional `eMorreySeminormPow`
defined over closed balls equals the supremum over open balls. -/
theorem eMorreySeminormPow_eq_iSup_openBall (μ : Measure X) (p lam : ℝ) (f : X → F) :
    eMorreySeminormPow μ p lam f =
      ⨆ (x : X) (r : ℝ) (_ : 0 < r),
        ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂μ := by
  refine le_antisymm ?_ (iSup_openBall_le_eMorreySeminormPow μ p lam f)
  set S := ⨆ (x : X) (r : ℝ) (_ : 0 < r),
    ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂μ
  rcases eq_or_ne S ∞ with hS | hS
  · rw [hS]; exact le_top
  refine eMorreySeminormPow_le_iff.mpr fun x r hr ↦ ?_
  let c : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  have hbound : ∀ n : ℕ,
      ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ ≤
        ENNReal.ofReal (c n ^ lam) * S := fun n ↦ by
    have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hcn_gt : 1 < c n := by dsimp only [c]; linarith
    have hcn_pos : 0 < c n := zero_lt_one.trans hcn_gt
    have hcnr_pos : 0 < c n * r := mul_pos hcn_pos hr
    have hr_lt : r < c n * r := lt_mul_of_one_lt_left hr hcn_gt
    have hscale : ENNReal.ofReal (r ^ (-lam)) =
        ENNReal.ofReal (c n ^ lam) * ENNReal.ofReal ((c n * r) ^ (-lam)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hcn_pos.le lam),
        Real.mul_rpow hcn_pos.le hr.le, ← mul_assoc, ← Real.rpow_add hcn_pos,
        add_neg_cancel, Real.rpow_zero, one_mul]
    have hle_S : ENNReal.ofReal ((c n * r) ^ (-lam)) *
        ∫⁻ y in ball x (c n * r), ‖f y‖ₑ ^ p ∂μ ≤ S :=
      le_iSup₂_of_le x (c n * r) (le_iSup (fun _ : 0 < c n * r ↦
        ENNReal.ofReal ((c n * r) ^ (-lam)) * ∫⁻ y in ball x (c n * r), ‖f y‖ₑ ^ p ∂μ) hcnr_pos)
    calc ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ
      _ = ENNReal.ofReal (c n ^ lam) *
            (ENNReal.ofReal ((c n * r) ^ (-lam)) * ∫⁻ y in closedBall x r, ‖f y‖ₑ ^ p ∂μ) := by
          rw [hscale, mul_assoc]
      _ ≤ ENNReal.ofReal (c n ^ lam) *
            (ENNReal.ofReal ((c n * r) ^ (-lam)) * ∫⁻ y in ball x (c n * r), ‖f y‖ₑ ^ p ∂μ) :=
          mul_le_mul_right (mul_le_mul_right
            (lintegral_mono_set (closedBall_subset_ball hr_lt)) _) _
      _ ≤ ENNReal.ofReal (c n ^ lam) * S :=
          mul_le_mul_right hle_S _
  have hc_tend : Tendsto c atTop (𝓝 1) := by
    simpa only [c, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hpow_tend : Tendsto (fun n : ℕ ↦ c n ^ lam) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 lam (.inl one_ne_zero)).tendsto.comp hc_tend
  have henn_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (c n ^ lam)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp hpow_tend
  have hmul_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (c n ^ lam) * S) atTop (𝓝 S) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const henn_tend (.inr hS)
  exact ge_of_tendsto' hmul_tend hbound

/-- On any pseudometric measure space, the Morrey extended seminorm `eMorreySeminorm` equals the
`(1 / p)`-th power of the open-ball Morrey supremum. -/
theorem eMorreySeminorm_eq_iSup_openBall (μ : Measure X) (p lam : ℝ) (f : X → F) :
    eMorreySeminorm μ p lam f =
      (⨆ (x : X) (r : ℝ) (_ : 0 < r),
        ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in ball x r, ‖f y‖ₑ ^ p ∂μ) ^ (1 / p) := by
  rw [eMorreySeminorm_def, eMorreySeminormPow_eq_iSup_openBall]

end OpenBall

/-! ### 2. Quotient Morrey Space and Normed Module Structure (`thm:ha-morrey-banach`) -/

/-- Exhaustion of any nonempty pseudometric space by concentric closed balls of integer radii. -/
private lemma iUnion_closedBall_nat_succ {X : Type*} [PseudoMetricSpace X] (x₀ : X) :
    (⋃ N : ℕ, closedBall x₀ ((N : ℝ) + 1)) = univ := by
  ext y
  simp only [mem_iUnion, mem_closedBall, mem_univ, iff_true]
  obtain ⟨N, hN⟩ := exists_nat_ge (dist y x₀)
  exact ⟨N, hN.trans (by linarith)⟩

/-- The Morrey space `ℳ^{p, λ}(X, G; μ)` of `μ`-almost everywhere equivalence classes in
`X →ₘ[μ] G` with finite Morrey extended seminorm `eMorreySeminorm μ p lam f < ∞`. -/
def MorreySpace {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (G : Type*) [NormedAddCommGroup G] (μ : Measure X) (p lam : ℝ) : Type _ :=
  {f : X →ₘ[μ] G // eMorreySeminorm μ p lam f < ∞}

/-- Canonical witness `Fact ((1 : ℝ) ≤ 1)` for `MorreySpace G μ 1 lam`. -/
instance MorreySpace.instFactOneLeOne : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩

/-- Canonical witness `Fact ((1 : ℝ) ≤ 2)` for `MorreySpace G μ 2 lam`. -/
instance MorreySpace.instFactOneLeTwo : Fact ((1 : ℝ) ≤ 2) := ⟨one_le_two⟩

section QuotientSpace

variable {X G : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup G]
  {μ : Measure X} {p lam : ℝ}

namespace MorreySpace

/-- Coercion from `MorreySpace G μ p lam` to `X →ₘ[μ] G`. -/
instance instCoeAEEqFun : CoeOut (MorreySpace G μ p lam) (X →ₘ[μ] G) := ⟨Subtype.val⟩

/-- Coercion of an element of `MorreySpace G μ p lam` to a function `X → G` via `AEEqFun`. -/
instance instCoeFun : CoeFun (MorreySpace G μ p lam) (fun _ ↦ X → G) :=
  ⟨fun f ↦ ((f : X →ₘ[μ] G) : X → G)⟩

/-- Coercing a subtype-constructed element of `MorreySpace G μ p lam` to `X → G` yields the
underlying `AEEqFun` representative. -/
@[simp]
theorem coeFn_mk (f : X →ₘ[μ] G) (hf : eMorreySeminorm μ p lam f < ∞) :
    ((⟨f, hf⟩ : MorreySpace G μ p lam) : X → G) = f := rfl

/-- Coercing a subtype-constructed element of `MorreySpace G μ p lam` to `X →ₘ[μ] G` recovers
`f`. -/
theorem coe_mk (f : X →ₘ[μ] G) (hf : eMorreySeminorm μ p lam f < ∞) :
    ((⟨f, hf⟩ : MorreySpace G μ p lam) : X →ₘ[μ] G) = f := rfl

/-- Two elements of `MorreySpace G μ p lam` are equal whenever their representatives agree
`μ`-almost everywhere. -/
@[ext]
theorem ext {f g : MorreySpace G μ p lam} (h : (f : X → G) =ᵐ[μ] (g : X → G)) : f = g :=
  Subtype.ext (AEEqFun.ext h)

/-- Canonical representatives of `MorreySpace G μ p lam` are strongly measurable. -/
@[fun_prop]
protected theorem stronglyMeasurable (f : MorreySpace G μ p lam) : StronglyMeasurable f :=
  (f : X →ₘ[μ] G).stronglyMeasurable

/-- Representatives of `MorreySpace G μ p lam` are `μ`-almost everywhere strongly measurable. -/
@[fun_prop]
protected theorem aestronglyMeasurable (f : MorreySpace G μ p lam) :
    AEStronglyMeasurable f μ :=
  (f : X →ₘ[μ] G).aestronglyMeasurable

/-- Every element of `MorreySpace G μ p lam` has finite extended Morrey seminorm. -/
theorem eMorreySeminorm_lt_top (f : MorreySpace G μ p lam) :
    eMorreySeminorm μ p lam f < ∞ := f.2

/-- The extended Morrey seminorm of any element of `MorreySpace G μ p lam` is not `∞`. -/
theorem eMorreySeminorm_ne_top (f : MorreySpace G μ p lam) :
    eMorreySeminorm μ p lam f ≠ ∞ := f.2.ne

/-- Every element of `MorreySpace G μ p lam` satisfies `MemMorrey μ p lam`. -/
protected theorem memMorrey (f : MorreySpace G μ p lam) : MemMorrey μ p lam f :=
  ⟨f.aestronglyMeasurable, f.eMorreySeminorm_lt_top⟩

/-- Norm on `MorreySpace G μ p lam` given by `(eMorreySeminorm μ p lam f).toReal`. -/
instance instNorm : Norm (MorreySpace G μ p lam) where
  norm f := (eMorreySeminorm μ p lam f).toReal

/-- Nonnegative norm on `MorreySpace G μ p lam`. -/
instance instNNNorm : NNNorm (MorreySpace G μ p lam) where
  nnNorm f := ⟨‖f‖, ENNReal.toReal_nonneg⟩

/-- Definitional unfolding of the norm on `MorreySpace G μ p lam`. -/
theorem norm_def (f : MorreySpace G μ p lam) : ‖f‖ = (eMorreySeminorm μ p lam f).toReal := rfl

/-- Unfolding of the nonnegative norm on `MorreySpace G μ p lam`. -/
theorem nnnorm_def (f : MorreySpace G μ p lam) :
    ‖f‖₊ = (eMorreySeminorm μ p lam f).toNNReal := rfl

/-- The extended norm on `MorreySpace G μ p lam` equals `eMorreySeminorm μ p lam f`. -/
@[simp, grind =]
theorem enorm_def (f : MorreySpace G μ p lam) : ‖f‖ₑ = eMorreySeminorm μ p lam f :=
  ENNReal.coe_toNNReal f.eMorreySeminorm_ne_top

/-- Open-ball representation of the norm on `MorreySpace G μ p lam`. -/
theorem norm_eq_iSup_openBall (f : MorreySpace G μ p lam) :
    ‖f‖ =
      ((⨆ (x : X) (r : ℝ) (_ : 0 < r),
        ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in ball x r, ‖(f : X → G) y‖ₑ ^ p ∂μ) ^
          (1 / p)).toReal := by
  rw [norm_def, eMorreySeminorm_eq_iSup_openBall]

section OneLe

variable [hp : Fact (1 ≤ p)]

variable (G μ p lam) in
/-- Additive subgroup of `X →ₘ[μ] G` consisting of equivalence classes with finite Morrey
seminorm (`1 ≤ p`). -/
def morreyAddSubgroup : AddSubgroup (X →ₘ[μ] G) where
  carrier := {f | eMorreySeminorm μ p lam f < ∞}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, eMorreySeminorm_congr_ae AEEqFun.coeFn_zero,
      eMorreySeminorm_zero (zero_lt_one.trans_le hp.out)]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, eMorreySeminorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact (eMorreySeminorm_add_le hp.out f.aestronglyMeasurable.eNorm
      g.aestronglyMeasurable.eNorm).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)
  neg_mem' {f} hf := by
    rw [Set.mem_ofPred_eq, eMorreySeminorm_congr_ae (AEEqFun.coeFn_neg f)]
    exact (MemMorrey.neg ⟨f.aestronglyMeasurable, hf⟩).eMorreySeminorm_lt_top

/-- Abelian group structure on `MorreySpace G μ p lam` for `1 ≤ p`. -/
instance instAddCommGroup : AddCommGroup (MorreySpace G μ p lam) :=
  (morreyAddSubgroup G μ p lam).toAddCommGroup

/-- `𝕜`-submodule of `X →ₘ[μ] G` consisting of equivalence classes with finite Morrey
seminorm (`1 ≤ p`). -/
def morreySubmoduleAEEqFun (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 G] [NormSMulClass 𝕜 G] :
    Submodule 𝕜 (X →ₘ[μ] G) :=
  { morreyAddSubgroup G μ p lam with
    smul_mem' := fun c f hf ↦ by
      change eMorreySeminorm μ p lam ⇑(c • f) < ∞
      rw [eMorreySeminorm_congr_ae (AEEqFun.coeFn_smul c f),
        eMorreySeminorm_const_smul (zero_lt_one.trans_le hp.out)]
      exact ENNReal.mul_lt_top eNorm_lt_top hf }

/-- `𝕜`-module structure on `MorreySpace G μ p lam` for `1 ≤ p`. -/
instance instModule {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G] [NormSMulClass 𝕜 G] :
    Module 𝕜 (MorreySpace G μ p lam) :=
  (morreySubmoduleAEEqFun (G := G) (μ := μ) (p := p) (lam := lam) 𝕜).module

/-- Commuting scalar actions on `G` descend to `MorreySpace G μ p lam`. -/
instance instSMulCommClass {𝕜 𝕜' : Type*} [NormedRing 𝕜] [NormedRing 𝕜'] [Module 𝕜 G]
    [Module 𝕜' G] [NormSMulClass 𝕜 G] [NormSMulClass 𝕜' G] [SMulCommClass 𝕜 𝕜' G] :
    SMulCommClass 𝕜 𝕜' (MorreySpace G μ p lam) where
  smul_comm c c' f := Subtype.ext <| smul_comm c c' (f : X →ₘ[μ] G)

/-- Scalar tower compatibility on `G` descends to `MorreySpace G μ p lam`. -/
instance instIsScalarTower {𝕜 𝕜' : Type*} [NormedRing 𝕜] [NormedRing 𝕜'] [Module 𝕜 G]
    [Module 𝕜' G] [NormSMulClass 𝕜 G] [NormSMulClass 𝕜' G] [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' G] :
    IsScalarTower 𝕜 𝕜' (MorreySpace G μ p lam) where
  smul_assoc c c' f := Subtype.ext <| smul_assoc c c' (f : X →ₘ[μ] G)

/-- Central scalar action on `G` descends to `MorreySpace G μ p lam`. -/
instance instIsCentralScalar {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G] [Module 𝕜ᵐᵒᵖ G]
    [NormSMulClass 𝕜 G] [NormSMulClass 𝕜ᵐᵒᵖ G] [IsCentralScalar 𝕜 G] :
    IsCentralScalar 𝕜 (MorreySpace G μ p lam) where
  op_smul_eq_smul c f := Subtype.ext <| op_smul_eq_smul c (f : X →ₘ[μ] G)

/-- Representative of `0 : MorreySpace G μ p lam` vanishes `μ`-almost everywhere. -/
theorem coeFn_zero : ⇑(0 : MorreySpace G μ p lam) =ᵐ[μ] 0 :=
  AEEqFun.coeFn_zero

/-- Representative of `f + g` in `MorreySpace G μ p lam` agrees `μ`-almost everywhere with
`⇑f + ⇑g`. -/
theorem coeFn_add (f g : MorreySpace G μ p lam) : ⇑(f + g) =ᵐ[μ] f + g :=
  AEEqFun.coeFn_add _ _

/-- Representative of `-f` in `MorreySpace G μ p lam` agrees `μ`-almost everywhere with `-⇑f`. -/
theorem coeFn_neg (f : MorreySpace G μ p lam) : ⇑(-f) =ᵐ[μ] -f :=
  AEEqFun.coeFn_neg _

/-- Representative of `f - g` in `MorreySpace G μ p lam` agrees `μ`-almost everywhere with
`⇑f - ⇑g`. -/
theorem coeFn_sub (f g : MorreySpace G μ p lam) : ⇑(f - g) =ᵐ[μ] f - g :=
  AEEqFun.coeFn_sub _ _

/-- Representative of `c • f` in `MorreySpace G μ p lam` agrees `μ`-almost everywhere with
`c • ⇑f`. -/
theorem coeFn_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G] [NormSMulClass 𝕜 G]
    (c : 𝕜) (f : MorreySpace G μ p lam) : ⇑(c • f) =ᵐ[μ] c • ⇑f :=
  AEEqFun.coeFn_smul c (f : X →ₘ[μ] G)

/-- Representative of a finite sum in `MorreySpace G μ p lam` agrees `μ`-almost everywhere with the
pointwise finite sum. -/
theorem coeFn_finsetSum {ι : Type*} (s : Finset ι) (f : ι → MorreySpace G μ p lam) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, ⇑(f i) := by
  have hcoe : ((∑ i ∈ s, f i : MorreySpace G μ p lam) : X →ₘ[μ] G) =
      ∑ i ∈ s, (f i : X →ₘ[μ] G) :=
    map_sum (morreyAddSubgroup G μ p lam).subtype f s
  exact hcoe ▸ AEEqFun.coeFn_finsetSum s (fun i ↦ (f i : X →ₘ[μ] G))

/-- An element of `MorreySpace G μ p lam` is `0` if and only if its representative vanishes
`μ`-almost everywhere. -/
theorem eq_zero_iff_ae_eq_zero {f : MorreySpace G μ p lam} :
    f = 0 ↔ (f : X → G) =ᵐ[μ] 0 := by
  rw [MorreySpace.ext_iff]
  exact EventuallyEq.congr_right coeFn_zero

/-- Vanishing of `eMorreySeminorm` forces `μ`-almost everywhere vanishing for `1 ≤ p`. -/
private lemma ae_eq_zero_of_eMorreySeminorm_eq_zero {f : MorreySpace G μ p lam}
    (hf : eMorreySeminorm μ p lam f = 0) : (f : X → G) =ᵐ[μ] 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have hpow : eMorreySeminormPow μ p lam f = 0 := by
      rw [← eMorreySeminorm_rpow_eq hp0, hf, ENNReal.zero_rpow_of_pos hp0]
    have hballs : ∀ N : ℕ, ∀ᵐ y ∂μ.restrict (closedBall x₀ ((N : ℝ) + 1)),
        (f : X → G) y = 0 := fun N ↦ by
      have hR : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hle := (le_eMorreySeminormPow (μ := μ) (p := p) (lam := lam) (f := (f : X → G))
        x₀ hR).trans_eq hpow
      have hr_ne0 : ENNReal.ofReal (((N : ℝ) + 1) ^ (-lam)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)).ne'
      have hint0 : ∫⁻ y in closedBall x₀ ((N : ℝ) + 1), ‖(f : X → G) y‖ₑ ^ p ∂μ = 0 :=
        (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle)).resolve_left hr_ne0
      have hae0 := (lintegral_eq_zero_iff (f.stronglyMeasurable.eNorm.pow_const p)).mp hint0
      filter_upwards [hae0] with y hy
      exact eNorm_eq_zero.mp
        ((ENNReal.rpow_eq_zero_iff.mp hy).resolve_right (fun h ↦ (not_lt_of_gt hp0) h.2)).1
    have h := (ae_restrict_iUnion_iff (fun N : ℕ ↦ closedBall x₀ ((N : ℝ) + 1)) _).mpr hballs
    rwa [iUnion_closedBall_nat_succ x₀, Measure.restrict_univ] at h
  · have : IsEmpty X := not_nonempty_iff.mp hX
    exact .of_forall fun x ↦ IsEmpty.elim ‹IsEmpty X› x

/-- `MorreySpace G μ p lam` is a normed abelian group for `1 ≤ p`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (MorreySpace G μ p lam) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := (norm : MorreySpace G μ p lam → ℝ)
      map_zero' := by
        rw [norm_def, eMorreySeminorm_congr_ae coeFn_zero,
          eMorreySeminorm_zero (zero_lt_one.trans_le hp.out), ENNReal.toReal_zero]
      neg' := fun f ↦ by
        rw [norm_def, norm_def, eMorreySeminorm_congr_ae (coeFn_neg f), eMorreySeminorm_def,
          Pi.neg_def, eMorreySeminormPow_congr_ae_enorm (g := ⇑f)
            (.of_forall fun y ↦ eNorm_neg ((f : X → G) y)),
          ← eMorreySeminorm_def]
      add_le' := fun f g ↦ by
        rw [norm_def, norm_def, norm_def, eMorreySeminorm_congr_ae (coeFn_add f g),
          ← ENNReal.toReal_add f.eMorreySeminorm_ne_top g.eMorreySeminorm_ne_top]
        exact ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨f.eMorreySeminorm_ne_top, g.eMorreySeminorm_ne_top⟩)
          (eMorreySeminorm_add_le hp.out f.aestronglyMeasurable.eNorm
            g.aestronglyMeasurable.eNorm)
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        rw [norm_def, ENNReal.toReal_eq_zero_iff] at hf
        exact eq_zero_iff_ae_eq_zero.mpr
          (ae_eq_zero_of_eMorreySeminorm_eq_zero (hf.resolve_right f.eMorreySeminorm_ne_top)) }

/-- Exact scalar norm compatibility on `MorreySpace G μ p lam` for `1 ≤ p`. -/
instance instNormSMulClass {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G] [NormSMulClass 𝕜 G] :
    NormSMulClass 𝕜 (MorreySpace G μ p lam) where
  norm_smul c f := by
    change (eMorreySeminorm μ p lam ⇑(c • f)).toReal =
      ‖c‖ * (eMorreySeminorm μ p lam ⇑f).toReal
    rw [eMorreySeminorm_congr_ae (coeFn_smul c f),
      eMorreySeminorm_const_smul (zero_lt_one.trans_le hp.out), ENNReal.toReal_mul, toReal_eNorm]

/-- `MorreySpace G μ p lam` is a normed `𝕜`-vector space for any normed field `𝕜` and `1 ≤ p`
(in particular a `NormedSpace ℝ` when `[NormedSpace ℝ G]`). -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 G] :
    NormedSpace 𝕜 (MorreySpace G μ p lam) where
  norm_smul_le c f := (norm_smul c f).le

end OneLe

end MorreySpace

/-- Construct an element of `MorreySpace G μ p lam` from a function satisfying
`MemMorrey μ p lam f`. -/
def MemMorrey.toMorreySpace {f : X → G} (hf : MemMorrey μ p lam f) : MorreySpace G μ p lam :=
  ⟨AEEqFun.mk f hf.aestronglyMeasurable, by
    rw [eMorreySeminorm_congr_ae (AEEqFun.coeFn_mk f hf.aestronglyMeasurable)]
    exact hf.eMorreySeminorm_lt_top⟩

/-- The canonical representative of `hf.toMorreySpace` agrees `μ`-almost everywhere with `f`. -/
theorem MemMorrey.coeFn_toMorreySpace {f : X → G} (hf : MemMorrey μ p lam f) :
    ⇑hf.toMorreySpace =ᵐ[μ] f :=
  AEEqFun.coeFn_mk f hf.aestronglyMeasurable

/-- `eMorreySeminorm` of the representative of `hf.toMorreySpace` equals that of `f`. -/
@[simp, grind =]
theorem MemMorrey.eMorreySeminorm_toMorreySpace {f : X → G} (hf : MemMorrey μ p lam f) :
    eMorreySeminorm μ p lam ⇑hf.toMorreySpace = eMorreySeminorm μ p lam f :=
  eMorreySeminorm_congr_ae hf.coeFn_toMorreySpace

/-- Norm of `hf.toMorreySpace` in `MorreySpace G μ p lam`. -/
@[simp, grind =]
theorem MemMorrey.norm_toMorreySpace {f : X → G} (hf : MemMorrey μ p lam f) :
    ‖hf.toMorreySpace‖ = (eMorreySeminorm μ p lam f).toReal := by
  rw [MorreySpace.norm_def, hf.eMorreySeminorm_toMorreySpace]

/-- Extended norm of `hf.toMorreySpace` in `MorreySpace G μ p lam`. -/
@[grind =]
theorem MemMorrey.enorm_toMorreySpace {f : X → G} (hf : MemMorrey μ p lam f) :
    ‖hf.toMorreySpace‖ₑ = eMorreySeminorm μ p lam f := by
  rw [MorreySpace.enorm_def, hf.eMorreySeminorm_toMorreySpace]

/-- Two `MemMorrey` functions define the same element of `MorreySpace G μ p lam` if and only if
they agree `μ`-almost everywhere. -/
@[simp]
theorem MemMorrey.toMorreySpace_eq_iff {f g : X → G} (hf : MemMorrey μ p lam f)
    (hg : MemMorrey μ p lam g) :
    hf.toMorreySpace = hg.toMorreySpace ↔ f =ᵐ[μ] g :=
  ⟨fun h ↦ hf.coeFn_toMorreySpace.symm.trans
    ((MorreySpace.ext_iff.mp h).trans hg.coeFn_toMorreySpace),
    fun h ↦ MorreySpace.ext (hf.coeFn_toMorreySpace.trans (h.trans hg.coeFn_toMorreySpace.symm))⟩

/-- Rebuilding an element of `MorreySpace G μ p lam` from its representative recovers the
element. -/
@[simp]
theorem MorreySpace.toMorreySpace_coeFn (f : MorreySpace G μ p lam) :
    (MorreySpace.memMorrey f).toMorreySpace = f :=
  MorreySpace.ext (MorreySpace.memMorrey f).coeFn_toMorreySpace

end QuotientSpace

/-! ### 3. Riesz–Fischer Completeness of `MorreySpace` (`thm:ha-morrey-banach`) -/

section Completeness

variable {X G : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup G]
  {μ : Measure X} {p lam : ℝ}

/-- Countable Minkowski subadditivity of `eMorreySeminorm` for measurable `ℝ≥0∞`-valued series
(`1 ≤ p`). -/
private lemma eMorreySeminorm_tsum_le (hp : 1 ≤ p) {w : ℕ → X → ℝ≥0∞}
    (hw : ∀ k, Measurable (w k)) :
    eMorreySeminorm μ p lam (fun y ↦ ∑' k, w k y) ≤ ∑' k, eMorreySeminorm μ p lam (w k) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpart : ∀ N : ℕ, eMorreySeminorm μ p lam (fun y ↦ ∑ k ∈ Finset.range N, w k y) ≤
      ∑ k ∈ Finset.range N, eMorreySeminorm μ p lam (w k) := fun N ↦ by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact (eMorreySeminorm_zero (G := ℝ≥0∞) hp0 μ lam).le
    | succ N ih =>
      have hmeasN : AEMeasurable (fun y ↦ ‖∑ k ∈ Finset.range N, w k y‖ₑ) μ := by
        simpa using (Finset.measurable_sum (Finset.range N) fun k _ ↦ hw k).aemeasurable
      have hmeasLast : AEMeasurable (fun y ↦ ‖w N y‖ₑ) μ := by
        simpa using (hw N).aemeasurable
      have hfun : (fun y ↦ ∑ k ∈ Finset.range (N + 1), w k y) =
          (fun y ↦ ∑ k ∈ Finset.range N, w k y) + w N :=
        funext fun y ↦ Finset.sum_range_succ (fun k ↦ w k y) N
      rw [hfun, Finset.sum_range_succ]
      exact (eMorreySeminorm_add_le hp hmeasN hmeasLast).trans (add_le_add ih le_rfl)
  rw [← ENNReal.rpow_le_rpow_iff hp0, eMorreySeminorm_rpow_eq hp0]
  refine eMorreySeminormPow_le_iff.mpr fun x r hr ↦ ?_
  have hsup_eq : ∫⁻ y in closedBall x r, ‖∑' k, w k y‖ₑ ^ p ∂μ =
      ⨆ N : ℕ, ∫⁻ y in closedBall x r, (∑ k ∈ Finset.range N, w k y) ^ p ∂μ := by
    have hpt : (fun y ↦ ‖∑' k, w k y‖ₑ ^ p) =
        fun y ↦ ⨆ N : ℕ, (∑ k ∈ Finset.range N, w k y) ^ p := funext fun y ↦ by
      rw [eNorm_eq_self, ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos hp0]
    rw [hpt, lintegral_iSup (fun N ↦ (Finset.measurable_sum _ fun k _ ↦ hw k).pow_const p)
      (fun i j hij y ↦ ENNReal.rpow_le_rpow
        (Finset.sum_le_sum_of_subset (Finset.range_mono hij)) hp0.le)]
  rw [hsup_eq, ENNReal.mul_iSup]
  refine iSup_le fun N ↦ ?_
  have hleN : ENNReal.ofReal (r ^ (-lam)) *
      ∫⁻ y in closedBall x r, (∑ k ∈ Finset.range N, w k y) ^ p ∂μ ≤
        eMorreySeminormPow μ p lam (fun y ↦ ∑ k ∈ Finset.range N, w k y) := by
    simpa only [eNorm_eq_self] using
      le_eMorreySeminormPow (μ := μ) (p := p) (lam := lam)
        (f := fun y ↦ ∑ k ∈ Finset.range N, w k y) x hr
  exact hleN.trans <| (eMorreySeminorm_rpow_eq hp0 μ lam _).symm.trans_le <|
    ENNReal.rpow_le_rpow ((hpart N).trans (sum_le_tsum (Finset.range N))) hp0.le

/-- **Riesz–Fischer completeness of Morrey spaces**: for any complete normed group `G` and
`1 ≤ p`, `MorreySpace G μ p lam` is a Banach space over any pseudometric measure space `(X, μ)`. -/
instance MorreySpace.instCompleteSpace [CompleteSpace G] [hp : Fact (1 ≤ p)] :
    CompleteSpace (MorreySpace G μ p lam) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  refine Metric.complete_of_convergent_controlled_sequences (fun n ↦ (1 / 2 : ℝ) ^ n)
    (fun n ↦ by positivity) fun x hx ↦ ?_
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    let u : ℕ → MorreySpace G μ p lam := fun n ↦ x (n + 1) - x n
    have hu_enorm : ∀ n : ℕ, ‖u n‖ₑ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun n ↦ by
      have h := hx n (n + 1) n (Nat.le_succ n) le_rfl
      rw [dist_eq_norm] at h
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal h.le
    have htail_sum : ∀ M : ℕ, ∑' k : ℕ, ‖u (M + k)‖ₑ ≤
        ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ M) := fun M ↦ by
      have hsum_real : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (M + k)) (2 * (1 / 2 : ℝ) ^ M) := by
        simpa [pow_add, mul_comm] using hasSum_geometric_two.mul_left ((1 / 2 : ℝ) ^ M)
      calc ∑' k : ℕ, ‖u (M + k)‖ₑ
        _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (M + k)) :=
            tsum_le_tsum fun k ↦ hu_enorm (M + k)
        _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ M) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real.summable,
              hsum_real.tsum_eq]
    have hw_meas : ∀ k : ℕ, Measurable fun y ↦ ‖(u k : X → G) y‖ₑ :=
      fun k ↦ (u k).stronglyMeasurable.eNorm
    have h_enorm_eq : ∀ k : ℕ,
        eMorreySeminorm μ p lam (fun y ↦ ‖(u k : X → G) y‖ₑ) = ‖u k‖ₑ := fun k ↦
      (eMorreySeminorm_enorm μ p lam ⇑(u k)).trans (MorreySpace.enorm_def (u k)).symm
    have htot_le : eMorreySeminorm μ p lam (fun y ↦ ∑' k : ℕ, ‖(u k : X → G) y‖ₑ) < ∞ := by
      refine (eMorreySeminorm_tsum_le hp.out hw_meas).trans_lt ?_
      simp_rw [h_enorm_eq]
      have h0 : ∑' k : ℕ, ‖u k‖ₑ ≤ ENNReal.ofReal 2 := by simpa using htail_sum 0
      exact h0.trans_lt ENNReal.ofReal_lt_top
    have hpow_lt : eMorreySeminormPow μ p lam (fun y ↦ ∑' k : ℕ, ‖(u k : X → G) y‖ₑ) < ∞ := by
      rw [← eMorreySeminorm_rpow_eq hp0]
      exact ENNReal.rpow_lt_top_of_nonneg hp0.le htot_le.ne
    have hae_fin : ∀ᵐ y ∂μ, (∑' k : ℕ, ‖(u k : X → G) y‖ₑ) < ∞ := by
      have hballs : ∀ N : ℕ, ∀ᵐ y ∂μ.restrict (closedBall x₀ ((N : ℝ) + 1)),
          (∑' k : ℕ, ‖(u k : X → G) y‖ₑ) < ∞ := fun N ↦ by
        have hR : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hle := (le_eMorreySeminormPow (μ := μ) (p := p) (lam := lam)
          (f := fun y ↦ ∑' k : ℕ, ‖(u k : X → G) y‖ₑ) x₀ hR).trans_lt hpow_lt
        have hr_ne0 : ENNReal.ofReal (((N : ℝ) + 1) ^ (-lam)) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)).ne'
        have hint_lt : ∫⁻ y in closedBall x₀ ((N : ℝ) + 1),
            ‖∑' k : ℕ, ‖(u k : X → G) y‖ₑ‖ₑ ^ p ∂μ < ∞ := by
          by_contra htop
          rw [eq_top_iff.mpr (not_lt.mp htop), ENNReal.mul_top hr_ne0] at hle
          exact lt_irrefl _ hle
        have hmeas_tsum : Measurable fun y ↦ ‖∑' k : ℕ, ‖(u k : X → G) y‖ₑ‖ₑ ^ p := by
          have htsum_eq : (fun y ↦ ‖∑' k : ℕ, ‖(u k : X → G) y‖ₑ‖ₑ ^ p) =
              fun y ↦ (⨆ M : ℕ, ∑ k ∈ Finset.range M, ‖(u k : X → G) y‖ₑ) ^ p :=
            funext fun y ↦ by rw [eNorm_eq_self, ENNReal.tsum_eq_iSup_nat]
          exact htsum_eq ▸
            (Measurable.iSup fun M ↦ Finset.measurable_sum _ fun k _ ↦ hw_meas k).pow_const p
        filter_upwards [ae_lt_top hmeas_tsum hint_lt.ne] with y hy
        by_contra htop
        rw [eNorm_eq_self, eq_top_iff.mpr (not_lt.mp htop), ENNReal.top_rpow_of_pos hp0] at hy
        exact lt_irrefl _ hy
      have h := (ae_restrict_iUnion_iff (fun N : ℕ ↦ closedBall x₀ ((N : ℝ) + 1)) _).mpr hballs
      rwa [iUnion_closedBall_nat_succ x₀, Measure.restrict_univ] at h
    have hae_summable_norm : ∀ᵐ y ∂μ, Summable (fun k : ℕ ↦ ‖(u k : X → G) y‖) := by
      filter_upwards [hae_fin] with y hy
      simp only [eNorm_eq_nnNorm] at hy
      exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hy.ne)
    have hae_summable : ∀ᵐ y ∂μ, Summable (fun k : ℕ ↦ (u k : X → G) y) :=
      hae_summable_norm.mono fun _ h ↦ h.of_norm
    let v : X → G := fun y ↦ (x 0 : X → G) y + ∑' k : ℕ, (u k : X → G) y
    have hv_meas : AEStronglyMeasurable v μ :=
      (x 0).aestronglyMeasurable.add <| aestronglyMeasurable_of_tendsto_ae atTop
        (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (u k).aestronglyMeasurable)
        (hae_summable.mono fun _ hy ↦ hy.hasSum.tendsto_sum_nat)
    have hae_diff : ∀ M : ℕ, ∀ᵐ y ∂μ,
        ‖(v - ⇑(x M)) y‖ₑ ≤ ∑' k : ℕ, ‖(u (M + k) : X → G) y‖ₑ := fun M ↦ by
      have hsum : x M - x 0 = ∑ k ∈ Finset.range M, u k := by
        induction M with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, ← ih]; simp [u]
      filter_upwards [MorreySpace.coeFn_sub (x M) (x 0),
        MorreySpace.coeFn_finsetSum (Finset.range M) u, MorreySpace.ext_iff.mp hsum,
        hae_summable] with y h1 h2 h3 h4
      simp only [Pi.sub_apply, Finset.sum_apply] at h1 h2 ⊢
      have heq : v y - (x M : X → G) y = ∑' k : ℕ, (u (k + M) : X → G) y := by
        rw [show v y - (x M : X → G) y = (∑' k : ℕ, (u k : X → G) y) -
            ((x M : X → G) y - (x 0 : X → G) y) by dsimp only [v]; abel,
          ← h1, h3, h2, ← h4.sum_add_tsum_nat_add M, add_sub_cancel_left]
      rw [heq]
      simpa only [add_comm _ M] using eNorm_tsum_le_tsum_eNorm (f := fun k ↦ (u (k + M) : X → G) y)
    have htail_morrey : ∀ M : ℕ,
        eMorreySeminorm μ p lam (v - ⇑(x M)) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ M) := fun M ↦ by
      have hae_enorm : ∀ᵐ y ∂μ,
          ‖(v - ⇑(x M)) y‖ₑ ≤ ‖(fun z ↦ ∑' k : ℕ, ‖(u (M + k) : X → G) z‖ₑ) y‖ₑ := by
        simpa only [eNorm_eq_self] using hae_diff M
      refine (eMorreySeminorm_mono_ae hp0 hae_enorm).trans ?_
      refine (eMorreySeminorm_tsum_le hp.out fun k ↦ hw_meas (M + k)).trans ?_
      simp_rw [h_enorm_eq]
      exact htail_sum M
    have hv_mem : MemMorrey μ p lam v := by
      refine ⟨hv_meas, ?_⟩
      have hv_split : v = (v - ⇑(x 0)) + ⇑(x 0) := (sub_add_cancel v ⇑(x 0)).symm
      rw [hv_split]
      exact (eMorreySeminorm_add_le hp.out (hv_meas.sub (x 0).aestronglyMeasurable).eNorm
        (x 0).aestronglyMeasurable.eNorm).trans_lt
        (ENNReal.add_lt_top.mpr ⟨(htail_morrey 0).trans_lt ENNReal.ofReal_lt_top,
          (x 0).eMorreySeminorm_lt_top⟩)
    refine ⟨hv_mem.toMorreySpace, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    have hdist_le : ∀ M : ℕ, dist (x M) hv_mem.toMorreySpace ≤ 2 * (1 / 2 : ℝ) ^ M := fun M ↦ by
      rw [dist_comm, dist_eq_norm, MorreySpace.norm_def]
      have hcongr : eMorreySeminorm μ p lam ⇑(hv_mem.toMorreySpace - x M) =
          eMorreySeminorm μ p lam (v - ⇑(x M)) :=
        eMorreySeminorm_congr_ae <| (MorreySpace.coeFn_sub _ _).trans
          (hv_mem.coeFn_toMorreySpace.sub .rfl)
      rw [hcongr]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail_morrey M)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hzero_lim : Tendsto (fun M : ℕ ↦ 2 * (1 / 2 : ℝ) ^ M) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by positivity) (by norm_num)).const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero_lim
      (fun _ ↦ dist_nonneg) hdist_le
  · have : IsEmpty X := not_nonempty_iff.mp hX
    refine ⟨0, tendsto_const_nhds.congr fun n ↦ ?_⟩
    exact MorreySpace.ext (.of_forall fun y ↦ IsEmpty.elim ‹IsEmpty X› y)

end Completeness

/-! ### 4. `p = 1` Norm Criterion, Local Integrability, and `(ℝ, volume)` Benchmark -/

section NormLeIffOne

variable {X G : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup G]
  {μ : Measure X} {lam : ℝ}

/-- At `p = 1`, for `0 ≤ C` and `f : MorreySpace G μ 1 lam`, the Morrey norm bound `‖f‖ ≤ C` is
equivalent to the uniform open-ball Bochner integral bound
`∀ x r, 0 < r → r ^ (-lam) * ∫ y in ball x r, ‖f y‖ ∂μ ≤ C`. -/
theorem MorreySpace.norm_le_iff_of_one {C : ℝ} (hC : 0 ≤ C) (f : MorreySpace G μ 1 lam) :
    ‖f‖ ≤ C ↔
      ∀ (x : X) (r : ℝ), 0 < r →
        r ^ (-lam) * (∫ y in ball x r, ‖(f : X → G) y‖ ∂μ) ≤ C := by
  rw [MorreySpace.norm_def, ← ENNReal.le_ofReal_iff_toReal_le f.eMorreySeminorm_ne_top hC,
    eMorreySeminorm_eq_iSup_openBall, div_one, ENNReal.rpow_one, iSup_le_iff]
  refine forall_congr' fun x ↦ ?_
  rw [iSup_le_iff]
  refine forall_congr' fun r ↦ ?_
  rw [iSup_le_iff]
  refine forall_congr' fun hr ↦ ?_
  have hint_lt : ∫⁻ y in ball x r, ‖(f : X → G) y‖ₑ ∂μ < ∞ := by
    have hle : ENNReal.ofReal (r ^ (-lam)) * ∫⁻ y in ball x r, ‖(f : X → G) y‖ₑ ∂μ ≤
        eMorreySeminorm μ 1 lam f := by
      have h1 : ∫⁻ y in ball x r, ‖(f : X → G) y‖ₑ ∂μ ≤
          ∫⁻ y in closedBall x r, ‖(f : X → G) y‖ₑ ^ (1 : ℝ) ∂μ :=
        (lintegral_mono_set ball_subset_closedBall).trans_eq
          (lintegral_congr fun y ↦ (ENNReal.rpow_one ‖(f : X → G) y‖ₑ).symm)
      refine (mul_le_mul_right h1 _).trans ?_
      simpa [eMorreySeminorm_def] using
        le_eMorreySeminormPow (μ := μ) (p := 1) (lam := lam) (f := (f : X → G)) x hr
    have hr_ne0 : ENNReal.ofReal (r ^ (-lam)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
    have hlt := hle.trans_lt f.eMorreySeminorm_lt_top
    by_contra htop
    rw [eq_top_iff.mpr (not_lt.mp htop), ENNReal.mul_top hr_ne0] at hlt
    exact lt_irrefl _ hlt
  have hint_on : IntegrableOn (f : X → G) (ball x r) μ :=
    ⟨f.aestronglyMeasurable.restrict, hint_lt⟩
  have hl_eq : (∫⁻ y in ball x r, ‖(f : X → G) y‖ₑ ^ (1 : ℝ) ∂μ) =
      ENNReal.ofReal (∫ y in ball x r, ‖(f : X → G) y‖ ∂μ) := by
    simp only [ENNReal.rpow_one]
    exact (ofReal_integral_norm_eq_lintegral_eNorm hint_on).symm
  rw [hl_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ENNReal.ofReal_le_ofReal_iff hC]

end NormLeIffOne

section LocallyIntegrable

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p lam : ℝ}

/-- On a finite-dimensional real normed space with additive Haar measure `μ`, every
`f ∈ ℳ^{p, λ}(E, G; μ)` (`1 ≤ p`) is locally integrable. -/
theorem MemMorrey.locallyIntegrable (hp : 1 ≤ p) {f : E → G}
    (hf : MemMorrey μ p lam f) : LocallyIntegrable f μ := fun x ↦ by
  refine ⟨closedBall x 1, closedBall_mem_nhds x one_pos, hf.aestronglyMeasurable.restrict,
    hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  refine (setLIntegral_closedBall_le_morrey (lam := lam) μ hp f x one_pos).trans_lt ?_
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top) hf.eMorreySeminorm_lt_top
  exact ENNReal.rpow_lt_top_of_nonneg
    (sub_nonneg.mpr (div_le_one_of_le₀ hp (zero_lt_one.trans_le hp).le))
    measure_closedBall_lt_top.ne

/-- On a finite-dimensional real normed space with additive Haar measure `μ`, every element of
`MorreySpace G μ p lam` (`1 ≤ p`) is locally integrable. -/
theorem MorreySpace.locallyIntegrable [hp : Fact (1 ≤ p)] (f : MorreySpace G μ p lam) :
    LocallyIntegrable f μ :=
  (MorreySpace.memMorrey f).locallyIntegrable hp.out

end LocallyIntegrable

section Benchmark

/-- On `(ℝ, volume)`, the constant function `fun _ : ℝ ↦ (1 : ℂ)` has extended Morrey seminorm
`eMorreySeminorm volume 1 1 = 2`. -/
theorem eMorreySeminorm_const_one_real :
    eMorreySeminorm (volume : Measure ℝ) 1 1 (fun _ : ℝ ↦ (1 : ℂ)) = 2 := by
  have h1 : (finrank ℝ ℝ : ℝ) = 1 := by simp
  nth_rw 2 [← h1]
  rw [eMorreySeminorm_finrank_eq_eLpNorm_top volume le_rfl aestronglyMeasurable_const]
  have hball : (volume : Measure ℝ) (closedBall (0 : ℝ) 1) = 2 := by
    rw [Real.volume_closedBall]
    norm_num
  have htop : eLpNorm (fun _ : ℝ ↦ (1 : ℂ)) ⊤ (volume : Measure ℝ) = 1 := by
    simpa [NeZero.ne (volume : Measure ℝ)] using
      eLpNorm_const (1 : ℂ) (p := ⊤) (μ := (volume : Measure ℝ))
  rw [hball, div_one, ENNReal.rpow_one, htop, mul_one]

/-- The constant function `fun _ : ℝ ↦ (1 : ℂ)` belongs to `ℳ^{1, 1}(ℝ, ℂ; volume)`. -/
theorem memMorrey_const_one_real :
    MemMorrey (volume : Measure ℝ) 1 1 (fun _ : ℝ ↦ (1 : ℂ)) :=
  ⟨aestronglyMeasurable_const, by rw [eMorreySeminorm_const_one_real]; norm_num⟩

/-- Non-vacuity and separation witness on `(ℝ, volume)`: the constant function
`fun _ : ℝ ↦ (1 : ℂ)` lies in `ℳ^{1, 1}(ℝ, ℂ; volume)` with `MorreySpace` norm equal to `2`,
while failing to belong to `L^1(ℝ)` (`Integrable`) or `L^2(ℝ)` (`MemLp · 2`). -/
theorem memMorrey_const_one_real_and_norm_eq_two :
    MemMorrey (volume : Measure ℝ) 1 1 (fun _ : ℝ ↦ (1 : ℂ)) ∧
    ¬ Integrable (fun _ : ℝ ↦ (1 : ℂ)) volume ∧
    ¬ MemLp (fun _ : ℝ ↦ (1 : ℂ)) 2 volume ∧
    ‖memMorrey_const_one_real.toMorreySpace‖ = 2 := by
  refine ⟨memMorrey_const_one_real, ?_, ?_, ?_⟩
  · rw [integrable_const_iff]
    rintro (h0 | hfin)
    · exact one_ne_zero h0
    · exact absurd hfin.measure_univ_lt_top (by simp)
  · rw [memLp_const_iff (by norm_num) (by norm_num)]
    simp
  · rw [MemMorrey.norm_toMorreySpace, eMorreySeminorm_const_one_real]
    norm_num

end Benchmark

end MeasureTheory
