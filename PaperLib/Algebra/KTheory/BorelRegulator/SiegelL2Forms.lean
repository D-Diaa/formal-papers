/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.CartanH1Inversion
public import PaperLib.Algebra.KTheory.BorelRegulator.ConeKernel
public import PaperLib.Algebra.KTheory.GarlandSiegel.BochnerProductCohomology

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smoothed Simplicial Homotopy and Closed Equivariant `2`-Forms on the Siegel Cone

Builds on `ConeKernel`, `CartanH1Inversion`, and `BochnerProductCohomology` under standard Lean
axioms (`[propext, Classical.choice, Quot.sound]`) to smooth any continuous unitary Hilbert
`2`-cocycle `γ` on `SL(N, 𝕜)` into:

1. A `C^∞` scale-invariant equivariant simplicial `2`-cocycle `smoothCNorm` on
   `posDefCone 𝕜 N ^ 3` vanishing on both diagonals, together with a continuous equivariant
   two-term simplicial prism `simplicialPrism` satisfying
   `δ (simplicialPrism) = homCoc - smoothCNorm`.
2. A `C^∞` `1`-form `coneOneForm` and closed, scale-invariant, radial-vanishing, equivariant
   `2`-form `coneTwoForm` on `posDefCone 𝕜 N`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.CartanHodgeComplex
open PaperLib.Algebra.KTheory.BorelRegulator.CartanH1Inversion
open PaperLib.Algebra.KTheory.BorelRegulator.ConeKernel
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerProductCohomology
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open scoped BigOperators ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace Matrix
  NNReal
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CartanHodgeComplex.CartanCochain
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie

namespace PaperLib.Algebra.KTheory.BorelRegulator.SiegelL2Forms

section SmoothedCocycle

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
variable {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}

private lemma hcs_prod2 {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space α] [T2Space β] {f : α → ℝ} {g : β → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun p : α × β ↦ f p.1 * g p.2) :=
  HasCompactSupport.of_support_subset_isCompact (hf.isCompact.prod hg.isCompact) fun p hp ↦
    ⟨by by_contra h; exact hp (by simp [(notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds]),
     by by_contra h; exact hp (by simp [(notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds])⟩

private lemma hcs_const_mul {α : Type*} [TopologicalSpace α] [T2Space α] (c : ℝ) {f : α → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ c * f x) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact fun x hx ↦ by
    by_contra h; exact hx (by simp [(notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds])

/-- Homogeneous `2`-cocycle `homCoc ρ γ g₀ g₁ g₂ = ρ g₀ (γ (g₀⁻¹ g₁, g₁⁻¹ g₂))`
(`\label{def:br-slf-homcoc}`). -/
@[expose]
def homCoc (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (g₀ g₁ g₂ : Matrix.SpecialLinearGroup (Fin N) 𝕜) : W :=
  ρ g₀ (γ (g₀⁻¹ * g₁, g₁⁻¹ * g₂))

omit [CompleteSpace W] in
@[simp]
theorem homCoc_one_left
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    homCoc ρ γ 1 g₁ g₂ = γ (g₁, g₁⁻¹ * g₂) := by
  unfold homCoc
  simp

omit [CompleteSpace W] in
theorem homCoc_equiv (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (g g₀ g₁ g₂ : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    homCoc ρ γ (g * g₀) (g * g₁) (g * g₂) = ρ g (homCoc ρ γ g₀ g₁ g₂) := by
  unfold homCoc
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, mul_inv_rev, mul_assoc, inv_mul_cancel_left,
    rep_mul_apply]

omit [CompleteSpace W] in
theorem homCoc_cocycle {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 → W} (hγ : IsRepCocycle ρ γ)
    (g₀ g₁ g₂ g₃ : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    homCoc ρ γ g₁ g₂ g₃ - homCoc ρ γ g₀ g₂ g₃ +
      homCoc ρ γ g₀ g₁ g₃ - homCoc ρ γ g₀ g₁ g₂ = 0 := by
  unfold homCoc
  have hc := hγ (g₀⁻¹ * g₁) (g₁⁻¹ * g₂) (g₂⁻¹ * g₃)
  have h1 : (g₀⁻¹ * g₁) * (g₁⁻¹ * g₂) = g₀⁻¹ * g₂ := by group
  have h2 : (g₁⁻¹ * g₂) * (g₂⁻¹ * g₃) = g₁⁻¹ * g₃ := by group
  rw [h1, h2] at hc
  have h3 := congrArg (ρ g₀) hc
  simp only [map_sub, map_add, map_zero, ← rep_mul_apply] at h3
  have h4 : g₀ * (g₀⁻¹ * g₁) = g₁ := by group
  rw [h4] at h3; exact h3

omit [CompleteSpace W] in
theorem continuous_homCoc (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ : Continuous γ) :
    Continuous (fun t : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      homCoc ρ γ t.1 t.2.1 t.2.2) := by
  unfold homCoc
  have harg : Continuous (fun t : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      (t.1⁻¹ * t.2.1, t.2.1⁻¹ * t.2.2)) :=
    ((continuous_inv.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_inv.comp (continuous_fst.comp continuous_snd)).mul
        (continuous_snd.comp continuous_snd))
  exact hsc.continuous_comp continuous_fst (hγ.comp harg)

/-- Smoothed triple-integral simplicial `2`-cochain `smoothC` on `posDefCone 𝕜 N`
(`\label{def:br-slf-smoothc}`). -/
def smoothC [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (P₀ P₁ P₂ : HermSpace 𝕜 N) : W :=
  ∫ y : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜,
    (coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) •
      homCoc ρ γ y.1 y.2.1 y.2.2 ∂(μ.prod (μ.prod μ))

/-- Normalized smooth simplicial `2`-cocycle `smoothCNorm P₀ P₁ P₂`
(`\label{def:br-slf-smoothc}`). -/
def smoothCNorm [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (P₀ P₁ P₂ : HermSpace 𝕜 N) : W :=
  smoothC μ ρ γ P₀ P₁ P₂ - smoothC μ ρ γ P₁ P₁ P₁

omit [CompleteSpace W] in
theorem contDiffOn_smoothC (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun P : HermSpace 𝕜 N × HermSpace 𝕜 N × HermSpace 𝕜 N ↦ smoothC μ ρ γ P.1 P.2.1 P.2.2)
      (posDefCone 𝕜 N ×ˢ (posDefCone 𝕜 N ×ˢ posDefCone 𝕜 N)) := by
  let I₀ := ∫ z : Matrix.SpecialLinearGroup (Fin N) 𝕜, coneBump (hermOne : HermSpace 𝕜 N) z ∂μ
  let M := (MatPi 𝕜 N × MatPi 𝕜 N) × (MatPi 𝕜 N × MatPi 𝕜 N) × (MatPi 𝕜 N × MatPi 𝕜 N)
  let K : (HermSpace 𝕜 N × HermSpace 𝕜 N × HermSpace 𝕜 N) → M → ℝ := fun P m ↦
    (I₀⁻¹ * coneBumpAux P.1 m.1) *
      ((I₀⁻¹ * coneBumpAux P.2.1 m.2.1) * (I₀⁻¹ * coneBumpAux P.2.2 m.2.2))
  let emb : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
      Matrix.SpecialLinearGroup (Fin N) 𝕜 → M := fun y ↦
    ((matToPi y.1.1, matToPi y.1⁻¹.1), (matToPi y.2.1.1, matToPi y.2.1⁻¹.1),
     (matToPi y.2.2.1, matToPi y.2.2⁻¹.1))
  let U := posDefCone 𝕜 N ×ˢ (posDefCone 𝕜 N ×ˢ posDefCone 𝕜 N)
  have hU : IsOpen U := isOpen_posDefCone.prod (isOpen_posDefCone.prod isOpen_posDefCone)
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) K.uncurry (U ×ˢ Set.univ) := by
    have h0 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : (HermSpace 𝕜 N × HermSpace 𝕜 N × HermSpace 𝕜 N) × M ↦
          I₀⁻¹ * coneBumpAux q.1.1 q.2.1) (U ×ˢ Set.univ) :=
      contDiffOn_const.mul ((contDiffOn_coneBumpAux (𝕜 := 𝕜) (N := N)).comp
        ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
        fun q hq ↦ ⟨hq.1.1, Set.mem_univ _⟩)
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : (HermSpace 𝕜 N × HermSpace 𝕜 N × HermSpace 𝕜 N) × M ↦
          I₀⁻¹ * coneBumpAux q.1.2.1 q.2.2.1) (U ×ˢ Set.univ) :=
      contDiffOn_const.mul ((contDiffOn_coneBumpAux (𝕜 := 𝕜) (N := N)).comp
        (((contDiff_fst.comp contDiff_snd).comp contDiff_fst).prodMk
          ((contDiff_fst.comp contDiff_snd).comp contDiff_snd)).contDiffOn
        fun q hq ↦ ⟨hq.1.2.1, Set.mem_univ _⟩)
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q : (HermSpace 𝕜 N × HermSpace 𝕜 N × HermSpace 𝕜 N) × M ↦
          I₀⁻¹ * coneBumpAux q.1.2.2 q.2.2.2) (U ×ˢ Set.univ) :=
      contDiffOn_const.mul ((contDiffOn_coneBumpAux (𝕜 := 𝕜) (N := N)).comp
        (((contDiff_snd.comp contDiff_snd).comp contDiff_fst).prodMk
          ((contDiff_snd.comp contDiff_snd).comp contDiff_snd)).contDiffOn
        fun q hq ↦ ⟨hq.1.2.2, Set.mem_univ _⟩)
    exact h0.mul (h1.mul h2)
  have hemb : Continuous emb :=
    ((continuous_sl_val.comp continuous_fst).prodMk
      (continuous_sl_inv_val.comp continuous_fst)).prodMk
    (((continuous_sl_val.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_sl_inv_val.comp (continuous_fst.comp continuous_snd))).prodMk
     ((continuous_sl_val.comp (continuous_snd.comp continuous_snd)).prodMk
      (continuous_sl_inv_val.comp (continuous_snd.comp continuous_snd))))
  have hsupp : ∀ P₀ ∈ U, ∃ r > 0, Metric.closedBall P₀ r ⊆ U ∧
      ∃ C : Set (Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜), IsCompact C ∧
      ∀ P ∈ Metric.ball P₀ r, ∀ y, y ∉ C → K P (emb y) = 0 := by
    intro P₀ hP₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU P₀ hP₀
    have hcb : Metric.closedBall P₀ (ε / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hK0 : IsCompact (Prod.fst '' Metric.closedBall P₀ (ε / 2)) :=
      (isCompact_closedBall P₀ (ε / 2)).image continuous_fst
    have hK1 : IsCompact ((Prod.fst ∘ Prod.snd) '' Metric.closedBall P₀ (ε / 2)) :=
      (isCompact_closedBall P₀ (ε / 2)).image (continuous_fst.comp continuous_snd)
    have hK2 : IsCompact ((Prod.snd ∘ Prod.snd) '' Metric.closedBall P₀ (ε / 2)) :=
      (isCompact_closedBall P₀ (ε / 2)).image (continuous_snd.comp continuous_snd)
    obtain ⟨C₀, hC₀, h0⟩ := coneBump_compact_support hN hK0
      (by rintro _ ⟨P, hP, rfl⟩; exact (hcb hP).1)
    obtain ⟨C₁, hC₁, h1⟩ := coneBump_compact_support hN hK1
      (by rintro _ ⟨P, hP, rfl⟩; exact (hcb hP).2.1)
    obtain ⟨C₂, hC₂, h2⟩ := coneBump_compact_support hN hK2
      (by rintro _ ⟨P, hP, rfl⟩; exact (hcb hP).2.2)
    refine ⟨ε / 2, half_pos hε, hcb, C₀ ×ˢ (C₁ ×ˢ C₂), hC₀.prod (hC₁.prod hC₂), fun P hP y hy ↦ ?_⟩
    have hPm : P ∈ Metric.closedBall P₀ (ε / 2) := Metric.ball_subset_closedBall hP
    simp only [K, emb, ← coneBump_eq_aux]
    by_cases hy0 : y.1 ∈ C₀
    · by_cases hy1 : y.2.1 ∈ C₁
      · have hy2 : y.2.2 ∉ C₂ := fun h ↦ hy ⟨hy0, hy1, h⟩
        rw [h2 P.2.2 ⟨P, hPm, rfl⟩ y.2.2 hy2, mul_zero, mul_zero, mul_zero]
      · rw [h1 P.2.1 ⟨P, hPm, rfl⟩ y.2.1 hy1, mul_zero, zero_mul, mul_zero]
    · rw [h0 P.1 ⟨P, hPm, rfl⟩ y.1 hy0, mul_zero, zero_mul]
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) 𝕜) := secCount_sl 𝕜 N
  have hrew : (fun P : HermSpace 𝕜 N × HermSpace 𝕜 N × HermSpace 𝕜 N ↦
        smoothC μ ρ γ P.1 P.2.1 P.2.2) =
      fun x ↦ ∫ a, K x (emb a) • homCoc ρ γ a.1 a.2.1 a.2.2 ∂(μ.prod (μ.prod μ)) := by
    funext P; unfold smoothC
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    dsimp only [K, emb, I₀]
    rw [coneKernel_eq_aux, coneKernel_eq_aux, coneKernel_eq_aux]
  rw [hrew]
  exact contDiffOn_integral_smooth_kernel (μ.prod (μ.prod μ)) hU hK hemb
    (continuous_homCoc hsc hγ_cont) hsupp

omit [CompleteSpace W] in
theorem smoothC_smul (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    {P₀ P₁ P₂ : HermSpace 𝕜 N} (hP₀ : P₀ ∈ posDefCone 𝕜 N) (hP₁ : P₁ ∈ posDefCone 𝕜 N)
    (hP₂ : P₂ ∈ posDefCone 𝕜 N) {c₀ c₁ c₂ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    smoothC μ ρ γ (c₀ • P₀) (c₁ • P₁) (c₂ • P₂) = smoothC μ ρ γ P₀ P₁ P₂ := by
  unfold smoothC
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [coneKernel_smul hN μ hP₀ hc₀, coneKernel_smul hN μ hP₁ hc₁, coneKernel_smul hN μ hP₂ hc₂]

omit [CompleteSpace W] in
private lemma integrable_triple_homCoc (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) {P₀ P₁ P₂ : HermSpace 𝕜 N}
    (hP₀ : P₀ ∈ posDefCone 𝕜 N) (hP₁ : P₁ ∈ posDefCone 𝕜 N) (hP₂ : P₂ ∈ posDefCone 𝕜 N) :
    Integrable (fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      (coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) •
        homCoc ρ γ y.1 y.2.1 y.2.2) (μ.prod (μ.prod μ)) := by
  obtain ⟨hc0, hs0⟩ := coneKernel_cont_cpt hN μ hP₀
  obtain ⟨hc1, hs1⟩ := coneKernel_cont_cpt hN μ hP₁
  obtain ⟨hc2, hs2⟩ := coneKernel_cont_cpt hN μ hP₂
  have hcont : Continuous (fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      (coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) •
        homCoc ρ γ y.1 y.2.1 y.2.2) :=
    ((hc0.comp continuous_fst).mul ((hc1.comp (continuous_fst.comp continuous_snd)).mul
      (hc2.comp (continuous_snd.comp continuous_snd)))).smul (continuous_homCoc hsc hγ_cont)
  exact hcont.integrable_of_hasCompactSupport (hcs_prod2 hs0 (hcs_prod2 hs1 hs2)).smul_right

theorem smoothC_act (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    {P₀ P₁ P₂ : HermSpace 𝕜 N} (hP₀ : P₀ ∈ posDefCone 𝕜 N) (hP₁ : P₁ ∈ posDefCone 𝕜 N)
    (hP₂ : P₂ ∈ posDefCone 𝕜 N) :
    smoothC μ ρ γ (hermAct g P₀) (hermAct g P₁) (hermAct g P₂) =
      ρ g (smoothC μ ρ γ P₀ P₁ P₂) := by
  unfold smoothC
  have hint := integrable_triple_homCoc hN μ hsc hγ_cont hP₀ hP₁ hP₂
  let e1 : Matrix.SpecialLinearGroup (Fin N) 𝕜 ≃ᵐ Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
    MeasurableEquiv.mulLeft g
  let e3 := e1.prodCongr (e1.prodCongr e1)
  have mp1 : MeasurePreserving e1 μ μ := MeasureTheory.measurePreserving_mul_left μ g
  have mp3 : MeasurePreserving e3 (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
    mp1.prod (mp1.prod mp1)
  rw [← mp3.integral_comp']
  have hrew : (fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
        Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      (coneKernel μ (hermAct g P₀) (e3 y).1 *
        (coneKernel μ (hermAct g P₁) (e3 y).2.1 * coneKernel μ (hermAct g P₂) (e3 y).2.2)) •
        homCoc ρ γ (e3 y).1 (e3 y).2.1 (e3 y).2.2) =
      fun y ↦ ρ g ((coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) •
        homCoc ρ γ y.1 y.2.1 y.2.2) := funext fun y ↦ by
    change (coneKernel μ (hermAct g P₀) (g * y.1) *
        (coneKernel μ (hermAct g P₁) (g * y.2.1) * coneKernel μ (hermAct g P₂) (g * y.2.2))) •
        homCoc ρ γ (g * y.1) (g * y.2.1) (g * y.2.2) = _
    rw [coneKernel_act μ g hP₀, coneKernel_act μ g hP₁, coneKernel_act μ g hP₂, homCoc_equiv,
      map_smul]
  rw [hrew, (ρ g).integral_comp_comm hint]

theorem smoothC_cocycle (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    {P₀ P₁ P₂ P₃ : HermSpace 𝕜 N}
    (hP₀ : P₀ ∈ posDefCone 𝕜 N) (hP₁ : P₁ ∈ posDefCone 𝕜 N)
    (hP₂ : P₂ ∈ posDefCone 𝕜 N) (hP₃ : P₃ ∈ posDefCone 𝕜 N) :
    smoothC μ ρ γ P₁ P₂ P₃ - smoothC μ ρ γ P₀ P₂ P₃ +
      smoothC μ ρ γ P₀ P₁ P₃ - smoothC μ ρ γ P₀ P₁ P₂ = 0 := by
  let μ₄ := μ.prod (μ.prod (μ.prod μ))
  let G := Matrix.SpecialLinearGroup (Fin N) 𝕜
  have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) 𝕜) := secCount_sl 𝕜 N
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜) := locCompact_sl 𝕜 N
  have _ : SigmaFinite μ := inferInstance
  obtain ⟨hc0, hs0⟩ := coneKernel_cont_cpt hN μ hP₀
  obtain ⟨hc1, hs1⟩ := coneKernel_cont_cpt hN μ hP₁
  obtain ⟨hc2, hs2⟩ := coneKernel_cont_cpt hN μ hP₂
  obtain ⟨hc3, hs3⟩ := coneKernel_cont_cpt hN μ hP₃
  have hK4_c : Continuous (fun y : G × G × G × G ↦
      coneKernel μ P₀ y.1 *
        (coneKernel μ P₁ y.2.1 * (coneKernel μ P₂ y.2.2.1 * coneKernel μ P₃ y.2.2.2))) :=
    (hc0.comp continuous_fst).mul ((hc1.comp (continuous_fst.comp continuous_snd)).mul
      ((hc2.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).mul
        (hc3.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
  have hK4_s : HasCompactSupport (fun y : G × G × G × G ↦
      coneKernel μ P₀ y.1 *
        (coneKernel μ P₁ y.2.1 * (coneKernel μ P₂ y.2.2.1 * coneKernel μ P₃ y.2.2.2))) :=
    hcs_prod2 hs0 (hcs_prod2 hs1 (hcs_prod2 hs2 hs3))
  have hInt4 : ∀ (F : G × G × G × G → W), Continuous F →
      Integrable (fun y ↦
        (coneKernel μ P₀ y.1 *
          (coneKernel μ P₁ y.2.1 * (coneKernel μ P₂ y.2.2.1 * coneKernel μ P₃ y.2.2.2))) •
          F y) μ₄ := fun F hF ↦
    (hK4_c.smul hF).integrable_of_hasCompactSupport hK4_s.smul_right
  have hInt3s : ∀ (y₀ : G) (F : G × G × G → W), Continuous F →
      Integrable (fun z ↦
        (coneKernel μ P₀ y₀ *
          (coneKernel μ P₁ z.1 * (coneKernel μ P₂ z.2.1 * coneKernel μ P₃ z.2.2))) •
          F z) (μ.prod (μ.prod μ)) := fun y₀ F hF ↦
    ((continuous_const.mul ((hc1.comp continuous_fst).mul
      ((hc2.comp (continuous_fst.comp continuous_snd)).mul
        (hc3.comp (continuous_snd.comp continuous_snd))))).smul hF).integrable_of_hasCompactSupport
      (hcs_const_mul _ (hcs_prod2 hs1 (hcs_prod2 hs2 hs3))).smul_right
  have hInt2s : ∀ (y₀ y₁ : G) (F : G × G → W), Continuous F →
      Integrable (fun w ↦
        (coneKernel μ P₀ y₀ *
          (coneKernel μ P₁ y₁ * (coneKernel μ P₂ w.1 * coneKernel μ P₃ w.2))) •
          F w) (μ.prod μ) := fun y₀ y₁ F hF ↦
    ((continuous_const.mul (continuous_const.mul ((hc2.comp continuous_fst).mul
      (hc3.comp continuous_snd)))).smul hF).integrable_of_hasCompactSupport
      (hcs_const_mul _ (hcs_const_mul _ (hcs_prod2 hs2 hs3))).smul_right
  have hF0 : Continuous (fun y : G × G × G × G ↦ homCoc ρ γ y.2.1 y.2.2.1 y.2.2.2) :=
    (continuous_homCoc hsc hγ_cont).comp continuous_snd
  have hF1 : Continuous (fun y : G × G × G × G ↦ homCoc ρ γ y.1 y.2.2.1 y.2.2.2) :=
    (continuous_homCoc hsc hγ_cont).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hF2 : Continuous (fun y : G × G × G × G ↦ homCoc ρ γ y.1 y.2.1 y.2.2.2) :=
    (continuous_homCoc hsc hγ_cont).comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hF3 : Continuous (fun y : G × G × G × G ↦ homCoc ρ γ y.1 y.2.1 y.2.2.1) :=
    (continuous_homCoc hsc hγ_cont).comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have hI0 : ∫ y, (coneKernel μ P₀ y.1 *
        (coneKernel μ P₁ y.2.1 * (coneKernel μ P₂ y.2.2.1 * coneKernel μ P₃ y.2.2.2))) •
        homCoc ρ γ y.2.1 y.2.2.1 y.2.2.2 ∂μ₄ = smoothC μ ρ γ P₁ P₂ P₃ := by
    rw [MeasureTheory.integral_prod _ (hInt4 _ hF0)]
    have heq : (fun y₀ : G ↦ ∫ z : G × G × G,
          (coneKernel μ P₀ y₀ *
            (coneKernel μ P₁ z.1 * (coneKernel μ P₂ z.2.1 * coneKernel μ P₃ z.2.2))) •
            homCoc ρ γ z.1 z.2.1 z.2.2 ∂(μ.prod (μ.prod μ))) =
        fun y₀ ↦ coneKernel μ P₀ y₀ • smoothC μ ρ γ P₁ P₂ P₃ := funext fun y₀ ↦ by
      unfold smoothC; rw [← integral_smul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [mul_smul])
    rw [heq, integral_smul_const, integral_coneKernel hN μ hP₀, one_smul]
  have hI1 : ∫ y, (coneKernel μ P₀ y.1 *
        (coneKernel μ P₁ y.2.1 * (coneKernel μ P₂ y.2.2.1 * coneKernel μ P₃ y.2.2.2))) •
        homCoc ρ γ y.1 y.2.2.1 y.2.2.2 ∂μ₄ = smoothC μ ρ γ P₀ P₂ P₃ := by
    rw [MeasureTheory.integral_prod _ (hInt4 _ hF1)]
    have hstep : ∀ y₀ : G, ∫ z : G × G × G,
          (coneKernel μ P₀ y₀ *
            (coneKernel μ P₁ z.1 * (coneKernel μ P₂ z.2.1 * coneKernel μ P₃ z.2.2))) •
            homCoc ρ γ y₀ z.2.1 z.2.2 ∂(μ.prod (μ.prod μ)) =
        ∫ z : G × G, (coneKernel μ P₀ y₀ * (coneKernel μ P₂ z.1 * coneKernel μ P₃ z.2)) •
          homCoc ρ γ y₀ z.1 z.2 ∂(μ.prod μ) := fun y₀ ↦ by
      rw [MeasureTheory.integral_prod _
        (hInt3s y₀ (fun z : G × G × G ↦ homCoc ρ γ y₀ z.2.1 z.2.2)
          (hF1.comp (continuous_const.prodMk continuous_id)))]
      have h2 : (fun y₁ : G ↦ ∫ w : G × G,
            (coneKernel μ P₀ y₀ *
              (coneKernel μ P₁ y₁ * (coneKernel μ P₂ w.1 * coneKernel μ P₃ w.2))) •
              homCoc ρ γ y₀ w.1 w.2 ∂(μ.prod μ)) =
          fun y₁ ↦ coneKernel μ P₁ y₁ • ∫ w : G × G,
            (coneKernel μ P₀ y₀ * (coneKernel μ P₂ w.1 * coneKernel μ P₃ w.2)) •
              homCoc ρ γ y₀ w.1 w.2 ∂(μ.prod μ) := funext fun y₁ ↦ by
        rw [← integral_smul]
        exact integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only; rw [smul_smul]; congr 1; ring)
      rw [h2, integral_smul_const, integral_coneKernel hN μ hP₁, one_smul]
    simp_rw [hstep]
    exact (MeasureTheory.integral_prod _
      (integrable_triple_homCoc hN μ hsc hγ_cont hP₀ hP₂ hP₃)).symm
  have hI2 : ∫ y, (coneKernel μ P₀ y.1 *
        (coneKernel μ P₁ y.2.1 * (coneKernel μ P₂ y.2.2.1 * coneKernel μ P₃ y.2.2.2))) •
        homCoc ρ γ y.1 y.2.1 y.2.2.2 ∂μ₄ = smoothC μ ρ γ P₀ P₁ P₃ := by
    rw [MeasureTheory.integral_prod _ (hInt4 _ hF2)]
    have hstep : ∀ y₀ : G, ∫ z : G × G × G,
          (coneKernel μ P₀ y₀ *
            (coneKernel μ P₁ z.1 * (coneKernel μ P₂ z.2.1 * coneKernel μ P₃ z.2.2))) •
            homCoc ρ γ y₀ z.1 z.2.2 ∂(μ.prod (μ.prod μ)) =
        ∫ z : G × G, (coneKernel μ P₀ y₀ * (coneKernel μ P₁ z.1 * coneKernel μ P₃ z.2)) •
          homCoc ρ γ y₀ z.1 z.2 ∂(μ.prod μ) := fun y₀ ↦ by
      rw [MeasureTheory.integral_prod _
        (hInt3s y₀ (fun z : G × G × G ↦ homCoc ρ γ y₀ z.1 z.2.2)
          (hF2.comp (continuous_const.prodMk continuous_id)))]
      have hinner : ∀ y₁ : G, ∫ w : G × G,
            (coneKernel μ P₀ y₀ *
              (coneKernel μ P₁ y₁ * (coneKernel μ P₂ w.1 * coneKernel μ P₃ w.2))) •
              homCoc ρ γ y₀ y₁ w.2 ∂(μ.prod μ) =
          ∫ y₃ : G, (coneKernel μ P₀ y₀ * (coneKernel μ P₁ y₁ * coneKernel μ P₃ y₃)) •
            homCoc ρ γ y₀ y₁ y₃ ∂μ := fun y₁ ↦ by
        rw [MeasureTheory.integral_prod _
          (hInt2s y₀ y₁ (fun w : G × G ↦ homCoc ρ γ y₀ y₁ w.2)
            (hF2.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))))]
        have h3 : (fun y₂ : G ↦ ∫ y₃ : G,
              (coneKernel μ P₀ y₀ *
                (coneKernel μ P₁ y₁ * (coneKernel μ P₂ y₂ * coneKernel μ P₃ y₃))) •
                homCoc ρ γ y₀ y₁ y₃ ∂μ) =
            fun y₂ ↦ coneKernel μ P₂ y₂ • ∫ y₃ : G,
              (coneKernel μ P₀ y₀ * (coneKernel μ P₁ y₁ * coneKernel μ P₃ y₃)) •
                homCoc ρ γ y₀ y₁ y₃ ∂μ := funext fun y₂ ↦ by
          rw [← integral_smul]
          refine integral_congr_ae (ae_of_all _ fun y₃ ↦ ?_)
          dsimp only; rw [smul_smul]; congr 1; ring
        rw [h3, integral_smul_const, integral_coneKernel hN μ hP₂, one_smul]
      simp_rw [hinner]
      have hint2' : Integrable (fun z : G × G ↦
          (coneKernel μ P₀ y₀ * (coneKernel μ P₁ z.1 * coneKernel μ P₃ z.2)) •
            homCoc ρ γ y₀ z.1 z.2) (μ.prod μ) :=
        ((continuous_const.mul ((hc1.comp continuous_fst).mul (hc3.comp continuous_snd))).smul
          ((continuous_homCoc hsc hγ_cont).comp
            (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
          (hcs_const_mul _ (hcs_prod2 hs1 hs3)).smul_right
      exact (MeasureTheory.integral_prod _ hint2').symm
    simp_rw [hstep]
    exact (MeasureTheory.integral_prod _
      (integrable_triple_homCoc hN μ hsc hγ_cont hP₀ hP₁ hP₃)).symm
  have hI3 : ∫ y, (coneKernel μ P₀ y.1 *
        (coneKernel μ P₁ y.2.1 * (coneKernel μ P₂ y.2.2.1 * coneKernel μ P₃ y.2.2.2))) •
        homCoc ρ γ y.1 y.2.1 y.2.2.1 ∂μ₄ = smoothC μ ρ γ P₀ P₁ P₂ := by
    rw [MeasureTheory.integral_prod _ (hInt4 _ hF3)]
    have hstep : ∀ y₀ : G, ∫ z : G × G × G,
          (coneKernel μ P₀ y₀ *
            (coneKernel μ P₁ z.1 * (coneKernel μ P₂ z.2.1 * coneKernel μ P₃ z.2.2))) •
            homCoc ρ γ y₀ z.1 z.2.1 ∂(μ.prod (μ.prod μ)) =
        ∫ z : G × G, (coneKernel μ P₀ y₀ * (coneKernel μ P₁ z.1 * coneKernel μ P₂ z.2)) •
          homCoc ρ γ y₀ z.1 z.2 ∂(μ.prod μ) := fun y₀ ↦ by
      rw [MeasureTheory.integral_prod _
        (hInt3s y₀ (fun z : G × G × G ↦ homCoc ρ γ y₀ z.1 z.2.1)
          (hF3.comp (continuous_const.prodMk continuous_id)))]
      have hinner : ∀ y₁ : G, ∫ w : G × G,
            (coneKernel μ P₀ y₀ *
              (coneKernel μ P₁ y₁ * (coneKernel μ P₂ w.1 * coneKernel μ P₃ w.2))) •
              homCoc ρ γ y₀ y₁ w.1 ∂(μ.prod μ) =
          ∫ y₂ : G, (coneKernel μ P₀ y₀ * (coneKernel μ P₁ y₁ * coneKernel μ P₂ y₂)) •
            homCoc ρ γ y₀ y₁ y₂ ∂μ := fun y₁ ↦ by
        rw [MeasureTheory.integral_prod _
          (hInt2s y₀ y₁ (fun w : G × G ↦ homCoc ρ γ y₀ y₁ w.1)
            (hF3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))))]
        refine integral_congr_ae (ae_of_all _ fun y₂ ↦ ?_)
        dsimp only
        have h3 : (fun y₃ : G ↦
              (coneKernel μ P₀ y₀ *
                (coneKernel μ P₁ y₁ * (coneKernel μ P₂ y₂ * coneKernel μ P₃ y₃))) •
                homCoc ρ γ y₀ y₁ y₂) =
            fun y₃ ↦ coneKernel μ P₃ y₃ •
              ((coneKernel μ P₀ y₀ * (coneKernel μ P₁ y₁ * coneKernel μ P₂ y₂)) •
                homCoc ρ γ y₀ y₁ y₂) := funext fun y₃ ↦ by rw [smul_smul]; congr 1; ring
        rw [h3, integral_smul_const, integral_coneKernel hN μ hP₃, one_smul]
      simp_rw [hinner]
      have hint2' : Integrable (fun z : G × G ↦
          (coneKernel μ P₀ y₀ * (coneKernel μ P₁ z.1 * coneKernel μ P₂ z.2)) •
            homCoc ρ γ y₀ z.1 z.2) (μ.prod μ) :=
        ((continuous_const.mul ((hc1.comp continuous_fst).mul (hc2.comp continuous_snd))).smul
          ((continuous_homCoc hsc hγ_cont).comp
            (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
          (hcs_const_mul _ (hcs_prod2 hs1 hs2)).smul_right
      exact (MeasureTheory.integral_prod _ hint2').symm
    simp_rw [hstep]
    exact (MeasureTheory.integral_prod _
      (integrable_triple_homCoc hN μ hsc hγ_cont hP₀ hP₁ hP₂)).symm
  have hsub01 : Integrable (fun y : G × G × G × G ↦
      (coneKernel μ P₀ y.1 *
        (coneKernel μ P₁ y.2.1 * (coneKernel μ P₂ y.2.2.1 * coneKernel μ P₃ y.2.2.2))) •
        homCoc ρ γ y.2.1 y.2.2.1 y.2.2.2 -
      (coneKernel μ P₀ y.1 *
        (coneKernel μ P₁ y.2.1 * (coneKernel μ P₂ y.2.2.1 * coneKernel μ P₃ y.2.2.2))) •
        homCoc ρ γ y.1 y.2.2.1 y.2.2.2) μ₄ :=
    (hInt4 _ hF0).sub (hInt4 _ hF1)
  have hadd012 : Integrable (fun y : G × G × G × G ↦
      (coneKernel μ P₀ y.1 *
        (coneKernel μ P₁ y.2.1 * (coneKernel μ P₂ y.2.2.1 * coneKernel μ P₃ y.2.2.2))) •
        homCoc ρ γ y.2.1 y.2.2.1 y.2.2.2 -
      (coneKernel μ P₀ y.1 *
        (coneKernel μ P₁ y.2.1 * (coneKernel μ P₂ y.2.2.1 * coneKernel μ P₃ y.2.2.2))) •
        homCoc ρ γ y.1 y.2.2.1 y.2.2.2 +
      (coneKernel μ P₀ y.1 *
        (coneKernel μ P₁ y.2.1 * (coneKernel μ P₂ y.2.2.1 * coneKernel μ P₃ y.2.2.2))) •
        homCoc ρ γ y.1 y.2.1 y.2.2.2) μ₄ :=
    hsub01.add (hInt4 _ hF2)
  rw [← hI0, ← hI1, ← hI2, ← hI3, ← integral_sub (hInt4 _ hF0) (hInt4 _ hF1),
    ← integral_add hsub01 (hInt4 _ hF2), ← integral_sub hadd012 (hInt4 _ hF3)]
  have hzero : (fun y : G × G × G × G ↦
      (coneKernel μ P₀ y.1 *
        (coneKernel μ P₁ y.2.1 * (coneKernel μ P₂ y.2.2.1 * coneKernel μ P₃ y.2.2.2))) •
        homCoc ρ γ y.2.1 y.2.2.1 y.2.2.2 -
      (coneKernel μ P₀ y.1 *
        (coneKernel μ P₁ y.2.1 * (coneKernel μ P₂ y.2.2.1 * coneKernel μ P₃ y.2.2.2))) •
        homCoc ρ γ y.1 y.2.2.1 y.2.2.2 +
      (coneKernel μ P₀ y.1 *
        (coneKernel μ P₁ y.2.1 * (coneKernel μ P₂ y.2.2.1 * coneKernel μ P₃ y.2.2.2))) •
        homCoc ρ γ y.1 y.2.1 y.2.2.2 -
      (coneKernel μ P₀ y.1 *
        (coneKernel μ P₁ y.2.1 * (coneKernel μ P₂ y.2.2.1 * coneKernel μ P₃ y.2.2.2))) •
        homCoc ρ γ y.1 y.2.1 y.2.2.1) =
      fun _ ↦ (0 : W) := funext fun y ↦ by
    rw [← smul_sub, ← smul_add, ← smul_sub, homCoc_cocycle hγ_coc, smul_zero]
  rw [hzero, integral_zero]

theorem smoothCNorm_cocycle (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    {P₀ P₁ P₂ P₃ : HermSpace 𝕜 N}
    (hP₀ : P₀ ∈ posDefCone 𝕜 N) (hP₁ : P₁ ∈ posDefCone 𝕜 N)
    (hP₂ : P₂ ∈ posDefCone 𝕜 N) (hP₃ : P₃ ∈ posDefCone 𝕜 N) :
    smoothCNorm μ ρ γ P₁ P₂ P₃ - smoothCNorm μ ρ γ P₀ P₂ P₃ +
      smoothCNorm μ ρ γ P₀ P₁ P₃ - smoothCNorm μ ρ γ P₀ P₁ P₂ = 0 := by
  unfold smoothCNorm
  have h := smoothC_cocycle hN μ hsc hγ_cont hγ_coc hP₀ hP₁ hP₂ hP₃
  calc smoothC μ ρ γ P₁ P₂ P₃ - smoothC μ ρ γ P₂ P₂ P₂ -
        (smoothC μ ρ γ P₀ P₂ P₃ - smoothC μ ρ γ P₂ P₂ P₂) +
        (smoothC μ ρ γ P₀ P₁ P₃ - smoothC μ ρ γ P₁ P₁ P₁) -
        (smoothC μ ρ γ P₀ P₁ P₂ - smoothC μ ρ γ P₁ P₁ P₁)
      = smoothC μ ρ γ P₁ P₂ P₃ - smoothC μ ρ γ P₀ P₂ P₃ +
          smoothC μ ρ γ P₀ P₁ P₃ - smoothC μ ρ γ P₀ P₁ P₂ := by abel
    _ = 0 := h

theorem smoothCNorm_diag_left (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    {P Q : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N) (hQ : Q ∈ posDefCone 𝕜 N) :
    smoothCNorm μ ρ γ P P Q = 0 := by
  have h := smoothC_cocycle hN μ hsc hγ_cont hγ_coc hP hP hP hQ
  unfold smoothCNorm
  calc smoothC μ ρ γ P P Q - smoothC μ ρ γ P P P
      = smoothC μ ρ γ P P Q - smoothC μ ρ γ P P Q +
          smoothC μ ρ γ P P Q - smoothC μ ρ γ P P P := by abel
    _ = 0 := h

theorem smoothCNorm_diag_right (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    {P Q : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N) (hQ : Q ∈ posDefCone 𝕜 N) :
    smoothCNorm μ ρ γ P Q Q = 0 := by
  have h := smoothC_cocycle hN μ hsc hγ_cont hγ_coc hP hQ hQ hQ
  unfold smoothCNorm
  calc smoothC μ ρ γ P Q Q - smoothC μ ρ γ Q Q Q
      = -(smoothC μ ρ γ Q Q Q - smoothC μ ρ γ P Q Q +
          smoothC μ ρ γ P Q Q - smoothC μ ρ γ P Q Q) := by abel
    _ = 0 := by rw [h, neg_zero]

/-- Two-term equivariant simplicial prism `simplicialPrism` bridging `homCoc` to `smoothCNorm`
(`\label{def:br-slf-prism}`). -/
def simplicialPrism [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (g₀ g₁ : Matrix.SpecialLinearGroup (Fin N) 𝕜) : W :=
  (∫ y₁, coneKernel μ (projCone g₁) y₁ • homCoc ρ γ g₀ g₁ y₁ ∂μ) -
  (∫ y : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
    (coneKernel μ (projCone g₀) y.1 * coneKernel μ (projCone g₁) y.2) •
      homCoc ρ γ g₀ y.1 y.2 ∂(μ.prod μ)) +
  smoothC μ ρ γ (projCone g₀) (projCone g₀) (projCone g₀)

theorem simplicialPrism_equiv (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (g g₀ g₁ : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    simplicialPrism μ ρ γ (g * g₀) (g * g₁) = ρ g (simplicialPrism μ ρ γ g₀ g₁) := by
  unfold simplicialPrism
  rw [map_add, map_sub, projCone_mul, projCone_mul,
    ← smoothC_act hN μ hsc hγ_cont g (projCone_mem g₀) (projCone_mem g₀) (projCone_mem g₀)]
  congr 1; congr 1
  · obtain ⟨hc1, hs1⟩ := coneKernel_cont_cpt hN μ (projCone_mem g₁)
    have hint1 : Integrable (fun y₁ ↦ coneKernel μ (projCone g₁) y₁ • homCoc ρ γ g₀ g₁ y₁) μ :=
      (hc1.smul ((continuous_homCoc hsc hγ_cont).comp
        (continuous_const.prodMk
          (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
        hs1.smul_right
    rw [← MeasureTheory.integral_mul_left_eq_self _ g, ← (ρ g).integral_comp_comm hint1]
    exact integral_congr_ae (ae_of_all _ fun y₁ ↦ by
      dsimp only; rw [coneKernel_act μ g (projCone_mem g₁), homCoc_equiv, map_smul])
  · obtain ⟨hc0, hs0⟩ := coneKernel_cont_cpt hN μ (projCone_mem g₀)
    obtain ⟨hc1, hs1⟩ := coneKernel_cont_cpt hN μ (projCone_mem g₁)
    have hint2 : Integrable (fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ×
          Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (coneKernel μ (projCone g₀) y.1 * coneKernel μ (projCone g₁) y.2) •
          homCoc ρ γ g₀ y.1 y.2) (μ.prod μ) :=
      (((hc0.comp continuous_fst).mul (hc1.comp continuous_snd)).smul
        ((continuous_homCoc hsc hγ_cont).comp
          (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (hcs_prod2 hs0 hs1).smul_right
    let e1 : Matrix.SpecialLinearGroup (Fin N) 𝕜 ≃ᵐ Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
      MeasurableEquiv.mulLeft g
    let e2 := e1.prodCongr e1
    have mp2 : MeasurePreserving e2 (μ.prod μ) (μ.prod μ) :=
      (MeasureTheory.measurePreserving_mul_left μ g).prod
        (MeasureTheory.measurePreserving_mul_left μ g)
    rw [← mp2.integral_comp', ← (ρ g).integral_comp_comm hint2]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      change (coneKernel μ (hermAct g (projCone g₀)) (g * y.1) *
          coneKernel μ (hermAct g (projCone g₁)) (g * y.2)) •
          homCoc ρ γ (g * g₀) (g * y.1) (g * y.2) = _
      dsimp only
      rw [coneKernel_act μ g (projCone_mem g₀), coneKernel_act μ g (projCone_mem g₁),
        homCoc_equiv, map_smul])

theorem simplicialPrism_cobdry (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    (g₀ g₁ g₂ : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    simplicialPrism μ ρ γ g₁ g₂ - simplicialPrism μ ρ γ g₀ g₂ + simplicialPrism μ ρ γ g₀ g₁ =
      homCoc ρ γ g₀ g₁ g₂ - smoothCNorm μ ρ γ (projCone g₀) (projCone g₁) (projCone g₂) := by
  let G := Matrix.SpecialLinearGroup (Fin N) 𝕜
  let P₀ := projCone g₀; let P₁ := projCone g₁; let P₂ := projCone g₂
  have hP₀ := projCone_mem g₀; have hP₁ := projCone_mem g₁; have hP₂ := projCone_mem g₂
  obtain ⟨hc0, hs0⟩ := coneKernel_cont_cpt hN μ hP₀
  obtain ⟨hc1, hs1⟩ := coneKernel_cont_cpt hN μ hP₁
  obtain ⟨hc2, hs2⟩ := coneKernel_cont_cpt hN μ hP₂
  have hI1 : ∀ (a b : G) (P : HermSpace 𝕜 N) (hP : P ∈ posDefCone 𝕜 N),
      Integrable (fun y : G ↦ coneKernel μ P y • homCoc ρ γ a b y) μ := fun a b P hP ↦ by
    obtain ⟨hc, hs⟩ := coneKernel_cont_cpt hN μ hP
    exact (hc.smul ((continuous_homCoc hsc hγ_cont).comp
      (continuous_const.prodMk
        (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport hs.smul_right
  have hI2 : ∀ (P Q : HermSpace 𝕜 N) (_ : P ∈ posDefCone 𝕜 N) (_ : Q ∈ posDefCone 𝕜 N)
      (F : G × G → W), Continuous F →
      Integrable (fun y : G × G ↦ (coneKernel μ P y.1 * coneKernel μ Q y.2) • F y) (μ.prod μ) :=
    fun P Q hP hQ F hF ↦ by
      obtain ⟨hcP, hsP⟩ := coneKernel_cont_cpt hN μ hP
      obtain ⟨hcQ, hsQ⟩ := coneKernel_cont_cpt hN μ hQ
      exact (((hcP.comp continuous_fst).mul (hcQ.comp continuous_snd)).smul
        hF).integrable_of_hasCompactSupport (hcs_prod2 hsP hsQ).smul_right
  have hF_a : ∀ a : G, Continuous (fun y : G × G ↦ homCoc ρ γ a y.1 y.2) := fun a ↦
    (continuous_homCoc hsc hγ_cont).comp (continuous_const.prodMk continuous_id)
  have hstep1 : (∫ y₂, coneKernel μ P₂ y₂ • homCoc ρ γ g₁ g₂ y₂ ∂μ) -
      (∫ y₂, coneKernel μ P₂ y₂ • homCoc ρ γ g₀ g₂ y₂ ∂μ) +
      (∫ y₂, coneKernel μ P₂ y₂ • homCoc ρ γ g₀ g₁ y₂ ∂μ) = homCoc ρ γ g₀ g₁ g₂ := by
    have hsub1 : Integrable (fun y₂ : G ↦
        coneKernel μ P₂ y₂ • homCoc ρ γ g₁ g₂ y₂ - coneKernel μ P₂ y₂ • homCoc ρ γ g₀ g₂ y₂) μ :=
      (hI1 g₁ g₂ P₂ hP₂).sub (hI1 g₀ g₂ P₂ hP₂)
    rw [← integral_sub (hI1 g₁ g₂ P₂ hP₂) (hI1 g₀ g₂ P₂ hP₂),
      ← integral_add hsub1 (hI1 g₀ g₁ P₂ hP₂)]
    have heq : (fun y₂ : G ↦ coneKernel μ P₂ y₂ • homCoc ρ γ g₁ g₂ y₂ -
          coneKernel μ P₂ y₂ • homCoc ρ γ g₀ g₂ y₂ +
          coneKernel μ P₂ y₂ • homCoc ρ γ g₀ g₁ y₂) =
        fun y₂ ↦ coneKernel μ P₂ y₂ • homCoc ρ γ g₀ g₁ g₂ := funext fun y₂ ↦ by
      rw [← smul_sub, ← smul_add]; congr 1
      exact sub_eq_zero.mp (homCoc_cocycle hγ_coc g₀ g₁ g₂ y₂)
    rw [heq, integral_smul_const, integral_coneKernel hN μ hP₂, one_smul]
  have hstep2 : (∫ y : G × G, (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) •
        homCoc ρ γ g₁ y.1 y.2 ∂(μ.prod μ)) -
      (∫ y : G × G, (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) •
        homCoc ρ γ g₀ y.1 y.2 ∂(μ.prod μ)) +
      (∫ y₂, coneKernel μ P₂ y₂ • homCoc ρ γ g₀ g₁ y₂ ∂μ) -
      (∫ y₁, coneKernel μ P₁ y₁ • homCoc ρ γ g₀ g₁ y₁ ∂μ) = 0 := by
    have hIntA := hI2 P₁ P₂ hP₁ hP₂ (fun y ↦ homCoc ρ γ g₀ g₁ y.2)
      ((continuous_homCoc hsc hγ_cont).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_snd)))
    have hIntB := hI2 P₁ P₂ hP₁ hP₂ (fun y ↦ homCoc ρ γ g₀ g₁ y.1)
      ((continuous_homCoc hsc hγ_cont).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_fst)))
    have hA : ∫ y : G × G, (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) •
          homCoc ρ γ g₀ g₁ y.2 ∂(μ.prod μ) =
        ∫ y₂, coneKernel μ P₂ y₂ • homCoc ρ γ g₀ g₁ y₂ ∂μ := by
      rw [MeasureTheory.integral_prod _ hIntA]
      have hrew : (fun y₁ : G ↦ ∫ y₂ : G, (coneKernel μ P₁ y₁ * coneKernel μ P₂ y₂) •
            homCoc ρ γ g₀ g₁ y₂ ∂μ) =
          fun y₁ ↦ coneKernel μ P₁ y₁ • ∫ y₂, coneKernel μ P₂ y₂ • homCoc ρ γ g₀ g₁ y₂ ∂μ :=
        funext fun y₁ ↦ by
          rw [← integral_smul]
          exact integral_congr_ae (ae_of_all _ fun y₂ ↦ by dsimp only; rw [mul_smul])
      rw [hrew, integral_smul_const, integral_coneKernel hN μ hP₁, one_smul]
    have hB : ∫ y : G × G, (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) •
          homCoc ρ γ g₀ g₁ y.1 ∂(μ.prod μ) =
        ∫ y₁, coneKernel μ P₁ y₁ • homCoc ρ γ g₀ g₁ y₁ ∂μ := by
      rw [MeasureTheory.integral_prod _ hIntB]
      refine integral_congr_ae (ae_of_all _ fun y₁ ↦ ?_)
      dsimp only
      have hrew : (fun y₂ : G ↦ (coneKernel μ P₁ y₁ * coneKernel μ P₂ y₂) • homCoc ρ γ g₀ g₁ y₁) =
          fun y₂ ↦ coneKernel μ P₂ y₂ • (coneKernel μ P₁ y₁ • homCoc ρ γ g₀ g₁ y₁) :=
        funext fun y₂ ↦ by rw [mul_comm, mul_smul]
      rw [hrew, integral_smul_const, integral_coneKernel hN μ hP₂, one_smul]
    have h12 := hI2 P₁ P₂ hP₁ hP₂ _ (hF_a g₁)
    have h02 := hI2 P₁ P₂ hP₁ hP₂ _ (hF_a g₀)
    have hsub2 : Integrable (fun y : G × G ↦
        (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) • homCoc ρ γ g₁ y.1 y.2 -
        (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) • homCoc ρ γ g₀ y.1 y.2) (μ.prod μ) :=
      h12.sub h02
    have hadd2 : Integrable (fun y : G × G ↦
        (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) • homCoc ρ γ g₁ y.1 y.2 -
        (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) • homCoc ρ γ g₀ y.1 y.2 +
        (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) • homCoc ρ γ g₀ g₁ y.2) (μ.prod μ) :=
      hsub2.add hIntA
    rw [← hA, ← hB, ← integral_sub h12 h02, ← integral_add hsub2 hIntA,
      ← integral_sub hadd2 hIntB]
    have hzero : (fun y : G × G ↦
        (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) • homCoc ρ γ g₁ y.1 y.2 -
        (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) • homCoc ρ γ g₀ y.1 y.2 +
        (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) • homCoc ρ γ g₀ g₁ y.2 -
        (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) • homCoc ρ γ g₀ g₁ y.1) = fun _ ↦ (0 : W) :=
      funext fun y ↦ by rw [← smul_sub, ← smul_add, ← smul_sub, homCoc_cocycle hγ_coc, smul_zero]
    rw [hzero, integral_zero]
  have hstep3 : smoothC μ ρ γ P₀ P₁ P₂ -
      (∫ y : G × G, (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) •
        homCoc ρ γ g₀ y.1 y.2 ∂(μ.prod μ)) +
      (∫ y : G × G, (coneKernel μ P₀ y.1 * coneKernel μ P₂ y.2) •
        homCoc ρ γ g₀ y.1 y.2 ∂(μ.prod μ)) -
      (∫ y : G × G, (coneKernel μ P₀ y.1 * coneKernel μ P₁ y.2) •
        homCoc ρ γ g₀ y.1 y.2 ∂(μ.prod μ)) = 0 := by
    let μ₃ := μ.prod (μ.prod μ)
    have hK3_c : Continuous (fun y : G × G × G ↦
        coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) :=
      (hc0.comp continuous_fst).mul ((hc1.comp (continuous_fst.comp continuous_snd)).mul
        (hc2.comp (continuous_snd.comp continuous_snd)))
    have hK3_s : HasCompactSupport (fun y : G × G × G ↦
        coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) :=
      hcs_prod2 hs0 (hcs_prod2 hs1 hs2)
    have hInt3 : ∀ F : G × G × G → W, Continuous F →
        Integrable (fun y ↦
          (coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) • F y) μ₃ :=
      fun F hF ↦ (hK3_c.smul hF).integrable_of_hasCompactSupport hK3_s.smul_right
    have hInt2s : ∀ (y₀ : G) (F : G × G → W), Continuous F →
        Integrable (fun z ↦
          (coneKernel μ P₀ y₀ * (coneKernel μ P₁ z.1 * coneKernel μ P₂ z.2)) • F z) (μ.prod μ) :=
      fun y₀ F hF ↦
        ((continuous_const.mul ((hc1.comp continuous_fst).mul (hc2.comp continuous_snd))).smul
          hF).integrable_of_hasCompactSupport (hcs_const_mul _ (hcs_prod2 hs1 hs2)).smul_right
    have hG0 := continuous_homCoc hsc hγ_cont
    have hG1 : Continuous (fun y : G × G × G ↦ homCoc ρ γ g₀ y.2.1 y.2.2) :=
      (continuous_homCoc hsc hγ_cont).comp (continuous_const.prodMk continuous_snd)
    have hG2 : Continuous (fun y : G × G × G ↦ homCoc ρ γ g₀ y.1 y.2.2) :=
      (continuous_homCoc hsc hγ_cont).comp
        (continuous_const.prodMk (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    have hG3 : Continuous (fun y : G × G × G ↦ homCoc ρ γ g₀ y.1 y.2.1) :=
      (continuous_homCoc hsc hγ_cont).comp
        (continuous_const.prodMk (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    have hJ1 : ∫ y, (coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) •
          homCoc ρ γ g₀ y.2.1 y.2.2 ∂μ₃ =
        ∫ y : G × G, (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) •
          homCoc ρ γ g₀ y.1 y.2 ∂(μ.prod μ) := by
      rw [MeasureTheory.integral_prod _ (hInt3 _ hG1)]
      have hrew : (fun y₀ : G ↦ ∫ z : G × G,
            (coneKernel μ P₀ y₀ * (coneKernel μ P₁ z.1 * coneKernel μ P₂ z.2)) •
              homCoc ρ γ g₀ z.1 z.2 ∂(μ.prod μ)) =
          fun y₀ ↦ coneKernel μ P₀ y₀ • ∫ z : G × G, (coneKernel μ P₁ z.1 * coneKernel μ P₂ z.2) •
            homCoc ρ γ g₀ z.1 z.2 ∂(μ.prod μ) := funext fun y₀ ↦ by
        rw [← integral_smul]
        exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [mul_smul])
      rw [hrew, integral_smul_const, integral_coneKernel hN μ hP₀, one_smul]
    have hJ2 : ∫ y, (coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) •
          homCoc ρ γ g₀ y.1 y.2.2 ∂μ₃ =
        ∫ y : G × G, (coneKernel μ P₀ y.1 * coneKernel μ P₂ y.2) •
          homCoc ρ γ g₀ y.1 y.2 ∂(μ.prod μ) := by
      rw [MeasureTheory.integral_prod _ (hInt3 _ hG2)]
      have hstep : ∀ y₀ : G, ∫ z : G × G,
            (coneKernel μ P₀ y₀ * (coneKernel μ P₁ z.1 * coneKernel μ P₂ z.2)) •
              homCoc ρ γ g₀ y₀ z.2 ∂(μ.prod μ) =
          ∫ y₂ : G, (coneKernel μ P₀ y₀ * coneKernel μ P₂ y₂) • homCoc ρ γ g₀ y₀ y₂ ∂μ :=
        fun y₀ ↦ by
          rw [MeasureTheory.integral_prod _ (hInt2s y₀ (fun z : G × G ↦ homCoc ρ γ g₀ y₀ z.2)
            (hG2.comp (continuous_const.prodMk continuous_id)))]
          have hrew : (fun y₁ : G ↦ ∫ y₂ : G,
                (coneKernel μ P₀ y₀ * (coneKernel μ P₁ y₁ * coneKernel μ P₂ y₂)) •
                  homCoc ρ γ g₀ y₀ y₂ ∂μ) =
              fun y₁ ↦ coneKernel μ P₁ y₁ • ∫ y₂, (coneKernel μ P₀ y₀ * coneKernel μ P₂ y₂) •
                homCoc ρ γ g₀ y₀ y₂ ∂μ := funext fun y₁ ↦ by
            rw [← integral_smul]
            exact integral_congr_ae (ae_of_all _ fun y₂ ↦ by
              dsimp only; rw [smul_smul]; congr 1; ring)
          rw [hrew, integral_smul_const, integral_coneKernel hN μ hP₁, one_smul]
      simp_rw [hstep]; exact (MeasureTheory.integral_prod _ (hI2 P₀ P₂ hP₀ hP₂ _ (hF_a g₀))).symm
    have hJ3 : ∫ y, (coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) •
          homCoc ρ γ g₀ y.1 y.2.1 ∂μ₃ =
        ∫ y : G × G, (coneKernel μ P₀ y.1 * coneKernel μ P₁ y.2) •
          homCoc ρ γ g₀ y.1 y.2 ∂(μ.prod μ) := by
      rw [MeasureTheory.integral_prod _ (hInt3 _ hG3)]
      have hstep : ∀ y₀ : G, ∫ z : G × G,
            (coneKernel μ P₀ y₀ * (coneKernel μ P₁ z.1 * coneKernel μ P₂ z.2)) •
              homCoc ρ γ g₀ y₀ z.1 ∂(μ.prod μ) =
          ∫ y₁ : G, (coneKernel μ P₀ y₀ * coneKernel μ P₁ y₁) • homCoc ρ γ g₀ y₀ y₁ ∂μ :=
        fun y₀ ↦ by
          rw [MeasureTheory.integral_prod _ (hInt2s y₀ (fun z : G × G ↦ homCoc ρ γ g₀ y₀ z.1)
            (hG3.comp (continuous_const.prodMk continuous_id)))]
          refine integral_congr_ae (ae_of_all _ fun y₁ ↦ ?_)
          dsimp only
          have hrew : (fun y₂ : G ↦
                (coneKernel μ P₀ y₀ * (coneKernel μ P₁ y₁ * coneKernel μ P₂ y₂)) •
                  homCoc ρ γ g₀ y₀ y₁) =
              fun y₂ ↦ coneKernel μ P₂ y₂ • ((coneKernel μ P₀ y₀ * coneKernel μ P₁ y₁) •
                homCoc ρ γ g₀ y₀ y₁) := funext fun y₂ ↦ by rw [smul_smul]; congr 1; ring
          rw [hrew, integral_smul_const, integral_coneKernel hN μ hP₂, one_smul]
      simp_rw [hstep]; exact (MeasureTheory.integral_prod _ (hI2 P₀ P₁ hP₀ hP₁ _ (hF_a g₀))).symm
    have hsub3 : Integrable (fun y : G × G × G ↦
        (coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) •
          homCoc ρ γ y.1 y.2.1 y.2.2 -
        (coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) •
          homCoc ρ γ g₀ y.2.1 y.2.2) μ₃ :=
      (hInt3 _ hG0).sub (hInt3 _ hG1)
    have hadd3 : Integrable (fun y : G × G × G ↦
        (coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) •
          homCoc ρ γ y.1 y.2.1 y.2.2 -
        (coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) •
          homCoc ρ γ g₀ y.2.1 y.2.2 +
        (coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) •
          homCoc ρ γ g₀ y.1 y.2.2) μ₃ :=
      hsub3.add (hInt3 _ hG2)
    unfold smoothC
    rw [← hJ1, ← hJ2, ← hJ3, ← integral_sub (hInt3 _ hG0) (hInt3 _ hG1),
      ← integral_add hsub3 (hInt3 _ hG2), ← integral_sub hadd3 (hInt3 _ hG3)]
    have hzero : (fun y : G × G × G ↦
        (coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) •
          homCoc ρ γ y.1 y.2.1 y.2.2 -
        (coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) •
          homCoc ρ γ g₀ y.2.1 y.2.2 +
        (coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) •
          homCoc ρ γ g₀ y.1 y.2.2 -
        (coneKernel μ P₀ y.1 * (coneKernel μ P₁ y.2.1 * coneKernel μ P₂ y.2.2)) •
          homCoc ρ γ g₀ y.1 y.2.1) = fun _ ↦ (0 : W) := funext fun y ↦ by
      rw [← smul_sub, ← smul_add, ← smul_sub, homCoc_cocycle hγ_coc, smul_zero]
    rw [hzero, integral_zero]
  unfold simplicialPrism smoothCNorm
  change _ - _ + _ - (_ - _ + _) + (_ - _ + _) =
    homCoc ρ γ g₀ g₁ g₂ - (smoothC μ ρ γ P₀ P₁ P₂ - smoothC μ ρ γ P₁ P₁ P₁)
  have hcomb : (∫ y₂, coneKernel μ P₂ y₂ • homCoc ρ γ g₁ g₂ y₂ ∂μ) -
      (∫ y : G × G, (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) •
        homCoc ρ γ g₁ y.1 y.2 ∂(μ.prod μ)) +
      smoothC μ ρ γ P₁ P₁ P₁ -
      ((∫ y₂, coneKernel μ P₂ y₂ • homCoc ρ γ g₀ g₂ y₂ ∂μ) -
        (∫ y : G × G, (coneKernel μ P₀ y.1 * coneKernel μ P₂ y.2) •
          homCoc ρ γ g₀ y.1 y.2 ∂(μ.prod μ)) +
        smoothC μ ρ γ P₀ P₀ P₀) +
      ((∫ y₁, coneKernel μ P₁ y₁ • homCoc ρ γ g₀ g₁ y₁ ∂μ) -
        (∫ y : G × G, (coneKernel μ P₀ y.1 * coneKernel μ P₁ y.2) •
          homCoc ρ γ g₀ y.1 y.2 ∂(μ.prod μ)) +
        smoothC μ ρ γ P₀ P₀ P₀) -
      (homCoc ρ γ g₀ g₁ g₂ - (smoothC μ ρ γ P₀ P₁ P₂ - smoothC μ ρ γ P₁ P₁ P₁)) = 0 := by
    calc _ = ((∫ y₂, coneKernel μ P₂ y₂ • homCoc ρ γ g₁ g₂ y₂ ∂μ) -
            (∫ y₂, coneKernel μ P₂ y₂ • homCoc ρ γ g₀ g₂ y₂ ∂μ) +
            (∫ y₂, coneKernel μ P₂ y₂ • homCoc ρ γ g₀ g₁ y₂ ∂μ) - homCoc ρ γ g₀ g₁ g₂) -
          ((∫ y : G × G, (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) •
              homCoc ρ γ g₁ y.1 y.2 ∂(μ.prod μ)) -
            (∫ y : G × G, (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) •
              homCoc ρ γ g₀ y.1 y.2 ∂(μ.prod μ)) +
            (∫ y₂, coneKernel μ P₂ y₂ • homCoc ρ γ g₀ g₁ y₂ ∂μ) -
            (∫ y₁, coneKernel μ P₁ y₁ • homCoc ρ γ g₀ g₁ y₁ ∂μ)) +
          (smoothC μ ρ γ P₀ P₁ P₂ -
            (∫ y : G × G, (coneKernel μ P₁ y.1 * coneKernel μ P₂ y.2) •
              homCoc ρ γ g₀ y.1 y.2 ∂(μ.prod μ)) +
            (∫ y : G × G, (coneKernel μ P₀ y.1 * coneKernel μ P₂ y.2) •
              homCoc ρ γ g₀ y.1 y.2 ∂(μ.prod μ)) -
            (∫ y : G × G, (coneKernel μ P₀ y.1 * coneKernel μ P₁ y.2) •
              homCoc ρ γ g₀ y.1 y.2 ∂(μ.prod μ))) := by abel
      _ = 0 := by rw [hstep1, sub_self, hstep2, hstep3, sub_zero, add_zero]
  exact sub_eq_zero.mp hcomb

omit [CompleteSpace W] in
theorem continuous_simplicialPrism_one (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) :
    Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ simplicialPrism μ ρ γ 1 g) := by
  let G := Matrix.SpecialLinearGroup (Fin N) 𝕜
  have _ : LocallyCompactSpace G := locCompact_sl 𝕜 N
  have h1 : Continuous (fun g : G ↦ ∫ y₁, coneKernel μ (projCone g) y₁ • homCoc ρ γ 1 g y₁ ∂μ) := by
    rw [continuous_iff_continuousAt]; intro g₀
    obtain ⟨V, hV_cpt, hV_nhds⟩ := exists_compact_mem_nhds g₀
    obtain ⟨C, hC_cpt, hC_zero⟩ := coneBump_compact_support hN
      (hV_cpt.image continuous_projCone) (by rintro _ ⟨g, _, rfl⟩; exact projCone_mem g)
    have hf_cont : Continuous (fun p : G × G ↦
        coneKernel μ (projCone p.1) p.2 • homCoc ρ γ 1 p.1 p.2) := by
      have hK : Continuous (fun p : G × G ↦ coneKernel μ (projCone p.1) p.2) := by
        have hrew : (fun p : G × G ↦ coneKernel μ (projCone p.1) p.2) =
            fun p ↦ (∫ z : G, coneBump (hermOne : HermSpace 𝕜 N) z ∂μ)⁻¹ *
              Function.uncurry (coneBumpAux (𝕜 := 𝕜) (N := N))
                (projCone p.1, (matToPi p.2.1, matToPi p.2⁻¹.1)) :=
          funext fun p ↦ by rw [Function.uncurry_apply_pair, coneKernel_eq_aux]
        rw [hrew]
        exact continuous_const.mul
          ((contDiffOn_coneBumpAux (𝕜 := 𝕜) (N := N)).continuousOn.comp_continuous
            ((continuous_projCone.comp continuous_fst).prodMk
              ((continuous_sl_val.comp continuous_snd).prodMk
                (continuous_sl_inv_val.comp continuous_snd)))
            fun p ↦ ⟨projCone_mem p.1, Set.mem_univ _⟩)
      exact hK.smul ((continuous_homCoc hsc hγ_cont).comp
        (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
    obtain ⟨B, hB⟩ := (hV_cpt.prod hC_cpt).exists_bound_of_continuousOn hf_cont.continuousOn
    refine continuousAt_of_dominated (bound := C.indicator (fun _ ↦ max B 0)) ?_ ?_
      ((integrableOn_const hC_cpt.measure_lt_top.ne).integrable_indicator hC_cpt.measurableSet) ?_
    · filter_upwards [hV_nhds] with g _
      exact (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [hV_nhds] with g hg
      refine ae_of_all _ fun y ↦ ?_
      by_cases hy : y ∈ C
      · simp only [Set.indicator_of_mem hy]
        exact (hB (g, y) ⟨hg, hy⟩).trans (le_max_left _ _)
      · simp only [Set.indicator_of_notMem hy]
        have h0 : coneKernel μ (projCone g) y = 0 := by
          rw [coneKernel_eq_mul_coneBump, hC_zero (projCone g) ⟨g, hg, rfl⟩ y hy, mul_zero]
        rw [h0, zero_smul, norm_zero]
    · exact ae_of_all _ fun y ↦ (hf_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  have h2 : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      ∫ y : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
      (coneKernel μ (projCone (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜)) y.1 *
        coneKernel μ (projCone g) y.2) • homCoc ρ γ 1 y.1 y.2 ∂(μ.prod μ)) := by
    let I₀ := ∫ z : Matrix.SpecialLinearGroup (Fin N) 𝕜, coneBump (hermOne : HermSpace 𝕜 N) z ∂μ
    let M := (MatPi 𝕜 N × MatPi 𝕜 N) × (MatPi 𝕜 N × MatPi 𝕜 N)
    let K : HermSpace 𝕜 N → M → ℝ := fun P m ↦
      (I₀⁻¹ * coneBumpAux (projCone (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜)) m.1) *
        (I₀⁻¹ * coneBumpAux P m.2)
    let emb : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → M :=
      fun y ↦ ((matToPi y.1.1, matToPi y.1⁻¹.1), (matToPi y.2.1, matToPi y.2⁻¹.1))
    have hK_cd : ContDiffOn ℝ (⊤ : ℕ∞) K.uncurry (posDefCone 𝕜 N ×ˢ Set.univ) := by
      have h0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : HermSpace 𝕜 N × M ↦
            I₀⁻¹ * coneBumpAux (projCone (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜)) q.2.1)
          (posDefCone 𝕜 N ×ˢ Set.univ) :=
        contDiffOn_const.mul ((contDiffOn_coneBumpAux (𝕜 := 𝕜) (N := N)).comp
          (contDiff_const.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
          fun _ _ ↦ ⟨projCone_mem 1, Set.mem_univ _⟩)
      have h1' : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : HermSpace 𝕜 N × M ↦
            I₀⁻¹ * coneBumpAux q.1 q.2.2) (posDefCone 𝕜 N ×ˢ Set.univ) :=
        contDiffOn_const.mul ((contDiffOn_coneBumpAux (𝕜 := 𝕜) (N := N)).comp
          (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
          fun q hq ↦ ⟨hq.1, Set.mem_univ _⟩)
      exact h0.mul h1'
    have hemb : Continuous emb :=
      ((continuous_sl_val.comp continuous_fst).prodMk
        (continuous_sl_inv_val.comp continuous_fst)).prodMk
      ((continuous_sl_val.comp continuous_snd).prodMk
        (continuous_sl_inv_val.comp continuous_snd))
    obtain ⟨C₀, hC₀, h0⟩ := coneBump_compact_support hN
      (isCompact_singleton (x := projCone (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜)))
      (Set.singleton_subset_iff.mpr (projCone_mem 1))
    have _ : SecondCountableTopology (Matrix.SpecialLinearGroup (Fin N) 𝕜) := secCount_sl 𝕜 N
    have hcd := contDiffOn_integral_smooth_kernel (μ.prod μ) isOpen_posDefCone hK_cd hemb
      ((continuous_homCoc hsc hγ_cont).comp
        ((continuous_const (y := (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜))).prodMk continuous_id))
      (fun P₀ hP₀ ↦ by
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_posDefCone P₀ hP₀
        have hcb : Metric.closedBall P₀ (ε / 2) ⊆ posDefCone 𝕜 N :=
          (Metric.closedBall_subset_ball (by linarith)).trans hball
        obtain ⟨C₁, hC₁, h1'⟩ := coneBump_compact_support hN (isCompact_closedBall P₀ (ε / 2)) hcb
        refine ⟨ε / 2, half_pos hε, hcb, C₀ ×ˢ C₁, hC₀.prod hC₁, fun P hP y hy ↦ ?_⟩
        dsimp only [K, emb]
        rw [← coneBump_eq_aux, ← coneBump_eq_aux]
        by_cases hy0 : y.1 ∈ C₀
        · have hy1 : y.2 ∉ C₁ := fun h ↦ hy ⟨hy0, h⟩
          rw [h1' P (Metric.ball_subset_closedBall hP) y.2 hy1, mul_zero, mul_zero]
        · rw [h0 (projCone (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜)) rfl y.1 hy0,
            mul_zero, zero_mul])
    have hrew : (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          ∫ y : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜,
            (coneKernel μ (projCone (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜)) y.1 *
              coneKernel μ (projCone g) y.2) • homCoc ρ γ 1 y.1 y.2 ∂(μ.prod μ)) =
        fun g ↦ ∫ y, K (projCone g) (emb y) • homCoc ρ γ 1 y.1 y.2 ∂(μ.prod μ) := funext fun g ↦
      integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only [K, emb, I₀]; rw [coneKernel_eq_aux, coneKernel_eq_aux])
    rw [hrew]
    exact hcd.continuousOn.comp_continuous continuous_projCone projCone_mem
  exact (h1.sub h2).add continuous_const

/-- Smooth `W`-valued `1`-form `coneOneForm` derived from `smoothCNorm`
(`\label{def:br-slf-forms}`). -/
def coneOneForm [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (P₀ P : HermSpace 𝕜 N) : HermSpace 𝕜 N →L[ℝ] W :=
  fderiv ℝ (fun Q ↦ smoothCNorm μ ρ γ P₀ P Q) P

/-- Smooth closed equivariant `W`-valued `2`-form `coneTwoForm` on `posDefCone 𝕜 N`
(`\label{def:br-slf-forms}`). -/
@[expose]
def coneTwoForm [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (P u v : HermSpace 𝕜 N) : W :=
  fderiv ℝ (coneOneForm μ ρ γ hermOne) P u v - fderiv ℝ (coneOneForm μ ρ γ hermOne) P v u

omit [CompleteSpace W] in
@[simp]
theorem coneTwoForm_self [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (P u : HermSpace 𝕜 N) : coneTwoForm μ ρ γ P u u = 0 := sub_self _

omit [CompleteSpace W] in
theorem coneTwoForm_skew [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (P u v : HermSpace 𝕜 N) : coneTwoForm μ ρ γ P u v = -coneTwoForm μ ρ γ P v u := by
  unfold coneTwoForm; abel

omit [CompleteSpace W] in
theorem coneTwoForm_add_left [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (P u₁ u₂ v : HermSpace 𝕜 N) :
    coneTwoForm μ ρ γ P (u₁ + u₂) v = coneTwoForm μ ρ γ P u₁ v + coneTwoForm μ ρ γ P u₂ v := by
  unfold coneTwoForm; simp [map_add]; abel

omit [CompleteSpace W] in
theorem coneTwoForm_add_right [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (P u v₁ v₂ : HermSpace 𝕜 N) :
    coneTwoForm μ ρ γ P u (v₁ + v₂) = coneTwoForm μ ρ γ P u v₁ + coneTwoForm μ ρ γ P u v₂ := by
  unfold coneTwoForm; simp [map_add]; abel

omit [CompleteSpace W] in
theorem coneTwoForm_smul_left [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (P : HermSpace 𝕜 N) (c : ℝ) (u v : HermSpace 𝕜 N) :
    coneTwoForm μ ρ γ P (c • u) v = c • coneTwoForm μ ρ γ P u v := by
  unfold coneTwoForm; simp [map_smul, smul_sub]

omit [CompleteSpace W] in
theorem coneTwoForm_smul_right [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W)
    (P : HermSpace 𝕜 N) (c : ℝ) (u v : HermSpace 𝕜 N) :
    coneTwoForm μ ρ γ P u (c • v) = c • coneTwoForm μ ρ γ P u v := by
  unfold coneTwoForm; simp [map_smul, smul_sub]

omit [CompleteSpace W] in
theorem contDiffOn_smoothCNorm (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun P : HermSpace 𝕜 N × HermSpace 𝕜 N × HermSpace 𝕜 N ↦ smoothCNorm μ ρ γ P.1 P.2.1 P.2.2)
      (posDefCone 𝕜 N ×ˢ (posDefCone 𝕜 N ×ˢ posDefCone 𝕜 N)) := by
  have h1 := contDiffOn_smoothC hN μ hsc hγ_cont
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun P : HermSpace 𝕜 N × HermSpace 𝕜 N × HermSpace 𝕜 N ↦
        smoothC μ ρ γ P.2.1 P.2.1 P.2.1)
      (posDefCone 𝕜 N ×ˢ (posDefCone 𝕜 N ×ˢ posDefCone 𝕜 N)) :=
    h1.comp ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))).contDiffOn
      fun P hP ↦ ⟨hP.2.1, hP.2.1, hP.2.1⟩
  exact h1.sub h2

omit [CompleteSpace W] in
theorem contDiffOn_coneOneForm (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) {P₀ : HermSpace 𝕜 N} (hP₀ : P₀ ∈ posDefCone 𝕜 N) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coneOneForm μ ρ γ P₀) (posDefCone 𝕜 N) := by
  have hcd := contDiffOn_smoothCNorm hN μ hsc hγ_cont
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : HermSpace 𝕜 N × HermSpace 𝕜 N ↦ smoothCNorm μ ρ γ P₀ q.1 q.2)
      (posDefCone 𝕜 N ×ˢ posDefCone 𝕜 N) :=
    hcd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun q hq ↦ ⟨hP₀, hq.1, hq.2⟩
  have hf : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : HermSpace 𝕜 N × HermSpace 𝕜 N ↦
        fderiv ℝ (fun z : HermSpace 𝕜 N × HermSpace 𝕜 N ↦ smoothCNorm μ ρ γ P₀ z.1 z.2) q)
      (posDefCone 𝕜 N ×ˢ posDefCone 𝕜 N) := by
    have h' := h2.fderivWithin (isOpen_posDefCone.prod isOpen_posDefCone).uniqueDiffOn
      (m := (⊤ : ℕ∞)) (by simp)
    exact h'.congr fun q hq ↦
      (fderivWithin_of_isOpen (isOpen_posDefCone.prod isOpen_posDefCone) hq).symm
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun P : HermSpace 𝕜 N ↦
        (fderiv ℝ (fun z : HermSpace 𝕜 N × HermSpace 𝕜 N ↦ smoothCNorm μ ρ γ P₀ z.1 z.2)
          (P, P)).comp (ContinuousLinearMap.inr ℝ (HermSpace 𝕜 N) (HermSpace 𝕜 N)))
      (posDefCone 𝕜 N) :=
    (ContinuousLinearMap.compL ℝ (HermSpace 𝕜 N) (HermSpace 𝕜 N × HermSpace 𝕜 N) W |>.flip
      (ContinuousLinearMap.inr ℝ (HermSpace 𝕜 N) (HermSpace 𝕜 N))).contDiff.comp_contDiffOn
      (hf.comp (contDiff_id.prodMk contDiff_id).contDiffOn fun P hP ↦ ⟨hP, hP⟩)
  refine hcomp.congr fun P hP ↦ ?_
  have hd : HasFDerivAt (fun z : HermSpace 𝕜 N × HermSpace 𝕜 N ↦ smoothCNorm μ ρ γ P₀ z.1 z.2)
      (fderiv ℝ (fun z : HermSpace 𝕜 N × HermSpace 𝕜 N ↦ smoothCNorm μ ρ γ P₀ z.1 z.2) (P, P))
      (P, P) :=
    (h2.differentiableOn (by simp) (P, P) ⟨hP, hP⟩).differentiableAt
      ((isOpen_posDefCone.prod isOpen_posDefCone).mem_nhds ⟨hP, hP⟩) |>.hasFDerivAt
  have hginr : HasFDerivAt (fun Q : HermSpace 𝕜 N ↦ (P, Q))
      (ContinuousLinearMap.inr ℝ (HermSpace 𝕜 N) (HermSpace 𝕜 N)) P :=
    (hasFDerivAt_const P P).prodMk (hasFDerivAt_id P)
  exact (hd.comp P hginr).fderiv

theorem coneOneForm_sub (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    {P₀ P₁ P : HermSpace 𝕜 N}
    (hP₀ : P₀ ∈ posDefCone 𝕜 N) (hP₁ : P₁ ∈ posDefCone 𝕜 N) (hP : P ∈ posDefCone 𝕜 N) :
    coneOneForm μ ρ γ P₁ P - coneOneForm μ ρ γ P₀ P =
      -fderiv ℝ (fun Q ↦ smoothCNorm μ ρ γ P₀ P₁ Q) P := by
  have hcd := contDiffOn_smoothCNorm hN μ hsc hγ_cont
  have hd : ∀ A B : HermSpace 𝕜 N, A ∈ posDefCone 𝕜 N → B ∈ posDefCone 𝕜 N →
      DifferentiableAt ℝ (fun Q ↦ smoothCNorm μ ρ γ A B Q) P := fun A B hA hB ↦
    ((hcd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      fun Q hQ ↦ ⟨hA, hB, hQ⟩).differentiableOn (by simp) P hP).differentiableAt
      (isOpen_posDefCone.mem_nhds hP)
  have hev : (fun Q ↦ smoothCNorm μ ρ γ P₁ P Q - smoothCNorm μ ρ γ P₀ P Q) =ᶠ[𝓝 P]
      fun Q ↦ smoothCNorm μ ρ γ P₀ P₁ P - smoothCNorm μ ρ γ P₀ P₁ Q := by
    filter_upwards [isOpen_posDefCone.mem_nhds hP] with Q hQ
    have hc := smoothCNorm_cocycle hN μ hsc hγ_cont hγ_coc hP₀ hP₁ hP hQ
    have halg : (smoothCNorm μ ρ γ P₁ P Q - smoothCNorm μ ρ γ P₀ P Q) -
        (smoothCNorm μ ρ γ P₀ P₁ P - smoothCNorm μ ρ γ P₀ P₁ Q) =
        smoothCNorm μ ρ γ P₁ P Q - smoothCNorm μ ρ γ P₀ P Q +
        smoothCNorm μ ρ γ P₀ P₁ Q - smoothCNorm μ ρ γ P₀ P₁ P := by abel
    exact sub_eq_zero.mp (halg.trans hc)
  have h1 := ((hd P₁ P hP₁ hP).hasFDerivAt.sub
    (hd P₀ P hP₀ hP).hasFDerivAt).congr_of_eventuallyEq hev.symm
  have h2 := (hasFDerivAt_const (smoothCNorm μ ρ γ P₀ P₁ P) P).sub
    (hd P₀ P₁ hP₀ hP₁).hasFDerivAt
  rw [zero_sub] at h2
  exact h1.unique h2

theorem coneTwoForm_eq_of_base (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    {P₀ P : HermSpace 𝕜 N} (hP₀ : P₀ ∈ posDefCone 𝕜 N) (hP : P ∈ posDefCone 𝕜 N)
    (u v : HermSpace 𝕜 N) :
    fderiv ℝ (coneOneForm μ ρ γ P₀) P u v - fderiv ℝ (coneOneForm μ ρ γ P₀) P v u =
      coneTwoForm μ ρ γ P u v := by
  have hev : (fun Q ↦ coneOneForm μ ρ γ P₀ Q - coneOneForm μ ρ γ hermOne Q) =ᶠ[𝓝 P]
      fun Q ↦ -fderiv ℝ (fun R ↦ smoothCNorm μ ρ γ hermOne P₀ R) Q := by
    filter_upwards [isOpen_posDefCone.mem_nhds hP] with Q hQ
    exact coneOneForm_sub hN μ hsc hγ_cont hγ_coc hermOne_mem_posDefCone hP₀ hQ
  have hθ0 := ((contDiffOn_coneOneForm hN μ hsc hγ_cont hP₀).differentiableOn
    (by simp) P hP).differentiableAt (isOpen_posDefCone.mem_nhds hP)
  have hθ1 := ((contDiffOn_coneOneForm hN μ hsc hγ_cont hermOne_mem_posDefCone).differentiableOn
    (by simp) P hP).differentiableAt (isOpen_posDefCone.mem_nhds hP)
  have hC2 : ContDiffAt ℝ 2 (fun R ↦ smoothCNorm μ ρ γ hermOne P₀ R) P :=
    (((contDiffOn_smoothCNorm hN μ hsc hγ_cont).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      fun Q hQ ↦ ⟨hermOne_mem_posDefCone, hP₀, hQ⟩).contDiffAt
      (isOpen_posDefCone.mem_nhds hP)).of_le (by simp)
  have hfd_eq : fderiv ℝ (coneOneForm μ ρ γ P₀) P - fderiv ℝ (coneOneForm μ ρ γ hermOne) P =
      -fderiv ℝ (fderiv ℝ (fun R ↦ smoothCNorm μ ρ γ hermOne P₀ R)) P := by
    have hsub : fderiv ℝ (fun Q ↦ coneOneForm μ ρ γ P₀ Q - coneOneForm μ ρ γ hermOne Q) P =
        fderiv ℝ (coneOneForm μ ρ γ P₀) P - fderiv ℝ (coneOneForm μ ρ γ hermOne) P :=
      fderiv_sub hθ0 hθ1
    rw [← hsub, hev.fderiv_eq]
    exact fderiv_fun_neg
  have hsymm := (hC2.isSymmSndFDerivAt (by simp)).eq u v
  have hsub_uv : fderiv ℝ (coneOneForm μ ρ γ P₀) P u v -
        fderiv ℝ (coneOneForm μ ρ γ hermOne) P u v =
      -fderiv ℝ (fderiv ℝ (fun R ↦ smoothCNorm μ ρ γ hermOne P₀ R)) P u v := by
    simpa using congrArg (fun L : HermSpace 𝕜 N →L[ℝ] HermSpace 𝕜 N →L[ℝ] W ↦ L u v) hfd_eq
  have hsub_vu : fderiv ℝ (coneOneForm μ ρ γ P₀) P v u -
        fderiv ℝ (coneOneForm μ ρ γ hermOne) P v u =
      -fderiv ℝ (fderiv ℝ (fun R ↦ smoothCNorm μ ρ γ hermOne P₀ R)) P v u := by
    simpa using congrArg (fun L : HermSpace 𝕜 N →L[ℝ] HermSpace 𝕜 N →L[ℝ] W ↦ L v u) hfd_eq
  unfold coneTwoForm
  rw [← sub_eq_zero]
  calc (fderiv ℝ (coneOneForm μ ρ γ P₀) P u v - fderiv ℝ (coneOneForm μ ρ γ P₀) P v u) -
        (fderiv ℝ (coneOneForm μ ρ γ hermOne) P u v -
          fderiv ℝ (coneOneForm μ ρ γ hermOne) P v u)
      = (fderiv ℝ (coneOneForm μ ρ γ P₀) P u v - fderiv ℝ (coneOneForm μ ρ γ hermOne) P u v) -
        (fderiv ℝ (coneOneForm μ ρ γ P₀) P v u -
          fderiv ℝ (coneOneForm μ ρ γ hermOne) P v u) := by abel
    _ = 0 := by rw [hsub_uv, hsub_vu, hsymm, sub_self]

theorem coneOneForm_act (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    {P₀ P : HermSpace 𝕜 N} (hP₀ : P₀ ∈ posDefCone 𝕜 N) (hP : P ∈ posDefCone 𝕜 N)
    (u : HermSpace 𝕜 N) :
    coneOneForm μ ρ γ (hermAct g P₀) (hermAct g P) (hermAct g u) =
      ρ g (coneOneForm μ ρ γ P₀ P u) := by
  have hcd := contDiffOn_smoothCNorm hN μ hsc hγ_cont
  have hd1 : HasFDerivAt (fun Q ↦ smoothCNorm μ ρ γ (hermAct g P₀) (hermAct g P) Q)
      (coneOneForm μ ρ γ (hermAct g P₀) (hermAct g P)) (hermAct g P) :=
    ((hcd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      fun Q hQ ↦ ⟨hermAct_mem_posDefCone g hP₀, hermAct_mem_posDefCone g hP, hQ⟩).differentiableOn
      (by simp) (hermAct g P) (hermAct_mem_posDefCone g hP)).differentiableAt
      (isOpen_posDefCone.mem_nhds (hermAct_mem_posDefCone g hP)) |>.hasFDerivAt
  have hd2 : HasFDerivAt (fun Q ↦ smoothCNorm μ ρ γ P₀ P Q) (coneOneForm μ ρ γ P₀ P) P :=
    ((hcd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      fun Q hQ ↦ ⟨hP₀, hP, hQ⟩).differentiableOn (by simp) P hP).differentiableAt
      (isOpen_posDefCone.mem_nhds hP) |>.hasFDerivAt
  have hev : (fun Q ↦ smoothCNorm μ ρ γ (hermAct g P₀) (hermAct g P) (hermAct g Q)) =ᶠ[𝓝 P]
      fun Q ↦ ρ g (smoothCNorm μ ρ γ P₀ P Q) := by
    filter_upwards [isOpen_posDefCone.mem_nhds hP] with Q hQ
    unfold smoothCNorm
    rw [smoothC_act hN μ hsc hγ_cont g hP₀ hP hQ, smoothC_act hN μ hsc hγ_cont g hP hP hP, map_sub]
  have hL := (hd1.comp P (hermAct g).hasFDerivAt).congr_of_eventuallyEq hev.symm
  have hR := (ρ g).hasFDerivAt.comp P hd2
  exact congrArg (fun L : HermSpace 𝕜 N →L[ℝ] W ↦ L u) (hL.unique hR)

theorem coneTwoForm_act (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) (hγ_coc : IsRepCocycle ρ γ)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N)
    (u v : HermSpace 𝕜 N) :
    coneTwoForm μ ρ γ (hermAct g P) (hermAct g u) (hermAct g v) =
      ρ g (coneTwoForm μ ρ γ P u v) := by
  rw [← coneTwoForm_eq_of_base hN μ hsc hγ_cont hγ_coc
    (hermAct_mem_posDefCone g hermOne_mem_posDefCone) (hermAct_mem_posDefCone g hP)]
  have hdiff : ∀ (P₀ Q : HermSpace 𝕜 N), P₀ ∈ posDefCone 𝕜 N → Q ∈ posDefCone 𝕜 N →
      HasFDerivAt (coneOneForm μ ρ γ P₀) (fderiv ℝ (coneOneForm μ ρ γ P₀) Q) Q := fun P₀ Q hP₀ hQ ↦
    ((contDiffOn_coneOneForm hN μ hsc hγ_cont hP₀).differentiableOn
      (by simp) Q hQ).differentiableAt (isOpen_posDefCone.mem_nhds hQ) |>.hasFDerivAt
  have hterm : ∀ x y : HermSpace 𝕜 N,
      fderiv ℝ (coneOneForm μ ρ γ (hermAct g hermOne)) (hermAct g P) (hermAct g x) (hermAct g y) =
        ρ g (fderiv ℝ (coneOneForm μ ρ γ hermOne) P x y) := fun x y ↦ by
    have hev : (fun Q ↦ coneOneForm μ ρ γ (hermAct g hermOne) (hermAct g Q) (hermAct g y)) =ᶠ[𝓝 P]
        fun Q ↦ ρ g (coneOneForm μ ρ γ hermOne Q y) := by
      filter_upwards [isOpen_posDefCone.mem_nhds hP] with Q hQ
      exact coneOneForm_act hN μ hsc hγ_cont g hermOne_mem_posDefCone hQ y
    have hL := (((ContinuousLinearMap.apply ℝ W (hermAct g y)).hasFDerivAt.comp (hermAct g P)
      (hdiff _ _ (hermAct_mem_posDefCone g hermOne_mem_posDefCone)
        (hermAct_mem_posDefCone g hP))).comp P (hermAct g).hasFDerivAt).congr_of_eventuallyEq
      hev.symm
    have hR := ((ρ g).hasFDerivAt.comp _ (ContinuousLinearMap.apply ℝ W y).hasFDerivAt).comp P
      (hdiff _ _ hermOne_mem_posDefCone hP)
    exact congrArg (fun L : HermSpace 𝕜 N →L[ℝ] W ↦ L x) (hL.unique hR)
  unfold coneTwoForm; rw [hterm u v, hterm v u, map_sub]

omit [CompleteSpace W] in
theorem coneTwoForm_smul (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N)
    {c : ℝ} (hc : 0 < c) (u v : HermSpace 𝕜 N) :
    coneTwoForm μ ρ γ (c • P) (c • u) (c • v) = coneTwoForm μ ρ γ P u v := by
  have hθ_smul : ∀ {Q : HermSpace 𝕜 N}, Q ∈ posDefCone 𝕜 N → ∀ w : HermSpace 𝕜 N,
      coneOneForm μ ρ γ hermOne (c • Q) (c • w) = coneOneForm μ ρ γ hermOne Q w :=
    fun {Q} hQ w ↦ by
      have hcd := contDiffOn_smoothCNorm hN μ hsc hγ_cont
      have hcQ : c • Q ∈ posDefCone 𝕜 N := posDefCone_smul hQ hc
      have hd1 : HasFDerivAt (fun R ↦ smoothCNorm μ ρ γ hermOne (c • Q) R)
          (coneOneForm μ ρ γ hermOne (c • Q)) (c • Q) :=
        ((hcd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
          (fun R hR ↦ ⟨hermOne_mem_posDefCone, hcQ, hR⟩)).differentiableOn
          (by simp) (c • Q) hcQ).differentiableAt (isOpen_posDefCone.mem_nhds hcQ) |>.hasFDerivAt
      have hd2 : HasFDerivAt (fun R ↦ smoothCNorm μ ρ γ hermOne Q R)
          (coneOneForm μ ρ γ hermOne Q) Q :=
        ((hcd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
          fun R hR ↦ ⟨hermOne_mem_posDefCone, hQ, hR⟩).differentiableOn
          (by simp) Q hQ).differentiableAt (isOpen_posDefCone.mem_nhds hQ) |>.hasFDerivAt
      have hev : (fun R ↦ smoothCNorm μ ρ γ hermOne (c • Q) (c • R)) =ᶠ[𝓝 Q]
          fun R ↦ smoothCNorm μ ρ γ hermOne Q R := by
        filter_upwards [isOpen_posDefCone.mem_nhds hQ] with R hR
        unfold smoothCNorm
        have hs1 := smoothC_smul (ρ := ρ) hN μ γ hermOne_mem_posDefCone hQ hR zero_lt_one hc hc
        rw [one_smul] at hs1
        rw [hs1, smoothC_smul (ρ := ρ) hN μ γ hQ hQ hQ hc hc hc]
      have hL := (hd1.comp Q
        ((c • ContinuousLinearMap.id ℝ (HermSpace 𝕜 N)).hasFDerivAt)).congr_of_eventuallyEq
        hev.symm
      exact congrArg (fun L : HermSpace 𝕜 N →L[ℝ] W ↦ L w) (hL.unique hd2)
  have hterm : ∀ x y : HermSpace 𝕜 N,
      fderiv ℝ (coneOneForm μ ρ γ hermOne) (c • P) (c • x) (c • y) =
        fderiv ℝ (coneOneForm μ ρ γ hermOne) P x y := fun x y ↦ by
    have hcP : c • P ∈ posDefCone 𝕜 N := posDefCone_smul hP hc
    have hd1 := ((contDiffOn_coneOneForm hN μ hsc hγ_cont hermOne_mem_posDefCone).differentiableOn
      (by simp) (c • P) hcP).differentiableAt (isOpen_posDefCone.mem_nhds hcP) |>.hasFDerivAt
    have hd2 := ((contDiffOn_coneOneForm hN μ hsc hγ_cont hermOne_mem_posDefCone).differentiableOn
      (by simp) P hP).differentiableAt (isOpen_posDefCone.mem_nhds hP) |>.hasFDerivAt
    have hev : (fun Q ↦ coneOneForm μ ρ γ hermOne (c • Q) (c • y)) =ᶠ[𝓝 P]
        fun Q ↦ coneOneForm μ ρ γ hermOne Q y := by
      filter_upwards [isOpen_posDefCone.mem_nhds hP] with Q hQ; exact hθ_smul hQ y
    have hL := (((ContinuousLinearMap.apply ℝ W (c • y)).hasFDerivAt.comp (c • P) hd1).comp P
      (c • ContinuousLinearMap.id ℝ (HermSpace 𝕜 N)).hasFDerivAt).congr_of_eventuallyEq hev.symm
    have hR := (ContinuousLinearMap.apply ℝ W y).hasFDerivAt.comp P hd2
    exact congrArg (fun L : HermSpace 𝕜 N →L[ℝ] W ↦ L x) (hL.unique hR)
  unfold coneTwoForm; rw [hterm u v, hterm v u]

omit [CompleteSpace W] in
theorem coneTwoForm_radial_zero (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N) (v : HermSpace 𝕜 N) :
    coneTwoForm μ ρ γ P P v = 0 := by
  have hθ_rad : ∀ {Q : HermSpace 𝕜 N}, Q ∈ posDefCone 𝕜 N →
      coneOneForm μ ρ γ hermOne Q Q = 0 := fun {Q} hQ ↦ by
    have hcd := contDiffOn_smoothCNorm hN μ hsc hγ_cont
    have hd : HasFDerivAt (fun R ↦ smoothCNorm μ ρ γ hermOne Q R)
        (coneOneForm μ ρ γ hermOne Q) Q :=
      ((hcd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
        fun R hR ↦ ⟨hermOne_mem_posDefCone, hQ, hR⟩).differentiableOn
        (by simp) Q hQ).differentiableAt (isOpen_posDefCone.mem_nhds hQ) |>.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ (1 + t) • Q) Q (0 : ℝ) := by
      simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).smul_const Q
    have hd' : HasFDerivAt (fun R ↦ smoothCNorm μ ρ γ hermOne Q R)
        (coneOneForm μ ρ γ hermOne Q) ((1 + (0 : ℝ)) • Q) := by
      simpa [one_smul] using hd
    have hcomp := hd'.comp_hasDerivAt (0 : ℝ) hline
    have hev : (fun t : ℝ ↦ smoothCNorm μ ρ γ hermOne Q ((1 + t) • Q)) =ᶠ[𝓝 (0 : ℝ)]
        fun _ ↦ smoothCNorm μ ρ γ hermOne Q Q := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
      have ht' : 0 < 1 + t := by linarith [Set.mem_Ioi.mp ht]
      unfold smoothCNorm
      have hs1 :=
        smoothC_smul (ρ := ρ) hN μ γ hermOne_mem_posDefCone hQ hQ zero_lt_one zero_lt_one ht'
      rw [one_smul, one_smul] at hs1; rw [hs1]
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (0 : ℝ) _)
  have hθ_smul : ∀ {t : ℝ}, 0 < 1 + t →
      coneOneForm μ ρ γ hermOne ((1 + t) • P) ((1 + t) • v) = coneOneForm μ ρ γ hermOne P v :=
    fun {t} ht ↦ by
      have hcd := contDiffOn_smoothCNorm hN μ hsc hγ_cont
      have htP : (1 + t) • P ∈ posDefCone 𝕜 N := posDefCone_smul hP ht
      have hd1 : HasFDerivAt (fun R ↦ smoothCNorm μ ρ γ hermOne ((1 + t) • P) R)
          (coneOneForm μ ρ γ hermOne ((1 + t) • P)) ((1 + t) • P) :=
        ((hcd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
          fun R hR ↦ ⟨hermOne_mem_posDefCone, htP, hR⟩).differentiableOn
          (by simp) ((1 + t) • P) htP).differentiableAt
          (isOpen_posDefCone.mem_nhds htP) |>.hasFDerivAt
      have hd2 : HasFDerivAt (fun R ↦ smoothCNorm μ ρ γ hermOne P R)
          (coneOneForm μ ρ γ hermOne P) P :=
        ((hcd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
          fun R hR ↦ ⟨hermOne_mem_posDefCone, hP, hR⟩).differentiableOn
          (by simp) P hP).differentiableAt (isOpen_posDefCone.mem_nhds hP) |>.hasFDerivAt
      have hev : (fun R ↦ smoothCNorm μ ρ γ hermOne ((1 + t) • P) ((1 + t) • R)) =ᶠ[𝓝 P]
          fun R ↦ smoothCNorm μ ρ γ hermOne P R := by
        filter_upwards [isOpen_posDefCone.mem_nhds hP] with R hR
        unfold smoothCNorm
        have hs1 := smoothC_smul (ρ := ρ) hN μ γ hermOne_mem_posDefCone hP hR zero_lt_one ht ht
        rw [one_smul] at hs1
        rw [hs1, smoothC_smul (ρ := ρ) hN μ γ hP hP hP ht ht ht]
      have hL := (hd1.comp P
        (((1 + t) • ContinuousLinearMap.id ℝ (HermSpace 𝕜 N)).hasFDerivAt)).congr_of_eventuallyEq
        hev.symm
      exact congrArg (fun L : HermSpace 𝕜 N →L[ℝ] W ↦ L v) (hL.unique hd2)
  have hdθ := ((contDiffOn_coneOneForm hN μ hsc hγ_cont hermOne_mem_posDefCone).differentiableOn
    (by simp) P hP).differentiableAt (isOpen_posDefCone.mem_nhds hP) |>.hasFDerivAt
  have heq1 : fderiv ℝ (coneOneForm μ ρ γ hermOne) P P v + coneOneForm μ ρ γ hermOne P v = 0 := by
    have hlineP : HasDerivAt (fun t : ℝ ↦ (1 + t) • P) P (0 : ℝ) := by
      simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).smul_const P
    have hlinev : HasDerivAt (fun t : ℝ ↦ (1 + t) • v) v (0 : ℝ) := by
      simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).smul_const v
    have hdθ' : HasFDerivAt (coneOneForm μ ρ γ hermOne)
        (fderiv ℝ (coneOneForm μ ρ γ hermOne) P) ((1 + (0 : ℝ)) • P) := by
      simpa [one_smul] using hdθ
    have h1 := hdθ'.comp_hasDerivAt (0 : ℝ) hlineP
    have hclm := h1.clm_apply hlinev
    have hev : (fun t : ℝ ↦
        coneOneForm μ ρ γ hermOne ((1 + t) • P) ((1 + t) • v)) =ᶠ[𝓝 (0 : ℝ)]
        fun _ ↦ coneOneForm μ ρ γ hermOne P v := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
      exact hθ_smul (by linarith [Set.mem_Ioi.mp ht])
    have h0 := (hclm.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (0 : ℝ) _)
    simpa [one_smul] using h0
  have heq2 : fderiv ℝ (coneOneForm μ ρ γ hermOne) P v P + coneOneForm μ ρ γ hermOne P v = 0 := by
    have hclm := hdθ.clm_apply (hasFDerivAt_id P)
    have hev : (fun Q ↦ coneOneForm μ ρ γ hermOne Q Q) =ᶠ[𝓝 P] fun _ ↦ (0 : W) := by
      filter_upwards [isOpen_posDefCone.mem_nhds hP] with Q hQ; exact hθ_rad hQ
    have h0 := (hclm.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const (0 : W) P)
    rw [add_comm]
    simpa using congrArg (fun L : HermSpace 𝕜 N →L[ℝ] W ↦ L v) h0
  unfold coneTwoForm
  calc fderiv ℝ (coneOneForm μ ρ γ hermOne) P P v - fderiv ℝ (coneOneForm μ ρ γ hermOne) P v P
      = (fderiv ℝ (coneOneForm μ ρ γ hermOne) P P v + coneOneForm μ ρ γ hermOne P v) -
        (fderiv ℝ (coneOneForm μ ρ γ hermOne) P v P + coneOneForm μ ρ γ hermOne P v) := by abel
    _ = 0 := by rw [heq1, heq2, sub_self]

omit [CompleteSpace W] in
theorem coneTwoForm_closed (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    (hsc : ρ.IsJointlyContinuous)
    {γ : Matrix.SpecialLinearGroup (Fin N) 𝕜 × Matrix.SpecialLinearGroup (Fin N) 𝕜 → W}
    (hγ_cont : Continuous γ) {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N)
    (u v w : HermSpace 𝕜 N) :
    fderiv ℝ (fun Q ↦ coneTwoForm μ ρ γ Q v w) P u -
      fderiv ℝ (fun Q ↦ coneTwoForm μ ρ γ Q u w) P v +
      fderiv ℝ (fun Q ↦ coneTwoForm μ ρ γ Q u v) P w = 0 := by
  have hθ := contDiffOn_coneOneForm hN μ hsc hγ_cont hermOne_mem_posDefCone
  have hθ_at : ContDiffAt ℝ 2 (coneOneForm μ ρ γ hermOne) P :=
    (hθ.contDiffAt (isOpen_posDefCone.mem_nhds hP)).of_le (by simp)
  have hterm : ∀ x y z : HermSpace 𝕜 N,
      fderiv ℝ (fun Q ↦ coneTwoForm μ ρ γ Q y z) P x =
        fderiv ℝ (fderiv ℝ (coneOneForm μ ρ γ hermOne)) P x y z -
        fderiv ℝ (fderiv ℝ (coneOneForm μ ρ γ hermOne)) P x z y := fun x y z ↦ by
    have hd := (hθ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp) |>.hasFDerivAt
    have hd1 := (ContinuousLinearMap.apply ℝ W z).hasFDerivAt.comp _
      ((ContinuousLinearMap.apply ℝ (HermSpace 𝕜 N →L[ℝ] W) y).hasFDerivAt.comp P hd)
    have hd2 := (ContinuousLinearMap.apply ℝ W y).hasFDerivAt.comp _
      ((ContinuousLinearMap.apply ℝ (HermSpace 𝕜 N →L[ℝ] W) z).hasFDerivAt.comp P hd)
    have hfun : (fun Q ↦ coneTwoForm μ ρ γ Q y z) =
        (⇑(ContinuousLinearMap.apply ℝ W z) ∘
          ⇑(ContinuousLinearMap.apply ℝ (HermSpace 𝕜 N →L[ℝ] W) y) ∘
          fderiv ℝ (coneOneForm μ ρ γ hermOne)) -
        (⇑(ContinuousLinearMap.apply ℝ W y) ∘
          ⇑(ContinuousLinearMap.apply ℝ (HermSpace 𝕜 N →L[ℝ] W) z) ∘
          fderiv ℝ (coneOneForm μ ρ γ hermOne)) := rfl
    rw [hfun]
    exact congrArg (fun L : HermSpace 𝕜 N →L[ℝ] W ↦ L x) (hd1.sub hd2).fderiv
  have hsym := hθ_at.isSymmSndFDerivAt (by simp)
  have hs1 : fderiv ℝ (fderiv ℝ (coneOneForm μ ρ γ hermOne)) P u v w =
      fderiv ℝ (fderiv ℝ (coneOneForm μ ρ γ hermOne)) P v u w :=
    congrArg (fun L : HermSpace 𝕜 N →L[ℝ] W ↦ L w) (hsym.eq u v)
  have hs2 : fderiv ℝ (fderiv ℝ (coneOneForm μ ρ γ hermOne)) P u w v =
      fderiv ℝ (fderiv ℝ (coneOneForm μ ρ γ hermOne)) P w u v :=
    congrArg (fun L : HermSpace 𝕜 N →L[ℝ] W ↦ L v) (hsym.eq u w)
  have hs3 : fderiv ℝ (fderiv ℝ (coneOneForm μ ρ γ hermOne)) P v w u =
      fderiv ℝ (fderiv ℝ (coneOneForm μ ρ γ hermOne)) P w v u :=
    congrArg (fun L : HermSpace 𝕜 N →L[ℝ] W ↦ L u) (hsym.eq v w)
  rw [hterm u v w, hterm v u w, hterm w u v, hs1, hs2, hs3]; abel

end SmoothedCocycle

end PaperLib.Algebra.KTheory.BorelRegulator.SiegelL2Forms

end
