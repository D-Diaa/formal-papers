/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.ExpDecaySchwartz
public import PaperLib.Analysis.LocallyConvex.Bornological
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import PaperLib.Analysis.Distribution.SchwartzSpace.FourierContourShift
import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Analytic Rapid-Decay Functions on Vertical Strips and the 1D Fourier–Mellin Isomorphism

This module develops the strip-holomorphic rapidly decaying space `AnalyticRapidDecay I`
($\mathcal{AS}(\mathbb{C}_I)$) on `verticalStrip I = {s : ℂ | s.re ∈ I}` and constructs the
Fréchet-space 1D Fourier–Mellin topological linear isomorphism
`mellinCLE : ExpDecaySchwartz I ≃L[ℂ] AnalyticRapidDecay I` for any nonempty open convex
`I ⊆ ℝ`.

## Main declarations

- `HarmonicAnalysis.SchwartzBruhat.AnalyticRapidDecay`: $\mathcal{AS}(\mathbb{C}_I)$
  with `AnalyticRapidDecay.eval`, `AnalyticRapidDecay.seminorm`,
  `AnalyticRapidDecay.withSeminorms`, `AnalyticRapidDecay.instCompleteSpace`,
  `AnalyticRapidDecay.isFrechetSpace`, and `AnalyticRapidDecay.sliceSchwartzCLM`.
- `HarmonicAnalysis.SchwartzBruhat.mellinCLM`, `mellinInvCLM`, `mellinCLE`, `mellinCLE_apply`,
  `mellinCLE_symm_apply`: topological linear isomorphism
  `ExpDecaySchwartz I ≃L[ℂ] AnalyticRapidDecay I`.
- `HarmonicAnalysis.SchwartzBruhat.logGaussian`, `logGaussian_ne_zero`,
  `mellinCLM_logGaussian_ne_zero`: concrete non-vacuity witness `t ↦ exp(-(log t)^2)`.

## Source correspondence

- Standard 1D Fourier–Mellin Fréchet isomorphism between exponentially weighted Schwartz spaces
  on $\mathbb{R}_{>0}$ and rapidly decaying holomorphic functions on vertical strips $\mathbb{C}_I$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff FourierTransform NNReal Real SchwartzMap Uniformity

namespace HarmonicAnalysis.SchwartzBruhat

private lemma exists_Icc_sub_of_isOpen {I : Set ℝ} (hI : IsOpen I) {a : ℝ} (ha : a ∈ I) :
    ∃ R : ℝ, 0 < R ∧ Set.Icc (a - R) (a + R) ⊆ I := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI a ha
  refine ⟨r / 2, half_pos hr, fun x hx ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]

private lemma contDiff_ofReal_exp_mul (a : ℝ) :
    ContDiff ℝ ∞ (fun v : ℝ ↦ (Real.exp (a * v) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-! ### Strip-holomorphic rapidly decaying space `AnalyticRapidDecay I` -/

/-- The vertical strip `verticalStrip I` is open whenever `I` is open. -/
theorem isOpen_verticalStrip {I : Set ℝ} (hI : IsOpen I) : IsOpen (verticalStrip I) :=
  hI.preimage Complex.continuous_re

/-- The space $\mathcal{AS}(\mathbb{C}_I)$ of holomorphic functions on `verticalStrip I` decaying
rapidly along vertical lines, uniformly on every closed sub-strip `[a, b] × ℝ ⊆ verticalStrip I`. -/
structure AnalyticRapidDecay (I : Set ℝ) where
  /-- The underlying function on the strip `verticalStrip I`. -/
  toFun : verticalStrip I → ℂ
  /-- Holomorphicity on `verticalStrip I` (extended by `0` outside). -/
  holomorphic' :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ @dite ℂ (s ∈ verticalStrip I) (Classical.propDecidable _)
        (fun hs ↦ toFun ⟨s, hs⟩) (fun _ ↦ 0))
      (verticalStrip I)
  /-- Uniform rapid decay along vertical lines on every closed sub-strip `[a, b] ⊆ I`. -/
  rapidDecay' : ∀ a b : ℝ, ∀ hab : Set.Icc a b ⊆ I, ∀ k : ℕ, ∃ C : ℝ,
    ∀ (s : ℂ) (hs : s.re ∈ Set.Icc a b), (1 + |s.im|) ^ k * ‖toFun ⟨s, hab hs⟩‖ ≤ C

namespace AnalyticRapidDecay

variable {I : Set ℝ}

/-- Coercion from `AnalyticRapidDecay I` to functions `verticalStrip I → ℂ`. -/
instance instFunLike : FunLike (AnalyticRapidDecay I) (verticalStrip I) ℂ where
  coe := toFun
  coe_injective F G h := by cases F; cases G; congr

@[simp] theorem coe_mk (F : verticalStrip I → ℂ) (hh) (hr) :
    ((⟨F, hh, hr⟩ : AnalyticRapidDecay I) : verticalStrip I → ℂ) = F := rfl

@[ext] theorem ext {F G : AnalyticRapidDecay I} (h : ∀ s, F s = G s) : F = G := DFunLike.ext F G h

/-- Extension by `0` of `F : AnalyticRapidDecay I` to all of `ℂ`. -/
noncomputable def eval (F : AnalyticRapidDecay I) (s : ℂ) : ℂ :=
  @dite ℂ (s ∈ verticalStrip I) (Classical.propDecidable _) (fun hs ↦ F ⟨s, hs⟩) (fun _ ↦ 0)

@[simp] theorem eval_of_mem (F : AnalyticRapidDecay I) {s : ℂ} (hs : s ∈ verticalStrip I) :
    F.eval s = F ⟨s, hs⟩ := by simp [eval, hs]

@[simp] theorem eval_of_not_mem (F : AnalyticRapidDecay I) {s : ℂ} (hs : s ∉ verticalStrip I) :
    F.eval s = 0 := by simp [eval, hs]

/-- `F.eval` is complex differentiable on `verticalStrip I`. -/
theorem differentiableOn_eval (F : AnalyticRapidDecay I) :
    DifferentiableOn ℂ F.eval (verticalStrip I) := F.holomorphic'

/-- Zero element of `AnalyticRapidDecay I`. -/
instance instZero : Zero (AnalyticRapidDecay I) :=
  ⟨⟨0, (differentiableOn_const 0).congr fun s hs ↦ by simp [hs],
    fun _ _ _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩⟩⟩

/-- Pointwise addition on `AnalyticRapidDecay I`. -/
instance instAdd : Add (AnalyticRapidDecay I) where
  add F G :=
    { toFun := fun s ↦ F s + G s
      holomorphic' := (F.holomorphic'.add G.holomorphic').congr fun s hs ↦ by
        simp only [Pi.add_apply, hs, ↓reduceDIte]; rfl
      rapidDecay' := fun a b hab k ↦ by
        obtain ⟨C₁, hC₁⟩ := F.rapidDecay' a b hab k; obtain ⟨C₂, hC₂⟩ := G.rapidDecay' a b hab k
        refine ⟨C₁ + C₂, fun s hs ↦ ?_⟩
        calc (1 + |s.im|) ^ k * ‖F ⟨s, hab hs⟩ + G ⟨s, hab hs⟩‖
            ≤ (1 + |s.im|) ^ k * (‖F ⟨s, hab hs⟩‖ + ‖G ⟨s, hab hs⟩‖) := by
              gcongr; exact norm_add_le _ _
          _ ≤ C₁ + C₂ := by rw [mul_add]; exact add_le_add (hC₁ s hs) (hC₂ s hs) }

/-- Pointwise negation on `AnalyticRapidDecay I`. -/
instance instNeg : Neg (AnalyticRapidDecay I) where
  neg F :=
    { toFun := fun s ↦ -F s
      holomorphic' := F.holomorphic'.neg.congr fun s hs ↦ by
        simp only [Pi.neg_apply, hs, ↓reduceDIte]; rfl
      rapidDecay' := fun a b hab k ↦ by
        obtain ⟨C, hC⟩ := F.rapidDecay' a b hab k
        exact ⟨C, fun s hs ↦ by rw [norm_neg]; exact hC s hs⟩ }

/-- Complex scalar multiplication on `AnalyticRapidDecay I`. -/
instance instSMulComplex : SMul ℂ (AnalyticRapidDecay I) where
  smul c F :=
    { toFun := fun s ↦ c * F s
      holomorphic' := (F.holomorphic'.const_mul c).congr fun s hs ↦ by
        simp only [hs, ↓reduceDIte]; rfl
      rapidDecay' := fun a b hab k ↦ by
        obtain ⟨C, hC⟩ := F.rapidDecay' a b hab k; refine ⟨‖c‖ * C, fun s hs ↦ ?_⟩
        rw [norm_mul, mul_left_comm]; exact mul_le_mul_of_nonneg_left (hC s hs) (norm_nonneg c) }

/-- Real scalar multiplication on `AnalyticRapidDecay I`, induced from `ℂ`. -/
instance instSMulReal : SMul ℝ (AnalyticRapidDecay I) := ⟨fun r F ↦ (r : ℂ) • F⟩

/-- Additive commutative group structure on `AnalyticRapidDecay I`. -/
instance instAddCommGroup : AddCommGroup (AnalyticRapidDecay I) where
  add_assoc F G H := ext fun s ↦ add_assoc (F s) (G s) (H s)
  zero_add F := ext fun s ↦ zero_add (F s)
  add_zero F := ext fun s ↦ add_zero (F s)
  add_comm F G := ext fun s ↦ add_comm (F s) (G s)
  neg_add_cancel F := ext fun s ↦ neg_add_cancel (F s)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem zero_apply (s : verticalStrip I) : (0 : AnalyticRapidDecay I) s = 0 := rfl

@[simp] theorem add_apply (F G : AnalyticRapidDecay I) (s : verticalStrip I) :
    (F + G) s = F s + G s := rfl

@[simp] theorem neg_apply (F : AnalyticRapidDecay I) (s : verticalStrip I) : (-F) s = -F s := rfl

@[simp] theorem sub_apply (F G : AnalyticRapidDecay I) (s : verticalStrip I) :
    (F - G) s = F s - G s := by rw [sub_eq_add_neg]; exact (sub_eq_add_neg (F s) (G s)).symm

@[simp] theorem smul_apply (c : ℂ) (F : AnalyticRapidDecay I) (s : verticalStrip I) :
    (c • F) s = c * F s := rfl

@[simp] theorem real_smul_apply (r : ℝ) (F : AnalyticRapidDecay I) (s : verticalStrip I) :
    (r • F) s = (r : ℂ) * F s := rfl

/-- `ℂ`-vector space structure on `AnalyticRapidDecay I`. -/
instance instModuleComplex : Module ℂ (AnalyticRapidDecay I) where
  one_smul F := ext fun s ↦ one_mul (F s)
  mul_smul c₁ c₂ F := ext fun s ↦ mul_assoc c₁ c₂ (F s)
  smul_zero c := ext fun _ ↦ mul_zero c
  smul_add c F G := ext fun s ↦ mul_add c (F s) (G s)
  add_smul c₁ c₂ F := ext fun s ↦ add_mul c₁ c₂ (F s)
  zero_smul F := ext fun s ↦ zero_mul (F s)

/-- `ℝ`-vector space structure on `AnalyticRapidDecay I`. -/
instance instModuleReal : Module ℝ (AnalyticRapidDecay I) where
  one_smul F := ext fun s ↦ by simp
  mul_smul r₁ r₂ F := ext fun s ↦ by simp [mul_assoc]
  smul_zero r := ext fun _ ↦ by simp
  smul_add r F G := ext fun s ↦ by simp
  add_smul r₁ r₂ F := ext fun s ↦ by simp [add_mul]
  zero_smul F := ext fun s ↦ by simp

/-- Compatibility of real and complex scalar multiplication on `AnalyticRapidDecay I`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (AnalyticRapidDecay I) where
  smul_assoc r c F := ext fun s ↦ by simp [Complex.real_smul, mul_assoc]

/-- The strip seminorm `sup_{s.re ∈ [a, b]} (1 + |s.im|)^k * ‖F s‖` on `AnalyticRapidDecay I`. -/
noncomputable def seminorm (a b : ℝ) (hab : Set.Icc a b ⊆ I) (k : ℕ) :
    Seminorm ℂ (AnalyticRapidDecay I) :=
  let aux (F : AnalyticRapidDecay I) : ℝ :=
    sInf {C : ℝ | 0 ≤ C ∧
      ∀ (s : ℂ) (hs : s.re ∈ Set.Icc a b), (1 + |s.im|) ^ k * ‖F ⟨s, hab hs⟩‖ ≤ C}
  have hne (F : AnalyticRapidDecay I) : {C : ℝ | 0 ≤ C ∧
      ∀ (s : ℂ) (hs : s.re ∈ Set.Icc a b), (1 + |s.im|) ^ k * ‖F ⟨s, hab hs⟩‖ ≤ C}.Nonempty := by
    obtain ⟨C, hC⟩ := F.rapidDecay' a b hab k
    exact ⟨max C 0, le_max_right _ _, fun s hs ↦ (hC s hs).trans (le_max_left _ _)⟩
  have hbdd (F : AnalyticRapidDecay I) : BddBelow {C : ℝ | 0 ≤ C ∧
      ∀ (s : ℂ) (hs : s.re ∈ Set.Icc a b), (1 + |s.im|) ^ k * ‖F ⟨s, hab hs⟩‖ ≤ C} :=
    ⟨0, fun _ h ↦ h.1⟩
  have hnn (F : AnalyticRapidDecay I) : 0 ≤ aux F := Real.sInf_nonneg fun _ h ↦ h.1
  have hle (F : AnalyticRapidDecay I) (s : ℂ) (hs : s.re ∈ Set.Icc a b) :
      (1 + |s.im|) ^ k * ‖F ⟨s, hab hs⟩‖ ≤ aux F := le_csInf (hne F) fun _ h ↦ h.2 s hs
  Seminorm.ofSMulLE aux
    (le_antisymm (csInf_le (hbdd 0) ⟨le_rfl, fun _ _ ↦ by simp⟩) (hnn 0))
    (fun F G ↦ csInf_le (hbdd (F + G)) ⟨add_nonneg (hnn F) (hnn G), fun s hs ↦ by
      calc (1 + |s.im|) ^ k * ‖F ⟨s, hab hs⟩ + G ⟨s, hab hs⟩‖
          ≤ (1 + |s.im|) ^ k * (‖F ⟨s, hab hs⟩‖ + ‖G ⟨s, hab hs⟩‖) := by
            gcongr; exact norm_add_le _ _
        _ ≤ aux F + aux G := by rw [mul_add]; exact add_le_add (hle F s hs) (hle G s hs)⟩)
    (fun c F ↦ csInf_le (hbdd (c • F)) ⟨mul_nonneg (norm_nonneg c) (hnn F), fun s hs ↦ by
      rw [smul_apply, norm_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hle F s hs) (norm_nonneg c)⟩)

/-- Pointwise domination by `AnalyticRapidDecay.seminorm`. -/
theorem le_seminorm (a b : ℝ) (hab : Set.Icc a b ⊆ I) (k : ℕ)
    (F : AnalyticRapidDecay I) {s : ℂ} (hs : s.re ∈ Set.Icc a b) :
    (1 + |s.im|) ^ k * ‖F ⟨s, hab hs⟩‖ ≤ seminorm a b hab k F := by
  obtain ⟨C, hC⟩ := F.rapidDecay' a b hab k
  exact le_csInf ⟨max C 0, le_max_right _ _, fun z hz ↦ (hC z hz).trans (le_max_left _ _)⟩
    fun _ h ↦ h.2 s hs

/-- Upper-bound characterization of `AnalyticRapidDecay.seminorm`. -/
theorem seminorm_le_bound (a b : ℝ) (hab : Set.Icc a b ⊆ I) (k : ℕ)
    (F : AnalyticRapidDecay I) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (s : ℂ) (hs : s.re ∈ Set.Icc a b), (1 + |s.im|) ^ k * ‖F ⟨s, hab hs⟩‖ ≤ B) :
    seminorm a b hab k F ≤ B := csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hB, h⟩

/-- The defining family of seminorms on `AnalyticRapidDecay I`, indexed by closed sub-strips
`[a, b] ⊆ I` and polynomial weights `k : ℕ`. -/
noncomputable def seminormFamily (I : Set ℝ) :
    SeminormFamily ℂ (AnalyticRapidDecay I) {p : (ℝ × ℝ) × ℕ // Set.Icc p.1.1 p.1.2 ⊆ I} :=
  fun p ↦ seminorm p.1.1.1 p.1.1.2 p.2 p.1.2

@[simp] theorem seminormFamily_apply (I : Set ℝ)
    (p : {p : (ℝ × ℝ) × ℕ // Set.Icc p.1.1 p.1.2 ⊆ I}) :
    seminormFamily I p = seminorm p.1.1.1 p.1.1.2 p.2 p.1.2 := rfl

/-- Uniform structure on `AnalyticRapidDecay I` induced by `seminormFamily I`. -/
noncomputable instance instUniformSpace : UniformSpace (AnalyticRapidDecay I) :=
  (seminormFamily I).addGroupFilterBasis.uniformSpace

/-- `AnalyticRapidDecay I` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (AnalyticRapidDecay I) :=
  (seminormFamily I).addGroupFilterBasis.isUniformAddGroup

/-- `AnalyticRapidDecay I` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (AnalyticRapidDecay I) :=
  (seminormFamily I).addGroupFilterBasis.isTopologicalAddGroup

/-- The topology on `AnalyticRapidDecay I` is generated by `seminormFamily I`. -/
theorem withSeminorms (I : Set ℝ) : WithSeminorms (seminormFamily I) := ⟨rfl⟩

/-- Complex scalar multiplication is continuous on `AnalyticRapidDecay I`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (AnalyticRapidDecay I) :=
  (seminormFamily I).moduleFilterBasis.continuousSMul

/-- Real scalar multiplication is continuous on `AnalyticRapidDecay I`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (AnalyticRapidDecay I) :=
  IsScalarTower.continuousSMul ℂ

/-- `AnalyticRapidDecay I` is locally convex over `ℝ`. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (AnalyticRapidDecay I) :=
  (withSeminorms I).toLocallyConvexSpace

open scoped ComplexOrder in
/-- `AnalyticRapidDecay I` is locally convex over `ℂ`. -/
instance instLocallyConvexSpaceComplex : LocallyConvexSpace ℂ (AnalyticRapidDecay I) :=
  LocallyConvexSpace.of_real

/-- `AnalyticRapidDecay I` is Hausdorff (`T2Space`) for every `I ⊆ ℝ`. -/
instance instT2Space : T2Space (AnalyticRapidDecay I) := by
  have _ : T1Space (AnalyticRapidDecay I) :=
    (withSeminorms I).T1_of_separating fun F hF ↦ by
      have hex : ∃ s : verticalStrip I, F s ≠ 0 := by
        by_contra h; push Not at h; exact hF (ext h)
      obtain ⟨⟨s, hs⟩, hne⟩ := hex
      have hsub : Set.Icc s.re s.re ⊆ I := fun x hx ↦ by rw [Set.Icc_self] at hx; rwa [hx]
      refine ⟨⟨((s.re, s.re), 0), hsub⟩, fun hzero ↦ hne ?_⟩
      have hle := le_seminorm s.re s.re hsub 0 F (s := s) ⟨le_rfl, le_rfl⟩
      change seminorm s.re s.re hsub 0 F = 0 at hzero
      rw [hzero, pow_zero, one_mul] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  infer_instance

private lemma cauchy_strip_bound {l : Filter (AnalyticRapidDecay I)} (hl : Cauchy l)
    {g : verticalStrip I → ℂ}
    (hg : ∀ s : verticalStrip I, Tendsto (fun F : AnalyticRapidDecay I ↦ F s) l (𝓝 (g s)))
    (a b : ℝ) (hab : Set.Icc a b ⊆ I) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ∈ l, ∀ F ∈ S, ∀ (s : ℂ) (hs : s.re ∈ Set.Icc a b),
      (1 + |s.im|) ^ k * ‖F ⟨s, hab hs⟩ - g ⟨s, hab hs⟩‖ ≤ ε := by
  have : l.NeBot := hl.1
  let idx : {p : (ℝ × ℝ) × ℕ // Set.Icc p.1.1 p.1.2 ⊆ I} := ⟨((a, b), k), hab⟩
  have hU : {p : AnalyticRapidDecay I × AnalyticRapidDecay I |
      p.2 - p.1 ∈ (({idx} : Finset _).sup (seminormFamily I)).ball 0 ε} ∈
        𝓤 (AnalyticRapidDecay I) :=
    ((withSeminorms I).hasBasis_zero_ball.uniformity_of_nhds_zero).mem_of_mem (i := ({idx}, ε)) hε
  obtain ⟨S, hSl, hSS⟩ := Filter.mem_prod_self_iff.mp (hl.2 hU)
  refine ⟨S, hSl, fun F hFS s hs ↦ ?_⟩
  refine le_of_tendsto (((tendsto_const_nhds.sub (hg ⟨s, hab hs⟩)).norm).const_mul _) ?_
  filter_upwards [hSl] with G hGS
  have hmem : G - F ∈ (seminormFamily I idx).ball 0 ε := by
    simpa only [Set.mem_ofPred_eq, Finset.sup_singleton] using hSS (Set.mk_mem_prod hFS hGS)
  have h1 : seminorm a b hab k (G - F) < ε := by
    simpa only [seminormFamily, Seminorm.mem_ball_zero] using hmem
  rw [← neg_sub, map_neg_eq_map] at h1
  exact (le_seminorm a b hab k (F - G) hs).trans h1.le

/-- When `I` is open, `AnalyticRapidDecay I` is a complete uniform space. -/
instance instCompleteSpace [Fact (IsOpen I)] : CompleteSpace (AnalyticRapidDecay I) := by
  have hI_open : IsOpen I := Fact.out
  refine ⟨fun {l} hl ↦ ?_⟩
  have : l.NeBot := hl.1
  have heval_uc : ∀ s : verticalStrip I,
      UniformContinuous (fun F : AnalyticRapidDecay I ↦ F s) := by
    intro ⟨s, hs⟩
    have hsub : Set.Icc s.re s.re ⊆ I := fun x hx ↦ by rw [Set.Icc_self] at hx; rwa [hx]
    let φ : AnalyticRapidDecay I →ₗ[ℂ] ℂ :=
      { toFun := fun F ↦ F ⟨s, hs⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hcont : Continuous φ :=
      WithSeminorms.continuous_of_isBounded (withSeminorms I) (norm_withSeminorms ℂ ℂ) φ
        fun _ ↦ ⟨{⟨((s.re, s.re), 0), hsub⟩}, 1, fun F ↦ by
          simpa [seminormFamily, φ] using le_seminorm s.re s.re hsub 0 F ⟨le_rfl, le_rfl⟩⟩
    exact uniformContinuous_of_continuousAt_zero φ.toAddMonoidHom hcont.continuousAt
  choose g hg using fun s : verticalStrip I ↦ CompleteSpace.complete (hl.map (heval_uc s))
  let gExt (s : ℂ) : ℂ :=
    @dite ℂ (s ∈ verticalStrip I) (Classical.propDecidable _) (fun hs ↦ g ⟨s, hs⟩) (fun _ ↦ 0)
  have htlu : TendstoLocallyUniformlyOn (fun F : AnalyticRapidDecay I ↦ F.eval) gExt l
      (verticalStrip I) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε s₀ hs₀
    obtain ⟨R, hR, hsub⟩ := exists_Icc_sub_of_isOpen hI_open hs₀
    obtain ⟨S, hSl, hS⟩ := cauchy_strip_bound hl hg (s₀.re - R) (s₀.re + R) hsub 0 (half_pos hε)
    refine ⟨{s : ℂ | s.re ∈ Set.Ioo (s₀.re - R) (s₀.re + R)},
      nhdsWithin_le_nhds ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
        ⟨by linarith, by linarith⟩), ?_⟩
    filter_upwards [hSl] with F hFS s hsU
    have hsIcc : s.re ∈ Set.Icc (s₀.re - R) (s₀.re + R) := ⟨hsU.1.le, hsU.2.le⟩
    have hs_mem : s ∈ verticalStrip I := hsub hsIcc
    rw [dist_eq_norm, eval_of_mem F hs_mem, show gExt s = g ⟨s, hs_mem⟩ by simp [gExt, hs_mem],
      norm_sub_rev]
    have hle := hS F hFS s hsIcc; simp only [pow_zero, one_mul] at hle
    exact hle.trans_lt (half_lt_self hε)
  let G₀ : AnalyticRapidDecay I :=
    ⟨g, htlu.differentiableOn (.of_forall fun F ↦ F.holomorphic') (isOpen_verticalStrip hI_open),
      fun a b hab k ↦ by
        obtain ⟨S, hSl, hS⟩ := cauchy_strip_bound hl hg a b hab k zero_lt_one
        obtain ⟨F, hFS⟩ := l.nonempty_of_mem hSl
        refine ⟨1 + seminorm a b hab k F, fun s hs ↦ ?_⟩
        have htri : ‖g ⟨s, hab hs⟩‖ ≤ ‖F ⟨s, hab hs⟩ - g ⟨s, hab hs⟩‖ + ‖F ⟨s, hab hs⟩‖ := by
          have h1 := norm_add_le (g ⟨s, hab hs⟩ - F ⟨s, hab hs⟩) (F ⟨s, hab hs⟩)
          rwa [sub_add_cancel, norm_sub_rev] at h1
        calc (1 + |s.im|) ^ k * ‖g ⟨s, hab hs⟩‖
            ≤ (1 + |s.im|) ^ k * (‖F ⟨s, hab hs⟩ - g ⟨s, hab hs⟩‖ + ‖F ⟨s, hab hs⟩‖) := by gcongr
          _ ≤ 1 + seminorm a b hab k F := by
              rw [mul_add]; exact add_le_add (hS F hFS s hs) (le_seminorm a b hab k F hs)⟩
  refine ⟨G₀, ?_⟩
  change Tendsto id l (𝓝 G₀)
  rw [(withSeminorms I).tendsto_nhds id G₀]
  rintro ⟨⟨⟨a, b⟩, k⟩, hab⟩ ε hε
  obtain ⟨S, hSl, hS⟩ := cauchy_strip_bound hl hg a b hab k (half_pos hε)
  filter_upwards [hSl] with F hFS
  exact (seminorm_le_bound a b hab k (F - G₀) (half_pos hε).le fun s hs ↦ hS F hFS s hs).trans_lt
    (half_lt_self hε)

private lemma withSeminorms_exhausting {a b : ℕ → ℝ} (hab_sub : ∀ m, Set.Icc (a m) (b m) ⊆ I)
    (hexh : ∀ K : Set ℝ, IsCompact K → K ⊆ I → ∃ m, K ⊆ Set.Icc (a m) (b m)) :
    WithSeminorms (fun p : ℕ × ℕ ↦ seminorm (a p.1) (b p.1) (hab_sub p.1) p.2) := by
  refine (withSeminorms I).congr ?_ ?_
  · rintro ⟨m, k⟩; exact ⟨{⟨((a m, b m), k), hab_sub m⟩}, 1, by simp [seminormFamily]⟩
  · rintro ⟨⟨⟨α, β⟩, k⟩, hαβ⟩
    obtain ⟨m, hm⟩ := hexh (Set.Icc α β) isCompact_Icc hαβ
    refine ⟨{(m, k)}, 1, fun F ↦ ?_⟩
    simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply,
      seminormFamily]
    exact seminorm_le_bound α β hαβ k F (apply_nonneg _ F) fun s hs ↦
      le_seminorm (a m) (b m) (hab_sub m) k F (hm hs)

/-- For every nonempty open convex `I ⊆ ℝ`, `AnalyticRapidDecay I` is a complex Fréchet space. -/
theorem isFrechetSpace (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty) :
    IsFrechetSpace ℂ (AnalyticRapidDecay I) := by
  have _ : Fact (IsOpen I) := ⟨hI_open⟩
  obtain ⟨a, b, _, hab_sub, _, _, hexh⟩ := exists_exhausting_Icc hI_open hI_conv hI_ne
  exact IsFrechetSpace.of_withSeminorms (withSeminorms_exhausting hab_sub hexh)

private lemma differentiableOn_iteratedDeriv {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (n : ℕ) : DifferentiableOn ℂ (iteratedDeriv n f) U := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact (ih.analyticOnNhd hU).deriv.differentiableOn

private lemma iteratedDeriv_vertical_slice (hI_open : IsOpen I) (a : I)
    (F : AnalyticRapidDecay I) (n : ℕ) :
    iteratedDeriv n (fun y : ℝ ↦ F.eval ((a.1 : ℂ) + (y : ℂ) * Complex.I)) =
      fun y : ℝ ↦ Complex.I ^ n * iteratedDeriv n F.eval ((a.1 : ℂ) + (y : ℂ) * Complex.I) := by
  induction n with
  | zero => ext y; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]; ext y
    let γ (t : ℝ) : ℂ := (a.1 : ℂ) + (t : ℂ) * Complex.I
    have hγ : HasDerivAt γ Complex.I y :=
      (by simpa only [id_eq, Complex.ofReal_one, one_mul] using
        ((hasDerivAt_id y).ofReal_comp).mul_const Complex.I :
        HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I y).const_add (a.1 : ℂ)
    have hdiff : DifferentiableAt ℂ (iteratedDeriv n F.eval) (γ y) :=
      (differentiableOn_iteratedDeriv (isOpen_verticalStrip hI_open)
        F.holomorphic' n).differentiableAt
        ((isOpen_verticalStrip hI_open).mem_nhds (by simp [γ, a.2]))
    have hcomp : HasDerivAt (fun t : ℝ ↦ iteratedDeriv n F.eval (γ t))
        (Complex.I * deriv (iteratedDeriv n F.eval) (γ y)) y := by
      simpa [Function.comp_def] using HasDerivAt.scomp y hdiff.hasDerivAt hγ
    rw [(hcomp.const_mul (Complex.I ^ n)).deriv, iteratedDeriv_succ]; ring

private lemma slice_cauchy_bound (hI_open : IsOpen I) (a : I) {R : ℝ} (hR : 0 < R)
    (hR_sub : Set.Icc (a.1 - R) (a.1 + R) ⊆ I) (F : AnalyticRapidDecay I) (k n : ℕ) (y : ℝ) :
    ‖y‖ ^ k * ‖iteratedDeriv n (fun t : ℝ ↦ F.eval ((a.1 : ℂ) + (t : ℂ) * Complex.I)) y‖ ≤
      ((n.factorial : ℝ) * (1 + R) ^ k / R ^ n) *
        seminorm (a.1 - R) (a.1 + R) hR_sub k F := by
  set c : ℂ := (a.1 : ℂ) + (y : ℂ) * Complex.I
  rw [iteratedDeriv_vertical_slice hI_open a F n, norm_mul, norm_pow, Complex.norm_I, one_pow,
    one_mul]
  have hre_Icc {z : ℂ} (hzc : ‖z - c‖ ≤ R) : z.re ∈ Set.Icc (a.1 - R) (a.1 + R) := by
    have hre : |z.re - a.1| ≤ R := by
      rw [show z.re - a.1 = (z - c).re by simp [c]]; exact (Complex.abs_re_le_norm _).trans hzc
    exact ⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2]⟩
  have hdiff : DiffContOnCl ℂ F.eval (Metric.ball c R) :=
    (F.holomorphic'.mono (Metric.closure_ball_subset_closedBall.trans fun z hz ↦
      hR_sub (hre_Icc (by rwa [Metric.mem_closedBall, dist_eq_norm] at hz)))).diffContOnCl
  have hC (z : ℂ) (hz : z ∈ Metric.sphere c R) :
      ‖F.eval z‖ ≤ (1 + R) ^ k * seminorm (a.1 - R) (a.1 + R) hR_sub k F / (1 + |y|) ^ k := by
    have hdist : ‖z - c‖ = R := by rwa [Metric.mem_sphere, dist_eq_norm] at hz
    have hz_re := hre_Icc hdist.le
    have him : |z.im - y| ≤ R := by
      rw [show z.im - y = (z - c).im by simp [c]]; exact (Complex.abs_im_le_norm _).trans hdist.le
    have hy_le : 1 + |y| ≤ (1 + R) * (1 + |z.im|) := by
      have := abs_sub_abs_le_abs_sub y z.im; rw [abs_sub_comm] at this; nlinarith [abs_nonneg z.im]
    have hpow : (1 + |y|) ^ k ≤ (1 + R) ^ k * (1 + |z.im|) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hy_le k
    rw [eval_of_mem F (hR_sub hz_re), le_div_iff₀ (by positivity)]
    calc ‖F ⟨z, hR_sub hz_re⟩‖ * (1 + |y|) ^ k
        ≤ ‖F ⟨z, hR_sub hz_re⟩‖ * ((1 + R) ^ k * (1 + |z.im|) ^ k) := by gcongr
      _ = (1 + R) ^ k * ((1 + |z.im|) ^ k * ‖F ⟨z, hR_sub hz_re⟩‖) := by ring
      _ ≤ (1 + R) ^ k * seminorm (a.1 - R) (a.1 + R) hR_sub k F :=
          mul_le_mul_of_nonneg_left (le_seminorm (a.1 - R) (a.1 + R) hR_sub k F hz_re)
            (by positivity)
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hdiff hC
  have hy_norm : ‖y‖ ^ k ≤ (1 + |y|) ^ k := by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg y) (by linarith) k
  calc ‖y‖ ^ k * ‖iteratedDeriv n F.eval c‖
      ≤ (1 + |y|) ^ k * ((n.factorial : ℝ) *
          ((1 + R) ^ k * seminorm (a.1 - R) (a.1 + R) hR_sub k F / (1 + |y|) ^ k) / R ^ n) :=
        mul_le_mul hy_norm hcauchy (norm_nonneg _) (by positivity)
    _ = ((n.factorial : ℝ) * (1 + R) ^ k / R ^ n) * seminorm (a.1 - R) (a.1 + R) hR_sub k F := by
        have hpos : (1 + |y|) ^ k ≠ 0 := by positivity
        field_simp

private noncomputable def sliceSchwartzLM (hI_open : IsOpen I) (a : I) :
    AnalyticRapidDecay I →ₗ[ℂ] 𝓢(ℝ, ℂ) where
  toFun F :=
    { toFun := fun y ↦ F.eval ((a.1 : ℂ) + (y : ℂ) * Complex.I)
      smooth' :=
        (((F.holomorphic'.analyticOnNhd
          (isOpen_verticalStrip hI_open)).contDiffOn_of_completeSpace).restrict_scalars
            ℝ).comp_contDiff
          (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))
          fun _ ↦ by simp [a.2]
      decay' := fun k n ↦ by
        obtain ⟨R, hR, hR_sub⟩ := exists_Icc_sub_of_isOpen hI_open a.2
        exact ⟨((n.factorial : ℝ) * (1 + R) ^ k / R ^ n) *
            seminorm (a.1 - R) (a.1 + R) hR_sub k F, fun y ↦ by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
          exact slice_cauchy_bound hI_open a hR hR_sub F k n y⟩ }
  map_add' F G := by
    ext y
    change (F + G).eval ((a.1 : ℂ) + (y : ℂ) * Complex.I) =
      F.eval ((a.1 : ℂ) + (y : ℂ) * Complex.I) + G.eval ((a.1 : ℂ) + (y : ℂ) * Complex.I)
    simp [a.2]
  map_smul' c F := by
    ext y
    change (c • F).eval ((a.1 : ℂ) + (y : ℂ) * Complex.I) =
      c * F.eval ((a.1 : ℂ) + (y : ℂ) * Complex.I)
    simp [a.2]

private lemma continuous_sliceSchwartzLM (hI_open : IsOpen I) (a : I) :
    Continuous (sliceSchwartzLM hI_open a) := by
  obtain ⟨R, hR, hR_sub⟩ := exists_Icc_sub_of_isOpen hI_open a.2
  refine WithSeminorms.continuous_of_isBounded (withSeminorms I)
    (schwartz_withSeminorms ℂ ℝ ℂ) (sliceSchwartzLM hI_open a) fun ⟨k, n⟩ ↦ ?_
  let C : ℝ≥0 := ⟨(n.factorial : ℝ) * (1 + R) ^ k / R ^ n, by positivity⟩
  refine ⟨{⟨((a.1 - R, a.1 + R), k), hR_sub⟩}, C, fun F ↦ ?_⟩
  simp only [Finset.sup_singleton, Seminorm.comp_apply, _root_.smul_apply, NNReal.smul_def,
    smul_eq_mul, seminormFamily]
  exact SchwartzMap.seminorm_le_bound ℂ k n (sliceSchwartzLM hI_open a F)
    (mul_nonneg C.coe_nonneg (apply_nonneg _ F)) fun y ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact slice_cauchy_bound hI_open a hR hR_sub F k n y

/-- Restriction of `F ∈ AnalyticRapidDecay I` to the vertical line `Re s = a` as a continuous
linear map into `𝓢(ℝ, ℂ)`. -/
@[no_expose]
noncomputable def sliceSchwartzCLM (hI_open : IsOpen I) (a : I) :
    AnalyticRapidDecay I →L[ℂ] 𝓢(ℝ, ℂ) :=
  ⟨sliceSchwartzLM hI_open a, continuous_sliceSchwartzLM hI_open a⟩

@[simp] theorem sliceSchwartzCLM_apply (hI_open : IsOpen I) (a : I)
    (F : AnalyticRapidDecay I) (y : ℝ) :
    sliceSchwartzCLM hI_open a F y =
      F ⟨(a.1 : ℂ) + (y : ℂ) * Complex.I, by simp [a.2]⟩ := by
  change (sliceSchwartzLM hI_open a F) y = _
  exact eval_of_mem F (by simp [a.2])

end AnalyticRapidDecay

/-! ### The 1D Fourier–Mellin isomorphism `mellinCLE` -/

section MellinTransform

variable {I : Set ℝ}

private noncomputable def mellinFun (f : ExpDecaySchwartz I) (s : ℂ) : ℂ :=
  ∫ u : ℝ, f (expPosReal u) * Complex.exp (s * (u : ℂ))

private lemma integrable_mellin_integrand (f : ExpDecaySchwartz I) {s : ℂ}
    (hs : s ∈ verticalStrip I) :
    Integrable (fun u : ℝ ↦ f (expPosReal u) * Complex.exp (s * (u : ℂ))) := by
  refine (f.integrable_exp_mul hs).norm.mono'
    (f.smooth'.continuous.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    (.of_forall fun u ↦ ?_)
  simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
  exact le_rfl

private lemma mellinFun_eq_fourier (f : ExpDecaySchwartz I) {s : ℂ} (hs : s ∈ verticalStrip I) :
    mellinFun f s =
      𝓕 (ExpDecaySchwartz.weightSchwartz ⟨s.re, hs⟩ f) (-s.im / (2 * Real.pi)) := by
  rw [mellinFun, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [ExpDecaySchwartz.weightSchwartz_apply, smul_eq_mul]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [show -2 * Real.pi * u * (-s.im / (2 * Real.pi)) = s.im * u by field_simp [hpi]]
  have hs_eq : s * (u : ℂ) = ((s.re * u : ℝ) : ℂ) + ((s.im * u : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hs_eq, Complex.exp_add, Complex.ofReal_exp]; ring

private lemma mellinFun_eq_fourierInv (f : ExpDecaySchwartz I) {s : ℂ} (hs : s ∈ verticalStrip I) :
    mellinFun f s =
      𝓕⁻ (ExpDecaySchwartz.weightSchwartz ⟨s.re, hs⟩ f) (s.im / (2 * Real.pi)) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, ← neg_div]
  exact mellinFun_eq_fourier f hs

private lemma mellinFun_differentiableOn (hI_open : IsOpen I) (f : ExpDecaySchwartz I) :
    DifferentiableOn ℂ (mellinFun f) (verticalStrip I) := by
  intro s₀ hs₀
  obtain ⟨δ, hδ, hsub⟩ := exists_Icc_sub_of_isOpen hI_open hs₀
  have ha₁ : s₀.re - δ ∈ I := hsub ⟨le_rfl, by linarith⟩
  have ha₂ : s₀.re + δ ∈ I := hsub ⟨by linarith, le_rfl⟩
  let F (s : ℂ) (u : ℝ) : ℂ := f (expPosReal u) * Complex.exp (s * (u : ℂ))
  let F' (s : ℂ) (u : ℝ) : ℂ := f (expPosReal u) * ((u : ℂ) * Complex.exp (s * (u : ℂ)))
  let bound (u : ℝ) : ℝ :=
    ‖u‖ * ‖ExpDecaySchwartz.weightSchwartz ⟨s₀.re - δ, ha₁⟩ f u‖ +
    ‖u‖ * ‖ExpDecaySchwartz.weightSchwartz ⟨s₀.re + δ, ha₂⟩ f u‖
  have hce (s : ℂ) : Continuous fun u : ℝ ↦ Complex.exp (s * (u : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hbound_int : Integrable bound volume :=
    (by simpa only [pow_one] using
      (ExpDecaySchwartz.weightSchwartz ⟨s₀.re - δ, ha₁⟩ f).integrable_pow_mul volume 1 :
      Integrable (fun u : ℝ ↦ ‖u‖ * ‖ExpDecaySchwartz.weightSchwartz ⟨s₀.re - δ, ha₁⟩ f u‖)
        volume).add
    (by simpa only [pow_one] using
      (ExpDecaySchwartz.weightSchwartz ⟨s₀.re + δ, ha₂⟩ f).integrable_pow_mul volume 1)
  have h_bound : ∀ᵐ u ∂volume, ∀ s ∈ Metric.ball s₀ δ, ‖F' s u‖ ≤ bound u :=
    .of_forall fun u s hs ↦ by
      have hs_d : ‖s - s₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hs
      have hs_re : |s.re - s₀.re| < δ := by
        rw [show s.re - s₀.re = (s - s₀).re by simp]
        exact (Complex.abs_re_le_norm (s - s₀)).trans_lt hs_d
      have hexp : Real.exp (s.re * u) ≤
          Real.exp ((s₀.re - δ) * u) + Real.exp ((s₀.re + δ) * u) := by
        rcases le_total u 0 with hu | hu
        · exact (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_right (by linarith [(abs_lt.mp hs_re).1]) hu)).trans
            (le_add_of_nonneg_right (Real.exp_nonneg _))
        · exact (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (by linarith [(abs_lt.mp hs_re).2]) hu)).trans
            (le_add_of_nonneg_left (Real.exp_nonneg _))
      simp only [F', bound, ExpDecaySchwartz.weightSchwartz_apply, norm_mul, Complex.norm_real,
        Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc ‖f (expPosReal u)‖ * (‖u‖ * Real.exp (s.re * u))
          = ‖u‖ * Real.exp (s.re * u) * ‖f (expPosReal u)‖ := by ring
        _ ≤ ‖u‖ * (Real.exp ((s₀.re - δ) * u) + Real.exp ((s₀.re + δ) * u)) *
              ‖f (expPosReal u)‖ := by gcongr
        _ = ‖u‖ * (Real.exp ((s₀.re - δ) * u) * ‖f (expPosReal u)‖) +
            ‖u‖ * (Real.exp ((s₀.re + δ) * u) * ‖f (expPosReal u)‖) := by ring
  have h_diff : ∀ᵐ u ∂volume, ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (F · u) (F' s u) s :=
    .of_forall fun u s _ ↦ by
      have h1 : HasDerivAt (fun z : ℂ ↦ z * (u : ℂ)) (u : ℂ) s := by
        simpa using (hasDerivAt_id s).mul_const (u : ℂ)
      simpa only [F, F', mul_comm (Complex.exp _) (u : ℂ)] using
        h1.cexp.const_mul (f (expPosReal u))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ)
    (.of_forall fun s ↦ (f.smooth'.continuous.mul (hce s)).aestronglyMeasurable)
    (integrable_mellin_integrand f hs₀)
    (f.smooth'.continuous.mul (Complex.continuous_ofReal.mul (hce s₀))).aestronglyMeasurable
    h_bound hbound_int h_diff).2.differentiableAt.differentiableWithinAt

private lemma fourier_iteratedDeriv_schwartz (g : 𝓢(ℝ, ℂ)) (j : ℕ) (w : ℝ) :
    𝓕 (iteratedDeriv j (g : ℝ → ℂ)) w = (2 * Real.pi * Complex.I * (w : ℂ)) ^ j * 𝓕 g w := by
  let D : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)
  have hD_coe (k : ℕ) (ψ : 𝓢(ℝ, ℂ)) : ((D^[k] ψ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = iteratedDeriv k ψ := by
    induction k with
    | zero => ext u; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', iteratedDeriv_succ, ← ih]
      ext u; exact fderiv_apply_one_eq_deriv
  have hD_fourier (k : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
      𝓕 (D^[k] ψ) w = (2 * Real.pi * Complex.I * (w : ℂ)) ^ k * 𝓕 ψ w := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h2 := congrArg (fun φ : 𝓢(ℝ, ℂ) ↦ φ w)
        (SchwartzMap.fourier_lineDerivOp_eq (D^[k] ψ) (1 : ℝ))
      have htemp : (inner ℝ · (1 : ℝ)).HasTemperateGrowth := by fun_prop
      rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htemp] at h2
      have h3 : 𝓕 (D (D^[k] ψ)) w = (2 * Real.pi * Complex.I) * ((w : ℂ) * 𝓕 (D^[k] ψ) w) := by
        simpa [D, Complex.real_smul] using h2
      rw [h3, ih]; ring
  rw [← hD_coe j g]; simpa [SchwartzMap.fourier_coe] using hD_fourier j g

private lemma mellinFun_strip_bound {a b : ℝ} (hab_le : a ≤ b) (hab : Set.Icc a b ⊆ I) (k : ℕ) :
    ∃ (S : Finset (I × ℕ × ℕ)) (C : ℝ≥0), ∀ (f : ExpDecaySchwartz I) (s : ℂ),
      s.re ∈ Set.Icc a b →
      (1 + |s.im|) ^ k * ‖mellinFun f s‖ ≤ C * (S.sup (ExpDecaySchwartz.seminormFamily I)) f := by
  let a' : I := ⟨a, hab ⟨le_rfl, hab_le⟩⟩; let b' : I := ⟨b, hab ⟨hab_le, le_rfl⟩⟩
  let S : Finset (I × ℕ × ℕ) :=
    (Finset.range (k + 1)).biUnion fun r ↦ {(a', 0, r), (b', 0, r), (a', 2, r), (b', 2, r)}
  have hle_S (f : ExpDecaySchwartz I) {j : ℕ} (hj : j ≤ k) {m : ℕ} (hm : m = 0 ∨ m = 2) :
      ((Finset.range (j + 1)).sup
        (fun r ↦ ExpDecaySchwartz.seminorm a' m r + ExpDecaySchwartz.seminorm b' m r)) f ≤
        2 * (S.sup (ExpDecaySchwartz.seminormFamily I)) f := by
    have hle_sm : (Finset.range (j + 1)).sup
        (fun r ↦ ExpDecaySchwartz.seminorm a' m r + ExpDecaySchwartz.seminorm b' m r) ≤
        (2 : ℝ≥0) • S.sup (ExpDecaySchwartz.seminormFamily I) := by
      refine Finset.sup_le fun r hr g ↦ ?_
      have hrk : r ∈ Finset.range (k + 1) := by rw [Finset.mem_range] at hr ⊢; omega
      have hma : (a', m, r) ∈ S :=
        Finset.mem_biUnion.mpr ⟨r, hrk, by rcases hm with rfl | rfl <;> simp⟩
      have hmb : (b', m, r) ∈ S :=
        Finset.mem_biUnion.mpr ⟨r, hrk, by rcases hm with rfl | rfl <;> simp⟩
      have ha_le : ExpDecaySchwartz.seminorm a' m r g ≤
          (S.sup (ExpDecaySchwartz.seminormFamily I)) g :=
        Seminorm.le_def.mp (Finset.le_sup (f := ExpDecaySchwartz.seminormFamily I) hma) g
      have hb_le : ExpDecaySchwartz.seminorm b' m r g ≤
          (S.sup (ExpDecaySchwartz.seminormFamily I)) g :=
        Seminorm.le_def.mp (Finset.le_sup (f := ExpDecaySchwartz.seminormFamily I) hmb) g
      change ExpDecaySchwartz.seminorm a' m r g + ExpDecaySchwartz.seminorm b' m r g ≤
        2 * (S.sup (ExpDecaySchwartz.seminormFamily I)) g; linarith
    simpa [NNReal.smul_def] using hle_sm f
  have hdiff : 0 ≤ b - a := sub_nonneg.mpr hab_le
  refine ⟨S, ⟨4 * Real.pi * (2 + (b - a)) ^ k, by positivity⟩, fun f s hs ↦ ?_⟩
  let σ : I := ⟨s.re, hab hs⟩
  have hj_bound : ∀ j ∈ Finset.range (k + 1),
      |s.im| ^ j * ‖mellinFun f s‖ ≤
        4 * Real.pi * (1 + (b - a)) ^ j * (S.sup (ExpDecaySchwartz.seminormFamily I)) f := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    let g : 𝓢(ℝ, ℂ) := ExpDecaySchwartz.weightSchwartz σ f
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hnorm_fac : ‖(2 * Real.pi * Complex.I * ((-s.im / (2 * Real.pi) : ℝ) : ℂ)) ^ j‖ =
        |s.im| ^ j := by
      have hmul_eq : 2 * Real.pi * Complex.I * ((-s.im / (2 * Real.pi) : ℝ) : ℂ) =
          -(Complex.I * (s.im : ℂ)) := by push_cast; field_simp [hpi]
      rw [hmul_eq, norm_pow, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have h1 : |s.im| ^ j * ‖mellinFun f s‖ ≤ ∫ u : ℝ, ‖iteratedDeriv j (g : ℝ → ℂ) u‖ := by
      rw [mellinFun_eq_fourier f (hab hs), ← hnorm_fac, ← norm_mul,
        ← fourier_iteratedDeriv_schwartz g j (-s.im / (2 * Real.pi))]
      exact Real.norm_fourier_le_integral_norm _ _
    have he0 := (ExpDecaySchwartz.seminorm_le_endpoints_explicit (a₁ := a') (a₂ := b') (a := σ)
      hs.1 hs.2 0 j f).trans (mul_le_mul_of_nonneg_left (hle_S f hjk (Or.inl rfl)) (by positivity))
    have he2 := (ExpDecaySchwartz.seminorm_le_endpoints_explicit (a₁ := a') (a₂ := b') (a := σ)
      hs.1 hs.2 2 j f).trans (mul_le_mul_of_nonneg_left (hle_S f hjk (Or.inr rfl)) (by positivity))
    calc |s.im| ^ j * ‖mellinFun f s‖
        ≤ Real.pi * (ExpDecaySchwartz.seminorm σ 0 j f + ExpDecaySchwartz.seminorm σ 2 j f) :=
          h1.trans (integral_norm_iteratedDeriv_le g j)
      _ ≤ Real.pi * ((1 + (b - a)) ^ j * (2 * (S.sup (ExpDecaySchwartz.seminormFamily I)) f) +
            (1 + (b - a)) ^ j * (2 * (S.sup (ExpDecaySchwartz.seminormFamily I)) f)) := by gcongr
      _ = 4 * Real.pi * (1 + (b - a)) ^ j * (S.sup (ExpDecaySchwartz.seminormFamily I)) f := by ring
  rw [add_comm, add_pow, Finset.sum_mul]
  calc ∑ j ∈ Finset.range (k + 1), |s.im| ^ j * (1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
          ‖mellinFun f s‖
      = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (|s.im| ^ j * ‖mellinFun f s‖) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
          (4 * Real.pi * (1 + (b - a)) ^ j * (S.sup (ExpDecaySchwartz.seminormFamily I)) f) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hj_bound j hj) (Nat.cast_nonneg _)
    _ = 4 * Real.pi *
          (∑ j ∈ Finset.range (k + 1), (1 + (b - a)) ^ j * (1 : ℝ) ^ (k - j) *
            (k.choose j : ℝ)) * (S.sup (ExpDecaySchwartz.seminormFamily I)) f := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (4 * Real.pi * (2 + (b - a)) ^ k) * (S.sup (ExpDecaySchwartz.seminormFamily I)) f := by
        rw [← add_pow]; ring

private noncomputable def mellinLM (I : Set ℝ) (hI_open : IsOpen I) :
    ExpDecaySchwartz I →ₗ[ℂ] AnalyticRapidDecay I where
  toFun f :=
    { toFun := fun s ↦ mellinFun f s.1
      holomorphic' := (mellinFun_differentiableOn hI_open f).congr fun s hs ↦ by simp [hs]
      rapidDecay' := fun a b hab k ↦ by
        rcases le_or_gt a b with hab_le | hab_gt
        · obtain ⟨S, C, hC⟩ := mellinFun_strip_bound hab_le hab k
          exact ⟨C * (S.sup (ExpDecaySchwartz.seminormFamily I)) f, fun s hs ↦ hC f s hs⟩
        · exact ⟨0, fun s hs ↦ False.elim (hab_gt.not_ge (hs.1.trans hs.2))⟩ }
  map_add' f g := by
    ext ⟨s, hs⟩
    change (∫ u : ℝ, (f (expPosReal u) + g (expPosReal u)) * Complex.exp (s * (u : ℂ))) =
      (∫ u : ℝ, f (expPosReal u) * Complex.exp (s * (u : ℂ))) +
      (∫ u : ℝ, g (expPosReal u) * Complex.exp (s * (u : ℂ)))
    simp_rw [add_mul]
    exact integral_add (integrable_mellin_integrand f hs) (integrable_mellin_integrand g hs)
  map_smul' c f := by
    ext ⟨s, hs⟩
    change (∫ u : ℝ, (c * f (expPosReal u)) * Complex.exp (s * (u : ℂ))) =
      c * (∫ u : ℝ, f (expPosReal u) * Complex.exp (s * (u : ℂ)))
    simp_rw [mul_assoc]; exact integral_const_mul c _

private lemma continuous_mellinLM (I : Set ℝ) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) : Continuous (mellinLM I hI_open) := by
  obtain ⟨a, b, hab_le, hab_sub, _, _, hexh⟩ := exists_exhausting_Icc hI_open hI_conv hI_ne
  refine WithSeminorms.continuous_of_isBounded (ExpDecaySchwartz.withSeminorms I)
    (AnalyticRapidDecay.withSeminorms_exhausting hab_sub hexh) (mellinLM I hI_open) fun ⟨m, k⟩ ↦ ?_
  obtain ⟨S, C, hC⟩ := mellinFun_strip_bound (hab_le m) (hab_sub m) k
  refine ⟨S, C, fun f ↦ ?_⟩
  simp only [Seminorm.comp_apply, _root_.smul_apply, NNReal.smul_def, smul_eq_mul]
  exact AnalyticRapidDecay.seminorm_le_bound (a m) (b m) (hab_sub m) k (mellinLM I hI_open f)
    (mul_nonneg C.coe_nonneg (apply_nonneg _ f)) fun s hs ↦ hC f s hs

/-- The 1D Mellin transform `ExpDecaySchwartz I →L[ℂ] AnalyticRapidDecay I` defined by
`f ↦ (s ↦ ∫ u, f (expPosReal u) * exp (s * u))`. -/
@[no_expose]
noncomputable def mellinCLM (I : Set ℝ) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) : ExpDecaySchwartz I →L[ℂ] AnalyticRapidDecay I :=
  ⟨mellinLM I hI_open, continuous_mellinLM I hI_open hI_conv hI_ne⟩

@[simp] theorem mellinCLM_apply (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    (f : ExpDecaySchwartz I) (s : verticalStrip I) :
    mellinCLM I hI_open hI_conv hI_ne f s =
      ∫ u : ℝ, f (expPosReal u) * Complex.exp (s.1 * (u : ℂ)) := by rfl

private noncomputable def scaleTwoPiCLE : ℝ ≃L[ℝ] ℝ where
  toFun ξ := 2 * Real.pi * ξ
  invFun y := (2 * Real.pi)⁻¹ * y
  left_inv ξ := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    dsimp only; field_simp [hpi]
  right_inv y := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    dsimp only; field_simp [hpi]
  map_add' _ _ := mul_add _ _ _
  map_smul' r ξ := by simp [mul_left_comm]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private noncomputable def mellinInvSliceCLM (hI_open : IsOpen I) (a : I) :
    AnalyticRapidDecay I →L[ℂ] 𝓢(ℝ, ℂ) :=
  (SchwartzMap.fourierTransformCLM ℂ).comp
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleTwoPiCLE).comp
      (AnalyticRapidDecay.sliceSchwartzCLM hI_open a))

private lemma mellinInvSliceCLM_apply_eq_integral (hI_open : IsOpen I) (a : I)
    (F : AnalyticRapidDecay I) (u : ℝ) :
    (Real.exp (-a.1 * u) : ℂ) * mellinInvSliceCLM hI_open a F u =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, F.eval ((a.1 : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(((a.1 : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ))) := by
  have h1 : mellinInvSliceCLM hI_open a F u =
      ∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * ξ * u) * Complex.I) *
        F.eval ((a.1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
    let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleTwoPiCLE
      (AnalyticRapidDecay.sliceSchwartzCLM hI_open a F)
    change (𝓕 ψ) u = _
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    exact integral_congr_ae (.of_forall fun ξ ↦ by
      have hmem : (a.1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I ∈ verticalStrip I := by
        simp [a.2]
      dsimp only
      rw [AnalyticRapidDecay.eval_of_mem F hmem]
      simp [ψ, scaleTwoPiCLE])
  rw [h1]
  have hsub : (∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * ξ * u) * Complex.I) *
        F.eval ((a.1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, Complex.exp (↑(-y * u) * Complex.I) *
          F.eval ((a.1 : ℂ) + (y : ℂ) * Complex.I) := by
    let g (y : ℝ) : ℂ :=
      Complex.exp (↑(-y * u) * Complex.I) * F.eval ((a.1 : ℂ) + (y : ℂ) * Complex.I)
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left g (2 * Real.pi)
    rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] at hcomp
    convert hcomp using 2 with ξ; simp only [g, neg_mul]
  rw [hsub, ← mul_assoc, mul_comm (Real.exp (-a.1 * u) : ℂ) (2 * Real.pi : ℂ)⁻¹, mul_assoc,
    ← integral_const_mul]
  congr 1; refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
  have hexp : -(((a.1 : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ)) =
      ((-a.1 * u : ℝ) : ℂ) + ((-y * u : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
  rw [hexp, Complex.exp_add, Complex.ofReal_exp]; ring

private lemma vertical_contour_shift (hI_conv : Convex ℝ I) (F : AnalyticRapidDecay I)
    (a₁ a₂ : I) (u : ℝ) :
    ∫ y : ℝ, F.eval ((a₁.1 : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-(((a₁.1 : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ))) =
      ∫ y : ℝ, F.eval ((a₂.1 : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-(((a₂.1 : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ))) := by
  let η : ℝ := a₁.1 - a₂.1; let α : ℝ := min a₁.1 a₂.1; let β : ℝ := max a₁.1 a₂.1
  have hαβ : Set.Icc α β ⊆ I := by
    rcases le_total a₁.1 a₂.1 with h | h
    · simpa [α, β, min_eq_left h, max_eq_right h] using hI_conv.ordConnected.out a₁.2 a₂.2
    · simpa [α, β, min_eq_right h, max_eq_left h] using hI_conv.ordConnected.out a₂.2 a₁.2
  let rot (z : ℂ) : ℂ := (a₁.1 : ℂ) + Complex.I * z
  let g (z : ℂ) : ℂ := F.eval (rot z) * Complex.exp (-(rot z * (u : ℂ)))
  have hrot_re (z : ℂ) : (rot z).re = a₁.1 - z.im := by simp [rot, sub_eq_add_neg]
  have hrot_mem : ∀ z ∈ Set.univ ×ℂ Set.uIcc 0 η, (rot z).re ∈ Set.Icc α β := fun z hz ↦ by
    rw [Complex.mem_reProdIm] at hz; rw [hrot_re]
    rcases Set.mem_uIcc.mp hz.2 with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact ⟨le_trans (min_le_right _ _) (by linarith [η]),
        le_trans (by linarith) (le_max_left _ _)⟩
    · exact ⟨le_trans (min_le_left _ _) (by linarith),
        le_trans (by linarith [η]) (le_max_right _ _)⟩
  have hg_diff : DifferentiableOn ℂ g (Set.univ ×ℂ Set.uIcc 0 η) := by
    have hrot_diff : Differentiable ℂ rot :=
      (differentiable_const _).add ((differentiable_const _).mul differentiable_id)
    exact (F.holomorphic'.comp hrot_diff.differentiableOn fun z hz ↦ hαβ (hrot_mem z hz)).mul
      ((hrot_diff.mul (differentiable_const _)).neg.cexp).differentiableOn
  let M : ℝ := Real.exp (max (-(α * u)) (-(β * u)))
  let C : ℝ := AnalyticRapidDecay.seminorm α β hαβ 2 F * M
  have hbound : ∀ t : ℝ, ∀ r ∈ Set.uIcc 0 η,
      ‖g ((t : ℂ) + (r : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) := by
    intro t r hr
    set z : ℂ := (t : ℂ) + (r : ℂ) * Complex.I
    have hre := hrot_mem z (by simp [z, Complex.mem_reProdIm, hr])
    have him : (rot z).im = t := by simp [rot, z]
    have hF_le : ‖F.eval (rot z)‖ ≤ AnalyticRapidDecay.seminorm α β hαβ 2 F / (1 + t ^ 2) := by
      rw [AnalyticRapidDecay.eval_of_mem F (hαβ hre), le_div_iff₀ (by positivity)]
      have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
      calc ‖F ⟨rot z, hαβ hre⟩‖ * (1 + t ^ 2)
          ≤ ‖F ⟨rot z, hαβ hre⟩‖ * (1 + |t|) ^ 2 := by gcongr
        _ = (1 + |(rot z).im|) ^ 2 * ‖F ⟨rot z, hαβ hre⟩‖ := by rw [him, mul_comm]
        _ ≤ AnalyticRapidDecay.seminorm α β hαβ 2 F :=
            AnalyticRapidDecay.le_seminorm α β hαβ 2 F hre
    have hexp_le : ‖Complex.exp (-(rot z * (u : ℂ)))‖ ≤ M := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      rw [show (-(rot z * (u : ℂ))).re = -((rot z).re * u) by simp]
      rcases le_total u 0 with hu | hu
      · exact (neg_le_neg (mul_le_mul_of_nonpos_right hre.2 hu)).trans (le_max_right _ _)
      · exact (neg_le_neg (mul_le_mul_of_nonneg_right hre.1 hu)).trans (le_max_left _ _)
    calc ‖g z‖ = ‖F.eval (rot z)‖ * ‖Complex.exp (-(rot z * (u : ℂ)))‖ := norm_mul _ _
      _ ≤ (AnalyticRapidDecay.seminorm α β hαβ 2 F / (1 + t ^ 2)) * M :=
          mul_le_mul hF_le hexp_le (norm_nonneg _)
            (div_nonneg (apply_nonneg _ F) (by positivity))
      _ = C / (1 + t ^ 2) := by simp [C, div_mul_eq_mul_div]
  have hshift := Complex.integral_shift_im_of_differentiableOn hg_diff hbound
  refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans
    (hshift.trans (integral_congr_ae (.of_forall fun y ↦ ?_)))
  · simp only [g, show rot (y : ℂ) = (a₁.1 : ℂ) + (y : ℂ) * Complex.I by simp [rot, mul_comm]]
  · have hrotη : rot ((y : ℂ) + (η : ℂ) * Complex.I) = (a₂.1 : ℂ) + (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [rot, η]
    simp only [g, hrotη]

private lemma mellinInvSliceCLM_shift (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (F : AnalyticRapidDecay I) (a₁ a₂ : I) (u : ℝ) :
    (Real.exp (-a₁.1 * u) : ℂ) * mellinInvSliceCLM hI_open a₁ F u =
      (Real.exp (-a₂.1 * u) : ℂ) * mellinInvSliceCLM hI_open a₂ F u := by
  rw [mellinInvSliceCLM_apply_eq_integral hI_open a₁ F u,
    mellinInvSliceCLM_apply_eq_integral hI_open a₂ F u,
    vertical_contour_shift hI_conv F a₁ a₂ u]

private lemma weight_mellinInvSlice_eq (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (a₀ a : I) (F : AnalyticRapidDecay I) (u : ℝ) :
    (Real.exp (a.1 * u) : ℂ) * ((Real.exp (-a₀.1 * u) : ℂ) * mellinInvSliceCLM hI_open a₀ F u) =
      mellinInvSliceCLM hI_open a F u := by
  rw [mellinInvSliceCLM_shift hI_open hI_conv F a₀ a u, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add, show a.1 * u + -a.1 * u = 0 by ring, Real.exp_zero, Complex.ofReal_one,
    one_mul]

private noncomputable def mellinInvLM (I : Set ℝ) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) : AnalyticRapidDecay I →ₗ[ℂ] ExpDecaySchwartz I where
  toFun F :=
    let a₀ : I := ⟨hI_ne.some, hI_ne.some_mem⟩
    { toFun := fun t ↦
        (Real.exp (-a₀.1 * Real.log ((t : ℝ≥0) : ℝ)) : ℂ) *
          mellinInvSliceCLM hI_open a₀ F (Real.log ((t : ℝ≥0) : ℝ))
      smooth' := by
        rw [show (fun u : ℝ ↦ (Real.exp (-a₀.1 * Real.log ((expPosReal u : ℝ≥0) : ℝ)) : ℂ) *
            mellinInvSliceCLM hI_open a₀ F (Real.log ((expPosReal u : ℝ≥0) : ℝ))) =
            fun u : ℝ ↦ (Real.exp (-a₀.1 * u) : ℂ) * mellinInvSliceCLM hI_open a₀ F u by
          ext u; simp]
        exact (contDiff_ofReal_exp_mul (-a₀.1)).mul ((mellinInvSliceCLM hI_open a₀ F).smooth ⊤)
      decay' := fun a ha k n ↦ by
        obtain ⟨C, hC⟩ := (mellinInvSliceCLM hI_open ⟨a, ha⟩ F).decay' k n
        refine ⟨C, fun u ↦ ?_⟩
        rw [show (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) *
            ((Real.exp (-a₀.1 * Real.log ((expPosReal v : ℝ≥0) : ℝ)) : ℂ) *
              mellinInvSliceCLM hI_open a₀ F (Real.log ((expPosReal v : ℝ≥0) : ℝ)))) =
            ⇑(mellinInvSliceCLM hI_open ⟨a, ha⟩ F) from funext fun v ↦ by
              simpa only [log_expPosReal] using
                weight_mellinInvSlice_eq hI_open hI_conv a₀ ⟨a, ha⟩ F v,
          ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hC u }
  map_add' F G := by ext t; simp [map_add, mul_add]
  map_smul' c F := by ext t; simp [map_smul]; ring

private lemma weightSchwartz_mellinInvLM (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) (a : I) (F : AnalyticRapidDecay I) :
    ExpDecaySchwartz.weightSchwartz a (mellinInvLM I hI_open hI_conv hI_ne F) =
      mellinInvSliceCLM hI_open a F := by
  let a₀ : I := ⟨hI_ne.some, hI_ne.some_mem⟩
  ext u
  change (Real.exp (a.1 * u) : ℂ) *
      ((Real.exp (-a₀.1 * Real.log ((expPosReal u : ℝ≥0) : ℝ)) : ℂ) *
        mellinInvSliceCLM hI_open a₀ F (Real.log ((expPosReal u : ℝ≥0) : ℝ))) =
    mellinInvSliceCLM hI_open a F u
  rw [log_expPosReal]; exact weight_mellinInvSlice_eq hI_open hI_conv a₀ a F u

private lemma continuous_mellinInvLM (I : Set ℝ) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) : Continuous (mellinInvLM I hI_open hI_conv hI_ne) := by
  refine WithSeminorms.continuous_of_isBounded (AnalyticRapidDecay.withSeminorms I)
    (ExpDecaySchwartz.withSeminorms I) (mellinInvLM I hI_open hI_conv hI_ne) fun ⟨a, k, n⟩ ↦ ?_
  have hcont : Continuous ((SchwartzMap.seminorm ℂ k n).comp
      (mellinInvSliceCLM hI_open a).toLinearMap) :=
    ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (k, n)).comp
      (mellinInvSliceCLM hI_open a).continuous
  obtain ⟨s, C, _, hC⟩ :=
    Seminorm.bound_of_continuous (AnalyticRapidDecay.withSeminorms I) _ hcont
  refine ⟨s, C, fun F ↦ ?_⟩
  have heq : ExpDecaySchwartz.seminormFamily I (a, k, n) (mellinInvLM I hI_open hI_conv hI_ne F) =
      ((SchwartzMap.seminorm ℂ k n).comp (mellinInvSliceCLM hI_open a).toLinearMap) F := by
    change SchwartzMap.seminorm ℂ k n
      (ExpDecaySchwartz.weightSchwartz a (mellinInvLM I hI_open hI_conv hI_ne F)) = _
    rw [weightSchwartz_mellinInvLM]; rfl
  simpa only [Seminorm.comp_apply, heq] using hC F

/-- The inverse 1D Mellin transform `AnalyticRapidDecay I →L[ℂ] ExpDecaySchwartz I`, constructed
by vertical-line Fourier inversion and Cauchy contour shift. -/
@[no_expose]
noncomputable def mellinInvCLM (I : Set ℝ) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) : AnalyticRapidDecay I →L[ℂ] ExpDecaySchwartz I :=
  ⟨mellinInvLM I hI_open hI_conv hI_ne, continuous_mellinInvLM I hI_open hI_conv hI_ne⟩

/-- Explicit vertical-line integral formula for `mellinInvCLM` at any contour `a ∈ I`. -/
theorem mellinInvCLM_apply_expPosReal (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) (F : AnalyticRapidDecay I) {a : ℝ} (ha : a ∈ I) (u : ℝ) :
    mellinInvCLM I hI_open hI_conv hI_ne F (expPosReal u) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, F.eval ((a : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(((a : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ))) := by
  let a₀ : I := ⟨hI_ne.some, hI_ne.some_mem⟩
  have h0 : mellinInvCLM I hI_open hI_conv hI_ne F (expPosReal u) =
      (Real.exp (-a₀.1 * Real.log ((expPosReal u : ℝ≥0) : ℝ)) : ℂ) *
        mellinInvSliceCLM hI_open a₀ F (Real.log ((expPosReal u : ℝ≥0) : ℝ)) := by
    change (mellinInvLM I hI_open hI_conv hI_ne F) (expPosReal u) = _
    rfl
  rw [h0, log_expPosReal, mellinInvSliceCLM_shift hI_open hI_conv F a₀ ⟨a, ha⟩ u,
    mellinInvSliceCLM_apply_eq_integral hI_open ⟨a, ha⟩ F u]

private lemma mellinInvCLM_mellinCLM (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) (f : ExpDecaySchwartz I) :
    mellinInvCLM I hI_open hI_conv hI_ne (mellinCLM I hI_open hI_conv hI_ne f) = f := by
  let a : I := ⟨hI_ne.some, hI_ne.some_mem⟩
  have hscale : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleTwoPiCLE
      (AnalyticRapidDecay.sliceSchwartzCLM hI_open a (mellinCLM I hI_open hI_conv hI_ne f)) =
      𝓕⁻ (ExpDecaySchwartz.weightSchwartz a f) := by
    ext ξ
    have hmem : (a.1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I ∈ verticalStrip I := by
      simp [a.2]
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      show scaleTwoPiCLE ξ = 2 * Real.pi * ξ from rfl, AnalyticRapidDecay.sliceSchwartzCLM_apply,
      mellinCLM_apply]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hre : ((a.1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I).re = a.1 := by simp
    have him : ((a.1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I).im / (2 * Real.pi) = ξ := by
      simp [mul_div_cancel_left₀ _ hpi]
    simpa only [mellinFun, hre, him] using mellinFun_eq_fourierInv f hmem
  have hwt : ExpDecaySchwartz.weightSchwartz a
      (mellinInvCLM I hI_open hI_conv hI_ne (mellinCLM I hI_open hI_conv hI_ne f)) =
      ExpDecaySchwartz.weightSchwartz a f := by
    change ExpDecaySchwartz.weightSchwartz a (mellinInvLM I hI_open hI_conv hI_ne _) = _
    rw [weightSchwartz_mellinInvLM]
    change 𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleTwoPiCLE
      (AnalyticRapidDecay.sliceSchwartzCLM hI_open a (mellinCLM I hI_open hI_conv hI_ne f))) = _
    rw [hscale, FourierTransform.fourier_fourierInv_eq]
  ext t; rw [← expPosReal_log t]
  have hu := congrArg (fun ψ : 𝓢(ℝ, ℂ) ↦ ψ (Real.log ((t : ℝ≥0) : ℝ))) hwt
  simp only [ExpDecaySchwartz.weightSchwartz_apply] at hu
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) hu

private lemma mellinCLM_mellinInvCLM (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) (F : AnalyticRapidDecay I) :
    mellinCLM I hI_open hI_conv hI_ne (mellinInvCLM I hI_open hI_conv hI_ne F) = F := by
  ext ⟨s, hs⟩
  rw [mellinCLM_apply]
  change mellinFun (mellinInvCLM I hI_open hI_conv hI_ne F) s = F ⟨s, hs⟩
  rw [mellinFun_eq_fourierInv _ hs]
  have hwt : ExpDecaySchwartz.weightSchwartz ⟨s.re, hs⟩
      (mellinInvCLM I hI_open hI_conv hI_ne F) =
      mellinInvSliceCLM hI_open ⟨s.re, hs⟩ F := by
    change ExpDecaySchwartz.weightSchwartz ⟨s.re, hs⟩ (mellinInvLM I hI_open hI_conv hI_ne F) = _
    exact weightSchwartz_mellinInvLM hI_open hI_conv hI_ne ⟨s.re, hs⟩ F
  rw [hwt]
  change (𝓕⁻ (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleTwoPiCLE
    (AnalyticRapidDecay.sliceSchwartzCLM hI_open ⟨s.re, hs⟩ F)))) (s.im / (2 * Real.pi)) = _
  rw [FourierTransform.fourierInv_fourier_eq]
  change (AnalyticRapidDecay.sliceSchwartzCLM hI_open ⟨s.re, hs⟩ F)
    (2 * Real.pi * (s.im / (2 * Real.pi))) = _
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hpi, AnalyticRapidDecay.sliceSchwartzCLM_apply]
  congr 1; exact Subtype.ext (Complex.re_add_im s)

/-- The 1D Fourier–Mellin topological linear isomorphism
`ExpDecaySchwartz I ≃L[ℂ] AnalyticRapidDecay I` for any nonempty open convex `I ⊆ ℝ`. -/
@[no_expose]
noncomputable def mellinCLE (I : Set ℝ) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) : ExpDecaySchwartz I ≃L[ℂ] AnalyticRapidDecay I :=
  ContinuousLinearEquiv.equivOfInverse
    (mellinCLM I hI_open hI_conv hI_ne)
    (mellinInvCLM I hI_open hI_conv hI_ne)
    (mellinInvCLM_mellinCLM hI_open hI_conv hI_ne)
    (mellinCLM_mellinInvCLM hI_open hI_conv hI_ne)

@[simp] theorem mellinCLE_apply (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    (f : ExpDecaySchwartz I) :
    mellinCLE I hI_open hI_conv hI_ne f = mellinCLM I hI_open hI_conv hI_ne f := by rfl

@[simp] theorem mellinCLE_symm_apply (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) (F : AnalyticRapidDecay I) :
    (mellinCLE I hI_open hI_conv hI_ne).symm F = mellinInvCLM I hI_open hI_conv hI_ne F := by rfl

/-! ### Concrete non-vacuity witness: the log-Gaussian -/

private lemma logGaussian_decay (a : ℝ) (k n : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ,
      ‖u‖ ^ k * ‖iteratedDeriv n
        (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) *
          Complex.exp (-(Real.log ((expPosReal v : ℝ≥0) : ℝ) : ℂ) ^ 2)) u‖ ≤ C := by
  let ψ : 𝓢(ℝ, ℂ) :=
    (Real.exp (a ^ 2 / 4) : ℂ) •
      SchwartzMap.compSubConstCLM ℂ (a / 2)
        (SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by simp))
  obtain ⟨C, hC⟩ := ψ.decay' k n
  refine ⟨C, fun u ↦ ?_⟩
  have hfun : (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) *
      Complex.exp (-(Real.log ((expPosReal v : ℝ≥0) : ℝ) : ℂ) ^ 2)) = ⇑ψ := by
    ext v
    have hψ : ψ v = (Real.exp (a ^ 2 / 4) : ℂ) *
        Complex.exp (-(1 : ℂ) * ((|v - a / 2| : ℝ) : ℂ) ^ 2) := by
      simp [ψ, Real.norm_eq_abs]
    rw [hψ, log_expPosReal, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    have habs : ((|v - a / 2| : ℝ) : ℂ) ^ 2 = ((v - a / 2 : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs]
    rw [habs]; push_cast; ring
  rw [hfun, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC u

/-- The log-Gaussian `t ↦ exp(-(log t)^2)`, a canonical nonzero element of `ExpDecaySchwartz I`
for every `I ⊆ ℝ`. -/
@[no_expose]
noncomputable def logGaussian (I : Set ℝ) : ExpDecaySchwartz I where
  toFun t := Complex.exp (-(Real.log ((t : ℝ≥0) : ℝ) : ℂ) ^ 2)
  smooth' := by
    have heq : (fun u : ℝ ↦ Complex.exp (-(Real.log ((expPosReal u : ℝ≥0) : ℝ) : ℂ) ^ 2)) =
        fun u : ℝ ↦ Complex.exp (-(u : ℂ) ^ 2) := by ext u; rw [log_expPosReal]
    rw [heq]; exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.pow 2).neg)
  decay' := fun a _ k n ↦ logGaussian_decay a k n

@[simp] theorem logGaussian_apply (I : Set ℝ) (t : ℝ≥0ˣ) :
    logGaussian I t = Complex.exp (-(Real.log ((t : ℝ≥0) : ℝ) : ℂ) ^ 2) := by rfl

/-- The log-Gaussian is nonzero in `ExpDecaySchwartz I`. -/
theorem logGaussian_ne_zero (I : Set ℝ) : logGaussian I ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : ExpDecaySchwartz I ↦ f 1) h
  simp only [logGaussian_apply, ExpDecaySchwartz.zero_apply, Units.val_one, NNReal.coe_one,
    Real.log_one, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, Complex.exp_zero, one_ne_zero] at h1

/-- The Mellin transform of `logGaussian I` does not vanish at any real point `a ∈ I`. -/
theorem mellinCLM_logGaussian_ne_zero (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_ne : I.Nonempty) {a : ℝ} (ha : a ∈ I) :
    mellinCLM I hI_open hI_conv hI_ne (logGaussian I)
      ⟨(a : ℂ), by simp [ha]⟩ ≠ 0 := by
  rw [mellinCLM_apply]
  have heq : (∫ u : ℝ, logGaussian I (expPosReal u) * Complex.exp ((a : ℂ) * (u : ℂ))) =
      ((Real.exp (a ^ 2 / 4) * √Real.pi : ℝ) : ℂ) := by
    have hpt : (fun u : ℝ ↦ logGaussian I (expPosReal u) * Complex.exp ((a : ℂ) * (u : ℂ))) =
        fun u : ℝ ↦ ((Real.exp (a ^ 2 / 4) * Real.exp (-(1 : ℝ) * (u - a / 2) ^ 2) : ℝ) : ℂ) := by
      ext u
      rw [logGaussian_apply, log_expPosReal, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hg : (∫ u : ℝ, Real.exp (-(1 : ℝ) * (u - a / 2) ^ 2)) = √Real.pi := by
      have hsh := integral_sub_right_eq_self (μ := volume)
        (fun t : ℝ ↦ Real.exp (-(1 : ℝ) * t ^ 2)) (a / 2)
      rw [hsh, integral_gaussian, div_one]
    rw [hpt, integral_complex_ofReal, integral_const_mul, hg]
  rw [heq]
  exact Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (Real.exp_ne_zero _) (Real.sqrt_ne_zero'.mpr Real.pi_pos))

end MellinTransform

end HarmonicAnalysis.SchwartzBruhat
