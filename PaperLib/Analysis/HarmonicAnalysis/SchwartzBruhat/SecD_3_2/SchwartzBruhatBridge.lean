/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_1.Space
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.MellinTransform
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_4.StripSchwartz
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_6
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_6.ExpSchwartzPos

import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_4

/-!
# Topological Linear Bridges Between Exponential-Schwartz and Strip-Holomorphic Spaces

This module establishes canonical complex topological linear equivalences (`≃L[ℂ]`) and projective
topology characterizations unifying the representations of exponentially decaying Schwartz spaces
on $\mathbb{R}_{>0}$ (`ℝ≥0ˣ`) and rapidly decaying strip-holomorphic function spaces on vertical
strips:

1. Bridges between `ExpDecaySchwartz I`, `SchwartzBruhat.ExpSchwartz I`,
   `SchwartzBruhat.ExpSchwartzPos I`, and
   `SchwartzBruhat.StripSchwartzFun ModulatedGroup.nnrealUnits I`
   for arbitrary subsets `I : Set ℝ`, together with the `I = {0}` identifications with
   `SchwartzBruhat.SchwartzPos` and `𝓢(ℝ, ℂ)`.
2. The projective (initial) topology characterization of `ExpDecaySchwartz I` via both
   `ExpDecaySchwartz.weightSchwartzCLM a : ExpDecaySchwartz I →L[ℂ] 𝓢(ℝ, ℂ)` and the
   multiplicative twist `ExpDecaySchwartz.twistPosCLM a : ExpDecaySchwartz I →L[ℂ] SchwartzPos`.
3. Continuous linear inclusion `ExpDecaySchwartz.ofMemZeroCLM` when `0 ∈ I` and continuous
   restriction `ExpDecaySchwartz.restrictCLM` for `J ⊆ I`.
4. The general topological linear isomorphism `analyticRapidDecayEquivSchwartzBergman I`
   between `AnalyticRapidDecay I` and `Complex.SchwartzBergmanSpace I`, together with the
   compact-subinterval `WithSeminorms` characterization valid for every subset `I : Set ℝ`
   without openness hypotheses.

## Main declarations

- `HarmonicAnalysis.SchwartzBruhat.expDecaySchwartzEquivExpSchwartz`,
  `expDecaySchwartzEquivExpSchwartzPos`, `expDecaySchwartzEquivStripSchwartzFun`,
  `expDecaySchwartzSingletonZeroEquivSchwartzPos`,
  `expDecaySchwartzSingletonZeroEquivSchwartzReal`.
- `HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.twistPosCLM`,
  `topologicalSpace_eq_iInf_induced_weightSchwartz`,
  `topologicalSpace_eq_iInf_induced_twistPos`, `tendsto_iff_forall_weightSchwartzCLM`,
  `tendsto_iff_forall_twistPosCLM`, `continuous_iff_forall_weightSchwartzCLM`,
  `continuous_iff_forall_twistPosCLM`.
- `HarmonicAnalysis.SchwartzBruhat.ExpDecaySchwartz.ofMemZeroCLM`,
  `ExpDecaySchwartz.restrictCLM`.
- `HarmonicAnalysis.SchwartzBruhat.analyticRapidDecayEquivSchwartzBergman`,
  `analyticRapidDecay_withSeminorms_compactSubinterval`,
  `analyticRapidDecay_withSeminorms_stripSupSeminorm`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff NNReal Real SchwartzMap

namespace HarmonicAnalysis.SchwartzBruhat

/-! ### Coordinate and helper bridges on `ℝ≥0ˣ` -/

private lemma expPosReal_eq_expPosHomeo (u : ℝ) :
    expPosReal u = _root_.SchwartzBruhat.expPosHomeo u := by
  apply Units.ext
  apply NNReal.coe_injective
  simp

private lemma expPosHomeo_log_eq (t : ℝ≥0ˣ) :
    _root_.SchwartzBruhat.expPosHomeo (Real.log ((t : ℝ≥0) : ℝ)) = t := by
  rw [← expPosReal_eq_expPosHomeo, expPosReal_log]

private lemma expOneParam_rPos_apply (u : ℝ) :
    PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.expOneParam u = expPosReal u := by
  apply Units.ext
  apply NNReal.coe_injective
  simp [PaperLib.LocallyConvex.ModulatedGroup.expOneParam_apply,
    PaperLib.LocallyConvex.ModulatedGroup.expSection_def]

private lemma contDiff_ofReal_exp_mul (a : ℝ) :
    ContDiff ℝ ∞ (fun v : ℝ ↦ (Real.exp (a * v) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma expDecay_unweighted_bound {I : Set ℝ} (f : ExpDecaySchwartz I) {a : ℝ}
    (ha : a ∈ I) (n k : ℕ) (x : ℝ) :
    ‖x‖ ^ n * (Real.exp (a * x) * ‖iteratedDeriv k (fun u : ℝ ↦ f (expPosReal u)) x‖) ≤
      ∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * |a| ^ (k - r) * ExpDecaySchwartz.seminorm ⟨a, ha⟩ n r f := by
  let ψ : 𝓢(ℝ, ℂ) := ExpDecaySchwartz.weightSchwartz ⟨a, ha⟩ f
  have hfun : (fun u : ℝ ↦ f (expPosReal u)) =
      (fun y : ℝ ↦ ((Real.exp (-a * y) : ℝ) : ℂ)) * (ψ : ℝ → ℂ) := by
    ext y
    simp only [Pi.mul_apply, ψ, ExpDecaySchwartz.weightSchwartz_apply, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  rw [hfun, iteratedDeriv_mul ((contDiff_ofReal_exp_mul (-a)).contDiffAt.of_le (mod_cast le_top))
    ((ψ.smooth ⊤).contDiffAt.of_le (mod_cast le_top))]
  calc ‖x‖ ^ n * (Real.exp (a * x) *
        ‖∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℂ) *
            iteratedDeriv i (fun y : ℝ ↦ ((Real.exp (-a * y) : ℝ) : ℂ)) x *
            iteratedDeriv (k - i) (ψ : ℝ → ℂ) x‖)
      ≤ ‖x‖ ^ n * (Real.exp (a * x) *
        ∑ i ∈ Finset.range (k + 1),
          ‖(k.choose i : ℂ) *
            iteratedDeriv i (fun y : ℝ ↦ ((Real.exp (-a * y) : ℝ) : ℂ)) x *
            iteratedDeriv (k - i) (ψ : ℝ → ℂ) x‖) := by
        gcongr
        exact norm_sum_le _ _
    _ = ∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * |a| ^ (k - r) *
            (‖x‖ ^ n * ‖iteratedFDeriv ℝ r (ψ : ℝ → ℂ) x‖) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h1 : k + 1 - 1 - r = k - r := by omega
        have h2 : k - (k - r) = r := Nat.sub_sub_self hrle
        rw [h1, h2, Nat.choose_symm hrle, _root_.SchwartzBruhat.ExpSchwartz.iteratedDeriv_exp_mul,
          norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
          Real.norm_of_nonneg (Real.exp_pos _).le, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        have hexp : Real.exp (a * x) * Real.exp (-a * x) = 1 := by
          rw [← Real.exp_add]
          simp
        calc |x| ^ n * (Real.exp (a * x) *
              ((k.choose r : ℝ) * (|a| ^ (k - r) * Real.exp (-a * x)) *
                ‖iteratedDeriv r (ψ : ℝ → ℂ) x‖))
            = (k.choose r : ℝ) * |a| ^ (k - r) *
                ((Real.exp (a * x) * Real.exp (-a * x)) *
                  (|x| ^ n * ‖iteratedDeriv r (ψ : ℝ → ℂ) x‖)) := by ring
          _ = _ := by rw [hexp, one_mul]
    _ ≤ ∑ r ∈ Finset.range (k + 1),
          (k.choose r : ℝ) * |a| ^ (k - r) * ExpDecaySchwartz.seminorm ⟨a, ha⟩ n r f := by
        refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact ψ.le_seminorm ℂ n r x

/-! ### Equivalences among `ExpDecaySchwartz`, `ExpSchwartz`, `ExpSchwartzPos`, and
`StripSchwartzFun` -/

private def toExpSchwartzLM (I : Set ℝ) :
    ExpDecaySchwartz I →ₗ[ℂ] _root_.SchwartzBruhat.ExpSchwartz I where
  toFun f :=
    { toFun := fun u ↦ f (expPosReal u)
      smooth' := f.smooth'
      decay' := fun a ha n k ↦
        ⟨∑ r ∈ Finset.range (k + 1),
            (k.choose r : ℝ) * |a| ^ (k - r) * ExpDecaySchwartz.seminorm ⟨a, ha⟩ n r f,
          fun x ↦ expDecay_unweighted_bound f ha n k x⟩ }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def ofExpSchwartzLM (I : Set ℝ) :
    _root_.SchwartzBruhat.ExpSchwartz I →ₗ[ℂ] ExpDecaySchwartz I where
  toFun g :=
    { toFun := fun t ↦ g (Real.log ((t : ℝ≥0) : ℝ))
      smooth' := by
        have heq : (fun u : ℝ ↦ g (Real.log ((expPosReal u : ℝ≥0) : ℝ))) = g := by
          ext u
          rw [log_expPosReal]
        rw [heq]
        exact g.smooth
      decay' := fun a ha k n ↦ by
        let ψ : 𝓢(ℝ, ℂ) := _root_.SchwartzBruhat.ExpSchwartz.twistCLM ⟨a, ha⟩ g
        obtain ⟨C, hC⟩ := ψ.decay' k n
        refine ⟨C, fun u ↦ ?_⟩
        have heq : (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) *
            g (Real.log ((expPosReal v : ℝ≥0) : ℝ))) = (ψ : ℝ → ℂ) := by
          ext v
          rw [log_expPosReal]
          rfl
        rw [heq, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hC u }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Topological `ℂ`-linear isomorphism between `ExpDecaySchwartz I` on `ℝ≥0ˣ` and
`SchwartzBruhat.ExpSchwartz I` on `ℝ` induced by `expPosReal : ℝ → ℝ≥0ˣ`. -/
def expDecaySchwartzEquivExpSchwartz (I : Set ℝ) :
    ExpDecaySchwartz I ≃L[ℂ] _root_.SchwartzBruhat.ExpSchwartz I :=
  ContinuousLinearEquiv.equivOfInverse
    { toLinearMap := toExpSchwartzLM I
      cont := by
        rw [_root_.SchwartzBruhat.ExpSchwartz.continuous_iff_forall_twistCLM]
        intro a
        exact (ExpDecaySchwartz.weightSchwartzCLM a).continuous.congr fun f ↦ by
          ext u
          rfl }
    { toLinearMap := ofExpSchwartzLM I
      cont := by
        refine WithSeminorms.continuous_of_isBounded
          _root_.SchwartzBruhat.ExpSchwartz.withSeminorms
          (ExpDecaySchwartz.withSeminorms I) (ofExpSchwartzLM I) fun ⟨a, k, n⟩ ↦ ?_
        have hcont : Continuous ((SchwartzMap.seminorm ℂ k n).comp
            (_root_.SchwartzBruhat.ExpSchwartz.twistCLM a).toLinearMap) :=
          ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (k, n)).comp
            (_root_.SchwartzBruhat.ExpSchwartz.twistCLM a).continuous
        obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous
          _root_.SchwartzBruhat.ExpSchwartz.withSeminorms _ hcont
        refine ⟨s, C, fun g ↦ ?_⟩
        have heq : ExpDecaySchwartz.seminormFamily I (a, k, n) (ofExpSchwartzLM I g) =
            ((SchwartzMap.seminorm ℂ k n).comp
              (_root_.SchwartzBruhat.ExpSchwartz.twistCLM a).toLinearMap) g := by
          change SchwartzMap.seminorm ℂ k n
              (ExpDecaySchwartz.weightSchwartz a (ofExpSchwartzLM I g)) =
            SchwartzMap.seminorm ℂ k n (_root_.SchwartzBruhat.ExpSchwartz.twistCLM a g)
          congr 1
          ext u
          change (Real.exp (a.1 * u) : ℂ) * g (Real.log ((expPosReal u : ℝ≥0) : ℝ)) =
            ((Real.exp (a.1 * u) : ℝ) : ℂ) * g u
          rw [log_expPosReal]
        simpa only [Seminorm.comp_apply, heq] using hC g }
    (fun f ↦ by
      ext t
      change f (expPosReal (Real.log ((t : ℝ≥0) : ℝ))) = f t
      rw [expPosReal_log])
    (fun g ↦ by
      ext u
      change g (Real.log ((expPosReal u : ℝ≥0) : ℝ)) = g u
      rw [log_expPosReal])

@[simp]
theorem expDecaySchwartzEquivExpSchwartz_apply (I : Set ℝ) (f : ExpDecaySchwartz I) (u : ℝ) :
    expDecaySchwartzEquivExpSchwartz I f u = f (expPosReal u) := by
  rfl

@[simp]
theorem expDecaySchwartzEquivExpSchwartz_symm_apply (I : Set ℝ)
    (g : _root_.SchwartzBruhat.ExpSchwartz I) (t : ℝ≥0ˣ) :
    (expDecaySchwartzEquivExpSchwartz I).symm g t = g (Real.log ((t : ℝ≥0) : ℝ)) := by
  rfl

/-- Topological `ℂ`-linear isomorphism between `ExpDecaySchwartz I` and
`SchwartzBruhat.ExpSchwartzPos I`, acting as the identity on underlying functions `ℝ≥0ˣ → ℂ`. -/
def expDecaySchwartzEquivExpSchwartzPos (I : Set ℝ) :
    ExpDecaySchwartz I ≃L[ℂ] _root_.SchwartzBruhat.ExpSchwartzPos I :=
  (expDecaySchwartzEquivExpSchwartz I).trans
    (_root_.SchwartzBruhat.ExpSchwartzPos.expCLE I).symm

@[simp]
theorem expDecaySchwartzEquivExpSchwartzPos_apply (I : Set ℝ) (f : ExpDecaySchwartz I)
    (t : ℝ≥0ˣ) :
    expDecaySchwartzEquivExpSchwartzPos I f t = f t := by
  change ((_root_.SchwartzBruhat.ExpSchwartzPos.expCLE I).symm
    (expDecaySchwartzEquivExpSchwartz I f)) t = f t
  rw [_root_.SchwartzBruhat.ExpSchwartzPos.expCLE_symm_apply,
    expDecaySchwartzEquivExpSchwartz_apply, expPosReal_log]

@[simp]
theorem expDecaySchwartzEquivExpSchwartzPos_symm_apply (I : Set ℝ)
    (g : _root_.SchwartzBruhat.ExpSchwartzPos I) (t : ℝ≥0ˣ) :
    (expDecaySchwartzEquivExpSchwartzPos I).symm g t = g t := by
  change (expDecaySchwartzEquivExpSchwartz I).symm
    (_root_.SchwartzBruhat.ExpSchwartzPos.expCLE I g) t = g t
  rw [expDecaySchwartzEquivExpSchwartz_symm_apply,
    _root_.SchwartzBruhat.ExpSchwartzPos.expCLE_apply, expPosHomeo_log_eq]

private lemma one_add_abs_pow_mul_iteratedDeriv_weight_le {I : Set ℝ} (f : ExpDecaySchwartz I)
    {a : ℝ} (ha : a ∈ I) (k n : ℕ) (u : ℝ) :
    (1 + |u|) ^ k * ‖iteratedDeriv n
        (fun x : ℝ ↦ (Real.exp (a * x) : ℂ) * f (expPosReal x)) u‖ ≤
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * ExpDecaySchwartz.seminorm ⟨a, ha⟩ j n f := by
  rw [add_comm, add_pow, Finset.sum_mul]
  calc ∑ j ∈ Finset.range (k + 1),
        |u| ^ j * (1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
          ‖iteratedDeriv n (fun x : ℝ ↦ (Real.exp (a * x) : ℂ) * f (expPosReal x)) u‖
      = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
          (‖u‖ ^ j *
            ‖iteratedDeriv n (fun x : ℝ ↦ (Real.exp (a * x) : ℂ) * f (expPosReal x)) u‖) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_pow, mul_one, Real.norm_eq_abs]
        ring
    _ ≤ ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * ExpDecaySchwartz.seminorm ⟨a, ha⟩ j n f :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (ExpDecaySchwartz.le_seminorm ⟨a, ha⟩ j n f u)
            (Nat.cast_nonneg _)

private lemma smooth_comp_expPosReal_of_smoothFun
    (f : _root_.SchwartzBruhat.SmoothFun ℝ≥0ˣ) :
    ContDiff ℝ ∞ (fun u : ℝ ↦ f (expPosReal u)) := by
  have heq : (fun u : ℝ ↦ f (expPosReal u)) =
      (fun t : Fin 1 → ℝ ↦
        f ((1 : ℝ≥0ˣ) *
          ∏ i : Fin 1, PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.expOneParam (t i)))
      ∘ (fun u : ℝ ↦ fun _ : Fin 1 ↦ u) := by
    ext u
    simp [expOneParam_rPos_apply]
  rw [heq]
  exact (f.isSmooth'.2 1
    (fun _ ↦ PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.expOneParam) 1).comp
    (contDiff_pi.mpr fun _ ↦ contDiff_id)

private lemma iteratedDeriv_comp_expPosReal_eq_rPosEulerOp
    (f : _root_.SchwartzBruhat.SmoothFun ℝ≥0ˣ) (n : ℕ) (u : ℝ) :
    iteratedDeriv n (fun v : ℝ ↦ f (expPosReal v)) u =
      ((_root_.SchwartzBruhat.rPosEulerOp ^ n).1 f) (expPosReal u) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun v : ℝ ↦ f (expPosReal v)) =
        fun v : ℝ ↦ ((_root_.SchwartzBruhat.rPosEulerOp ^ n).1 f) (expPosReal v) :=
      funext ih
    rw [hfun]
    have hder := _root_.SchwartzBruhat.SmoothFun.hasDerivAt_along_oneParam
      PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.expOneParam
      ((_root_.SchwartzBruhat.rPosEulerOp ^ n).1 f) 1 u
    have heq : (fun v : ℝ ↦
        ((_root_.SchwartzBruhat.rPosEulerOp ^ n).1 f)
          (1 * PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.expOneParam v)) =
        fun v : ℝ ↦ ((_root_.SchwartzBruhat.rPosEulerOp ^ n).1 f) (expPosReal v) := by
      ext v
      simp [expOneParam_rPos_apply]
    rw [heq, one_mul, expOneParam_rPos_apply] at hder
    rw [hder.deriv]
    change (_root_.SchwartzBruhat.SmoothFun.dirDeriv
        PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.expOneParam
        ((_root_.SchwartzBruhat.rPosEulerOp ^ n).1 f)) (expPosReal u) =
      ((_root_.SchwartzBruhat.rPosEulerOp ^ (n + 1)).1 f) (expPosReal u)
    rw [pow_succ']
    rfl

private def toStripFun (I : Set ℝ) (f : ExpDecaySchwartz I) :
    _root_.SchwartzBruhat.StripSchwartzFun
      PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I :=
  _root_.SchwartzBruhat.stripSchwartzFunOfLogNorm
    PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I
    (f := fun u : ℝ ↦ f (expPosReal u))
    f.smooth'
    (fun a ha k n ↦
      ⟨∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * ExpDecaySchwartz.seminorm ⟨a, ha⟩ j n f,
        fun u ↦ one_add_abs_pow_mul_iteratedDeriv_weight_le f ha k n u⟩)

private lemma toStripFun_apply (I : Set ℝ) (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) :
    toStripFun I f t = f t := by
  change (_root_.SchwartzBruhat.stripSchwartzFunOfLogNorm
    PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I _ _) t = f t
  rw [_root_.SchwartzBruhat.stripSchwartzFunOfLogNorm_apply,
    PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits_logNorm, expPosReal_log]

private def toStripSchwartzFunLM (I : Set ℝ) :
    ExpDecaySchwartz I →ₗ[ℂ]
      _root_.SchwartzBruhat.StripSchwartzFun
        PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I where
  toFun := toStripFun I
  map_add' f₁ f₂ := DFunLike.ext _ _ fun t ↦ by
    rw [_root_.SchwartzBruhat.StripSchwartzFun.add_apply, toStripFun_apply, toStripFun_apply,
      toStripFun_apply, ExpDecaySchwartz.add_apply]
  map_smul' c f := DFunLike.ext _ _ fun t ↦ by
    rw [RingHom.id_apply, _root_.SchwartzBruhat.StripSchwartzFun.smul_apply, toStripFun_apply,
      toStripFun_apply, ExpDecaySchwartz.smul_apply]

private def ofStripSchwartzFunLM (I : Set ℝ) :
    _root_.SchwartzBruhat.StripSchwartzFun
        PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I →ₗ[ℂ]
      ExpDecaySchwartz I where
  toFun φ :=
    { toFun := φ
      smooth' := smooth_comp_expPosReal_of_smoothFun φ.toSmoothFun
      decay' := fun a ha k n ↦ by
        let fa : _root_.SchwartzBruhat.SmoothFun ℝ≥0ˣ :=
          _root_.SchwartzBruhat.SmoothFun.mulNormPow
            PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits a φ.toSmoothFun
        refine ⟨_root_.SchwartzBruhat.stripSeminorm
          PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I ⟨a, ha⟩ k
          (_root_.SchwartzBruhat.rPosEulerOp ^ n) φ, fun u ↦ ?_⟩
        have heq : (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * φ (expPosReal v)) =
            fun v : ℝ ↦ fa (expPosReal v) := by
          ext v
          simp [fa, _root_.SchwartzBruhat.SmoothFun.mulNormPow_apply]
        rw [heq, iteratedDeriv_comp_expPosReal_eq_rPosEulerOp fa n u]
        have hu_le : ‖u‖ ^ k ≤
            (1 + |PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.logNorm
              (expPosReal u)|) ^ k := by
          rw [Real.norm_eq_abs, PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits_logNorm,
            log_expPosReal]
          exact pow_le_pow_left₀ (abs_nonneg u) (by linarith) k
        calc ‖u‖ ^ k * ‖((_root_.SchwartzBruhat.rPosEulerOp ^ n).1 fa) (expPosReal u)‖
            ≤ (1 + |PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.logNorm
                (expPosReal u)|) ^ k *
                ‖((_root_.SchwartzBruhat.rPosEulerOp ^ n).1 fa) (expPosReal u)‖ := by gcongr
          _ ≤ _root_.SchwartzBruhat.stripSeminorm
                PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I ⟨a, ha⟩ k
                (_root_.SchwartzBruhat.rPosEulerOp ^ n) φ :=
              _root_.SchwartzBruhat.le_stripSeminorm
                PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I ⟨a, ha⟩ k
                (_root_.SchwartzBruhat.rPosEulerOp ^ n) φ (expPosReal u) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Topological `ℂ`-linear isomorphism between `ExpDecaySchwartz I` and
`SchwartzBruhat.StripSchwartzFun ModulatedGroup.nnrealUnits I`, preserving pointwise values on
`ℝ≥0ˣ`. -/
def expDecaySchwartzEquivStripSchwartzFun (I : Set ℝ) :
    ExpDecaySchwartz I ≃L[ℂ]
      _root_.SchwartzBruhat.StripSchwartzFun
        PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I :=
  ContinuousLinearEquiv.equivOfInverse
    { toLinearMap := toStripSchwartzFunLM I
      cont := by
        refine WithSeminorms.continuous_of_isBounded
          (ExpDecaySchwartz.withSeminorms I)
          (_root_.SchwartzBruhat.stripSchwartzFun_withSeminorms
            PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I)
          (toStripSchwartzFunLM I) fun ⟨a, k, D⟩ ↦ ?_
        classical
        obtain ⟨p, hp⟩ := _root_.SchwartzBruhat.exists_poly_diffOp_smoothFunOfLogNorm
          PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits D
        let s : Finset (I × ℕ × ℕ) :=
          p.support.biUnion fun n ↦ (Finset.range (k + 1)).image fun j ↦ (a, j, n)
        let Cval : ℝ := ∑ n ∈ p.support, ∑ j ∈ Finset.range (k + 1),
          ‖p.coeff n‖ * (k.choose j : ℝ)
        let C : ℝ≥0 := ⟨Cval, Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by positivity⟩
        refine ⟨s, C, fun f ↦ ?_⟩
        change _root_.SchwartzBruhat.schwartzSeminorm
            PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits k D
            (_root_.SchwartzBruhat.StripSchwartzFun.twist
              PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I a.2 (toStripFun I f)) ≤
          (C : ℝ) * (s.sup (ExpDecaySchwartz.seminormFamily I)) f
        rw [_root_.SchwartzBruhat.schwartzSeminorm_le_iff]
        intro t
        have hprod : ContDiff ℝ ∞
            (fun x : ℝ ↦ (Real.exp (a.1 * x) : ℂ) * f (expPosReal x)) :=
          (contDiff_ofReal_exp_mul a.1).mul f.smooth'
        have hmul :
            (_root_.SchwartzBruhat.StripSchwartzFun.twist
              PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I a.2
              (toStripFun I f)).toSmoothFun =
            _root_.SchwartzBruhat.smoothFunOfLogNorm
              PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits hprod := by
          refine DFunLike.ext _ _ fun g ↦ ?_
          rw [_root_.SchwartzBruhat.StripSchwartzFun.twist_toSmoothFun,
            _root_.SchwartzBruhat.SmoothFun.mulNormPow_apply,
            _root_.SchwartzBruhat.StripSchwartzFun.toSmoothFun_apply, toStripFun_apply,
            _root_.SchwartzBruhat.smoothFunOfLogNorm_apply,
            PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits_logNorm, expPosReal_log]
        change (1 + |PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.logNorm t|) ^ k *
            ‖D.1 (_root_.SchwartzBruhat.StripSchwartzFun.twist
              PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I a.2
              (toStripFun I f)).toSmoothFun t‖ ≤
          (C : ℝ) * (s.sup (ExpDecaySchwartz.seminormFamily I)) f
        rw [hmul, hp hprod t, Polynomial.sum_def]
        set u : ℝ := PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.logNorm t
        have hw : 0 ≤ (1 + |u|) ^ k := by positivity
        calc (1 + |u|) ^ k * ‖∑ n ∈ p.support, p.coeff n *
              iteratedDeriv n (fun x : ℝ ↦ (Real.exp (a.1 * x) : ℂ) * f (expPosReal x)) u‖
            ≤ (1 + |u|) ^ k * ∑ n ∈ p.support, ‖p.coeff n *
                iteratedDeriv n (fun x : ℝ ↦ (Real.exp (a.1 * x) : ℂ) * f (expPosReal x)) u‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw
          _ = ∑ n ∈ p.support, ‖p.coeff n‖ * ((1 + |u|) ^ k *
                ‖iteratedDeriv n (fun x : ℝ ↦ (Real.exp (a.1 * x) : ℂ) * f (expPosReal x))
                  u‖) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [norm_mul]
              ring
          _ ≤ ∑ n ∈ p.support, ‖p.coeff n‖ *
                ∑ j ∈ Finset.range (k + 1),
                  (k.choose j : ℝ) * ExpDecaySchwartz.seminorm a j n f :=
              Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
                (one_add_abs_pow_mul_iteratedDeriv_weight_le f a.2 k n u) (norm_nonneg _)
          _ ≤ ∑ n ∈ p.support, ‖p.coeff n‖ *
                ∑ j ∈ Finset.range (k + 1),
                  (k.choose j : ℝ) * (s.sup (ExpDecaySchwartz.seminormFamily I)) f := by
              refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
                (norm_nonneg _)
              have hmem : (a, j, n) ∈ s := Finset.mem_biUnion.mpr
                ⟨n, hn, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
              exact Seminorm.le_def.mp
                (Finset.le_sup (f := ExpDecaySchwartz.seminormFamily I) hmem) f
          _ = (C : ℝ) * (s.sup (ExpDecaySchwartz.seminormFamily I)) f := by
              change _ = (∑ n ∈ p.support, ∑ j ∈ Finset.range (k + 1),
                  ‖p.coeff n‖ * (k.choose j : ℝ)) *
                (s.sup (ExpDecaySchwartz.seminormFamily I)) f
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring }
    { toLinearMap := ofStripSchwartzFunLM I
      cont := by
        refine WithSeminorms.continuous_of_isBounded
          (_root_.SchwartzBruhat.stripSchwartzFun_withSeminorms
            PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I)
          (ExpDecaySchwartz.withSeminorms I)
          (ofStripSchwartzFunLM I) fun ⟨a, k, n⟩ ↦ ?_
        refine ⟨{(a, k, _root_.SchwartzBruhat.rPosEulerOp ^ n)}, 1, fun φ ↦ ?_⟩
        simp only [Finset.sup_singleton, one_smul,
          _root_.SchwartzBruhat.stripSeminormFamily_apply]
        refine ExpDecaySchwartz.seminorm_le_bound a k n (ofStripSchwartzFunLM I φ)
          (apply_nonneg _ φ) fun u ↦ ?_
        let fa : _root_.SchwartzBruhat.SmoothFun ℝ≥0ˣ :=
          _root_.SchwartzBruhat.SmoothFun.mulNormPow
            PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits a.1 φ.toSmoothFun
        have heq : (fun v : ℝ ↦ (Real.exp (a.1 * v) : ℂ) *
              (ofStripSchwartzFunLM I φ) (expPosReal v)) =
            fun v : ℝ ↦ fa (expPosReal v) := by
          ext v
          simp [fa, ofStripSchwartzFunLM, _root_.SchwartzBruhat.SmoothFun.mulNormPow_apply]
        rw [heq, iteratedDeriv_comp_expPosReal_eq_rPosEulerOp fa n u]
        have hu_le : ‖u‖ ^ k ≤
            (1 + |PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.logNorm
              (expPosReal u)|) ^ k := by
          rw [Real.norm_eq_abs, PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits_logNorm,
            log_expPosReal]
          exact pow_le_pow_left₀ (abs_nonneg u) (by linarith) k
        calc ‖u‖ ^ k * ‖((_root_.SchwartzBruhat.rPosEulerOp ^ n).1 fa) (expPosReal u)‖
            ≤ (1 + |PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits.logNorm
                (expPosReal u)|) ^ k *
                ‖((_root_.SchwartzBruhat.rPosEulerOp ^ n).1 fa) (expPosReal u)‖ := by gcongr
          _ ≤ _root_.SchwartzBruhat.stripSeminorm
                PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I a k
                (_root_.SchwartzBruhat.rPosEulerOp ^ n) φ :=
              _root_.SchwartzBruhat.le_stripSeminorm
                PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I a k
                (_root_.SchwartzBruhat.rPosEulerOp ^ n) φ (expPosReal u) }
    (fun f ↦ by
      ext t
      change toStripFun I f t = f t
      exact toStripFun_apply I f t)
    (fun φ ↦ DFunLike.ext _ _ fun t ↦ by
      change toStripFun I (ofStripSchwartzFunLM I φ) t = φ t
      rw [toStripFun_apply]
      rfl)

@[simp]
theorem expDecaySchwartzEquivStripSchwartzFun_apply (I : Set ℝ) (f : ExpDecaySchwartz I)
    (t : ℝ≥0ˣ) :
    expDecaySchwartzEquivStripSchwartzFun I f t = f t := by
  change toStripFun I f t = f t
  exact toStripFun_apply I f t

@[simp]
theorem expDecaySchwartzEquivStripSchwartzFun_symm_apply (I : Set ℝ)
    (φ : _root_.SchwartzBruhat.StripSchwartzFun
      PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I)
    (t : ℝ≥0ˣ) :
    (expDecaySchwartzEquivStripSchwartzFun I).symm φ t = φ t := by
  rfl

private def ofSchwartzRealSingletonZeroLM :
    𝓢(ℝ, ℂ) →ₗ[ℂ] ExpDecaySchwartz ({0} : Set ℝ) where
  toFun ψ :=
    { toFun := fun t ↦ ψ (Real.log ((t : ℝ≥0) : ℝ))
      smooth' := by
        have heq : (fun u : ℝ ↦ ψ (Real.log ((expPosReal u : ℝ≥0) : ℝ))) = (ψ : ℝ → ℂ) := by
          ext u
          rw [log_expPosReal]
        rw [heq]
        exact ψ.smooth ⊤
      decay' := fun a ha k n ↦ by
        rcases Set.mem_singleton_iff.mp ha with rfl
        obtain ⟨C, hC⟩ := ψ.decay' k n
        refine ⟨C, fun u ↦ ?_⟩
        have heq : (fun v : ℝ ↦ (Real.exp ((0 : ℝ) * v) : ℂ) *
            ψ (Real.log ((expPosReal v : ℝ≥0) : ℝ))) = (ψ : ℝ → ℂ) := by
          ext v
          simp
        rw [heq, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact hC u }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Topological `ℂ`-linear isomorphism `ExpDecaySchwartz {0} ≃L[ℂ] 𝓢(ℝ, ℂ)` induced by
`expPosReal : ℝ → ℝ≥0ˣ`. -/
def expDecaySchwartzSingletonZeroEquivSchwartzReal :
    ExpDecaySchwartz ({0} : Set ℝ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (ExpDecaySchwartz.weightSchwartzCLM ⟨0, Set.mem_singleton 0⟩)
    { toLinearMap := ofSchwartzRealSingletonZeroLM
      cont := by
        refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ ℝ ℂ)
          (ExpDecaySchwartz.withSeminorms ({0} : Set ℝ))
          ofSchwartzRealSingletonZeroLM fun ⟨a, k, n⟩ ↦ ?_
        refine ⟨{(k, n)}, 1, fun ψ ↦ ?_⟩
        simp only [Finset.sup_singleton, one_smul]
        refine ExpDecaySchwartz.seminorm_le_bound a k n (ofSchwartzRealSingletonZeroLM ψ)
          (apply_nonneg _ ψ) fun u ↦ ?_
        have ha0 : a.1 = 0 := Set.mem_singleton_iff.mp a.2
        have heq : (fun v : ℝ ↦ (Real.exp (a.1 * v) : ℂ) *
              (ofSchwartzRealSingletonZeroLM ψ) (expPosReal v)) = (ψ : ℝ → ℂ) := by
          ext v
          simp [ofSchwartzRealSingletonZeroLM, ha0]
        rw [heq, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        exact ψ.le_seminorm ℂ k n u }
    (fun f ↦ by
      ext t
      change (Real.exp ((0 : ℝ) * Real.log ((t : ℝ≥0) : ℝ)) : ℂ) *
          f (expPosReal (Real.log ((t : ℝ≥0) : ℝ))) = f t
      simp [expPosReal_log])
    (fun ψ ↦ by
      ext u
      change (Real.exp ((0 : ℝ) * u) : ℂ) * ψ (Real.log ((expPosReal u : ℝ≥0) : ℝ)) = ψ u
      simp)

@[simp]
theorem expDecaySchwartzSingletonZeroEquivSchwartzReal_apply
    (f : ExpDecaySchwartz ({0} : Set ℝ)) (u : ℝ) :
    expDecaySchwartzSingletonZeroEquivSchwartzReal f u = f (expPosReal u) := by
  change (Real.exp ((0 : ℝ) * u) : ℂ) * f (expPosReal u) = f (expPosReal u)
  simp

@[simp]
theorem expDecaySchwartzSingletonZeroEquivSchwartzReal_symm_apply (ψ : 𝓢(ℝ, ℂ)) (t : ℝ≥0ˣ) :
    expDecaySchwartzSingletonZeroEquivSchwartzReal.symm ψ t = ψ (Real.log ((t : ℝ≥0) : ℝ)) := by
  rfl

/-- Topological `ℂ`-linear isomorphism `ExpDecaySchwartz {0} ≃L[ℂ] SchwartzBruhat.SchwartzPos`,
acting as the identity on underlying functions `ℝ≥0ˣ → ℂ`. -/
def expDecaySchwartzSingletonZeroEquivSchwartzPos :
    ExpDecaySchwartz ({0} : Set ℝ) ≃L[ℂ] _root_.SchwartzBruhat.SchwartzPos :=
  expDecaySchwartzSingletonZeroEquivSchwartzReal.trans
    _root_.SchwartzBruhat.SchwartzPos.expCLE.symm

@[simp]
theorem expDecaySchwartzSingletonZeroEquivSchwartzPos_apply
    (f : ExpDecaySchwartz ({0} : Set ℝ)) (t : ℝ≥0ˣ) :
    expDecaySchwartzSingletonZeroEquivSchwartzPos f t = f t := by
  change (_root_.SchwartzBruhat.SchwartzPos.expCLE.symm
    (expDecaySchwartzSingletonZeroEquivSchwartzReal f)) t = f t
  rw [_root_.SchwartzBruhat.SchwartzPos.expCLE_symm_apply,
    expDecaySchwartzSingletonZeroEquivSchwartzReal_apply, expPosReal_log]

@[simp]
theorem expDecaySchwartzSingletonZeroEquivSchwartzPos_symm_apply
    (φ : _root_.SchwartzBruhat.SchwartzPos) (t : ℝ≥0ˣ) :
    expDecaySchwartzSingletonZeroEquivSchwartzPos.symm φ t = φ t := by
  change expDecaySchwartzSingletonZeroEquivSchwartzReal.symm
    (_root_.SchwartzBruhat.SchwartzPos.expCLE φ) t = φ t
  rw [expDecaySchwartzSingletonZeroEquivSchwartzReal_symm_apply,
    _root_.SchwartzBruhat.SchwartzPos.expCLE_apply, expPosHomeo_log_eq]

/-! ### Projective topology, `0 ∈ I` inclusion, and restriction on `ExpDecaySchwartz` -/

namespace ExpDecaySchwartz

variable {I : Set ℝ}

/-- Multiplicative twist map `f ↦ (t ↦ t ^ a * f t)` from `ExpDecaySchwartz I` continuously into
`SchwartzBruhat.SchwartzPos` for each exponent `a ∈ I`. -/
def twistPosCLM (a : I) : ExpDecaySchwartz I →L[ℂ] _root_.SchwartzBruhat.SchwartzPos :=
  _root_.SchwartzBruhat.SchwartzPos.expCLE.symm.toContinuousLinearMap.comp
    (weightSchwartzCLM a)

/-- Characterization of `twistPosCLM` via `SchwartzPos.expCLE.symm` and `weightSchwartzCLM`. -/
theorem twistPosCLM_eq_expCLE_symm_weightSchwartzCLM (a : I) (f : ExpDecaySchwartz I) :
    twistPosCLM a f = _root_.SchwartzBruhat.SchwartzPos.expCLE.symm (weightSchwartzCLM a f) := by
  rfl

@[simp]
theorem twistPosCLM_apply (a : I) (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) :
    twistPosCLM a f t = ((((t : ℝ≥0) : ℝ) ^ a.1 : ℝ) : ℂ) * f t := by
  change (_root_.SchwartzBruhat.SchwartzPos.expCLE.symm (weightSchwartzCLM a f)) t = _
  rw [_root_.SchwartzBruhat.SchwartzPos.expCLE_symm_apply, weightSchwartzCLM_apply,
    weightSchwartz_apply, expPosReal_log]
  have ht : 0 < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (Units.zero_lt t)
  change ((Real.exp (a.1 * Real.log ((t : ℝ≥0) : ℝ)) : ℝ) : ℂ) * f t =
    ((((t : ℝ≥0) : ℝ) ^ a.1 : ℝ) : ℂ) * f t
  rw [mul_comm a.1, ← Real.rpow_def_of_pos ht]

/-- Factoring `twistPosCLM a` through `SchwartzPos.ofExpSchwartzPosTwistCLM a`. -/
theorem twistPosCLM_eq_ofExpSchwartzPosTwistCLM (a : I) (f : ExpDecaySchwartz I) :
    twistPosCLM a f = _root_.SchwartzBruhat.SchwartzPos.ofExpSchwartzPosTwistCLM a
      (expDecaySchwartzEquivExpSchwartzPos I f) := by
  ext t
  rw [twistPosCLM_apply, _root_.SchwartzBruhat.SchwartzPos.ofExpSchwartzPosTwistCLM_apply,
    expDecaySchwartzEquivExpSchwartzPos_apply]

/-- **Projective topology theorem**: the locally convex topology on `ExpDecaySchwartz I` coincides
with the initial topology induced by the exponential-weight maps
`weightSchwartzCLM a : ExpDecaySchwartz I →L[ℂ] 𝓢(ℝ, ℂ)` (`a ∈ I`). -/
theorem topologicalSpace_eq_iInf_induced_weightSchwartz :
    (inferInstance : TopologicalSpace (ExpDecaySchwartz I)) =
      ⨅ a : I, TopologicalSpace.induced (weightSchwartzCLM a) inferInstance := by
  calc (inferInstance : TopologicalSpace (ExpDecaySchwartz I))
      = TopologicalSpace.induced (expDecaySchwartzEquivExpSchwartz I) inferInstance :=
        (expDecaySchwartzEquivExpSchwartz I).toHomeomorph.isInducing.eq_induced
    _ = TopologicalSpace.induced (expDecaySchwartzEquivExpSchwartz I)
          (⨅ a : I, TopologicalSpace.induced
            (_root_.SchwartzBruhat.ExpSchwartz.twistCLM a) inferInstance) :=
        congrArg (TopologicalSpace.induced (expDecaySchwartzEquivExpSchwartz I))
          _root_.SchwartzBruhat.ExpSchwartz.topologicalSpace_eq_iInf_induced_twist
    _ = ⨅ a : I, TopologicalSpace.induced (weightSchwartzCLM a) inferInstance := by
        rw [induced_iInf]
        refine iInf_congr fun a ↦ ?_
        rw [induced_compose]
        have hcomp : ((_root_.SchwartzBruhat.ExpSchwartz.twistCLM a :
            _root_.SchwartzBruhat.ExpSchwartz I → 𝓢(ℝ, ℂ)) ∘
            (expDecaySchwartzEquivExpSchwartz I : ExpDecaySchwartz I →
              _root_.SchwartzBruhat.ExpSchwartz I)) = weightSchwartzCLM a := by
          funext f
          ext u
          rfl
        rw [hcomp]

/-- **Projective topology via multiplicative twists**: the topology on `ExpDecaySchwartz I`
coincides with the initial topology induced by `twistPosCLM a : ExpDecaySchwartz I →L[ℂ]
SchwartzPos` (`a ∈ I`). -/
theorem topologicalSpace_eq_iInf_induced_twistPos :
    (inferInstance : TopologicalSpace (ExpDecaySchwartz I)) =
      ⨅ a : I, TopologicalSpace.induced (twistPosCLM a) inferInstance := by
  rw [topologicalSpace_eq_iInf_induced_weightSchwartz]
  refine iInf_congr fun a ↦ ?_
  have hS : (inferInstance : TopologicalSpace _root_.SchwartzBruhat.SchwartzPos) =
      TopologicalSpace.induced _root_.SchwartzBruhat.SchwartzPos.expCLE inferInstance :=
    _root_.SchwartzBruhat.SchwartzPos.expCLE.toHomeomorph.isInducing.eq_induced
  conv_rhs => rw [hS, induced_compose]
  have hcomp : ((_root_.SchwartzBruhat.SchwartzPos.expCLE :
      _root_.SchwartzBruhat.SchwartzPos → 𝓢(ℝ, ℂ)) ∘
      (twistPosCLM a : ExpDecaySchwartz I → _root_.SchwartzBruhat.SchwartzPos)) =
      weightSchwartzCLM a := by
    funext f
    ext u
    simp [twistPosCLM_eq_expCLE_symm_weightSchwartzCLM]
  rw [hcomp]

/-- Convergence in `ExpDecaySchwartz I` is equivalent to convergence of every exponential twist
`weightSchwartzCLM a` in `𝓢(ℝ, ℂ)`. -/
theorem tendsto_iff_forall_weightSchwartzCLM {α : Type*} {l : Filter α}
    {g : α → ExpDecaySchwartz I} {f : ExpDecaySchwartz I} :
    Tendsto g l (𝓝 f) ↔
      ∀ a : I, Tendsto (fun x ↦ weightSchwartzCLM a (g x)) l (𝓝 (weightSchwartzCLM a f)) := by
  constructor
  · intro hg a
    exact ((weightSchwartzCLM a).continuous.tendsto f).comp hg
  · intro hall
    have heq := topologicalSpace_eq_iInf_induced_weightSchwartz (I := I)
    have ht : @Tendsto α (ExpDecaySchwartz I) g l (@nhds (ExpDecaySchwartz I)
        (⨅ a : I, TopologicalSpace.induced (weightSchwartzCLM a) inferInstance) f) := by
      rw [nhds_iInf, tendsto_iInf]
      intro a
      rw [nhds_induced, tendsto_comap_iff]
      exact hall a
    exact (congrArg (fun τ ↦ Tendsto g l (@nhds (ExpDecaySchwartz I) τ f)) heq).mpr ht

/-- Convergence in `ExpDecaySchwartz I` is equivalent to convergence of every multiplicative twist
`twistPosCLM a` in `SchwartzBruhat.SchwartzPos`. -/
theorem tendsto_iff_forall_twistPosCLM {α : Type*} {l : Filter α}
    {g : α → ExpDecaySchwartz I} {f : ExpDecaySchwartz I} :
    Tendsto g l (𝓝 f) ↔
      ∀ a : I, Tendsto (fun x ↦ twistPosCLM a (g x)) l (𝓝 (twistPosCLM a f)) := by
  constructor
  · intro hg a
    exact ((twistPosCLM a).continuous.tendsto f).comp hg
  · intro hall
    have heq := topologicalSpace_eq_iInf_induced_twistPos (I := I)
    have ht : @Tendsto α (ExpDecaySchwartz I) g l (@nhds (ExpDecaySchwartz I)
        (⨅ a : I, TopologicalSpace.induced (twistPosCLM a) inferInstance) f) := by
      rw [nhds_iInf, tendsto_iInf]
      intro a
      rw [nhds_induced, tendsto_comap_iff]
      exact hall a
    exact (congrArg (fun τ ↦ Tendsto g l (@nhds (ExpDecaySchwartz I) τ f)) heq).mpr ht

/-- A map into `ExpDecaySchwartz I` is continuous iff its composition with every exponential twist
`weightSchwartzCLM a` is continuous. -/
theorem continuous_iff_forall_weightSchwartzCLM {X : Type*} [TopologicalSpace X]
    (g : X → ExpDecaySchwartz I) :
    Continuous g ↔ ∀ a : I, Continuous (fun x ↦ weightSchwartzCLM a (g x)) := by
  constructor
  · intro hg a
    exact (weightSchwartzCLM a).continuous.comp hg
  · intro hall
    have heq := topologicalSpace_eq_iInf_induced_weightSchwartz (I := I)
    have hc : @Continuous X (ExpDecaySchwartz I) ‹_›
        (⨅ a : I, TopologicalSpace.induced (weightSchwartzCLM a) inferInstance) g :=
      continuous_iInf_rng.mpr fun a ↦ continuous_induced_rng.mpr (hall a)
    exact (congrArg (fun τ ↦ @Continuous X (ExpDecaySchwartz I) ‹_› τ g) heq).mpr hc

/-- A map into `ExpDecaySchwartz I` is continuous iff its composition with every multiplicative
twist `twistPosCLM a` is continuous. -/
theorem continuous_iff_forall_twistPosCLM {X : Type*} [TopologicalSpace X]
    (g : X → ExpDecaySchwartz I) :
    Continuous g ↔ ∀ a : I, Continuous (fun x ↦ twistPosCLM a (g x)) := by
  constructor
  · intro hg a
    exact (twistPosCLM a).continuous.comp hg
  · intro hall
    have heq := topologicalSpace_eq_iInf_induced_twistPos (I := I)
    have hc : @Continuous X (ExpDecaySchwartz I) ‹_›
        (⨅ a : I, TopologicalSpace.induced (twistPosCLM a) inferInstance) g :=
      continuous_iInf_rng.mpr fun a ↦ continuous_induced_rng.mpr (hall a)
    exact (congrArg (fun τ ↦ @Continuous X (ExpDecaySchwartz I) ‹_› τ g) heq).mpr hc

/-- Continuous linear inclusion `ExpDecaySchwartz I →L[ℂ] SchwartzBruhat.SchwartzPos` when
`(0 : ℝ) ∈ I`. -/
def ofMemZeroCLM (h0 : (0 : ℝ) ∈ I) :
    ExpDecaySchwartz I →L[ℂ] _root_.SchwartzBruhat.SchwartzPos :=
  twistPosCLM ⟨0, h0⟩

/-- Identification of `ofMemZeroCLM` with `twistPosCLM` at `0 ∈ I`. -/
theorem ofMemZeroCLM_eq_twistPosCLM (h0 : (0 : ℝ) ∈ I) :
    ofMemZeroCLM h0 = twistPosCLM ⟨0, h0⟩ := by
  rfl

@[simp]
theorem ofMemZeroCLM_apply (h0 : (0 : ℝ) ∈ I) (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) :
    ofMemZeroCLM h0 f t = f t := by
  rw [ofMemZeroCLM_eq_twistPosCLM, twistPosCLM_apply, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- The canonical inclusion `ofMemZeroCLM h0` is injective. -/
theorem ofMemZeroCLM_injective (h0 : (0 : ℝ) ∈ I) :
    Function.Injective (ofMemZeroCLM h0) := fun f g h ↦ by
  ext t
  have ht := DFunLike.congr_fun h t
  simpa only [ofMemZeroCLM_apply] using ht

private def restrictLM {I J : Set ℝ} (hJI : J ⊆ I) :
    ExpDecaySchwartz I →ₗ[ℂ] ExpDecaySchwartz J where
  toFun f :=
    { toFun := f
      smooth' := f.smooth'
      decay' := fun a ha ↦ f.decay' a (hJI ha) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Continuous linear restriction map `ExpDecaySchwartz I →L[ℂ] ExpDecaySchwartz J` for `J ⊆ I`.
-/
def restrictCLM {I J : Set ℝ} (hJI : J ⊆ I) :
    ExpDecaySchwartz I →L[ℂ] ExpDecaySchwartz J where
  toLinearMap := restrictLM hJI
  cont := by
    refine WithSeminorms.continuous_of_isBounded (withSeminorms I) (withSeminorms J)
      (restrictLM hJI) fun ⟨a, k, n⟩ ↦ ⟨{(⟨a.1, hJI a.2⟩, k, n)}, 1, fun f ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    exact le_rfl

@[simp]
theorem restrictCLM_apply {I J : Set ℝ} (hJI : J ⊆ I) (f : ExpDecaySchwartz I) (t : ℝ≥0ˣ) :
    restrictCLM hJI f t = f t := by
  rfl

/-- Restriction along the identity inclusion `I ⊆ I` is the identity continuous linear map. -/
theorem restrictCLM_id (I : Set ℝ) :
    restrictCLM (Subset.refl I) = ContinuousLinearMap.id ℂ (ExpDecaySchwartz I) := by
  ext f t
  rfl

/-- Composition of two continuous restriction maps between nested exponent subsets. -/
theorem restrictCLM_comp {I J K : Set ℝ} (hKJ : K ⊆ J) (hJI : J ⊆ I) :
    (restrictCLM hKJ).comp (restrictCLM hJI) = restrictCLM (hKJ.trans hJI) := by
  ext f t
  rfl

/-- Restriction `restrictCLM hJI` is injective for any `J ⊆ I`. -/
theorem restrictCLM_injective {I J : Set ℝ} (hJI : J ⊆ I) :
    Function.Injective (restrictCLM hJI) := fun f g h ↦ by
  ext t
  exact DFunLike.congr_fun h t

end ExpDecaySchwartz

/-! ### General `AnalyticRapidDecay I ≃L[ℂ] Complex.SchwartzBergmanSpace I` bridge -/

/-- `HarmonicAnalysis.SchwartzBruhat.verticalStrip I` agrees definitionally with
`Complex.verticalStripSet I`. -/
theorem verticalStrip_eq_verticalStripSet (I : Set ℝ) :
    verticalStrip I = Complex.verticalStripSet I :=
  rfl

private lemma abs_re_le_max_abs_of_mem_Icc {c d : ℝ} {s : ℂ} (hs : s.re ∈ Set.Icc c d) :
    |s.re| ≤ max |c| |d| := by
  rw [abs_le]
  exact ⟨(neg_le_neg (le_max_left |c| |d|)).trans (neg_abs_le c |>.trans hs.1),
    hs.2.trans ((le_abs_self d).trans (le_max_right |c| |d|))⟩

private lemma norm_pow_mul_le_one_add_abs_im_pow {c d : ℝ} {s : ℂ} (hs : s.re ∈ Set.Icc c d)
    (N : ℕ) (v : ℂ) :
    ‖s ^ N * v‖ ≤ (1 + max |c| |d|) ^ N * ((1 + |s.im|) ^ N * ‖v‖) := by
  have hre : |s.re| ≤ max |c| |d| := abs_re_le_max_abs_of_mem_Icc hs
  have hnorm_s : ‖s‖ ≤ (1 + max |c| |d|) * (1 + |s.im|) := by
    have hsplit : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := (Complex.re_add_im s).symm
    have htri : ‖s‖ ≤ |s.re| + |s.im| := by
      calc ‖s‖ = ‖(s.re : ℂ) + (s.im : ℂ) * Complex.I‖ := by rw [← hsplit]
        _ ≤ ‖(s.re : ℂ)‖ + ‖(s.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |s.re| + |s.im| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    have hR : 0 ≤ max |c| |d| := le_max_of_le_left (abs_nonneg c)
    nlinarith [abs_nonneg s.im]
  have hpow : ‖s‖ ^ N ≤ (1 + max |c| |d|) ^ N * (1 + |s.im|) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg s) hnorm_s N
  calc ‖s ^ N * v‖ = ‖s‖ ^ N * ‖v‖ := by rw [norm_mul, norm_pow]
    _ ≤ ((1 + max |c| |d|) ^ N * (1 + |s.im|) ^ N) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg v)
    _ = (1 + max |c| |d|) ^ N * ((1 + |s.im|) ^ N * ‖v‖) := by ring

private lemma one_add_abs_im_pow_mul_le_norm_pow (k : ℕ) (s v : ℂ) :
    (1 + |s.im|) ^ k * ‖v‖ ≤ (2 : ℝ) ^ k * (‖s ^ 0 * v‖ + ‖s ^ k * v‖) := by
  have him : 1 + |s.im| ≤ 1 + ‖s‖ := add_le_add_right (Complex.abs_im_le_norm s) 1
  have hpow1 : (1 + |s.im|) ^ k ≤ (1 + ‖s‖) ^ k :=
    pow_le_pow_left₀ (by positivity) him k
  have hpow2 : (1 + ‖s‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖s‖ ^ k) := by
    rcases le_total ‖s‖ 1 with hs1 | hs1
    · have h1 : (1 + ‖s‖) ^ k ≤ (2 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖s‖ ^ k) :=
        le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg s) k])
      exact h1.trans h2
    · have h1 : (1 + ‖s‖) ^ k ≤ (2 * ‖s‖) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      rw [mul_pow] at h1
      have h2 : (2 : ℝ) ^ k * ‖s‖ ^ k ≤ (2 : ℝ) ^ k * (1 + ‖s‖ ^ k) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact h1.trans h2
  calc (1 + |s.im|) ^ k * ‖v‖
      ≤ (2 : ℝ) ^ k * (1 + ‖s‖ ^ k) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hpow1.trans hpow2) (norm_nonneg v)
    _ = (2 : ℝ) ^ k * (‖s ^ 0 * v‖ + ‖s ^ k * v‖) := by
        rw [pow_zero, one_mul, norm_mul, norm_pow]
        ring

private lemma analyticRapidDecay_differentiableOn {I : Set ℝ} (F : AnalyticRapidDecay I) :
    DifferentiableOn ℂ F.eval (Complex.verticalStripSet I) :=
  F.differentiableOn_eval

private lemma analyticRapidDecay_bergmanDecay {I : Set ℝ} (F : AnalyticRapidDecay I) ⦃c d : ℝ⦄
    (_hcd : c ≤ d) (hsub : Set.Icc c d ⊆ I) (N : ℕ) :
    ∃ M : ℝ, ∀ s ∈ Complex.verticalStripSet (Set.Icc c d), ‖s ^ N * F.eval s‖ ≤ M := by
  refine ⟨(1 + max |c| |d|) ^ N * AnalyticRapidDecay.seminorm c d hsub N F, fun s hs ↦ ?_⟩
  have hsI : s ∈ verticalStrip I := hsub hs
  rw [AnalyticRapidDecay.eval_of_mem F hsI]
  exact (norm_pow_mul_le_one_add_abs_im_pow hs N (F ⟨s, hsI⟩)).trans
    (mul_le_mul_of_nonneg_left (AnalyticRapidDecay.le_seminorm c d hsub N F hs) (by positivity))

private def toSchwartzBergmanFun (I : Set ℝ) (F : AnalyticRapidDecay I) :
    Complex.SchwartzBergmanSpace I :=
  Complex.SchwartzBergmanSpace.mkOfDifferentiableOn F.eval
    (analyticRapidDecay_differentiableOn F) (analyticRapidDecay_bergmanDecay F)

private lemma toSchwartzBergmanFun_apply_of_mem (I : Set ℝ) (F : AnalyticRapidDecay I) {s : ℂ}
    (hs : s ∈ Complex.verticalStripSet I) :
    toSchwartzBergmanFun I F s = F ⟨s, hs⟩ :=
  (Complex.SchwartzBergmanSpace.mkOfDifferentiableOn_apply_of_mem
    (analyticRapidDecay_differentiableOn F) (analyticRapidDecay_bergmanDecay F) hs).trans
    (AnalyticRapidDecay.eval_of_mem F hs)

private lemma toSchwartzBergmanFun_apply_of_notMem (I : Set ℝ) (F : AnalyticRapidDecay I)
    {s : ℂ} (hs : s.re ∉ I) :
    toSchwartzBergmanFun I F s = 0 :=
  Complex.SchwartzBergmanSpace.mkOfDifferentiableOn_apply_of_notMem
    (analyticRapidDecay_differentiableOn F) (analyticRapidDecay_bergmanDecay F) hs

private def toSchwartzBergmanLM (I : Set ℝ) :
    AnalyticRapidDecay I →ₗ[ℂ] Complex.SchwartzBergmanSpace I where
  toFun := toSchwartzBergmanFun I
  map_add' F G := Complex.SchwartzBergmanSpace.ext_on_strip fun s hs ↦ by
    rw [Complex.SchwartzBergmanSpace.add_apply, toSchwartzBergmanFun_apply_of_mem I (F + G) hs,
      toSchwartzBergmanFun_apply_of_mem I F hs, toSchwartzBergmanFun_apply_of_mem I G hs,
      AnalyticRapidDecay.add_apply]
  map_smul' c F := Complex.SchwartzBergmanSpace.ext_on_strip fun s hs ↦ by
    rw [RingHom.id_apply, Complex.SchwartzBergmanSpace.smul_apply,
      toSchwartzBergmanFun_apply_of_mem I (c • F) hs,
      toSchwartzBergmanFun_apply_of_mem I F hs, AnalyticRapidDecay.smul_apply]

private def ofSchwartzBergmanLM (I : Set ℝ) :
    Complex.SchwartzBergmanSpace I →ₗ[ℂ] AnalyticRapidDecay I where
  toFun ϕ :=
    { toFun := fun s ↦ ϕ s.1
      holomorphic' := ϕ.differentiableOn.congr fun s hs ↦ by
        have hsI : s ∈ verticalStrip I := hs
        simp [hsI]
      rapidDecay' := fun a b hab k ↦ by
        by_cases hab_le : a ≤ b
        · let J : Complex.CompactSubinterval I := ⟨a, b, hab_le, hab⟩
          refine ⟨(2 : ℝ) ^ k *
              (Complex.SchwartzBergmanSpace.stripSupSeminorm I (J, 0) ϕ +
               Complex.SchwartzBergmanSpace.stripSupSeminorm I (J, k) ϕ), fun s hs ↦ ?_⟩
          have hsJ : s ∈ Complex.verticalStripSet (Set.Icc J.lower J.upper) := hs
          refine (one_add_abs_im_pow_mul_le_norm_pow k s (ϕ s)).trans ?_
          exact mul_le_mul_of_nonneg_left (add_le_add
            (Complex.SchwartzBergmanSpace.norm_pow_mul_le_stripSupSeminorm ϕ J 0 hsJ)
            (Complex.SchwartzBergmanSpace.norm_pow_mul_le_stripSupSeminorm ϕ J k hsJ))
            (by positivity)
        · exact ⟨0, fun s hs ↦ False.elim (hab_le (hs.1.trans hs.2))⟩ }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- General topological `ℂ`-linear isomorphism
`AnalyticRapidDecay I ≃L[ℂ] Complex.SchwartzBergmanSpace I` valid for every subset `I : Set ℝ`
(without openness or nonemptiness assumptions). -/
def analyticRapidDecayEquivSchwartzBergman (I : Set ℝ) :
    AnalyticRapidDecay I ≃L[ℂ] Complex.SchwartzBergmanSpace I :=
  ContinuousLinearEquiv.equivOfInverse
    { toLinearMap := toSchwartzBergmanLM I
      cont := by
        refine WithSeminorms.continuous_of_isBounded (AnalyticRapidDecay.withSeminorms I)
          (Complex.SchwartzBergmanSpace.withSeminorms_stripSupSeminorm I)
          (toSchwartzBergmanLM I) fun ⟨J, N⟩ ↦ ?_
        let idx : {p : (ℝ × ℝ) × ℕ // Set.Icc p.1.1 p.1.2 ⊆ I} :=
          ⟨((J.lower, J.upper), N), J.subset⟩
        let C : ℝ≥0 := ⟨(1 + max |J.lower| |J.upper|) ^ N, by positivity⟩
        refine ⟨{idx}, C, fun F ↦ ?_⟩
        simp only [Finset.sup_singleton, AnalyticRapidDecay.seminormFamily_apply]
        refine Complex.SchwartzBergmanSpace.stripSupSeminorm_le
          (toSchwartzBergmanLM I F) J N fun s hs ↦ ?_
        have hsI : s ∈ Complex.verticalStripSet I := J.subset hs
        change ‖s ^ N * toSchwartzBergmanFun I F s‖ ≤
          (1 + max |J.lower| |J.upper|) ^ N *
            AnalyticRapidDecay.seminorm J.lower J.upper J.subset N F
        rw [toSchwartzBergmanFun_apply_of_mem I F hsI]
        exact (norm_pow_mul_le_one_add_abs_im_pow hs N (F ⟨s, hsI⟩)).trans
          (mul_le_mul_of_nonneg_left
            (AnalyticRapidDecay.le_seminorm J.lower J.upper J.subset N F hs) (by positivity)) }
    { toLinearMap := ofSchwartzBergmanLM I
      cont := by
        refine WithSeminorms.continuous_of_isBounded
          (Complex.SchwartzBergmanSpace.withSeminorms_stripSupSeminorm I)
          (AnalyticRapidDecay.withSeminorms I)
          (ofSchwartzBergmanLM I) fun ⟨⟨⟨a, b⟩, k⟩, hab⟩ ↦ ?_
        classical
        by_cases hab_le : a ≤ b
        · let J : Complex.CompactSubinterval I := ⟨a, b, hab_le, hab⟩
          let s : Finset (Complex.CompactSubinterval I × ℕ) := {(J, (0 : ℕ)), (J, k)}
          let C : ℝ≥0 := ⟨(2 : ℝ) ^ (k + 1), by positivity⟩
          refine ⟨s, C, fun ϕ ↦ ?_⟩
          simp only [AnalyticRapidDecay.seminormFamily_apply]
          refine AnalyticRapidDecay.seminorm_le_bound a b hab k (ofSchwartzBergmanLM I ϕ)
            (mul_nonneg C.coe_nonneg (apply_nonneg _ ϕ)) fun z hz ↦ ?_
          have hzJ : z ∈ Complex.verticalStripSet (Set.Icc J.lower J.upper) := hz
          have h0 : Complex.SchwartzBergmanSpace.stripSupSeminorm I (J, 0) ϕ ≤
              (s.sup (Complex.SchwartzBergmanSpace.stripSupSeminorm I)) ϕ :=
            Seminorm.le_def.mp (Finset.le_sup (by simp [s])) ϕ
          have hk : Complex.SchwartzBergmanSpace.stripSupSeminorm I (J, k) ϕ ≤
              (s.sup (Complex.SchwartzBergmanSpace.stripSupSeminorm I)) ϕ :=
            Seminorm.le_def.mp (Finset.le_sup (by simp [s])) ϕ
          change (1 + |z.im|) ^ k * ‖ϕ z‖ ≤ _
          calc (1 + |z.im|) ^ k * ‖ϕ z‖
              ≤ (2 : ℝ) ^ k * (‖z ^ 0 * ϕ z‖ + ‖z ^ k * ϕ z‖) :=
                one_add_abs_im_pow_mul_le_norm_pow k z (ϕ z)
            _ ≤ (2 : ℝ) ^ k *
                  (Complex.SchwartzBergmanSpace.stripSupSeminorm I (J, 0) ϕ +
                   Complex.SchwartzBergmanSpace.stripSupSeminorm I (J, k) ϕ) :=
                mul_le_mul_of_nonneg_left (add_le_add
                  (Complex.SchwartzBergmanSpace.norm_pow_mul_le_stripSupSeminorm ϕ J 0 hzJ)
                  (Complex.SchwartzBergmanSpace.norm_pow_mul_le_stripSupSeminorm ϕ J k hzJ))
                  (by positivity)
            _ ≤ (2 : ℝ) ^ k *
                  ((s.sup (Complex.SchwartzBergmanSpace.stripSupSeminorm I)) ϕ +
                   (s.sup (Complex.SchwartzBergmanSpace.stripSupSeminorm I)) ϕ) :=
                mul_le_mul_of_nonneg_left (add_le_add h0 hk) (by positivity)
            _ = (C : ℝ) * (s.sup (Complex.SchwartzBergmanSpace.stripSupSeminorm I)) ϕ := by
                change _ = (2 : ℝ) ^ (k + 1) *
                  (s.sup (Complex.SchwartzBergmanSpace.stripSupSeminorm I)) ϕ
                rw [pow_succ]
                ring
        · refine ⟨∅, 0, fun ϕ ↦ ?_⟩
          change AnalyticRapidDecay.seminorm a b hab k (ofSchwartzBergmanLM I ϕ) ≤
            ((0 : ℝ≥0) • ((∅ : Finset (Complex.CompactSubinterval I × ℕ)).sup
              (Complex.SchwartzBergmanSpace.stripSupSeminorm I))) ϕ
          rw [zero_smul, zero_apply]
          exact AnalyticRapidDecay.seminorm_le_bound a b hab k (ofSchwartzBergmanLM I ϕ) le_rfl
            fun _ hs ↦ False.elim (hab_le (hs.1.trans hs.2)) }
    (fun F ↦ by
      ext ⟨s, hs⟩
      change toSchwartzBergmanFun I F s = F ⟨s, hs⟩
      exact toSchwartzBergmanFun_apply_of_mem I F hs)
    (fun ϕ ↦ by
      refine Complex.SchwartzBergmanSpace.ext_on_strip fun s hs ↦ ?_
      change toSchwartzBergmanFun I (ofSchwartzBergmanLM I ϕ) s = ϕ s
      rw [toSchwartzBergmanFun_apply_of_mem I _ hs]
      rfl)

@[simp]
theorem analyticRapidDecayEquivSchwartzBergman_apply_of_mem (I : Set ℝ)
    (F : AnalyticRapidDecay I) {s : ℂ} (hs : s ∈ verticalStrip I) :
    analyticRapidDecayEquivSchwartzBergman I F s = F ⟨s, hs⟩ := by
  change toSchwartzBergmanFun I F s = F ⟨s, hs⟩
  exact toSchwartzBergmanFun_apply_of_mem I F hs

@[simp]
theorem analyticRapidDecayEquivSchwartzBergman_apply_of_notMem (I : Set ℝ)
    (F : AnalyticRapidDecay I) {s : ℂ} (hs : s.re ∉ I) :
    analyticRapidDecayEquivSchwartzBergman I F s = 0 := by
  change toSchwartzBergmanFun I F s = 0
  exact toSchwartzBergmanFun_apply_of_notMem I F hs

@[simp]
theorem analyticRapidDecayEquivSchwartzBergman_symm_apply (I : Set ℝ)
    (ϕ : Complex.SchwartzBergmanSpace I) (s : verticalStrip I) :
    (analyticRapidDecayEquivSchwartzBergman I).symm ϕ s = ϕ s.1 := by
  rfl

/-- Exact pointwise identification of `analyticRapidDecayEquivSchwartzBergman I F` with `F.eval`
on all of `ℂ`. -/
theorem analyticRapidDecayEquivSchwartzBergman_eval (I : Set ℝ)
    (F : AnalyticRapidDecay I) (s : ℂ) :
    analyticRapidDecayEquivSchwartzBergman I F s = F.eval s := by
  by_cases hs : s.re ∈ I
  · have hsI : s ∈ verticalStrip I := hs
    rw [analyticRapidDecayEquivSchwartzBergman_apply_of_mem I F hsI,
      AnalyticRapidDecay.eval_of_mem F hsI]
  · have hsI : s ∉ verticalStrip I := hs
    rw [analyticRapidDecayEquivSchwartzBergman_apply_of_notMem I F hs,
      AnalyticRapidDecay.eval_of_not_mem F hsI]

/-- Quantitative upper bound for `Complex.SchwartzBergmanSpace.stripSupSeminorm` in terms of
`AnalyticRapidDecay.seminorm` along `analyticRapidDecayEquivSchwartzBergman`. -/
theorem stripSupSeminorm_analyticRapidDecayEquivSchwartzBergman_le (I : Set ℝ)
    (J : Complex.CompactSubinterval I) (N : ℕ) (F : AnalyticRapidDecay I) :
    Complex.SchwartzBergmanSpace.stripSupSeminorm I (J, N)
        (analyticRapidDecayEquivSchwartzBergman I F) ≤
      (1 + max |J.lower| |J.upper|) ^ N *
        AnalyticRapidDecay.seminorm J.lower J.upper J.subset N F := by
  refine Complex.SchwartzBergmanSpace.stripSupSeminorm_le _ J N fun s hs ↦ ?_
  have hsI : s ∈ verticalStrip I := J.subset hs
  rw [analyticRapidDecayEquivSchwartzBergman_apply_of_mem I F hsI]
  exact (norm_pow_mul_le_one_add_abs_im_pow hs N (F ⟨s, hsI⟩)).trans
    (mul_le_mul_of_nonneg_left (AnalyticRapidDecay.le_seminorm J.lower J.upper J.subset N F hs)
      (by positivity))

/-- Quantitative upper bound for `AnalyticRapidDecay.seminorm` in terms of
`Complex.SchwartzBergmanSpace.stripSupSeminorm` along
`(analyticRapidDecayEquivSchwartzBergman I).symm`. -/
theorem analyticRapidDecay_seminorm_symm_le (I : Set ℝ) (J : Complex.CompactSubinterval I)
    (k : ℕ) (ϕ : Complex.SchwartzBergmanSpace I) :
    AnalyticRapidDecay.seminorm J.lower J.upper J.subset k
        ((analyticRapidDecayEquivSchwartzBergman I).symm ϕ) ≤
      (2 : ℝ) ^ k *
        (Complex.SchwartzBergmanSpace.stripSupSeminorm I (J, 0) ϕ +
         Complex.SchwartzBergmanSpace.stripSupSeminorm I (J, k) ϕ) := by
  refine AnalyticRapidDecay.seminorm_le_bound J.lower J.upper J.subset k _ (by positivity)
    fun s hs ↦ ?_
  have hsJ : s ∈ Complex.verticalStripSet (Set.Icc J.lower J.upper) := hs
  rw [analyticRapidDecayEquivSchwartzBergman_symm_apply]
  refine (one_add_abs_im_pow_mul_le_norm_pow k s (ϕ s)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add
    (Complex.SchwartzBergmanSpace.norm_pow_mul_le_stripSupSeminorm ϕ J 0 hsJ)
    (Complex.SchwartzBergmanSpace.norm_pow_mul_le_stripSupSeminorm ϕ J k hsJ)) (by positivity)

/-- The compact-subinterval indexed seminorm subfamily
`(J, k) ↦ AnalyticRapidDecay.seminorm J.lower J.upper J.subset k` generates the topology of
`AnalyticRapidDecay I` for every subset `I : Set ℝ` (including `I = ∅` and non-open `I`). -/
theorem analyticRapidDecay_withSeminorms_compactSubinterval (I : Set ℝ) :
    WithSeminorms (fun p : Complex.CompactSubinterval I × ℕ ↦
      AnalyticRapidDecay.seminorm p.1.lower p.1.upper p.1.subset p.2) := by
  refine (AnalyticRapidDecay.withSeminorms I).congr ?_ ?_
  · rintro ⟨J, k⟩
    exact ⟨{⟨((J.lower, J.upper), k), J.subset⟩}, 1, by simp⟩
  · rintro ⟨⟨⟨a, b⟩, k⟩, hab⟩
    by_cases hab_le : a ≤ b
    · exact ⟨{(⟨a, b, hab_le, hab⟩, k)}, 1, by simp⟩
    · refine ⟨∅, 0, fun F ↦ ?_⟩
      change AnalyticRapidDecay.seminorm a b hab k F ≤
        ((0 : ℝ≥0) • ((∅ : Finset (Complex.CompactSubinterval I × ℕ)).sup
          (fun p ↦ AnalyticRapidDecay.seminorm p.1.lower p.1.upper p.1.subset p.2))) F
      rw [zero_smul, zero_apply]
      exact AnalyticRapidDecay.seminorm_le_bound a b hab k F le_rfl
        fun _ hs ↦ False.elim (hab_le (hs.1.trans hs.2))

/-- The topology of `AnalyticRapidDecay I` agrees with the pullback of the
`Complex.SchwartzBergmanSpace.stripSupSeminorm I` topology along
`analyticRapidDecayEquivSchwartzBergman I` for every `I : Set ℝ`. -/
theorem analyticRapidDecay_withSeminorms_stripSupSeminorm (I : Set ℝ) :
    WithSeminorms ((Complex.SchwartzBergmanSpace.stripSupSeminorm I).comp
      (analyticRapidDecayEquivSchwartzBergman I).toLinearMap) := by
  have hw := (analyticRapidDecayEquivSchwartzBergman I).toLinearMap.withSeminorms_induced
    (Complex.SchwartzBergmanSpace.withSeminorms_stripSupSeminorm I)
  have he : (inferInstance : TopologicalSpace (AnalyticRapidDecay I)) =
      TopologicalSpace.induced (analyticRapidDecayEquivSchwartzBergman I).toLinearMap
        inferInstance :=
    (analyticRapidDecayEquivSchwartzBergman I).toHomeomorph.isInducing.eq_induced
  exact ⟨he.trans (WithSeminorms.withSeminorms_eq (t := _) hw)⟩

/-! ### Concrete positive and negative sanity witnesses -/

/-- Under `expDecaySchwartzEquivStripSchwartzFun`, the log-Gaussian in `ExpDecaySchwartz I` maps
to `SchwartzBruhat.gaussianStripFun ModulatedGroup.nnrealUnits I`. -/
theorem expDecaySchwartzEquivStripSchwartzFun_logGaussian (I : Set ℝ) :
    expDecaySchwartzEquivStripSchwartzFun I (logGaussian I) =
      _root_.SchwartzBruhat.gaussianStripFun
        PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits I := by
  refine DFunLike.ext _ _ fun t ↦ ?_
  rw [expDecaySchwartzEquivStripSchwartzFun_apply, logGaussian_apply,
    _root_.SchwartzBruhat.gaussianStripFun_apply,
    PaperLib.LocallyConvex.ModulatedGroup.nnrealUnits_logNorm]

/-- Under `(analyticRapidDecayEquivSchwartzBergman I).symm`, the Schwartz–Bergman Gaussian
evaluates to `exp (s ^ 2)` on the vertical strip `verticalStrip I`. -/
theorem analyticRapidDecayEquivSchwartzBergman_symm_gaussian (I : Set ℝ) (s : verticalStrip I) :
    (analyticRapidDecayEquivSchwartzBergman I).symm (Complex.SchwartzBergmanSpace.gaussian I) s =
      Complex.exp (s.1 ^ 2) := by
  have hs : s.1 ∈ Complex.verticalStripSet I := s.2
  simp [hs]

/-- Negative sharpness witness: whenever `I` is nonempty, the constant function `1` on `ℝ≥0ˣ`
cannot belong to `ExpDecaySchwartz I`. -/
theorem not_exists_const_one_mem_expDecaySchwartz {I : Set ℝ} (hI : I.Nonempty) :
    ¬ ∃ f : ExpDecaySchwartz I, ∀ t : ℝ≥0ˣ, f t = 1 := by
  rintro ⟨f, hf⟩
  obtain ⟨a, ha⟩ := hI
  obtain ⟨C, hC⟩ := f.decay' a ha 1 0
  let u : ℝ := if 0 ≤ a then max 0 C + 1 else -(max 0 C + 1)
  have hu_norm : ‖u‖ = max 0 C + 1 := by
    dsimp [u]
    split_ifs
    · exact Real.norm_of_nonneg (by positivity)
    · rw [abs_neg]
      exact abs_of_nonneg (by positivity)
  have hau : 0 ≤ a * u := by
    dsimp [u]
    split_ifs with ha0
    · exact mul_nonneg ha0 (by positivity)
    · push Not at ha0
      exact mul_nonneg_of_nonpos_of_nonpos ha0.le (by linarith [le_max_left (0 : ℝ) C])
  have h1 : 1 ≤ Real.exp (a * u) := Real.one_le_exp hau
  have hval := hC u
  have heq : (fun v : ℝ ↦ (Real.exp (a * v) : ℂ) * f.toFun (expPosReal v)) =
      fun v : ℝ ↦ (Real.exp (a * v) : ℂ) := by
    ext v
    change (Real.exp (a * v) : ℂ) * f (expPosReal v) = _
    rw [hf, mul_one]
  rw [heq, iteratedDeriv_zero, pow_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)] at hval
  have hle : max 0 C + 1 ≤ C := by
    calc max 0 C + 1 = ‖u‖ * 1 := by rw [hu_norm, mul_one]
      _ ≤ ‖u‖ * Real.exp (a * u) := mul_le_mul_of_nonneg_left h1 (norm_nonneg u)
      _ ≤ C := hval
  linarith [le_max_right (0 : ℝ) C]

/-- Negative sharpness witness: whenever `I` is nonempty, the constant function `1` on
`verticalStrip I` cannot belong to `AnalyticRapidDecay I`. -/
theorem not_exists_const_one_mem_analyticRapidDecay {I : Set ℝ} (hI : I.Nonempty) :
    ¬ ∃ F : AnalyticRapidDecay I, ∀ s : verticalStrip I, F s = 1 := by
  rintro ⟨F, hF⟩
  refine Complex.SchwartzBergmanSpace.not_exists_bound_pow_mul_one hI ?_
  intro c d hcd hsub N
  let ϕ := analyticRapidDecayEquivSchwartzBergman I F
  obtain ⟨M, hM⟩ := ϕ.decay hcd hsub N
  refine ⟨M, fun s hs ↦ ?_⟩
  have hsI : s ∈ verticalStrip I := hsub hs
  have hϕs : ϕ s = 1 := by
    dsimp [ϕ]
    rw [analyticRapidDecayEquivSchwartzBergman_apply_of_mem I F hsI, hF ⟨s, hsI⟩]
  simpa [hϕs] using hM s hs

end HarmonicAnalysis.SchwartzBruhat
