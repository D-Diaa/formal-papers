/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_4_2P1.ExpSchwartzModulated

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Operators, Hardy–Sobolev Embeddings, and Positive Real Case for $S_E(G)$

This module develops continuous linear operators and analytic embeddings on the exponentially
decaying Bruhat–Schwartz space `ExpSchwartzModulated mod τ hτ`:

* Elementary pure-tensor embeddings `pureTensor` and `pureTensorCLM` from `ExpSchwartzReal`;
* Continuity of left group translations `translateLeftCLM`;
* Hardy–Sobolev weighted integrability `integrable_hardySobolevWeight_mul` and the $L^2$
  embedding `integrable_norm_sq_mul_hardySobolevWeight`
  ($S_E(G) \hookrightarrow W_{[-\alpha,\alpha]}^{s,2}(G)$);
* Compatibility with $\gamma^{\mathbb{Z}}$-periodization (`fiberFourierMode_periodizeFun`);
* The canonical topological linear isomorphism $S_E(\mathbb{R}_{>0}) \simeq_L S_E(\mathbb{R})$
  (`expSchwartzPosRealEquiv`).

## Main declarations

* `LocallyConvex.PeriodicSchauder.ExpSchwartzModulated.pureTensorStep`,
  `LocallyConvex.PeriodicSchauder.ExpSchwartzModulated.pureTensor`,
  `LocallyConvex.PeriodicSchauder.ExpSchwartzModulated.fiberFourierMode_pureTensor_eq`,
  `LocallyConvex.PeriodicSchauder.ExpSchwartzModulated.pureTensorCLM`: pure-tensor construction and
  continuous linear embedding from `ExpSchwartzReal`.
* `LocallyConvex.PeriodicSchauder.ExpSchwartzModulated.translate_step_bound`,
  `LocallyConvex.PeriodicSchauder.ExpSchwartzModulated.translateLeftCLM`: continuous left
  translation action on $S_E(G)$.
* `LocallyConvex.PeriodicSchauder.ExpSchwartzModulated.integrable_hardySobolevWeight_mul`,
  `LocallyConvex.PeriodicSchauder.ExpSchwartzModulated.integrable_norm_sq_mul_hardySobolevWeight`:
  Hardy–Sobolev $L^1$ and $L^2$ embeddings.
* `LocallyConvex.PeriodicSchauder.ExpSchwartzModulated.fiberFourierMode_periodizeFun`:
  intertwining of fiberwise $G^1$-Fourier modes with $\gamma^{\mathbb{Z}}$-periodization.
* `LocallyConvex.PeriodicSchauder.instBorelSpacePosReal`,
  `LocallyConvex.PeriodicSchauder.posRealRightInverse`,
  `LocallyConvex.PeriodicSchauder.expSchwartzPosRealEquiv`: canonical specialization to
  $G = \mathbb{R}_{>0}$.
-/

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

@[expose] public section

noncomputable section

namespace LocallyConvex.PeriodicSchauder

/-! ### Pure Tensors, Translations, Hardy–Sobolev $L^2$, and Periodization Compatibility -/

section ConstructorsAndEmbeddings

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

namespace ExpSchwartzModulated

variable {mod : G →ₜ* ℝ≥0ˣ} [IsModulation mod] {τ : ℝ≥0ˣ →ₜ* G}
  {hτ : Function.RightInverse τ mod}

/-- Elementary pure tensor in step space `{ω₀}`:
`x ↦ (ω₀ (splittingEquiv mod τ hτ x).1 : ℂ) * f (Real.log (normVal mod x))`. -/
def pureTensorStep (ω₀ : PontryaginDual (normOneSubgroup mod)) (f : ExpSchwartzReal) :
    ExpSchwartzModulatedStep mod τ hτ {ω₀} where
  toFun x := (ω₀ (splittingEquiv mod τ hτ x).1 : ℂ) * f (Real.log (normVal mod x))
  isStep := by
    classical
    have hcont : Continuous (fun x : G ↦
        (ω₀ (splittingEquiv mod τ hτ x).1 : ℂ) * f (Real.log (normVal mod x))) :=
      (continuous_subtype_val.comp
        (ω₀.continuous.comp (continuous_fst.comp (splittingEquiv mod τ hτ).continuous))).mul
        (f.smooth.continuous.comp
          (Real.continuousOn_log.comp_continuous (continuous_normVal mod) (normVal_ne_zero mod)))
    have hmode : ∀ ω : PontryaginDual (normOneSubgroup mod),
        fiberFourierMode mod τ
          (fun x ↦ (ω₀ (splittingEquiv mod τ hτ x).1 : ℂ) * f (Real.log (normVal mod x))) ω =
          if ω = ω₀ then (f : ℝ → ℂ) else 0 := fun ω ↦ funext fun u ↦ by
      rw [fiberFourierMode_pureTensor]; split_ifs <;> rfl
    refine ⟨hcont, fun ω hω u ↦ ?_, fun ω _ ↦ ?_, fun d N k ↦ ?_⟩
    · have hne : ω ≠ ω₀ := fun h ↦
        hω (by rw [h]; exact subset_fgSubgroup (Finset.mem_singleton_self ω₀))
      rw [hmode ω]; simp only [hne, ↓reduceIte]; rfl
    · rw [hmode ω]; split_ifs
      · exact f.smooth
      · exact contDiff_const
    · obtain ⟨C, hC⟩ := f.expDecay N k
      refine ⟨(1 + (wordLen {ω₀} ω₀ : ℝ)) ^ d * max C 0, fun ω _ u ↦ ?_⟩
      rw [hmode ω]; split_ifs with h
      · have hw : (0 : ℝ) ≤ (1 + (wordLen {ω₀} ω₀ : ℝ)) ^ d := by positivity
        rw [h, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hC u).trans (le_max_left C 0)) hw
      · rw [iteratedDeriv_const_zero, norm_zero, mul_zero]
        exact mul_nonneg (by positivity) (le_max_right C 0)

/-- Elementary pure tensor in `ExpSchwartzModulated mod τ hτ`. -/
def pureTensor (ω₀ : PontryaginDual (normOneSubgroup mod)) (f : ExpSchwartzReal) :
    ExpSchwartzModulated mod τ hτ := ofStep {ω₀} (pureTensorStep ω₀ f)

@[simp] theorem pureTensor_apply (ω₀ : PontryaginDual (normOneSubgroup mod))
    (f : ExpSchwartzReal) (x : G) :
    pureTensor (mod := mod) (τ := τ) (hτ := hτ) ω₀ f x =
      (ω₀ (splittingEquiv mod τ hτ x).1 : ℂ) * f (Real.log (normVal mod x)) := rfl

/-- Exact fiberwise Fourier mode of `pureTensor ω₀ f`. -/
theorem fiberFourierMode_pureTensor_eq (ω₀ ω : PontryaginDual (normOneSubgroup mod))
    [Decidable (ω = ω₀)] (f : ExpSchwartzReal) (u : ℝ) :
    fiberFourierMode mod τ (pureTensor (mod := mod) (τ := τ) (hτ := hτ) ω₀ f) ω u =
      if ω = ω₀ then f u else 0 := fiberFourierMode_pureTensor mod τ hτ ω₀ ω f u

/-- Continuous linear map `f ↦ pureTensor ω₀ f` from `ExpSchwartzReal` to
`ExpSchwartzModulated mod τ hτ`. -/
def pureTensorCLM (ω₀ : PontryaginDual (normOneSubgroup mod)) :
    ExpSchwartzReal →L[ℂ] ExpSchwartzModulated mod τ hτ :=
  let stepLM : ExpSchwartzReal →ₗ[ℂ] ExpSchwartzModulatedStep mod τ hτ {ω₀} :=
    { toFun := pureTensorStep ω₀
      map_add' := fun f g ↦ ExpSchwartzModulatedStep.ext_of_forall fun x ↦ by
        change (ω₀ (splittingEquiv mod τ hτ x).1 : ℂ) *
            (f (Real.log (normVal mod x)) + g (Real.log (normVal mod x))) =
          (ω₀ (splittingEquiv mod τ hτ x).1 : ℂ) * f (Real.log (normVal mod x)) +
            (ω₀ (splittingEquiv mod τ hτ x).1 : ℂ) * g (Real.log (normVal mod x))
        ring
      map_smul' := fun c f ↦ ExpSchwartzModulatedStep.ext_of_forall fun x ↦ by
        change (ω₀ (splittingEquiv mod τ hτ x).1 : ℂ) * (c * f (Real.log (normVal mod x))) =
          c * ((ω₀ (splittingEquiv mod τ hτ x).1 : ℂ) * f (Real.log (normVal mod x)))
        ring }
  let stepCLM : ExpSchwartzReal →L[ℂ] ExpSchwartzModulatedStep mod τ hτ {ω₀} :=
    { __ := stepLM
      cont := withSeminorms_expSeminorm.continuous_of_isBounded
        (ExpSchwartzModulatedStep.withSeminorms_expModStepSeminorm
          (mod := mod) (τ := τ) (hτ := hτ) (S := {ω₀})) stepLM
        fun ⟨d, N, k⟩ ↦
        ⟨{(N, k)}, ⟨(1 + (wordLen {ω₀} ω₀ : ℝ)) ^ d, by positivity⟩, fun f ↦ by
          classical
          simp only [Seminorm.comp_apply, Finset.sup_singleton]
          change expModStepSeminorm mod τ hτ {ω₀} d N k (pureTensorStep ω₀ f) ≤
            (1 + (wordLen {ω₀} ω₀ : ℝ)) ^ d * expSeminorm N k f
          rw [expModStepSeminorm_apply]; refine ciSup_le fun ⟨ω, u⟩ ↦ ?_
          have hmode : fiberFourierMode mod τ (pureTensorStep ω₀ f) (ω : _) =
              if (ω : _) = ω₀ then (f : ℝ → ℂ) else 0 :=
            funext fun t ↦ by
              change fiberFourierMode mod τ (fun x ↦ (ω₀ (splittingEquiv mod τ hτ x).1 : ℂ) *
                f (Real.log (normVal mod x))) (ω : _) t = _
              rw [fiberFourierMode_pureTensor]; split_ifs <;> rfl
          rw [hmode]; split_ifs with h
          · rw [h, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (exp_mul_norm_iteratedDeriv_le_expSeminorm f N k u) (by positivity)
          · rw [iteratedDeriv_const_zero, norm_zero, mul_zero]
            exact mul_nonneg (by positivity) (apply_nonneg _ _)⟩ }
  (ofStepCLM {ω₀}).comp stepCLM

@[simp] theorem pureTensorCLM_apply (ω₀ : PontryaginDual (normOneSubgroup mod))
    (f : ExpSchwartzReal) (x : G) :
    pureTensorCLM (mod := mod) (τ := τ) (hτ := hτ) ω₀ f x =
      (ω₀ (splittingEquiv mod τ hτ x).1 : ℂ) * f (Real.log (normVal mod x)) := rfl

/-- Step-seminorm translation estimate for left multiplication by `a : G`. -/
theorem translate_step_bound (hτ : Function.RightInverse τ mod) (a : G)
    {S : Finset (PontryaginDual (normOneSubgroup mod))} (φ : G → ℂ) (d N k : ℕ)
    (ω : PontryaginDual (normOneSubgroup mod)) (u : ℝ) :
    (1 + (wordLen S ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
        ‖iteratedDeriv k (fiberFourierMode mod τ (fun x ↦ φ (a * x)) ω) u‖ ≤
      Real.exp ((N : ℝ) * |Real.log (normVal mod a)|) *
        ((1 + (wordLen S ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u + Real.log (normVal mod a)|) *
          ‖iteratedDeriv k (fiberFourierMode mod τ φ ω) (u + Real.log (normVal mod a))‖) := by
  let v : ℝ := Real.log (normVal mod a)
  have heq : fiberFourierMode mod τ (fun x ↦ φ (a * x)) ω =
      (ω (splittingEquiv mod τ hτ a).1 : ℂ) • fun t : ℝ ↦ fiberFourierMode mod τ φ ω (t + v) :=
    funext fun t ↦ by rw [fiberFourierMode_mul_left mod τ hτ φ a ω t, add_comm v t]; rfl
  rw [heq, iteratedDeriv_const_smul_field, iteratedDeriv_comp_add_const, norm_smul,
    Circle.norm_coe, one_mul]
  have habs : |u| ≤ |u + v| + |v| := by simpa [abs_neg] using abs_add_le (u + v) (-v)
  have hexp : Real.exp ((N : ℝ) * |u|) ≤
      Real.exp ((N : ℝ) * |v|) * Real.exp ((N : ℝ) * |u + v|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  calc (1 + (wordLen S ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u|) *
          ‖iteratedDeriv k (fiberFourierMode mod τ φ ω) (u + v)‖
      ≤ (1 + (wordLen S ω : ℝ)) ^ d * (Real.exp ((N : ℝ) * |v|) * Real.exp ((N : ℝ) * |u + v|)) *
          ‖iteratedDeriv k (fiberFourierMode mod τ φ ω) (u + v)‖ := by gcongr
    _ = Real.exp ((N : ℝ) * |v|) * ((1 + (wordLen S ω : ℝ)) ^ d * Real.exp ((N : ℝ) * |u + v|) *
          ‖iteratedDeriv k (fiberFourierMode mod τ φ ω) (u + v)‖) := by ring

/-- Left translation `φ ↦ (x ↦ φ (a * x))` as a continuous linear operator on
`ExpSchwartzModulated mod τ hτ`. -/
def translateLeftCLM (a : G) :
    ExpSchwartzModulated mod τ hτ →L[ℂ] ExpSchwartzModulated mod τ hτ :=
  let v : ℝ := Real.log (normVal mod a)
  let stepMap (S : Finset (PontryaginDual (normOneSubgroup mod))) :
      ExpSchwartzModulatedStep mod τ hτ S →L[ℂ] ExpSchwartzModulatedStep mod τ hτ S :=
    let g : ExpSchwartzModulatedStep mod τ hτ S →ₗ[ℂ] ExpSchwartzModulatedStep mod τ hτ S :=
      { toFun := fun φ ↦
          ⟨fun x ↦ φ (a * x), φ.continuous.comp (continuous_const.mul continuous_id),
            fun ω hω u ↦ by rw [fiberFourierMode_mul_left mod τ hτ, φ.isStep.2.1 ω hω, mul_zero],
            fun ω hω ↦ by
              rw [show fiberFourierMode mod τ (fun x ↦ φ (a * x)) ω =
                  fun u ↦ (ω (splittingEquiv mod τ hτ a).1 : ℂ) *
                    fiberFourierMode mod τ φ ω (v + u) from
                funext fun u ↦ fiberFourierMode_mul_left mod τ hτ φ a ω u]
              exact contDiff_const.mul
                ((φ.isStep.2.2.1 ω hω).comp (contDiff_const.add contDiff_id)),
            fun d N k ↦ let ⟨C, hC⟩ := φ.isStep.2.2.2 d N k
              ⟨Real.exp ((N : ℝ) * |v|) * max C 0, fun ω hω u ↦
                (translate_step_bound hτ a φ d N k ω u).trans <|
                  mul_le_mul_of_nonneg_left ((hC ω hω (u + v)).trans (le_max_left C 0))
                    (Real.exp_nonneg _)⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ ExpSchwartzModulatedStep.ext_of_forall fun _ ↦ rfl }
    { __ := g
      cont :=
        (ExpSchwartzModulatedStep.withSeminorms_expModStepSeminorm (mod := mod) (τ := τ)
          (hτ := hτ) (S := S)).continuous_of_isBounded
          (ExpSchwartzModulatedStep.withSeminorms_expModStepSeminorm (mod := mod) (τ := τ)
            (hτ := hτ) (S := S)) g fun ⟨d, N, k⟩ ↦
          ⟨{(d, N, k)}, ⟨Real.exp ((N : ℝ) * |v|), Real.exp_nonneg _⟩, fun φ ↦ by
            simp only [Seminorm.comp_apply, Finset.sup_singleton]
            change expModStepSeminorm mod τ hτ S d N k (g φ) ≤
              Real.exp ((N : ℝ) * |v|) * expModStepSeminorm mod τ hτ S d N k φ
            rw [expModStepSeminorm_apply]; refine ciSup_le fun ⟨ω, u⟩ ↦
              (translate_step_bound hτ a φ d N k ω u).trans <| mul_le_mul_of_nonneg_left
                (weight_mul_norm_iteratedDeriv_le_expModStepSeminorm φ d N k ω (u + v))
                (Real.exp_nonneg _)⟩ }
  let f : ExpSchwartzModulated mod τ hτ →ₗ[ℂ] ExpSchwartzModulated mod τ hτ :=
    { toFun := fun φ ↦ ⟨fun x ↦ φ (a * x), let ⟨S, hS⟩ := φ.isExpSchwartz
        ⟨S, (stepMap S ⟨φ.toFun, hS⟩).isStep⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ ext_of_forall fun _ ↦ rfl }
  { __ := f
    cont := (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun S : Finset (PontryaginDual (normOneSubgroup mod)) ↦ (ofStep S).restrictScalars ℝ) f).mpr
      fun S ↦ ((ofStepCLM S).comp (stepMap S)).continuous }

@[simp] theorem translateLeftCLM_apply (a : G) (φ : ExpSchwartzModulated mod τ hτ) (x : G) :
    translateLeftCLM a φ x = φ (a * x) := rfl

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [IsModulation mod] in
private theorem hardySobolevWeight_le_exp {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g : G,
      hardySobolevWeight mod α s g ≤ C * Real.exp ((M : ℝ) * |Real.log (normVal mod g)|) := by
  let Nα : ℕ := Nat.ceil (2 * α); let Ns : ℕ := Nat.ceil (max s 0)
  refine ⟨Nα + Ns, 2 ^ Ns, by positivity, fun g ↦ ?_⟩
  let u : ℝ := Real.log (normVal mod g); have hpos : 0 < normVal mod g := normVal_pos mod g
  have hmax : max (normVal mod g ^ (-2 * α)) (normVal mod g ^ (2 * α)) ≤
      Real.exp ((Nα : ℝ) * |u|) := by
    rw [Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos hpos, mul_comm u (-2 * α), mul_comm u]
    refine max_le (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
    · calc (-2 * α) * u ≤ |(-2 * α) * u| := le_abs_self _
        _ = (2 * α) * |u| := by
            rw [abs_mul, show (-2 * α) = -(2 * α) by ring, abs_neg, abs_of_nonneg (by linarith)]
        _ ≤ (Nα : ℝ) * |u| := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (abs_nonneg _)
    · calc (2 * α) * u ≤ (2 * α) * |u| := mul_le_mul_of_nonneg_left (le_abs_self u) (by linarith)
        _ ≤ (Nα : ℝ) * |u| := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (abs_nonneg _)
  have hsob : (1 + u ^ 2) ^ (s / 2) ≤ (2 : ℝ) ^ Ns * Real.exp ((Ns : ℝ) * |u|) := by
    have hpow1 : (1 + u ^ 2) ^ (s / 2) ≤ (1 + u ^ 2) ^ (Ns : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg u]) ?_
      have h1 : s / 2 ≤ max s 0 := by
        rcases le_or_gt s 0 with hs | hs
        · exact le_trans (by linarith) (le_max_right s 0)
        · exact le_trans (by linarith) (le_max_left s 0)
      exact h1.trans (Nat.le_ceil _)
    have h1u : 1 + u ^ 2 ≤ 2 * Real.exp |u| := by
      have hexp := Real.sum_le_exp_of_nonneg (abs_nonneg u) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one, zero_add, Nat.mul_one] at hexp
      have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
      rw [hsq] at hexp; norm_num at hexp; linarith [abs_nonneg u]
    calc (1 + u ^ 2) ^ (s / 2) ≤ (1 + u ^ 2) ^ (Ns : ℝ) := hpow1
      _ = (1 + u ^ 2) ^ Ns := Real.rpow_natCast _ Ns
      _ ≤ (2 * Real.exp |u|) ^ Ns := pow_le_pow_left₀ (by positivity) h1u Ns
      _ = (2 : ℝ) ^ Ns * Real.exp ((Ns : ℝ) * |u|) := by rw [mul_pow, ← Real.exp_nat_mul]
  rw [hardySobolevWeight_def]
  calc max (normVal mod g ^ (-2 * α)) (normVal mod g ^ (2 * α)) * (1 + u ^ 2) ^ (s / 2)
      ≤ Real.exp ((Nα : ℝ) * |u|) * ((2 : ℝ) ^ Ns * Real.exp ((Ns : ℝ) * |u|)) :=
        mul_le_mul hmax hsob (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)
    _ = (2 : ℝ) ^ Ns * Real.exp (((Nα + Ns : ℕ) : ℝ) * |u|) := by
        push_cast; rw [add_mul, Real.exp_add]; ring

/-- **Hardy–Sobolev weighted integrability**: for every `α ≥ 0`, `s : ℝ`, and
`φ : ExpSchwartzModulated mod τ hτ`, `g ↦ (hardySobolevWeight mod α s g : ℂ) * φ g` is integrable
against `modulatedHaarMeasure mod τ hτ μ₁`. -/
theorem integrable_hardySobolevWeight_mul (φ : ExpSchwartzModulated mod τ hτ)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure] {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    Integrable (fun g ↦ ((hardySobolevWeight mod α s g : ℝ) : ℂ) * φ g)
      (modulatedHaarMeasure mod τ hτ μ₁) := by
  have hcont : Continuous (fun g ↦ ((hardySobolevWeight mod α s g : ℝ) : ℂ) * φ g) :=
    (Complex.continuous_ofReal.comp (continuous_hardySobolevWeight mod α s)).mul φ.continuous
  have hdec : HasExpDecay mod (fun g ↦ ((hardySobolevWeight mod α s g : ℝ) : ℂ) * φ g) := by
    obtain ⟨M, Cw, hCw, hW⟩ := hardySobolevWeight_le_exp (mod := mod) hα s
    intro N; obtain ⟨Cφ, hCφ⟩ := φ.hasExpDecay (N + M)
    refine ⟨Cw * max Cφ 0, fun g ↦ ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hardySobolevWeight_pos mod α s g)]
    calc Real.exp ((N : ℝ) * |Real.log (normVal mod g)|) * (hardySobolevWeight mod α s g * ‖φ g‖)
        ≤ Real.exp ((N : ℝ) * |Real.log (normVal mod g)|) *
            ((Cw * Real.exp ((M : ℝ) * |Real.log (normVal mod g)|)) * ‖φ g‖) := by
          gcongr; exact hW g
      _ = Cw * (Real.exp (((N + M : ℕ) : ℝ) * |Real.log (normVal mod g)|) * ‖φ g‖) := by
          push_cast; rw [add_mul, Real.exp_add]; ring
      _ ≤ Cw * max Cφ 0 :=
          mul_le_mul_of_nonneg_left ((hCφ g).trans (le_max_left Cφ 0)) hCw
  exact hdec.integrable τ hτ μ₁ hcont

/-- **Hardy–Sobolev $L^2$ embedding** ($S_E(G) \hookrightarrow W_{[-\alpha,\alpha]}^{s,2}(G)$):
for every `α ≥ 0`, `s : ℝ`, and `φ : ExpSchwartzModulated mod τ hτ`, the weighted $L^2$ density
`g ↦ ‖φ g‖ ^ 2 * hardySobolevWeight mod α s g` is integrable against
`modulatedHaarMeasure mod τ hτ μ₁`. -/
theorem integrable_norm_sq_mul_hardySobolevWeight (φ : ExpSchwartzModulated mod τ hτ)
    (μ₁ : Measure (normOneSubgroup mod)) [μ₁.IsHaarMeasure] {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    Integrable (fun g ↦ ‖φ g‖ ^ 2 * hardySobolevWeight mod α s g)
      (modulatedHaarMeasure mod τ hτ μ₁) := by
  have hcont : Continuous (fun g ↦ ((‖φ g‖ ^ 2 * hardySobolevWeight mod α s g : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((φ.continuous.norm.pow 2).mul (continuous_hardySobolevWeight mod α s))
  have hdec : HasExpDecay mod (fun g ↦ ((‖φ g‖ ^ 2 * hardySobolevWeight mod α s g : ℝ) : ℂ)) := by
    obtain ⟨M, Cw, hCw, hW⟩ := hardySobolevWeight_le_exp (mod := mod) hα s
    intro N; obtain ⟨C1, hC1⟩ := φ.hasExpDecay (N + M); obtain ⟨C0, hC0⟩ := φ.hasExpDecay 0
    refine ⟨Cw * max C0 0 * max C1 0, fun g ↦ ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (hardySobolevWeight_pos mod α s g).le)]
    have hφ0 : ‖φ g‖ ≤ max C0 0 := by
      simpa only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul] using
        (hC0 g).trans (le_max_left C0 0)
    calc Real.exp ((N : ℝ) * |Real.log (normVal mod g)|) *
            (‖φ g‖ ^ 2 * hardySobolevWeight mod α s g)
        ≤ Real.exp ((N : ℝ) * |Real.log (normVal mod g)|) *
            (‖φ g‖ ^ 2 * (Cw * Real.exp ((M : ℝ) * |Real.log (normVal mod g)|))) := by
          gcongr; exact hW g
      _ = Cw * ‖φ g‖ * (Real.exp (((N + M : ℕ) : ℝ) * |Real.log (normVal mod g)|) * ‖φ g‖) := by
          push_cast; rw [add_mul, Real.exp_add, sq]; ring
      _ ≤ Cw * max C0 0 * max C1 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hφ0 hCw) ((hC1 g).trans (le_max_left C1 0))
            (by positivity) (mul_nonneg hCw (le_max_right C0 0))
  exact (Complex.reCLM.integrable_comp (hdec.integrable τ hτ μ₁ hcont)).congr
    (Eventually.of_forall fun g ↦ Complex.ofReal_re (‖φ g‖ ^ 2 * hardySobolevWeight mod α s g))

/-- **Compatibility with `PeriodizationBase`**: the fiberwise `ω`-Fourier mode of the
$\gamma^{\mathbb{Z}}$-periodization `periodizeFun γ φ` is the twisted 1D periodization
`∑' k : ℤ, (ω (splittingEquiv γ).1 : ℂ) ^ k * mode φ ω (k * log |γ| + u)`. -/
theorem fiberFourierMode_periodizeFun (φ : ExpSchwartzModulated mod τ hτ)
    {γ : G} (hγ : 1 < normVal mod γ) (ω : PontryaginDual (normOneSubgroup mod)) (u : ℝ) :
    fiberFourierMode mod τ (periodizeFun γ φ) ω u =
      ∑' k : ℤ, ((ω (splittingEquiv mod τ hτ γ).1 : ℂ) ^ k) *
        fiberFourierMode mod τ φ ω ((k : ℝ) * Real.log (normVal mod γ) + u) := by
  rw [fiberFourierMode_def]
  let t : G := τ (posRealExpEquiv (Multiplicative.ofAdd u))
  have hterm : (fun g : normOneSubgroup mod ↦
      periodizeFun γ φ ((g : G) * t) * star (ω g : ℂ)) =
      fun g : normOneSubgroup mod ↦ ∑' k : ℤ, φ (γ ^ k * ((g : G) * t)) * star (ω g : ℂ) :=
    funext fun g ↦ by rw [periodizeFun_def]; exact tsum_mul_right.symm
  change ∫ g : normOneSubgroup mod, periodizeFun γ φ ((g : G) * t) * star (ω g : ℂ)
      ∂(TauCeti.haarProb (normOneSubgroup mod)) = _
  rw [hterm, MeasureTheory.integral_tsum]
  · refine tsum_congr fun k ↦ ?_
    change fiberFourierMode mod τ (fun x ↦ φ (γ ^ k * x)) ω u =
      (ω (splittingEquiv mod τ hτ γ).1 : ℂ) ^ k *
        fiberFourierMode mod τ φ ω ((k : ℝ) * Real.log (normVal mod γ) + u)
    rw [fiberFourierMode_mul_left mod τ hτ φ (γ ^ k) ω u]
    have hfst : (splittingEquiv mod τ hτ (γ ^ k)).1 = (splittingEquiv mod τ hτ γ).1 ^ k := by
      rw [map_zpow]; rfl
    have hpow : (ω ((splittingEquiv mod τ hτ γ).1 ^ k) : ℂ) =
        (ω (splittingEquiv mod τ hτ γ).1 : ℂ) ^ k := by
      rw [map_zpow]; exact Circle.coe_zpow _ k
    have hlog : Real.log (normVal mod (γ ^ k)) = (k : ℝ) * Real.log (normVal mod γ) := by
      rw [normVal_zpow, Real.log_zpow]
    rw [hfst, hpow, hlog]
  · intro k
    exact ((φ.continuous.comp
      (continuous_const.mul (continuous_subtype_val.mul continuous_const))).mul
      (continuous_star.comp (continuous_subtype_val.comp ω.continuous))).aestronglyMeasurable
  · obtain ⟨M, hM, hbd⟩ :=
      φ.hasExpDecay.exists_summable_bound_on_compact hγ (isCompact_singleton (x := t))
    have hM0 : ∀ k : ℤ, 0 ≤ M k := fun k ↦ (norm_nonneg _).trans (hbd k 1 t rfl)
    have hle : ∀ k : ℤ,
        ∫⁻ g : normOneSubgroup mod, ‖φ (γ ^ k * ((g : G) * t)) * star (ω g : ℂ)‖ₑ
          ∂(TauCeti.haarProb (normOneSubgroup mod)) ≤ ENNReal.ofReal (M k) := fun k ↦ by
      calc ∫⁻ g : normOneSubgroup mod, ‖φ (γ ^ k * ((g : G) * t)) * star (ω g : ℂ)‖ₑ
              ∂(TauCeti.haarProb (normOneSubgroup mod))
          ≤ ∫⁻ _ : normOneSubgroup mod, ENNReal.ofReal (M k)
              ∂(TauCeti.haarProb (normOneSubgroup mod)) := by
            refine lintegral_mono fun g ↦ ?_
            rw [← ofReal_norm, norm_mul, norm_star, Circle.norm_coe, mul_one]
            exact ENNReal.ofReal_le_ofReal (by simpa only [mul_assoc] using hbd k g t rfl)
        _ = ENNReal.ofReal (M k) := by simp
    exact ((tsum_le_tsum hle).trans_lt <| by
      rw [← ENNReal.ofReal_tsum_of_nonneg hM0 hM]; exact ENNReal.ofReal_lt_top).ne

end ExpSchwartzModulated

end ConstructorsAndEmbeddings

/-! ### Canonical identification $S_E(\mathbb{R}_{>0}) \simeq_L S_E(\mathbb{R})$ -/

section PosRealCase

/-- Canonical Borel measurable space instance on `ℝ≥0ˣ`. -/
scoped instance instBorelSpacePosReal : BorelSpace ℝ≥0ˣ := by
  refine ⟨?_⟩
  rw [Units.isEmbedding_val₀.eq_induced, borel_comap, ← BorelSpace.measurable_eq]; rfl

/-- Right-inverse proof for the identity section `id : ℝ≥0ˣ →ₜ* ℝ≥0ˣ`. -/
theorem posRealRightInverse :
    Function.RightInverse (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ) :=
  fun _ ↦ rfl

/-- **Special case $G = \mathbb{R}_{>0}$**:
`ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)`
is canonically topologically linearly isomorphic to `ExpSchwartzReal`. -/
def expSchwartzPosRealEquiv :
    ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
        posRealRightInverse ≃L[ℂ] ExpSchwartzReal := by
  have hmode_eq : ∀ (φ : ℝ≥0ˣ → ℂ) (u : ℝ),
      fiberFourierMode (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ) φ 1 u =
        φ (posRealExpEquiv (Multiplicative.ofAdd u)) := fun φ u ↦ by
    rw [fiberFourierMode_def]
    have hconst : (fun g : normOneSubgroup (ContinuousMonoidHom.id ℝ≥0ˣ) ↦
        φ ((g : ℝ≥0ˣ) * (ContinuousMonoidHom.id ℝ≥0ˣ) (posRealExpEquiv (Multiplicative.ofAdd u))) *
          star ((1 : PontryaginDual _) g : ℂ)) =
        fun _ ↦ φ (posRealExpEquiv (Multiplicative.ofAdd u)) := funext fun g ↦ by
      have hg : (g : ℝ≥0ˣ) = 1 := g.2; simp [hg]
    rw [hconst]; simp
  let toLM :
      ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
        posRealRightInverse →ₗ[ℂ] ExpSchwartzReal :=
    { toFun := fun φ ↦
        ⟨fun u ↦ φ (posRealExpEquiv (Multiplicative.ofAdd u)),
          by obtain ⟨S, hS⟩ := φ.isExpSchwartz
             simpa only [show fiberFourierMode (ContinuousMonoidHom.id ℝ≥0ˣ)
               (ContinuousMonoidHom.id ℝ≥0ˣ) φ 1 =
               fun u ↦ φ (posRealExpEquiv (Multiplicative.ofAdd u)) from funext (hmode_eq φ)] using
               hS.2.2.1 1 (Subgroup.one_mem _),
          fun N k ↦ by
            obtain ⟨S, hS⟩ := φ.isExpSchwartz; obtain ⟨C, hC⟩ := hS.2.2.2 0 N k
            refine ⟨C, fun u ↦ ?_⟩
            simpa only [pow_zero, one_mul, show fiberFourierMode (ContinuousMonoidHom.id ℝ≥0ˣ)
              (ContinuousMonoidHom.id ℝ≥0ˣ) φ 1 =
              fun u ↦ φ (posRealExpEquiv (Multiplicative.ofAdd u)) from funext (hmode_eq φ)]
              using hC 1 (Subgroup.one_mem _) u⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ ExpSchwartzReal.ext_of_forall fun _ ↦ rfl }
  let invCLM :
      ExpSchwartzReal →L[ℂ] ExpSchwartzModulated (ContinuousMonoidHom.id ℝ≥0ˣ)
        (ContinuousMonoidHom.id ℝ≥0ˣ) posRealRightInverse :=
    ExpSchwartzModulated.pureTensorCLM (mod := ContinuousMonoidHom.id ℝ≥0ˣ)
      (τ := ContinuousMonoidHom.id ℝ≥0ˣ) (hτ := posRealRightInverse) 1
  refine
    { toLinearEquiv :=
        { __ := toLM, invFun := invCLM
          left_inv := fun φ ↦ ExpSchwartzModulated.ext_of_forall fun t ↦ by
            change ((1 : Circle) : ℂ) *
              φ (posRealExpEquiv (Multiplicative.ofAdd
                (Real.log (normVal (ContinuousMonoidHom.id ℝ≥0ˣ) t)))) = φ t
            have ht : posRealExpEquiv (Multiplicative.ofAdd
                (Real.log (normVal (ContinuousMonoidHom.id ℝ≥0ˣ) t))) = t := by
              rw [normVal_def]; exact posRealExpEquiv.apply_symm_apply t
            rw [Circle.coe_one, one_mul, ht]
          right_inv := fun f ↦ ExpSchwartzReal.ext_of_forall fun u ↦ by
            change ((1 : Circle) : ℂ) * f (Real.log (normVal (ContinuousMonoidHom.id ℝ≥0ˣ)
              (posRealExpEquiv (Multiplicative.ofAdd u)))) = f u
            rw [Circle.coe_one, one_mul, normVal_def, ContinuousMonoidHom.coe_id, id_eq,
              coe_posRealExpEquiv_apply, toAdd_ofAdd, Real.log_exp] }
      continuous_toFun :=
        (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
          (fun S : Finset (PontryaginDual (normOneSubgroup (ContinuousMonoidHom.id ℝ≥0ˣ))) ↦
            (ExpSchwartzModulated.ofStep S).restrictScalars ℝ) toLM).mpr fun S ↦
          (ExpSchwartzModulatedStep.withSeminorms_expModStepSeminorm
            (mod := ContinuousMonoidHom.id ℝ≥0ˣ) (τ := ContinuousMonoidHom.id ℝ≥0ˣ)
            (hτ := posRealRightInverse) (S := S)).continuous_of_isBounded
            withSeminorms_expSeminorm (toLM.comp (ExpSchwartzModulated.ofStep S)) fun ⟨N, k⟩ ↦
            ⟨{(0, N, k)}, 1, fun φ ↦ by
              simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
              change expSeminorm N k (toLM (ExpSchwartzModulated.ofStep S φ)) ≤
                expModStepSeminorm (ContinuousMonoidHom.id ℝ≥0ˣ) (ContinuousMonoidHom.id ℝ≥0ˣ)
                  posRealRightInverse S 0 N k φ
              rw [expSeminorm_apply]; refine ciSup_le fun u ↦ ?_
              have hle := weight_mul_norm_iteratedDeriv_le_expModStepSeminorm φ 0 N k
                ⟨1, Subgroup.one_mem _⟩ u
              have hmode_fn : fiberFourierMode (ContinuousMonoidHom.id ℝ≥0ˣ)
                  (ContinuousMonoidHom.id ℝ≥0ˣ) φ 1 =
                  fun t ↦ φ (posRealExpEquiv (Multiplicative.ofAdd t)) := funext (hmode_eq φ)
              rw [pow_zero, one_mul, hmode_fn] at hle
              exact hle⟩
      continuous_invFun := invCLM.continuous }

end PosRealCase

end LocallyConvex.PeriodicSchauder
