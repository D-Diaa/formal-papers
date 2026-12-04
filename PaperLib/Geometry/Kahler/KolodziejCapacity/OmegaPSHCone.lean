/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import PaperLib.Geometry.Complex.Pluripotential.GuedjZeriahi

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPotential
import PaperLib.Geometry.ComplexGeometricAnalysis.RegularizedMax
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Upper Semicontinuous Regularization and Quasi-Plurisubharmonic Cones

This module develops upper semicontinuous regularization and global quasi-plurisubharmonic cones
on compact Kähler manifolds `(M, σ)` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), building on `PaperLib.Geometry.Complex.Pluripotential.IsKahlerPSH`,
`Complex.IsPlurisubharmonicOn`, and `TauCeti.regMax₂`:

1. **Upper semicontinuous regularization (`uscRegularization`)**: defines the canonical `EReal`
   upper semicontinuous envelope `u^*(x) = ⨅ U open ∋ x, ⨆ y ∈ U, u(y)` on arbitrary topological
   spaces `X`, with idempotence, monotonicity, additivity under real constants, and equality for
   upper semicontinuous functions.
2. **Extended-real exponential weight (`erealExpNegMul`)**: defines `r ↦ exp(-α * r)` in `ℝ≥0∞`
   with antitonicity, measurability, and pointwise convergence for Skoda integrability.
3. **Quasi-plurisubharmonic cones (`IsKahlerPSH`, `IsLocallyKahlerPSH`)**: proves lattice (`⊔`)
   closure of `IsKahlerPSH` via `TauCeti.regMax₂`, introduces the chartwise local `σ`-PSH cone
   `IsLocallyKahlerPSH`, proves every `IsKahlerPSH` is `IsLocallyKahlerPSH`, and establishes
   closure of `IsLocallyKahlerPSH` under `⊔`, decreasing limits, and bounded-above supremum
   envelopes.

## Main definitions

* `PaperLib.Geometry.Kahler.KolodziejCapacity.uscRegularization`: upper semicontinuous
  regularization of an `EReal`-valued function on a topological space.
* `PaperLib.Geometry.Kahler.KolodziejCapacity.erealExpNegMul`: extended-real exponential weight
  `r ↦ exp(-α * r)` valued in `ℝ≥0∞`.
* `PaperLib.Geometry.Kahler.KolodziejCapacity.IsLocallyKahlerPSH`: local chart `σ`-PSH cone on
  a complex manifold `(M, σ)`.

## Main results

* `PaperLib.Geometry.Kahler.KolodziejCapacity.upperSemicontinuous_uscRegularization`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.uscRegularization_eq_self_of_upperSemicontinuous`:
  regularization is upper semicontinuous and acts identically on upper semicontinuous functions.
* `PaperLib.Geometry.Kahler.KolodziejCapacity.isKahlerPSH_sup`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.IsKahlerPSH.isLocallyKahlerPSH`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.isLocallyKahlerPSH_iInf_of_antitone`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.isLocallyKahlerPSH_uscRegularization_iSup`:
  lattice, decreasing-limit, and envelope closure of quasi-plurisubharmonic cones.

## References

* E. Bedford and B. A. Taylor, *A new capacity for plurisubharmonic functions*, Acta Math. 149
  (1982), 1–40.
* V. Guedj and A. Zeriahi, *Intrinsic capacities on compact Kähler manifolds*, J. Geom. Anal. 15
  (2005), 607–639.
* V. Guedj and A. Zeriahi, *Degenerate Complex Monge–Ampère Equations*, EMS Tracts in Mathematics
  26, European Mathematical Society, 2017, Ch. 8.

## Tags

Kahler manifold, upper semicontinuous regularization, quasi-plurisubharmonic, envelope closure
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti PaperLib.Geometry.Complex.Pluripotential
open scoped ContDiff ENNReal Manifold NNReal Topology TauCeti.ComplexManifold

namespace PaperLib.Geometry.Kahler.KolodziejCapacity

/-! ### 1. Upper Semicontinuous Regularization -/

section USCRegularization

variable {X : Type*} [TopologicalSpace X]

/-- The **upper semicontinuous regularization** `u^*(x) = ⨅ U open ∋ x, ⨆ y ∈ U, u(y)` of an
extended-real function `u : X → EReal`. -/
@[expose]
def uscRegularization (u : X → EReal) (x : X) : EReal :=
  ⨅ U ∈ {U : Set X | IsOpen U ∧ x ∈ U}, ⨆ y ∈ U, u y

/-- Definitional unfolding of `uscRegularization`. -/
theorem uscRegularization_def (u : X → EReal) (x : X) :
    uscRegularization u x = ⨅ U ∈ {U : Set X | IsOpen U ∧ x ∈ U}, ⨆ y ∈ U, u y := rfl

/-- Every function is pointwise bounded above by its upper semicontinuous regularization. -/
theorem le_uscRegularization (u : X → EReal) (x : X) : u x ≤ uscRegularization u x := by
  refine le_iInf fun U ↦ le_iInf fun hU ↦ ?_
  exact le_iSup_of_le x (le_iSup_of_le hU.2 le_rfl)

/-- For any open neighborhood `U` of `x`, `uscRegularization u x` is at most `⨆ y ∈ U, u y`. -/
theorem uscRegularization_le_iSup_of_mem_isOpen (u : X → EReal) {U : Set X} (hU : IsOpen U)
    {x : X} (hx : x ∈ U) :
    uscRegularization u x ≤ ⨆ y ∈ U, u y :=
  iInf₂_le U ⟨hU, hx⟩

/-- The upper semicontinuous regularization of any function `u : X → EReal` is upper
semicontinuous. -/
theorem upperSemicontinuous_uscRegularization (u : X → EReal) :
    UpperSemicontinuous (uscRegularization u) := by
  intro x a ha
  rw [uscRegularization_def] at ha
  simp only [iInf_lt_iff] at ha
  obtain ⟨U, ⟨hU_open, hxU⟩, hU_lt⟩ := ha
  filter_upwards [hU_open.mem_nhds hxU] with z hz
  exact (uscRegularization_le_iSup_of_mem_isOpen u hU_open hz).trans_lt hU_lt

/-- Monotonicity of `uscRegularization`. -/
@[gcongr]
theorem uscRegularization_mono {u v : X → EReal} (h : u ≤ v) :
    uscRegularization u ≤ uscRegularization v := fun _ ↦
  iInf₂_mono fun _ _ ↦ iSup₂_mono fun y _ ↦ h y

/-- Every upper semicontinuous function `w ≥ u` dominates `uscRegularization u`. -/
theorem uscRegularization_le_of_upperSemicontinuous {u w : X → EReal} (hw : UpperSemicontinuous w)
    (huw : u ≤ w) (x : X) :
    uscRegularization u x ≤ w x := by
  refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp (hw x a ha)
  refine (uscRegularization_le_iSup_of_mem_isOpen u hU_open hxU).trans ?_
  exact iSup₂_le fun y hy ↦ (huw y).trans (hU_sub hy).le

/-- Upper semicontinuous functions are fixed by `uscRegularization`. -/
theorem uscRegularization_eq_self_of_upperSemicontinuous {u : X → EReal}
    (hu : UpperSemicontinuous u) :
    uscRegularization u = u :=
  funext fun x ↦ le_antisymm (uscRegularization_le_of_upperSemicontinuous hu le_rfl x)
    (le_uscRegularization u x)

/-- Idempotence of `uscRegularization`. -/
@[simp, grind =]
theorem uscRegularization_idem (u : X → EReal) :
    uscRegularization (uscRegularization u) = uscRegularization u :=
  uscRegularization_eq_self_of_upperSemicontinuous (upperSemicontinuous_uscRegularization u)

/-- Constant functions are fixed by `uscRegularization`. -/
@[simp]
theorem uscRegularization_const (c : EReal) :
    uscRegularization (fun _ : X ↦ c) = fun _ ↦ c :=
  uscRegularization_eq_self_of_upperSemicontinuous upperSemicontinuous_const

/-- `uscRegularization` commutes with adding a real constant. -/
theorem uscRegularization_add_const (u : X → EReal) (c : ℝ) (x : X) :
    uscRegularization (fun y ↦ u y + (c : EReal)) x = uscRegularization u x + (c : EReal) := by
  simp only [uscRegularization_def]
  have h1 : ∀ U : Set X,
      (⨆ y ∈ U, (u y + (c : EReal))) = (⨆ y ∈ U, u y) + (c : EReal) := fun U ↦ by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun y hy ↦ add_le_add (le_iSup₂ (f := fun y _ ↦ u y) y hy) le_rfl
    · rw [EReal.iSup_add_coe]
      refine iSup_le fun y ↦ ?_
      rw [EReal.iSup_add_coe]
      exact iSup_le fun hy ↦ le_iSup₂ (f := fun y _ ↦ u y + (c : EReal)) y hy
  have h2 : ∀ U : Set X,
      (⨅ (_ : U ∈ {V : Set X | IsOpen V ∧ x ∈ V}), (⨆ y ∈ U, u y) + (c : EReal)) =
      (⨅ (_ : U ∈ {V : Set X | IsOpen V ∧ x ∈ V}), ⨆ y ∈ U, u y) + (c : EReal) :=
    fun U ↦ by by_cases hU : U ∈ {V : Set X | IsOpen V ∧ x ∈ V} <;> simp [hU]
  simp_rw [h1, h2]
  exact (EReal.iInf_add_coe _ c).symm

/-- Uniform upper bounds are preserved by `uscRegularization`. -/
theorem uscRegularization_le_const {u : X → EReal} {c : EReal} (h : ∀ x, u x ≤ c) (x : X) :
    uscRegularization u x ≤ c :=
  uscRegularization_le_of_upperSemicontinuous upperSemicontinuous_const h x

/-- `uscRegularization (u ⊔ v)` is bounded above by `uscRegularization u ⊔ uscRegularization v`. -/
theorem uscRegularization_sup_le (u v : X → EReal) (x : X) :
    uscRegularization (u ⊔ v) x ≤ uscRegularization u x ⊔ uscRegularization v x :=
  uscRegularization_le_of_upperSemicontinuous
    ((upperSemicontinuous_uscRegularization u).sup (upperSemicontinuous_uscRegularization v))
    (fun y ↦ sup_le_sup (le_uscRegularization u y) (le_uscRegularization v y)) x

end USCRegularization

/-! ### 2. Extended-Real Exponential Weight for Skoda Integrability -/

section ERealExp

/-- The extended-real exponential weight `r ↦ exp(-α * r)` valued in `ℝ≥0∞`, mapping `⊥ ↦ ⊤`,
`(t : ℝ) ↦ ENNReal.ofReal (Real.exp (-α * t))`, and `⊤ ↦ 0` (for `α > 0`). -/
@[expose]
def erealExpNegMul (α : ℝ) (r : EReal) : ℝ≥0∞ :=
  EReal.rec ⊤ (fun t ↦ ENNReal.ofReal (Real.exp (-α * t))) 0 r

@[simp, grind =]
theorem erealExpNegMul_bot (α : ℝ) : erealExpNegMul α ⊥ = ⊤ := rfl

@[simp, grind =]
theorem erealExpNegMul_coe (α t : ℝ) :
    erealExpNegMul α (t : EReal) = ENNReal.ofReal (Real.exp (-α * t)) := rfl

@[simp, grind =]
theorem erealExpNegMul_top (α : ℝ) : erealExpNegMul α ⊤ = 0 := rfl

@[simp, grind =]
theorem erealExpNegMul_zero (α : ℝ) : erealExpNegMul α 0 = 1 := by
  change erealExpNegMul α ((0 : ℝ) : EReal) = 1
  rw [erealExpNegMul_coe]
  simp

/-- For `0 ≤ α`, `r ↦ erealExpNegMul α r` is antitone on `EReal`. -/
theorem erealExpNegMul_antitone {α : ℝ} (hα : 0 ≤ α) : Antitone (erealExpNegMul α) := by
  intro a b hab
  induction a using EReal.rec with
  | bot => simp
  | top =>
    have hb : b = ⊤ := top_le_iff.mp hab
    subst hb; simp
  | coe r =>
    induction b using EReal.rec with
    | bot => exact absurd hab (not_le_of_gt (EReal.bot_lt_coe r))
    | top => simp
    | coe s =>
      simp only [erealExpNegMul_coe]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        nlinarith [EReal.coe_le_coe_iff.mp hab]))

/-- Measurability of `r ↦ erealExpNegMul α r` for `0 ≤ α`. -/
@[fun_prop]
theorem measurable_erealExpNegMul {α : ℝ} (hα : 0 ≤ α) : Measurable (erealExpNegMul α) :=
  (erealExpNegMul_antitone hα).measurable

/-- Pointwise convergence of `erealExpNegMul α (f k)` when `(f k : EReal) → r < ⊤` (`0 < α`). -/
theorem tendsto_erealExpNegMul_coe {α : ℝ} (hα : 0 < α) {f : ℕ → ℝ} {r : EReal} (hr : r < ⊤)
    (hf : Tendsto (fun k ↦ (f k : EReal)) atTop (𝓝 r)) :
    Tendsto (fun k ↦ erealExpNegMul α (f k : EReal)) atTop (𝓝 (erealExpNegMul α r)) := by
  induction r using EReal.rec with
  | top => exact absurd rfl hr.ne
  | coe t =>
    have hfr : Tendsto f atTop (𝓝 t) := EReal.tendsto_coe.mp hf
    simp only [erealExpNegMul_coe]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hfr))
  | bot =>
    rw [erealExpNegMul_bot, ENNReal.tendsto_nhds_top_iff_nnreal]
    intro b
    rw [EReal.tendsto_nhds_bot_iff_real] at hf
    let M : ℝ := -(Real.log ((b : ℝ) + 1) / α)
    filter_upwards [hf M] with k hk
    rw [EReal.coe_lt_coe_iff] at hk
    simp only [erealExpNegMul_coe, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
    have hlog : -α * M = Real.log ((b : ℝ) + 1) := by
      dsimp only [M]; field_simp [hα.ne']
    have hlt : Real.log ((b : ℝ) + 1) < -α * f k := by nlinarith
    calc (b : ℝ) < (b : ℝ) + 1 := lt_add_one _
      _ = Real.exp (Real.log ((b : ℝ) + 1)) := (Real.exp_log (by positivity)).symm
      _ < Real.exp (-α * f k) := Real.exp_lt_exp.mpr hlt

end ERealExp

/-! ### 3. Quasi-Plurisubharmonic Cones and Lattice / Envelope Closure -/

section QuasiPSHCone

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- Private helper: `EReal.abs` of a pointwise supremum is at most the sum of `EReal.abs`. -/
private lemma ereal_abs_sup_le (a b : EReal) : (a ⊔ b).abs ≤ a.abs + b.abs := by
  rcases le_total a b with h | h
  · rw [sup_of_le_right h]
    exact le_add_of_nonneg_left zero_le
  · rw [sup_of_le_left h]
    exact le_add_of_nonneg_right zero_le

/-- **Lattice (`⊔`) closure of `PaperLib.Geometry.Complex.Pluripotential.IsKahlerPSH`**: if `u` and
`v` are `σ`-plurisubharmonic on a compact Kähler manifold `(M, σ)`, then `u ⊔ v` is
`σ`-plurisubharmonic, proved via regularized smooth maxima `TauCeti.regMax₂`. -/
theorem isKahlerPSH_sup [BorelSpace M] [CompactSpace M] {hσ : σ.IsKahler E} {u v : M → EReal}
    (hu : IsKahlerPSH hσ u) (hv : IsKahlerPSH hσ v) :
    IsKahlerPSH hσ (u ⊔ v) := by
  obtain ⟨husc_u, htop_u, hint_u, φ, hφ_mem, hφ_mono, hφ_lim⟩ := hu
  obtain ⟨husc_v, htop_v, hint_v, ψ, hψ_mem, hψ_mono, hψ_lim⟩ := hv
  have husc : UpperSemicontinuous (u ⊔ v) := husc_u.sup husc_v
  have htop : ∀ x, (u ⊔ v) x < ⊤ := fun x ↦ max_lt (htop_u x) (htop_v x)
  have hint : ∫⁻ x, ((u ⊔ v) x).abs ∂(kahlerMeasure hσ) < ⊤ := by
    calc ∫⁻ x, ((u ⊔ v) x).abs ∂(kahlerMeasure hσ)
        ≤ ∫⁻ x, ((u x).abs + (v x).abs) ∂(kahlerMeasure hσ) :=
          lintegral_mono fun x ↦ ereal_abs_sup_le (u x) (v x)
      _ = (∫⁻ x, (u x).abs ∂(kahlerMeasure hσ)) + (∫⁻ x, (v x).abs ∂(kahlerMeasure hσ)) :=
          lintegral_add_left (EReal.measurable_abs.comp
            (measurable_of_Iio fun a ↦ (husc_u.isOpen_preimage a).measurableSet)) _
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hint_u, hint_v⟩
  let ε : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ k
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hreg_cd : ∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun x ↦ regMax₂ (ε k) (φ k x) (ψ k x)) := fun k ↦ by
    have heq : (fun x ↦ regMax₂ (ε k) (φ k x) (ψ k x)) =
        fun x ↦ regMax (ε k) ((φ k - ψ k) x) + ψ k x :=
      funext fun x ↦ (regMax₂_def (ε k) (φ k x) (ψ k x)).trans (add_comm _ _)
    rw [heq]
    exact ((contDiff_regMax (ε k)).contMDiff.comp ((φ k).contMDiff.sub (ψ k).contMDiff)).add
      (ψ k).contMDiff
  let w : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := fun k ↦
    ⟨fun x ↦ regMax₂ (ε k) (φ k x) (ψ k x) + 2 * ε k,
      (hreg_cd k).add contMDiff_const⟩
  refine ⟨husc, htop, hint, w, ?_, ?_, ?_⟩
  · intro k
    let g_k : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨fun x ↦ regMax₂ (ε k) (φ k x) (ψ k x), hreg_cd k⟩
    have hreg : g_k ∈ σ.kahlerPotentials := by
      let f_k : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
        ⟨fun x ↦ regMax (ε k) ((φ k - ψ k) x),
          (contDiff_regMax (ε k)).contMDiff.comp ((φ k).contMDiff.sub (ψ k).contMDiff)⟩
      have hform_eq : σ.perturbedForm g_k = (σ.perturbedForm (ψ k)).perturbedForm f_k := by
        have hfun : g_k = ψ k + f_k := by
          ext x
          change regMax₂ (ε k) (φ k x) (ψ k x) = ψ k x + regMax (ε k) (φ k x - ψ k x)
          exact regMax₂_def (ε k) (φ k x) (ψ k x)
        rw [hfun]
        exact (σ.perturbedForm_perturbedForm (ψ k) f_k).symm
      rw [← hσ.isKahler_perturbedForm_iff, hform_eq, SmoothTwoForm.isKahler_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [SmoothTwoForm.perturbedForm_def]
        exact (hσ.isKahler_perturbedForm_of_mem (hψ_mem k)).isClosed.add
          (isClosed_realIDelDelBar _)
      · rw [SmoothTwoForm.perturbedForm_def]
        exact (hσ.isKahler_perturbedForm_of_mem (hψ_mem k)).invariant.add
          (invariant_realIDelDelBar f_k)
      · rw [SmoothTwoForm.tames_iff]
        intro x v hv
        have hψk : (σ.perturbedForm (ψ k)).IsKahler E := hσ.isKahler_perturbedForm_of_mem (hψ_mem k)
        have hφk : (σ.perturbedForm (φ k)).IsKahler E := hσ.isKahler_perturbedForm_of_mem (hφ_mem k)
        have ha : 0 < (σ.perturbedForm (ψ k)).eval₂ x v
            ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v) :=
          (SmoothTwoForm.tames_iff.mp hψk.tames) x v hv
        have hb : 0 < (σ.perturbedForm (φ k)).eval₂ x v
            ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v) :=
          (SmoothTwoForm.tames_iff.mp hφk.tames) x v hv
        have hcomp := realIDelDelBar_comp_ge_of_convex (contDiff_regMax (ε k))
          (deriv_deriv_regMax_nonneg (hε_pos k)) (φ k - ψ k) x v
        change deriv (regMax (ε k)) ((φ k - ψ k) x) *
            (realIDelDelBar E (φ k - ψ k)).eval₂ x v
              ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v) ≤
            (realIDelDelBar E f_k).eval₂ x v
              ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v) at hcomp
        have hd_mem := deriv_regMax_mem_Icc (ε k) ((φ k - ψ k) x)
        have hg_eq : (σ.perturbedForm (ψ k)).perturbedForm (φ k - ψ k) = σ.perturbedForm (φ k) := by
          rw [σ.perturbedForm_perturbedForm, add_sub_cancel]
        have hdiff_eval : (σ.perturbedForm (φ k)).eval₂ x v
              ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v) =
            (σ.perturbedForm (ψ k)).eval₂ x v
              ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v) +
            (realIDelDelBar E (φ k - ψ k)).eval₂ x v
              ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v) := by
          rw [← hg_eq, SmoothTwoForm.perturbedForm_eval₂]
        have hpos_lin : 0 < (1 - deriv (regMax (ε k)) ((φ k - ψ k) x)) *
              (σ.perturbedForm (ψ k)).eval₂ x v
                ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v) +
            deriv (regMax (ε k)) ((φ k - ψ k) x) *
              (σ.perturbedForm (φ k)).eval₂ x v
                ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v) := by
          have hmin : 0 < min
              ((σ.perturbedForm (ψ k)).eval₂ x v
                ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v))
              ((σ.perturbedForm (φ k)).eval₂ x v
                ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v)) := lt_min ha hb
          have h1 : (1 - deriv (regMax (ε k)) ((φ k - ψ k) x)) *
                min ((σ.perturbedForm (ψ k)).eval₂ x v
                    ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v))
                  ((σ.perturbedForm (φ k)).eval₂ x v
                    ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v)) ≤
              (1 - deriv (regMax (ε k)) ((φ k - ψ k) x)) *
                (σ.perturbedForm (ψ k)).eval₂ x v
                  ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hd_mem.2)
          have h2 : deriv (regMax (ε k)) ((φ k - ψ k) x) *
                min ((σ.perturbedForm (ψ k)).eval₂ x v
                    ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v))
                  ((σ.perturbedForm (φ k)).eval₂ x v
                    ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v)) ≤
              deriv (regMax (ε k)) ((φ k - ψ k) x) *
                (σ.perturbedForm (φ k)).eval₂ x v
                  ((SmoothAlmostComplexStructure.ofComplexManifold E M) x v) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hd_mem.1
          linarith
        rw [hdiff_eval] at hpos_lin
        ring_nf at hpos_lin
        rw [SmoothTwoForm.perturbedForm_eval₂]
        linarith
    have hw_eq : w k = g_k + ContMDiffMap.const (2 * ε k) := by
      ext x; rfl
    rw [hw_eq]
    exact (σ.add_const_mem_kahlerPotentials_iff (2 * ε k)).mpr hreg
  · intro k x
    change regMax₂ (ε (k + 1)) (φ (k + 1) x) (ψ (k + 1) x) + 2 * ε (k + 1) ≤
      regMax₂ (ε k) (φ k x) (ψ k x) + 2 * ε k
    have h1 := regMax₂_le_max_add (hε_pos (k + 1)) (a := φ (k + 1) x) (b := ψ (k + 1) x)
    have h2 : max (φ (k + 1) x) (ψ (k + 1) x) ≤ max (φ k x) (ψ k x) :=
      max_le_max (hφ_mono k x) (hψ_mono k x)
    have h3 := max_le_regMax₂ (hε_pos k) (a := φ k x) (b := ψ k x)
    have hε_eq : ε (k + 1) = ε k / 2 := by
      simp only [ε, pow_succ]; ring
    linarith [hε_pos k]
  · intro x
    have hlim_max : Tendsto (fun k ↦ max (φ k x : EReal) (ψ k x : EReal)) atTop
        (𝓝 ((u ⊔ v) x)) :=
      (hφ_lim x).max (hψ_lim x)
    have hε_lim : Tendsto (fun k ↦ 3 * ε k) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [ε, mul_zero] using (tendsto_const_nhds (x := (3 : ℝ))).mul h0
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · induction a using EReal.rec with
      | bot => exact Eventually.of_forall fun k ↦ EReal.bot_lt_coe _
      | top => exact absurd ha not_top_lt
      | coe a₀ =>
        filter_upwards [hlim_max.eventually (Ioi_mem_nhds ha)] with k hk
        have hk_max : a₀ < max (φ k x) (ψ k x) := by
          rcases le_total (φ k x) (ψ k x) with hle | hle
          · rw [max_eq_right hle]
            rw [max_eq_right (EReal.coe_le_coe_iff.mpr hle)] at hk
            exact EReal.coe_lt_coe_iff.mp hk
          · rw [max_eq_left hle]
            rw [max_eq_left (EReal.coe_le_coe_iff.mpr hle)] at hk
            exact EReal.coe_lt_coe_iff.mp hk
        have hle := max_le_regMax₂ (hε_pos k) (a := φ k x) (b := ψ k x)
        refine EReal.coe_lt_coe_iff.mpr ?_
        change a₀ < regMax₂ (ε k) (φ k x) (ψ k x) + 2 * ε k
        linarith [hε_pos k]
    · induction b using EReal.rec with
      | top => exact Eventually.of_forall fun k ↦ EReal.coe_lt_top _
      | bot => exact absurd hb not_lt_bot
      | coe b₀ =>
        have hlt_real : ∃ η : ℝ, 0 < η ∧
            (∀ᶠ k in atTop, max (φ k x) (ψ k x) < b₀ - η) := by
          induction huv : (u ⊔ v) x using EReal.rec with
          | top => exact absurd (huv ▸ htop x) (lt_irrefl ⊤)
          | bot =>
            refine ⟨1, one_pos, ?_⟩
            have hbot_lt : (u ⊔ v) x < ((b₀ - 1 : ℝ) : EReal) := by
              rw [huv]; exact EReal.bot_lt_coe (b₀ - 1)
            filter_upwards [hlim_max.eventually (Iio_mem_nhds hbot_lt)] with k hk
            rcases le_total (φ k x) (ψ k x) with hle | hle
            · rw [max_eq_right hle]
              rw [max_eq_right (EReal.coe_le_coe_iff.mpr hle), EReal.coe_lt_coe_iff] at hk
              exact hk
            · rw [max_eq_left hle]
              rw [max_eq_left (EReal.coe_le_coe_iff.mpr hle), EReal.coe_lt_coe_iff] at hk
              exact hk
          | coe r₀ =>
            rw [huv, gt_iff_lt, EReal.coe_lt_coe_iff] at hb
            refine ⟨(b₀ - r₀) / 2, by linarith, ?_⟩
            have hr_lt : (u ⊔ v) x < ((b₀ - (b₀ - r₀) / 2 : ℝ) : EReal) := by
              rw [huv, EReal.coe_lt_coe_iff]; linarith
            filter_upwards [hlim_max.eventually (Iio_mem_nhds hr_lt)] with k hk
            rcases le_total (φ k x) (ψ k x) with hle | hle
            · rw [max_eq_right hle]
              rw [max_eq_right (EReal.coe_le_coe_iff.mpr hle), EReal.coe_lt_coe_iff] at hk
              exact hk
            · rw [max_eq_left hle]
              rw [max_eq_left (EReal.coe_le_coe_iff.mpr hle), EReal.coe_lt_coe_iff] at hk
              exact hk
        obtain ⟨η, hη_pos, hk_max⟩ := hlt_real
        filter_upwards [hk_max, hε_lim.eventually (Iio_mem_nhds hη_pos)] with k hk hεk
        have hle := regMax₂_le_max_add (hε_pos k) (a := φ k x) (b := ψ k x)
        exact EReal.coe_lt_coe_iff.mpr (by
          change regMax₂ (ε k) (φ k x) (ψ k x) + 2 * ε k < b₀
          linarith)

/-- Chartwise local `σ`-plurisubharmonicity (`IsLocallyKahlerPSH`): `u : M → EReal` is upper
semicontinuous, `< ⊤` everywhere, `L¹(kahlerMeasure)`-integrable, and `u ∘ symm + ρ` is
`Complex.IsPlurisubharmonicOn` on every holomorphic ball carrying a smooth local Kähler potential
`ρ` for `σ`. -/
@[expose]
def IsLocallyKahlerPSH [LindelofSpace M] (hσ : σ.IsKahler E) (u : M → EReal) : Prop :=
  UpperSemicontinuous u ∧ (∀ x, u x < ⊤) ∧ ∫⁻ x, (u x).abs ∂(kahlerMeasure hσ) < ⊤ ∧
    ∀ x₀ : M, ∀ (R : ℝ) (ρ : E → ℝ), 0 < R →
      closedBall (extChartAt 𝓘(ℂ, E) x₀ x₀) (4 * R) ⊆ (extChartAt 𝓘(ℂ, E) x₀).target →
      ContDiff ℝ ∞ ρ →
      (∀ z ∈ ball (extChartAt 𝓘(ℂ, E) x₀ x₀) (4 * R), ∀ v w : E,
        RoughForm.inChartAt σ.1 x₀ z ![v, Complex.I • w] = 2 * (leviForm ρ z v w).re) →
      Complex.IsPlurisubharmonicOn
        (fun z ↦ u ((extChartAt 𝓘(ℂ, E) x₀).symm z) + (ρ z : EReal))
        (ball (extChartAt 𝓘(ℂ, E) x₀ x₀) R)

/-- Every smooth Kähler potential `φ ∈ σ.kahlerPotentials` lies in `IsLocallyKahlerPSH`. -/
theorem isLocallyKahlerPSH_of_mem_kahlerPotentials [BorelSpace M] [CompactSpace M]
    (hσ : σ.IsKahler E) {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ σ.kahlerPotentials) :
    IsLocallyKahlerPSH hσ (fun x ↦ (φ x : EReal)) := by
  have husc : UpperSemicontinuous (fun x ↦ (φ x : EReal)) :=
    (continuous_coe_real_ereal.comp φ.contMDiff.continuous).upperSemicontinuous
  have hint : ∫⁻ x, ((φ x : EReal)).abs ∂(kahlerMeasure hσ) < ⊤ := by
    have h1 : Integrable (fun x ↦ (φ x : ℝ)) (kahlerMeasure hσ) :=
      φ.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcongr : (fun x ↦ ((φ x : EReal)).abs) = fun x ↦ ‖φ x‖ₑ :=
      funext fun x ↦ by rw [EReal.abs_def, Real.eNorm_eq_ofReal_abs]
    exact hcongr ▸ h1.2
  refine ⟨husc, fun x ↦ EReal.coe_lt_top _, hint, fun x₀ R ρ hR hsub hρ hσρ ↦ ?_⟩
  have hsub_ball : ball (extChartAt 𝓘(ℂ, E) x₀ x₀) R ⊆ (extChartAt 𝓘(ℂ, E) x₀).target :=
    ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (by linarith)).trans hsub)
  have hcd : ContDiffOn ℝ 2 (fun z ↦ φ ((extChartAt 𝓘(ℂ, E) x₀).symm z) + ρ z)
      (ball (extChartAt 𝓘(ℂ, E) x₀ x₀) R) := by
    have hφ_cd : ContDiffOn ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
        (ball (extChartAt 𝓘(ℂ, E) x₀ x₀) R) := by
      have hsymm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x₀).symm
          (extChartAt 𝓘(ℝ, E) x₀).target :=
        (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) x₀ (n := ∞)).of_le (by simp)
      have hcomp := (φ.contMDiff.of_le (by simp)).comp_contMDiffOn hsymm
      exact (contMDiffOn_iff_contDiffOn.mp hcomp).mono hsub_ball
    exact hφ_cd.add (hρ.contDiffOn.of_le (by simp))
  have hfun_eq : (fun z ↦ (φ ((extChartAt 𝓘(ℂ, E) x₀).symm z) : EReal) + (ρ z : EReal)) =
      fun z ↦ ((φ ((extChartAt 𝓘(ℂ, E) x₀).symm z) + ρ z : ℝ) : EReal) := by
    ext z; exact (EReal.coe_add _ _).symm
  rw [hfun_eq, Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_ball hcd]
  intro z hz v
  have hz4 : z ∈ ball (extChartAt 𝓘(ℂ, E) x₀ x₀) (4 * R) := ball_subset_ball (by linarith) hz
  have hzt : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target := hsub_ball hz
  have hadd_levi : (leviForm (fun w ↦ φ ((extChartAt 𝓘(ℂ, E) x₀).symm w) + ρ w) z v v).re =
      (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z v v).re + (leviForm ρ z v v).re := by
    have hφ_at : ContDiffAt ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z := by
      have h1 := contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) x₀ (n := ∞)
      have hcomp := φ.contMDiff.comp_contMDiffOn h1
      exact (contMDiffOn_iff_contDiffOn.mp (hcomp.of_le (by simp))).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hzt)
    have hρ_at : ContDiffAt ℝ 2 ρ z := (hρ.of_le (by simp)).contDiffAt
    rw [show (fun w ↦ φ ((extChartAt 𝓘(ℂ, E) x₀).symm w) + ρ w) =
      (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) + ρ from rfl, leviForm_add hφ_at hρ_at]
    simp [Complex.add_re]
  rw [hadd_levi]
  have hdd := realIDelDelBar_inChartAt_eval_I φ x₀ hzt v v
  have hσ_eval := hσρ z hz4 v v
  have hnonneg : 0 ≤ RoughForm.inChartAt (σ.perturbedForm φ).1 x₀ z ![v, Complex.I • v] := by
    have hτ := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
    rw [RoughForm.inChartAt_apply]
    have hv : (fun i : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (range 𝓘(ℝ, E)) z (![v, Complex.I • v] i)) =
        ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z v,
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z
            (Complex.I • v)] := by
      ext i; fin_cases i <;> rfl
    rw [hv]
    set w : TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀).symm z) :=
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z v
    have hJ : SmoothAlmostComplexStructure.ofComplexManifold E M
          ((extChartAt 𝓘(ℝ, E) x₀).symm z) w =
        mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z
          (Complex.I • v) :=
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) _ w).trans
        (mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ) hzt Complex.I v).symm
    change 0 ≤ (σ.perturbedForm φ).1 ((extChartAt 𝓘(ℝ, E) x₀).symm z)
      ![w, mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z
        (Complex.I • v)]
    rw [← hJ, ← SmoothBundleForm.eval₂_apply]
    by_cases hw : w = 0
    · rw [hw, SmoothBundleForm.eval₂_apply]
      exact le_of_eq (ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) rfl).symm
    · exact (SmoothTwoForm.tames_iff.mp hτ.tames _ w hw).le
  have heq : RoughForm.inChartAt (σ.perturbedForm φ).1 x₀ z ![v, Complex.I • v] =
      2 * ((leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z v v).re + (leviForm ρ z v v).re) := by
    have hcoe : (σ.perturbedForm φ).1 = σ.1 + (realIDelDelBar E φ).1 := by
      rw [SmoothTwoForm.perturbedForm_def]; rfl
    rw [hcoe, RoughForm.inChartAt_add]
    dsimp only [Pi.add_apply, ContinuousAlternatingMap.add_apply]
    rw [hσ_eval, hdd]
    ring
  linarith

/-- Decreasing limits of `Complex.IsPlurisubharmonicOn` functions remain plurisubharmonic. -/
private lemma isLocallyKahlerPSH_of_antitone_smooth [BorelSpace M] [CompactSpace M]
    {hσ : σ.IsKahler E} {u : M → EReal}
    (husc : UpperSemicontinuous u) (htop : ∀ x, u x < ⊤)
    (hint : ∫⁻ x, (u x).abs ∂(kahlerMeasure hσ) < ⊤)
    (φ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hφ_mem : ∀ k, φ k ∈ σ.kahlerPotentials)
    (hφ_mono : ∀ k x, φ (k + 1) x ≤ φ k x)
    (hφ_lim : ∀ x, Tendsto (fun k ↦ (φ k x : EReal)) atTop (𝓝 (u x))) :
    IsLocallyKahlerPSH hσ u := by
  refine ⟨husc, htop, hint, fun x₀ R ρ hR hsub hρ hσρ ↦ ?_⟩
  let uk : ℕ → E → EReal := fun k z ↦ (φ k ((extChartAt 𝓘(ℂ, E) x₀).symm z) : EReal) + (ρ z : EReal)
  have huk_psh : ∀ k, Complex.IsPlurisubharmonicOn (uk k) (ball (extChartAt 𝓘(ℂ, E) x₀ x₀) R) :=
    fun k ↦ (isLocallyKahlerPSH_of_mem_kahlerPotentials hσ (hφ_mem k)).2.2.2 x₀ R ρ hR hsub hρ hσρ
  have huk_anti : ∀ k, ∀ z ∈ ball (extChartAt 𝓘(ℂ, E) x₀ x₀) R, uk (k + 1) z ≤ uk k z :=
    fun k z _ ↦ add_le_add (EReal.coe_le_coe_iff.mpr (hφ_mono k _)) le_rfl
  have hinf_eq : (fun z ↦ u ((extChartAt 𝓘(ℂ, E) x₀).symm z) + (ρ z : EReal)) =
      fun z ↦ ⨅ k, uk k z := by
    ext z
    have hant_φ : Antitone fun k ↦ (φ k ((extChartAt 𝓘(ℂ, E) x₀).symm z) : EReal) :=
      antitone_nat_of_succ_le fun k ↦ EReal.coe_le_coe_iff.mpr (hφ_mono k _)
    have hinf_φ : u ((extChartAt 𝓘(ℂ, E) x₀).symm z) =
        ⨅ k, (φ k ((extChartAt 𝓘(ℂ, E) x₀).symm z) : EReal) :=
      tendsto_nhds_unique (hφ_lim _) (tendsto_atTop_iInf hant_φ)
    rw [hinf_φ, EReal.iInf_add_coe]
  rw [hinf_eq]
  exact Complex.isPlurisubharmonicOn_iInf_of_antitone huk_psh huk_anti

/-- Every `IsKahlerPSH` potential (from `GuedjZeriahi`) belongs to `IsLocallyKahlerPSH`. -/
theorem IsKahlerPSH.isLocallyKahlerPSH [BorelSpace M] [CompactSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} (hu : IsKahlerPSH hσ u) :
    IsLocallyKahlerPSH hσ u :=
  let ⟨husc, htop, hint, φ, hφ_mem, hφ_mono, hφ_lim⟩ := hu
  isLocallyKahlerPSH_of_antitone_smooth husc htop hint φ hφ_mem hφ_mono hφ_lim

/-- Real constants belong to `IsLocallyKahlerPSH`. -/
theorem isLocallyKahlerPSH_const [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E) (c : ℝ) :
    IsLocallyKahlerPSH hσ (fun _ ↦ (c : EReal)) :=
  IsKahlerPSH.isLocallyKahlerPSH (isKahlerPSH_const hσ c)

/-- The zero function belongs to `IsLocallyKahlerPSH`. -/
theorem isLocallyKahlerPSH_zero [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E) :
    IsLocallyKahlerPSH hσ 0 :=
  IsKahlerPSH.isLocallyKahlerPSH (isKahlerPSH_zero hσ)

/-- Adding a real constant preserves `IsLocallyKahlerPSH`. -/
theorem IsLocallyKahlerPSH.add_const [BorelSpace M] [CompactSpace M] {hσ : σ.IsKahler E}
    {u : M → EReal} (hu : IsLocallyKahlerPSH hσ u) (c : ℝ) :
    IsLocallyKahlerPSH hσ (fun x ↦ u x + (c : EReal)) := by
  have husc : UpperSemicontinuous (fun x ↦ u x + (c : EReal)) := by
    intro x y hxy
    dsimp only at hxy
    induction y using EReal.rec with
    | bot => exact absurd hxy not_lt_bot
    | top => exact Eventually.of_forall fun z ↦ EReal.add_lt_top (hu.2.1 z).ne (EReal.coe_ne_top c)
    | coe r =>
      have hlt : u x < ((r - c : ℝ) : EReal) := by
        induction hux : u x using EReal.rec with
        | bot => exact EReal.bot_lt_coe _
        | top => exact absurd hux (hu.2.1 x).ne
        | coe s =>
          rw [hux, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hxy
          exact EReal.coe_lt_coe_iff.mpr (by linarith)
      filter_upwards [hu.1 x ((r - c : ℝ) : EReal) hlt] with z hz
      induction huz : u z using EReal.rec with
      | bot => rw [EReal.bot_add]; exact EReal.bot_lt_coe r
      | top => exact absurd huz (hu.2.1 z).ne
      | coe s =>
        rw [huz, EReal.coe_lt_coe_iff] at hz
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith
  have hint : ∫⁻ x, (u x + (c : EReal)).abs ∂(kahlerMeasure hσ) < ⊤ := by
    have _ : IsFiniteMeasure (kahlerMeasure hσ) := isFiniteMeasure_kahlerMeasure hσ
    calc ∫⁻ x, (u x + (c : EReal)).abs ∂(kahlerMeasure hσ)
        ≤ ∫⁻ x, ((u x).abs + ENNReal.ofReal |c|) ∂(kahlerMeasure hσ) := by
          refine lintegral_mono fun x ↦ ?_
          induction hux : u x using EReal.rec with
          | bot => simp
          | top => simp
          | coe r =>
            rw [← EReal.coe_add, EReal.abs_def, EReal.abs_def,
              ← ENNReal.ofReal_add (abs_nonneg r) (abs_nonneg c)]
            exact ENNReal.ofReal_le_ofReal (abs_add_le r c)
      _ = (∫⁻ x, (u x).abs ∂(kahlerMeasure hσ)) +
            ENNReal.ofReal |c| * (kahlerMeasure hσ) Set.univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hu.2.2.1, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (measure_lt_top _ _)⟩
  refine ⟨husc, fun x ↦ EReal.add_lt_top (hu.2.1 x).ne (EReal.coe_ne_top c), hint,
    fun x₀ R ρ hR hsub hρ hσρ ↦ ?_⟩
  have hpsh := hu.2.2.2 x₀ R ρ hR hsub hρ hσρ
  have hadd := hpsh.add (Complex.isPlurisubharmonicOn_coe_const c _)
  refine hadd.congr fun z _ ↦ ?_
  change u ((extChartAt 𝓘(ℂ, E) x₀).symm z) + (ρ z : EReal) + (c : EReal) =
    u ((extChartAt 𝓘(ℂ, E) x₀).symm z) + (c : EReal) + (ρ z : EReal)
  rw [add_right_comm]

/-- Pointwise supremum `u ⊔ v` preserves `IsLocallyKahlerPSH`. -/
theorem IsLocallyKahlerPSH.sup [LindelofSpace M] [OpensMeasurableSpace M] {hσ : σ.IsKahler E}
    {u v : M → EReal} (hu : IsLocallyKahlerPSH hσ u) (hv : IsLocallyKahlerPSH hσ v) :
    IsLocallyKahlerPSH hσ (u ⊔ v) := by
  have husc : UpperSemicontinuous (u ⊔ v) := hu.1.sup hv.1
  have hmeas_u : Measurable u := measurable_of_Iio fun a ↦ (hu.1.isOpen_preimage a).measurableSet
  have hint : ∫⁻ x, ((u ⊔ v) x).abs ∂(kahlerMeasure hσ) < ⊤ := by
    calc ∫⁻ x, ((u ⊔ v) x).abs ∂(kahlerMeasure hσ)
        ≤ ∫⁻ x, ((u x).abs + (v x).abs) ∂(kahlerMeasure hσ) :=
          lintegral_mono fun x ↦ ereal_abs_sup_le (u x) (v x)
      _ = (∫⁻ x, (u x).abs ∂(kahlerMeasure hσ)) + (∫⁻ x, (v x).abs ∂(kahlerMeasure hσ)) :=
          lintegral_add_left (EReal.measurable_abs.comp hmeas_u) _
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hu.2.2.1, hv.2.2.1⟩
  refine ⟨husc, fun x ↦ max_lt (hu.2.1 x) (hv.2.1 x), hint, fun x₀ R ρ hR hsub hρ hσρ ↦ ?_⟩
  have hsup := (hu.2.2.2 x₀ R ρ hR hsub hρ hσρ).sup (hv.2.2.2 x₀ R ρ hR hsub hρ hσρ)
  refine hsup.congr fun z _ ↦ ?_
  change max (u ((extChartAt 𝓘(ℂ, E) x₀).symm z) + (ρ z : EReal))
      (v ((extChartAt 𝓘(ℂ, E) x₀).symm z) + (ρ z : EReal)) =
    max (u ((extChartAt 𝓘(ℂ, E) x₀).symm z)) (v ((extChartAt 𝓘(ℂ, E) x₀).symm z)) + (ρ z : EReal)
  rcases le_total (u ((extChartAt 𝓘(ℂ, E) x₀).symm z))
      (v ((extChartAt 𝓘(ℂ, E) x₀).symm z)) with h | h
  · rw [max_eq_right h, max_eq_right (add_le_add h le_rfl)]
  · rw [max_eq_left h, max_eq_left (add_le_add h le_rfl)]

/-- Decreasing limits of `IsLocallyKahlerPSH` functions with finite `L^1` norm remain
`IsLocallyKahlerPSH`. -/
theorem isLocallyKahlerPSH_iInf_of_antitone [LindelofSpace M] {hσ : σ.IsKahler E}
    {u : ℕ → M → EReal} (hu : ∀ k, IsLocallyKahlerPSH hσ (u k))
    (hanti : ∀ k x, u (k + 1) x ≤ u k x)
    (hint : ∫⁻ x, (⨅ k, u k x).abs ∂(kahlerMeasure hσ) < ⊤) :
    IsLocallyKahlerPSH hσ (fun x ↦ ⨅ k, u k x) := by
  have husc : UpperSemicontinuous (fun x ↦ ⨅ k, u k x) :=
    upperSemicontinuous_iInf fun k ↦ (hu k).1
  refine ⟨husc, fun x ↦ (iInf_le _ 0).trans_lt ((hu 0).2.1 x), hint,
    fun x₀ R ρ hR hsub hρ hσρ ↦ ?_⟩
  have hpsh : ∀ k, Complex.IsPlurisubharmonicOn
      (fun z ↦ u k ((extChartAt 𝓘(ℂ, E) x₀).symm z) + (ρ z : EReal))
      (ball (extChartAt 𝓘(ℂ, E) x₀ x₀) R) :=
    fun k ↦ (hu k).2.2.2 x₀ R ρ hR hsub hρ hσρ
  have hmono : ∀ k, ∀ z ∈ ball (extChartAt 𝓘(ℂ, E) x₀ x₀) R,
      u (k + 1) ((extChartAt 𝓘(ℂ, E) x₀).symm z) + (ρ z : EReal) ≤
        u k ((extChartAt 𝓘(ℂ, E) x₀).symm z) + (ρ z : EReal) :=
    fun k z _ ↦ add_le_add (hanti k _) le_rfl
  have heq : (fun z ↦ (⨅ k, u k ((extChartAt 𝓘(ℂ, E) x₀).symm z)) + (ρ z : EReal)) =
      fun z ↦ ⨅ k, (u k ((extChartAt 𝓘(ℂ, E) x₀).symm z) + (ρ z : EReal)) := by
    ext z
    exact EReal.iInf_add_coe (fun k ↦ u k ((extChartAt 𝓘(ℂ, E) x₀).symm z)) (ρ z)
  rw [heq]
  exact Complex.isPlurisubharmonicOn_iInf_of_antitone hpsh hmono

/-- Private helper: `EReal.abs` bound for `a ≤ b ≤ (C : EReal)`. -/
private lemma ereal_abs_le_of_le_of_le_coe {a b : EReal} {C : ℝ} (hab : a ≤ b)
    (hbC : b ≤ (C : EReal)) :
    b.abs ≤ a.abs + ENNReal.ofReal |C| := by
  induction b using EReal.rec with
  | bot =>
    have ha : a = ⊥ := le_bot_iff.mp hab
    subst ha; simp
  | top =>
    exact absurd hbC (not_le_of_gt (EReal.coe_lt_top C))
  | coe r =>
    rcases le_or_gt 0 r with hr | hr
    · have hrC : r ≤ C := EReal.coe_le_coe_iff.mp hbC
      have hr_abs : |r| ≤ |C| := by
        rw [abs_of_nonneg hr]
        exact hrC.trans (le_abs_self C)
      rw [EReal.abs_def]
      exact (ENNReal.ofReal_le_ofReal hr_abs).trans le_add_self
    · have ha_le : a ≤ (r : EReal) := hab
      have h_abs : ENNReal.ofReal |r| ≤ a.abs := by
        induction a using EReal.rec with
        | bot => simp
        | top => exact absurd ha_le (not_le_of_gt (EReal.coe_lt_top r))
        | coe s =>
          rw [EReal.abs_def]
          have hsr : s ≤ r := EReal.coe_le_coe_iff.mp ha_le
          exact ENNReal.ofReal_le_ofReal (by rw [abs_of_neg hr]; linarith [neg_le_abs s])
      rw [EReal.abs_def]
      exact h_abs.trans le_self_add

/-- Private helper: Fatou-based circle-deficit inequality for a bounded-above USC regularization
`w = uscRegularization g` of locally PSH functions on an open ball `B ⊆ E`. -/
private lemma isPlurisubharmonicOn_uscRegularization_iSup_local
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {B : Set V} (hB_open : IsOpen B) {ℱ : Set (V → EReal)}
    (hℱ_psh : ∀ u ∈ ℱ, Complex.IsPlurisubharmonicOn u B)
    {C : ℝ} (hℱ_bdd : ∀ u ∈ ℱ, ∀ z ∈ B, u z ≤ (C : EReal)) :
    Complex.IsPlurisubharmonicOn (uscRegularization (fun z ↦ ⨆ u ∈ ℱ, u z)) B := by
  let g : V → EReal := fun z ↦ ⨆ u ∈ ℱ, u z
  let w : V → EReal := uscRegularization g
  have hw_usc : UpperSemicontinuous w := upperSemicontinuous_uscRegularization g
  have hw_top : ∀ z ∈ B, w z < ⊤ := fun z hz ↦ by
    have hg_le : ∀ z' ∈ B, g z' ≤ (C : EReal) := fun z' hz' ↦
      iSup₂_le fun u hu ↦ hℱ_bdd u hu z' hz'
    have hle : w z ≤ ⨆ z' ∈ B, g z' := uscRegularization_le_iSup_of_mem_isOpen g hB_open hz
    exact (hle.trans (iSup₂_le hg_le)).trans_lt (EReal.coe_lt_top C)
  refine ⟨hw_top, hw_usc.upperSemicontinuousOn B, fun z hz ξ hD M_bd hM ↦ ?_⟩
  rcases eq_or_ne (w z) ⊥ with hbot | hne_bot
  · change (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        ∫⁻ θ in Ioc 0 (2 * Real.pi),
          (((M_bd : ℝ) : EReal) - w (z + circleMap 0 1 θ • ξ)).toENNReal ≤
        (((M_bd : ℝ) : EReal) - w z).toENNReal
    rw [hbot, EReal.sub_bot (EReal.coe_ne_bot M_bd), EReal.toENNReal_top]
    exact le_top
  lift w z to ℝ using ⟨(hw_top z hz).ne, hne_bot⟩ with r₀ hr₀
  have hstep : ∀ ε : ℝ, 0 < ε →
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (((M_bd + ε : ℝ) : EReal) - w (z + circleMap 0 1 θ • ξ)).toENNReal) ≤
        (((M_bd + ε : ℝ) : EReal) - w z).toENNReal := by
    intro ε hε
    let K_disc : Set V := (fun ζ : ℂ ↦ z + ζ • ξ) '' closedBall (0 : ℂ) 1
    have hK_comp : IsCompact K_disc :=
      (isCompact_closedBall (0 : ℂ) 1).image
        (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hK_comp.exists_thickening_subset_open hB_open hD
    let S_circ : Set V := (fun θ : ℝ ↦ z + circleMap 0 1 θ • ξ) '' Icc (0 : ℝ) (2 * Real.pi)
    have hS_comp : IsCompact S_circ :=
      isCompact_Icc.image (continuous_const.add ((continuous_circleMap 0 1).smul continuous_const))
    have hU_open : IsOpen {y : V | w y < ((M_bd + ε : ℝ) : EReal)} :=
      hw_usc.isOpen_preimage _
    have hS_sub : S_circ ⊆ {y : V | w y < ((M_bd + ε : ℝ) : EReal)} := by
      rintro y ⟨θ, hθ, rfl⟩
      by_cases hθ0 : θ = 0
      · subst hθ0
        have h2pi : circleMap 0 1 (0 : ℝ) = circleMap 0 1 (2 * Real.pi) := by
          simp [circleMap]
        dsimp only
        rw [h2pi]
        exact (hM (2 * Real.pi) ⟨by positivity, le_rfl⟩).trans_lt
          (EReal.coe_lt_coe_iff.mpr (by linarith))
      · have hθ_ioc : θ ∈ Ioc (0 : ℝ) (2 * Real.pi) := ⟨lt_of_le_of_ne hθ.1 (Ne.symm hθ0), hθ.2⟩
        exact (hM θ hθ_ioc).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := hS_comp.exists_thickening_subset_open hU_open hS_sub
    let δ : ℝ := min δ₀ δ₁
    have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
    have hex : ∀ k : ℕ, ∃ y ∈ ball z (min δ (1 / ((k : ℝ) + 1))), ∃ u ∈ ℱ,
        ((r₀ - 1 / ((k : ℝ) + 1) : ℝ) : EReal) < u y := by
      intro k
      have hrk : 0 < min δ (1 / ((k : ℝ) + 1)) := lt_min hδ_pos (by positivity)
      have hsup : ((r₀ - 1 / ((k : ℝ) + 1) : ℝ) : EReal) <
          ⨆ y ∈ ball z (min δ (1 / ((k : ℝ) + 1))), g y := by
        have hlt : ((r₀ - 1 / ((k : ℝ) + 1) : ℝ) : EReal) < (r₀ : EReal) :=
          EReal.coe_lt_coe_iff.mpr (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
        exact hlt.trans_le (hr₀ ▸ uscRegularization_le_iSup_of_mem_isOpen g isOpen_ball
          (mem_ball_self hrk))
      simp only [lt_iSup_iff] at hsup
      obtain ⟨y, hy, hy_gt⟩ := hsup
      dsimp only [g] at hy_gt
      simp only [lt_iSup_iff] at hy_gt
      obtain ⟨u, hu, hu_gt⟩ := hy_gt
      exact ⟨y, hy, u, hu, hu_gt⟩
    choose z_k hz_k_ball u_k hu_k huk_gt using hex
    have hz_lim : Tendsto z_k atTop (𝓝 z) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun k hk ↦ ?_⟩
      have h1 : dist (z_k k) z < 1 / ((k : ℝ) + 1) :=
        (mem_ball.mp (hz_k_ball k)).trans_le (min_le_right _ _)
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      exact h1.trans_le (h2.trans hN.le)
    have hlim_uk : Tendsto (fun k ↦ u_k k (z_k k)) atTop (𝓝 (w z)) := by
      rw [tendsto_order]
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · induction a using EReal.rec with
        | bot =>
          exact Eventually.of_forall fun k ↦ (EReal.bot_lt_coe _).trans (huk_gt k)
        | top => exact absurd ha not_top_lt
        | coe a₀ =>
          rw [← hr₀, EReal.coe_lt_coe_iff] at ha
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
          filter_upwards [eventually_ge_atTop N] with k hk
          have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
          have h2 : (a₀ : EReal) ≤ ((r₀ - 1 / ((k : ℝ) + 1) : ℝ) : EReal) :=
            EReal.coe_le_coe_iff.mpr (by linarith)
          exact h2.trans_lt (huk_gt k)
      · filter_upwards [hz_lim (hw_usc z b hb)] with k hk
        have hle_w : u_k k (z_k k) ≤ w (z_k k) :=
          (le_iSup₂ (f := fun u _ ↦ u (z_k k)) (u_k k) (hu_k k)).trans
            (le_uscRegularization g (z_k k))
        exact hle_w.trans_lt hk
    have hdisk_k : ∀ k, (fun ζ : ℂ ↦ z_k k + ζ • ξ) '' closedBall (0 : ℂ) 1 ⊆ B := by
      rintro k _ ⟨ζ, hζ, rfl⟩
      have hdist : dist (z_k k + ζ • ξ) (z + ζ • ξ) < δ₀ := by
        rw [dist_add_right]
        exact (mem_ball.mp (hz_k_ball k)).trans_le ((min_le_left _ _).trans (min_le_left _ _))
      exact hδ₀_sub (mem_thickening_iff.mpr ⟨z + ζ • ξ, mem_image_of_mem _ hζ, hdist⟩)
    have hint_k : ∀ k, (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            (((M_bd + ε : ℝ) : EReal) - u_k k (z_k k + circleMap 0 1 θ • ξ)).toENNReal) ≤
          (((M_bd + ε : ℝ) : EReal) - u_k k (z_k k)).toENNReal := fun k ↦ by
      have hzkB : z_k k ∈ B := hdisk_k k ⟨0, mem_closedBall_self zero_le_one, by simp⟩
      refine (hℱ_psh (u_k k) (hu_k k)).deficit_lintegral_le hzkB (hdisk_k k) fun θ hθ ↦ ?_
      have hdist : dist (z_k k + circleMap 0 1 θ • ξ) (z + circleMap 0 1 θ • ξ) < δ₁ := by
        rw [dist_add_right]
        exact (mem_ball.mp (hz_k_ball k)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hmem_S : z + circleMap 0 1 θ • ξ ∈ S_circ :=
        mem_image_of_mem _ ⟨hθ.1.le, hθ.2⟩
      have hw_lt : w (z_k k + circleMap 0 1 θ • ξ) < ((M_bd + ε : ℝ) : EReal) :=
        hδ₁_sub (mem_thickening_iff.mpr ⟨z + circleMap 0 1 θ • ξ, hmem_S, hdist⟩)
      have hle_w : u_k k (z_k k + circleMap 0 1 θ • ξ) ≤ w (z_k k + circleMap 0 1 θ • ξ) :=
        (le_iSup₂ (f := fun u _ ↦ u (z_k k + circleMap 0 1 θ • ξ)) (u_k k) (hu_k k)).trans
          (le_uscRegularization g _)
      exact hle_w.trans hw_lt.le
    have hfatou_pt : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
        (((M_bd + ε : ℝ) : EReal) - w (z + circleMap 0 1 θ • ξ)).toENNReal ≤
          liminf (fun k ↦ (((M_bd + ε : ℝ) : EReal) -
            u_k k (z_k k + circleMap 0 1 θ • ξ)).toENNReal) atTop := by
      intro θ _
      let y := z + circleMap 0 1 θ • ξ
      let y_k : ℕ → V := fun k ↦ z_k k + circleMap 0 1 θ • ξ
      have hy_lim : Tendsto y_k atTop (𝓝 y) := hz_lim.add tendsto_const_nhds
      have hlim_w : (((M_bd + ε : ℝ) : EReal) - w y).toENNReal ≤
          liminf (fun k ↦ (((M_bd + ε : ℝ) : EReal) - w (y_k k)).toENNReal) atTop := by
        by_contra hlt
        push Not at hlt
        obtain ⟨b, hb1, hb⟩ := exists_between hlt
        have hb_top : b ≠ ⊤ := hb.ne_top
        lift b to ℝ≥0 using hb_top
        have hlt_w : w y < ((M_bd + ε - (b : ℝ) : ℝ) : EReal) := by
          induction hwy : w y using EReal.rec with
          | bot => exact EReal.bot_lt_coe _
          | top =>
            rw [hwy, EReal.sub_top, EReal.toENNReal_bot] at hb
            exact absurd hb not_lt_bot
          | coe r =>
            rw [hwy, ← EReal.coe_sub] at hb
            change (b : ℝ≥0∞) < ENNReal.ofReal (M_bd + ε - r) at hb
            have hpos : 0 < M_bd + ε - r := by
              by_contra hle; push Not at hle
              rw [ENNReal.ofReal_of_nonpos hle] at hb
              exact absurd hb (not_lt_of_ge bot_le)
            rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hpos] at hb
            exact EReal.coe_lt_coe_iff.mpr (by linarith)
        have hle_lim : (b : ℝ≥0∞) ≤
            liminf (fun k ↦ (((M_bd + ε : ℝ) : EReal) - w (y_k k)).toENNReal) atTop := by
          refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [hy_lim (hw_usc y _ hlt_w)] with k hk
          change w (y_k k) < ((M_bd + ε - (b : ℝ) : ℝ) : EReal) at hk
          induction hwyk : w (y_k k) using EReal.rec with
          | bot => simp
          | top =>
            rw [hwyk] at hk
            exact absurd hk (not_lt_of_gt (EReal.coe_lt_top _))
          | coe s =>
            rw [hwyk, EReal.coe_lt_coe_iff] at hk
            rw [← EReal.coe_sub]
            change (b : ℝ≥0∞) ≤ ENNReal.ofReal (M_bd + ε - s)
            rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (by linarith)
        exact absurd (hb1.trans_le hle_lim) (lt_irrefl _)
      have hmono_k : ∀ k, (((M_bd + ε : ℝ) : EReal) - w (y_k k)).toENNReal ≤
          (((M_bd + ε : ℝ) : EReal) - u_k k (y_k k)).toENNReal := fun k ↦ by
        refine EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl ?_)
        exact (le_iSup₂ (f :=
          fun u _ ↦ u (y_k k)) (u_k k) (hu_k k)).trans (le_uscRegularization g _)
      exact hlim_w.trans (liminf_le_liminf (Eventually.of_forall hmono_k)
        (by isBoundedDefault) (by isBoundedDefault))
    have hmeas_k : ∀ k, Measurable (fun θ : ℝ ↦
        (((M_bd + ε : ℝ) : EReal) - u_k k (z_k k + circleMap 0 1 θ • ξ)).toENNReal) := by
      intro k
      have hsub_meas : Measurable (fun θ : ℝ ↦ u_k k (z_k k + circleMap 0 1 θ • ξ)) := by
        have hcont_c : Continuous (fun θ : ℝ ↦ z_k k + circleMap 0 1 θ • ξ) :=
          continuous_const.add ((continuous_circleMap 0 1).smul continuous_const)
        have husc_comp : UpperSemicontinuous (fun θ : ℝ ↦ u_k k (z_k k + circleMap 0 1 θ • ξ)) := by
          intro θ₀ a ha
          have hmem : z_k k + circleMap 0 1 θ₀ • ξ ∈ B :=
            hdisk_k k ⟨circleMap 0 1 θ₀,
              sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ₀), rfl⟩
          have hu_usc := (hℱ_psh (u_k k) (hu_k k)).upperSemicontinuousOn _ hmem a ha
          rw [nhdsWithin_eq_nhds.mpr (hB_open.mem_nhds hmem)] at hu_usc
          exact hcont_c.continuousAt.preimage_mem_nhds hu_usc
        exact measurable_of_Iio fun a ↦ (husc_comp.isOpen_preimage a).measurableSet
      exact (Monotone.measurable fun _ _ h ↦ EReal.toENNReal_le_toENNReal h).comp
        (measurable_const.sub hsub_meas)
    have hlint_le : ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (((M_bd + ε : ℝ) : EReal) - w (z + circleMap 0 1 θ • ξ)).toENNReal ≤
        liminf (fun k ↦ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (((M_bd + ε : ℝ) : EReal) - u_k k (z_k k + circleMap 0 1 θ • ξ)).toENNReal) atTop :=
      (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc hfatou_pt)).trans
        (MeasureTheory.lintegral_liminf_le (μ :=
          (volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi)))
          hmeas_k)
    have hlim_rhs : Tendsto (fun k ↦ (((M_bd + ε : ℝ) : EReal) - u_k k (z_k k)).toENNReal)
        atTop (𝓝 ((((M_bd + ε : ℝ) : EReal) - w z).toENNReal)) := by
      rw [← hr₀]
      have hreal_ev : ∀ᶠ k in atTop,
          ((r₀ - 1 : ℝ) : EReal) < u_k k (z_k k) ∧ u_k k (z_k k) < ((r₀ + 1 : ℝ) : EReal) :=
        (hlim_uk.eventually (Ioi_mem_nhds (by rw [← hr₀, EReal.coe_lt_coe_iff]; linarith))).and
          (hlim_uk.eventually (Iio_mem_nhds (by rw [← hr₀, EReal.coe_lt_coe_iff]; linarith)))
      have hreal_lim : Tendsto (fun k ↦ (u_k k (z_k k)).toReal) atTop (𝓝 r₀) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        have hwin := (hlim_uk.eventually (Ioo_mem_nhds
          (a := ((r₀ - η : ℝ) : EReal)) (b := ((r₀ + η : ℝ) : EReal))
          (by rw [← hr₀, EReal.coe_lt_coe_iff]; linarith)
          (by rw [← hr₀, EReal.coe_lt_coe_iff]; linarith))).and hreal_ev
        obtain ⟨N, hN⟩ := eventually_atTop.mp hwin
        refine ⟨N, fun k hk ↦ ?_⟩
        obtain ⟨⟨h1, h2⟩, ⟨hlo, hhi⟩⟩ := hN k hk
        have hne_bot : u_k k (z_k k) ≠ ⊥ := (EReal.bot_lt_coe (r₀ - 1) |>.trans hlo).ne'
        have hne_top : u_k k (z_k k) ≠ ⊤ := (hhi.trans (EReal.coe_lt_top (r₀ + 1))).ne
        have hcoe : ((u_k k (z_k k)).toReal : EReal) = u_k k (z_k k) :=
          EReal.coe_toReal hne_top hne_bot
        rw [← hcoe, EReal.coe_lt_coe_iff] at h1 h2
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hcongr : (fun k ↦ (((M_bd + ε : ℝ) : EReal) - u_k k (z_k k)).toENNReal) =ᶠ[atTop]
          fun k ↦ ENNReal.ofReal (M_bd + ε - (u_k k (z_k k)).toReal) := by
        filter_upwards [hreal_ev] with k ⟨hlo, hhi⟩
        have hne_bot : u_k k (z_k k) ≠ ⊥ := (EReal.bot_lt_coe (r₀ - 1) |>.trans hlo).ne'
        have hne_top : u_k k (z_k k) ≠ ⊤ := (hhi.trans (EReal.coe_lt_top (r₀ + 1))).ne
        rw [← EReal.coe_toReal hne_top hne_bot]
        rfl
      change Tendsto (fun k ↦ (((M_bd + ε : ℝ) : EReal) - u_k k (z_k k)).toENNReal) atTop
        (𝓝 (ENNReal.ofReal (M_bd + ε - r₀)))
      exact Tendsto.congr' hcongr.symm
        ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hreal_lim))
    have hmul_liminf : (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          liminf (fun k ↦ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            (((M_bd + ε : ℝ) : EReal) - u_k k (z_k k + circleMap 0 1 θ • ξ)).toENNReal) atTop ≤
        liminf (fun k ↦ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            (((M_bd + ε : ℝ) : EReal) - u_k k (z_k k + circleMap 0 1 θ • ξ)).toENNReal)) atTop := by
      let c : ℝ≥0∞ := (ENNReal.ofReal (2 * Real.pi))⁻¹
      have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
      have hctop : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      by_contra hlt
      push Not at hlt
      obtain ⟨b, hb1, hb⟩ := exists_between hlt
      have hb_div : b / c < liminf (fun k ↦ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          (((M_bd + ε : ℝ) : EReal) - u_k k (z_k k + circleMap 0 1 θ • ξ)).toENNReal) atTop := by
        rwa [ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop), mul_comm]
      have hle_lim : b ≤ liminf (fun k ↦ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            (((M_bd + ε : ℝ) : EReal) - u_k k (z_k k + circleMap 0 1 θ • ξ)).toENNReal)) atTop := by
        refine le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [eventually_lt_of_lt_liminf hb_div (by isBoundedDefault)] with k hk
        exact (ENNReal.div_le_iff hc0 hctop).mp hk.le |>.trans_eq (mul_comm _ _)
      exact absurd (hb1.trans_le hle_lim) (lt_irrefl _)
    calc (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
            (((M_bd + ε : ℝ) : EReal) - w (z + circleMap 0 1 θ • ξ)).toENNReal)
        ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            liminf (fun k ↦ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
              (((M_bd + ε : ℝ) : EReal) - u_k k (z_k k + circleMap 0 1 θ • ξ)).toENNReal) atTop :=
          mul_le_mul_right hlint_le _
      _ ≤ liminf (fun k ↦ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
              (((M_bd + ε : ℝ) : EReal) - u_k k (z_k k + circleMap 0 1 θ • ξ)).toENNReal)) atTop :=
          hmul_liminf
      _ ≤ liminf (fun k ↦ (((M_bd + ε : ℝ) : EReal) - u_k k (z_k k)).toENNReal) atTop :=
          liminf_le_liminf (Eventually.of_forall hint_k) (by isBoundedDefault) (by isBoundedDefault)
      _ = (((M_bd + ε : ℝ) : EReal) - w z).toENNReal := hlim_rhs.liminf_eq
  let F : ℕ → ℝ → ℝ≥0∞ := fun m θ ↦
    (((M_bd + 1 / ((m : ℝ) + 1) : ℝ) : EReal) - w (z + circleMap 0 1 θ • ξ)).toENNReal
  let F₀ : ℝ → ℝ≥0∞ := fun θ ↦ (((M_bd : ℝ) : EReal) - w (z + circleMap 0 1 θ • ξ)).toENNReal
  have hF_anti : ∀ θ, Antitone (fun m ↦ F m θ) := fun θ m₁ m₂ hm ↦ by
    refine EReal.toENNReal_le_toENNReal (EReal.sub_le_sub ?_ le_rfl)
    rw [EReal.coe_le_coe_iff]
    have h1 : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) := by gcongr
    linarith
  have hF_lim : ∀ θ, Tendsto (fun m ↦ F m θ) atTop (𝓝 (F₀ θ)) := fun θ ↦ by
    dsimp only [F, F₀]
    induction hwy : w (z + circleMap 0 1 θ • ξ) using EReal.rec with
    | bot => simp [EReal.sub_bot]
    | top => simp [EReal.sub_top]
    | coe s =>
      change Tendsto (fun m : ℕ ↦ ENNReal.ofReal (M_bd + 1 / ((m : ℝ) + 1) - s)) atTop
        (𝓝 (ENNReal.ofReal (M_bd - s)))
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds.add h0).sub tendsto_const_nhds
  have hF_meas : ∀ m, AEMeasurable (F m)
      ((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))) := fun m ↦ by
    have hcont_c : Continuous (fun θ : ℝ ↦ z + circleMap 0 1 θ • ξ) :=
      continuous_const.add ((continuous_circleMap 0 1).smul continuous_const)
    have hwm : Measurable (fun θ : ℝ ↦ w (z + circleMap 0 1 θ • ξ)) :=
      measurable_of_Iio fun a ↦ ((hw_usc.comp hcont_c).isOpen_preimage a).measurableSet
    exact ((Monotone.measurable fun _ _ h ↦ EReal.toENNReal_le_toENNReal h).comp
      (measurable_const.sub hwm)).aemeasurable
  have hF0_ne_top : ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), F 0 θ ≠ ⊤ := by
    have h0 := hstep 1 one_pos
    have hle : (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ θ in Ioc 0 (2 * Real.pi), F 0 θ ≤
        (((M_bd + 1 : ℝ) : EReal) - w z).toENNReal := by
      simpa [F] using h0
    have hrhs_lt : (((M_bd + 1 : ℝ) : EReal) - w z).toENNReal < ⊤ := by
      rw [← hr₀]
      change ENNReal.ofReal (M_bd + 1 - r₀) < ⊤
      exact ENNReal.ofReal_lt_top
    have hlt_top := hle.trans_lt hrhs_lt
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at hlt_top
    exact lt_irrefl ⊤ hlt_top
  have hlint_tend := MeasureTheory.lintegral_tendsto_of_tendsto_of_antitone hF_meas
    (Eventually.of_forall fun θ ↦ hF_anti θ) hF0_ne_top (Eventually.of_forall fun θ ↦ hF_lim θ)
  have hmul_tend : Tendsto (fun m ↦ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), F m θ) atTop
      (𝓝 ((ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), F₀ θ)) :=
    ENNReal.Tendsto.const_mul hlint_tend
      (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'))
  have hrhs_tend : Tendsto (fun m : ℕ ↦ (((M_bd + 1 / ((m : ℝ) + 1) : ℝ) : EReal) - w z).toENNReal)
      atTop (𝓝 (((M_bd : ℝ) : EReal) - w z).toENNReal) := by
    rw [← hr₀]
    change Tendsto (fun m : ℕ ↦ ENNReal.ofReal (M_bd + 1 / ((m : ℝ) + 1) - r₀)) atTop
      (𝓝 (ENNReal.ofReal (M_bd - r₀)))
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h0 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds.add h0).sub tendsto_const_nhds
  change (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ θ in Ioc 0 (2 * Real.pi), F₀ θ ≤
    (((M_bd : ℝ) : EReal) - w z).toENNReal
  refine le_of_tendsto_of_tendsto hmul_tend hrhs_tend (Eventually.of_forall fun m ↦ ?_)
  simpa [F, div_eq_mul_inv] using hstep (1 / ((m : ℝ) + 1)) (by positivity)

/-- **Upper-semicontinuous envelope closure of `IsLocallyKahlerPSH`**: if `ℱ` is a nonempty,
uniformly bounded-above family of `IsLocallyKahlerPSH` functions on `(M, σ)`, then its upper
semicontinuous envelope `uscRegularization (fun x ↦ ⨆ u ∈ ℱ, u x)` lies in
`IsLocallyKahlerPSH`. -/
theorem isLocallyKahlerPSH_uscRegularization_iSup [BorelSpace M] [CompactSpace M]
    {hσ : σ.IsKahler E} {ℱ : Set (M → EReal)} (hℱ_ne : ℱ.Nonempty)
    (hℱ : ∀ u ∈ ℱ, IsLocallyKahlerPSH hσ u)
    {C : ℝ} (hℱ_bdd : ∀ u ∈ ℱ, ∀ x, u x ≤ (C : EReal)) :
    IsLocallyKahlerPSH hσ (uscRegularization (fun x ↦ ⨆ u ∈ ℱ, u x)) := by
  let g : M → EReal := fun x ↦ ⨆ u ∈ ℱ, u x
  let v : M → EReal := uscRegularization g
  have husc : UpperSemicontinuous v := upperSemicontinuous_uscRegularization g
  have htop : ∀ x, v x < ⊤ := fun x ↦
    (uscRegularization_le_const (fun y ↦ iSup₂_le fun u hu ↦ hℱ_bdd u hu y) x).trans_lt
      (EReal.coe_lt_top C)
  obtain ⟨u₀, hu₀⟩ := hℱ_ne
  have hint : ∫⁻ x, (v x).abs ∂(kahlerMeasure hσ) < ⊤ := by
    have _ : IsFiniteMeasure (kahlerMeasure hσ) := isFiniteMeasure_kahlerMeasure hσ
    have hle_abs : ∀ x, (v x).abs ≤ (u₀ x).abs + ENNReal.ofReal |C| := fun x ↦
      ereal_abs_le_of_le_of_le_coe
        ((le_iSup₂ (f := fun u _ ↦ u x) u₀ hu₀).trans (le_uscRegularization g x))
        (uscRegularization_le_const (fun y ↦ iSup₂_le fun u hu ↦ hℱ_bdd u hu y) x)
    calc ∫⁻ x, (v x).abs ∂(kahlerMeasure hσ)
        ≤ ∫⁻ x, ((u₀ x).abs + ENNReal.ofReal |C|) ∂(kahlerMeasure hσ) := lintegral_mono hle_abs
      _ = (∫⁻ x, (u₀ x).abs ∂(kahlerMeasure hσ)) +
            ENNReal.ofReal |C| * (kahlerMeasure hσ) Set.univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]
      _ < ⊤ := ENNReal.add_lt_top.mpr
          ⟨(hℱ u₀ hu₀).2.2.1, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine ⟨husc, htop, hint, fun x₀ R ρ hR hsub hρ hσρ ↦ ?_⟩
  let e := extChartAt 𝓘(ℂ, E) x₀
  let B : Set E := ball (e x₀) R
  have hB_tgt : B ⊆ e.target := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith)).trans hsub)
  let ℱ_loc : Set (E → EReal) :=
    (fun (u : M → EReal) (z : E) ↦ u (e.symm z) + (ρ z : EReal)) '' ℱ
  have hℱ_loc_psh : ∀ f ∈ ℱ_loc, Complex.IsPlurisubharmonicOn f B := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hℱ u hu).2.2.2 x₀ R ρ hR hsub hρ hσρ
  have hCρ : ∃ Cρ : ℝ, ∀ z ∈ closedBall (e x₀) R, ρ z ≤ Cρ := by
    have hcomp : IsCompact (closedBall (e x₀) R) := isCompact_closedBall _ _
    obtain ⟨Cρ, hCρ⟩ := hcomp.exists_bound_of_continuousOn hρ.continuous.continuousOn
    exact ⟨Cρ, fun z hz ↦ (le_abs_self (ρ z)).trans (by simpa [Real.norm_eq_abs] using hCρ z hz)⟩
  obtain ⟨Cρ, hCρ⟩ := hCρ
  have hℱ_loc_bdd : ∀ f ∈ ℱ_loc, ∀ z ∈ B, f z ≤ ((C + Cρ : ℝ) : EReal) := by
    rintro _ ⟨u, hu, rfl⟩ z hz
    have h1 := hℱ_bdd u hu (e.symm z)
    have h2 : (ρ z : EReal) ≤ (Cρ : EReal) :=
      EReal.coe_le_coe_iff.mpr (hCρ z (ball_subset_closedBall hz))
    calc u (e.symm z) + (ρ z : EReal)
        ≤ (C : EReal) + (Cρ : EReal) := add_le_add h1 h2
      _ = ((C + Cρ : ℝ) : EReal) := (EReal.coe_add C Cρ).symm
  have hloc := isPlurisubharmonicOn_uscRegularization_iSup_local isOpen_ball
    hℱ_loc_psh hℱ_loc_bdd
  refine hloc.congr fun z hz ↦ ?_
  have hsup_eq : ∀ z' ∈ B, (⨆ f ∈ ℱ_loc, f z') = g (e.symm z') + (ρ z' : EReal) := fun z' _ ↦ by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le ?_
      rintro _ ⟨u, hu, rfl⟩
      exact add_le_add (le_iSup₂ (f := fun u _ ↦ u (e.symm z')) u hu) le_rfl
    · dsimp only [g]
      rw [EReal.iSup_add_coe]
      refine iSup_le fun u ↦ ?_
      rw [EReal.iSup_add_coe]
      exact iSup_le fun hu ↦
        le_iSup₂ (f := fun f (_ : f ∈ ℱ_loc) ↦ f z') (fun z ↦ u (e.symm z) + (ρ z : EReal))
          ⟨u, hu, rfl⟩
  have hsymm_open : ∀ U : Set E, IsOpen U → U ⊆ e.target → IsOpen (e.symm '' U) :=
    fun U hU hUt ↦ by
      have he_open : IsOpen (e.source) := isOpen_extChartAt_source x₀
      have hpre : e.symm '' U = e.source ∩ e ⁻¹' U := by
        ext y; constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨e.map_target (hUt hw), ?_⟩
          change e (e.symm w) ∈ U
          rwa [e.right_inv (hUt hw)]
        · rintro ⟨hy, hyU⟩
          exact ⟨e y, hyU, e.left_inv hy⟩
      rw [hpre]
      exact (continuousOn_extChartAt x₀).isOpen_inter_preimage he_open hU
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun a ha ↦ ?_
    induction a using EReal.rec with
    | top => exact le_top
    | bot => exact absurd ha not_lt_bot
    | coe a₀ =>
      have hlt_v : v (e.symm z) < ((a₀ - ρ z : ℝ) : EReal) := by
        have h1 : v (e.symm z) + (ρ z : EReal) < (a₀ : EReal) := ha
        induction hvx : v (e.symm z) using EReal.rec with
        | bot => exact EReal.bot_lt_coe _
        | top => rw [hvx,
          EReal.top_add_coe] at h1; exact absurd h1 (not_lt_of_gt (EReal.coe_lt_top a₀))
        | coe r =>
          rw [hvx, ← EReal.coe_add, EReal.coe_lt_coe_iff] at h1
          exact EReal.coe_lt_coe_iff.mpr (by linarith)
      let b : ℝ := if v (e.symm z) =
        ⊥ then a₀ - ρ z - 1 else ((v (e.symm z)).toReal + (a₀ - ρ z)) / 2
      have hvb : v (e.symm z) < (b : EReal) := by
        by_cases hb0 : v (e.symm z) = ⊥
        · simp only [b, hb0, ↓reduceIte]; exact EReal.bot_lt_coe _
        · have hne_top : v (e.symm z) ≠ ⊤ := (htop (e.symm z)).ne
          have hcoe : ((v (e.symm z)).toReal : EReal) = v (e.symm z) :=
            EReal.coe_toReal hne_top hb0
          have hr : (v (e.symm z)).toReal < a₀ - ρ z := by
            rw [← hcoe, EReal.coe_lt_coe_iff] at hlt_v; exact hlt_v
          simp only [b, hb0, ↓reduceIte]
          rw [← hcoe, EReal.coe_lt_coe_iff, EReal.toReal_coe]
          linarith
      have hba : b < a₀ - ρ z := by
        by_cases hb0 : v (e.symm z) = ⊥
        · simp [b, hb0]
        · have hne_top : v (e.symm z) ≠ ⊤ := (htop (e.symm z)).ne
          have hcoe : ((v (e.symm z)).toReal : EReal) = v (e.symm z) :=
            EReal.coe_toReal hne_top hb0
          have hr : (v (e.symm z)).toReal < a₀ - ρ z := by
            rw [← hcoe, EReal.coe_lt_coe_iff] at hlt_v; exact hlt_v
          simp only [b, hb0, ↓reduceIte]; linarith
      let ε : ℝ := a₀ - ρ z - b
      have hε : 0 < ε := sub_pos.mpr hba
      obtain ⟨V, ⟨hV_open, hzV⟩, hV_lt⟩ := by
        have hvb' : uscRegularization g (e.symm z) < (b : EReal) := hvb
        rw [uscRegularization_def] at hvb'
        simp only [iInf_lt_iff] at hvb'
        exact hvb'
      have hU_cont : {z' : E | ρ z' < ρ z + ε} ∈ 𝓝 z :=
        (isOpen_lt hρ.continuous continuous_const).mem_nhds (by simp [hε])
      obtain ⟨U₁, hU₁_sub, hU₁_open, hzU₁⟩ := _root_.mem_nhds_iff.mp hU_cont
      have hV_pre_open : IsOpen (B ∩ e.symm ⁻¹' V) := by
        have hc : ContinuousOn e.symm B := (continuousOn_extChartAt_symm x₀).mono hB_tgt
        exact hc.isOpen_inter_preimage isOpen_ball hV_open
      let U : Set E := (B ∩ e.symm ⁻¹' V) ∩ U₁
      have hU_open : IsOpen U := hV_pre_open.inter hU₁_open
      have hzU : z ∈ U := ⟨⟨hz, hzV⟩, hzU₁⟩
      refine (uscRegularization_le_iSup_of_mem_isOpen _ hU_open hzU).trans
        (iSup₂_le fun z' hz' ↦ ?_)
      have hz'B : z' ∈ B := hz'.1.1
      have hz'V : e.symm z' ∈ V := hz'.1.2
      have hρ_lt : ρ z' < ρ z + ε := hU₁_sub hz'.2
      have hg_le : g (e.symm z') ≤ (b : EReal) :=
        (le_iSup₂ (f := fun y _ ↦ g y) (e.symm z') hz'V).trans hV_lt.le
      rw [hsup_eq z' hz'B]
      calc g (e.symm z') + (ρ z' : EReal)
          ≤ (b : EReal) + ((ρ z + ε : ℝ) : EReal) :=
            add_le_add hg_le (EReal.coe_le_coe_iff.mpr hρ_lt.le)
        _ = (a₀ : EReal) := by rw [← EReal.coe_add]; congr 1; dsimp only [ε]; ring
  · refine le_iInf₂ fun U ⟨hU_open, hzU⟩ ↦ ?_
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    have hstep_eps : ∀ ε : ℝ, 0 < ε →
        v (e.symm z) + ((ρ z - ε : ℝ) : EReal) ≤ ⨆ z' ∈ U, ⨆ f ∈ ℱ_loc, f z' := by
      intro ε hε
      obtain ⟨U₁, hU₁_sub, hU₁_open, hzU₁⟩ := _root_.mem_nhds_iff.mp
        ((isOpen_lt continuous_const hρ.continuous).mem_nhds (by simp [hε] : ρ z - ε < ρ z))
      let U' : Set E := U ∩ B ∩ U₁
      have hU'_open : IsOpen U' := (hU_open.inter isOpen_ball).inter hU₁_open
      have hzU' : z ∈ U' := ⟨⟨hzU, hz⟩, hzU₁⟩
      have hU'_tgt : U' ⊆ e.target := fun w hw ↦ hB_tgt hw.1.2
      have hsymm_U' : IsOpen (e.symm '' U') := hsymm_open U' hU'_open hU'_tgt
      have hz_symm : e.symm z ∈ e.symm '' U' := ⟨z, hzU', rfl⟩
      have hv_le : v (e.symm z) ≤ ⨆ y ∈ e.symm '' U', g y :=
        uscRegularization_le_iSup_of_mem_isOpen g hsymm_U' hz_symm
      have hv_le' : v (e.symm z) + ((ρ z - ε : ℝ) : EReal) ≤
          (⨆ y ∈ e.symm '' U', g y) + ((ρ z - ε : ℝ) : EReal) :=
        add_le_add hv_le le_rfl
      refine hv_le'.trans ?_
      rw [EReal.iSup_add_coe]
      refine iSup_le fun y ↦ ?_
      rw [EReal.iSup_add_coe]
      refine iSup_le ?_
      rintro ⟨z', hz', rfl⟩
      have hρ_gt : ρ z - ε < ρ z' := hU₁_sub hz'.2
      have hle_loc : g (e.symm z') + ((ρ z - ε : ℝ) : EReal) ≤ ⨆ f ∈ ℱ_loc, f z' := by
        rw [hsup_eq z' hz'.1.2]
        exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hρ_gt.le)
      exact hle_loc.trans (le_iSup₂ (f := fun z' _ ↦ ⨆ f ∈ ℱ_loc, f z') z' hz'.1.1)
    induction a using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd ha not_top_lt
    | coe a₀ =>
      have ha' : (a₀ : EReal) < v (e.symm z) + (ρ z : EReal) := ha
      have hne_bot : v (e.symm z) ≠ ⊥ := fun hbot ↦ by
        rw [hbot, EReal.bot_add] at ha'; exact absurd ha' not_lt_bot
      lift v (e.symm z) to ℝ using ⟨(htop (e.symm z)).ne, hne_bot⟩ with r₀ hr₀
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at ha'
      let ε : ℝ := (r₀ + ρ z - a₀) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      have h1 := hstep_eps ε hε
      have h2 : (a₀ : EReal) ≤ ((r₀ : EReal) + ((ρ z - ε : ℝ) : EReal)) := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]; dsimp only [ε]; linarith
      exact h2.trans (hr₀ ▸ h1)

end QuasiPSHCone

/-! ### 4. Non-Degenerate Witness on `ℂP¹` (`OnePoint ℂ`) -/

section Witnesses

/-- Non-degenerate witness on `(ℂP¹, ω_FS)` (`OnePoint ℂ`): verifies `IsLocallyKahlerPSH`
membership and lattice (`⊔`) closure of `IsKahlerPSH` for distinct smooth potentials. -/
private theorem omegaPSHCone_witness :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    let hσ := OnePoint.isKahler_fubiniStudyForm
    IsLocallyKahlerPSH hσ (0 : OnePoint ℂ → EReal) ∧
      IsKahlerPSH hσ ((0 : OnePoint ℂ → EReal) ⊔ fun _ ↦ (-1 : EReal)) := by
  let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
  have _ : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  let hσ := OnePoint.isKahler_fubiniStudyForm
  exact ⟨isLocallyKahlerPSH_zero hσ,
    isKahlerPSH_sup (isKahlerPSH_zero hσ) (isKahlerPSH_const hσ (-1))⟩

end Witnesses

end PaperLib.Geometry.Kahler.KolodziejCapacity

end
