module

public import PaperLib.Analysis.Semigroups.C0Semigroup.Generator
public import PaperLib.Analysis.Semigroups.Duhamel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.UnboundedOperator.Hille
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.Gronwall

/-!
# Duhamel's Formula, Continuous Dependence, and Classical Solvability for `C₀`-Semigroups

Inhomogeneous abstract Cauchy problem theory for strongly continuous one-parameter operator
semigroups `OperatorSemigroup.C0Semigroup 𝕜 E` on a Banach space `E` over `𝕜 ∈ {ℝ, ℂ}`:

$$u'(t) = A u(t) + f(t), \qquad u(0) = u_0.$$

* Mild solution operator
  `T.mildSolution u₀ f t := T.op t u₀ + ∫ s in (0 : ℝ)..t, T.op (t - s) (f s)` with algebraic
  identities, continuity on `[0, τ]`, and a direct bridge to
  `TauCeti.Semigroups.StronglyContinuousSemigroup.duhamel`.
* Classical solutions `T.IsClassicalSolutionOn u₀ f u s` on a subset `s ⊆ ℝ` (in particular
  `Set.Icc 0 τ`).
* **Duhamel's formula** (`IsClassicalSolutionOn.eq_mildSolution`): every classical solution on
  `[0, τ]` with continuous forcing agrees with `T.mildSolution u₀ f`, yielding uniqueness
  (`IsClassicalSolutionOn.unique`) and continuous dependence bounds
  (`norm_mildSolution_le`, `norm_mildSolution_sub_le`, `IsClassicalSolutionOn.norm_sub_le`).
* **Grönwall stability** for Lipschitz semilinear perturbations
  (`norm_sub_le_of_lipschitz_mildSolution`, `eqOn_of_lipschitz_mildSolution`,
  `norm_sub_le_of_autonomous_lipschitz_mildSolution`).
* **Classical solvability** (`isClassicalSolutionOn_mildSolution`,
  `isClassicalSolutionOn_mildSolution_of_contDiffOn`): when `u₀ ∈ T.genDomain` and
  `f ∈ C¹([0, τ], E)`, the mild solution `T.mildSolution u₀ f` is a classical solution on
  `[0, τ]`.

## Main declarations

* `OperatorSemigroup.C0Semigroup.mildSolution`,
  `OperatorSemigroup.C0Semigroup.mildSolution_eq_duhamel`,
  `OperatorSemigroup.C0Semigroup.continuousOn_mildSolution`.
* `OperatorSemigroup.C0Semigroup.IsClassicalSolutionOn`,
  `OperatorSemigroup.C0Semigroup.IsClassicalSolutionOn.eq_mildSolution`,
  `OperatorSemigroup.C0Semigroup.IsClassicalSolutionOn.unique`.
* `OperatorSemigroup.C0Semigroup.norm_mildSolution_le`,
  `OperatorSemigroup.C0Semigroup.norm_mildSolution_sub_le`,
  `OperatorSemigroup.C0Semigroup.IsClassicalSolutionOn.norm_sub_le`.
* `OperatorSemigroup.C0Semigroup.norm_sub_le_of_lipschitz_mildSolution`,
  `OperatorSemigroup.C0Semigroup.eqOn_of_lipschitz_mildSolution`,
  `OperatorSemigroup.C0Semigroup.norm_sub_le_of_autonomous_lipschitz_mildSolution`.
* `OperatorSemigroup.C0Semigroup.isClassicalSolutionOn_mildSolution`,
  `OperatorSemigroup.C0Semigroup.isClassicalSolutionOn_mildSolution_of_contDiffOn`.
* `OperatorSemigroup.C0Semigroup.witness_real_decay_inhomogeneous_classical`.
-/

open Filter MeasureTheory Set Topology

namespace OperatorSemigroup.C0Semigroup

public section

universe u v

variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-! ### Mild Solution Operator and Basic Properties -/

section MildSolution

variable [NormedSpace ℝ E]

/-- The Duhamel mild solution formula for the inhomogeneous abstract Cauchy problem
`u'(t) = A u(t) + f(t)`, `u(0) = u₀`:
`T.mildSolution u₀ f t = T(t) u₀ + ∫ s in (0 : ℝ)..t, T(t - s) (f s)`. -/
noncomputable def mildSolution (T : C0Semigroup 𝕜 E) (u₀ : E) (f : ℝ → E) (t : ℝ) : E :=
  T.op t u₀ + ∫ s in (0 : ℝ)..t, T.op (t - s) (f s)

theorem mildSolution_def (T : C0Semigroup 𝕜 E) (u₀ : E) (f : ℝ → E) :
    T.mildSolution u₀ f = fun t ↦ T.op t u₀ + ∫ s in (0 : ℝ)..t, T.op (t - s) (f s) := by
  ext t
  rw [mildSolution]

theorem mildSolution_apply (T : C0Semigroup 𝕜 E) (u₀ : E) (f : ℝ → E) (t : ℝ) :
    T.mildSolution u₀ f t = T.op t u₀ + ∫ s in (0 : ℝ)..t, T.op (t - s) (f s) := by
  rw [mildSolution]

@[simp, grind =]
theorem mildSolution_zero_right (T : C0Semigroup 𝕜 E) (u₀ : E) (f : ℝ → E) :
    T.mildSolution u₀ f 0 = u₀ := by
  simp [mildSolution]

@[simp, grind =]
theorem mildSolution_zero_forcing (T : C0Semigroup 𝕜 E) (u₀ : E) (t : ℝ) :
    T.mildSolution u₀ 0 t = T.op t u₀ := by
  simp [mildSolution]

@[grind =]
theorem mildSolution_zero_zero (T : C0Semigroup 𝕜 E) (t : ℝ) :
    T.mildSolution 0 0 t = 0 := by
  simp [mildSolution]

/-- Bridge between `C0Semigroup.mildSolution` and `TauCeti`'s `duhamel` operator at nonnegative
times `t ≥ 0`. -/
theorem mildSolution_eq_duhamel [IsScalarTower ℝ 𝕜 E] (T : C0Semigroup 𝕜 E)
    (u₀ : E) (f : ℝ → E) {t : ℝ} (ht : 0 ≤ t) :
    T.mildSolution u₀ f t = T.toStronglyContinuousSemigroup.duhamel f u₀ t := by
  rw [mildSolution_apply,
    TauCeti.Semigroups.StronglyContinuousSemigroup.duhamel_eq_add_intervalIntegral _ _ _ ht,
    T.toStronglyContinuousSemigroup_realOperator_apply ht u₀]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht] at hs
  exact (T.toStronglyContinuousSemigroup_realOperator_apply (sub_nonneg.mpr hs.2) (f s)).symm

omit [NormedSpace ℝ E] in
/-- Continuity of the Duhamel convolution integrand `s ↦ T(t - s) (f s)` on `[0, t]`. -/
theorem continuousOn_convolution_integrand [CompleteSpace E] (T : C0Semigroup 𝕜 E) {τ : ℝ}
    {f : ℝ → E} (hf : ContinuousOn f (Icc 0 τ)) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ContinuousOn (fun s ↦ T.op (t - s) (f s)) (Icc 0 t) :=
  T.continuousOn_comp (continuousOn_const.sub continuousOn_id)
    (fun _ hs ↦ sub_nonneg.mpr hs.2) (hf.mono (Icc_subset_Icc_right ht.2))

omit [NormedSpace ℝ E] in
/-- Interval integrability of the Duhamel convolution integrand `s ↦ T(t - s) (f s)` on `[0, t]`. -/
theorem intervalIntegrable_convolution_integrand [CompleteSpace E] (T : C0Semigroup 𝕜 E) {τ : ℝ}
    {f : ℝ → E} (hf : ContinuousOn f (Icc 0 τ)) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    IntervalIntegrable (fun s ↦ T.op (t - s) (f s)) volume 0 t :=
  (T.continuousOn_convolution_integrand hf ht).intervalIntegrable_of_Icc ht.1

theorem mildSolution_add [CompleteSpace E] (T : C0Semigroup 𝕜 E) {τ : ℝ} {f g : ℝ → E}
    (hf : ContinuousOn f (Icc 0 τ)) (hg : ContinuousOn g (Icc 0 τ))
    (u₀ v₀ : E) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    T.mildSolution (u₀ + v₀) (f + g) t = T.mildSolution u₀ f t + T.mildSolution v₀ g t := by
  simp only [mildSolution_apply, Pi.add_apply]
  rw [(T.op t).map_add]
  have hcongr : (∫ s in (0 : ℝ)..t, T.op (t - s) (f s + g s)) =
      ∫ s in (0 : ℝ)..t, (T.op (t - s) (f s) + T.op (t - s) (g s)) :=
    intervalIntegral.integral_congr fun s _ ↦ (T.op (t - s)).map_add (f s) (g s)
  rw [hcongr, intervalIntegral.integral_add
    (T.intervalIntegrable_convolution_integrand hf ht)
    (T.intervalIntegrable_convolution_integrand hg ht)]
  abel

theorem mildSolution_sub [CompleteSpace E] (T : C0Semigroup 𝕜 E) {τ : ℝ} {f g : ℝ → E}
    (hf : ContinuousOn f (Icc 0 τ)) (hg : ContinuousOn g (Icc 0 τ))
    (u₀ v₀ : E) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    T.mildSolution (u₀ - v₀) (f - g) t = T.mildSolution u₀ f t - T.mildSolution v₀ g t := by
  simp only [mildSolution_apply, Pi.sub_apply]
  rw [(T.op t).map_sub]
  have hcongr : (∫ s in (0 : ℝ)..t, T.op (t - s) (f s - g s)) =
      ∫ s in (0 : ℝ)..t, (T.op (t - s) (f s) - T.op (t - s) (g s)) :=
    intervalIntegral.integral_congr fun s _ ↦ (T.op (t - s)).map_sub (f s) (g s)
  rw [hcongr, intervalIntegral.integral_sub
    (T.intervalIntegrable_convolution_integrand hf ht)
    (T.intervalIntegrable_convolution_integrand hg ht)]
  abel

theorem mildSolution_real_smul [IsScalarTower ℝ 𝕜 E] (T : C0Semigroup 𝕜 E) (c : ℝ)
    (u₀ : E) (f : ℝ → E) (t : ℝ) :
    T.mildSolution (c • u₀) (c • f) t = c • T.mildSolution u₀ f t := by
  simp only [mildSolution_apply, Pi.smul_apply]
  have h0 : T.op t (c • u₀) = c • T.op t u₀ := ((T.op t).restrictScalars ℝ).map_smul c u₀
  have h1 : (∫ s in (0 : ℝ)..t, T.op (t - s) (c • f s)) =
      c • ∫ s in (0 : ℝ)..t, T.op (t - s) (f s) := by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun s _ ↦
      ((T.op (t - s)).restrictScalars ℝ).map_smul c (f s)
  rw [h0, h1, smul_add]

theorem mildSolution_congr (T : C0Semigroup 𝕜 E) {τ : ℝ} {f g : ℝ → E}
    (hfg : EqOn f g (Icc 0 τ)) (u₀ : E) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    T.mildSolution u₀ f t = T.mildSolution u₀ g t := by
  simp only [mildSolution_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  rw [hfg ⟨hs.1, hs.2.trans ht.2⟩]

/-- Continuity of the mild solution `t ↦ T.mildSolution u₀ f t` on `[0, τ]` for continuous forcing
`f` on `[0, τ]`. -/
theorem continuousOn_mildSolution [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (T : C0Semigroup 𝕜 E) {τ : ℝ} (hτ : 0 ≤ τ) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 τ)) (u₀ : E) :
    ContinuousOn (T.mildSolution u₀ f) (Icc 0 τ) := by
  let fExt : ℝ → E := fun s ↦ f (min s τ)
  have hfExt : ContinuousOn fExt (Ici 0) :=
    hf.comp (continuous_id.min continuous_const).continuousOn fun s hs ↦
      ⟨le_min hs hτ, min_le_right s τ⟩
  have hcont := (T.toStronglyContinuousSemigroup.continuousOn_duhamel hfExt u₀).mono
    (fun _ hx ↦ hx.1 : Icc 0 τ ⊆ Ici 0)
  refine hcont.congr fun t ht ↦ ?_
  rw [T.mildSolution_eq_duhamel u₀ f ht.1]
  have h1 : T.mildSolution u₀ f t = T.mildSolution u₀ fExt t :=
    T.mildSolution_congr (fun s hs ↦ by simp [fExt, min_eq_left hs.2]) u₀ ht
  rw [← T.mildSolution_eq_duhamel u₀ f ht.1, h1, T.mildSolution_eq_duhamel u₀ fExt ht.1]

end MildSolution

/-! ### Classical Solutions and Duhamel's Formula -/

section ClassicalSolutions

variable [NormedSpace ℝ E]

/-- `T.IsClassicalSolutionOn u₀ f u s` states that `u` is a classical `C¹` solution of the
inhomogeneous abstract Cauchy problem `u'(t) = A u(t) + f(t)`, `u(0) = u₀` on the set `s ⊆ ℝ`
(typically `s = Set.Icc 0 τ`). -/
def IsClassicalSolutionOn (T : C0Semigroup 𝕜 E) (u₀ : E) (f u : ℝ → E) (s : Set ℝ) : Prop :=
  u 0 = u₀ ∧
    ∃ u' : ℝ → E, ContinuousOn u' s ∧
      ∀ t ∈ s, ∃ ht : u t ∈ T.genDomain,
        HasDerivWithinAt u (u' t) s t ∧ u' t = T.generator ⟨u t, ht⟩ + f t

theorem isClassicalSolutionOn_def (T : C0Semigroup 𝕜 E) (u₀ : E) (f u : ℝ → E) (s : Set ℝ) :
    T.IsClassicalSolutionOn u₀ f u s =
      (u 0 = u₀ ∧
        ∃ u' : ℝ → E, ContinuousOn u' s ∧
          ∀ t ∈ s, ∃ ht : u t ∈ T.genDomain,
            HasDerivWithinAt u (u' t) s t ∧ u' t = T.generator ⟨u t, ht⟩ + f t) := by
  rw [IsClassicalSolutionOn]

theorem isClassicalSolutionOn_iff {T : C0Semigroup 𝕜 E} {u₀ : E} {f u : ℝ → E} {s : Set ℝ} :
    T.IsClassicalSolutionOn u₀ f u s ↔
      u 0 = u₀ ∧
        ∃ u' : ℝ → E, ContinuousOn u' s ∧
          ∀ t ∈ s, ∃ ht : u t ∈ T.genDomain,
            HasDerivWithinAt u (u' t) s t ∧ u' t = T.generator ⟨u t, ht⟩ + f t := by
  rw [IsClassicalSolutionOn]

theorem IsClassicalSolutionOn.apply_zero {T : C0Semigroup 𝕜 E} {u₀ : E} {f u : ℝ → E}
    {s : Set ℝ} (hu : T.IsClassicalSolutionOn u₀ f u s) : u 0 = u₀ :=
  hu.1

theorem IsClassicalSolutionOn.mem_genDomain {T : C0Semigroup 𝕜 E} {u₀ : E} {f u : ℝ → E}
    {s : Set ℝ} (hu : T.IsClassicalSolutionOn u₀ f u s) {t : ℝ} (ht : t ∈ s) :
    u t ∈ T.genDomain := by
  rcases hu.2 with ⟨_, _, hdiff⟩
  exact (hdiff t ht).1

theorem IsClassicalSolutionOn.hasDerivWithinAt {T : C0Semigroup 𝕜 E} {u₀ : E} {f u : ℝ → E}
    {s : Set ℝ} (hu : T.IsClassicalSolutionOn u₀ f u s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt u (T.generator ⟨u t, hu.mem_genDomain ht⟩ + f t) s t := by
  rcases hu.2 with ⟨u', _, hdiff⟩
  rcases hdiff t ht with ⟨ht', hder, heq⟩
  rwa [← heq]

theorem IsClassicalSolutionOn.continuousOn {T : C0Semigroup 𝕜 E} {u₀ : E} {f u : ℝ → E}
    {s : Set ℝ} (hu : T.IsClassicalSolutionOn u₀ f u s) :
    ContinuousOn u s :=
  fun _ ht ↦ (hu.hasDerivWithinAt ht).continuousWithinAt

theorem IsClassicalSolutionOn.mono {T : C0Semigroup 𝕜 E} {u₀ : E} {f u : ℝ → E}
    {s₁ s₂ : Set ℝ} (hu : T.IsClassicalSolutionOn u₀ f u s₂) (hs : s₁ ⊆ s₂) :
    T.IsClassicalSolutionOn u₀ f u s₁ := by
  rcases hu with ⟨h0, u', hu', hdiff⟩
  refine ⟨h0, u', hu'.mono hs, fun t ht ↦ ?_⟩
  rcases hdiff t (hs ht) with ⟨ht', hder, heq⟩
  exact ⟨ht', hder.mono hs, heq⟩

theorem IsClassicalSolutionOn.congr {T : C0Semigroup 𝕜 E} {u₀ : E} {f₁ f₂ u₁ u₂ : ℝ → E}
    {s : Set ℝ} (hu : T.IsClassicalSolutionOn u₀ f₁ u₁ s) (h0 : (0 : ℝ) ∈ s)
    (hf : EqOn f₁ f₂ s) (hu_eq : EqOn u₁ u₂ s) :
    T.IsClassicalSolutionOn u₀ f₂ u₂ s := by
  rcases hu with ⟨hu0, u', hu', hdiff⟩
  refine ⟨(hu_eq h0).symm.trans hu0, u', hu', fun t ht ↦ ?_⟩
  rcases hdiff t ht with ⟨ht', hder, heq⟩
  have ht₂ : u₂ t ∈ T.genDomain := by rwa [← hu_eq ht]
  refine ⟨ht₂, hder.congr (fun r hr ↦ (hu_eq hr).symm) (hu_eq ht).symm, ?_⟩
  rw [heq, hf ht]
  congr 1
  exact congrArg T.generator (Subtype.ext (hu_eq ht))

theorem IsClassicalSolutionOn.add {T : C0Semigroup 𝕜 E} {u₀ v₀ : E} {f g u v : ℝ → E}
    {s : Set ℝ} (hu : T.IsClassicalSolutionOn u₀ f u s)
    (hv : T.IsClassicalSolutionOn v₀ g v s) :
    T.IsClassicalSolutionOn (u₀ + v₀) (f + g) (u + v) s := by
  rcases hu with ⟨hu0, u', hu', hdu⟩
  rcases hv with ⟨hv0, v', hv', hdv⟩
  refine ⟨by simp [hu0, hv0], u' + v', hu'.add hv', fun t ht ↦ ?_⟩
  rcases hdu t ht with ⟨htu, hderu, hequ⟩
  rcases hdv t ht with ⟨htv, hderv, heqv⟩
  refine ⟨T.genDomain.add_mem htu htv, hderu.add hderv, ?_⟩
  have hgen : T.generator ⟨u t + v t, T.genDomain.add_mem htu htv⟩ =
      T.generator ⟨u t, htu⟩ + T.generator ⟨v t, htv⟩ :=
    T.generator.map_add ⟨u t, htu⟩ ⟨v t, htv⟩
  simp only [Pi.add_apply, hequ, heqv, hgen]
  abel

theorem IsClassicalSolutionOn.sub {T : C0Semigroup 𝕜 E} {u₀ v₀ : E} {f g u v : ℝ → E}
    {s : Set ℝ} (hu : T.IsClassicalSolutionOn u₀ f u s)
    (hv : T.IsClassicalSolutionOn v₀ g v s) :
    T.IsClassicalSolutionOn (u₀ - v₀) (f - g) (u - v) s := by
  rcases hu with ⟨hu0, u', hu', hdu⟩
  rcases hv with ⟨hv0, v', hv', hdv⟩
  refine ⟨by simp [hu0, hv0], u' - v', hu'.sub hv', fun t ht ↦ ?_⟩
  rcases hdu t ht with ⟨htu, hderu, hequ⟩
  rcases hdv t ht with ⟨htv, hderv, heqv⟩
  refine ⟨T.genDomain.sub_mem htu htv, hderu.sub hderv, ?_⟩
  have hgen : T.generator ⟨u t - v t, T.genDomain.sub_mem htu htv⟩ =
      T.generator ⟨u t, htu⟩ - T.generator ⟨v t, htv⟩ :=
    T.generator.map_sub ⟨u t, htu⟩ ⟨v t, htv⟩
  simp only [Pi.sub_apply, hequ, heqv, hgen]
  abel

/-- Every homogeneous semigroup orbit from `u₀ ∈ T.genDomain` is a classical solution on `[0, τ]`
for `f = 0`. -/
theorem isClassicalSolutionOn_op [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    (T : C0Semigroup 𝕜 E) {u₀ : E} (hu₀ : u₀ ∈ T.genDomain) (τ : ℝ) :
    T.IsClassicalSolutionOn u₀ 0 (fun t ↦ T.op t u₀) (Icc 0 τ) := by
  refine ⟨T.op_zero_apply u₀, fun t ↦ T.op t (T.generator ⟨u₀, hu₀⟩),
    (T.continuousOn_orbit _).mono Icc_subset_Ici_self, fun t ht ↦ ?_⟩
  refine ⟨T.op_mem_genDomain ht.1 hu₀,
    (T.hasDerivWithinAt_op ⟨u₀, hu₀⟩ ht.1).mono Icc_subset_Ici_self, ?_⟩
  rw [Pi.zero_apply, add_zero, T.generator_op ht.1 ⟨u₀, hu₀⟩]

/-- **Duhamel's formula**: every classical solution `u` of `u'(t) = A u(t) + f(t)`, `u(0) = u₀` on
`[0, τ]` with continuous forcing `f` satisfies `u(t) = T.mildSolution u₀ f t` for every
`t ∈ [0, τ]`. -/
theorem IsClassicalSolutionOn.eq_mildSolution [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    {T : C0Semigroup 𝕜 E} {τ : ℝ} {u₀ : E} {f u : ℝ → E}
    (hf : ContinuousOn f (Icc 0 τ)) (hu : T.IsClassicalSolutionOn u₀ f u (Icc 0 τ))
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    u t = T.mildSolution u₀ f t := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [hu.apply_zero, T.mildSolution_zero_right]
  let g : ℝ → E := fun s ↦ T.op (t - s) (u s)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    T.continuousOn_comp (continuousOn_const.sub continuousOn_id)
      (fun _ hs ↦ sub_nonneg.mpr hs.2)
      (hu.continuousOn.mono (Icc_subset_Icc_right ht.2))
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g (T.op (t - s) (f s)) s := fun s hs ↦ by
    have hs_mem : s ∈ Icc 0 τ := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hts_pos : 0 < t - s := sub_pos.mpr hs.2
    have hdu : HasDerivAt u (T.generator ⟨u s, hu.mem_genDomain hs_mem⟩ + f s) s :=
      (hu.hasDerivWithinAt hs_mem).hasDerivAt
        (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2))
    have hdu_slope :
        Tendsto (fun r ↦ (r - s)⁻¹ • (u r - u s)) (𝓝[≠] s)
          (𝓝 (T.generator ⟨u s, hu.mem_genDomain hs_mem⟩ + f s)) :=
      (hasDerivAt_iff_tendsto_slope.mp hdu).congr fun r ↦ slope_def_module u s r
    have hts_tendsto : Tendsto (fun r ↦ t - r) (𝓝[≠] s) (𝓝 (t - s)) :=
      ((continuous_const.sub continuous_id).continuousAt (x := s)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hpair_mem : (t - s, T.generator ⟨u s, hu.mem_genDomain hs_mem⟩ + f s) ∈
        Ici (0 : ℝ) ×ˢ (univ : Set E) := ⟨hts_pos.le, trivial⟩
    have hpair_nhds : Ici (0 : ℝ) ×ˢ (univ : Set E) ∈
        𝓝 (t - s, T.generator ⟨u s, hu.mem_genDomain hs_mem⟩ + f s) := by
      rw [nhds_prod_eq]
      exact prod_mem_prod (Ici_mem_nhds hts_pos) univ_mem
    have hterm1 :
        Tendsto (fun r ↦ T.op (t - r) ((r - s)⁻¹ • (u r - u s))) (𝓝[≠] s)
          (𝓝 (T.op (t - s) (T.generator ⟨u s, hu.mem_genDomain hs_mem⟩ + f s))) :=
      ((T.continuousOn_apply _ hpair_mem).continuousAt hpair_nhds).tendsto.comp
        (hts_tendsto.prodMk_nhds hdu_slope)
    have horbit_deriv : HasDerivAt (fun r ↦ T.op (t - r) (u s))
        (-T.op (t - s) (T.generator ⟨u s, hu.mem_genDomain hs_mem⟩)) s := by
      have h1 : HasDerivAt (fun τ' ↦ T.op τ' (u s))
          (T.op (t - s) (T.generator ⟨u s, hu.mem_genDomain hs_mem⟩)) (t - s) :=
        (T.hasDerivWithinAt_op ⟨u s, hu.mem_genDomain hs_mem⟩ hts_pos.le).hasDerivAt
          (Ici_mem_nhds hts_pos)
      have h2 : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s :=
        (hasDerivAt_const s t).sub (hasDerivAt_id s) |>.congr_deriv (by ring)
      have h3 : HasDerivAt (fun r ↦ T.op (t - r) (u s))
          ((-1 : ℝ) • T.op (t - s) (T.generator ⟨u s, hu.mem_genDomain hs_mem⟩)) s :=
        h1.scomp s h2
      simpa using h3
    have hterm2 :
        Tendsto (fun r ↦ (r - s)⁻¹ • (T.op (t - r) (u s) - T.op (t - s) (u s))) (𝓝[≠] s)
          (𝓝 (-T.op (t - s) (T.generator ⟨u s, hu.mem_genDomain hs_mem⟩))) :=
      (hasDerivAt_iff_tendsto_slope.mp horbit_deriv).congr fun r ↦
        slope_def_module (fun r ↦ T.op (t - r) (u s)) s r
    rw [hasDerivAt_iff_tendsto_slope]
    have hsum := hterm1.add hterm2
    have hlim :
        T.op (t - s) (T.generator ⟨u s, hu.mem_genDomain hs_mem⟩ + f s) +
          (-T.op (t - s) (T.generator ⟨u s, hu.mem_genDomain hs_mem⟩)) =
            T.op (t - s) (f s) := by
      rw [(T.op (t - s)).map_add]
      abel
    rw [hlim] at hsum
    refine hsum.congr fun r ↦ ?_
    have hsmul : T.op (t - r) ((r - s)⁻¹ • (u r - u s)) =
        (r - s)⁻¹ • T.op (t - r) (u r - u s) :=
      ((T.op (t - r)).restrictScalars ℝ).map_smul _ _
    rw [slope_def_module, hsmul, ← smul_add, (T.op (t - r)).map_sub]
    dsimp only [g]
    congr 1
    abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hg_cont hg_deriv
    (T.intervalIntegrable_convolution_integrand hf ht)
  simp only [g, sub_self, T.op_zero_apply, sub_zero, hu.apply_zero] at hftc
  rw [T.mildSolution_apply, hftc]
  abel

/-- **Uniqueness of classical solutions** on `[0, τ]` (without requiring continuity of `f`): any
two classical solutions with the same initial datum and forcing coincide on `[0, τ]`. -/
theorem IsClassicalSolutionOn.unique [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    {T : C0Semigroup 𝕜 E} {τ : ℝ} {u₀ : E} {f u v : ℝ → E}
    (hu : T.IsClassicalSolutionOn u₀ f u (Icc 0 τ))
    (hv : T.IsClassicalSolutionOn u₀ f v (Icc 0 τ)) :
    EqOn u v (Icc 0 τ) := fun t ht ↦ by
  have hsub := hu.sub hv
  rw [sub_self, sub_self] at hsub
  have h0cont : ContinuousOn (0 : ℝ → E) (Icc 0 τ) := continuousOn_const
  have heq := hsub.eq_mildSolution h0cont ht
  rw [T.mildSolution_zero_zero] at heq
  exact sub_eq_zero.mp heq

end ClassicalSolutions

/-! ### Continuous Dependence and Grönwall Stability -/

section Stability

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Exponential growth bound for the mild solution operator `T.mildSolution u₀ f`. -/
theorem norm_mildSolution_le (T : C0Semigroup 𝕜 E) {M ω τ : ℝ}
    (hb : T.HasGrowthBound M ω) {f : ℝ → E} (hf : ContinuousOn f (Icc 0 τ))
    (u₀ : E) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ‖T.mildSolution u₀ f t‖ ≤
      M * Real.exp (ω * t) * ‖u₀‖ +
        M * ∫ s in (0 : ℝ)..t, Real.exp (ω * (t - s)) * ‖f s‖ := by
  have hM : 0 ≤ M := by
    have h0 := hb.norm_op_le le_rfl
    rw [mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  rw [T.mildSolution_apply]
  have h1 : ‖T.op t u₀‖ ≤ M * Real.exp (ω * t) * ‖u₀‖ := hb.norm_op_apply_le ht.1 u₀
  have h2 : ‖∫ s in (0 : ℝ)..t, T.op (t - s) (f s)‖ ≤
      ∫ s in (0 : ℝ)..t, M * (Real.exp (ω * (t - s)) * ‖f s‖) := by
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (μ := volume) ht.1
      (f := fun s ↦ T.op (t - s) (f s))
    have hexp_cont : ContinuousOn (fun s ↦ Real.exp (ω * (t - s))) (Icc 0 t) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
    have hdom_cont : ContinuousOn (fun s ↦ M * (Real.exp (ω * (t - s)) * ‖f s‖)) (Icc 0 t) :=
      continuousOn_const.mul (hexp_cont.mul (hf.mono (Icc_subset_Icc_right ht.2)).norm)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
      ((T.continuousOn_convolution_integrand hf ht).norm.intervalIntegrable_of_Icc ht.1)
      (hdom_cont.intervalIntegrable_of_Icc ht.1) fun s hs ↦ by
        simpa [mul_assoc] using hb.norm_op_apply_le (sub_nonneg.mpr hs.2) (f s)
    exact hnorm_le.trans hmono
  rw [intervalIntegral.integral_const_mul] at h2
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Continuous dependence of mild solutions on initial data and forcing on `[0, τ]`. -/
theorem norm_mildSolution_sub_le (T : C0Semigroup 𝕜 E) {M ω τ : ℝ}
    (hb : T.HasGrowthBound M ω) {f g : ℝ → E}
    (hf : ContinuousOn f (Icc 0 τ)) (hg : ContinuousOn g (Icc 0 τ))
    (u₀ v₀ : E) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ‖T.mildSolution u₀ f t - T.mildSolution v₀ g t‖ ≤
      M * Real.exp (ω * t) * ‖u₀ - v₀‖ +
        M * ∫ s in (0 : ℝ)..t, Real.exp (ω * (t - s)) * ‖f s - g s‖ := by
  rw [← T.mildSolution_sub hf hg u₀ v₀ ht]
  simpa [Pi.sub_apply] using T.norm_mildSolution_le hb (hf.sub hg) (u₀ - v₀) ht

/-- Continuous dependence of classical solutions on initial data and continuous forcing. -/
theorem IsClassicalSolutionOn.norm_sub_le [IsScalarTower ℝ 𝕜 E]
    {T : C0Semigroup 𝕜 E} {M ω τ : ℝ} (hb : T.HasGrowthBound M ω)
    {u₀ v₀ : E} {f g u v : ℝ → E}
    (hf : ContinuousOn f (Icc 0 τ)) (hg : ContinuousOn g (Icc 0 τ))
    (hu : T.IsClassicalSolutionOn u₀ f u (Icc 0 τ))
    (hv : T.IsClassicalSolutionOn v₀ g v (Icc 0 τ))
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ‖u t - v t‖ ≤
      M * Real.exp (ω * t) * ‖u₀ - v₀‖ +
        M * ∫ s in (0 : ℝ)..t, Real.exp (ω * (t - s)) * ‖f s - g s‖ := by
  rw [hu.eq_mildSolution hf ht, hv.eq_mildSolution hg ht]
  exact T.norm_mildSolution_sub_le hb hf hg u₀ v₀ ht

/-- **Grönwall stability for Lipschitz semilinear mild solutions**: if `F : ℝ → E → E` is
`L`-Lipschitz in its state variable on `[0, τ]` and `u, v` are continuous mild solutions of
`u'(t) = A u(t) + F(t, u(t))`, then
`‖u t - v t‖ ≤ M * Real.exp ((ω + M * L) * t) * ‖u₀ - v₀‖` for all `t ∈ [0, τ]`. -/
theorem norm_sub_le_of_lipschitz_mildSolution (T : C0Semigroup 𝕜 E) {M ω τ L : ℝ}
    (hb : T.HasGrowthBound M ω) (hL : 0 ≤ L) {F : ℝ → E → E}
    (hFlip : ∀ s ∈ Icc 0 τ, ∀ x y : E, ‖F s x - F s y‖ ≤ L * ‖x - y‖)
    {u₀ v₀ : E} {u v : ℝ → E}
    (hu_cont : ContinuousOn u (Icc 0 τ)) (hv_cont : ContinuousOn v (Icc 0 τ))
    (hFu : ContinuousOn (fun s ↦ F s (u s)) (Icc 0 τ))
    (hFv : ContinuousOn (fun s ↦ F s (v s)) (Icc 0 τ))
    (hu : ∀ t ∈ Icc 0 τ, u t = T.mildSolution u₀ (fun s ↦ F s (u s)) t)
    (hv : ∀ t ∈ Icc 0 τ, v t = T.mildSolution v₀ (fun s ↦ F s (v s)) t)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ‖u t - v t‖ ≤ M * Real.exp ((ω + M * L) * t) * ‖u₀ - v₀‖ := by
  have hM : 0 ≤ M := by
    have h0 := hb.norm_op_le le_rfl
    rw [mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-ω * s) * ‖u s - v s‖
  have hφ_cont : ContinuousOn φ (Icc 0 τ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hu_cont.sub hv_cont).norm
  have hgron : ∀ r ∈ Icc 0 τ, φ r ≤ M * ‖u₀ - v₀‖ + (M * L) * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    have hsub := T.norm_mildSolution_sub_le hb hFu hFv u₀ v₀ hr
    rw [← hu r hr, ← hv r hr] at hsub
    have hmul := mul_le_mul_of_nonneg_left hsub (Real.exp_nonneg (-ω * r))
    have hlin : Real.exp (-ω * r) * (M * Real.exp (ω * r) * ‖u₀ - v₀‖) = M * ‖u₀ - v₀‖ := by
      have hexp : Real.exp (-ω * r) * Real.exp (ω * r) = 1 := by
        rw [← Real.exp_add]
        simp
      calc Real.exp (-ω * r) * (M * Real.exp (ω * r) * ‖u₀ - v₀‖)
          = M * (Real.exp (-ω * r) * Real.exp (ω * r)) * ‖u₀ - v₀‖ := by ring
        _ = M * ‖u₀ - v₀‖ := by rw [hexp, mul_one]
    have hint_le :
        Real.exp (-ω * r) *
            (M * ∫ s in (0 : ℝ)..r, Real.exp (ω * (r - s)) * ‖F s (u s) - F s (v s)‖) ≤
          (M * L) * ∫ s in (0 : ℝ)..r, φ s := by
      have hconst :
          Real.exp (-ω * r) *
              (M * ∫ s in (0 : ℝ)..r, Real.exp (ω * (r - s)) * ‖F s (u s) - F s (v s)‖) =
            M * ∫ s in (0 : ℝ)..r,
              Real.exp (-ω * s) * ‖F s (u s) - F s (v s)‖ := by
        rw [← mul_assoc, mul_comm (Real.exp (-ω * r)) M, mul_assoc,
          ← intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hexp : Real.exp (-ω * r) * Real.exp (ω * (r - s)) = Real.exp (-ω * s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← mul_assoc, hexp]
      rw [hconst, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hM
      rw [← intervalIntegral.integral_const_mul]
      have h1_int : IntervalIntegrable
          (fun s ↦ Real.exp (-ω * s) * ‖F s (u s) - F s (v s)‖) volume 0 r :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          ((hFu.sub hFv).norm.mono (Icc_subset_Icc_right hr.2))).intervalIntegrable_of_Icc hr.1
      have h2_cont : ContinuousOn (fun s ↦ L * φ s) (Icc 0 r) :=
        continuousOn_const.mul (hφ_cont.mono (Icc_subset_Icc_right hr.2))
      have h2_int : IntervalIntegrable (fun s ↦ L * φ s) volume 0 r :=
        h2_cont.intervalIntegrable_of_Icc hr.1
      refine intervalIntegral.integral_mono_on hr.1 h1_int h2_int fun s hs ↦ ?_
      have hs_mem : s ∈ Icc 0 τ := ⟨hs.1, hs.2.trans hr.2⟩
      have hstep : Real.exp (-ω * s) * ‖F s (u s) - F s (v s)‖ ≤
          Real.exp (-ω * s) * (L * ‖u s - v s‖) :=
        mul_le_mul_of_nonneg_left (hFlip s hs_mem (u s) (v s)) (Real.exp_nonneg _)
      calc Real.exp (-ω * s) * ‖F s (u s) - F s (v s)‖
          ≤ Real.exp (-ω * s) * (L * ‖u s - v s‖) := hstep
        _ = L * φ s := by dsimp only [φ]; ring
    calc φ r
        ≤ Real.exp (-ω * r) * (M * Real.exp (ω * r) * ‖u₀ - v₀‖ +
            M * ∫ s in (0 : ℝ)..r, Real.exp (ω * (r - s)) * ‖F s (u s) - F s (v s)‖) := hmul
      _ = M * ‖u₀ - v₀‖ + Real.exp (-ω * r) *
            (M * ∫ s in (0 : ℝ)..r, Real.exp (ω * (r - s)) * ‖F s (u s) - F s (v s)‖) := by
          rw [mul_add, hlin]
      _ ≤ M * ‖u₀ - v₀‖ + (M * L) * ∫ s in (0 : ℝ)..r, φ s := add_le_add_right hint_le _
  have hbound := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont (mul_nonneg hM hL) hgron t ht
  rw [sub_zero] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg (ω * t))
  have hlhs : Real.exp (ω * t) * φ t = ‖u t - v t‖ := by
    dsimp only [φ]
    rw [← mul_assoc, ← Real.exp_add]
    simp
  have hrhs :
      Real.exp (ω * t) * (M * ‖u₀ - v₀‖ * Real.exp (M * L * t)) =
        M * Real.exp ((ω + M * L) * t) * ‖u₀ - v₀‖ := by
    have hexp : Real.exp (ω * t) * Real.exp (M * L * t) = Real.exp ((ω + M * L) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (ω * t) * (M * ‖u₀ - v₀‖ * Real.exp (M * L * t))
        = M * (Real.exp (ω * t) * Real.exp (M * L * t)) * ‖u₀ - v₀‖ := by ring
      _ = M * Real.exp ((ω + M * L) * t) * ‖u₀ - v₀‖ := by rw [hexp]
  rwa [hlhs, hrhs] at hmul

/-- **Uniqueness for Lipschitz semilinear mild solutions** on `[0, τ]`. -/
theorem eqOn_of_lipschitz_mildSolution (T : C0Semigroup 𝕜 E) {τ L : ℝ}
    (hL : 0 ≤ L) {F : ℝ → E → E}
    (hFlip : ∀ s ∈ Icc 0 τ, ∀ x y : E, ‖F s x - F s y‖ ≤ L * ‖x - y‖)
    {u₀ : E} {u v : ℝ → E}
    (hu_cont : ContinuousOn u (Icc 0 τ)) (hv_cont : ContinuousOn v (Icc 0 τ))
    (hFu : ContinuousOn (fun s ↦ F s (u s)) (Icc 0 τ))
    (hFv : ContinuousOn (fun s ↦ F s (v s)) (Icc 0 τ))
    (hu : ∀ t ∈ Icc 0 τ, u t = T.mildSolution u₀ (fun s ↦ F s (u s)) t)
    (hv : ∀ t ∈ Icc 0 τ, v t = T.mildSolution u₀ (fun s ↦ F s (v s)) t) :
    EqOn u v (Icc 0 τ) := by
  obtain ⟨M, ω, _, hb⟩ := T.exists_growthBound
  intro t ht
  have hle := T.norm_sub_le_of_lipschitz_mildSolution hb hL hFlip hu_cont hv_cont hFu hFv hu hv ht
  rw [sub_self, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- **Grönwall stability for autonomous Lipschitz semilinear perturbations `F : E → E`**:
continuity of `F ∘ u` and `F ∘ v` is deduced automatically from global `L`-Lipschitzness. -/
theorem norm_sub_le_of_autonomous_lipschitz_mildSolution (T : C0Semigroup 𝕜 E) {M ω τ L : ℝ}
    (hb : T.HasGrowthBound M ω) (hL : 0 ≤ L) {F : E → E}
    (hFlip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖)
    {u₀ v₀ : E} {u v : ℝ → E}
    (hu_cont : ContinuousOn u (Icc 0 τ)) (hv_cont : ContinuousOn v (Icc 0 τ))
    (hu : ∀ t ∈ Icc 0 τ, u t = T.mildSolution u₀ (fun s ↦ F (u s)) t)
    (hv : ∀ t ∈ Icc 0 τ, v t = T.mildSolution v₀ (fun s ↦ F (v s)) t)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ‖u t - v t‖ ≤ M * Real.exp ((ω + M * L) * t) * ‖u₀ - v₀‖ := by
  have hFcont : Continuous F := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    exact hFlip x y
  exact T.norm_sub_le_of_lipschitz_mildSolution hb hL (fun _ _ ↦ hFlip) hu_cont hv_cont
    (hFcont.comp_continuousOn hu_cont) (hFcont.comp_continuousOn hv_cont) hu hv ht

end Stability

/-! ### Classical Solvability for `u₀ ∈ D(A)` and `f ∈ C¹([0, τ], E)` -/

section ClassicalSolvability

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

omit [IsScalarTower ℝ 𝕜 E] in
private lemma fubini_triangle_sum (T : C0Semigroup 𝕜 E) {τ : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 τ)) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    (∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..(t - u), T.op u (g s)) =
      ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..(t - s), T.op u (g s) := by
  let G : ℝ × ℝ → E := fun p ↦ T.op p.1 (g p.2)
  have hG_cont : ContinuousOn G (Icc 0 t ×ˢ Icc 0 t) :=
    T.continuousOn_comp continuousOn_fst (fun p hp ↦ hp.1.1)
      ((hg.mono (Icc_subset_Icc_right ht.2)).comp continuousOn_snd (fun _ hp ↦ hp.2))
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ≤ t}
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet
  have hG_int : IntegrableOn G (Ioc 0 t ×ˢ Ioc 0 t) (volume.prod volume) :=
    (hG_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hH_int : Integrable (Function.uncurry fun u s ↦ S.indicator G (u, s))
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
    rw [Measure.prod_restrict]
    exact hG_int.indicator hS_meas
  have hswap := MeasureTheory.integral_integral_swap (f := fun u s ↦ S.indicator G (u, s)) hH_int
  have hlhs :
      (∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..(t - u), T.op u (g s)) =
        ∫ u in Ioc 0 t, ∫ s in Ioc 0 t, S.indicator G (u, s) := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2)]
    have hset : Ioc 0 (t - u) = Ioc 0 t ∩ {s : ℝ | u + s ≤ t} := by
      ext s
      simp only [mem_Ioc, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro ⟨hs1, hs2⟩
        exact ⟨⟨hs1, by linarith [hu.1]⟩, by linarith⟩
      · intro ⟨⟨hs1, _⟩, hle⟩
        exact ⟨hs1, by linarith⟩
    have hmeas : MeasurableSet {s : ℝ | u + s ≤ t} :=
      (isClosed_le (continuous_const.add continuous_id) continuous_const).measurableSet
    rw [hset, ← setIntegral_indicator hmeas]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    by_cases h : u + s ≤ t
    · simp [S, G, h]
    · simp [S, G, h]
  have hrhs :
      (∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..(t - s), T.op u (g s)) =
        ∫ s in Ioc 0 t, ∫ u in Ioc 0 t, S.indicator G (u, s) := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2)]
    have hset : Ioc 0 (t - s) = Ioc 0 t ∩ {u : ℝ | u + s ≤ t} := by
      ext u
      simp only [mem_Ioc, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro ⟨hu1, hu2⟩
        exact ⟨⟨hu1, by linarith [hs.1]⟩, by linarith⟩
      · intro ⟨⟨hu1, _⟩, hle⟩
        exact ⟨hu1, by linarith⟩
    have hmeas : MeasurableSet {u : ℝ | u + s ≤ t} :=
      (isClosed_le (continuous_id.add continuous_const) continuous_const).measurableSet
    rw [hset, ← setIntegral_indicator hmeas]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    by_cases h : u + s ≤ t
    · simp [S, G, h]
    · simp [S, G, h]
  rw [hlhs, hrhs]
  exact hswap

omit [IsScalarTower ℝ 𝕜 E] in
private lemma fubini_triangle_le (T : C0Semigroup 𝕜 E) {τ : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 τ)) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    (∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, T.op (r - s) (g s)) =
      ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..(t - s), T.op u (g s) := by
  let G : ℝ × ℝ → E := fun p ↦ T.op (max (p.1 - p.2) 0) (g p.2)
  have hG_cont : ContinuousOn G (Icc 0 t ×ˢ Icc 0 t) :=
    T.continuousOn_comp
      ((continuous_fst.sub continuous_snd).max continuous_const).continuousOn
      (fun _ _ ↦ le_max_right _ _)
      ((hg.mono (Icc_subset_Icc_right ht.2)).comp continuousOn_snd (fun _ hp ↦ hp.2))
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS_meas : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hG_int : IntegrableOn G (Ioc 0 t ×ˢ Ioc 0 t) (volume.prod volume) :=
    (hG_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hH_int : Integrable (Function.uncurry fun r s ↦ S.indicator G (r, s))
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
    rw [Measure.prod_restrict]
    exact hG_int.indicator hS_meas
  have hswap := MeasureTheory.integral_integral_swap (f := fun r s ↦ S.indicator G (r, s)) hH_int
  have hlhs :
      (∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, T.op (r - s) (g s)) =
        ∫ r in Ioc 0 t, ∫ s in Ioc 0 t, S.indicator G (r, s) := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [intervalIntegral.integral_of_le hr.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hset : Ioo 0 r = Ioc 0 t ∩ {s : ℝ | s < r} := by
      ext s
      simp only [mem_Ioo, mem_inter_iff, mem_Ioc, mem_ofPred_eq]
      constructor
      · intro ⟨hs1, hs2⟩
        exact ⟨⟨hs1, hs2.le.trans hr.2⟩, hs2⟩
      · intro ⟨⟨hs1, _⟩, hlt⟩
        exact ⟨hs1, hlt⟩
    have hmeas : MeasurableSet {s : ℝ | s < r} :=
      (isOpen_lt continuous_id continuous_const).measurableSet
    rw [hset, ← setIntegral_indicator hmeas]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    by_cases h : s < r
    · simp [S, G, h, max_eq_left (sub_nonneg.mpr h.le)]
    · simp [S, G, h]
  have hrhs :
      (∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..(t - s), T.op u (g s)) =
        ∫ s in Ioc 0 t, ∫ r in Ioc 0 t, S.indicator G (r, s) := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsub :
        (∫ u in (0 : ℝ)..(t - s), T.op u (g s)) =
          ∫ r in s..t, T.op (r - s) (g s) := by
      simpa [sub_self] using
        (intervalIntegral.integral_comp_sub_right (fun u ↦ T.op u (g s)) s (a := s) (b := t)).symm
    rw [hsub, intervalIntegral.integral_of_le hs.2]
    have hset : Ioc s t = Ioc 0 t ∩ {r : ℝ | s < r} := by
      ext r
      simp only [mem_Ioc, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro ⟨hr1, hr2⟩
        exact ⟨⟨hs.1.trans hr1, hr2⟩, hr1⟩
      · intro ⟨⟨_, hr2⟩, hlt⟩
        exact ⟨hlt, hr2⟩
    have hmeas : MeasurableSet {r : ℝ | s < r} :=
      (isOpen_lt continuous_const continuous_id).measurableSet
    rw [hset, ← setIntegral_indicator hmeas]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    by_cases h : s < r
    · simp [S, G, h, max_eq_left (sub_nonneg.mpr h.le)]
    · simp [S, G, h]
  rw [hlhs, hrhs]
  exact hswap

omit [IsScalarTower ℝ 𝕜 E] in
private lemma continuousOn_inner_orbit_integral (T : C0Semigroup 𝕜 E) {τ : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 τ)) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..(t - s), T.op u (g s)) (Icc 0 t) := by
  have ht0 : 0 ≤ t := ht.1
  obtain ⟨M, ω, _, hb⟩ := T.exists_growthBound
  have hM : 0 ≤ M := by
    have h0 := hb.norm_op_le le_rfl
    rw [mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  set C : ℝ := M * Real.exp (max ω 0 * t)
  have hC_nonneg : 0 ≤ C := mul_nonneg hM (Real.exp_nonneg _)
  have hbound_op : ∀ {r : ℝ}, 0 ≤ r → r ≤ t → ‖T.op r‖ ≤ C := fun {r} hr0 hrt ↦ by
    have h1 := hb.norm_op_le hr0
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
    calc ω * r ≤ max ω 0 * r := mul_le_mul_of_nonneg_right (le_max_left ω 0) hr0
      _ ≤ max ω 0 * t := mul_le_mul_of_nonneg_left hrt (le_max_right ω 0)
  intro s₀ hs₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hg_cont : ContinuousWithinAt g (Icc 0 t) s₀ :=
    (hg.mono (Icc_subset_Icc_right ht.2)) s₀ hs₀
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hg_cont
    (ε / (2 * (C * t + 1))) (by positivity)
  set δ₂ : ℝ := ε / (2 * (C * ‖g s₀‖ + 1))
  have hδ₂_pos : 0 < δ₂ := by positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun s hs hdist ↦ ?_⟩
  have hdist₁ : dist s s₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist₂ : dist s s₀ < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
  have hg_diff : ‖g s - g s₀‖ < ε / (2 * (C * t + 1)) := by
    simpa [dist_eq_norm] using hδ₁ hs hdist₁
  have hint_s : IntervalIntegrable (fun u ↦ T.op u (g s)) volume 0 (t - s) :=
    ((T.continuousOn_orbit (g s)).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      (sub_nonneg.mpr hs.2)
  have hint_s0 : IntervalIntegrable (fun u ↦ T.op u (g s₀)) volume 0 (t - s) :=
    ((T.continuousOn_orbit (g s₀)).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      (sub_nonneg.mpr hs.2)
  have hint_s0_full : IntervalIntegrable (fun u ↦ T.op u (g s₀)) volume (t - s₀) (t - s) := by
    refine ((T.continuousOn_orbit (g s₀)).mono ?_).intervalIntegrable
    intro u hu
    rw [Set.mem_uIcc] at hu
    rcases hu with ⟨hu1, _⟩ | ⟨hu1, _⟩
    · exact (sub_nonneg.mpr hs₀.2).trans hu1
    · exact (sub_nonneg.mpr hs.2).trans hu1
  have hsplit :
      (∫ u in (0 : ℝ)..(t - s), T.op u (g s)) - (∫ u in (0 : ℝ)..(t - s₀), T.op u (g s₀)) =
        (∫ u in (0 : ℝ)..(t - s), T.op u (g s - g s₀)) +
          ∫ u in (t - s₀)..(t - s), T.op u (g s₀) := by
    have hsub_int :
        (∫ u in (0 : ℝ)..(t - s), T.op u (g s)) - (∫ u in (0 : ℝ)..(t - s), T.op u (g s₀)) =
          ∫ u in (0 : ℝ)..(t - s), T.op u (g s - g s₀) := by
      rw [← intervalIntegral.integral_sub hint_s hint_s0]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [(T.op u).map_sub]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (((T.continuousOn_orbit (g s₀)).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
        (sub_nonneg.mpr hs₀.2))
      hint_s0_full
    rw [← hsub_int, ← hadd]
    abel
  have hnorm1 : ‖∫ u in (0 : ℝ)..(t - s), T.op u (g s - g s₀)‖ < ε / 2 := by
    have hle : ‖∫ u in (0 : ℝ)..(t - s), T.op u (g s - g s₀)‖ ≤
        (C * ‖g s - g s₀‖) * |(t - s) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
        rw [Set.uIoc_of_le (sub_nonneg.mpr hs.2)] at hu
        have hu_le : u ≤ t := hu.2.trans (by linarith [hs.1])
        exact ((T.op u).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hbound_op hu.1.le hu_le) (norm_nonneg _))
    have habs : |(t - s) - 0| ≤ t := by
      rw [sub_zero, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      linarith [hs.1]
    have hpos : 0 < C * t + 1 := by positivity
    calc ‖∫ u in (0 : ℝ)..(t - s), T.op u (g s - g s₀)‖
        ≤ (C * ‖g s - g s₀‖) * t :=
          hle.trans (mul_le_mul_of_nonneg_left habs (mul_nonneg hC_nonneg (norm_nonneg _)))
      _ = (C * t) * ‖g s - g s₀‖ := by ring
      _ ≤ (C * t + 1) * ‖g s - g s₀‖ := by nlinarith [norm_nonneg (g s - g s₀)]
      _ < (C * t + 1) * (ε / (2 * (C * t + 1))) := mul_lt_mul_of_pos_left hg_diff hpos
      _ = ε / 2 := by field_simp
  have hnorm2 : ‖∫ u in (t - s₀)..(t - s), T.op u (g s₀)‖ < ε / 2 := by
    have hle : ‖∫ u in (t - s₀)..(t - s), T.op u (g s₀)‖ ≤
        (C * ‖g s₀‖) * |(t - s) - (t - s₀)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
        have hu_mem : u ∈ Icc 0 t := by
          have := Set.uIoc_subset_uIcc hu
          rw [Set.mem_uIcc] at this
          rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨(sub_nonneg.mpr hs₀.2).trans h1, h2.trans (by linarith [hs.1])⟩
          · exact ⟨(sub_nonneg.mpr hs.2).trans h1, h2.trans (by linarith [hs₀.1])⟩
        exact ((T.op u).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hbound_op hu_mem.1 hu_mem.2) (norm_nonneg _))
    have habs : |(t - s) - (t - s₀)| = dist s s₀ := by
      rw [Real.dist_eq]
      have : (t - s) - (t - s₀) = -(s - s₀) := by ring
      rw [this, abs_neg]
    rw [habs] at hle
    calc ‖∫ u in (t - s₀)..(t - s), T.op u (g s₀)‖
        ≤ (C * ‖g s₀‖) * dist s s₀ := hle
      _ ≤ (C * ‖g s₀‖ + 1) * dist s s₀ := by nlinarith [dist_nonneg (x := s) (y := s₀)]
      _ < (C * ‖g s₀‖ + 1) * δ₂ := mul_lt_mul_of_pos_left hdist₂ (by positivity)
      _ = ε / 2 := by dsimp only [δ₂]; field_simp
  rw [dist_eq_norm, hsplit]
  calc ‖(∫ u in (0 : ℝ)..(t - s), T.op u (g s - g s₀)) +
          ∫ u in (t - s₀)..(t - s), T.op u (g s₀)‖
      ≤ ‖∫ u in (0 : ℝ)..(t - s), T.op u (g s - g s₀)‖ +
          ‖∫ u in (t - s₀)..(t - s), T.op u (g s₀)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hnorm1 hnorm2
    _ = ε := add_halves ε

/-- **Classical solvability for `C¹` forcing**: if `u₀ ∈ T.genDomain` and `f` is continuously
differentiable on `[0, τ]` (with derivative `f'` continuous on `[0, τ]`), then the mild solution
`T.mildSolution u₀ f` is a classical solution of `u'(t) = A u(t) + f(t)`, `u(0) = u₀` on
`[0, τ]`. -/
theorem isClassicalSolutionOn_mildSolution (T : C0Semigroup 𝕜 E) {τ : ℝ} (hτ : 0 ≤ τ)
    {u₀ : E} (hu₀ : u₀ ∈ T.genDomain) {f f' : ℝ → E}
    (hf' : ContinuousOn f' (Icc 0 τ))
    (hf_deriv : ∀ t ∈ Icc 0 τ, HasDerivWithinAt f (f' t) (Icc 0 τ) t) :
    T.IsClassicalSolutionOn u₀ f (T.mildSolution u₀ f) (Icc 0 τ) := by
  have hf_cont : ContinuousOn f (Icc 0 τ) := fun t ht ↦ (hf_deriv t ht).continuousWithinAt
  -- Reduce to `u₀ = 0` by adding the homogeneous classical solution `t ↦ T.op t u₀`.
  let v : ℝ → E := fun t ↦ ∫ s in (0 : ℝ)..t, T.op (t - s) (f s)
  let w : ℝ → E := T.mildSolution (f 0) f'
  have hw_cont : ContinuousOn w (Icc 0 τ) := T.continuousOn_mildSolution hτ hf' (f 0)
  have hftc_f : ∀ r ∈ Icc 0 τ, f r = f 0 + ∫ s in (0 : ℝ)..r, f' s := fun r hr ↦ by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (hf_cont.mono (Icc_subset_Icc_right hr.2))
      (fun x hx ↦ (hf_deriv x ⟨hx.1.le, hx.2.le.trans hr.2⟩).hasDerivAt
        (Icc_mem_nhds hx.1 (lt_of_lt_of_le hx.2 hr.2)))
      ((hf'.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
    exact eq_add_of_sub_eq' h.symm
  have hv_eq_double : ∀ t ∈ Icc 0 τ,
      v t = (∫ u in (0 : ℝ)..t, T.op u (f 0)) +
        ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..(t - s), T.op u (f' s) := fun t ht ↦ by
    have hrev : v t = ∫ u in (0 : ℝ)..t, T.op u (f (t - u)) := by
      simpa [v, sub_self, sub_zero] using
        intervalIntegral.integral_comp_sub_left (fun u ↦ T.op u (f (t - u))) t
          (a := (0 : ℝ)) (b := t)
    rw [hrev]
    have hsplit_u :
        (∫ u in (0 : ℝ)..t, T.op u (f (t - u))) =
          (∫ u in (0 : ℝ)..t, T.op u (f 0)) +
            ∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..(t - u), T.op u (f' s) := by
      have hcongr :
          (∫ u in (0 : ℝ)..t, T.op u (f (t - u))) =
            ∫ u in (0 : ℝ)..t,
              (T.op u (f 0) + ∫ s in (0 : ℝ)..(t - u), T.op u (f' s)) := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le ht.1] at hu
        have htu : t - u ∈ Icc 0 τ := ⟨sub_nonneg.mpr hu.2, by linarith [hu.1, ht.2]⟩
        rw [hftc_f (t - u) htu, (T.op u).map_add]
        congr 1
        have hint : IntervalIntegrable f' volume 0 (t - u) :=
          (hf'.mono (Icc_subset_Icc_right htu.2)).intervalIntegrable_of_Icc htu.1
        exact (((T.op u).restrictScalars ℝ).intervalIntegral_comp_comm hint).symm
      rw [hcongr]
      have h1_int : IntervalIntegrable (fun u ↦ T.op u (f 0)) volume 0 t :=
        ((T.continuousOn_orbit (f 0)).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1
      have h2_int : IntervalIntegrable
          (fun u ↦ ∫ s in (0 : ℝ)..(t - u), T.op u (f' s)) volume 0 t := by
        have hcongr2 : EqOn (fun u ↦ ∫ s in (0 : ℝ)..(t - u), T.op u (f' s))
            (fun u ↦ T.op u (f (t - u)) - T.op u (f 0)) (Icc 0 t) := fun u hu ↦ by
          dsimp only
          have htu : t - u ∈ Icc 0 τ := ⟨sub_nonneg.mpr hu.2, by linarith [hu.1, ht.2]⟩
          have hint : IntervalIntegrable f' volume 0 (t - u) :=
            (hf'.mono (Icc_subset_Icc_right htu.2)).intervalIntegrable_of_Icc htu.1
          have hcomm : (∫ s in (0 : ℝ)..(t - u), T.op u (f' s)) =
              T.op u (∫ s in (0 : ℝ)..(t - u), f' s) :=
            ((T.op u).restrictScalars ℝ).intervalIntegral_comp_comm hint
          rw [hcomm]
          have hsub : ∫ s in (0 : ℝ)..(t - u), f' s = f (t - u) - f 0 :=
            eq_sub_of_add_eq' (hftc_f (t - u) htu).symm
          rw [hsub, (T.op u).map_sub]
        have hsub_cont : ContinuousOn (fun u : ℝ ↦ t - u) (Icc 0 t) :=
          (continuous_const.sub continuous_id).continuousOn
        have hf_comp : ContinuousOn (fun u ↦ f (t - u)) (Icc 0 t) :=
          hf_cont.comp hsub_cont fun u hu ↦ ⟨sub_nonneg.mpr hu.2, by linarith [hu.1, ht.2]⟩
        have hcont2 : ContinuousOn (fun u ↦ T.op u (f (t - u)) - T.op u (f 0)) (Icc 0 t) :=
          (T.continuousOn_comp (continuousOn_id (s := Icc 0 t)) (fun _ hu ↦ hu.1) hf_comp).sub
            ((T.continuousOn_orbit (f 0)).mono Icc_subset_Ici_self)
        exact (hcont2.congr hcongr2).intervalIntegrable_of_Icc ht.1
      exact intervalIntegral.integral_add h1_int h2_int
    rw [hsplit_u, fubini_triangle_sum T hf' ht]
  have hint_w_eq_v : ∀ t ∈ Icc 0 τ, (∫ r in (0 : ℝ)..t, w r) = v t := fun t ht ↦ by
    have h1_int : IntervalIntegrable (fun r ↦ T.op r (f 0)) volume 0 t :=
      ((T.continuousOn_orbit (f 0)).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1
    have h2_int : IntervalIntegrable
        (fun r ↦ ∫ s in (0 : ℝ)..r, T.op (r - s) (f' s)) volume 0 t := by
      have hcont2 : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, T.op (r - s) (f' s)) (Icc 0 t) := by
        have hcongr2 : EqOn (fun r ↦ ∫ s in (0 : ℝ)..r, T.op (r - s) (f' s))
            (fun r ↦ w r - T.op r (f 0)) (Icc 0 t) := fun r _ ↦ by
          simp [w, mildSolution_apply]
        exact ((hw_cont.mono (Icc_subset_Icc_right ht.2)).sub
          ((T.continuousOn_orbit (f 0)).mono Icc_subset_Ici_self)).congr hcongr2
      exact hcont2.intervalIntegrable_of_Icc ht.1
    have hsplit : (∫ r in (0 : ℝ)..t, w r) =
        (∫ r in (0 : ℝ)..t, T.op r (f 0)) +
          ∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, T.op (r - s) (f' s) :=
      intervalIntegral.integral_add h1_int h2_int
    rw [hsplit, fubini_triangle_le T hf' ht, ← hv_eq_double t ht]
  have hv_class : T.IsClassicalSolutionOn 0 f v (Icc 0 τ) := by
    refine ⟨by simp [v], w, hw_cont, fun t ht ↦ ?_⟩
    -- (1) `v t ∈ T.genDomain` and `T.generator ⟨v t, _⟩ + f t = w t` via Hille's closed-operator
    -- theorem applied to `s ↦ ∫ u in 0..(t - s), T.op u (f' s)`.
    let G : ℝ → E := fun s ↦ ∫ u in (0 : ℝ)..(t - s), T.op u (f' s)
    let H : ℝ → E := fun s ↦ T.op (t - s) (f' s) - f' s
    have hG_int : IntegrableOn G (Ioc 0 t) volume :=
      ((continuousOn_inner_orbit_integral T hf' ht).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hH_int : IntegrableOn H (Ioc 0 t) volume :=
      (((T.continuousOn_convolution_integrand hf' ht).sub
        (hf'.mono (Icc_subset_Icc_right ht.2))).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hGH_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)),
        ∃ hs : G s ∈ T.generatorPMap.domain, H s = T.generatorPMap ⟨G s, hs⟩ := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
      have hdom : G s ∈ T.genDomain :=
        T.intervalIntegral_op_mem_genDomain (f' s) (sub_nonneg.mpr hs.2)
      refine ⟨by rwa [T.generatorPMap_domain], ?_⟩
      rw [T.generatorPMap_apply]
      exact (T.generator_intervalIntegral_op (f' s) (sub_nonneg.mpr hs.2)).symm
    have hJ_mem_PMap : (∫ s in Ioc 0 t, G s) ∈ T.generatorPMap.domain :=
      PaperLib.LinearPMap.IsClosed.integral_mem_domain_ae
        T.isClosed_generatorPMap hG_int hH_int hGH_ae
    have hJ_mem : (∫ s in (0 : ℝ)..t, G s) ∈ T.genDomain := by
      rw [intervalIntegral.integral_of_le ht.1]
      rwa [← T.generatorPMap_domain]
    have hJ_gen : T.generator ⟨∫ s in (0 : ℝ)..t, G s, hJ_mem⟩ =
        (∫ s in (0 : ℝ)..t, T.op (t - s) (f' s)) - (f t - f 0) := by
      have happly := PaperLib.LinearPMap.IsClosed.apply_integral_ae
        T.isClosed_generatorPMap hG_int hH_int hGH_ae
      have hleft : T.generator ⟨∫ s in (0 : ℝ)..t, G s, hJ_mem⟩ =
          T.generatorPMap ⟨∫ s in Ioc 0 t, G s, hJ_mem_PMap⟩ := by
        rw [T.generatorPMap_apply]
        congr 1
        exact Subtype.ext (intervalIntegral.integral_of_le ht.1)
      have hft : (∫ s in (0 : ℝ)..t, f' s) = f t - f 0 :=
        eq_sub_of_add_eq' (hftc_f t ht).symm
      rw [hleft, happly, ← intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_sub (T.intervalIntegrable_convolution_integrand hf' ht)
          ((hf'.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1), hft]
    have hI0_mem : (∫ u in (0 : ℝ)..t, T.op u (f 0)) ∈ T.genDomain :=
      T.intervalIntegral_op_mem_genDomain (f 0) ht.1
    have hI0_gen : T.generator ⟨∫ u in (0 : ℝ)..t, T.op u (f 0), hI0_mem⟩ = T.op t (f 0) - f 0 :=
      T.generator_intervalIntegral_op (f 0) ht.1
    have hv_mem : v t ∈ T.genDomain := by
      rw [hv_eq_double t ht]
      exact T.genDomain.add_mem hI0_mem hJ_mem
    have hv_gen : w t = T.generator ⟨v t, hv_mem⟩ + f t := by
      have hmap : T.generator ⟨v t, hv_mem⟩ =
          T.generator ⟨∫ u in (0 : ℝ)..t, T.op u (f 0), hI0_mem⟩ +
            T.generator ⟨∫ s in (0 : ℝ)..t, G s, hJ_mem⟩ := by
        have hsub : (⟨v t, hv_mem⟩ : T.genDomain) =
            ⟨∫ u in (0 : ℝ)..t, T.op u (f 0), hI0_mem⟩ +
              ⟨∫ s in (0 : ℝ)..t, G s, hJ_mem⟩ := Subtype.ext (hv_eq_double t ht)
        rw [hsub, T.generator.map_add]
      rw [hmap, hI0_gen, hJ_gen]
      simp only [w, mildSolution_apply]
      abel
    -- (2) `HasDerivWithinAt v (w t) (Icc 0 τ) t` from `v r = ∫ s in 0..r, w s` and FTC.
    have hv_deriv : HasDerivWithinAt v (w t) (Icc 0 τ) t := by
      let wExt : ℝ → E := fun r ↦ w (max 0 (min r τ))
      have hwExt_cont : Continuous wExt :=
        hw_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
          fun r ↦ ⟨le_max_left _ _, max_le hτ (min_le_right _ _)⟩
      have hwExt_eq : EqOn wExt w (Icc 0 τ) := fun r hr ↦ by
        simp [wExt, min_eq_left hr.2, max_eq_right hr.1]
      have hprim : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, wExt s) (w t) (Icc 0 τ) t := by
        simpa [hwExt_eq ht] using
          (hwExt_cont.integral_hasStrictDerivAt (0 : ℝ) t).hasDerivAt.hasDerivWithinAt
            (s := Icc 0 τ)
      have hcongr : EqOn (fun r ↦ ∫ s in (0 : ℝ)..r, wExt s) v (Icc 0 τ) := fun r hr ↦ by
        rw [← hint_w_eq_v r hr]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hr.1] at hs
        exact hwExt_eq ⟨hs.1, hs.2.trans hr.2⟩
      exact hprim.congr (fun r hr ↦ (hcongr hr).symm) (hcongr ht).symm
    exact ⟨hv_mem, hv_deriv, hv_gen⟩
  have hsum := (T.isClassicalSolutionOn_op hu₀ τ).add hv_class
  rw [add_zero, zero_add] at hsum
  exact hsum.congr ⟨le_rfl, hτ⟩ (eqOn_refl _ _) fun t _ ↦ rfl

/-- Corollary of `isClassicalSolutionOn_mildSolution` stated directly with `ContDiffOn ℝ 1`. -/
theorem isClassicalSolutionOn_mildSolution_of_contDiffOn (T : C0Semigroup 𝕜 E) {τ : ℝ}
    (hτ : 0 < τ) {u₀ : E} (hu₀ : u₀ ∈ T.genDomain) {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc 0 τ)) :
    T.IsClassicalSolutionOn u₀ f (T.mildSolution u₀ f) (Icc 0 τ) := by
  have hu : UniqueDiffOn ℝ (Icc 0 τ) := uniqueDiffOn_Icc hτ
  have hf_diff : DifferentiableOn ℝ f (Icc 0 τ) := hf.differentiableOn one_ne_zero
  have hf'_cont : ContinuousOn (derivWithin f (Icc 0 τ)) (Icc 0 τ) :=
    hf.continuousOn_derivWithin hu le_rfl
  exact T.isClassicalSolutionOn_mildSolution hτ.le hu₀ hf'_cont fun t ht ↦
    (hf_diff t ht).hasDerivWithinAt

end ClassicalSolvability

/-! ### Non-Degenerate Concrete Witness -/

section Witness

/-- Concrete inhomogeneous classical solution witness on the scalar decay semigroup
`T(t) = e^{-t}` over `ℝ`: for `u₀ = 1` and `f(t) = e^{-t}`, the mild solution equals
`u(t) = (1 + t) e^{-t}` and is a classical solution on `[0, τ]` for every `τ ≥ 0`. -/
theorem witness_real_decay_inhomogeneous_classical {τ : ℝ} (hτ : 0 ≤ τ) :
    let T := ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    let f : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let u : ℝ → ℝ := fun t ↦ (1 + t) * Real.exp (-t)
    T.IsClassicalSolutionOn 1 f u (Icc 0 τ) ∧
      EqOn (T.mildSolution 1 f) u (Icc 0 τ) := by
  intro T f u
  have hf_deriv : ∀ t ∈ Icc 0 τ, HasDerivWithinAt f (-Real.exp (-t)) (Icc 0 τ) t := fun t _ ↦ by
    have h : HasDerivAt (Real.exp ∘ Neg.neg) (-Real.exp (-t)) t := by
      simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    exact h.hasDerivWithinAt
  have hf'_cont : ContinuousOn (fun t : ℝ ↦ -Real.exp (-t)) (Icc 0 τ) :=
    (Real.continuous_exp.comp continuous_neg).neg.continuousOn
  have hu_eq : EqOn (T.mildSolution 1 f) u (Icc 0 τ) := fun t _ ↦ by
    rw [T.mildSolution_apply]
    have h1 : T.op t 1 = Real.exp (-t) := by
      dsimp only [T]
      rw [ofBounded_smul_id_op_apply (𝕜 := ℝ), RCLike.ofReal_real_eq_id, id_eq,
        mul_neg_one, ← Real.exp_eq_exp_ℝ, mul_one]
    have h2 : (∫ s in (0 : ℝ)..t, T.op (t - s) (f s)) = t * Real.exp (-t) := by
      have hcongr : (∫ s in (0 : ℝ)..t, T.op (t - s) (f s)) =
          ∫ _ in (0 : ℝ)..t, Real.exp (-t) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [T, f]
        rw [ofBounded_smul_id_op_apply (𝕜 := ℝ), RCLike.ofReal_real_eq_id, id_eq,
          mul_neg_one, ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
        congr 1
        ring
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [h1, h2]
    dsimp only [u]
    ring
  have hclass := T.isClassicalSolutionOn_mildSolution hτ (u₀ := (1 : ℝ)) (by simp [T])
    hf'_cont hf_deriv
  exact ⟨hclass.congr ⟨le_rfl, hτ⟩ (eqOn_refl _ _) hu_eq, hu_eq⟩

end Witness

end

end OperatorSemigroup.C0Semigroup
