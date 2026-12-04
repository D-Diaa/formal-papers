module

public import PaperLib.Analysis.PDE.GelfandParabolic
public import Mathlib.Analysis.InnerProductSpace.Defs

import TauCeti.Analysis.PDE.Parabolic.Existence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Existence and Continuous Solution Operators for Parabolic Evolution Equations

For a continuous linear map `ι : V →L[ℝ] H` with dense range between separable/Hilbert spaces
(`V` separable Hilbert, `H` Hilbert) and a coercive continuous bilinear form
`aForm : V →L[ℝ] V →L[ℝ] ℝ`, this module bridges `TauCeti.exists_hasWeakLineDerivOn_gelfandDual`
into `GelfandParabolic.IsWeakEvolutionSolution` in `TauCeti.EvolutionSpace ι a b` on `(a, b)`
(`a < b`), establishes existence and uniqueness, and constructs the induced solution map and its
continuous linear dependence on forcing and initial data:

$$\partial_t u + A u = f \quad\text{in } L^2(a, b; V^*), \qquad u(a) = u_0 \in H.$$

## Main declarations

* `GelfandParabolic.exists_isWeakEvolutionSolution`: existence of a weak forward evolution
  solution via `TauCeti.exists_hasWeakLineDerivOn_gelfandDual`.
* `GelfandParabolic.existsUnique_isWeakEvolutionSolution`:
  existence and uniqueness of weak forward evolution solutions.
* `GelfandParabolic.weakEvolutionSolution`,
  `GelfandParabolic.isWeakEvolutionSolution_weakEvolutionSolution`,
  `GelfandParabolic.eq_weakEvolutionSolution_of_isWeakEvolutionSolution`,
  `GelfandParabolic.toContinuousMap_weakEvolutionSolution_left`,
  `GelfandParabolic.weakEvolutionSolution_zero`, `GelfandParabolic.weakEvolutionSolution_add`,
  `GelfandParabolic.weakEvolutionSolution_smul`,
  `GelfandParabolic.norm_value_sq_weakEvolutionSolution_le`,
  `GelfandParabolic.norm_timeDeriv_weakEvolutionSolution_le`:
  the unique weak evolution solution operator, linearity lemmas, and a priori bounds.
* `GelfandParabolic.weakEvolutionSolutionZeroInitCLM`,
  `GelfandParabolic.weakEvolutionSolutionZeroInitCLM_apply`,
  `GelfandParabolic.weakEvolutionSolutionZeroForcingCLM`,
  `GelfandParabolic.weakEvolutionSolutionZeroForcingCLM_apply`:
  bounded linear solution operators from `L²(a, b; H)` (with zero initial data) and from `H`
  (with zero forcing) into `TauCeti.EvolutionSpace ι a b`.
-/

public section

noncomputable section

namespace GelfandParabolic

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

universe u v

section ExistenceAndSolutionOperators

variable {V : Type u} {H : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [SeparableSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- Existence of a weak forward evolution solution in `TauCeti.EvolutionSpace ι a b` on `(a, b)`
(`a < b`) for $\partial_t u + A u = f$ with initial condition $u(a) = u_0$, obtained by bridging
`TauCeti.exists_hasWeakLineDerivOn_gelfandDual`. -/
theorem exists_isWeakEvolutionSolution (ι : V →L[ℝ] H) (hι_dense : DenseRange ι)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : IsCoercive aForm)
    {a b : ℝ} (hab : a < b) (f : Lp H 2 (volume.restrict (Ioo a b))) (u₀ : H) :
    ∃ u : TauCeti.EvolutionSpace ι a b, IsWeakEvolutionSolution ι aForm hab f u₀ u := by
  obtain ⟨α, hα, hα_coer⟩ := hcoer
  have hf_dual : MemLp (fun t : ℝ ↦ ι.gelfandDual (f t)) 2 (volume.restrict (Ioo a b)) :=
    ι.gelfandDual.comp_memLp' (Lp.memLp f)
  obtain ⟨uFun, wFun, hu_mem, hg_mem, hd, hw_cont, hae_w, hw_a⟩ :=
    TauCeti.exists_hasWeakLineDerivOn_gelfandDual (ι := ι) (A := fun _ ↦ aForm)
      (Λ := ‖aForm‖) (α := α) (β := 0) (f := fun t : ℝ ↦ ι.gelfandDual (f t))
      hι_dense hab.le (fun _ _ ↦ aestronglyMeasurable_const)
      (.of_forall fun _ ↦ le_rfl) hα
      (.of_forall fun _ v ↦ by
        have hv := hα_coer v
        rw [sq, ← mul_assoc]
        linarith only [hv])
      hf_dual u₀
  let uVal : Lp V 2 (volume.restrict (Ioo a b)) := hu_mem.toLp uFun
  let uDeriv : Lp (StrongDual ℝ V) 2 (volume.restrict (Ioo a b)) :=
    hg_mem.toLp (fun t ↦ ι.gelfandDual (f t) - aForm (uFun t))
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (uVal t))) uDeriv 1 := by
    have hae_val : (fun t ↦ ι.gelfandDual (ι (uFun t))) =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ ι.gelfandDual (ι (uVal t)) := by
      filter_upwards [hu_mem.coeFn_toLp] with t ht
      rw [ht]
    exact (hd.congr_ae hae_val).congr_ae_deriv hg_mem.coeFn_toLp.symm
  let u : TauCeti.EvolutionSpace ι a b := TauCeti.EvolutionSpace.mk uVal uDeriv hweak
  refine ⟨u, ?_⟩
  rw [isWeakEvolutionSolution_def]
  refine ⟨?_, fun v ↦ ?_⟩
  · let wMap : C(Icc a b, H) :=
      ⟨fun t ↦ wFun (t : ℝ), hw_cont.comp_continuous continuous_subtype_val (fun t ↦ t.2)⟩
    have hw_eq : TauCeti.EvolutionSpace.toContinuousMap hab u = wMap := by
      rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff]
      filter_upwards [hu_mem.coeFn_toLp, hae_w, ae_restrict_mem measurableSet_Ioo] with
        t htu htw ht_mem
      rw [TauCeti.EvolutionSpace.value_mk, htu, htw]
      simp [wMap, projIcc_of_mem hab.le (Ioo_subset_Icc_self ht_mem)]
    rw [hw_eq]
    simpa [wMap] using hw_a
  · filter_upwards [hu_mem.coeFn_toLp, hg_mem.coeFn_toLp] with t htu htg
    rw [TauCeti.EvolutionSpace.value_mk, TauCeti.EvolutionSpace.timeDeriv_mk, htu, htg,
      sub_apply, ContinuousLinearMap.gelfandDual_apply]
    ring

/-- **Existence and uniqueness of weak evolution solutions** in `TauCeti.EvolutionSpace ι a b`
on `(a, b)` (`a < b`) for $\partial_t u + A u = f$ with initial condition $u(a) = u_0$. -/
theorem existsUnique_isWeakEvolutionSolution (ι : V →L[ℝ] H) (hι_dense : DenseRange ι)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : IsCoercive aForm)
    {a b : ℝ} (hab : a < b) (f : Lp H 2 (volume.restrict (Ioo a b))) (u₀ : H) :
    ∃! u : TauCeti.EvolutionSpace ι a b, IsWeakEvolutionSolution ι aForm hab f u₀ u := by
  obtain ⟨u, hu⟩ := exists_isWeakEvolutionSolution ι hι_dense aForm hcoer hab f u₀
  exact ⟨u, hu, fun v hv ↦ eq_of_isWeakEvolutionSolution hcoer hv hu⟩

/-- The unique weak forward evolution solution of $\partial_t u + A u = f$ with $u(a) = u_0$. -/
def weakEvolutionSolution (ι : V →L[ℝ] H) (hι_dense : DenseRange ι)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : IsCoercive aForm)
    {a b : ℝ} (hab : a < b) (f : Lp H 2 (volume.restrict (Ioo a b))) (u₀ : H) :
    TauCeti.EvolutionSpace ι a b :=
  (existsUnique_isWeakEvolutionSolution ι hι_dense aForm hcoer hab f u₀).choose

/-- `weakEvolutionSolution` satisfies the weak evolution equation and initial condition. -/
@[simp]
theorem isWeakEvolutionSolution_weakEvolutionSolution (ι : V →L[ℝ] H) (hι_dense : DenseRange ι)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : IsCoercive aForm)
    {a b : ℝ} (hab : a < b) (f : Lp H 2 (volume.restrict (Ioo a b))) (u₀ : H) :
    IsWeakEvolutionSolution ι aForm hab f u₀
      (weakEvolutionSolution ι hι_dense aForm hcoer hab f u₀) :=
  (existsUnique_isWeakEvolutionSolution ι hι_dense aForm hcoer hab f u₀).choose_spec.1

/-- Any weak evolution solution equals `weakEvolutionSolution`. -/
theorem eq_weakEvolutionSolution_of_isWeakEvolutionSolution (ι : V →L[ℝ] H)
    (hι_dense : DenseRange ι) (aForm : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : IsCoercive aForm)
    {a b : ℝ} (hab : a < b) {f : Lp H 2 (volume.restrict (Ioo a b))} {u₀ : H}
    {u : TauCeti.EvolutionSpace ι a b}
    (hu : IsWeakEvolutionSolution ι aForm hab f u₀ u) :
    u = weakEvolutionSolution ι hι_dense aForm hcoer hab f u₀ :=
  eq_of_isWeakEvolutionSolution hcoer hu
    (isWeakEvolutionSolution_weakEvolutionSolution ι hι_dense aForm hcoer hab f u₀)

/-- The canonical continuous time trace of `weakEvolutionSolution` at `t = a` is `u₀`. -/
@[simp]
theorem toContinuousMap_weakEvolutionSolution_left (ι : V →L[ℝ] H) (hι_dense : DenseRange ι)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : IsCoercive aForm)
    {a b : ℝ} (hab : a < b) (f : Lp H 2 (volume.restrict (Ioo a b))) (u₀ : H) :
    TauCeti.EvolutionSpace.toContinuousMap hab
      (weakEvolutionSolution ι hι_dense aForm hcoer hab f u₀)
      ⟨a, left_mem_Icc.mpr hab.le⟩ = u₀ :=
  ((isWeakEvolutionSolution_def ι aForm hab f u₀ _).mp
    (isWeakEvolutionSolution_weakEvolutionSolution ι hι_dense aForm hcoer hab f u₀)).1

/-- Zero forcing and zero initial data produce the zero weak evolution solution. -/
@[simp]
theorem weakEvolutionSolution_zero (ι : V →L[ℝ] H) (hι_dense : DenseRange ι)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : IsCoercive aForm) {a b : ℝ} (hab : a < b) :
    weakEvolutionSolution ι hι_dense aForm hcoer hab 0 0 = 0 := by
  symm
  refine eq_weakEvolutionSolution_of_isWeakEvolutionSolution ι hι_dense aForm hcoer hab ?_
  rw [isWeakEvolutionSolution_def]
  refine ⟨by simp, fun v ↦ ?_⟩
  filter_upwards [Lp.coeFn_zero (StrongDual ℝ V) 2 (volume.restrict (Ioo a b)),
    Lp.coeFn_zero V 2 (volume.restrict (Ioo a b)),
    Lp.coeFn_zero H 2 (volume.restrict (Ioo a b))] with t hdt hvt hft
  rw [TauCeti.EvolutionSpace.timeDeriv_zero, TauCeti.EvolutionSpace.value_zero, hdt, hvt, hft]
  simp

/-- Additivity of `weakEvolutionSolution` in the forcing and initial data `(f, u₀)`. -/
@[simp]
theorem weakEvolutionSolution_add (ι : V →L[ℝ] H) (hι_dense : DenseRange ι)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : IsCoercive aForm)
    {a b : ℝ} (hab : a < b) (f₁ f₂ : Lp H 2 (volume.restrict (Ioo a b))) (u₁ u₂ : H) :
    weakEvolutionSolution ι hι_dense aForm hcoer hab (f₁ + f₂) (u₁ + u₂) =
      weakEvolutionSolution ι hι_dense aForm hcoer hab f₁ u₁ +
        weakEvolutionSolution ι hι_dense aForm hcoer hab f₂ u₂ := by
  symm
  set s₁ := weakEvolutionSolution ι hι_dense aForm hcoer hab f₁ u₁
  set s₂ := weakEvolutionSolution ι hι_dense aForm hcoer hab f₂ u₂
  have hs₁ := (isWeakEvolutionSolution_def ι aForm hab f₁ u₁ s₁).mp
    (isWeakEvolutionSolution_weakEvolutionSolution ι hι_dense aForm hcoer hab f₁ u₁)
  have hs₂ := (isWeakEvolutionSolution_def ι aForm hab f₂ u₂ s₂).mp
    (isWeakEvolutionSolution_weakEvolutionSolution ι hι_dense aForm hcoer hab f₂ u₂)
  refine eq_weakEvolutionSolution_of_isWeakEvolutionSolution ι hι_dense aForm hcoer hab ?_
  rw [isWeakEvolutionSolution_def]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [map_add, ContinuousMap.add_apply, hs₁.1, hs₂.1]
  · filter_upwards [hs₁.2 v, hs₂.2 v,
      Lp.coeFn_add (TauCeti.EvolutionSpace.timeDeriv s₁) (TauCeti.EvolutionSpace.timeDeriv s₂),
      Lp.coeFn_add (TauCeti.EvolutionSpace.value s₁) (TauCeti.EvolutionSpace.value s₂),
      Lp.coeFn_add f₁ f₂] with t ht₁ ht₂ hdt hvt hft
    rw [TauCeti.EvolutionSpace.timeDeriv_add, hdt, TauCeti.EvolutionSpace.value_add, hvt, hft,
      Pi.add_apply, Pi.add_apply, Pi.add_apply, add_apply, map_add, add_apply, inner_add_left]
    linarith only [ht₁, ht₂]

/-- Homogeneity of `weakEvolutionSolution` under real scalar multiplication. -/
@[simp]
theorem weakEvolutionSolution_smul (ι : V →L[ℝ] H) (hι_dense : DenseRange ι)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : IsCoercive aForm)
    {a b : ℝ} (hab : a < b) (c : ℝ) (f : Lp H 2 (volume.restrict (Ioo a b))) (u₀ : H) :
    weakEvolutionSolution ι hι_dense aForm hcoer hab (c • f) (c • u₀) =
      c • weakEvolutionSolution ι hι_dense aForm hcoer hab f u₀ := by
  symm
  set s := weakEvolutionSolution ι hι_dense aForm hcoer hab f u₀
  have hs := (isWeakEvolutionSolution_def ι aForm hab f u₀ s).mp
    (isWeakEvolutionSolution_weakEvolutionSolution ι hι_dense aForm hcoer hab f u₀)
  refine eq_weakEvolutionSolution_of_isWeakEvolutionSolution ι hι_dense aForm hcoer hab ?_
  rw [isWeakEvolutionSolution_def]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [map_smul, ContinuousMap.smul_apply, hs.1]
  · filter_upwards [hs.2 v,
      Lp.coeFn_smul c (TauCeti.EvolutionSpace.timeDeriv s),
      Lp.coeFn_smul c (TauCeti.EvolutionSpace.value s),
      Lp.coeFn_smul c f] with t ht hdt hvt hft
    rw [TauCeti.EvolutionSpace.timeDeriv_smul, hdt, TauCeti.EvolutionSpace.value_smul, hvt, hft,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_apply, smul_eq_mul,
      map_smul, smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
    linear_combination c * ht

/-- A priori `L²(a, b; V)` energy bound for `weakEvolutionSolution`. -/
theorem norm_value_sq_weakEvolutionSolution_le (ι : V →L[ℝ] H) (hι_dense : DenseRange ι)
    {aForm : V →L[ℝ] V →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ aForm v v)
    {a b : ℝ} (hab : a < b) (f : Lp H 2 (volume.restrict (Ioo a b))) (u₀ : H) :
    α * ‖TauCeti.EvolutionSpace.value
      (weakEvolutionSolution ι hι_dense aForm
        ⟨α, hα, fun v ↦ by simpa only [sq, mul_assoc] using hcoer v⟩ hab f u₀)‖ ^ 2 ≤
      ‖u₀‖ ^ 2 + (‖ι‖ ^ 2 / α) * ‖f‖ ^ 2 :=
  norm_value_sq_le_of_isWeakEvolutionSolution hα hcoer
    (isWeakEvolutionSolution_weakEvolutionSolution ι hι_dense aForm _ hab f u₀)

/-- A priori `L²(a, b; V*)` time-derivative bound for `weakEvolutionSolution`. -/
theorem norm_timeDeriv_weakEvolutionSolution_le (ι : V →L[ℝ] H) (hι_dense : DenseRange ι)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : IsCoercive aForm)
    {a b : ℝ} (hab : a < b) (f : Lp H 2 (volume.restrict (Ioo a b))) (u₀ : H) :
    ‖TauCeti.EvolutionSpace.timeDeriv
      (weakEvolutionSolution ι hι_dense aForm hcoer hab f u₀)‖ ≤
      ‖ι‖ * ‖f‖ + ‖aForm‖ * ‖TauCeti.EvolutionSpace.value
        (weakEvolutionSolution ι hι_dense aForm hcoer hab f u₀)‖ :=
  norm_timeDeriv_le_of_isWeakEvolutionSolution
    (isWeakEvolutionSolution_weakEvolutionSolution ι hι_dense aForm hcoer hab f u₀)

private lemma norm_le_sqrt_of_sq_le {E : Type*} [NormedAddCommGroup E] (x : E) {c r : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hsq : ‖x‖ ^ 2 ≤ c * r ^ 2) :
    ‖x‖ ≤ Real.sqrt c * r := by
  have h1 : ‖x‖ ^ 2 ≤ (Real.sqrt c * r) ^ 2 := by rwa [mul_pow, Real.sq_sqrt hc]
  have h2 : 0 ≤ Real.sqrt c * r := mul_nonneg (Real.sqrt_nonneg c) hr
  nlinarith [norm_nonneg x]

private lemma norm_weakEvolutionSolution_zeroInit_le (ι : V →L[ℝ] H) (hι_dense : DenseRange ι)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : IsCoercive aForm)
    {a b : ℝ} (hab : a < b) (f : Lp H 2 (volume.restrict (Ioo a b))) :
    ‖weakEvolutionSolution ι hι_dense aForm hcoer hab f 0‖ ≤
      Real.sqrt (‖ι‖ ^ 2 / hcoer.choose ^ 2 + 2 * ‖ι‖ ^ 2 +
        2 * ‖aForm‖ ^ 2 * (‖ι‖ ^ 2 / hcoer.choose ^ 2)) * ‖f‖ := by
  set α : ℝ := hcoer.choose
  obtain ⟨hα, hα_coer⟩ := hcoer.choose_spec
  change 0 < α at hα
  change ∀ v : V, α * ‖v‖ * ‖v‖ ≤ aForm v v at hα_coer
  have hα_coer' : ∀ v : V, α * ‖v‖ ^ 2 ≤ aForm v v := fun v ↦ by
    simpa only [sq, mul_assoc] using hα_coer v
  set u := weakEvolutionSolution ι hι_dense aForm hcoer hab f 0
  have hv_bd := norm_value_sq_weakEvolutionSolution_le ι hι_dense hα hα_coer' hab f 0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add] at hv_bd
  have hv_sq : ‖TauCeti.EvolutionSpace.value u‖ ^ 2 ≤ (‖ι‖ ^ 2 / α ^ 2) * ‖f‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hα)]
    calc α ^ 2 * ‖TauCeti.EvolutionSpace.value u‖ ^ 2
        = α * (α * ‖TauCeti.EvolutionSpace.value u‖ ^ 2) := by ring
      _ ≤ α * ((‖ι‖ ^ 2 / α) * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hv_bd hα.le
      _ = ‖ι‖ ^ 2 * ‖f‖ ^ 2 := by field_simp [hα.ne']
  have htd_bd := norm_timeDeriv_weakEvolutionSolution_le ι hι_dense aForm hcoer hab f 0
  have htd_sq : ‖TauCeti.EvolutionSpace.timeDeriv u‖ ^ 2 ≤
      (2 * ‖ι‖ ^ 2 + 2 * ‖aForm‖ ^ 2 * (‖ι‖ ^ 2 / α ^ 2)) * ‖f‖ ^ 2 := by
    have hsq1 : ‖TauCeti.EvolutionSpace.timeDeriv u‖ ^ 2 ≤
        (‖ι‖ * ‖f‖ + ‖aForm‖ * ‖TauCeti.EvolutionSpace.value u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htd_bd 2
    have hsq2 : (‖ι‖ * ‖f‖ + ‖aForm‖ * ‖TauCeti.EvolutionSpace.value u‖) ^ 2 ≤
        2 * ‖ι‖ ^ 2 * ‖f‖ ^ 2 + 2 * ‖aForm‖ ^ 2 * ‖TauCeti.EvolutionSpace.value u‖ ^ 2 := by
      nlinarith [sq_nonneg (‖ι‖ * ‖f‖ - ‖aForm‖ * ‖TauCeti.EvolutionSpace.value u‖)]
    have hmul := mul_le_mul_of_nonneg_left hv_sq (show 0 ≤ 2 * ‖aForm‖ ^ 2 by positivity)
    linarith [show (2 * ‖ι‖ ^ 2 + 2 * ‖aForm‖ ^ 2 * (‖ι‖ ^ 2 / α ^ 2)) * ‖f‖ ^ 2 =
      2 * ‖ι‖ ^ 2 * ‖f‖ ^ 2 + 2 * ‖aForm‖ ^ 2 * ((‖ι‖ ^ 2 / α ^ 2) * ‖f‖ ^ 2) by ring]
  refine norm_le_sqrt_of_sq_le u (by positivity) (norm_nonneg f) ?_
  rw [TauCeti.EvolutionSpace.norm_sq_eq_norm_value_sq_add_norm_timeDeriv_sq]
  linarith [show (‖ι‖ ^ 2 / α ^ 2 + 2 * ‖ι‖ ^ 2 + 2 * ‖aForm‖ ^ 2 * (‖ι‖ ^ 2 / α ^ 2)) * ‖f‖ ^ 2 =
    (‖ι‖ ^ 2 / α ^ 2) * ‖f‖ ^ 2 +
      (2 * ‖ι‖ ^ 2 + 2 * ‖aForm‖ ^ 2 * (‖ι‖ ^ 2 / α ^ 2)) * ‖f‖ ^ 2 by ring]

private lemma norm_weakEvolutionSolution_zeroForcing_le (ι : V →L[ℝ] H) (hι_dense : DenseRange ι)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : IsCoercive aForm)
    {a b : ℝ} (hab : a < b) (u₀ : H) :
    ‖weakEvolutionSolution ι hι_dense aForm hcoer hab 0 u₀‖ ≤
      Real.sqrt ((1 + ‖aForm‖ ^ 2) / hcoer.choose) * ‖u₀‖ := by
  set α : ℝ := hcoer.choose
  obtain ⟨hα, hα_coer⟩ := hcoer.choose_spec
  change 0 < α at hα
  change ∀ v : V, α * ‖v‖ * ‖v‖ ≤ aForm v v at hα_coer
  have hα_coer' : ∀ v : V, α * ‖v‖ ^ 2 ≤ aForm v v := fun v ↦ by
    simpa only [sq, mul_assoc] using hα_coer v
  set u := weakEvolutionSolution ι hι_dense aForm hcoer hab 0 u₀
  have hv_bd := norm_value_sq_weakEvolutionSolution_le ι hι_dense hα hα_coer' hab 0 u₀
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at hv_bd
  have hv_sq : ‖TauCeti.EvolutionSpace.value u‖ ^ 2 ≤ (1 / α) * ‖u₀‖ ^ 2 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hα]; exact hv_bd
  have htd_bd := norm_timeDeriv_weakEvolutionSolution_le ι hι_dense aForm hcoer hab 0 u₀
  simp only [norm_zero, mul_zero, zero_add] at htd_bd
  have htd_sq : ‖TauCeti.EvolutionSpace.timeDeriv u‖ ^ 2 ≤ (‖aForm‖ ^ 2 / α) * ‖u₀‖ ^ 2 := by
    calc ‖TauCeti.EvolutionSpace.timeDeriv u‖ ^ 2
        ≤ (‖aForm‖ * ‖TauCeti.EvolutionSpace.value u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htd_bd 2
      _ = ‖aForm‖ ^ 2 * ‖TauCeti.EvolutionSpace.value u‖ ^ 2 := mul_pow _ _ 2
      _ ≤ ‖aForm‖ ^ 2 * ((1 / α) * ‖u₀‖ ^ 2) := mul_le_mul_of_nonneg_left hv_sq (sq_nonneg _)
      _ = (‖aForm‖ ^ 2 / α) * ‖u₀‖ ^ 2 := by ring
  refine norm_le_sqrt_of_sq_le u (by positivity) (norm_nonneg u₀) ?_
  rw [TauCeti.EvolutionSpace.norm_sq_eq_norm_value_sq_add_norm_timeDeriv_sq]
  linarith [show (1 + ‖aForm‖ ^ 2) / α * ‖u₀‖ ^ 2 =
    (1 / α) * ‖u₀‖ ^ 2 + (‖aForm‖ ^ 2 / α) * ‖u₀‖ ^ 2 by ring]

/-- Bounded linear solution operator `f ↦ u` from `L²(a, b; H)` into `TauCeti.EvolutionSpace ι a b`
for homogeneous initial datum `u(a) = 0`. -/
def weakEvolutionSolutionZeroInitCLM (ι : V →L[ℝ] H) (hι_dense : DenseRange ι)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : IsCoercive aForm) {a b : ℝ} (hab : a < b) :
    Lp H 2 (volume.restrict (Ioo a b)) →L[ℝ] TauCeti.EvolutionSpace ι a b :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ weakEvolutionSolution ι hι_dense aForm hcoer hab f 0
      map_add' := fun f₁ f₂ ↦ by
        simpa only [add_zero] using
          weakEvolutionSolution_add ι hι_dense aForm hcoer hab f₁ f₂ 0 0
      map_smul' := fun c f ↦ by
        simpa only [RingHom.id_apply, smul_zero] using
          weakEvolutionSolution_smul ι hι_dense aForm hcoer hab c f 0 }
    (Real.sqrt (‖ι‖ ^ 2 / hcoer.choose ^ 2 + 2 * ‖ι‖ ^ 2 +
      2 * ‖aForm‖ ^ 2 * (‖ι‖ ^ 2 / hcoer.choose ^ 2)))
    (norm_weakEvolutionSolution_zeroInit_le ι hι_dense aForm hcoer hab)

/-- Evaluation of `weakEvolutionSolutionZeroInitCLM` on forcing `f`. -/
@[simp]
theorem weakEvolutionSolutionZeroInitCLM_apply (ι : V →L[ℝ] H) (hι_dense : DenseRange ι)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : IsCoercive aForm) {a b : ℝ} (hab : a < b)
    (f : Lp H 2 (volume.restrict (Ioo a b))) :
    weakEvolutionSolutionZeroInitCLM ι hι_dense aForm hcoer hab f =
      weakEvolutionSolution ι hι_dense aForm hcoer hab f 0 := by
  simp [weakEvolutionSolutionZeroInitCLM]

/-- Bounded linear solution operator `u₀ ↦ u` from `H` into `TauCeti.EvolutionSpace ι a b`
for homogeneous forcing `f = 0`. -/
def weakEvolutionSolutionZeroForcingCLM (ι : V →L[ℝ] H) (hι_dense : DenseRange ι)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : IsCoercive aForm) {a b : ℝ} (hab : a < b) :
    H →L[ℝ] TauCeti.EvolutionSpace ι a b :=
  LinearMap.mkContinuous
    { toFun := fun u₀ ↦ weakEvolutionSolution ι hι_dense aForm hcoer hab 0 u₀
      map_add' := fun u₁ u₂ ↦ by
        simpa only [add_zero] using
          weakEvolutionSolution_add ι hι_dense aForm hcoer hab 0 0 u₁ u₂
      map_smul' := fun c u₀ ↦ by
        simpa only [RingHom.id_apply, smul_zero] using
          weakEvolutionSolution_smul ι hι_dense aForm hcoer hab c 0 u₀ }
    (Real.sqrt ((1 + ‖aForm‖ ^ 2) / hcoer.choose))
    (norm_weakEvolutionSolution_zeroForcing_le ι hι_dense aForm hcoer hab)

/-- Evaluation of `weakEvolutionSolutionZeroForcingCLM` on initial datum `u₀`. -/
@[simp]
theorem weakEvolutionSolutionZeroForcingCLM_apply (ι : V →L[ℝ] H) (hι_dense : DenseRange ι)
    (aForm : V →L[ℝ] V →L[ℝ] ℝ) (hcoer : IsCoercive aForm) {a b : ℝ} (hab : a < b) (u₀ : H) :
    weakEvolutionSolutionZeroForcingCLM ι hι_dense aForm hcoer hab u₀ =
      weakEvolutionSolution ι hι_dense aForm hcoer hab 0 u₀ := by
  simp [weakEvolutionSolutionZeroForcingCLM]

end ExistenceAndSolutionOperators

end GelfandParabolic
