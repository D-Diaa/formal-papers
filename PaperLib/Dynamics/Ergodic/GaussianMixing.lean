/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.FockMixing
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.Complexification
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Stationary Centered Gaussian Processes: Ergodic Implies Weak Mixing

This module applies the symmetric Fock-space weak-mixing engine from
`PaperLib.Dynamics.Ergodic.FockMixing` together with the imaginary Wick exponential isometry
to prove that every ergodic stationary centered Gaussian process indexed by an arbitrary group $G$
is weakly mixing.

## Main declarations

* `PaperLib.MeasureTheory.gaussian_weaklyMixing_of_ergodic`: on path space `(G → ℝ, μ)`, every
  ergodic stationary centered Gaussian $G$-process is weakly mixing.
* `PaperLib.ProbabilityTheory.gaussian_process_weaklyMixing_of_ergodic`: process-level formulation
  for any stationary centered Gaussian process `Z : G → Ω → ℝ` on a probability space `(Ω, P)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module ProbabilityTheory Set Submodule UniformSpace
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace PaperLib

private def shiftAction {G : Type*} [Group G] (g : G) (x : G → ℝ) : G → ℝ :=
  fun h ↦ x (g⁻¹ * h)

private theorem measurable_shiftAction {G : Type*} [Group G] (g : G) :
    Measurable (shiftAction (G := G) g) :=
  measurable_pi_iff.mpr fun h ↦ measurable_pi_apply (g⁻¹ * h)

private theorem shiftAction_inv_comp {G : Type*} [Group G] (g : G) :
    shiftAction g ∘ shiftAction g⁻¹ = id := by
  ext x h; simp [shiftAction]

private def prodShift {G : Type*} [Group G] (g : G) (p : (G → ℝ) × (G → ℝ)) :
    (G → ℝ) × (G → ℝ) :=
  (shiftAction g p.1, shiftAction g p.2)

private theorem measurable_prodShift {G : Type*} [Group G] (g : G) :
    Measurable (prodShift (G := G) g) :=
  (measurable_shiftAction g).comp measurable_fst |>.prodMk
    ((measurable_shiftAction g).comp measurable_snd)

private theorem prodShift_inv_comp {G : Type*} [Group G] (g : G) :
    prodShift g ∘ prodShift g⁻¹ = id := by
  ext p <;> simp [prodShift, shiftAction]

private def coordFun {G : Type*} (g : G) (x : G → ℝ) : ℝ := x g

private theorem hasGaussianLaw_coordFun {G : Type*} {μ : Measure (G → ℝ)}
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (g : G) : HasGaussianLaw (coordFun g) μ :=
  (hgauss {g}).eval ⟨g, Finset.mem_singleton_self g⟩

private theorem memLp_coordFun {G : Type*} {μ : Measure (G → ℝ)}
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (g : G) : MemLp (coordFun g) 2 μ :=
  (hasGaussianLaw_coordFun hgauss g).memLp_two

private def coordLp {G : Type*} {μ : Measure (G → ℝ)}
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (g : G) : Lp ℝ 2 μ :=
  (memLp_coordFun hgauss g).toLp (coordFun g)

private def gaussianRealSpace {G : Type*} (μ : Measure (G → ℝ))
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ) :
    Submodule ℝ (Lp ℝ 2 μ) :=
  (Submodule.span ℝ (Set.range (coordLp hgauss))).topologicalClosure

private theorem isClosed_gaussianRealSpace {G : Type*} (μ : Measure (G → ℝ))
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ) :
    IsClosed (gaussianRealSpace μ hgauss : Set (Lp ℝ 2 μ)) :=
  Submodule.isClosed_topologicalClosure _

private theorem tendsto_finset_sum_nhds {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {l : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s')).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem coeFn_finset_sum_lp {α 𝕜 E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (s : Finset ι) (c : ι → 𝕜) (v : ι → Lp E 2 μ) :
    (⇑(∑ i ∈ s, c i • v i : Lp E 2 μ) : α → E) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, c i • v i x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero E 2 μ] with x hx; simpa using hx
  | insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • v a) (∑ i ∈ s', c i • v i),
        Lp.coeFn_smul (c a) (v a), ih] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3]

private theorem hasGaussianLaw_span_fin_tuple {G : Type*} {μ : Measure (G → ℝ)}
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (hmean : ∀ g, ∫ x, x g ∂μ = 0)
    {m : ℕ} (f : Fin m → Submodule.span ℝ (Set.range (coordLp hgauss))) :
    HasGaussianLaw (fun x i ↦ (f i).1 x) μ ∧ ∀ i, ∫ x, (f i).1 x ∂μ = 0 := by
  classical
  have hrep : ∀ h ∈ Submodule.span ℝ (Set.range (coordLp hgauss)),
      ∃ (s : Finset G) (c : G → ℝ), h = ∑ g ∈ s, c g • coordLp hgauss g := fun h hh ↦ by
    induction hh using Submodule.span_induction with
    | mem _ hg => rcases hg with ⟨g, rfl⟩; exact ⟨{g}, fun g' ↦ if g' = g then 1 else 0, by simp⟩
    | zero => exact ⟨∅, 0, by simp⟩
    | add x y _ _ hx hy =>
        rcases hx with ⟨sx, cx, rfl⟩; rcases hy with ⟨sy, cy, rfl⟩
        refine ⟨sx ∪ sy, fun g ↦ (if g ∈ sx then cx g else 0) + (if g ∈ sy then cy g else 0), ?_⟩
        simp only [add_smul, Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left (fun _ _ h ↦ by simp [h])]
          exact Finset.sum_congr rfl fun g hg ↦ by simp [hg]
        · rw [← Finset.sum_subset Finset.subset_union_right (fun _ _ h ↦ by simp [h])]
          exact Finset.sum_congr rfl fun g hg ↦ by simp [hg]
    | smul a x _ hx =>
        rcases hx with ⟨sx, cx, rfl⟩
        exact ⟨sx, fun g ↦ a * cx g, by simp [Finset.smul_sum, mul_smul]⟩
  choose s c hc using fun i ↦ hrep (f i).1 (f i).2
  let F : Finset G := Finset.univ.biUnion s
  let L : (F → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun i ↦
    ∑ g : F, (if (g : G) ∈ s i then c i g else 0) • ContinuousLinearMap.proj g
  have hL_eval : ∀ i : Fin m, ∀ x : G → ℝ,
      L (fun (g : F) ↦ x g) i = ∑ g ∈ s i, c i g * x g := fun i x ↦ by
    simp only [L, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_coe_sort F (fun g ↦ (if g ∈ s i then c i g else 0) * x g)]
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr
      (Finset.subset_biUnion_of_mem s (Finset.mem_univ i))]
  have hae : (fun x ↦ L (fun (g : F) ↦ x g)) =ᵐ[μ] (fun x i ↦ (f i).1 x) := by
    have hi_ae : ∀ i : Fin m, (fun x ↦ L (fun (g : F) ↦ x g) i) =ᵐ[μ] (fun x ↦ (f i).1 x) :=
        fun i ↦ by
      have h_all : ∀ᵐ x ∂μ, ∀ g ∈ s i, c i g * x g = c i g * coordLp hgauss g x := by
        filter_upwards [ae_all_iff.mpr fun g : s i ↦ (memLp_coordFun hgauss g.1).coeFn_toLp]
          with x hx g hg
        rw [show coordLp hgauss g x = x g from hx ⟨g, hg⟩]
      filter_upwards [h_all, coeFn_finset_sum_lp (s i) (c i) (fun g ↦ coordLp hgauss g)]
        with x hx_all hx_fin
      simp only [smul_eq_mul] at hx_fin
      rw [hL_eval i x, Finset.sum_congr rfl hx_all, ← hx_fin, ← hc i]
    exact (ae_all_iff.mpr hi_ae).mono fun _ hx ↦ funext hx
  refine ⟨((hgauss F).map_fun L).congr hae, fun i ↦ ?_⟩
  rw [← integral_congr_ae (hae.mono fun x hx ↦ congrFun hx i)]
  simp_rw [hL_eval i]
  rw [integral_finsetSum _ fun g _ ↦ show Integrable (fun a : G → ℝ ↦ c i g * a g) μ from
    ((hasGaussianLaw_coordFun hgauss g).integrable).const_mul _]
  exact Finset.sum_eq_zero fun g _ ↦ by rw [integral_const_mul, hmean g, mul_zero]

private theorem integral_abs_le_norm_lp2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (u : Lp ℝ 2 μ) : ∫ x, |u x| ∂μ ≤ ‖u‖ := by
  have hL1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := ⇑u) (p := (1 : ℝ≥0∞))
    (q := (2 : ℝ≥0∞)) (by norm_num) (Lp.aestronglyMeasurable u)
  simp only [measure_univ, ENNReal.one_rpow, mul_one] at hL1
  have hnorm : (∫ x, |u x| ∂μ) = (eLpNorm (u : Lp ℝ 2 μ) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u),
      ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp u).integrable one_le_two),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp [Real.norm_eq_abs]
  rw [hnorm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) hL1

private theorem mean_and_variance_linear_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {m : ℕ} (v : Fin m → Lp ℝ 2 μ)
    (hmean : ∀ i, ∫ x, v i x ∂μ = 0) (c : Fin m → ℝ) :
    (∫ x, ∑ i : Fin m, c i * v i x ∂μ = 0) ∧
      Var[fun x ↦ ∑ i : Fin m, c i * v i x; μ] = ‖∑ i : Fin m, c i • v i‖ ^ 2 := by
  have hm : ∫ x, ∑ i : Fin m, c i * v i x ∂μ = 0 := by
    rw [integral_finsetSum _ fun i _ ↦
      ((Lp.memLp (v i)).integrable one_le_two).const_mul (c i)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hmean i, mul_zero]
  refine ⟨hm, ?_⟩
  have hae : ⇑(∑ i : Fin m, c i • v i : Lp ℝ 2 μ) =ᵐ[μ]
      fun x ↦ ∑ i : Fin m, c i * v i x := by
    filter_upwards [coeFn_finset_sum_lp Finset.univ c v] with x hx
    simpa [smul_eq_mul] using hx
  rw [variance_eq_integral (((Lp.memLp _).ae_eq hae).aestronglyMeasurable.aemeasurable), hm]
  simp_rw [sub_zero]
  rw [← Lp.integral_norm_sq_eq_norm_sq (∑ i : Fin m, c i • v i)]
  exact integral_congr_ae (hae.mono fun x hx ↦ by simp [← hx, Real.norm_eq_abs])

private theorem hasGaussianLaw_closure_fin_tuple {G : Type*} {μ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ]
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (hmean : ∀ g, ∫ x, x g ∂μ = 0)
    {m : ℕ} (f : Fin m → gaussianRealSpace μ hgauss) :
    HasGaussianLaw (fun x i ↦ (f i).1 x) μ ∧ ∀ i, ∫ x, (f i).1 x ∂μ = 0 := by
  classical
  have hmem_approx : ∀ i : Fin m, ∀ n : ℕ,
      ∃ g ∈ Submodule.span ℝ (Set.range (coordLp hgauss)),
        ‖g - (f i).1‖ < ((n : ℝ) + 1)⁻¹ := fun i n ↦ by
    have hp := (f i).2
    change (f i).1 ∈
      ((Submodule.span ℝ (Set.range (coordLp hgauss))).topologicalClosure : Set (Lp ℝ 2 μ)) at hp
    rw [Submodule.topologicalClosure_coe] at hp
    obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hp ((n : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨g, hg, by simpa [dist_eq_norm, norm_sub_rev] using hdist⟩
  choose g hg hdist using hmem_approx
  have hfn := fun n ↦ hasGaussianLaw_span_fin_tuple hgauss hmean (fun i ↦ ⟨g i n, hg i n⟩)
  have htend_Lp : ∀ i : Fin m, Tendsto (fun n ↦ g i n) atTop (𝓝 (f i).1) := fun i ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hle1 : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact (hdist i n).trans_le (hle1.trans (by simpa [one_div] using hN.le))
  have hmean_f : ∀ i : Fin m, ∫ x, (f i).1 x ∂μ = 0 := fun i ↦ by
    have hle : ∀ n : ℕ, ‖(∫ x, g i n x ∂μ) - ∫ x, (f i).1 x ∂μ‖ ≤ ‖g i n - (f i).1‖ := fun n ↦ by
      have hae : (fun a ↦ g i n a - (f i).1 a) =ᵐ[μ] ⇑(g i n - (f i).1) :=
        (Lp.coeFn_sub (g i n) (f i).1).symm
      rw [← integral_sub ((Lp.memLp (g i n)).integrable one_le_two)
        ((Lp.memLp (f i).1).integrable one_le_two), Real.norm_eq_abs, integral_congr_ae hae]
      exact abs_integral_le_integral_abs.trans (integral_abs_le_norm_lp2 _)
    have ht0 : Tendsto (fun n ↦ ‖g i n - (f i).1‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (sub_self (f i).1 ▸ (htend_Lp i).sub_const (f i).1)
    have ht_int := tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hle ht0)
    rw [show (fun n ↦ ∫ x, g i n x ∂μ) = fun _ ↦ 0 from funext fun n ↦ (hfn n).2 i] at ht_int
    exact (tendsto_const_nhds_iff.mp ht_int).symm
  refine ⟨?_, hmean_f⟩
  have hae_meas : AEMeasurable (fun x i ↦ (f i).1 x) μ :=
    aemeasurable_pi_iff.mpr fun i ↦ (Lp.aestronglyMeasurable (f i).1).aemeasurable
  rw [hasGaussianLaw_iff_charFunDual_map_eq hae_meas]
  intro L
  obtain ⟨c, hc⟩ : ∃ c : Fin m → ℝ, ∀ v : Fin m → ℝ, L v = ∑ i : Fin m, c i * v i := by
    refine ⟨fun i ↦ L (Pi.single i 1), fun v ↦ ?_⟩
    conv_lhs => rw [show v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul, smul_eq_mul, mul_comm]
  let Xn : ℕ → (G → ℝ) → (Fin m → ℝ) := fun n x i ↦ g i n x
  let X : (G → ℝ) → (Fin m → ℝ) := fun x i ↦ (f i).1 x
  let diffLp : ℕ → Lp ℝ 2 μ := fun n ↦ ∑ i : Fin m, c i • (g i n - (f i).1)
  have htend_diff : Tendsto (fun n ↦ ‖diffLp n‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs])) ?_
    rw [show (0 : ℝ) = ∑ _i : Fin m, |c _i| * (0 : ℝ) by simp]
    exact tendsto_finset_sum_nhds (E := ℝ) Finset.univ fun i _ ↦
      (tendsto_const_nhds (x := |c i|)).mul (tendsto_zero_iff_norm_tendsto_zero.mp
        (sub_self (f i).1 ▸ (htend_Lp i).sub_const (f i).1))
  have htend_L : Tendsto (fun n ↦ charFunDual (μ.map (Xn n)) L) atTop
      (𝓝 (charFunDual (μ.map X) L)) := by
    have hchar_n : ∀ n, charFunDual (μ.map (Xn n)) L =
        ∫ x, Complex.exp (L (Xn n x) * Complex.I) ∂μ := fun n ↦ by
      rw [charFunDual_apply, integral_map (hfn n).1.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    rw [charFunDual_apply, integral_map hae_meas (Continuous.aestronglyMeasurable (by fun_prop))]
    simp_rw [hchar_n]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) htend_diff)
    have hcontL : Continuous (fun v : Fin m → ℝ ↦ Complex.exp ((L v : ℂ) * Complex.I)) :=
      Continuous.cexp ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
    have hi1 : Integrable (fun x ↦ Complex.exp (L (Xn n x) * Complex.I)) μ :=
      Integrable.of_bound
        (hcontL.measurable.comp_aemeasurable (hfn n).1.aemeasurable).aestronglyMeasurable
        1 (Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    have hi2 : Integrable (fun x ↦ Complex.exp (L (X x) * Complex.I)) μ :=
      Integrable.of_bound (hcontL.measurable.comp_aemeasurable hae_meas).aestronglyMeasurable
        1 (Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    rw [← integral_sub hi1 hi2]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (Integrable.norm
      (hi1.sub hi2)) ((Lp.memLp (diffLp n)).integrable one_le_two).abs ?_).trans
        (integral_abs_le_norm_lp2 _))
    filter_upwards [coeFn_finset_sum_lp Finset.univ c (fun i ↦ g i n - (f i).1),
      ae_all_iff.mpr fun i ↦ Lp.coeFn_sub (g i n) (f i).1] with x hx hsub
    have hdiff_val : L (Xn n x) - L (X x) = diffLp n x := by
      rw [hx, hc, hc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change c i * g i n x - c i * (f i).1 x = c i • (g i n - (f i).1) x
      rw [smul_eq_mul, hsub i, Pi.sub_apply, mul_sub]
    have h1 : Complex.exp (L (Xn n x) * Complex.I) - Complex.exp (L (X x) * Complex.I) =
        Complex.exp (L (X x) * Complex.I) *
          (Complex.exp (Complex.I * (L (Xn n x) - L (X x) : ℝ)) - 1) := by
      rw [mul_sub_one, ← Complex.exp_add]; congr 2; push_cast; ring
    change ‖Complex.exp (L (Xn n x) * Complex.I) - Complex.exp (L (X x) * Complex.I)‖ ≤
      |diffLp n x|
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two, hdiff_val]
    have hsin := Real.abs_sin_le_abs (x := diffLp n x / 2)
    rw [abs_div, abs_two] at hsin; linarith
  have htend_rhs : Tendsto (fun n ↦ charFunDual (μ.map (Xn n)) L) atTop
      (𝓝 (Complex.exp ((∫ x, L (X x) ∂μ : ℝ) * Complex.I -
        Var[fun x ↦ L (X x); μ] / 2))) := by
    have hmv_n := fun n ↦ mean_and_variance_linear_lp (fun i ↦ g i n) (hfn n).2 c
    have hmv_X := mean_and_variance_linear_lp (fun i ↦ (f i).1) hmean_f c
    have hmean_X : ∫ x, L (X x) ∂μ = 0 := by simpa [hc, X] using hmv_X.1
    have hvar_X : Var[fun x ↦ L (X x); μ] = ‖∑ i : Fin m, c i • (f i).1‖ ^ 2 := by
      simpa [hc, X] using hmv_X.2
    have heq_n : ∀ n, charFunDual (μ.map (Xn n)) L =
        Complex.exp ((0 : ℝ) * Complex.I - (‖∑ i : Fin m, c i • g i n‖ ^ 2 : ℝ) / 2) :=
      fun n ↦ by
        rw [(hfn n).1.charFunDual_map_eq_fun L,
          show ∫ x, L (Xn n x) ∂μ = 0 by simpa [hc, Xn] using (hmv_n n).1,
          show Var[fun x ↦ L (Xn n x); μ] = ‖∑ i : Fin m, c i • g i n‖ ^ 2 by
            simpa [hc, Xn] using (hmv_n n).2]
    simp_rw [heq_n, hmean_X, hvar_X]
    have hcont : Continuous fun u : Lp ℝ 2 μ ↦
        Complex.exp ((0 : ℝ) * Complex.I - (‖u‖ ^ 2 : ℝ) / 2) :=
      Continuous.cexp (continuous_const.sub
        ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).div_const 2))
    exact hcont.continuousAt.tendsto.comp (tendsto_finset_sum_nhds (E := Lp ℝ 2 μ) Finset.univ
      fun i _ ↦ (tendsto_const_nhds (x := c i)).smul (htend_Lp i))
  simpa only [Function.comp_def] using tendsto_nhds_unique htend_L htend_rhs

private def shiftLpRealIso {G : Type*} [Group G] {μ : Measure (G → ℝ)}
    (hstat : ∀ g, MeasurePreserving (shiftAction g) μ μ) (g : G) :
    Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢEquiv (E := ℝ) (p := (2 : ℝ≥0∞)) ℝ (hstat g) (hstat g⁻¹)
    (EventuallyEq.of_eq (shiftAction_inv_comp g))

private theorem shiftLpRealIso_symm_eq {G : Type*} [Group G] {μ : Measure (G → ℝ)}
    (hstat : ∀ g, MeasurePreserving (shiftAction g) μ μ) (g : G) (x : Lp ℝ 2 μ) :
    (shiftLpRealIso hstat g).symm x = shiftLpRealIso hstat g⁻¹ x := by
  apply Lp.ext
  have hg : shiftAction g⁻¹ ∘ shiftAction g⁻¹⁻¹ = id := by
    simpa [inv_inv] using shiftAction_inv_comp g⁻¹
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm (E := ℝ) (p := (2 : ℝ≥0∞)) ℝ
      (hstat g) (hstat g⁻¹) (EventuallyEq.of_eq (shiftAction_inv_comp g)) x,
    Lp.coeFn_compMeasurePreservingₗᵢEquiv (E := ℝ) (p := (2 : ℝ≥0∞)) ℝ
      (hstat g⁻¹) (hstat g⁻¹⁻¹) (EventuallyEq.of_eq hg) x] with z h1 h2
  exact (show ((shiftLpRealIso hstat g).symm x) z = _ from h1).trans
    (show (shiftLpRealIso hstat g⁻¹ x) z = _ from h2).symm

private def shiftRealIso {G : Type*} [Group G] {μ : Measure (G → ℝ)}
    (hstat : ∀ g, MeasurePreserving (shiftAction g) μ μ)
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (g : G) : gaussianRealSpace μ hgauss ≃ₗᵢ[ℝ] gaussianRealSpace μ hgauss :=
  have hmaps : ∀ g' : G, ∀ x ∈ gaussianRealSpace μ hgauss,
      shiftLpRealIso hstat g' x ∈ gaussianRealSpace μ hgauss := fun g' x hx ↦ by
    have hspan : ∀ y ∈ Submodule.span ℝ (Set.range (coordLp hgauss)),
        shiftLpRealIso hstat g' y ∈ gaussianRealSpace μ hgauss := fun y hy ↦ by
      induction hy using Submodule.span_induction with
      | mem _ hg =>
          rcases hg with ⟨h, rfl⟩
          refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g'⁻¹ * h, Lp.ext ?_⟩)
          filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv (E := ℝ) (p := (2 : ℝ≥0∞)) ℝ
              (hstat g') (hstat g'⁻¹) (EventuallyEq.of_eq (shiftAction_inv_comp g'))
              (coordLp hgauss h),
            (hstat g').quasiMeasurePreserving.ae_eq_comp (memLp_coordFun hgauss h).coeFn_toLp,
            (memLp_coordFun hgauss (g'⁻¹ * h)).coeFn_toLp] with z hz1 hz2 hz3
          exact (show coordLp hgauss (g'⁻¹ * h) z = _ from hz3).trans
            (hz2.symm.trans (show shiftLpRealIso hstat g' (coordLp hgauss h) z = _ from hz1).symm)
      | zero => simp
      | add _ _ _ _ ha hb => simpa [map_add] using (gaussianRealSpace μ hgauss).add_mem ha hb
      | smul _ _ _ ha => simpa [map_smul] using (gaussianRealSpace μ hgauss).smul_mem _ ha
    have hx_cl : x ∈ closure (Submodule.span ℝ (Set.range (coordLp hgauss)) : Set (Lp ℝ 2 μ)) := by
      change x ∈ ((Submodule.span ℝ (Set.range (coordLp hgauss))).topologicalClosure :
        Set (Lp ℝ 2 μ)) at hx
      rwa [Submodule.topologicalClosure_coe] at hx
    exact closure_minimal (fun y hy ↦ hspan y hy) ((isClosed_gaussianRealSpace μ hgauss).preimage
      (shiftLpRealIso hstat g').continuous) hx_cl
  { toFun := fun x ↦ ⟨shiftLpRealIso hstat g x.1, hmaps g x.1 x.2⟩
    invFun := fun x ↦ ⟨(shiftLpRealIso hstat g).symm x.1, by
      rw [shiftLpRealIso_symm_eq]; exact hmaps g⁻¹ x.1 x.2⟩
    map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
    left_inv := fun x ↦ Subtype.ext ((shiftLpRealIso hstat g).left_inv x.1)
    right_inv := fun x ↦ Subtype.ext ((shiftLpRealIso hstat g).right_inv x.1)
    norm_map' := fun x ↦ (shiftLpRealIso hstat g).norm_map x.1 }

private abbrev gaussianComplex {G : Type*} (μ : Measure (G → ℝ))
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ) :
    Type _ :=
  WithLp 2 (TauCeti.Complexification (gaussianRealSpace μ hgauss))

private abbrev gaussianComplexProd {G : Type*} (μ : Measure (G → ℝ))
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ) :
    Type _ :=
  WithLp 2 (gaussianComplex μ hgauss × gaussianComplex μ hgauss)

private def shiftComplexIso {G : Type*} [Group G] {μ : Measure (G → ℝ)}
    (hstat : ∀ g, MeasurePreserving (shiftAction g) μ μ)
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ) (g : G) :
    gaussianComplex μ hgauss ≃ₗᵢ[ℂ] gaussianComplex μ hgauss :=
  let F := (shiftRealIso hstat hgauss g).toLinearIsometry.toContinuousLinearMap.complexifyL2
  let Finv :=
    (shiftRealIso hstat hgauss g).symm.toLinearIsometry.toContinuousLinearMap.complexifyL2
  have hid1 : F.comp Finv = ContinuousLinearMap.id ℂ _ := by
    dsimp only [F, Finv]
    rw [← ContinuousLinearMap.complexifyL2_comp, ← ContinuousLinearMap.complexifyL2_id]
    exact congrArg ContinuousLinearMap.complexifyL2 (ContinuousLinearMap.ext fun x ↦
      (shiftRealIso hstat hgauss g).apply_symm_apply x)
  have hid2 : Finv.comp F = ContinuousLinearMap.id ℂ _ := by
    dsimp only [F, Finv]
    rw [← ContinuousLinearMap.complexifyL2_comp, ← ContinuousLinearMap.complexifyL2_id]
    exact congrArg ContinuousLinearMap.complexifyL2 (ContinuousLinearMap.ext fun x ↦
      (shiftRealIso hstat hgauss g).symm_apply_apply x)
  { toFun := F, invFun := Finv, map_add' := F.map_add, map_smul' := F.map_smul
    left_inv := fun z ↦ congrFun (congrArg DFunLike.coe hid2) z
    right_inv := fun z ↦ congrFun (congrArg DFunLike.coe hid1) z
    norm_map' := fun z ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq,
        WithLp.complexification_norm_sq_eq]
      change ‖(F z).ofLp.re‖ ^ 2 + ‖(F z).ofLp.im‖ ^ 2 = ‖z.ofLp.re‖ ^ 2 + ‖z.ofLp.im‖ ^ 2
      dsimp only [F]
      rw [ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im]
      simp only [LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, (shiftRealIso hstat hgauss g).norm_map] }

private theorem shiftComplexIso_ofLp {G : Type*} [Group G] {μ : Measure (G → ℝ)}
    (hstat : ∀ g, MeasurePreserving (shiftAction g) μ μ)
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (g : G) (z : gaussianComplex μ hgauss) :
    (shiftComplexIso hstat hgauss g z).ofLp =
      (shiftRealIso hstat hgauss g).toLinearIsometry.toContinuousLinearMap.complexify z.ofLp :=
  ContinuousLinearMap.ofLp_complexifyL2_apply _ z

private theorem shiftComplexIso_smul_ofReal {G : Type*} [Group G] {μ : Measure (G → ℝ)}
    (hstat : ∀ g, MeasurePreserving (shiftAction g) μ μ)
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (g : G) (c : ℂ) (x : gaussianRealSpace μ hgauss) :
    shiftComplexIso hstat hgauss g
        (c • WithLp.toLp 2 (TauCeti.Complexification.ofReal x)) =
      c • WithLp.toLp 2 (TauCeti.Complexification.ofReal (shiftRealIso hstat hgauss g x)) := by
  rw [map_smul]; congr 1; apply WithLp.ofLp_injective 2
  rw [shiftComplexIso_ofLp]; simp

private theorem sum_sq_ae_invariant_of_orthonormal {G : Type*} [Group G] {μ : Measure (G → ℝ)}
    (hstat : ∀ g, MeasurePreserving (shiftAction g) μ μ)
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    {W₀ : Submodule ℝ (gaussianRealSpace μ hgauss)} {m : ℕ}
    (e : OrthonormalBasis (Fin m) ℝ W₀)
    (hW₀_inv : ∀ g : G, ∀ x ∈ W₀, shiftRealIso hstat hgauss g x ∈ W₀) (g : G) :
    (fun x ↦ ∑ i : Fin m, (e i : gaussianRealSpace μ hgauss).1 (shiftAction g x) ^ 2) =ᵐ[μ]
      fun x ↦ ∑ i : Fin m, (e i : gaussianRealSpace μ hgauss).1 x ^ 2 := by
  let Ug : W₀ ≃ₗᵢ[ℝ] W₀ :=
    { toFun := fun x ↦ ⟨shiftRealIso hstat hgauss g x.1, hW₀_inv g x.1 x.2⟩
      invFun := fun x ↦ ⟨(shiftRealIso hstat hgauss g).symm x.1, by
        have hinv := hW₀_inv g⁻¹ x.1 x.2
        rwa [show (shiftRealIso hstat hgauss g).symm x.1 = shiftRealIso hstat hgauss g⁻¹ x.1
          from Subtype.ext (shiftLpRealIso_symm_eq hstat g x.1.1)]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun x ↦ Subtype.ext ((shiftRealIso hstat hgauss g).left_inv x.1)
      right_inv := fun x ↦ Subtype.ext ((shiftRealIso hstat hgauss g).right_inv x.1)
      norm_map' := fun x ↦ (shiftRealIso hstat hgauss g).norm_map x.1 }
  let c : Fin m → Fin m → ℝ := fun i j ↦ ⟪Ug (e i), e j⟫_ℝ
  have hcoeff : ∀ i : Fin m,
      (fun x ↦ (e i : gaussianRealSpace μ hgauss).1 (shiftAction g x)) =ᵐ[μ]
      fun x ↦ ∑ j : Fin m, c i j * (e j : gaussianRealSpace μ hgauss).1 x := fun i ↦ by
    have hUg_eq : Ug (e i) = ∑ j : Fin m, c i j • e j := by
      simpa [c, real_inner_comm] using (e.sum_repr' (Ug (e i))).symm
    have hUg_lp : shiftLpRealIso hstat g (e i : gaussianRealSpace μ hgauss).1 =
        ∑ j : Fin m, c i j • (e j : gaussianRealSpace μ hgauss).1 := by
      have hval := congrArg (fun z : W₀ ↦ (z.1 : Lp ℝ 2 μ)) hUg_eq
      change shiftLpRealIso hstat g (e i : gaussianRealSpace μ hgauss).1 = _ at hval
      simpa [Submodule.coe_sum, Submodule.coe_smul] using hval
    filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv (E := ℝ) (p := (2 : ℝ≥0∞)) ℝ
        (hstat g) (hstat g⁻¹) (EventuallyEq.of_eq (shiftAction_inv_comp g))
        (e i : gaussianRealSpace μ hgauss).1,
      coeFn_finset_sum_lp Finset.univ (c i)
        (fun j : Fin m ↦ (e j : gaussianRealSpace μ hgauss).1)] with x h1 h2
    change shiftLpRealIso hstat g (e i : gaussianRealSpace μ hgauss).1 x =
      (e i : gaussianRealSpace μ hgauss).1 (shiftAction g x) at h1
    rw [← h1, hUg_lp, h2]
    exact Finset.sum_congr rfl fun j _ ↦ smul_eq_mul _ _
  have horth : ∀ j k : Fin m,
      ∑ i : Fin m, c i j * c i k = if j = k then 1 else 0 := fun j k ↦ by
    have hid : ∀ r i : Fin m, c i r = ⟪Ug.symm (e r), e i⟫_ℝ := fun r i ↦ by
      calc
        c i r = ⟪Ug (e i), e r⟫_ℝ := rfl
        _ = ⟪Ug (e i), Ug (Ug.symm (e r))⟫_ℝ := by rw [Ug.apply_symm_apply]
        _ = ⟪e i, Ug.symm (e r)⟫_ℝ :=
          LinearIsometryEquiv.inner_map_map (𝕜 := ℝ) Ug (e i) (Ug.symm (e r))
        _ = ⟪Ug.symm (e r), e i⟫_ℝ := real_inner_comm _ _
    calc
      ∑ i : Fin m, c i j * c i k
        = ∑ i : Fin m, ⟪Ug.symm (e j), e i⟫_ℝ * ⟪Ug.symm (e k), e i⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hid j i, hid k i]
      _ = ⟪Ug.symm (e j), Ug.symm (e k)⟫_ℝ := by
          have hs := e.sum_inner_mul_inner (Ug.symm (e j)) (Ug.symm (e k))
          exact (Finset.sum_congr rfl fun i _ ↦ by
            rw [real_inner_comm (e i) (Ug.symm (e k))]).trans hs
      _ = ⟪e j, e k⟫_ℝ := LinearIsometryEquiv.inner_map_map (𝕜 := ℝ) Ug.symm (e j) (e k)
      _ = if j = k then 1 else 0 := orthonormal_iff_ite.mp e.orthonormal j k
  filter_upwards [ae_all_iff.mpr hcoeff] with x hx
  calc
    ∑ i : Fin m, (e i : gaussianRealSpace μ hgauss).1 (shiftAction g x) ^ 2
      = ∑ i : Fin m, (∑ j : Fin m, c i j * (e j : gaussianRealSpace μ hgauss).1 x) *
          (∑ k : Fin m, c i k * (e k : gaussianRealSpace μ hgauss).1 x) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hx i, sq]
    _ = ∑ j : Fin m, ∑ k : Fin m, (∑ i : Fin m, c i j * c i k) *
          ((e j : gaussianRealSpace μ hgauss).1 x * (e k : gaussianRealSpace μ hgauss).1 x) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ j : Fin m, (e j : gaussianRealSpace μ hgauss).1 x ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp_rw [horth j, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ite_true, sq]

private theorem ergodic_hasNoFiniteDimInvariantSubspace {G : Type*} [Group G]
    {μ : Measure (G → ℝ)} [IsProbabilityMeasure μ]
    (hstat : ∀ g, MeasurePreserving (shiftAction g) μ μ)
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (hmean : ∀ g, ∫ x, x g ∂μ = 0)
    (herg : ∀ E : Set (G → ℝ), MeasurableSet E →
      (∀ g, shiftAction g ⁻¹' E =ᵐ[μ] E) → μ E = 0 ∨ μ Eᶜ = 0) :
    PaperLib.SymmetricFock.HasNoFiniteDimInvariantSubspace (shiftComplexIso hstat hgauss) := by
  classical
  have : CompleteSpace (gaussianRealSpace μ hgauss) :=
    (isClosed_gaussianRealSpace μ hgauss).completeSpace_coe
  intro W hW_fin hW_inv; by_contra hW_ne
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  let b := Module.finBasis ℂ W
  let d := Module.finrank ℂ W
  let reVec : Fin d → gaussianRealSpace μ hgauss := fun i ↦ (b i : gaussianComplex μ hgauss).ofLp.re
  let imVec : Fin d → gaussianRealSpace μ hgauss := fun i ↦ (b i : gaussianComplex μ hgauss).ofLp.im
  let W₀ : Submodule ℝ (gaussianRealSpace μ hgauss) :=
    Submodule.span ℝ (Set.range reVec ∪ Set.range imVec)
  have : FiniteDimensional ℝ W₀ :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).union (Set.finite_range _))
  have hre_im_mem : ∀ w ∈ W, w.ofLp.re ∈ W₀ ∧ w.ofLp.im ∈ W₀ := fun w hw ↦ by
    have hw_eq : w = ∑ i : Fin d, b.repr ⟨w, hw⟩ i • (b i : gaussianComplex μ hgauss) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (b.sum_repr ⟨w, hw⟩).symm
    rw [hw_eq]
    refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
    simp only [Finset.sum_insert hi, WithLp.ofLp_add, WithLp.ofLp_smul,
      TauCeti.Complexification.add_re, TauCeti.Complexification.add_im,
      TauCeti.Complexification.smul_re, TauCeti.Complexification.smul_im]
    exact ⟨W₀.add_mem (W₀.sub_mem (W₀.smul_mem _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩)))
        (W₀.smul_mem _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩)))) ih.1,
      W₀.add_mem (W₀.add_mem (W₀.smul_mem _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩)))
        (W₀.smul_mem _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩)))) ih.2⟩
  have hW₀_ne : W₀ ≠ ⊥ := fun hbot ↦ by
    have h0 := hre_im_mem w₀ hw₀_mem; rw [hbot, Submodule.mem_bot] at h0
    exact hw₀_ne (WithLp.ofLp_injective 2 (TauCeti.Complexification.ext h0.1 h0.2))
  have hW₀_inv : ∀ g : G, ∀ x ∈ W₀, shiftRealIso hstat hgauss g x ∈ W₀ := fun g x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem _ hmem =>
        rcases hmem with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [show shiftRealIso hstat hgauss g (reVec i) =
              (shiftComplexIso hstat hgauss g (b i)).ofLp.re from by
            rw [shiftComplexIso_ofLp, ContinuousLinearMap.complexify_apply_re]; rfl]
          exact (hre_im_mem _ (hW_inv g (b i) (b i).2)).1
        · rw [show shiftRealIso hstat hgauss g (imVec i) =
              (shiftComplexIso hstat hgauss g (b i)).ofLp.im from by
            rw [shiftComplexIso_ofLp, ContinuousLinearMap.complexify_apply_im]; rfl]
          exact (hre_im_mem _ (hW_inv g (b i) (b i).2)).2
    | zero => simp
    | add _ _ _ _ ha hb => simpa [map_add] using W₀.add_mem ha hb
    | smul _ _ _ ha => simpa [map_smul] using W₀.smul_mem _ ha
  let e := stdOrthonormalBasis ℝ W₀; let m := Module.finrank ℝ W₀
  have hm_pos : 0 < m := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hW₀_ne)
  let v : Fin m → Lp ℝ 2 μ := fun i ↦ (e i : gaussianRealSpace μ hgauss).1
  let Q : (G → ℝ) → ℝ := fun x ↦ ∑ i : Fin m, v i x ^ 2
  have hQ_meas : Measurable Q :=
    Finset.measurable_sum _ fun i _ ↦ (Lp.stronglyMeasurable (v i)).measurable.pow_const 2
  have hQ_01 : ∀ r : ℝ, μ {x | Q x ≤ r} = 0 ∨ μ {x | Q x ≤ r} = 1 := fun r ↦ by
    have hinv : ∀ g, shiftAction g ⁻¹' {x | Q x ≤ r} =ᵐ[μ] {x | Q x ≤ r} := fun g ↦
      (sum_sq_ae_invariant_of_orthonormal hstat hgauss e hW₀_inv g).mono fun x hx ↦ by
        change Q (shiftAction g x) ≤ r ↔ Q x ≤ r; rw [show Q (shiftAction g x) = Q x from hx]
    refine (herg {x | Q x ≤ r} (hQ_meas measurableSet_Iic) hinv).imp_right fun hc ↦ ?_
    have hcompl := measure_compl (hQ_meas (measurableSet_Iic : MeasurableSet (Set.Iic r)))
      (measure_ne_top μ _)
    change μ {x | Q x ≤ r}ᶜ = μ Set.univ - μ {x | Q x ≤ r} at hcompl
    rw [hc, measure_univ] at hcompl
    exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
      (tsub_eq_zero_iff_le.mp hcompl.symm)
  have hgauss_v := hasGaussianLaw_closure_fin_tuple hgauss hmean
    (fun i ↦ (e i : gaussianRealSpace μ hgauss))
  have hv_norm : ∀ i : Fin m, ‖v i‖ = 1 := fun i ↦ e.orthonormal.1 i
  have hv_cov : ∀ i j : Fin m, i ≠ j → cov[fun x ↦ (e i : gaussianRealSpace μ hgauss).1 x,
      fun x ↦ (e j : gaussianRealSpace μ hgauss).1 x; μ] = 0 := fun i j hij ↦ by
    rw [covariance_eq_sub (Lp.memLp (v i)) (Lp.memLp (v j)), hgauss_v.2 i, hgauss_v.2 j,
      mul_zero, sub_zero, ← show ⟪v i, v j⟫_ℝ = 0 from e.orthonormal.2 hij, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Pi.mul_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm])
  have hv_indep : iIndepFun (fun i x ↦ (e i : gaussianRealSpace μ hgauss).1 x) μ :=
    hgauss_v.1.iIndepFun_of_covariance_eq_zero hv_cov
  have hv_law : ∀ i : Fin m, μ.map (v i) = gaussianReal 0 1 := fun i ↦ by
    have hv_var : Var[v i; μ] = 1 := by
      rw [variance_eq_integral (Lp.aestronglyMeasurable (v i)).aemeasurable, hgauss_v.2 i]
      have hsq := Lp.integral_norm_sq_eq_norm_sq (v i); rw [hv_norm i, one_pow] at hsq
      simpa [Real.norm_eq_abs] using hsq
    rw [(hgauss_v.1.eval i).map_eq_gaussianReal, hgauss_v.2 i, hv_var, Real.toNNReal_one]
  have hEQ : ∫ x, Q x ∂μ = m := by
    rw [integral_finsetSum _ fun i _ ↦ (Lp.memLp (v i)).integrable_sq]
    have h1 : ∀ i : Fin m, ∫ x, v i x ^ 2 ∂μ = 1 := fun i ↦ by
      have hsq := Lp.integral_norm_sq_eq_norm_sq (v i); rw [hv_norm i, one_pow] at hsq
      simpa [Real.norm_eq_abs] using hsq
    simp [h1]
  have hQ_const : ∃ c : ℝ, Q =ᵐ[μ] fun _ ↦ c := by
    let S : Set ℝ := {r : ℝ | μ {x | Q x ≤ r} = 1}
    have hS_bdd : BddBelow S := ⟨0, fun r hr ↦ by
      by_contra hr0; push Not at hr0
      have hsub : {x | Q x ≤ r} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        (hr0.trans_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).not_ge hx
      have hr' : μ {x | Q x ≤ r} = 1 := hr; rw [hsub, measure_empty] at hr'; exact zero_ne_one hr'⟩
    have hS_ne : S.Nonempty := by
      by_contra hne
      have huniv : (⋃ n : ℕ, {x | Q x ≤ (n : ℝ)}) = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦
        Set.mem_iUnion.mpr (exists_nat_ge (Q x))
      have hzero : μ Set.univ = 0 := huniv ▸ measure_iUnion_null fun n ↦
        (hQ_01 n).resolve_right fun h1 ↦ hne ⟨n, h1⟩
      simp at hzero
    refine ⟨sInf S, ?_⟩
    have hinv_pos : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun _ ↦ by positivity
    have hle : ∀ᵐ x ∂μ, Q x ≤ sInf S := by
      have hn : ∀ n : ℕ, μ {x | sInf S + ((n : ℝ) + 1)⁻¹ < Q x} = 0 := fun n ↦ by
        obtain ⟨r, hrS, hr_lt⟩ := Real.lt_sInf_add_pos hS_ne (hinv_pos n)
        refine measure_mono_null (fun x hx ↦ ?_) (by
          rw [measure_compl (hQ_meas (measurableSet_Iic : MeasurableSet (Set.Iic r)))
              (measure_ne_top μ _),
            show μ (Q ⁻¹' Iic r) = 1 from hrS, measure_univ, tsub_self])
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq,
          not_le] at hx ⊢
        linarith
      rw [ae_iff, show {x | ¬Q x ≤ sInf S} = ⋃ n : ℕ, {x | sInf S + ((n : ℝ) + 1)⁻¹ < Q x} from by
        ext x; simp only [not_le, Set.mem_ofPred_eq, Set.mem_iUnion]
        refine ⟨fun (h : sInf S < Q x) ↦ ?_, fun ⟨n, h⟩ ↦ by linarith [hinv_pos n]⟩
        obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
        exact ⟨n, by rw [one_div] at hn'; linarith⟩]
      exact measure_iUnion_null hn
    have hge : ∀ᵐ x ∂μ, sInf S ≤ Q x := by
      have hn : ∀ n : ℕ, μ {x | Q x ≤ sInf S - ((n : ℝ) + 1)⁻¹} = 0 := fun n ↦
        (hQ_01 _).resolve_right fun h1 ↦ by
          have := csInf_le hS_bdd h1; linarith [hinv_pos n]
      rw [ae_iff, show {x | ¬sInf S ≤ Q x} = ⋃ n : ℕ, {x | Q x ≤ sInf S - ((n : ℝ) + 1)⁻¹} from by
        ext x; simp only [not_le, Set.mem_ofPred_eq, Set.mem_iUnion]
        refine ⟨fun (h : Q x < sInf S) ↦ ?_, fun ⟨n, h⟩ ↦ by linarith [hinv_pos n]⟩
        obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
        exact ⟨n, by rw [one_div] at hn'; linarith⟩]
      exact measure_iUnion_null hn
    filter_upwards [hle, hge] with x h1 h2; exact le_antisymm h1 h2
  obtain ⟨c, hc⟩ := hQ_const
  have hcm : c = m := by
    have := integral_congr_ae hc
    rw [hEQ, integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_mul] at this
    exact this.symm
  have hEQ2_const : ∫ x, Q x ^ 2 ∂μ = (m : ℝ) ^ 2 := by
    have hae2 : (fun x ↦ Q x ^ 2) =ᵐ[μ] fun _ ↦ (m : ℝ) ^ 2 :=
      hc.mono fun x hx ↦ by dsimp only; rw [hx, hcm]
    rw [integral_congr_ae hae2, integral_const, smul_eq_mul, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul]
  have hv2_int : ∀ i : Fin m, Integrable (fun x ↦ v i x ^ 2) μ := fun i ↦
    (Lp.memLp (v i)).integrable_sq
  have hv4_int : ∀ i : Fin m, Integrable (fun x ↦ v i x ^ 4) μ := fun i ↦ by
    refine (((hgauss_v.1.eval i).memLp (p := 4) (by norm_num)).integrable_norm_rpow
      (by norm_num) (by norm_num)).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, ENNReal.toReal_ofNat, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    exact (by decide : Even 4).pow_abs (v i x)
  have hE4 : ∀ i : Fin m, ∫ x, v i x ^ 4 ∂μ = 3 := fun i ↦ by
    have hm : ∫ y : ℝ, y ^ 4 ∂(μ.map (v i)) = ∫ x, v i x ^ 4 ∂μ :=
      integral_map (Lp.stronglyMeasurable (v i)).measurable.aemeasurable (by fun_prop)
    rw [← hm, hv_law i]; simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have hE22 : ∀ i j : Fin m, i ≠ j → ∫ x, v i x ^ 2 * v j x ^ 2 ∂μ = 1 := fun i j hij ↦ by
    have hind : (fun x ↦ v i x ^ 2) ⟂ᵢ[μ] (fun x ↦ v j x ^ 2) :=
      (hv_indep.indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind (hv2_int i).aestronglyMeasurable
      (hv2_int j).aestronglyMeasurable]
    have hE2 : ∀ k : Fin m, ∫ x, v k x ^ 2 ∂μ = 1 := fun k ↦ by
      have hm : ∫ y : ℝ, y ^ 2 ∂(μ.map (v k)) = ∫ x, v k x ^ 2 ∂μ :=
        integral_map (Lp.stronglyMeasurable (v k)).measurable.aemeasurable (by fun_prop)
      rw [← hm, hv_law k]; simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    rw [hE2 i, hE2 j, mul_one]
  have hEQ2_gauss : ∫ x, Q x ^ 2 ∂μ = (m : ℝ) ^ 2 + 2 * (m : ℝ) := by
    have hpow : ∀ x, Q x ^ 2 = ∑ i : Fin m, ∑ j : Fin m, v i x ^ 2 * v j x ^ 2 := fun x ↦ by
      rw [sq]; simp only [Q, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [hpow]
    have hint_ij : ∀ i j : Fin m, Integrable (fun x ↦ v i x ^ 2 * v j x ^ 2) μ := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simpa [pow_succ, mul_assoc] using hv4_int i
      · exact IndepFun.integrable_mul ((hv_indep.indepFun hij).comp
          (measurable_id.pow_const 2) (measurable_id.pow_const 2)) (hv2_int i) (hv2_int j)
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    have hsplit : ∀ i : Fin m, (∫ x, ∑ j : Fin m, v i x ^ 2 * v j x ^ 2 ∂μ) = 2 + m := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ hint_ij i j,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : ∫ x, v i x ^ 2 * v i x ^ 2 ∂μ = 3 := by
        simpa [show ∀ r : ℝ, r ^ 2 * r ^ 2 = r ^ 4 from fun r ↦ by ring] using hE4 i
      have hoff : ∑ j ∈ Finset.univ.erase i, ∫ x, v i x ^ 2 * v j x ^ 2 ∂μ = (m : ℝ) - 1 := by
        rw [Finset.sum_congr rfl fun j hj ↦ hE22 i j (Finset.ne_of_mem_erase hj).symm,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.succ_le_of_lt hm_pos), Nat.cast_one]
      rw [hdiag, hoff]; ring
    simp_rw [hsplit, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  linarith [hEQ2_const, hEQ2_gauss]

private noncomputable def wickFun {G : Type*} {μ : Measure (G → ℝ)}
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (h₁ h₂ : gaussianRealSpace μ hgauss) (p : (G → ℝ) × (G → ℝ)) : ℂ :=
  Complex.exp (Complex.I * ((h₁.1 p.1 + h₂.1 p.2 : ℝ) : ℂ) +
    (((‖h₁‖ ^ 2 + ‖h₂‖ ^ 2 : ℝ) : ℂ) / 2))

private theorem memLp_wickFun {G : Type*} {μ : Measure (G → ℝ)} [IsProbabilityMeasure μ]
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (h₁ h₂ : gaussianRealSpace μ hgauss) :
    MemLp (wickFun hgauss h₁ h₂) 2 (μ.prod μ) := by
  have hm1 : AEStronglyMeasurable (fun p : (G → ℝ) × (G → ℝ) ↦ h₁.1 p.1) (μ.prod μ) :=
    (Lp.aestronglyMeasurable h₁.1).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hm2 : AEStronglyMeasurable (fun p : (G → ℝ) × (G → ℝ) ↦ h₂.1 p.2) (μ.prod μ) :=
    (Lp.aestronglyMeasurable h₂.1).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hmeas : AEStronglyMeasurable (wickFun hgauss h₁ h₂) (μ.prod μ) :=
    (Continuous.cexp ((continuous_const.mul (Complex.continuous_ofReal)).add
      continuous_const)).comp_aestronglyMeasurable (hm1.add hm2)
  refine MemLp.of_bound hmeas (Real.exp ((‖h₁‖ ^ 2 + ‖h₂‖ ^ 2) / 2))
    (Eventually.of_forall fun p ↦ ?_)
  rw [wickFun, Complex.norm_exp]; simp [sq]

private noncomputable def wickLp {G : Type*} {μ : Measure (G → ℝ)} [IsProbabilityMeasure μ]
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (h₁ h₂ : gaussianRealSpace μ hgauss) : Lp ℂ 2 (μ.prod μ) :=
  (memLp_wickFun hgauss h₁ h₂).toLp (wickFun hgauss h₁ h₂)

private noncomputable def wickArg {G : Type*} {μ : Measure (G → ℝ)}
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (h₁ h₂ : gaussianRealSpace μ hgauss) : gaussianComplexProd μ hgauss :=
  WithLp.toLp 2 (Complex.I • WithLp.toLp 2 (TauCeti.Complexification.ofReal h₁),
    Complex.I • WithLp.toLp 2 (TauCeti.Complexification.ofReal h₂))

private theorem integral_wick1d {G : Type*} {μ : Measure (G → ℝ)} [IsProbabilityMeasure μ]
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (hmean : ∀ g, ∫ x, x g ∂μ = 0) (a b : gaussianRealSpace μ hgauss) :
    (∫ x, starRingEnd ℂ (Complex.exp (Complex.I * (a.1 x : ℂ) + (‖a‖ ^ 2 : ℂ) / 2)) *
      Complex.exp (Complex.I * (b.1 x : ℂ) + (‖b‖ ^ 2 : ℂ) / 2) ∂μ) =
    Complex.exp (⟪a, b⟫_ℝ : ℂ) := by
  have hlaw := hasGaussianLaw_closure_fin_tuple hgauss hmean ![b - a]
  have hae : (fun x ↦ (![b - a] 0).1 x) =ᵐ[μ] fun x ↦ b.1 x - a.1 x := Lp.coeFn_sub b.1 a.1
  have hdiff_law : HasGaussianLaw (fun x ↦ b.1 x - a.1 x) μ := (hlaw.1.eval 0).congr hae
  have hdiff_mean : ∫ x, b.1 x - a.1 x ∂μ = 0 := by
    rw [← integral_congr_ae hae]; exact hlaw.2 0
  have hdiff_var : Var[fun x ↦ b.1 x - a.1 x; μ] = ‖b - a‖ ^ 2 := by
    rw [variance_eq_integral hdiff_law.aemeasurable, hdiff_mean,
      show ‖b - a‖ = ‖b.1 - a.1‖ from rfl, ← Lp.integral_norm_sq_eq_norm_sq (b.1 - a.1)]
    exact integral_congr_ae (hae.mono fun x hx ↦ by simp [← hx, Real.norm_eq_abs])
  have hchar := hdiff_law.charFunDual_map_eq_fun (ContinuousLinearMap.id ℝ ℝ)
  rw [charFunDual_apply, integral_map hdiff_law.aemeasurable (by fun_prop)] at hchar
  simp only [ContinuousLinearMap.id_apply, hdiff_mean, hdiff_var, ofReal_zero, zero_mul,
    zero_sub] at hchar
  have hconj : ∀ x, starRingEnd ℂ (Complex.exp (Complex.I * (a.1 x : ℂ) + (‖a‖ ^ 2 : ℂ) / 2)) *
      Complex.exp (Complex.I * (b.1 x : ℂ) + (‖b‖ ^ 2 : ℂ) / 2) =
      Complex.exp (((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) / 2) *
        Complex.exp (((b.1 x - a.1 x : ℝ) : ℂ) * Complex.I) := fun x ↦ by
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_add, map_mul, map_div₀, map_pow, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  simp_rw [hconj, integral_const_mul]
  change Complex.exp (((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) / 2) *
      (∫ x, Complex.exp (((b.1 x - a.1 x : ℝ) : ℂ) * Complex.I) ∂μ) = _
  rw [hchar, ← Complex.exp_add]; congr 1
  have hpol : ‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖b - a‖ ^ 2 = 2 * ⟪a, b⟫_ℝ := by
    rw [norm_sub_sq_real, real_inner_comm]; ring
  rw [show (((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) / 2) + -(↑(‖b - a‖ ^ 2) / 2) =
      ((‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖b - a‖ ^ 2 : ℝ) : ℂ) / 2 by push_cast; ring, hpol]
  push_cast; ring

private theorem inner_wickLp_eq_expVec {G : Type*} {μ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ]
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (hmean : ∀ g, ∫ x, x g ∂μ = 0) (h₁ h₂ k₁ k₂ : gaussianRealSpace μ hgauss) :
    ⟪wickLp hgauss h₁ h₂, wickLp hgauss k₁ k₂⟫_ℂ =
      ⟪SymmetricFock.expVec (wickArg hgauss h₁ h₂),
        SymmetricFock.expVec (wickArg hgauss k₁ k₂)⟫_ℂ := by
  rw [L2.inner_def, SymmetricFock.inner_expVec]
  have hae : (fun p : (G → ℝ) × (G → ℝ) ↦
      ⟪wickLp hgauss h₁ h₂ p, wickLp hgauss k₁ k₂ p⟫_ℂ) =ᵐ[μ.prod μ]
      fun p ↦ (starRingEnd ℂ (Complex.exp (Complex.I * (h₁.1 p.1 : ℂ) + (‖h₁‖ ^ 2 : ℂ) / 2)) *
        Complex.exp (Complex.I * (k₁.1 p.1 : ℂ) + (‖k₁‖ ^ 2 : ℂ) / 2)) *
        (starRingEnd ℂ (Complex.exp (Complex.I * (h₂.1 p.2 : ℂ) + (‖h₂‖ ^ 2 : ℂ) / 2)) *
          Complex.exp (Complex.I * (k₂.1 p.2 : ℂ) + (‖k₂‖ ^ 2 : ℂ) / 2)) := by
    filter_upwards [(memLp_wickFun hgauss h₁ h₂).coeFn_toLp,
      (memLp_wickFun hgauss k₁ k₂).coeFn_toLp] with p hp1 hp2
    rw [show wickLp hgauss h₁ h₂ p = _ from hp1, show wickLp hgauss k₁ k₂ p = _ from hp2,
      wickFun, wickFun, RCLike.inner_apply, mul_comm (starRingEnd ℂ _)]
    simp only [Complex.ofReal_add, mul_add, add_div, Complex.exp_add, map_mul]
    push_cast; ring
  rw [integral_congr_ae hae,
    integral_prod_mul (μ := μ) (ν := μ)
      (fun x ↦ starRingEnd ℂ (Complex.exp (Complex.I * (h₁.1 x : ℂ) + (‖h₁‖ ^ 2 : ℂ) / 2)) *
        Complex.exp (Complex.I * (k₁.1 x : ℂ) + (‖k₁‖ ^ 2 : ℂ) / 2))
      (fun y ↦ starRingEnd ℂ (Complex.exp (Complex.I * (h₂.1 y : ℂ) + (‖h₂‖ ^ 2 : ℂ) / 2)) *
        Complex.exp (Complex.I * (k₂.1 y : ℂ) + (‖k₂‖ ^ 2 : ℂ) / 2)),
    integral_wick1d hgauss hmean h₁ k₁, integral_wick1d hgauss hmean h₂ k₂, ← Complex.exp_add]
  congr 1
  simp only [wickArg, WithLp.prod_inner_apply]
  have hid : ∀ a b : gaussianRealSpace μ hgauss,
      ⟪Complex.I • WithLp.toLp 2 (TauCeti.Complexification.ofReal a),
        Complex.I • WithLp.toLp 2 (TauCeti.Complexification.ofReal b)⟫_ℂ =
        (⟪a, b⟫_ℝ : ℂ) := fun a b ↦ by
    rw [@inner_smul_left ℂ _ _ _ _ _ _ Complex.I, @inner_smul_right ℂ _ _ _ _ _ _ Complex.I]
    apply Complex.ext <;> simp [Complex.conj_I]
  rw [hid h₁ k₁, hid h₂ k₂, ← Complex.ofReal_add]

private noncomputable def wickSubmodule {G : Type*} {μ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ]
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ) :
    Submodule ℂ (Lp ℂ 2 (μ.prod μ)) :=
  Submodule.span ℂ (Set.range (fun p : gaussianRealSpace μ hgauss ×
    gaussianRealSpace μ hgauss ↦ wickLp hgauss p.1 p.2))

private theorem dense_wickSpan {G : Type*} {μ : Measure (G → ℝ)} [IsProbabilityMeasure μ]
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ) :
    DenseRange (wickSubmodule hgauss).subtypeL := by
  classical
  have hd : Dense (wickSubmodule hgauss : Set (Lp ℂ 2 (μ.prod μ))) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro F hF
    have hF_orth : ∀ h₁ h₂ : gaussianRealSpace μ hgauss, ⟪wickLp hgauss h₁ h₂, F⟫_ℂ = 0 :=
      fun h₁ h₂ ↦ hF _ (Submodule.subset_span ⟨(h₁, h₂), rfl⟩)
    have hF_int_exp : ∀ h₁ h₂ : gaussianRealSpace μ hgauss,
        ∫ p : (G → ℝ) × (G → ℝ),
          F p * Complex.exp (Complex.I * ((h₁.1 p.1 + h₂.1 p.2 : ℝ) : ℂ)) ∂(μ.prod μ) = 0 :=
        fun h₁ h₂ ↦ by
      have hneg := hF_orth (-h₁) (-h₂); rw [L2.inner_def] at hneg
      have hae2 : (fun p : (G → ℝ) × (G → ℝ) ↦ ⟪wickLp hgauss (-h₁) (-h₂) p, F p⟫_ℂ) =ᵐ[μ.prod μ]
          fun p ↦ Complex.exp (((‖h₁‖ ^ 2 + ‖h₂‖ ^ 2 : ℝ) : ℂ) / 2) *
            (F p * Complex.exp (Complex.I * ((h₁.1 p.1 + h₂.1 p.2 : ℝ) : ℂ))) := by
        filter_upwards [(memLp_wickFun hgauss (-h₁) (-h₂)).coeFn_toLp,
          Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_neg h₁.1),
          Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_neg h₂.1)] with p hp hp1 hp2
        rw [show wickLp hgauss (-h₁) (-h₂) p = _ from hp, wickFun, RCLike.inner_apply,
          ← Complex.exp_conj, show (-h₁).1 p.1 = -h₁.1 p.1 from hp1,
          show (-h₂).1 p.2 = -h₂.1 p.2 from hp2, norm_neg, norm_neg,
          mul_left_comm (Complex.exp _) (F p), ← Complex.exp_add]
        congr 2
        simp only [map_add, map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
        push_cast; ring
      rw [integral_congr_ae hae2, integral_const_mul, mul_eq_zero] at hneg
      exact hneg.resolve_left (Complex.exp_ne_zero _)
    have hF_int : Integrable (fun p : (G → ℝ) × (G → ℝ) ↦ F p) (μ.prod μ) :=
      (Lp.memLp F).integrable one_le_two
    have hF_cyl : ∀ (s t : Finset G) (A : Set (s → ℝ)) (B : Set (t → ℝ)),
        MeasurableSet A → MeasurableSet B →
        ∫ p in ((fun x : G → ℝ ↦ fun g : s ↦ x g) ⁻¹' A) ×ˢ
            ((fun y : G → ℝ ↦ fun h : t ↦ y h) ⁻¹' B), F p ∂(μ.prod μ) = 0 := by
      intro s t A B hA hB
      let phase : (s → ℝ) → (t → ℝ) → (G → ℝ) × (G → ℝ) → ℝ :=
        fun u v p ↦ ∑ g : s, u g * p.1 g + ∑ h : t, v h * p.2 h
      have hexp_meas : ∀ u v, AEStronglyMeasurable
          (fun p ↦ Complex.exp (Complex.I * (phase u v p : ℂ))) (μ.prod μ) := fun u v ↦ by
        have hm : Measurable (phase u v) :=
          (Finset.measurable_sum _ fun g _ ↦ measurable_const.mul
            ((measurable_pi_apply g.1).comp measurable_fst)).add
            (Finset.measurable_sum _ fun h _ ↦ measurable_const.mul
              ((measurable_pi_apply h.1).comp measurable_snd))
        exact ((Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).measurable.comp
          hm).aestronglyMeasurable
      have ha_sum : ∀ (r : Finset G) (w : r → ℝ),
          (fun x : G → ℝ ↦ (∑ g : r, w g • coordLp hgauss g.1 : Lp ℝ 2 μ) x) =ᵐ[μ]
          fun x ↦ ∑ g : r, w g * x g := fun r w ↦ by
        filter_upwards [coeFn_finset_sum_lp Finset.univ w (fun g : r ↦ coordLp hgauss g.1),
          ae_all_iff.mpr fun g : r ↦ (memLp_coordFun hgauss g.1).coeFn_toLp] with x hx hxa
        rw [hx]
        exact Finset.sum_congr rfl fun g _ ↦ by
          rw [smul_eq_mul, show coordLp hgauss g.1 x = x g.1 from hxa g]
      have hre_im : ∀ u v,
          (∫ p, ((F p).re : ℂ) * Complex.exp (Complex.I * (phase u v p : ℂ)) ∂(μ.prod μ) = 0) ∧
          (∫ p, ((F p).im : ℂ) * Complex.exp (Complex.I * (phase u v p : ℂ)) ∂(μ.prod μ) = 0) :=
          fun u v ↦ by
        let h₁ : gaussianRealSpace μ hgauss := ⟨∑ g : s, u g • coordLp hgauss g,
          Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun g _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨g.1, rfl⟩))⟩
        let h₂ : gaussianRealSpace μ hgauss := ⟨∑ h : t, v h • coordLp hgauss h,
          Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun h _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨h.1, rfl⟩))⟩
        have hae_pos : (fun p : (G → ℝ) × (G → ℝ) ↦ h₁.1 p.1 + h₂.1 p.2) =ᵐ[μ.prod μ]
            phase u v := by
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (ha_sum s u),
            Measure.quasiMeasurePreserving_snd.ae_eq_comp (ha_sum t v)] with p hp1 hp2
          exact congrArg₂ (· + ·) hp1 hp2
        have hpos : ∫ p, F p * Complex.exp (Complex.I * (phase u v p : ℂ)) ∂(μ.prod μ) = 0 := by
          rw [← hF_int_exp h₁ h₂]
          exact integral_congr_ae (hae_pos.mono fun p hp ↦ by dsimp only; rw [← hp])
        have hneg : ∫ p, F p * Complex.exp (Complex.I * (phase (-u) (-v) p : ℂ))
            ∂(μ.prod μ) = 0 := by
          rw [← hF_int_exp (-h₁) (-h₂)]
          refine integral_congr_ae ?_
          filter_upwards [hae_pos,
            Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_neg h₁.1),
            Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_neg h₂.1)] with p hp hp1 hp2
          have hex : (-h₁).1 p.1 + (-h₂).1 p.2 = phase (-u) (-v) p := by
            rw [show (-h₁).1 p.1 = -h₁.1 p.1 from hp1, show (-h₂).1 p.2 = -h₂.1 p.2 from hp2,
              ← neg_add, hp]
            simp [phase, neg_mul, Finset.sum_neg_distrib]; ring
          rw [← hex]
        have hneg_conj : ∫ p, starRingEnd ℂ (F p) *
            Complex.exp (Complex.I * (phase u v p : ℂ)) ∂(μ.prod μ) = 0 := by
          have hc := congrArg (starRingEnd ℂ) hneg
          rw [map_zero, ← integral_conj] at hc
          refine (integral_congr_ae (Eventually.of_forall fun p ↦ ?_)).trans hc
          rw [map_mul, ← Complex.exp_conj]; congr 2
          simp only [phase, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_add,
            Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul, map_mul, map_add, map_neg,
            map_sum, Complex.conj_I, Complex.conj_ofReal]
          ring
        have hbdd : ∀ p, ‖Complex.exp (Complex.I * (phase u v p : ℂ))‖ ≤ 1 := fun p ↦ by
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        have hF_conj : Integrable (fun p ↦ starRingEnd ℂ (F p)) (μ.prod μ) :=
          ⟨Complex.continuous_conj.comp_aestronglyMeasurable hF_int.1,
            by simpa [HasFiniteIntegral] using hF_int.2⟩
        have hsum := integral_add (hF_int.mul_bdd (hexp_meas u v) (Eventually.of_forall hbdd))
          (hF_conj.mul_bdd (hexp_meas u v) (Eventually.of_forall hbdd))
        rw [hpos, hneg_conj, add_zero] at hsum
        have hsub := integral_sub (hF_int.mul_bdd (hexp_meas u v) (Eventually.of_forall hbdd))
          (hF_conj.mul_bdd (hexp_meas u v) (Eventually.of_forall hbdd))
        rw [hpos, hneg_conj, sub_zero] at hsub
        refine ⟨?_, ?_⟩
        · have hid : (fun p ↦ ((F p).re : ℂ) * Complex.exp (Complex.I * (phase u v p : ℂ))) =
              fun p ↦ (2 : ℂ)⁻¹ * (F p * Complex.exp (Complex.I * (phase u v p : ℂ)) +
                starRingEnd ℂ (F p) * Complex.exp (Complex.I * (phase u v p : ℂ))) := by
            ext p; rw [← add_mul, ← mul_assoc]; congr 1
            apply Complex.ext <;> simp; ring
          rw [hid, integral_const_mul, show (∫ p, F p * _ + _ ∂(μ.prod μ)) = 0 from hsum, mul_zero]
        · have hid : (fun p ↦ ((F p).im : ℂ) * Complex.exp (Complex.I * (phase u v p : ℂ))) =
              fun p ↦ -(Complex.I / 2) * (F p * Complex.exp (Complex.I * (phase u v p : ℂ)) -
                starRingEnd ℂ (F p) * Complex.exp (Complex.I * (phase u v p : ℂ))) := by
            ext p; rw [← sub_mul, ← mul_assoc]; congr 1
            apply Complex.ext <;> simp; ring
          rw [hid, integral_const_mul, show (∫ p, F p * _ - _ ∂(μ.prod μ)) = 0 from hsub, mul_zero]
      have hsplit_real : ∀ f : ((G → ℝ) × (G → ℝ)) → ℝ, Integrable f (μ.prod μ) →
          (∀ u v, ∫ p, (f p : ℂ) * Complex.exp (Complex.I * (phase u v p : ℂ))
            ∂(μ.prod μ) = 0) →
          ∫ p in ((fun x : G → ℝ ↦ fun g : s ↦ x g) ⁻¹' A) ×ˢ
            ((fun y : G → ℝ ↦ fun h : t ↦ y h) ⁻¹' B), f p ∂(μ.prod μ) = 0 := by
        intro f hf hf_char
        let fp : ((G → ℝ) × (G → ℝ)) → ℝ := fun p ↦ max (f p) 0
        let fn : ((G → ℝ) × (G → ℝ)) → ℝ := fun p ↦ max (-f p) 0
        have hfp_int : Integrable fp (μ.prod μ) := hf.pos_part
        have hfn_int : Integrable fn (μ.prod μ) := hf.neg_part
        let π : (G → ℝ) × (G → ℝ) → (s → ℝ) × (t → ℝ) :=
          fun p ↦ (fun g : s ↦ p.1 g, fun h : t ↦ p.2 h)
        have hπ_meas : Measurable π :=
          (measurable_pi_iff.mpr fun g ↦ (measurable_pi_apply g.1).comp measurable_fst).prodMk
            (measurable_pi_iff.mpr fun h ↦ (measurable_pi_apply h.1).comp measurable_snd)
        let νp := ((μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (fp p))).map π
        let νn := ((μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (fn p))).map π
        have : IsFiniteMeasure ((μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (fp p))) :=
          isFiniteMeasure_withDensity_ofReal hfp_int.2
        have : IsFiniteMeasure ((μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (fn p))) :=
          isFiniteMeasure_withDensity_ofReal hfn_int.2
        have : IsFiniteMeasure νp := Measure.isFiniteMeasure_map _ π
        have : IsFiniteMeasure νn := Measure.isFiniteMeasure_map _ π
        have hchar_eq : charFunDual νp = charFunDual νn := by
          ext L
          let u : s → ℝ := fun g ↦ L (Pi.single g 1, 0)
          let v : t → ℝ := fun h ↦ L (0, Pi.single h 1)
          have hL_eval : ∀ q : (s → ℝ) × (t → ℝ), L q =
              ∑ g : s, u g * q.1 g + ∑ h : t, v h * q.2 h := fun q ↦ by
            have hq : q = (∑ g : s, q.1 g • (Pi.single g (1 : ℝ), (0 : t → ℝ))) +
                (∑ h : t, q.2 h • ((0 : s → ℝ), Pi.single h (1 : ℝ))) := by
              ext1 <;> ext i <;> simp [Finset.sum_apply, Pi.single_apply, Prod.fst_sum,
                Prod.snd_sum]
            conv_lhs => rw [hq, map_add, map_sum, map_sum]
            simp only [map_smul, smul_eq_mul, u, v, mul_comm]
          have heval_int : ∀ (φ : ((G → ℝ) × (G → ℝ)) → ℝ), Integrable φ (μ.prod μ) →
              (∀ p, 0 ≤ φ p) →
              charFunDual (((μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (φ p))).map π) L =
              ∫ p, (φ p : ℂ) * Complex.exp (Complex.I * (phase u v p : ℂ))
                ∂(μ.prod μ) := fun φ hφ hφ0 ↦ by
            rw [charFunDual_apply, integral_map hπ_meas.aemeasurable
              (Continuous.aestronglyMeasurable (by fun_prop)),
              integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
                (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
            exact integral_congr_ae (Eventually.of_forall fun p ↦ by
              simp only [ENNReal.toReal_ofReal (hφ0 p), hL_eval (π p), phase, π, Complex.real_smul,
                mul_comm Complex.I])
          rw [heval_int fp hfp_int (fun _ ↦ le_max_right _ _),
            heval_int fn hfn_int (fun _ ↦ le_max_right _ _), ← sub_eq_zero]
          have hbdd : ∀ p, ‖Complex.exp (Complex.I * (phase u v p : ℂ))‖ ≤ 1 := fun p ↦ by
            rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
          have hsub_φ := integral_sub
            (hfp_int.ofReal.mul_bdd (hexp_meas u v) (Eventually.of_forall hbdd))
            (hfn_int.ofReal.mul_bdd (hexp_meas u v) (Eventually.of_forall hbdd))
          have hsub_eq : (∫ p, (fp p : ℂ) * Complex.exp (Complex.I * (phase u v p : ℂ))
                ∂(μ.prod μ)) -
              (∫ p, (fn p : ℂ) * Complex.exp (Complex.I * (phase u v p : ℂ)) ∂(μ.prod μ)) =
              ∫ p, (f p : ℂ) * Complex.exp (Complex.I * (phase u v p : ℂ)) ∂(μ.prod μ) :=
            hsub_φ.symm.trans (integral_congr_ae (Eventually.of_forall fun p ↦ by
              dsimp only [fp, fn]; rw [← sub_mul]; congr 1
              norm_cast; rw [max_zero_sub_max_neg_zero_eq_self]; rfl))
          exact hsub_eq.trans (hf_char u v)
        have hset := congrArg (fun m : Measure ((s → ℝ) × (t → ℝ)) ↦ (m (A ×ˢ B)).toReal)
          (Measure.ext_of_charFunDual hchar_eq)
        have hmeas_AB : MeasurableSet (A ×ˢ B) := hA.prod hB
        have hset_int : ∀ (φ : ((G → ℝ) × (G → ℝ)) → ℝ), Integrable φ (μ.prod μ) →
            (∀ p, 0 ≤ φ p) →
            (((μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (φ p))).map π (A ×ˢ B)).toReal =
            ∫ p in π ⁻¹' (A ×ˢ B), φ p ∂(μ.prod μ) := fun φ hφ hφ0 ↦ by
          rw [Measure.map_apply hπ_meas hmeas_AB, withDensity_apply _ (hπ_meas hmeas_AB),
            ← integral_toReal (hφ.1.aemeasurable.restrict.ennreal_ofReal)
              (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
          exact setIntegral_congr_fun (hπ_meas hmeas_AB) fun p _ ↦ ENNReal.toReal_ofReal (hφ0 p)
        rw [hset_int fp hfp_int (fun _ ↦ le_max_right _ _),
          hset_int fn hfn_int (fun _ ↦ le_max_right _ _), ← sub_eq_zero,
          ← integral_sub hfp_int.integrableOn hfn_int.integrableOn] at hset
        exact (setIntegral_congr_fun (hπ_meas hmeas_AB) fun p _ ↦
          max_zero_sub_max_neg_zero_eq_self (f p)).symm.trans hset
      have hre0 := hsplit_real (fun p ↦ (F p).re) hF_int.re fun u v ↦ (hre_im u v).1
      have him0 := hsplit_real (fun p ↦ (F p).im) hF_int.im fun u v ↦ (hre_im u v).2
      let S := ((fun x : G → ℝ ↦ fun g : s ↦ x g) ⁻¹' A) ×ˢ
        ((fun y : G → ℝ ↦ fun h : t ↦ y h) ⁻¹' B)
      have hS_meas : MeasurableSet S :=
        ((measurable_pi_iff.mpr fun g ↦ measurable_pi_apply g.1) hA).prod
          ((measurable_pi_iff.mpr fun h ↦ measurable_pi_apply h.1) hB)
      have hi_re : Integrable (fun p ↦ ((F p).re : ℂ)) ((μ.prod μ).restrict S) :=
        (hF_int.re.ofReal : Integrable _ (μ.prod μ)).integrableOn
      have hi_im : Integrable (fun p ↦ Complex.I * ((F p).im : ℂ)) ((μ.prod μ).restrict S) :=
        ((hF_int.im.ofReal : Integrable _ (μ.prod μ)).const_mul Complex.I).integrableOn
      have hF_split : ∫ p in S, F p ∂(μ.prod μ) =
          ((∫ p in S, (F p).re ∂(μ.prod μ) : ℝ) : ℂ) +
          Complex.I * ((∫ p in S, (F p).im ∂(μ.prod μ) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
          ← integral_add hi_re hi_im]
        exact setIntegral_congr_fun hS_meas fun p _ ↦ by
          rw [mul_comm Complex.I]; exact (Complex.re_add_im (F p)).symm
      rw [hF_split, hre0, him0]; simp
    have hF_rect : ∀ A B : Set (G → ℝ), MeasurableSet A → MeasurableSet B →
        ∫ p in A ×ˢ B, F p ∂(μ.prod μ) = 0 := by
      have hpi_sq := isPiSystem_squareCylinders (α := fun _ : G ↦ ℝ)
        (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)
      have hcyl_left : ∀ (A : Set (G → ℝ)) (t : Finset G) (B : Set (t → ℝ)),
          MeasurableSet A → MeasurableSet B →
          ∫ p in A ×ˢ ((fun y : G → ℝ ↦ fun h : t ↦ y h) ⁻¹' B), F p ∂(μ.prod μ) = 0 := by
        intro A t B hA hB
        have hB' : MeasurableSet ((fun y : G → ℝ ↦ fun h : t ↦ y h) ⁻¹' B) :=
          (measurable_pi_iff.mpr fun h ↦ measurable_pi_apply h.1) hB
        induction A, hA using MeasurableSpace.induction_on_inter
          generateFrom_squareCylinders.symm hpi_sq with
        | empty => simp
        | basic A' hA' =>
            rw [squareCylinders_eq_iUnion_image] at hA'
            rcases Set.mem_iUnion.mp hA' with ⟨s, f, hf, rfl⟩
            rw [show (s : Set G).pi f =
              (fun x : G → ℝ ↦ fun g : s ↦ x g) ⁻¹' (Set.univ.pi fun g ↦ f g.1) from
                Set.ext fun x ↦ by simp [Set.mem_pi]]
            exact hF_cyl s t _ B (MeasurableSet.univ_pi fun g ↦ hf g.1 (Set.mem_univ _)) hB
        | compl A' hA' ih =>
            have hsplit : (A'ᶜ ×ˢ ((fun y : G → ℝ ↦ fun h : t ↦ y h) ⁻¹' B)) ∪
                (A' ×ˢ ((fun y : G → ℝ ↦ fun h : t ↦ y h) ⁻¹' B)) =
                Set.univ ×ˢ ((fun y : G → ℝ ↦ fun h : t ↦ y h) ⁻¹' B) := by ext p; simp; tauto
            have h0 := hF_cyl ∅ t Set.univ B MeasurableSet.univ hB
            rwa [show ((fun x : G → ℝ ↦ fun g : (∅ : Finset G) ↦ x g) ⁻¹' Set.univ) = Set.univ by
                simp, ← hsplit, setIntegral_union (disjoint_compl_left.set_prod_left _ _)
                (hA'.prod hB') hF_int.integrableOn hF_int.integrableOn, ih, add_zero] at h0
        | iUnion f hdisj hf ih =>
            rw [Set.iUnion_prod_const, integral_iUnion (fun i ↦ (hf i).prod hB')
              (fun i j hij ↦ (hdisj hij).set_prod_left _ _) hF_int.integrableOn]; simp [ih]
      intro A B hA hB
      induction B, hB using MeasurableSpace.induction_on_inter
        generateFrom_squareCylinders.symm hpi_sq with
      | empty => simp
      | basic B' hB' =>
          rw [squareCylinders_eq_iUnion_image] at hB'
          rcases Set.mem_iUnion.mp hB' with ⟨t, f, hf, rfl⟩
          rw [show (t : Set G).pi f =
            (fun y : G → ℝ ↦ fun h : t ↦ y h) ⁻¹' (Set.univ.pi fun h ↦ f h.1) from
              Set.ext fun y ↦ by simp [Set.mem_pi]]
          exact hcyl_left A t _ hA (MeasurableSet.univ_pi fun h ↦ hf h.1 (Set.mem_univ _))
      | compl B' hB' ih =>
          have hsplit : (A ×ˢ B'ᶜ) ∪ (A ×ˢ B') = A ×ˢ Set.univ := by ext p; simp; tauto
          have h0 := hcyl_left A ∅ Set.univ hA MeasurableSet.univ
          rwa [show ((fun y : G → ℝ ↦ fun h : (∅ : Finset G) ↦ y h) ⁻¹' Set.univ) = Set.univ by
              simp, ← hsplit, setIntegral_union (disjoint_compl_left.set_prod_right _ _)
              (hA.prod hB') hF_int.integrableOn hF_int.integrableOn, ih, add_zero] at h0
      | iUnion f hdisj hf ih =>
          rw [Set.prod_iUnion, integral_iUnion (fun i ↦ hA.prod (hf i))
            (fun i j hij ↦ (hdisj hij).set_prod_right _ _) hF_int.integrableOn]; simp [ih]
    have hF_all : ∀ E : Set ((G → ℝ) × (G → ℝ)), MeasurableSet E →
        ∫ p in E, F p ∂(μ.prod μ) = 0 := fun E hE ↦ by
      induction E, hE using MeasurableSpace.induction_on_inter
        generateFrom_prod.symm isPiSystem_prod with
      | empty => simp
      | basic E' hE' => rcases hE' with ⟨A, hA, B, hB, rfl⟩; exact hF_rect A B hA hB
      | compl E' hE' ih =>
          have h0 : ∫ p in Set.univ, F p ∂(μ.prod μ) = 0 := by
            simpa [Set.univ_prod_univ] using
              hF_rect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
          rwa [← Set.compl_union_self E', setIntegral_union disjoint_compl_left hE'
            hF_int.integrableOn hF_int.integrableOn, ih, add_zero] at h0
      | iUnion f hdisj hf ih => rw [integral_iUnion hf hdisj hF_int.integrableOn]; simp [ih]
    exact Lp.ext ((Lp.ae_eq_zero_of_forall_setIntegral_eq_zero F (by norm_num) ENNReal.ofNat_ne_top
      (fun _ _ _ ↦ hF_int.integrableOn) fun s hs _ ↦ hF_all s hs).trans
      (Lp.coeFn_zero ℂ 2 (μ.prod μ)).symm)
  intro F; rw [Metric.mem_closure_iff]; intro ε hε
  rcases Metric.mem_closure_iff.mp (hd F) ε hε with ⟨y, hy, hdist⟩
  exact ⟨y, ⟨⟨y, hy⟩, rfl⟩, hdist⟩

private noncomputable def wickEval {G : Type*} {μ : Measure (G → ℝ)} [IsProbabilityMeasure μ]
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ) :
    (gaussianRealSpace μ hgauss × gaussianRealSpace μ hgauss →₀ ℂ) →ₗ[ℂ] Lp ℂ 2 (μ.prod μ) :=
  Finsupp.linearCombination ℂ fun p : gaussianRealSpace μ hgauss ×
    gaussianRealSpace μ hgauss ↦ wickLp hgauss p.1 p.2

private noncomputable def expVecEval {G : Type*} {μ : Measure (G → ℝ)}
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ) :
    (gaussianRealSpace μ hgauss × gaussianRealSpace μ hgauss →₀ ℂ) →ₗ[ℂ]
      SymmetricFock.SymFock (gaussianComplexProd μ hgauss) :=
  Finsupp.linearCombination ℂ fun p : gaussianRealSpace μ hgauss ×
    gaussianRealSpace μ hgauss ↦ SymmetricFock.expVec (wickArg hgauss p.1 p.2)

private theorem wickSpan_norm_eq {G : Type*} {μ : Measure (G → ℝ)} [IsProbabilityMeasure μ]
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (hmean : ∀ g, ∫ x, x g ∂μ = 0)
    (α : gaussianRealSpace μ hgauss × gaussianRealSpace μ hgauss →₀ ℂ) :
    ‖expVecEval hgauss α‖ = ‖wickEval hgauss α‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj]
  push_cast
  rw [show (‖expVecEval hgauss α‖ ^ 2 : ℂ) = ⟪expVecEval hgauss α, expVecEval hgauss α⟫_ℂ from by
      exact_mod_cast (inner_self_eq_norm_sq_to_K (expVecEval hgauss α)).symm,
    show (‖wickEval hgauss α‖ ^ 2 : ℂ) = ⟪wickEval hgauss α, wickEval hgauss α⟫_ℂ from by
      exact_mod_cast (inner_self_eq_norm_sq_to_K (wickEval hgauss α)).symm]
  simp only [expVecEval, wickEval, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
    inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg _ (Finset.sum_congr rfl fun q _ ↦ ?_)
  rw [inner_wickLp_eq_expVec hgauss hmean q.1 q.2 p.1 p.2]

private theorem exists_finsupp_wickSubmodule {G : Type*} {μ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ]
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (x : wickSubmodule hgauss) :
    ∃ α : gaussianRealSpace μ hgauss × gaussianRealSpace μ hgauss →₀ ℂ,
      wickEval hgauss α = x.1 := by
  change x.1 ∈ LinearMap.range (wickEval hgauss)
  rw [wickEval, Finsupp.range_linearCombination]; exact x.2

private theorem wickExp_eq_of_wickLp_eq {G : Type*} {μ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ]
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (hmean : ∀ g, ∫ x, x g ∂μ = 0)
    (α β : gaussianRealSpace μ hgauss × gaussianRealSpace μ hgauss →₀ ℂ)
    (h : wickEval hgauss α = wickEval hgauss β) :
    expVecEval hgauss α = expVecEval hgauss β := by
  have hnorm := wickSpan_norm_eq hgauss hmean (α - β)
  rw [show wickEval hgauss (α - β) = 0 by rw [map_sub, h, sub_self], norm_zero, norm_eq_zero]
    at hnorm
  exact sub_eq_zero.mp (by rwa [map_sub] at hnorm)

private noncomputable def wickSpanLinear {G : Type*} {μ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ]
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (hmean : ∀ g, ∫ x, x g ∂μ = 0) :
    wickSubmodule hgauss →ₗ[ℂ] SymmetricFock.SymFock (gaussianComplexProd μ hgauss) where
  toFun x := expVecEval hgauss (exists_finsupp_wickSubmodule hgauss x).choose
  map_add' x y := by
    refine (wickExp_eq_of_wickLp_eq hgauss hmean _
      ((exists_finsupp_wickSubmodule hgauss x).choose +
        (exists_finsupp_wickSubmodule hgauss y).choose) ?_).trans (map_add _ _ _)
    rw [(exists_finsupp_wickSubmodule hgauss (x + y)).choose_spec, map_add,
      (exists_finsupp_wickSubmodule hgauss x).choose_spec,
      (exists_finsupp_wickSubmodule hgauss y).choose_spec, Submodule.coe_add]
  map_smul' c x := by
    refine (wickExp_eq_of_wickLp_eq hgauss hmean _
      (c • (exists_finsupp_wickSubmodule hgauss x).choose) ?_).trans (map_smul _ c _)
    rw [(exists_finsupp_wickSubmodule hgauss (c • x)).choose_spec, map_smul,
      (exists_finsupp_wickSubmodule hgauss x).choose_spec, Submodule.coe_smul]

private theorem norm_wickSpanLinear {G : Type*} {μ : Measure (G → ℝ)} [IsProbabilityMeasure μ]
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (hmean : ∀ g, ∫ x, x g ∂μ = 0) (x : wickSubmodule hgauss) :
    ‖wickSpanLinear hgauss hmean x‖ = ‖(wickSubmodule hgauss).subtypeL x‖ := by
  rcases exists_finsupp_wickSubmodule hgauss x with ⟨α, hα⟩
  change ‖expVecEval hgauss (exists_finsupp_wickSubmodule hgauss x).choose‖ = _
  rw [wickExp_eq_of_wickLp_eq hgauss hmean _ α
      ((exists_finsupp_wickSubmodule hgauss x).choose_spec.trans hα.symm),
    wickSpan_norm_eq hgauss hmean α, hα]; rfl

private noncomputable def wickIso {G : Type*} {μ : Measure (G → ℝ)} [IsProbabilityMeasure μ]
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (hmean : ∀ g, ∫ x, x g ∂μ = 0) :
    Lp ℂ 2 (μ.prod μ) →ₗᵢ[ℂ] SymmetricFock.SymFock (gaussianComplexProd μ hgauss) :=
  (wickSpanLinear hgauss hmean).extendOfIsometry (dense_wickSpan hgauss)
    (norm_wickSpanLinear hgauss hmean)

private theorem wickIso_apply_wickLp {G : Type*} {μ : Measure (G → ℝ)} [IsProbabilityMeasure μ]
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (hmean : ∀ g, ∫ x, x g ∂μ = 0) (h₁ h₂ : gaussianRealSpace μ hgauss) :
    wickIso hgauss hmean (wickLp hgauss h₁ h₂) =
      SymmetricFock.expVec (wickArg hgauss h₁ h₂) := by
  let x : wickSubmodule hgauss := ⟨wickLp hgauss h₁ h₂, Submodule.subset_span ⟨(h₁, h₂), rfl⟩⟩
  have hx := LinearMap.extendOfIsometry_eq (wickSpanLinear hgauss hmean) (dense_wickSpan hgauss)
    (norm_wickSpanLinear hgauss hmean) x
  change wickIso hgauss hmean ((wickSubmodule hgauss).subtypeL x) = wickSpanLinear hgauss hmean x
    at hx
  rw [show ((wickSubmodule hgauss).subtypeL x : Lp ℂ 2 (μ.prod μ)) = wickLp hgauss h₁ h₂ from rfl]
    at hx
  rw [hx]
  change expVecEval hgauss (exists_finsupp_wickSubmodule hgauss x).choose = _
  rw [wickExp_eq_of_wickLp_eq hgauss hmean _ (Finsupp.single (h₁, h₂) 1)
    ((exists_finsupp_wickSubmodule hgauss x).choose_spec.trans (by simp [wickEval, x]))]
  simp [expVecEval]

private noncomputable def shiftProdLp {G : Type*} [Group G] {μ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ] (hstat : ∀ g, MeasurePreserving (shiftAction g) μ μ) (g : G) :
    Lp ℂ 2 (μ.prod μ) ≃ₗᵢ[ℂ] Lp ℂ 2 (μ.prod μ) :=
  Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ
    ((hstat g).prod (hstat g)) ((hstat g⁻¹).prod (hstat g⁻¹))
    (EventuallyEq.of_eq (prodShift_inv_comp g))

private theorem shiftProdLp_wickLp {G : Type*} [Group G] {μ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ] (hstat : ∀ g, MeasurePreserving (shiftAction g) μ μ)
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (g : G) (h₁ h₂ : gaussianRealSpace μ hgauss) :
    shiftProdLp hstat g (wickLp hgauss h₁ h₂) =
      wickLp hgauss (shiftRealIso hstat hgauss g h₁) (shiftRealIso hstat hgauss g h₂) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ
      ((hstat g).prod (hstat g)) ((hstat g⁻¹).prod (hstat g⁻¹))
      (EventuallyEq.of_eq (prodShift_inv_comp g)) (wickLp hgauss h₁ h₂),
    ((hstat g).prod (hstat g)).quasiMeasurePreserving.ae_eq_comp
      (memLp_wickFun hgauss h₁ h₂).coeFn_toLp,
    (memLp_wickFun hgauss (shiftRealIso hstat hgauss g h₁)
      (shiftRealIso hstat hgauss g h₂)).coeFn_toLp,
    Measure.quasiMeasurePreserving_fst.ae_eq_comp
      (Lp.coeFn_compMeasurePreservingₗᵢEquiv (E := ℝ) (p := (2 : ℝ≥0∞)) ℝ
        (hstat g) (hstat g⁻¹) (EventuallyEq.of_eq (shiftAction_inv_comp g)) h₁.1),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp
      (Lp.coeFn_compMeasurePreservingₗᵢEquiv (E := ℝ) (p := (2 : ℝ≥0∞)) ℝ
        (hstat g) (hstat g⁻¹) (EventuallyEq.of_eq (shiftAction_inv_comp g)) h₂.1)]
    with p hp1 hp2 hp3 hp4 hp5
  change shiftProdLp hstat g (wickLp hgauss h₁ h₂) p = wickLp hgauss h₁ h₂ (prodShift g p) at hp1
  change wickLp hgauss h₁ h₂ (prodShift g p) = wickFun hgauss h₁ h₂ (prodShift g p) at hp2
  change wickLp hgauss (shiftRealIso hstat hgauss g h₁) (shiftRealIso hstat hgauss g h₂) p =
    wickFun hgauss (shiftRealIso hstat hgauss g h₁) (shiftRealIso hstat hgauss g h₂) p at hp3
  rw [hp1, hp2, hp3, wickFun, wickFun]
  simp [prodShift, show (shiftRealIso hstat hgauss g h₁).1 p.1 = h₁.1 (shiftAction g p.1) from hp4,
    show (shiftRealIso hstat hgauss g h₂).1 p.2 = h₂.1 (shiftAction g p.2) from hp5,
    (shiftRealIso hstat hgauss g).norm_map]

private theorem wickIso_intertwines {G : Type*} [Group G] {μ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ] (hstat : ∀ g, MeasurePreserving (shiftAction g) μ μ)
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (hmean : ∀ g, ∫ x, x g ∂μ = 0) (g : G) (f : Lp ℂ 2 (μ.prod μ)) :
    _root_.SymmetricFock.secondQuantUnitary ((shiftComplexIso hstat hgauss g).withLpProdCongr 2
      (shiftComplexIso hstat hgauss g)) (wickIso hgauss hmean f) =
      wickIso hgauss hmean (shiftProdLp hstat g f) := by
  have hcl : IsClosed {f : Lp ℂ 2 (μ.prod μ) |
      _root_.SymmetricFock.secondQuantUnitary ((shiftComplexIso hstat hgauss g).withLpProdCongr 2
        (shiftComplexIso hstat hgauss g)) (wickIso hgauss hmean f) =
        wickIso hgauss hmean (shiftProdLp hstat g f)} :=
    isClosed_eq
      ((_root_.SymmetricFock.secondQuantUnitary _).continuous.comp
        (wickIso hgauss hmean).continuous)
      ((wickIso hgauss hmean).continuous.comp (shiftProdLp hstat g).continuous)
  refine (dense_wickSpan hgauss).induction_on f hcl ?_
  rintro ⟨f, hf⟩
  change _root_.SymmetricFock.secondQuantUnitary ((shiftComplexIso hstat hgauss g).withLpProdCongr 2
      (shiftComplexIso hstat hgauss g)) (wickIso hgauss hmean f) =
    wickIso hgauss hmean (shiftProdLp hstat g f)
  induction hf using Submodule.span_induction with
  | mem _ hmem =>
      rcases hmem with ⟨⟨h₁, h₂⟩, rfl⟩
      rw [wickIso_apply_wickLp, _root_.SymmetricFock.secondQuantUnitary_expVec, shiftProdLp_wickLp,
        wickIso_apply_wickLp]
      congr 1; apply WithLp.ofLp_injective 2; ext1
      · exact shiftComplexIso_smul_ofReal hstat hgauss g Complex.I h₁
      · exact shiftComplexIso_smul_ofReal hstat hgauss g Complex.I h₂
  | zero => simp
  | add _ _ _ _ hx hy => simp only [map_add, hx, hy]
  | smul _ _ _ hx => simp only [map_smul, hx]

private theorem wickIso_one_eq_vacuum {G : Type*} {μ : Measure (G → ℝ)}
    [IsProbabilityMeasure μ]
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (hmean : ∀ g, ∫ x, x g ∂μ = 0) :
    wickIso hgauss hmean (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (μ.prod μ) _)
      (1 : ℂ)) = SymmetricFock.vacuum := by
  have h0_wick : wickLp hgauss 0 0 =
      indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (μ.prod μ) _) (1 : ℂ) := by
    apply Lp.ext
    filter_upwards [(memLp_wickFun hgauss 0 0).coeFn_toLp,
      indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := MeasurableSet.univ)
        (hμs := measure_ne_top (μ.prod μ) _) (c := 1),
      Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_zero ℝ 2 μ),
      Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_zero ℝ 2 μ)]
      with p hp1 hp2 hp3 hp4
    rw [show wickLp hgauss 0 0 p = _ from hp1, hp2, wickFun,
      show (0 : gaussianRealSpace μ hgauss).1 p.1 = 0 from hp3,
      show (0 : gaussianRealSpace μ hgauss).1 p.2 = 0 from hp4]; simp
  have harg0 : wickArg hgauss (0 : gaussianRealSpace μ hgauss) 0 = 0 := by
    apply WithLp.ofLp_injective 2; ext1 <;> simp [wickArg]
  rw [← h0_wick, wickIso_apply_wickLp hgauss hmean 0 0, harg0, SymmetricFock.expVec_zero_vec]

private theorem exists_scalar_wickIso_of_shiftProdLp_inv {G : Type*} [Group G]
    {μ : Measure (G → ℝ)} [IsProbabilityMeasure μ]
    (hstat : ∀ g, MeasurePreserving (shiftAction g) μ μ)
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (hmean : ∀ g, ∫ x, x g ∂μ = 0)
    (hnoinv : PaperLib.SymmetricFock.HasNoFiniteDimInvariantSubspace (shiftComplexIso hstat hgauss))
    {ψ : Lp ℂ 2 (μ.prod μ)} (hψ_inv : ∀ g : G, shiftProdLp hstat g ψ = ψ) :
    ∃ c : ℂ, wickIso hgauss hmean ψ = c • SymmetricFock.vacuum := by
  have : CompleteSpace (gaussianRealSpace μ hgauss) :=
    (isClosed_gaussianRealSpace μ hgauss).completeSpace_coe
  exact PaperLib.SymmetricFock.mem_span_vacuum_of_invariant_symFock_prod
    (shiftComplexIso hstat hgauss) hnoinv fun g ↦ by
    rw [wickIso_intertwines hstat hgauss hmean g ψ, hψ_inv g]

/-- Every ergodic stationary centered Gaussian $G$-process on path space `(G → ℝ, μ)` is
weakly mixing. -/
theorem MeasureTheory.gaussian_weaklyMixing_of_ergodic {G : Type*} [Group G]
    (μ : Measure (G → ℝ)) [IsProbabilityMeasure μ]
    (hstat : ∀ g : G, MeasurePreserving (fun (x : G → ℝ) h ↦ x (g⁻¹ * h)) μ μ)
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun (x : G → ℝ) (g : F) ↦ x g) μ)
    (hmean : ∀ g, ∫ x, x g ∂μ = 0)
    (herg : ∀ E : Set (G → ℝ), MeasurableSet E →
      (∀ g, (fun x h ↦ x (g⁻¹ * h)) ⁻¹' E =ᵐ[μ] E) → μ E = 0 ∨ μ Eᶜ = 0) :
    ∀ E : Set ((G → ℝ) × (G → ℝ)), MeasurableSet E →
      (∀ g, (fun p : (G → ℝ) × (G → ℝ) ↦
          (fun h ↦ p.1 (g⁻¹ * h), fun h ↦ p.2 (g⁻¹ * h))) ⁻¹' E =ᵐ[μ.prod μ] E) →
      (μ.prod μ) E = 0 ∨ (μ.prod μ) Eᶜ = 0 := by
  have hnoinv := ergodic_hasNoFiniteDimInvariantSubspace hstat hgauss hmean herg
  intro E hE hE_inv
  let ψ : Lp ℂ 2 (μ.prod μ) := indicatorConstLp 2 hE (measure_ne_top (μ.prod μ) _) (1 : ℂ)
  let oneUniv : Lp ℂ 2 (μ.prod μ) :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (μ.prod μ) _) (1 : ℂ)
  have hψ_inv : ∀ g : G, shiftProdLp hstat g ψ = ψ := fun g ↦ by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ
        ((hstat g).prod (hstat g)) ((hstat g⁻¹).prod (hstat g⁻¹))
        (EventuallyEq.of_eq (prodShift_inv_comp g)) ψ,
      ((hstat g).prod (hstat g)).quasiMeasurePreserving.ae_eq_comp
        (indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hE)
          (hμs := measure_ne_top (μ.prod μ) _) (c := 1)),
      indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hE)
        (hμs := measure_ne_top (μ.prod μ) _) (c := 1),
      indicator_ae_eq_of_ae_eq_set (hE_inv g) (f := fun _ ↦ (1 : ℂ))] with p h1 h2 h3 h4
    rw [show shiftProdLp hstat g ψ p = ψ (prodShift g p) from h1,
      show ψ (prodShift g p) = E.indicator (fun _ ↦ (1 : ℂ)) (prodShift g p) from h2, h3]
    exact h4
  obtain ⟨c, hc⟩ := exists_scalar_wickIso_of_shiftProdLp_inv hstat hgauss hmean hnoinv hψ_inv
  have hW_const : wickIso hgauss hmean (c • oneUniv) = c • SymmetricFock.vacuum :=
    (LinearIsometry.map_smul _ c oneUniv).trans
      (congrArg (c • ·) (wickIso_one_eq_vacuum hgauss hmean))
  have hψ_const : ψ = c • oneUniv := (wickIso hgauss hmean).injective (hc.trans hW_const.symm)
  have hae_const : E.indicator (fun _ ↦ (1 : ℂ)) =ᵐ[μ.prod μ] fun _ ↦ c := by
    filter_upwards [indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := hE)
        (hμs := measure_ne_top (μ.prod μ) _) (c := 1), Lp.coeFn_smul c oneUniv,
      indicatorConstLp_coeFn (E := ℂ) (p := 2) (hs := MeasurableSet.univ)
        (hμs := measure_ne_top (μ.prod μ) _) (c := 1)] with p h1 h2 h3
    have hψp : (ψ : (G → ℝ) × (G → ℝ) → ℂ) p = (c • oneUniv : Lp ℂ 2 (μ.prod μ)) p :=
      congrArg (fun f : Lp ℂ 2 (μ.prod μ) ↦ f p) hψ_const
    rw [← h1, hψp, h2, Pi.smul_apply, show oneUniv p = _ from h3]; simp
  by_cases hc0 : c = 0
  · exact Or.inl (measure_mono_null (fun p hp ↦ by simp [hp, hc0]) (ae_iff.mp hae_const))
  · exact Or.inr (measure_mono_null (fun p (hp : p ∈ Eᶜ) ↦ by
      rw [Set.mem_ofPred_eq, Set.indicator_of_notMem hp]; exact Ne.symm hc0) (ae_iff.mp hae_const))

/-- Process-level wrapper: every ergodic stationary centered Gaussian $G$-process
`Z : G → Ω → ℝ` on a probability space `(Ω, P)` is weakly mixing. -/
theorem ProbabilityTheory.gaussian_process_weaklyMixing_of_ergodic {G Ω : Type*}
    [Group G] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : G → Ω → ℝ)
    (hZ_meas : ∀ g : G, Measurable (Z g))
    (hstat : ∀ g : G, P.map (fun ω h ↦ Z (g⁻¹ * h) ω) = P.map (fun ω h ↦ Z h ω))
    (hgauss : ∀ F : Finset G, HasGaussianLaw (fun ω (g : F) ↦ Z g ω) P)
    (hmean : ∀ g : G, ∫ ω, Z g ω ∂P = 0)
    (herg : ∀ E : Set (G → ℝ), MeasurableSet E →
      (∀ g, (fun ω h ↦ Z (g⁻¹ * h) ω) ⁻¹' E =ᵐ[P] (fun ω h ↦ Z h ω) ⁻¹' E) →
      P ((fun ω h ↦ Z h ω) ⁻¹' E) = 0 ∨ P ((fun ω h ↦ Z h ω) ⁻¹' Eᶜ) = 0) :
    ∀ E : Set ((G → ℝ) × (G → ℝ)), MeasurableSet E →
      (∀ g, (fun p : Ω × Ω ↦ (fun h ↦ Z (g⁻¹ * h) p.1, fun h ↦ Z (g⁻¹ * h) p.2)) ⁻¹' E
        =ᵐ[P.prod P] (fun p : Ω × Ω ↦ (fun h ↦ Z h p.1, fun h ↦ Z h p.2)) ⁻¹' E) →
      (P.prod P) ((fun p : Ω × Ω ↦ (fun h ↦ Z h p.1, fun h ↦ Z h p.2)) ⁻¹' E) = 0 ∨
        (P.prod P) ((fun p : Ω × Ω ↦ (fun h ↦ Z h p.1, fun h ↦ Z h p.2)) ⁻¹' Eᶜ) = 0 := by
  let Φ : Ω → (G → ℝ) := fun ω h ↦ Z h ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hZ_meas
  let μ : Measure (G → ℝ) := P.map Φ
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr inferInstance
  let πF : ∀ F : Finset G, (G → ℝ) → (F → ℝ) := fun _ x g ↦ x g.1
  have hπF_meas : ∀ F : Finset G, Measurable (πF F) := fun _ ↦
    measurable_pi_iff.mpr fun g ↦ measurable_pi_apply g.1
  have hwm := PaperLib.MeasureTheory.gaussian_weaklyMixing_of_ergodic μ
    (fun g ↦ ⟨measurable_shiftAction g, by
      change Measure.map (shiftAction g) (P.map Φ) = P.map Φ
      rw [Measure.map_map (measurable_shiftAction g) hΦ_meas]; exact hstat g⟩)
    (fun F ↦ ⟨(hπF_meas F).aemeasurable, by
      change IsGaussian ((P.map Φ).map (πF F))
      rw [Measure.map_map (hπF_meas F) hΦ_meas]; exact (hgauss F).isGaussian_map⟩)
    (fun g ↦ by
      rw [integral_map hΦ_meas.aemeasurable (measurable_pi_apply g).aestronglyMeasurable]
      exact hmean g)
    (fun E hE hinv ↦ by
      simpa only [μ, Measure.map_apply hΦ_meas hE, Measure.map_apply hΦ_meas hE.compl] using
        herg E hE fun g ↦ ae_of_ae_map hΦ_meas.aemeasurable (hinv g))
  intro E hE hE_inv
  have hΦ2_meas : Measurable (Prod.map Φ Φ) := hΦ_meas.prodMap hΦ_meas
  have hprod_map : μ.prod μ = (P.prod P).map (Prod.map Φ Φ) :=
    Measure.map_prod_map P P hΦ_meas hΦ_meas
  have hE_inv' : ∀ g, prodShift g ⁻¹' E =ᵐ[μ.prod μ] E := fun g ↦ by
    have hs : MeasurableSet ((prodShift g ⁻¹' E ∩ E) ∪ ((prodShift g ⁻¹' E)ᶜ ∩ Eᶜ)) :=
      ((measurable_prodShift g hE).inter hE).union
        ((measurable_prodShift g hE).compl.inter hE.compl)
    have hset_eq : {y : (G → ℝ) × (G → ℝ) | y ∈ prodShift g ⁻¹' E ↔ y ∈ E} =
        (prodShift g ⁻¹' E ∩ E) ∪ ((prodShift g ⁻¹' E)ᶜ ∩ Eᶜ) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      exact ⟨fun h ↦ by by_cases hy : y ∈ E <;> simp [hy, h],
        fun h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]⟩
    rw [hprod_map]
    change ∀ᵐ y ∂(Measure.map (Prod.map Φ Φ) (P.prod P)), y ∈ prodShift g ⁻¹' E ↔ y ∈ E
    rw [ae_map_iff hΦ2_meas.aemeasurable (hset_eq ▸ hs)]; exact hE_inv g
  have hres := hwm E hE hE_inv'
  rwa [hprod_map, Measure.map_apply hΦ2_meas hE, Measure.map_apply hΦ2_meas hE.compl] at hres

end PaperLib

end
