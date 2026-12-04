module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Trace
public import PaperLib.Analysis.PDE.NeumannEvolution.Parabolic

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Semilinear Neumann Parabolic Evolution in $H^1(0, T; L^2) \cap C^0([0, T]; W^{1,2})$

For any smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`), horizon `T > 0`, diffusivity `κ > 0`, initial
datum `u₀ ∈ W^{1,2}(Ω)`, and globally Lipschitz Carathéodory reaction/source
`g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → ℝ`, this module constructs the unique strong-in-time
semilinear homogeneous Neumann parabolic trajectory `u ∈ C⁰([0, T]; W^{1,2}(Ω))` with weak time
derivative `u' ∈ L²(0, T; L²(Ω))` and establishes its exact `H¹(0, T; L²(Ω))` gradient energy
identity together with positive and sharpness witnesses on the 1D unit ball.

## Main declarations

* `TauCeti.PDE.IsSemilinearNeumannParabolicSolution`: strong-in-time homogeneous Neumann
  semilinear parabolic solution predicate in `H¹(0, T; L²(Ω)) ∩ C⁰([0, T]; W^{1,2}(Ω))`.
* `TauCeti.PDE.exists_linear_of_isSemilinearNeumannParabolicSolution` and
  `TauCeti.PDE.isSemilinearNeumannParabolicSolution_of_linear`: bidirectional bridge between
  `IsSemilinearNeumannParabolicSolution` and `IsLinearNeumannParabolicSolution`.
* `TauCeti.PDE.existsUnique_semilinearNeumannParabolic_H1H_C0V`: existence, uniqueness, and exact
  gradient energy identity for globally Lipschitz Carathéodory semilinear Neumann evolution.
* `TauCeti.PDE.exists_nontrivial_semilinearNeumannParabolicSolution_ball`,
  `TauCeti.PDE.exists_not_isSemilinearNeumannParabolicSolution_of_initial_mismatch`, and
  `TauCeti.PDE.not_exists_isSemilinearNeumannParabolicSolution_sq_ball`: positive and sharpness
  witnesses on the 1D unit ball.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

public section
noncomputable section
namespace TauCeti.PDE

/-! ### Solution predicate and Carathéodory Lipschitz Nemytskii operator -/

section SolutionAndNemytskii

/-- Strong-in-time semilinear homogeneous Neumann parabolic solution on `[0, T]` with initial
datum `u₀ ∈ W^{1,2}(Ω)`, diffusivity `κ`, and reaction/source `g : (Ω × ℝ) → ℝ → ℝ`:
1. `u` is continuous from `[0, T]` into `W^{1,2}(Ω)` with `u 0 = u₀`;
2. `u' ∈ L²(0, T; L²(Ω))` satisfies `W1p.value (u t) = W1p.value u₀ + ∫₀ᵗ u'(s) ds` on `[0, T]`;
3. for a.e. `t ∈ (0, T)`, `x ↦ g (x, t) (u(t)(x))` lies in `L²(Ω)` and for all `v ∈ W^{1,2}(Ω)`,
   `κ ⟪u'(t), v⟫_{L²} + ⟪∇u(t), ∇v⟫_{L²} = ∫_{Ω} g (x, t) (u(t)(x)) v(x) dx`. -/
def IsSemilinearNeumannParabolicSolution {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (T κ : ℝ) (u₀ : W1p volume Ω 2)
    (g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → ℝ) (u : ℝ → W1p volume Ω 2)
    (u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ u 0 = u₀ ∧ MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
  (∀ t ∈ Icc 0 T, W1p.value (u t) = W1p.value u₀ + ∫ s in (0 : ℝ)..t, u' s) ∧
  ∀ᵐ t ∂volume.restrict (Ioo 0 T),
    MemLp (fun x ↦ g (x, t) ((W1p.value (u t) : _ → ℝ) x)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
    ∀ v : W1p volume Ω 2,
      κ * ⟪u' t, W1p.value v⟫_ℝ + ⟪W1p.gradient (u t), W1p.gradient v⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          g (x, t) ((W1p.value (u t) : _ → ℝ) x) * (W1p.value v : _ → ℝ) x

/-- Definitional unfolding of `IsSemilinearNeumannParabolicSolution`. -/
theorem isSemilinearNeumannParabolicSolution_def {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (T κ : ℝ) (u₀ : W1p volume Ω 2)
    (g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → ℝ) (u : ℝ → W1p volume Ω 2)
    (u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    IsSemilinearNeumannParabolicSolution Ω T κ u₀ g u u' =
      (ContinuousOn u (Icc 0 T) ∧ u 0 = u₀ ∧ MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T, W1p.value (u t) = W1p.value u₀ + ∫ s in (0 : ℝ)..t, u' s) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        MemLp (fun x ↦ g (x, t) ((W1p.value (u t) : _ → ℝ) x)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
        ∀ v : W1p volume Ω 2,
          κ * ⟪u' t, W1p.value v⟫_ℝ + ⟪W1p.gradient (u t), W1p.gradient v⟫_ℝ =
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              g (x, t) ((W1p.value (u t) : _ → ℝ) x) * (W1p.value v : _ → ℝ) x) := by
  rw [IsSemilinearNeumannParabolicSolution]

/-- Equivalence characterization of `IsSemilinearNeumannParabolicSolution`. -/
@[simp, grind =]
theorem isSemilinearNeumannParabolicSolution_iff {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T κ : ℝ} {u₀ : W1p volume Ω 2}
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → ℝ} {u : ℝ → W1p volume Ω 2}
    {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))} :
    IsSemilinearNeumannParabolicSolution Ω T κ u₀ g u u' ↔
      ContinuousOn u (Icc 0 T) ∧ u 0 = u₀ ∧ MemLp u' 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T, W1p.value (u t) = W1p.value u₀ + ∫ s in (0 : ℝ)..t, u' s) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        MemLp (fun x ↦ g (x, t) ((W1p.value (u t) : _ → ℝ) x)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ∧
        ∀ v : W1p volume Ω 2,
          κ * ⟪u' t, W1p.value v⟫_ℝ + ⟪W1p.gradient (u t), W1p.gradient v⟫_ℝ =
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
              g (x, t) ((W1p.value (u t) : _ → ℝ) x) * (W1p.value v : _ → ℝ) x := by
  rw [isSemilinearNeumannParabolicSolution_def]

/-- Converse linear-to-semilinear bridge: if `(u, u')` solves the linear Neumann parabolic problem
with forcing `h` satisfying `(h t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] x ↦ g (x, t) (u(t)(x))` for
a.e. `t ∈ (0, T)`, then `(u, u')` is a semilinear Neumann parabolic solution. -/
theorem isSemilinearNeumannParabolicSolution_of_linear {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T κ : ℝ} {u₀ : W1p volume Ω 2}
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → ℝ}
    {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {u : ℝ → W1p volume Ω 2}
    {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hlin : IsLinearNeumannParabolicSolution Ω T κ u₀ h u u')
    (hh_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (h t : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ g (x, t) ((W1p.value (u t) : _ → ℝ) x)) :
    IsSemilinearNeumannParabolicSolution Ω T κ u₀ g u u' := by
  rw [isLinearNeumannParabolicSolution_iff] at hlin
  rcases hlin with ⟨hu_cont, hu0, hu'_mem, hu_ftc, hpde⟩
  refine ⟨hu_cont, hu0, hu'_mem, hu_ftc, ?_⟩
  filter_upwards [hpde, hh_ae] with t ht hh_t
  refine ⟨(Lp.memLp (h t)).ae_eq hh_t, fun v ↦ (ht v).trans ?_⟩
  rw [L2.inner_def]
  refine integral_congr_ae (hh_t.mono fun x hx ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]

private lemma isFiniteMeasure_restrict_Ioo_semilin (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-- Slicewise Carathéodory Lipschitz properties inherited for a.e. `t ∈ (0, T)` from cylinder
hypotheses on `parabolicCylinderMeasure Ω T`. -/
private lemma ae_slice_caratheodory_lipschitz {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω) {T : ℝ} {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → ℝ}
    (hg_meas : ∀ r : ℝ, AEStronglyMeasurable (fun z ↦ g z r) (parabolicCylinderMeasure Ω T))
    (hg0 : MemLp (fun z ↦ g z 0) 2 (parabolicCylinderMeasure Ω T))
    (hg_lip : ∀ᵐ z ∂parabolicCylinderMeasure Ω T, LipschitzWith L (g z)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (∀ q : ℚ, AEStronglyMeasurable (fun x ↦ g (x, t) (q : ℝ)) (volume.restrict Ω)) ∧
      MemLp (fun x ↦ g (x, t) 0) 2 (volume.restrict Ω) ∧
      (∀ᵐ x ∂volume.restrict Ω, LipschitzWith L (g (x, t))) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have := isFiniteMeasure_restrict_Ioo_semilin 0 T
  let μ := volume.restrict Ω
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  have hrat : ∀ᵐ t ∂ν, ∀ q : ℚ, AEStronglyMeasurable (fun x ↦ g (x, t) (q : ℝ)) μ := by
    rw [ae_all_iff]
    intro q
    have hqm : AEStronglyMeasurable (fun z ↦ g z (q : ℝ)) (μ.prod ν) := by
      rw [← parabolicCylinderMeasure_def]; exact hg_meas (q : ℝ)
    exact hqm.prodMk_right
  have hg0_prod : MemLp (fun z ↦ g z 0) 2 (μ.prod ν) := by
    rwa [← parabolicCylinderMeasure_def]
  have hg0_sq_int : Integrable (fun z ↦ (g z 0) ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq hg0_prod.aestronglyMeasurable).mp hg0_prod
  have hg0_slice_meas : ∀ᵐ t ∂ν, AEStronglyMeasurable (fun x ↦ g (x, t) 0) μ :=
    hg0_prod.aestronglyMeasurable.prodMk_right
  have hg0_slice_sq : ∀ᵐ t ∂ν, Integrable (fun x ↦ (g (x, t) 0) ^ 2) μ :=
    hg0_sq_int.prod_left_ae
  have hlip_swap : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin N) ∂ν.prod μ, LipschitzWith L (g p.swap) :=
    (measurePreserving_swap_parabolicCylinderMeasure Ω T).quasiMeasurePreserving.ae hg_lip
  have hlip_slice : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, LipschitzWith L (g (x, t)) :=
    Measure.ae_ae_of_ae_prod hlip_swap
  filter_upwards [hrat, hg0_slice_meas, hg0_slice_sq, hlip_slice] with t hq h0m h0sq hlip
  exact ⟨hq, (memLp_two_iff_integrable_sq h0m).mpr h0sq, hlip⟩

/-- Spatial `L²(Ω)` Nemytskii measurability and `MemLp · 2` bound at a good time slice `t`. -/
private lemma memLp_nemytskii_slice {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hf_rat : ∀ q : ℚ, AEStronglyMeasurable (fun x ↦ f x (q : ℝ)) (volume.restrict Ω))
    (hf0 : MemLp (fun x ↦ f x 0) 2 (volume.restrict Ω))
    (hf_lip : ∀ᵐ x ∂volume.restrict Ω, LipschitzWith L (f x))
    (v : Lp ℝ 2 (volume.restrict Ω)) :
    MemLp (fun x ↦ f x (v x)) 2 (volume.restrict Ω) := by
  let μ := volume.restrict Ω
  have hv_meas : AEMeasurable v μ := (Lp.aestronglyMeasurable v).aemeasurable
  let vm : EuclideanSpace ℝ (Fin N) → ℝ := hv_meas.mk v
  have hvm_meas : Measurable vm := hv_meas.measurable_mk
  have hvm_ae : v =ᵐ[μ] vm := hv_meas.ae_eq_mk
  let S : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have h0S : (0 : ℝ) ∈ S := ⟨0, Rat.cast_zero⟩
  have hS_closure : ∀ y : ℝ, y ∈ closure S := fun y ↦ by
    rw [Rat.denseRange_cast.closure_eq]; exact mem_univ y
  let approx (n : ℕ) : SimpleFunc (EuclideanSpace ℝ (Fin N)) ℝ :=
    SimpleFunc.approxOn vm hvm_meas S 0 h0S n
  have happrox_tendsto : ∀ x, Tendsto (fun n ↦ approx n x) atTop (𝓝 (vm x)) :=
    fun x ↦ SimpleFunc.tendsto_approxOn hvm_meas h0S (hS_closure (vm x))
  have hsf_meas : ∀ n : ℕ, AEStronglyMeasurable (fun x ↦ f x (approx n x)) μ := by
    intro n
    classical
    have hsum : ∀ x, f x (approx n x) =
        ∑ y ∈ (approx n).range, ((approx n ⁻¹' {y}).indicator (fun x ↦ f x y)) x := by
      intro x
      have hmem : approx n x ∈ (approx n).range := SimpleFunc.mem_range_self _ x
      rw [Finset.sum_eq_single (approx n x)]
      · exact (indicator_of_mem (mem_preimage.mpr (mem_singleton _))
          (fun x ↦ f x (approx n x))).symm
      · intro y _ hy
        exact indicator_of_notMem
          (fun hx ↦ hy (mem_singleton_iff.mp (mem_preimage.mp hx)).symm) (fun x ↦ f x y)
      · intro h; exact False.elim (h hmem)
    refine (Finset.aestronglyMeasurable_fun_sum (approx n).range fun y hy ↦ ?_).congr
      (.of_forall fun x ↦ (hsum x).symm)
    obtain ⟨x₀, rfl⟩ := SimpleFunc.mem_range.mp hy
    obtain ⟨q, hq⟩ := SimpleFunc.approxOn_mem hvm_meas h0S n x₀
    rw [← hq]
    exact (hf_rat q).indicator ((approx n).measurableSet_fiber _)
  have hf_vm_tendsto : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f x (approx n x)) atTop (𝓝 (f x (vm x))) := by
    filter_upwards [hf_lip] with x hx
    exact (hx.continuous.tendsto (vm x)).comp (happrox_tendsto x)
  have hf_vm_meas : AEStronglyMeasurable (fun x ↦ f x (vm x)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hsf_meas hf_vm_tendsto
  have hf_v_ae : (fun x ↦ f x (vm x)) =ᵐ[μ] fun x ↦ f x (v x) :=
    hvm_ae.symm.mono fun x hx ↦ congrArg (f x) hx
  have hf_v_meas : AEStronglyMeasurable (fun x ↦ f x (v x)) μ := hf_vm_meas.congr hf_v_ae
  have hdom : MemLp (fun x ↦ ‖f x 0‖ + (L : ℝ) * ‖v x‖) 2 μ :=
    hf0.norm.add ((Lp.memLp v).norm.const_mul (L : ℝ))
  refine hdom.mono' hf_v_meas ?_
  filter_upwards [hf_lip] with x hx
  have hd := hx.dist_le_mul (v x) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
  calc ‖f x (v x)‖
      = |f x (v x)| := Real.norm_eq_abs _
    _ ≤ |f x (v x) - f x 0| + |f x 0| := by
        simpa only [sub_add_cancel] using abs_add_le (f x (v x) - f x 0) (f x 0)
    _ ≤ (L : ℝ) * |v x| + |f x 0| := add_le_add hd le_rfl
    _ = ‖f x 0‖ + (L : ℝ) * ‖v x‖ := by rw [Real.norm_eq_abs, Real.norm_eq_abs, add_comm]

/-- Pointwise `L²(Ω)` Lipschitz estimate for the spatial Nemytskii slice operator. -/
private lemma norm_sub_nemytskii_slice_le {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hf_lip : ∀ᵐ x ∂volume.restrict Ω, LipschitzWith L (f x))
    {v₁ v₂ : Lp ℝ 2 (volume.restrict Ω)}
    (hm₁ : MemLp (fun x ↦ f x (v₁ x)) 2 (volume.restrict Ω))
    (hm₂ : MemLp (fun x ↦ f x (v₂ x)) 2 (volume.restrict Ω)) :
    ‖hm₁.toLp (fun x ↦ f x (v₁ x)) - hm₂.toLp (fun x ↦ f x (v₂ x))‖ ≤
      (L : ℝ) * ‖v₁ - v₂‖ := by
  let μ := volume.restrict Ω
  have hsq : ‖hm₁.toLp (fun x ↦ f x (v₁ x)) - hm₂.toLp (fun x ↦ f x (v₂ x))‖ ^ 2 ≤
      ((L : ℝ) * ‖v₁ - v₂‖) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, ← Lp.integral_norm_sq_eq_norm_sq,
      ← integral_const_mul]
    have hint1 : Integrable (fun x ↦ ‖(hm₁.toLp (fun x ↦ f x (v₁ x)) -
        hm₂.toLp (fun x ↦ f x (v₂ x))) x‖ ^ 2) μ :=
      (Lp.memLp _).integrable_norm_pow two_ne_zero
    have hint2 : Integrable (fun x ↦ (L : ℝ) ^ 2 * ‖(v₁ - v₂) x‖ ^ 2) μ :=
      ((Lp.memLp (v₁ - v₂)).integrable_norm_pow two_ne_zero).const_mul ((L : ℝ) ^ 2)
    refine integral_mono_ae hint1 hint2 ?_
    filter_upwards [hf_lip, Lp.coeFn_sub (hm₁.toLp _) (hm₂.toLp _), hm₁.coeFn_toLp,
      hm₂.coeFn_toLp, Lp.coeFn_sub v₁ v₂] with x hx hsub h1 h2 hvsub
    rw [hsub, Pi.sub_apply, h1, h2, hvsub, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    have hd := hx.dist_le_mul (v₁ x) (v₂ x)
    rw [Real.dist_eq, Real.dist_eq] at hd
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rwa [mul_pow] at hpow
  exact le_of_sq_le_sq hsq (mul_nonneg (NNReal.coe_nonneg L) (norm_nonneg _))

/-- Time-constant spatial `L²(Ω)` functions lie in `L²(Ω × (0, T))` on bounded domains. -/
private lemma memLp_cyl_comp_fst {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω) (T : ℝ)
    (v : Lp ℝ 2 (volume.restrict Ω)) :
    MemLp (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ v z.1) 2 (parabolicCylinderMeasure Ω T) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have := isFiniteMeasure_restrict_Ioo_semilin 0 T
  let μ := volume.restrict Ω
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  have hv_sq : Integrable (fun x ↦ ‖v x‖ ^ 2) μ :=
    (Lp.memLp v).integrable_norm_pow two_ne_zero
  have hv_prod_meas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ v z.1)
      (μ.prod ν) := (Lp.aestronglyMeasurable v).comp_fst
  rw [parabolicCylinderMeasure_def, memLp_two_iff_integrable_sq_norm hv_prod_meas]
  have hsq_meas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ ‖v z.1‖ ^ 2)
      (μ.prod ν) := hv_prod_meas.norm.pow 2
  refine (integrable_prod_iff hsq_meas).mpr ⟨.of_forall fun x ↦ integrable_const (‖v x‖ ^ 2), ?_⟩
  refine (hv_sq.const_mul (ν.real univ)).congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (sq_nonneg _), integral_const, smul_eq_mul]

/-- Cylinder `MemLp · 2` of `(x, t) ↦ g (x, t) (v x)` for any spatial `v ∈ L²(Ω)`. -/
private lemma memLp_cyl_nemytskii_const {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω) {T : ℝ} {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → ℝ}
    (hg_meas : ∀ r : ℝ, AEStronglyMeasurable (fun z ↦ g z r) (parabolicCylinderMeasure Ω T))
    (hg0 : MemLp (fun z ↦ g z 0) 2 (parabolicCylinderMeasure Ω T))
    (hg_lip : ∀ᵐ z ∂parabolicCylinderMeasure Ω T, LipschitzWith L (g z))
    (v : Lp ℝ 2 (volume.restrict Ω)) :
    MemLp (fun z ↦ g z (v z.1)) 2 (parabolicCylinderMeasure Ω T) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have := isFiniteMeasure_restrict_Ioo_semilin 0 T
  let μ := volume.restrict Ω
  have hv_meas : AEMeasurable v μ := (Lp.aestronglyMeasurable v).aemeasurable
  let vm : EuclideanSpace ℝ (Fin N) → ℝ := hv_meas.mk v
  have hvm_meas : Measurable vm := hv_meas.measurable_mk
  have hvm_ae : v =ᵐ[μ] vm := hv_meas.ae_eq_mk
  have hvm_cyl_ae :
      (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ v z.1) =ᵐ[parabolicCylinderMeasure Ω T]
      fun z ↦ vm z.1 := by
    rw [parabolicCylinderMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae_eq_comp hvm_ae
  let S : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have h0S : (0 : ℝ) ∈ S := ⟨0, Rat.cast_zero⟩
  have hS_closure : ∀ y : ℝ, y ∈ closure S := fun y ↦ by
    rw [Rat.denseRange_cast.closure_eq]; exact mem_univ y
  let approx (n : ℕ) : SimpleFunc (EuclideanSpace ℝ (Fin N)) ℝ :=
    SimpleFunc.approxOn vm hvm_meas S 0 h0S n
  have happrox_tendsto : ∀ x, Tendsto (fun n ↦ approx n x) atTop (𝓝 (vm x)) :=
    fun x ↦ SimpleFunc.tendsto_approxOn hvm_meas h0S (hS_closure (vm x))
  have hsf_meas : ∀ n : ℕ, AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      g z (approx n z.1)) (parabolicCylinderMeasure Ω T) := by
    intro n
    classical
    let E_set (y : ℝ) : Set (EuclideanSpace ℝ (Fin N) × ℝ) :=
      (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ z.1) ⁻¹' (approx n ⁻¹' {y})
    have hsum : ∀ z : EuclideanSpace ℝ (Fin N) × ℝ, g z (approx n z.1) =
        ∑ y ∈ (approx n).range, (E_set y).indicator (fun z ↦ g z y) z := by
      intro z
      have hmem : approx n z.1 ∈ (approx n).range := SimpleFunc.mem_range_self _ z.1
      rw [Finset.sum_eq_single (approx n z.1)]
      · exact (indicator_of_mem (show z ∈ E_set (approx n z.1) from rfl)
          (fun z ↦ g z (approx n z.1))).symm
      · intro y _ hy
        exact indicator_of_notMem
          (fun hz : approx n z.1 = y ↦ hy hz.symm) (fun z ↦ g z y)
      · intro h; exact False.elim (h hmem)
    refine (Finset.aestronglyMeasurable_fun_sum (approx n).range fun y hy ↦ ?_).congr
      (.of_forall fun z ↦ (hsum z).symm)
    obtain ⟨x₀, rfl⟩ := SimpleFunc.mem_range.mp hy
    obtain ⟨q, hq⟩ := SimpleFunc.approxOn_mem hvm_meas h0S n x₀
    rw [← hq]
    exact (hg_meas (q : ℝ)).indicator
      (((approx n).measurableSet_fiber _).preimage measurable_fst)
  have hg_vm_tendsto : ∀ᵐ z ∂parabolicCylinderMeasure Ω T,
      Tendsto (fun n ↦ g z (approx n z.1)) atTop (𝓝 (g z (vm z.1))) := by
    filter_upwards [hg_lip] with z hz
    exact (hz.continuous.tendsto (vm z.1)).comp (happrox_tendsto z.1)
  have hg_vm_meas : AEStronglyMeasurable (fun z ↦ g z (vm z.1)) (parabolicCylinderMeasure Ω T) :=
    aestronglyMeasurable_of_tendsto_ae atTop hsf_meas hg_vm_tendsto
  have hg_v_meas : AEStronglyMeasurable (fun z ↦ g z (v z.1)) (parabolicCylinderMeasure Ω T) :=
    hg_vm_meas.congr (hvm_cyl_ae.symm.mono fun z hz ↦ congrArg (g z) hz)
  have hv_cyl := memLp_cyl_comp_fst hΩ T v
  have hdom : MemLp (fun z ↦ ‖g z 0‖ + (L : ℝ) * ‖v z.1‖) 2 (parabolicCylinderMeasure Ω T) :=
    hg0.norm.add (hv_cyl.norm.const_mul (L : ℝ))
  refine hdom.mono' hg_v_meas ?_
  filter_upwards [hg_lip] with z hz
  have hd := hz.dist_le_mul (v z.1) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
  calc ‖g z (v z.1)‖
      = |g z (v z.1)| := Real.norm_eq_abs _
    _ ≤ |g z (v z.1) - g z 0| + |g z 0| := by
        simpa only [sub_add_cancel] using abs_add_le (g z (v z.1) - g z 0) (g z 0)
    _ ≤ (L : ℝ) * |v z.1| + |g z 0| := add_le_add hd le_rfl
    _ = ‖g z 0‖ + (L : ℝ) * ‖v z.1‖ := by rw [Real.norm_eq_abs, Real.norm_eq_abs, add_comm]

/-- Step-time grid `⌊(t / T) * (n + 1)⌋₊ * T / (n + 1)` approximating `t ∈ (0, T)`. -/
private def timeStepGrid (T : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (Nat.floor ((t / T) * ((n + 1 : ℕ) : ℝ)) : ℝ) * T / ((n + 1 : ℕ) : ℝ)

private lemma timeStepGrid_mem_Icc {T : ℝ} (hT : 0 < T) (n : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    timeStepGrid T n t ∈ Icc 0 T ∧ |timeStepGrid T n t - t| ≤ T / ((n + 1 : ℕ) : ℝ) := by
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hq_nn : 0 ≤ (t / T) * ((n + 1 : ℕ) : ℝ) :=
    mul_nonneg (div_nonneg ht.1.le hT.le) hn1.le
  set k := Nat.floor ((t / T) * ((n + 1 : ℕ) : ℝ))
  have hk_le : (k : ℝ) ≤ (t / T) * ((n + 1 : ℕ) : ℝ) := Nat.floor_le hq_nn
  have hlt_k1 : (t / T) * ((n + 1 : ℕ) : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hg_nn : 0 ≤ timeStepGrid T n t := by
    dsimp only [timeStepGrid]; positivity
  have hg_le_t : timeStepGrid T n t ≤ t := by
    dsimp only [timeStepGrid]
    rw [div_le_iff₀ hn1]
    have h1 := mul_le_mul_of_nonneg_right hk_le hT.le
    rw [div_mul_eq_mul_div, mul_comm t, div_mul_cancel₀ _ hT.ne'] at h1
    linarith
  have ht_le_g : t - T / ((n + 1 : ℕ) : ℝ) ≤ timeStepGrid T n t := by
    dsimp only [timeStepGrid]
    rw [le_div_iff₀ hn1]
    have h1 := mul_lt_mul_of_pos_right hlt_k1 hT
    rw [div_mul_eq_mul_div, mul_comm t, div_mul_cancel₀ _ hT.ne', add_mul, one_mul] at h1
    have h2 : (t - T / ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) =
        t * ((n + 1 : ℕ) : ℝ) - T := by
      rw [sub_mul, div_mul_cancel₀ _ hn1.ne']
    linarith
  exact ⟨⟨hg_nn, hg_le_t.trans ht.2.le⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Space-time Nemytskii operator on `C⁰([0, T]; L²(Ω))`: for any continuous trajectory
`w : ℝ → L²(Ω)` on `[0, T]`, there exists a forcing `h_w ∈ L²(0, T; L²(Ω))` representing
`x ↦ g (x, t) (w(t)(x))` for a.e. `t ∈ (0, T)`, with slicewise `L²(Ω)` Lipschitz dependence. -/
private lemma exists_memLp_nemytskii_of_continuousOn {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} (hT : 0 < T) {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → ℝ}
    (hg_meas : ∀ r : ℝ, AEStronglyMeasurable (fun z ↦ g z r)
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
    (hg0 : MemLp (fun z ↦ g z 0) 2
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
    (hg_lip : ∀ᵐ z ∂parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T,
      LipschitzWith L (g z)) :
    ∃ Φ_g : (ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) →
        ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))),
      (∀ w, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (Φ_g w t : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
          fun x ↦ g (x, t) ((w t : _ → ℝ) x)) ∧
      (∀ w, ContinuousOn w (Icc 0 T) → MemLp (Φ_g w) 2 (volume.restrict (Ioo 0 T))) ∧
      (∀ w₁ w₂, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ‖Φ_g w₁ t - Φ_g w₂ t‖ ≤ (L : ℝ) * ‖w₁ t - w₂ t‖) := by
  classical
  let Ωs : Set (EuclideanSpace ℝ (Fin N)) := Ω
  let H := Lp ℝ 2 (volume.restrict Ωs)
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  have := isFiniteMeasure_restrict_of_isBounded hΩ.isBounded
  have := isFiniteMeasure_restrict_Ioo_semilin 0 T
  have : SeparableSpace H := separableSpace_lp_two_of_isSmoothBoundedDomain hN hΩ
  let P_good (t : ℝ) : Prop :=
    (∀ q : ℚ, AEStronglyMeasurable (fun x ↦ g (x, t) (q : ℝ)) (volume.restrict Ωs)) ∧
    MemLp (fun x ↦ g (x, t) 0) 2 (volume.restrict Ωs) ∧
    (∀ᵐ x ∂volume.restrict Ωs, LipschitzWith L (g (x, t)))
  have hae_good : ∀ᵐ t ∂ν, P_good t :=
    ae_slice_caratheodory_lipschitz hΩ.isBounded hg_meas hg0 hg_lip
  let Φ_g : (ℝ → H) → ℝ → H := fun w t ↦
    if ht : P_good t then
      (memLp_nemytskii_slice ht.1 ht.2.1 ht.2.2 (w t)).toLp (fun x ↦ g (x, t) ((w t : _ → ℝ) x))
    else 0
  have hΦ_ae : ∀ w, ∀ᵐ t ∂ν, (Φ_g w t : _ → ℝ) =ᵐ[volume.restrict Ωs]
      fun x ↦ g (x, t) ((w t : _ → ℝ) x) := fun w ↦ by
    filter_upwards [hae_good] with t ht
    have hdef : Φ_g w t = (memLp_nemytskii_slice ht.1 ht.2.1 ht.2.2 (w t)).toLp
        (fun x ↦ g (x, t) ((w t : _ → ℝ) x)) := dite_eq_left ht
    rw [hdef]
    exact (memLp_nemytskii_slice ht.1 ht.2.1 ht.2.2 (w t)).coeFn_toLp
  have hΦ_lip : ∀ w₁ w₂, ∀ᵐ t ∂ν, ‖Φ_g w₁ t - Φ_g w₂ t‖ ≤ (L : ℝ) * ‖w₁ t - w₂ t‖ :=
    fun w₁ w₂ ↦ by
      filter_upwards [hae_good] with t ht
      have h1 : Φ_g w₁ t = (memLp_nemytskii_slice ht.1 ht.2.1 ht.2.2 (w₁ t)).toLp _ :=
        dite_eq_left ht
      have h2 : Φ_g w₂ t = (memLp_nemytskii_slice ht.1 ht.2.1 ht.2.2 (w₂ t)).toLp _ :=
        dite_eq_left ht
      rw [h1, h2]
      exact norm_sub_nemytskii_slice_le ht.2.2 _ _
  have hconst_meas : ∀ v : H, AEStronglyMeasurable (Φ_g (fun _ ↦ v)) ν := fun v ↦ by
    rw [TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)]
    intro ψ
    have hv_cyl := memLp_cyl_nemytskii_const hΩ.isBounded hg_meas hg0 hg_lip v
    have hψ_cyl := memLp_cyl_comp_fst hΩ.isBounded T ψ
    have hprod_int : Integrable (fun z ↦ g z (v z.1) * ψ z.1)
        ((volume.restrict Ωs).prod ν) := by
      rw [← parabolicCylinderMeasure_def]
      exact hv_cyl.integrable_mul hψ_cyl
    have hint_meas : AEStronglyMeasurable (fun t ↦ ∫ x, g (x, t) (v x) * ψ x ∂volume.restrict Ωs)
        ν := hprod_int.integral_prod_right.aestronglyMeasurable
    refine hint_meas.congr ?_
    filter_upwards [hΦ_ae (fun _ ↦ v)] with t ht
    rw [real_inner_comm, L2.inner_def]
    refine (integral_congr_ae (ht.mono fun x hx ↦ ?_)).symm
    change ⟪Φ_g (fun _ ↦ v) t x, ψ x⟫_ℝ = g (x, t) (v x) * ψ x
    rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  refine ⟨Φ_g, hΦ_ae, fun w hw ↦ ?_, hΦ_lip⟩
  let stepW (n : ℕ) (t : ℝ) : H := w (timeStepGrid T n t)
  have hstep_meas : ∀ n : ℕ, AEStronglyMeasurable (Φ_g (stepW n)) ν := by
    intro n
    let idx (t : ℝ) : ℕ := Nat.floor ((t / T) * ((n + 1 : ℕ) : ℝ))
    have hidx_meas : Measurable idx :=
      Nat.measurable_floor.comp ((measurable_id.div_const T).mul_const _)
    have hsum : ∀ t ∈ Ioo (0 : ℝ) T, Φ_g (stepW n) t =
        ∑ k ∈ Finset.range (n + 1),
          ((idx ⁻¹' {k}).indicator (Φ_g (fun _ ↦ w ((k : ℝ) * T / ((n + 1 : ℕ) : ℝ))))) t := by
      intro t ht
      have hlt : (t / T) * ((n + 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
        have hdiv : t / T < 1 := (div_lt_one hT).mpr ht.2
        simpa only [one_mul] using mul_lt_mul_of_pos_right hdiv (by positivity)
      have hk_lt : idx t < n + 1 :=
        (Nat.floor_lt (mul_nonneg (div_nonneg ht.1.le hT.le) (by positivity))).mpr hlt
      rw [Finset.sum_eq_single (idx t)]
      · rw [indicator_of_mem (mem_preimage.mpr (mem_singleton _))]
        dsimp only [Φ_g, stepW, timeStepGrid, idx]
      · intro k _ hk
        exact indicator_of_notMem
          (fun hx ↦ hk (mem_singleton_iff.mp (mem_preimage.mp hx)).symm) _
      · intro h; exact False.elim (h (Finset.mem_range.mpr hk_lt))
    have hterm_meas : ∀ k ∈ Finset.range (n + 1), AEStronglyMeasurable
        ((idx ⁻¹' {k}).indicator (Φ_g (fun _ ↦ w ((k : ℝ) * T / ((n + 1 : ℕ) : ℝ))))) ν :=
      fun k _ ↦ (hconst_meas (w ((k : ℝ) * T / ((n + 1 : ℕ) : ℝ)))).indicator
        (hidx_meas (measurableSet_singleton k))
    refine (Finset.aestronglyMeasurable_fun_sum (Finset.range (n + 1)) hterm_meas).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hsum t ht).symm
  have hΦ_tendsto : ∀ᵐ t ∂ν, Tendsto (fun n ↦ Φ_g (stepW n) t) atTop (𝓝 (Φ_g w t)) := by
    have h_lip_all : ∀ᵐ t ∂ν, ∀ n : ℕ, ‖Φ_g (stepW n) t - Φ_g w t‖ ≤
        (L : ℝ) * ‖stepW n t - w t‖ := ae_all_iff.mpr fun n ↦ hΦ_lip (stepW n) w
    filter_upwards [h_lip_all, ae_restrict_mem measurableSet_Ioo] with t hlip_n ht
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hlip_n ?_
    have hgrid_tendsto : Tendsto (fun n ↦ timeStepGrid T n t) atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / ε)
      refine ⟨N₀, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      refine (timeStepGrid_mem_Icc hT n ht).2.trans_lt ?_
      rw [div_lt_iff₀ (by positivity)]
      have h1 : T < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
      have h2 : (N₀ : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn
      nlinarith
    have hw_at : ContinuousAt w t :=
      (hw t (Ioo_subset_Icc_self ht)).continuousAt
        (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
    have hw_tendsto : Tendsto (fun n ↦ stepW n t) atTop (𝓝 (w t)) :=
      hw_at.tendsto.comp hgrid_tendsto
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hw_tendsto).const_mul (L : ℝ)
  have hΦw_meas : AEStronglyMeasurable (Φ_g w) ν :=
    aestronglyMeasurable_of_tendsto_ae atTop hstep_meas hΦ_tendsto
  have hΦ0_mem : MemLp (Φ_g (fun _ ↦ 0)) 2 ν := by
    rw [memLp_two_iff_integrable_sq_norm (hconst_meas 0)]
    have hg0_sq : Integrable (fun z ↦ (g z 0) ^ 2) ((volume.restrict Ωs).prod ν) := by
      rw [← parabolicCylinderMeasure_def]
      exact (memLp_two_iff_integrable_sq hg0.aestronglyMeasurable).mp hg0
    refine hg0_sq.integral_prod_right.congr ?_
    filter_upwards [hΦ_ae (fun _ ↦ 0)] with t ht
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [ht, Lp.coeFn_zero ℝ 2 (volume.restrict Ωs)] with x hx h0
    change (g (x, t) 0) ^ 2 = ‖Φ_g (fun _ ↦ 0) t x‖ ^ 2
    have hx0 : Φ_g (fun _ ↦ 0) t x = g (x, t) 0 := hx.trans (congrArg (g (x, t)) h0)
    rw [hx0, Real.norm_eq_abs, sq_abs]
  have hw_mem : MemLp w 2 ν :=
    hw.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hdom : MemLp (fun t ↦ ‖Φ_g (fun _ ↦ 0) t‖ + (L : ℝ) * ‖w t‖) 2 ν :=
    hΦ0_mem.norm.add (hw_mem.norm.const_mul (L : ℝ))
  refine hdom.mono' hΦw_meas ?_
  filter_upwards [hΦ_lip w (fun _ ↦ 0)] with t ht
  rw [sub_zero] at ht
  calc ‖Φ_g w t‖
      = ‖(Φ_g w t - Φ_g (fun _ ↦ 0) t) + Φ_g (fun _ ↦ 0) t‖ := by rw [sub_add_cancel]
    _ ≤ ‖Φ_g w t - Φ_g (fun _ ↦ 0) t‖ + ‖Φ_g (fun _ ↦ 0) t‖ := norm_add_le _ _
    _ ≤ (L : ℝ) * ‖w t‖ + ‖Φ_g (fun _ ↦ 0) t‖ := add_le_add ht le_rfl
    _ = ‖Φ_g (fun _ ↦ 0) t‖ + (L : ℝ) * ‖w t‖ := add_comm _ _

/-- Semilinear-to-linear bridge: under Carathéodory Lipschitz hypotheses on `g`, any semilinear
Neumann parabolic solution `(u, u')` admits a forcing `h ∈ L²(0, T; L²(Ω))` representing
`x ↦ g (x, t) (u(t)(x))` for a.e. `t ∈ (0, T)` such that `(u, u')` solves the linear Neumann
parabolic problem with forcing `h`. -/
theorem exists_linear_of_isSemilinearNeumannParabolicSolution {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) {L : ℝ≥0} {u₀ : W1p volume Ω 2}
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → ℝ}
    (hg_meas : ∀ r : ℝ, AEStronglyMeasurable (fun z ↦ g z r)
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
    (hg0 : MemLp (fun z ↦ g z 0) 2
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
    (hg_lip : ∀ᵐ z ∂parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T,
      LipschitzWith L (g z))
    {u : ℝ → W1p volume Ω 2}
    {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hsol : IsSemilinearNeumannParabolicSolution Ω T κ u₀ g u u') :
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))),
      MemLp h 2 (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (h t : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))]
          fun x ↦ g (x, t) ((W1p.value (u t) : _ → ℝ) x)) ∧
      IsLinearNeumannParabolicSolution Ω T κ u₀ h u u' := by
  obtain ⟨Φ_g, hΦ_ae, hΦ_mem, _⟩ :=
    exists_memLp_nemytskii_of_continuousOn hN hΩ hT hg_meas hg0 hg_lip
  rw [isSemilinearNeumannParabolicSolution_iff] at hsol
  rcases hsol with ⟨hu_cont, hu0, hu'_mem, hu_ftc, hpde⟩
  have hval_cont : ContinuousOn (fun t ↦ W1p.value (u t)) (Icc 0 T) :=
    ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn hu_cont).congr
      fun t _ ↦ (W1p.valueL_apply (u t)).symm
  let h := Φ_g (fun t ↦ W1p.value (u t))
  refine ⟨h, hΦ_mem _ hval_cont, hΦ_ae _, ?_⟩
  rw [isLinearNeumannParabolicSolution_iff]
  refine ⟨hu_cont, hu0, hu'_mem, hu_ftc, ?_⟩
  filter_upwards [hpde, hΦ_ae (fun t ↦ W1p.value (u t))] with t ht hh_t v
  refine (ht.2 v).trans ?_
  rw [L2.inner_def]
  refine integral_congr_ae (hh_t.symm.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [RCLike.inner_apply, conj_trivial, ← hx, mul_comm]

end SolutionAndNemytskii

/-! ### Volterra iterate contraction and semilinear existence and uniqueness -/

section ContractionAndExistence

/-- Elementary scalar integral Grönwall bound on `[0, t]`: if `y` is continuous on `[0, t]` and
`y r ≤ C + ∫₀ʳ k * y s ds` for `r ∈ [0, t]` with `0 ≤ k`, then `y t ≤ C * exp (k * t)`. -/
private lemma scalar_gronwall_const {t C k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k)
    {y : ℝ → ℝ} (hy_cont : ContinuousOn y (Icc 0 t))
    (hy_step : ∀ r ∈ Icc 0 t, y r ≤ C + ∫ s in (0 : ℝ)..r, k * y s) :
    y t ≤ C * Real.exp (k * t) := by
  have hky_int : IntervalIntegrable (fun s ↦ k * y s) volume 0 t :=
    (hy_cont.const_mul k).intervalIntegrable_of_Icc ht
  let I : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, k * y s
  let Ψ : ℝ → ℝ := fun r ↦ (C + I r) * Real.exp (-k * r)
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ 0 t := by
    have hc1 : ContDiff ℝ 1 (fun _ : ℝ ↦ C) := contDiff_const
    have hc2 : ContDiff ℝ 1 (fun r : ℝ ↦ Real.exp (-k * r)) := by fun_prop
    exact (hc1.contDiffOn.absolutelyContinuousOnInterval.add
      (hky_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)).fun_mul
      hc2.contDiffOn.absolutelyContinuousOnInterval
  have hdΨ_nonpos : ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv Ψ s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hky_int.ae_hasDerivAt_integral] with s hsI hst
    have hd_e : HasDerivAt (fun r : ℝ ↦ Real.exp (-k * r)) (Real.exp (-k * s) * -k) s :=
      (((hasDerivAt_id' s).const_mul (-k)).congr_deriv (mul_one _)).exp
    have hdΨ : HasDerivAt Ψ (k * (y s - (C + I s)) * Real.exp (-k * s)) s :=
      (((hsI (uIcc_of_le ht ▸ hst) 0 left_mem_uIcc).const_add C).mul hd_e).congr_deriv
        (by dsimp only [I]; ring)
    rw [hdΨ.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr (hy_step s hst)))
      (Real.exp_nonneg _)
  have hΨ_le : Ψ t - Ψ 0 ≤ 0 := calc
    Ψ t - Ψ 0 = ∫ s in (0 : ℝ)..t, deriv Ψ s := hΨ_ac.integral_deriv_eq_sub.symm
    _ ≤ ∫ _s in (0 : ℝ)..t, (0 : ℝ) := intervalIntegral.integral_mono_ae_restrict ht
        hΨ_ac.intervalIntegrable_deriv intervalIntegrable_const hdΨ_nonpos
    _ = 0 := intervalIntegral.integral_zero
  have hΨ0 : Ψ 0 = C := by simp [Ψ, I]
  have hΨt_le : Ψ t ≤ C := by linarith
  have hcancel : Ψ t * Real.exp (k * t) = C + I t := by
    dsimp only [Ψ]
    rw [mul_assoc, ← Real.exp_add]
    have hsum : -k * t + k * t = 0 := by ring
    rw [hsum, Real.exp_zero, mul_one]
  exact (hy_step t ⟨ht, le_rfl⟩).trans
    (by linarith [mul_le_mul_of_nonneg_right hΨt_le (Real.exp_nonneg (k * t))])

/-- Volterra integral bound for the difference of two linear Neumann parabolic trajectories sharing
the same initial datum `u₀`: if `‖h₁ s - h₂ s‖ ≤ L * ‖w₁ s - w₂ s‖` a.e. on `(0, T)`, then
`‖W1p.value (u₁ t) - W1p.value (u₂ t)‖ ^ 2 ≤ K * ∫₀ᵗ ‖w₁ s - w₂ s‖ ^ 2 ds`. -/
private lemma norm_sub_sq_le_integral_of_isLinearNeumannParabolicSolution {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) {L : ℝ}
    {u₀ : W1p volume Ω 2}
    {h₁ h₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hh₁ : MemLp h₁ 2 (volume.restrict (Ioo 0 T)))
    (hh₂ : MemLp h₂ 2 (volume.restrict (Ioo 0 T)))
    {u₁ u₂ : ℝ → W1p volume Ω 2}
    {u₁' u₂' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hsol₁ : IsLinearNeumannParabolicSolution Ω T κ u₀ h₁ u₁ u₁')
    (hsol₂ : IsLinearNeumannParabolicSolution Ω T κ u₀ h₂ u₂ u₂')
    {w₁ w₂ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hw₁ : ContinuousOn w₁ (Icc 0 T)) (hw₂ : ContinuousOn w₂ (Icc 0 T))
    (hh_lip : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ‖h₁ s - h₂ s‖ ≤ L * ‖w₁ s - w₂ s‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖W1p.value (u₁ t) - W1p.value (u₂ t)‖ ^ 2 ≤
      (L ^ 2 / κ * Real.exp ((1 / κ) * T)) * ∫ s in (0 : ℝ)..t, ‖w₁ s - w₂ s‖ ^ 2 := by
  have := isFiniteMeasure_restrict_Ioo_semilin 0 T
  rw [isLinearNeumannParabolicSolution_iff] at hsol₁ hsol₂
  let z : ℝ → W1p volume Ω 2 := fun s ↦ u₁ s - u₂ s
  let z' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun s ↦ u₁' s - u₂' s
  have hv0 : W1p.value (0 : W1p volume Ω 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
  have hvsub : ∀ s, W1p.value (z s) = W1p.value (u₁ s) - W1p.value (u₂ s) := fun s ↦ by
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
  have hz_sol : IsLinearNeumannParabolicSolution Ω T κ 0 (fun s ↦ h₁ s - h₂ s) z z' := by
    rw [isLinearNeumannParabolicSolution_iff]
    refine ⟨hsol₁.1.sub hsol₂.1, by simp [z, hsol₁.2.1, hsol₂.2.1], hsol₁.2.2.1.sub hsol₂.2.2.1,
      fun r hr ↦ ?_, ?_⟩
    · have hi1 : IntervalIntegrable u₁' volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mpr
          ((hsol₁.2.2.1.integrable one_le_two).mono_measure
            (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2) le_rfl))
      have hi2 : IntervalIntegrable u₂' volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1).mpr
          ((hsol₂.2.2.1.integrable one_le_two).mono_measure
            (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2) le_rfl))
      rw [hvsub, hv0, zero_add, hsol₁.2.2.2.1 r hr, hsol₂.2.2.2.1 r hr,
        add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
    · filter_upwards [hsol₁.2.2.2.2, hsol₂.2.2.2.2] with s hs₁ hs₂ v
      have hgv : W1p.gradient (z s) = W1p.gradient (u₁ s) - W1p.gradient (u₂ s) := by
        rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
      dsimp only [z']
      rw [inner_sub_left, hgv, inner_sub_left, inner_sub_left]
      linarith [hs₁ v, hs₂ v]
  have hz_cont : ContinuousOn (fun s ↦ W1p.value (z s)) (Icc 0 T) :=
    ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
      (hsol₁.1.sub hsol₂.1)).congr fun s _ ↦ (W1p.valueL_apply (z s)).symm
  have hz_mem : MemLp (fun s ↦ W1p.value (z s)) 2 (volume.restrict (Ioo 0 T)) :=
    hz_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  let y : ℝ → ℝ := fun s ↦ ‖W1p.value (z s)‖ ^ 2
  have hy_cont : ContinuousOn y (Icc 0 t) := (hz_cont.norm.pow 2).mono (Icc_subset_Icc_right ht.2)
  have hw_sq_cont : ContinuousOn (fun s ↦ ‖w₁ s - w₂ s‖ ^ 2) (Icc 0 T) :=
    ((hw₁.sub hw₂).norm).pow 2
  let C_w : ℝ := (L ^ 2 / κ) * ∫ s in (0 : ℝ)..t, ‖w₁ s - w₂ s‖ ^ 2
  have hy_step : ∀ r ∈ Icc 0 t, y r ≤ C_w + ∫ s in (0 : ℝ)..r, (1 / κ) * y s := fun r hr ↦ by
    have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
    have hen := linearNeumannParabolic_l2_energy_identity hT hz_sol hrT
    rw [hv0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hen
    have hg_nn : 0 ≤ ∫ s in (0 : ℝ)..r, ‖W1p.gradient (z s)‖ ^ 2 :=
      intervalIntegral.integral_nonneg hr.1 fun s _ ↦ sq_nonneg _
    have hi_lhs : IntegrableOn (fun s ↦ ⟪h₁ s - h₂ s, W1p.value (z s)⟫_ℝ) (Ioo 0 r) volume :=
      (((hh₁.sub hh₂).integrable_inner hz_mem).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right hrT.2) le_rfl))
    have hi_w : IntegrableOn (fun s ↦ (L ^ 2 / 2) * ‖w₁ s - w₂ s‖ ^ 2) (Ioo 0 r) volume :=
      (((hw_sq_cont.mono (Icc_subset_Icc_right hrT.2)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).const_mul (L ^ 2 / 2))
    have hi_y : IntegrableOn (fun s ↦ (1 / 2) * y s) (Ioo 0 r) volume :=
      (((hy_cont.mono (Icc_subset_Icc_right hr.2)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).const_mul (1 / 2))
    have hint_le : ∫ s in (0 : ℝ)..r, ⟪h₁ s - h₂ s, W1p.value (z s)⟫_ℝ ≤
        (L ^ 2 / 2) * (∫ s in (0 : ℝ)..r, ‖w₁ s - w₂ s‖ ^ 2) +
          (1 / 2) * ∫ s in (0 : ℝ)..r, y s := by
      rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1,
        intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul, ← integral_const_mul, ← integral_add hi_w hi_y]
      refine integral_mono_ae hi_lhs (hi_w.add hi_y) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hrT.2) hh_lip]
        with s hs
      have hcs := real_inner_le_norm (h₁ s - h₂ s) (W1p.value (z s))
      have hmul := mul_le_mul_of_nonneg_right hs (norm_nonneg (W1p.value (z s)))
      dsimp only [Pi.add_apply, y]
      nlinarith [sq_nonneg (L * ‖w₁ s - w₂ s‖ - ‖W1p.value (z s)‖)]
    have hw_mono : ∫ s in (0 : ℝ)..r, ‖w₁ s - w₂ s‖ ^ 2 ≤
        ∫ s in (0 : ℝ)..t, ‖w₁ s - w₂ s‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (.of_forall fun s ↦ sq_nonneg ‖w₁ s - w₂ s‖)
        ((hw_sq_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    have hy_div : (κ / 2) * y r ≤ (L ^ 2 / 2) * (∫ s in (0 : ℝ)..t, ‖w₁ s - w₂ s‖ ^ 2) +
        (1 / 2) * ∫ s in (0 : ℝ)..r, y s := by
      change (κ / 2) * y r + _ = _ at hen
      nlinarith [mul_le_mul_of_nonneg_left hw_mono (show 0 ≤ L ^ 2 / 2 by positivity)]
    have hmul_k := mul_le_mul_of_nonneg_left hy_div (show 0 ≤ 2 / κ by positivity)
    have hk1 : (2 / κ) * ((κ / 2) * y r) = y r := by field_simp [hκ.ne']
    have hk2 : (2 / κ) * ((L ^ 2 / 2) * (∫ s in (0 : ℝ)..t, ‖w₁ s - w₂ s‖ ^ 2) +
        (1 / 2) * ∫ s in (0 : ℝ)..r, y s) =
        C_w + (1 / κ) * ∫ s in (0 : ℝ)..r, y s := by
      dsimp only [C_w]; field_simp [hκ.ne']
    rw [hk1, hk2, ← intervalIntegral.integral_const_mul] at hmul_k
    exact hmul_k
  have hy_bd := scalar_gronwall_const ht.1 (by positivity) hy_cont hy_step
  have hCw_nn : 0 ≤ C_w :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
  have hexp_le : Real.exp ((1 / κ) * t) ≤ Real.exp ((1 / κ) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  dsimp only [y] at hy_bd
  rw [hvsub t] at hy_bd
  calc ‖W1p.value (u₁ t) - W1p.value (u₂ t)‖ ^ 2
      ≤ C_w * Real.exp ((1 / κ) * t) := hy_bd
    _ ≤ C_w * Real.exp ((1 / κ) * T) := mul_le_mul_of_nonneg_left hexp_le hCw_nn
    _ = (L ^ 2 / κ * Real.exp ((1 / κ) * T)) * ∫ s in (0 : ℝ)..t, ‖w₁ s - w₂ s‖ ^ 2 := by
        dsimp only [C_w]; ring

/-- Simplex integral bound by induction: if nonnegative continuous errors satisfy
`d_{n+1}(t) ≤ K * ∫₀ᵗ d_n(s) ds` on `[0, T]` with `d_0(t) ≤ B`, then
`d_n(t) ≤ B * (K * t)^n / n!` on `[0, T]`. -/
private lemma volterra_iterate_bound {T K B : ℝ} (hK : 0 ≤ K)
    {d : ℕ → ℝ → ℝ} (hd_cont : ∀ n, ContinuousOn (d n) (Icc 0 T))
    (hd0 : ∀ t ∈ Icc 0 T, d 0 t ≤ B)
    (hstep : ∀ n, ∀ t ∈ Icc 0 T, d (n + 1) t ≤ K * ∫ s in (0 : ℝ)..t, d n s) :
    ∀ n : ℕ, ∀ t ∈ Icc 0 T, d n t ≤ B * ((K * t) ^ n / (Nat.factorial n : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] using hd0 t ht
  | succ n ih =>
    intro t ht
    have hi_dn : IntervalIntegrable (d n) volume 0 t :=
      ((hd_cont n).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hi_poly : IntervalIntegrable
        (fun s : ℝ ↦ B * ((K * s) ^ n / (Nat.factorial n : ℝ))) volume 0 t :=
      ((by fun_prop : Continuous fun s : ℝ ↦
        B * ((K * s) ^ n / (Nat.factorial n : ℝ))).continuousOn).intervalIntegrable_of_Icc ht.1
    have hint_le : ∫ s in (0 : ℝ)..t, d n s ≤
        ∫ s in (0 : ℝ)..t, B * ((K * s) ^ n / (Nat.factorial n : ℝ)) :=
      intervalIntegral.integral_mono_on ht.1 hi_dn hi_poly fun s hs ↦
        ih s ⟨hs.1, hs.2.trans ht.2⟩
    have hpoly_eq : (∫ s in (0 : ℝ)..t, B * ((K * s) ^ n / (Nat.factorial n : ℝ))) =
        B * K ^ n / (Nat.factorial n : ℝ) * (t ^ (n + 1) / (n + 1 : ℝ)) := by
      have hrew : (fun s : ℝ ↦ B * ((K * s) ^ n / (Nat.factorial n : ℝ))) =
          fun s : ℝ ↦ (B * K ^ n / (Nat.factorial n : ℝ)) * s ^ n := by
        ext s; rw [mul_pow]; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
        sub_zero]
    calc d (n + 1) t
        ≤ K * ∫ s in (0 : ℝ)..t, d n s := hstep n t ht
      _ ≤ K * ∫ s in (0 : ℝ)..t, B * ((K * s) ^ n / (Nat.factorial n : ℝ)) :=
          mul_le_mul_of_nonneg_left hint_le hK
      _ = K * (B * K ^ n / (Nat.factorial n : ℝ) * (t ^ (n + 1) / (n + 1 : ℝ))) := by
          rw [hpoly_eq]
      _ = B * ((K * t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
          have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hfac, hn1]
          ring

/-- **Existence, uniqueness, and gradient energy identity for globally Lipschitz Carathéodory
semilinear Neumann parabolic evolution.**
On any smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`), for `T > 0`, `κ > 0`, `u₀ ∈ W^{1,2}(Ω)`, and a
Carathéodory reaction/source `g` on `Ω × (0, T)` with `g(·, 0) ∈ L²(Ω × (0, T))` and a.e. global
Lipschitz constant `L` in the state argument, there exists a strong-in-time semilinear Neumann
parabolic trajectory `(u, u')`, unique up to equality on `[0, T]` for `u` and a.e. equality on
`(0, T)` for `u'`, satisfying the exact `H¹(0, T; L²(Ω))` gradient energy identity on `[0, T]`. -/
theorem existsUnique_semilinearNeumannParabolic_H1H_C0V {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {L : ℝ≥0} (u₀ : W1p volume Ω 2)
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → ℝ}
    (hg_meas : ∀ r : ℝ, AEStronglyMeasurable (fun z ↦ g z r)
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
    (hg0 : MemLp (fun z ↦ g z 0) 2
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
    (hg_lip : ∀ᵐ z ∂parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T,
      LipschitzWith L (g z)) :
    ∃ (u : ℝ → W1p volume Ω 2)
      (u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))),
      IsSemilinearNeumannParabolicSolution Ω T κ u₀ g u u' ∧
      (∀ t ∈ Icc 0 T,
        κ * (∫ s in (0 : ℝ)..t, ‖u' s‖ ^ 2) + (1 / 2) * ‖W1p.gradient (u t)‖ ^ 2 =
          (1 / 2) * ‖W1p.gradient u₀‖ ^ 2 +
            ∫ s in (0 : ℝ)..t,
              ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
                g (x, s) ((W1p.value (u s) : _ → ℝ) x) * (u' s : _ → ℝ) x) ∧
      ∀ (v : ℝ → W1p volume Ω 2)
        (v' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))),
        IsSemilinearNeumannParabolicSolution Ω T κ u₀ g v v' →
          EqOn v u (Icc 0 T) ∧ v' =ᵐ[volume.restrict (Ioo 0 T)] u' := by
  classical
  let Ωs : Set (EuclideanSpace ℝ (Fin N)) := Ω
  let H := Lp ℝ 2 (volume.restrict Ωs)
  let I := Icc (0 : ℝ) T
  have : Nonempty I := ⟨⟨0, ⟨le_rfl, hT.le⟩⟩⟩
  obtain ⟨Φ_g, hΦ_ae, hΦ_mem, hΦ_lip⟩ :=
    exists_memLp_nemytskii_of_continuousOn hN hΩ hT hg_meas hg0 hg_lip
  let extW (w : C(I, H)) (t : ℝ) : H :=
    w ⟨max 0 (min t T), ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩⟩
  have hext_eq : ∀ (w : C(I, H)) (s : I), extW w s.1 = w s := fun w s ↦ by
    have hidx : (⟨max 0 (min s.1 T), ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩⟩ : I) = s :=
      Subtype.ext (by change max 0 (min s.1 T) = s.1; rw [min_eq_left s.2.2, max_eq_right s.2.1])
    exact congrArg w hidx
  have hext_cont : ∀ w : C(I, H), ContinuousOn (extW w) (Icc 0 T) := fun w ↦ by
    have hclamp : Continuous (fun t : ℝ ↦
        (⟨max 0 (min t T), ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩⟩ : I)) :=
      (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
    exact (w.continuous.comp hclamp).continuousOn
  have hex_lin : ∀ w : C(I, H), ∃ (u : ℝ → W1p volume Ω 2) (u' : ℝ → H),
      IsLinearNeumannParabolicSolution Ω T κ u₀ (Φ_g (extW w)) u u' ∧
      ∀ t ∈ Icc 0 T,
        κ * (∫ s in (0 : ℝ)..t, ‖u' s‖ ^ 2) + (1 / 2) * ‖W1p.gradient (u t)‖ ^ 2 =
          (1 / 2) * ‖W1p.gradient u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ⟪Φ_g (extW w) s, u' s⟫_ℝ :=
    fun w ↦ exists_linearNeumannParabolic_H1H_C0V hN hΩ hT hκ u₀ (hΦ_mem _ (hext_cont w))
  choose U_map U'_map hU_sol hU_energy using hex_lin
  have hU_val_cont : ∀ w : C(I, H), ContinuousOn (fun t ↦ W1p.value (U_map w t)) (Icc 0 T) :=
    fun w ↦ ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
      (isLinearNeumannParabolicSolution_iff.mp (hU_sol w)).1).congr
        fun t _ ↦ (W1p.valueL_apply (U_map w t)).symm
  let Ψ (w : C(I, H)) : C(I, H) :=
    ⟨fun s ↦ W1p.value (U_map w s.1), continuousOn_iff_continuous_domRestrict.mp (hU_val_cont w)⟩
  let K_vol : ℝ := (L : ℝ) ^ 2 / κ * Real.exp ((1 / κ) * T)
  have hK_nn : 0 ≤ K_vol := by positivity
  have hΨ_step : ∀ (w₁ w₂ : C(I, H)), ∀ t ∈ Icc 0 T,
      ‖extW (Ψ w₁) t - extW (Ψ w₂) t‖ ^ 2 ≤
        K_vol * ∫ s in (0 : ℝ)..t, ‖extW w₁ s - extW w₂ s‖ ^ 2 := by
    intro w₁ w₂ t ht
    have heq₁ : extW (Ψ w₁) t = W1p.value (U_map w₁ t) := hext_eq (Ψ w₁) ⟨t, ht⟩
    have heq₂ : extW (Ψ w₂) t = W1p.value (U_map w₂ t) := hext_eq (Ψ w₂) ⟨t, ht⟩
    rw [heq₁, heq₂]
    exact norm_sub_sq_le_integral_of_isLinearNeumannParabolicSolution hT.le hκ
      (hΦ_mem _ (hext_cont w₁)) (hΦ_mem _ (hext_cont w₂))
      (hU_sol w₁) (hU_sol w₂) (hext_cont w₁) (hext_cont w₂)
      (hΦ_lip (extW w₁) (extW w₂)) ht
  have hΨ_iter_sq : ∀ (n : ℕ) (w₁ w₂ : C(I, H)), ∀ t ∈ Icc 0 T,
      ‖extW (Ψ^[n] w₁) t - extW (Ψ^[n] w₂) t‖ ^ 2 ≤
        ‖w₁ - w₂‖ ^ 2 * ((K_vol * t) ^ n / (Nat.factorial n : ℝ)) := by
    intro n w₁ w₂
    refine volterra_iterate_bound (d := fun m t ↦ ‖extW (Ψ^[m] w₁) t - extW (Ψ^[m] w₂) t‖ ^ 2)
      hK_nn
      (fun m ↦ (((hext_cont (Ψ^[m] w₁)).sub (hext_cont (Ψ^[m] w₂))).norm).pow 2)
      (fun t ht ↦ ?_)
      (fun m t ht ↦ ?_) n
    · rw [Function.iterate_zero_apply, Function.iterate_zero_apply, hext_eq w₁ ⟨t, ht⟩,
        hext_eq w₂ ⟨t, ht⟩]
      exact pow_le_pow_left₀ (norm_nonneg _) ((w₁ - w₂).norm_coe_le_norm ⟨t, ht⟩) 2
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hΨ_step (Ψ^[m] w₁) (Ψ^[m] w₂) t ht
  obtain ⟨m, hm_lt⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop (K_vol * T)
    |>.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  let C_m : ℝ := Real.sqrt ((K_vol * T) ^ m / (Nat.factorial m : ℝ))
  have hCm_nn : 0 ≤ C_m := Real.sqrt_nonneg _
  let K_nn : ℝ≥0 := ⟨C_m, hCm_nn⟩
  have hCm_lt_one : K_nn < 1 := by
    rw [← NNReal.coe_lt_one]
    change C_m < 1
    calc Real.sqrt ((K_vol * T) ^ m / (Nat.factorial m : ℝ))
        ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hm_lt.le
      _ < 1 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          norm_num
  have hΨm_contract : ContractingWith K_nn (Ψ^[m]) := by
    refine ⟨hCm_lt_one, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm,
      ContinuousMap.norm_le _ (mul_nonneg (NNReal.coe_nonneg K_nn) (norm_nonneg _))]
    intro s
    have hsq := hΨ_iter_sq m w₁ w₂ s.1 s.2
    rw [hext_eq (Ψ^[m] w₁) s, hext_eq (Ψ^[m] w₂) s] at hsq
    have hmono : (K_vol * s.1) ^ m / (Nat.factorial m : ℝ) ≤
        (K_vol * T) ^ m / (Nat.factorial m : ℝ) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hK_nn s.2.1) (mul_le_mul_of_nonneg_left s.2.2 hK_nn) m)
        (Nat.cast_nonneg _)
    have hsq' : ‖(Ψ^[m] w₁ - Ψ^[m] w₂) s‖ ^ 2 ≤ ((K_nn : ℝ) * ‖w₁ - w₂‖) ^ 2 := by
      change ‖(Ψ^[m] w₁ - Ψ^[m] w₂) s‖ ^ 2 ≤ (C_m * ‖w₁ - w₂‖) ^ 2
      dsimp only [C_m]
      rw [ContinuousMap.sub_apply, mul_pow,
        Real.sq_sqrt (div_nonneg (pow_nonneg (mul_nonneg hK_nn hT.le) m) (Nat.cast_nonneg _)),
        mul_comm _ (‖w₁ - w₂‖ ^ 2)]
      exact hsq.trans (mul_le_mul_of_nonneg_left hmono (sq_nonneg _))
    exact le_of_sq_le_sq hsq' (mul_nonneg (NNReal.coe_nonneg K_nn) (norm_nonneg _))
  let w_star : C(I, H) := hΨm_contract.fixedPoint (Ψ^[m])
  have hw_fixed : Ψ w_star = w_star := hΨm_contract.isFixedPt_fixedPoint_iterate
  let u := U_map w_star
  let u' := U'_map w_star
  have hval_eq_ext : ∀ t ∈ Icc 0 T, W1p.value (u t) = extW w_star t := fun t ht ↦ by
    have h1 : (Ψ w_star) ⟨t, ht⟩ = w_star ⟨t, ht⟩ :=
      congrArg (fun f : C(I, H) ↦ f ⟨t, ht⟩) hw_fixed
    exact h1.trans (hext_eq w_star ⟨t, ht⟩).symm
  have hh_ae_u : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (Φ_g (extW w_star) t : _ → ℝ) =ᵐ[volume.restrict Ωs]
        fun x ↦ g (x, t) ((W1p.value (u t) : _ → ℝ) x) := by
    filter_upwards [hΦ_ae (extW w_star), ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
    rwa [hval_eq_ext t (Ioo_subset_Icc_self ht_mem)]
  have hu_semilin : IsSemilinearNeumannParabolicSolution Ω T κ u₀ g u u' :=
    isSemilinearNeumannParabolicSolution_of_linear (hU_sol w_star) hh_ae_u
  have hu_grad_energy : ∀ t ∈ Icc 0 T,
      κ * (∫ s in (0 : ℝ)..t, ‖u' s‖ ^ 2) + (1 / 2) * ‖W1p.gradient (u t)‖ ^ 2 =
        (1 / 2) * ‖W1p.gradient u₀‖ ^ 2 +
          ∫ s in (0 : ℝ)..t,
            ∫ x in Ωs, g (x, s) ((W1p.value (u s) : _ → ℝ) x) * (u' s : _ → ℝ) x := by
    intro t ht
    refine (hU_energy w_star t ht).trans ?_
    congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hh_ae_u]
      with s hs
    rw [L2.inner_def]
    refine integral_congr_ae (hs.mono fun x hx ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  refine ⟨u, u', hu_semilin, hu_grad_energy, fun v v' hv ↦ ?_⟩
  obtain ⟨hv_lin_f, hvf_mem, hvf_ae, hv_lin⟩ :=
    exists_linear_of_isSemilinearNeumannParabolicSolution hN hΩ hT hg_meas hg0 hg_lip hv
  have hv_val_cont : ContinuousOn (fun t ↦ W1p.value (v t)) (Icc 0 T) :=
    ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
      (isLinearNeumannParabolicSolution_iff.mp hv_lin).1).congr
        fun t _ ↦ (W1p.valueL_apply (v t)).symm
  have hvf_eq_Φ : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      hv_lin_f s = Φ_g (fun r ↦ W1p.value (v r)) s := by
    filter_upwards [hvf_ae, hΦ_ae (fun r ↦ W1p.value (v r))] with s hs₁ hs₂
    exact Lp.ext (hs₁.trans hs₂.symm)
  have hf_diff_lip : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ‖hv_lin_f s - Φ_g (extW w_star) s‖ ≤ (L : ℝ) * ‖W1p.value (v s) - W1p.value (u s)‖ := by
    filter_upwards [hvf_eq_Φ, hΦ_lip (fun r ↦ W1p.value (v r)) (extW w_star),
      ae_restrict_mem measurableSet_Ioo] with s hfeq hlip hs_mem
    have hext_s : extW w_star s = W1p.value (u s) :=
      (hval_eq_ext s (Ioo_subset_Icc_self hs_mem)).symm
    rw [hfeq]
    rwa [hext_s] at hlip
  have hv_eq_u : EqOn v u (Icc 0 T) := by
    intro t ht
    let d_vu (r : ℝ) : ℝ := ‖W1p.value (v r) - W1p.value (u r)‖ ^ 2
    have hd_cont : ContinuousOn d_vu (Icc 0 T) :=
      (((hv_val_cont.sub (hU_val_cont w_star)).norm).pow 2)
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
    let B := max B₀ 0
    have hd_step : ∀ r ∈ Icc 0 T, d_vu r ≤ K_vol * ∫ s in (0 : ℝ)..r, d_vu s := fun r hr ↦
      norm_sub_sq_le_integral_of_isLinearNeumannParabolicSolution hT.le hκ
        hvf_mem (hΦ_mem _ (hext_cont w_star)) hv_lin (hU_sol w_star)
        hv_val_cont (hU_val_cont w_star) hf_diff_lip hr
    have hd_iter : ∀ n : ℕ, d_vu t ≤ B * ((K_vol * t) ^ n / (Nat.factorial n : ℝ)) := fun n ↦
      volterra_iterate_bound (d := fun _ ↦ d_vu) hK_nn (fun _ ↦ hd_cont)
        (fun r hr ↦ (le_abs_self (d_vu r)).trans ((Real.norm_eq_abs _ ▸ hB₀ r hr).trans
          (le_max_left _ _)))
        (fun _ r hr ↦ hd_step r hr) n t ht
    have hlim : Tendsto (fun n : ℕ ↦ B * ((K_vol * t) ^ n / (Nat.factorial n : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (FloorSemiring.tendsto_pow_div_factorial_atTop (K_vol * t)).const_mul B
    have hd_le_zero : d_vu t ≤ 0 := ge_of_tendsto hlim (.of_forall hd_iter)
    have hval_eq : W1p.value (v t) = W1p.value (u t) :=
      sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
        le_antisymm hd_le_zero (sq_nonneg _)
    exact W1p.ext_value hval_eq
  have hv_lin_same_f : IsLinearNeumannParabolicSolution Ω T κ u₀ (Φ_g (extW w_star)) v v' := by
    rw [isLinearNeumannParabolicSolution_iff] at hv_lin ⊢
    refine ⟨hv_lin.1, hv_lin.2.1, hv_lin.2.2.1, hv_lin.2.2.2.1, ?_⟩
    filter_upwards [hv_lin.2.2.2.2, hf_diff_lip, ae_restrict_mem measurableSet_Ioo]
      with s hpde_s hlip_s hs_mem w_test
    have hvu0 : W1p.value (v s) = W1p.value (u s) :=
      congrArg W1p.value (hv_eq_u (Ioo_subset_Icc_self hs_mem))
    rw [hvu0, sub_self, norm_zero, mul_zero] at hlip_s
    have hfeq : hv_lin_f s = Φ_g (extW w_star) s :=
      sub_eq_zero.mp (norm_le_zero_iff.mp hlip_s)
    rw [← hfeq]
    exact hpde_s w_test
  exact ⟨hv_eq_u,
    (eqOn_and_ae_eq_of_isLinearNeumannParabolicSolution hT.le hκ hv_lin_same_f (hU_sol w_star)).2⟩

end ContractionAndExistence

/-! ### Positive and superlinear blow-up sharpness witnesses -/

section Witnesses

private lemma const_one_lp_ne_zero_ball_semilin {N : ℕ}
    [IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))] :
    (Lp.const 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) (1 : ℝ)) ≠ 0 := by
  intro h0
  let Ωs : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
  have hvol_pos : 0 < volume Ωs :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  let c1 : Lp ℝ 2 (volume.restrict Ωs) := Lp.const 2 (volume.restrict Ωs) (1 : ℝ)
  have hsq : ∫ x, ‖(c1 : _ → ℝ) x‖ ^ 2 ∂volume.restrict Ωs = ‖c1‖ ^ 2 :=
    Lp.integral_norm_sq_eq_norm_sq c1
  have hint_eq : ∫ _ : EuclideanSpace ℝ (Fin N), (1 : ℝ) ∂volume.restrict Ωs =
      ∫ x, ‖(c1 : _ → ℝ) x‖ ^ 2 ∂volume.restrict Ωs := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 (volume.restrict Ωs) (1 : ℝ)] with x hx
    dsimp only [c1]; rw [hx, Function.const_apply, norm_one, one_pow]
  have hint : ∫ _ : EuclideanSpace ℝ (Fin N), (1 : ℝ) ∂volume.restrict Ωs = 0 := by
    rw [hint_eq, hsq]; dsimp only [c1]; rw [h0, norm_zero, zero_pow two_ne_zero]
  rw [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ] at hint
  exact (ENNReal.toReal_pos hvol_pos.ne' Metric.isBounded_ball.measure_lt_top.ne).ne' hint

/-- **Positive nontrivial semilinear witness on the 1D unit ball.** On `Ω = B(0, 1) ⊆ ℝ¹` with
`T = 1`, `κ = 1`, `g(z, r) = r`, and `u₀ ≡ 1`, the spatially homogeneous exponential trajectory
`u(t) = W1p.const (exp t)` with `u'(t) = Lp.const 2 _ (exp t)` solves
`IsSemilinearNeumannParabolicSolution` with `u 1 ≠ u 0` and `u₀ ≠ 0`. -/
theorem exists_nontrivial_semilinearNeumannParabolicSolution_ball :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
    ∃ (u₀ : W1p volume Ω 2) (u : ℝ → W1p volume Ω 2)
      (u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))),
      IsSemilinearNeumannParabolicSolution Ω 1 1 u₀ (fun _ r ↦ r) u u' ∧
      u 1 ≠ u 0 ∧ u₀ ≠ 0 := by
  intro Ω
  have hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    isSmoothBoundedDomain_ball 0 zero_lt_one
  have := isFiniteMeasure_restrict_of_isBounded hΩ.isBounded
  have := isFiniteMeasure_restrict_Ioo_semilin 0 1
  let Ωs : Set (EuclideanSpace ℝ (Fin 1)) := (Ω : Set (EuclideanSpace ℝ (Fin 1)))
  let c1 : Lp ℝ 2 (volume.restrict Ωs) := Lp.const 2 (volume.restrict Ωs) 1
  have hc1_ne : c1 ≠ 0 := const_one_lp_ne_zero_ball_semilin
  have hsmul_const : ∀ r : ℝ, r • c1 = Lp.const 2 (volume.restrict Ωs) r := fun r ↦ by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul r c1,
      Lp.coeFn_const 2 (volume.restrict Ωs) (1 : ℝ),
      Lp.coeFn_const 2 (volume.restrict Ωs) r] with x h1 h2 h3
    rw [h1, Pi.smul_apply, h2, h3, Function.const_apply, Function.const_apply, smul_eq_mul,
      mul_one]
  let constL : ℝ →L[ℝ] W1p volume Ω 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight (W1p.const 1)
  have hconst_eq : ∀ r : ℝ, W1p.const r = constL r := fun r ↦ by
    apply W1p.ext_value
    rw [W1p.value_const, ← W1p.valueL_apply, show constL r = r • W1p.const 1 from rfl,
      map_smul, W1p.valueL_apply, W1p.value_const]
    exact (hsmul_const r).symm
  let u : ℝ → W1p volume Ω 2 := fun t ↦ W1p.const (Real.exp t)
  let u' : ℝ → Lp ℝ 2 (volume.restrict Ωs) := fun t ↦ Real.exp t • c1
  refine ⟨hΩ, W1p.const 1, u, u', ?_, ?_, ?_⟩
  · refine isSemilinearNeumannParabolicSolution_of_linear
      (h := u') (isLinearNeumannParabolicSolution_iff.mpr
        ⟨(constL.continuous.comp Real.continuous_exp).continuousOn.congr
          fun t _ ↦ hconst_eq (Real.exp t), by simp [u], ?_, fun t _ ↦ ?_,
          .of_forall fun t v ↦ by simp only [u, W1p.gradient_const, inner_zero_left, add_zero,
            one_mul]⟩) ?_
    · exact ((Real.continuous_exp.smul
        continuous_const).continuousOn).memLp_restrict_of_subset_isCompact
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
    · have hint : ∫ s in (0 : ℝ)..t, u' s = (Real.exp t - 1) • c1 := by
        dsimp only [u']
        rw [intervalIntegral.integral_smul_const, integral_exp, Real.exp_zero]
      rw [W1p.value_const, W1p.value_const, hint, ← hsmul_const (Real.exp t)]
      change Real.exp t • c1 = c1 + (Real.exp t - 1) • c1
      rw [sub_smul, one_smul, add_sub_cancel]
    · filter_upwards with t
      rw [W1p.value_const, ← hsmul_const (Real.exp t)]
  · intro heq
    have hv := congrArg W1p.value heq
    simp only [u, Real.exp_zero, W1p.value_const] at hv
    have hv' : Real.exp 1 • c1 = c1 := (hsmul_const (Real.exp 1)).trans hv
    have hsub : (Real.exp 1 - 1) • c1 = 0 := by
      rw [sub_smul, one_smul]; exact sub_eq_zero.mpr hv'
    rcases smul_eq_zero.mp hsub with hcoeff | hc0
    · linarith [Real.add_one_lt_exp one_ne_zero]
    · exact hc1_ne hc0
  · intro h0
    have hv := congrArg W1p.value h0
    rw [W1p.value_const, ← W1p.valueL_apply, map_zero] at hv
    exact hc1_ne hv

/-- **Negative semilinear witness (initial-value mismatch).** On the 1D unit ball, perturbing
`u₀ ≠ 0` while keeping the identically zero trajectory `u ≡ 0`, `u' ≡ 0` violates
`IsSemilinearNeumannParabolicSolution`. -/
theorem exists_not_isSemilinearNeumannParabolicSolution_of_initial_mismatch :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ u₀ : W1p volume Ω 2,
      u₀ ≠ 0 ∧ ¬ IsSemilinearNeumannParabolicSolution Ω 1 1 u₀ (fun _ r ↦ r) 0 0 := by
  intro Ω
  obtain ⟨_, u₀, _, _, _, _, hu₀_ne⟩ := exists_nontrivial_semilinearNeumannParabolicSolution_ball
  exact ⟨u₀, hu₀_ne,
    fun hsol ↦ hu₀_ne (isSemilinearNeumannParabolicSolution_iff.mp hsol).2.1.symm⟩

private abbrev unitBallOpen1 : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

private instance instIsFiniteMeasureRestrictUnitBallOpen1 :
    IsFiniteMeasure (volume.restrict (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1)))) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

/-- Scalar Riccati blow-up contradiction on `[0, 2]`: no function `m` of the form
`m(t) = 1 + ∫₀ᵗ dm(s) ds` with `dm ∈ L¹(0, 2)` can satisfy `m(t)² ≤ dm(t)` a.e. on `(0, 2)`. -/
private lemma false_of_riccati_primitive_on_two {m dm : ℝ → ℝ}
    (hdm_int : IntervalIntegrable dm volume 0 2)
    (hm_ftc : ∀ t ∈ Icc (0 : ℝ) 2, m t = 1 + ∫ s in (0 : ℝ)..t, dm s)
    (hdm_ge_sq : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2), (m t) ^ 2 ≤ dm t) :
    False := by
  have h02 : (0 : ℝ) ≤ 2 := by norm_num
  have hm0 : m 0 = 1 := by simpa using hm_ftc 0 ⟨le_rfl, h02⟩
  have hm_ac : AbsolutelyContinuousOnInterval m 0 2 := by
    have h0 : AbsolutelyContinuousOnInterval (fun t ↦ 1 + ∫ s in (0 : ℝ)..t, dm s) 0 2 :=
      (contDiff_const (n := 1)).contDiffOn.absolutelyContinuousOnInterval.add
        (hdm_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)
    exact h0.congr fun t ht ↦ (hm_ftc t (uIcc_of_le h02 ▸ ht)).symm
  have hdm_nonneg : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2), 0 ≤ dm t :=
    hdm_ge_sq.mono fun t ht ↦ (sq_nonneg (m t)).trans ht
  have hm_ge_one : ∀ t ∈ Icc (0 : ℝ) 2, 1 ≤ m t := fun t ht ↦ by
    rw [hm_ftc t ht]
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, dm s := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      exact integral_nonneg_of_ae
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hdm_nonneg)
    linarith
  have hinv_lip : LipschitzOnWith 1 (fun r : ℝ ↦ -r⁻¹) (Ici (1 : ℝ)) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    have ha_pos : (0 : ℝ) < a := lt_of_lt_of_le zero_lt_one ha
    have hb_pos : (0 : ℝ) < b := lt_of_lt_of_le zero_lt_one hb
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have hdiff : -a⁻¹ - -b⁻¹ = (a - b) / (a * b) := by
      field_simp [ha_pos.ne', hb_pos.ne']; ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
    have hab : 1 ≤ a * b := by nlinarith [mem_Ici.mp ha, mem_Ici.mp hb]
    exact div_le_self (abs_nonneg _) hab
  let g : ℝ → ℝ := (fun r : ℝ ↦ -r⁻¹) ∘ m
  have hg_ac : AbsolutelyContinuousOnInterval g 0 2 :=
    hinv_lip.comp_absolutelyContinuousOnInterval
      (fun t ht ↦ hm_ge_one t (uIcc_of_le h02 ▸ ht)) hm_ac
  have hderiv_g_ge : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), 1 ≤ deriv g t := by
    have hdm_Icc : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), (m t) ^ 2 ≤ dm t := by
      rwa [← restrict_Ioo_eq_restrict_Icc]
    have hnot_end : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), t ∈ Ioo (0 : ℝ) 2 := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    have hftc_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), HasDerivAt m (dm t) t := by
      have h1 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
          HasDerivAt (fun r ↦ 1 + ∫ s in (0 : ℝ)..r, dm s) (dm t) t := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hdm_int.ae_hasDerivAt_integral] with t ht htIcc
        exact (ht (uIcc_of_le h02 ▸ htIcc) 0 left_mem_uIcc).const_add 1
      filter_upwards [hnot_end, h1] with t htIoo hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs
      exact hm_ftc s (Ioo_subset_Icc_self hs)
    filter_upwards [hftc_deriv, hdm_Icc, ae_restrict_mem measurableSet_Icc]
      with t hdm_t hsq_t htIcc
    have hm_pos : 0 < m t := lt_of_lt_of_le zero_lt_one (hm_ge_one t htIcc)
    have hdg : HasDerivAt g (dm t / (m t) ^ 2) t :=
      ((hdm_t.inv hm_pos.ne').neg).congr_deriv (by ring)
    rw [hdg.deriv, one_le_div (sq_pos_of_pos hm_pos)]
    exact hsq_t
  have hftc_g : g 2 - g 0 = ∫ s in (0 : ℝ)..2, deriv g s := hg_ac.integral_deriv_eq_sub.symm
  have hge_two : (2 : ℝ) ≤ g 2 - g 0 := calc
    (2 : ℝ) = ∫ _s in (0 : ℝ)..2, (1 : ℝ) := by simp
    _ ≤ ∫ s in (0 : ℝ)..2, deriv g s :=
        intervalIntegral.integral_mono_ae_restrict h02 intervalIntegrable_const
          hg_ac.intervalIntegrable_deriv hderiv_g_ge
    _ = g 2 - g 0 := hftc_g.symm
  have hm2_pos : 0 < m 2 := lt_of_lt_of_le zero_lt_one (hm_ge_one 2 ⟨h02, le_rfl⟩)
  have hg_lt : g 2 - g 0 < 1 := by
    dsimp only [g, Function.comp_apply]
    rw [hm0, inv_one]
    linarith [inv_pos.mpr hm2_pos]
  linarith

/-- **Sharpness of global Lipschitz growth (finite-time blow-up for quadratic reaction).** On
`Ω = B(0, 1) ⊆ ℝ¹` with `κ = 1`, locally Lipschitz reaction `g(z, r) = r ^ 2`, and any constant-`1`
initial datum `u₀ ∈ W^{1,2}(Ω)` (such a datum exists), there is no strong-in-time semilinear
Neumann parabolic solution on `[0, 2]`. -/
theorem not_exists_isSemilinearNeumannParabolicSolution_sq_ball :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    (∃ u₀ : W1p volume Ω 2,
      (W1p.value u₀ : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))] 1) ∧
    ∀ u₀ : W1p volume Ω 2,
      (W1p.value u₀ : _ → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))] 1 →
      ¬ ∃ (u : ℝ → W1p volume Ω 2)
          (u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))),
          IsSemilinearNeumannParabolicSolution Ω 2 1 u₀ (fun _ r ↦ r ^ 2) u u' := by
  intro Ω
  let c1 : Lp ℝ 2 (volume.restrict (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1)))) :=
    Lp.const 2 (volume.restrict (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1)))) (1 : ℝ)
  have hc1_ae : (c1 : _ → ℝ) =ᵐ[volume.restrict (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1)))]
      1 := Lp.coeFn_const 2 (volume.restrict (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1)))) 1
  refine ⟨⟨(W1p.const 1 : W1p volume unitBallOpen1 2), by
    change (W1p.value (W1p.const 1 : W1p volume unitBallOpen1 2) : _ → ℝ) =ᵐ[_] 1
    rw [W1p.value_const]; exact hc1_ae⟩, ?_⟩
  intro u₀ hu₀_ae ⟨u, u', hsol⟩
  have hu₀_eq : u₀ = (W1p.const 1 : W1p volume unitBallOpen1 2) := by
    apply W1p.ext_value
    change W1p.value u₀ = W1p.value (W1p.const 1 : W1p volume unitBallOpen1 2)
    rw [W1p.value_const]
    exact Lp.ext (hu₀_ae.trans hc1_ae.symm)
  subst hu₀_eq
  change IsSemilinearNeumannParabolicSolution unitBallOpen1 2 1 (W1p.const 1)
    (fun _ r ↦ r ^ 2) u u' at hsol
  rw [isSemilinearNeumannParabolicSolution_iff] at hsol
  rcases hsol with ⟨_, hu0, hu'_mem, hu_ftc, hpde⟩
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 2)) :=
    isFiniteMeasure_restrict_Ioo_semilin 0 2
  have hvol_pos : 0 < volume (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1))) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hvol_lt : volume (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1))) < ⊤ :=
    measure_ball_lt_top
  let V : ℝ := (volume (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1)))).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  have hc1_norm_sq : ‖c1‖ ^ 2 = V := by
    rw [← Lp.integral_norm_sq_eq_norm_sq c1]
    have hcongr : ∫ x, ‖(c1 : _ → ℝ) x‖ ^ 2 ∂volume.restrict ↑unitBallOpen1 =
        ∫ _ : EuclideanSpace ℝ (Fin 1), (1 : ℝ) ∂volume.restrict ↑unitBallOpen1 := by
      refine integral_congr_ae ?_
      filter_upwards [hc1_ae] with x hx
      rw [hx, Pi.one_apply, norm_one, one_pow]
    rw [hcongr, integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
  let avgL : Lp ℝ 2 (volume.restrict (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1)))) →L[ℝ] ℝ :=
    V⁻¹ • innerSL ℝ c1
  have havgL_apply : ∀ w : Lp ℝ 2 (volume.restrict
      (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1)))),
      avgL w = V⁻¹ * ∫ x in (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1))), (w : _ → ℝ) x :=
    fun w ↦ by
      change V⁻¹ * ⟪c1, w⟫_ℝ =
        V⁻¹ * ∫ x in (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1))), (w : _ → ℝ) x
      congr 1
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hc1_ae] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, Pi.one_apply, mul_one]
  let m : ℝ → ℝ := fun t ↦ avgL (W1p.value (u t))
  let dm : ℝ → ℝ := fun t ↦ avgL (u' t)
  have hm0 : m 0 = 1 := by
    dsimp only [m]
    rw [hu0, W1p.value_const, havgL_apply]
    have hint : ∫ x in (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1))), (c1 : _ → ℝ) x = V := by
      have h1 : ∫ x in (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1))), (c1 : _ → ℝ) x =
          ∫ _ : EuclideanSpace ℝ (Fin 1), (1 : ℝ) ∂volume.restrict ↑unitBallOpen1 :=
        integral_congr_ae hc1_ae
      rw [h1, integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
    change V⁻¹ * ∫ x in (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1))), (c1 : _ → ℝ) x = 1
    rw [hint, inv_mul_cancel₀ hV_pos.ne']
  have h02 : (0 : ℝ) ≤ 2 := by norm_num
  have hu'_int : IntervalIntegrable u' volume 0 2 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h02).mpr (hu'_mem.integrable one_le_two)
  have hdm_int : IntervalIntegrable dm volume 0 2 :=
    ⟨avgL.integrable_comp hu'_int.1, avgL.integrable_comp hu'_int.2⟩
  have hm_ftc : ∀ t ∈ Icc (0 : ℝ) 2, m t = 1 + ∫ s in (0 : ℝ)..t, dm s := fun t ht ↦ by
    have ht_int : IntervalIntegrable u' volume 0 t :=
      hu'_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le h02]))
    dsimp only [m, dm]
    rw [hu_ftc t ht, map_add, avgL.intervalIntegral_comp_comm ht_int]
    have h0 : avgL (W1p.value (W1p.const 1 : W1p volume unitBallOpen1 2)) = 1 := by
      have := hm0; rwa [show m 0 = avgL (W1p.value (W1p.const 1 : W1p volume unitBallOpen1 2)) by
        dsimp only [m]; rw [hu0]] at this
    rw [h0]
  have hdm_ge_sq : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2), (m t) ^ 2 ≤ dm t := by
    filter_upwards [hpde] with t ht
    have htest := ht.2 (W1p.const 1)
    rw [W1p.gradient_const, inner_zero_right, add_zero, one_mul, W1p.value_const] at htest
    have hdm_eq : dm t = V⁻¹ *
        ∫ x in (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1))),
          ((W1p.value (u t) : _ → ℝ) x) ^ 2 := by
      change V⁻¹ * ⟪c1, u' t⟫_ℝ = V⁻¹ *
        ∫ x in (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1))),
          ((W1p.value (u t) : _ → ℝ) x) ^ 2
      rw [real_inner_comm, htest]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hc1_ae] with x hx
      rw [hx, Pi.one_apply, mul_one]
    have hcs : |⟪c1, W1p.value (u t)⟫_ℝ| ≤ ‖c1‖ * ‖W1p.value (u t)‖ :=
      abs_real_inner_le_norm c1 (W1p.value (u t))
    have hcs_sq : (⟪c1, W1p.value (u t)⟫_ℝ) ^ 2 ≤ V * ‖W1p.value (u t)‖ ^ 2 := by
      have h1 : (⟪c1, W1p.value (u t)⟫_ℝ) ^ 2 ≤ (‖c1‖ * ‖W1p.value (u t)‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rwa [mul_pow, hc1_norm_sq] at h1
    have hnorm_sq : ‖W1p.value (u t)‖ ^ 2 =
        ∫ x in (unitBallOpen1 : Set (EuclideanSpace ℝ (Fin 1))),
          ((W1p.value (u t) : _ → ℝ) x) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.value (u t))]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, sq_abs]
    rw [hdm_eq, ← hnorm_sq]
    change (V⁻¹ * ⟪c1, W1p.value (u t)⟫_ℝ) ^ 2 ≤ V⁻¹ * ‖W1p.value (u t)‖ ^ 2
    rw [mul_pow, sq V⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hV_pos.le)
    rw [inv_mul_le_iff₀ hV_pos]
    exact hcs_sq
  exact false_of_riccati_primitive_on_two hdm_int hm_ftc hdm_ge_sq

end Witnesses

end TauCeti.PDE
