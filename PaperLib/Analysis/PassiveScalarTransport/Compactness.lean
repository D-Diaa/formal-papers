module

public import PaperLib.Analysis.PassiveScalarTransport.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak Sequential Compactness and Vanishing-Viscosity Limits

Weak sequential compactness of norm-bounded sequences in real Hilbert spaces and extraction of
weak-$L^2((0, T] \times \mathbb{T}^d)$ vanishing-viscosity transport limits and subinterval energy
lower-semicontinuity bounds on `UnitAddTorus (Fin d)`.

## Main declarations

- `InnerProductSpace.exists_weak_tendsto_subseq_of_norm_le`: weak sequential compactness of closed
  balls in an arbitrary real Hilbert space via separable closed span reduction and sequential
  Banach–Alaoglu.
- `UnitAddTorus.exists_weakL2_vanishingViscosity_limit_of_l2_bound`: extraction of a strictly
  decreasing sequence $\kappa_n \to 0^+$ and a weak-$L^2((0, T] \times \mathbb{T}^d)$ limit
  $\theta$ solving the weak transport equation from a uniform spacetime-$L^2$ bound.
- `UnitAddTorus.subinterval_l2_le_of_weakL2_tendsto`: weak-$L^2$ lower semicontinuity of
  spacetime $L^2$ integrals over any subinterval $[a, b] \subseteq [0, T]$.
-/

open MeasureTheory Filter

namespace InnerProductSpace

/-- Weak sequential compactness of closed balls in an arbitrary real Hilbert space: every
norm-bounded sequence `x : ℕ → H` (`‖x n‖ ≤ R`) admits a strictly increasing subsequence
converging weakly to some `xLim : H` with `‖xLim‖ ≤ R`. -/
public theorem exists_weak_tendsto_subseq_of_norm_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {x : ℕ → H} {R : ℝ} (hx : ∀ n : ℕ, ‖x n‖ ≤ R) :
    ∃ (σ : ℕ → ℕ) (xLim : H),
      StrictMono σ ∧ ‖xLim‖ ≤ R ∧
        ∀ w : H, Tendsto (fun k ↦ inner ℝ (x (σ k)) w) atTop (nhds (inner ℝ xLim w)) := by
  let Y : Submodule ℝ H := (Submodule.span ℝ (Set.range x)).topologicalClosure
  have hY_sep : TopologicalSpace.SeparableSpace Y :=
    (Set.countable_range x).isSeparable.span.closure.separableSpace
  let y : ℕ → Y := fun n ↦ ⟨x n, subset_closure (Submodule.subset_span ⟨n, rfl⟩)⟩
  let φ : ℕ → WeakDual ℝ Y := fun n ↦
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ Y (y n))
  have hφ_mem : ∀ n : ℕ,
      φ n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) R := by
    intro n
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖InnerProductSpace.toDual ℝ Y (y n)‖ ≤ R
    rw [(InnerProductSpace.toDual ℝ Y).norm_map (y n)]
    exact hx n
  have hcmp : IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) R) :=
    WeakDual.isSeqCompact_closedBall ℝ Y 0 R
  obtain ⟨ψ, hψ_mem, σ, hσ_mono, hσ_tendsto⟩ := hcmp hφ_mem
  let yLim : Y := (InnerProductSpace.toDual ℝ Y).symm (WeakDual.toStrongDual ψ)
  let xLim : H := yLim
  have hxLim_norm : ‖xLim‖ ≤ R := by
    have hnorm : ‖xLim‖ = ‖WeakDual.toStrongDual ψ‖ := by
      change ‖(yLim : H)‖ = ‖WeakDual.toStrongDual ψ‖
      rw [Submodule.norm_coe]
      exact (InnerProductSpace.toDual ℝ Y).symm.norm_map (WeakDual.toStrongDual ψ)
    rw [hnorm]
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hψ_mem
    exact hψ_mem
  refine ⟨σ, xLim, hσ_mono, hxLim_norm, fun w ↦ ?_⟩
  have heval : Tendsto (fun k ↦ φ (σ k) (Y.orthogonalProjectionOnto w)) atTop
      (nhds (ψ (Y.orthogonalProjectionOnto w))) :=
    ((WeakDual.eval_continuous (𝕜 := ℝ) (Y.orthogonalProjectionOnto w)).tendsto ψ).comp hσ_tendsto
  have heval_eq : (fun k ↦ φ (σ k) (Y.orthogonalProjectionOnto w)) =
      fun k ↦ inner ℝ (x (σ k)) w := by
    ext k
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (y (σ k)) w
  have hlim_eq : ψ (Y.orthogonalProjectionOnto w) = inner ℝ xLim w := by
    change (WeakDual.toStrongDual ψ) (Y.orthogonalProjectionOnto w) = inner ℝ (yLim : H) w
    rw [← InnerProductSpace.toDual_symm_apply]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left yLim w
  rwa [heval_eq, hlim_eq] at heval

end InnerProductSpace

namespace UnitAddTorus

variable {d : ℕ}

private lemma memLp_two_spacetime_of_continuous {T : ℝ} {G : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hG : Continuous G) : MemLp G 2 ((volume.restrict (Set.Ioc 0 T)).prod volume) := by
  have hμI : IsFiniteMeasure (volume.restrict (Set.Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Set.Icc 0 T ×ˢ Set.univ) hG.continuousOn
  refine MemLp.of_bound hG.aestronglyMeasurable C ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp using hC p ⟨⟨le_of_lt hp.1, hp.2⟩, Set.mem_univ p.2⟩

private lemma memLp_two_dotGrad_of_memLinftySpacetime {T : ℝ}
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u)
    {ψ : ℝ → UnitAddTorus (Fin d) → ℝ} (hψ : IsMacroTestFunction T ψ) :
    MemLp (Function.uncurry fun t x ↦ dotGrad (u t) (ψ t) x) 2
      ((volume.restrict (Set.Ioc 0 T)).prod volume) := by
  let μ : Measure (ℝ × UnitAddTorus (Fin d)) := (volume.restrict (Set.Ioc 0 T)).prod volume
  have hμ_eq :
      (volume.restrict (Set.Ico 0 T)).prod (volume : Measure (UnitAddTorus (Fin d))) = μ := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have hu_meas : AEStronglyMeasurable (Function.uncurry u) μ := by
    rw [← hμ_eq]; exact hu.aestronglyMeasurable
  obtain ⟨U, _, hu_bd⟩ := hu.exists_ae_norm_le
  have hu_bd' : ∀ᵐ p ∂μ, ‖u p.1 p.2‖ ≤ U := by rwa [← hμ_eq]
  have hsum : (Function.uncurry fun t x ↦ dotGrad (u t) (ψ t) x) =
      fun p : ℝ × UnitAddTorus (Fin d) ↦
        ∑ i : Fin d, u p.1 p.2 i * coordPartialDeriv i (ψ p.1) p.2 := by
    ext ⟨t, x⟩; simp [dotGrad_def]
  rw [hsum]
  refine memLp_finsetSum
    (f := fun (i : Fin d) (p : ℝ × UnitAddTorus (Fin d)) ↦
      u p.1 p.2 i * coordPartialDeriv i (ψ p.1) p.2)
    Finset.univ fun i _ ↦ ?_
  have hdψ_cont : Continuous (Function.uncurry fun t x ↦ coordPartialDeriv i (ψ t) x) :=
    continuous_uncurry_of_continuous_lift (contDiff_lift_coordPartialDeriv hψ.1 i).continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Set.Icc 0 T ×ˢ Set.univ) hdψ_cont.continuousOn
  have hμI : IsFiniteMeasure (volume.restrict (Set.Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hui_meas : AEStronglyMeasurable (fun p : ℝ × UnitAddTorus (Fin d) ↦ u p.1 p.2 i) μ :=
    (continuous_apply i).comp_aestronglyMeasurable hu_meas
  refine MemLp.of_bound (hui_meas.mul hdψ_cont.aestronglyMeasurable) (max U 0 * max M 0) ?_
  filter_upwards [hu_bd', Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hpU hp_mem
  have hUi : ‖u p.1 p.2 i‖ ≤ max U 0 :=
    (norm_le_pi_norm (u p.1 p.2) i).trans (hpU.trans (le_max_left U 0))
  have hMi : ‖coordPartialDeriv i (ψ p.1) p.2‖ ≤ max M 0 :=
    (hM p ⟨⟨le_of_lt hp_mem.1, hp_mem.2⟩, Set.mem_univ p.2⟩).trans (le_max_left M 0)
  rw [norm_mul]
  exact mul_le_mul hUi hMi (norm_nonneg _) (le_max_right U 0)

private lemma intervalIntegral_integral_eq_integral_prod {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable (Function.uncurry f) ((volume.restrict (Set.Ioc a b)).prod volume)) :
    (∫ t in a..b, ∫ x : UnitAddTorus (Fin d), f t x) =
      ∫ p, f p.1 p.2 ∂((volume.restrict (Set.Ioc a b)).prod volume) := by
  rw [intervalIntegral.integral_of_le hab]
  exact (integral_prod (Function.uncurry f) hf).symm

private lemma weakTransport_of_weakL2_vanishingViscosity {T : ℝ} (hT : 0 < T)
    {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ} (hu : MemLinftySpacetime T u)
    {θ₀ : UnitAddTorus (Fin d) → ℝ} (hθ₀ : Integrable θ₀ volume)
    {θFam : ℝ → ℝ → UnitAddTorus (Fin d) → ℝ} {κSeq : ℕ → ℝ} {θ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hκSeq_pos : ∀ n : ℕ, 0 < κSeq n) (hκSeq_lim : Tendsto κSeq atTop (nhds 0))
    (hwad : ∀ κ > 0, IsWeakAdvectionDiffusionSolution T κ u θ₀ (θFam κ))
    (hl2 : ∀ κ > 0,
      MemLp (Function.uncurry (θFam κ)) 2 ((volume.restrict (Set.Ioc 0 T)).prod volume))
    (hθ_memLp : MemLp (Function.uncurry θ) 2 ((volume.restrict (Set.Ioc 0 T)).prod volume))
    (hweak_L2 : ∀ w : ℝ → UnitAddTorus (Fin d) → ℝ,
      MemLp (Function.uncurry w) 2 ((volume.restrict (Set.Ioc 0 T)).prod volume) →
      Tendsto (fun n : ℕ ↦
        ∫ p, θFam (κSeq n) p.1 p.2 * w p.1 p.2 ∂((volume.restrict (Set.Ioc 0 T)).prod volume))
        atTop
        (nhds (∫ p, θ p.1 p.2 * w p.1 p.2 ∂((volume.restrict (Set.Ioc 0 T)).prod volume)))) :
    IsWeakTransportSolution T u θ₀ θ := by
  intro ψ hψ
  let μ : Measure (ℝ × UnitAddTorus (Fin d)) := (volume.restrict (Set.Ioc 0 T)).prod volume
  let w : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦ timeDeriv ψ t x + dotGrad (u t) (ψ t) x
  have htψ_memLp : MemLp (Function.uncurry (timeDeriv ψ)) 2 μ :=
    memLp_two_spacetime_of_continuous
      (continuous_uncurry_of_continuous_lift (contDiff_lift_timeDeriv hψ.1).continuous)
  have huψ_memLp : MemLp (Function.uncurry fun t x ↦ dotGrad (u t) (ψ t) x) 2 μ :=
    memLp_two_dotGrad_of_memLinftySpacetime hu hψ
  have hw_memLp : MemLp (Function.uncurry w) 2 μ := htψ_memLp.add huψ_memLp
  have hlap_cont : Continuous (Function.uncurry fun t x ↦ laplacian (ψ t) x) := by
    rw [show (Function.uncurry fun t x ↦ laplacian (ψ t) x) =
        fun p : ℝ × UnitAddTorus (Fin d) ↦
          ∑ j : Fin d, coordPartialDeriv j (coordPartialDeriv j (ψ p.1)) p.2 from
      funext fun p ↦ laplacian_def (ψ p.1) p.2]
    refine continuous_finsetSum _ fun j _ ↦ continuous_uncurry_of_continuous_lift
      (ψ := fun s y ↦ coordPartialDeriv j (coordPartialDeriv j (ψ s)) y) ?_
    have hcd1 := contDiff_lift_coordPartialDeriv (ψ := ψ) hψ.1 j
    exact (contDiff_lift_coordPartialDeriv
      (ψ := fun s y ↦ coordPartialDeriv j (ψ s) y) hcd1 j).continuous
  have hlap_memLp : MemLp (Function.uncurry fun t x ↦ laplacian (ψ t) x) 2 μ :=
    memLp_two_spacetime_of_continuous hlap_cont
  have hθw_int : Integrable (Function.uncurry fun t x ↦ θ t x * w t x) μ :=
    hθ_memLp.integrable_mul hw_memLp
  have hθw_eq : ∀ t x, θ t x * timeDeriv ψ t x + θ t x * dotGrad (u t) (ψ t) x = θ t x * w t x :=
    fun t x ↦ by dsimp [w]; ring
  have hinit_int : Integrable (fun x : UnitAddTorus (Fin d) ↦ θ₀ x * ψ 0 x) volume := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hψ.isSmoothTorus_slice 0).continuous.continuousOn
    exact hθ₀.mul_bdd (hψ.isSmoothTorus_slice 0).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hM x (Set.mem_univ x))
  refine ⟨?_, ?_, hinit_int, ?_⟩
  · rw [Set.uIoc_of_le hT.le]
    simp_rw [hθw_eq]
    exact hθw_int.prod_right_ae
  · simp_rw [hθw_eq]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact hθw_int.integral_prod_left
  · have h_tr_lim : Tendsto (fun n : ℕ ↦
        ∫ p, θFam (κSeq n) p.1 p.2 * w p.1 p.2 ∂μ) atTop
        (nhds (∫ t in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d),
          (θ t x * timeDeriv ψ t x + θ t x * dotGrad (u t) (ψ t) x))) := by
      simp_rw [hθw_eq]
      rw [intervalIntegral_integral_eq_integral_prod hT.le hθw_int]
      exact hweak_L2 w hw_memLp
    have h_diff_lim : Tendsto (fun n : ℕ ↦
        κSeq n * ∫ p, θFam (κSeq n) p.1 p.2 * laplacian (ψ p.1) p.2 ∂μ) atTop (nhds 0) := by
      have h0 : (0 : ℝ) = 0 * ∫ p, θ p.1 p.2 * laplacian (ψ p.1) p.2 ∂μ := by simp
      rw [h0]
      exact hκSeq_lim.mul (hweak_L2 (fun t x ↦ laplacian (ψ t) x) hlap_memLp)
    have h_eq_zero : ∀ n : ℕ,
        (∫ p, θFam (κSeq n) p.1 p.2 * w p.1 p.2 ∂μ) +
          κSeq n * (∫ p, θFam (κSeq n) p.1 p.2 * laplacian (ψ p.1) p.2 ∂μ) +
          (∫ x : UnitAddTorus (Fin d), θ₀ x * ψ 0 x) = 0 := fun n ↦ by
      have hsol := hwad (κSeq n) (hκSeq_pos n) ψ hψ
      have hn_memLp := hl2 (κSeq n) (hκSeq_pos n)
      have h1_int : Integrable (Function.uncurry fun t x ↦ θFam (κSeq n) t x * w t x) μ :=
        hn_memLp.integrable_mul hw_memLp
      have h2_int : Integrable
          (Function.uncurry fun t x ↦ θFam (κSeq n) t x * laplacian (ψ t) x) μ :=
        hn_memLp.integrable_mul hlap_memLp
      have h2_scaled_int : Integrable
          (Function.uncurry fun t x ↦ κSeq n * θFam (κSeq n) t x * laplacian (ψ t) x) μ :=
        (h2_int.const_mul (κSeq n)).congr
          (Eventually.of_forall fun p ↦ by dsimp only [Function.uncurry]; ring)
      have hslice_ae : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
          (∫ x : UnitAddTorus (Fin d),
            (θFam (κSeq n) t x * timeDeriv ψ t x + θFam (κSeq n) t x * dotGrad (u t) (ψ t) x +
              κSeq n * θFam (κSeq n) t x * laplacian (ψ t) x)) =
            (∫ x : UnitAddTorus (Fin d), θFam (κSeq n) t x * w t x) +
              ∫ x : UnitAddTorus (Fin d), κSeq n * θFam (κSeq n) t x * laplacian (ψ t) x := by
        filter_upwards [h1_int.prod_right_ae, h2_scaled_int.prod_right_ae] with t ht1 ht2
        dsimp only [Function.uncurry] at ht1 ht2
        have h_add : (fun x : UnitAddTorus (Fin d) ↦
            θFam (κSeq n) t x * timeDeriv ψ t x + θFam (κSeq n) t x * dotGrad (u t) (ψ t) x +
              κSeq n * θFam (κSeq n) t x * laplacian (ψ t) x) =
            fun x ↦ θFam (κSeq n) t x * w t x +
              κSeq n * θFam (κSeq n) t x * laplacian (ψ t) x := by
          ext x; dsimp [w]; ring
        rw [h_add, integral_add ht1 ht2]
      have h1_left : IntervalIntegrable
          (fun t ↦ ∫ x : UnitAddTorus (Fin d), θFam (κSeq n) t x * w t x) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr h1_int.integral_prod_left
      have h2_left : IntervalIntegrable
          (fun t ↦ ∫ x : UnitAddTorus (Fin d),
            κSeq n * θFam (κSeq n) t x * laplacian (ψ t) x) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
          h2_scaled_int.integral_prod_left
      have h_int_split :
          (∫ t in (0 : ℝ)..T, ∫ x : UnitAddTorus (Fin d),
            (θFam (κSeq n) t x * timeDeriv ψ t x + θFam (κSeq n) t x * dotGrad (u t) (ψ t) x +
              κSeq n * θFam (κSeq n) t x * laplacian (ψ t) x)) =
            (∫ p, θFam (κSeq n) p.1 p.2 * w p.1 p.2 ∂μ) +
              κSeq n * ∫ p, θFam (κSeq n) p.1 p.2 * laplacian (ψ p.1) p.2 ∂μ := by
        rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp
          (by rwa [Set.uIoc_of_le hT.le])),
          intervalIntegral.integral_add h1_left h2_left,
          intervalIntegral_integral_eq_integral_prod hT.le h1_int,
          intervalIntegral_integral_eq_integral_prod hT.le h2_scaled_int]
        congr 1
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp [mul_assoc])
      linarith [hsol.2.2.2, h_int_split]
    have hsum_lim := (h_tr_lim.add h_diff_lim).add_const (∫ x : UnitAddTorus (Fin d), θ₀ x * ψ 0 x)
    have hconst_lim : Tendsto (fun n : ℕ ↦
        (∫ p, θFam (κSeq n) p.1 p.2 * w p.1 p.2 ∂μ) +
          κSeq n * (∫ p, θFam (κSeq n) p.1 p.2 * laplacian (ψ p.1) p.2 ∂μ) +
          (∫ x : UnitAddTorus (Fin d), θ₀ x * ψ 0 x)) atTop (nhds 0) := by
      simpa only [h_eq_zero] using tendsto_const_nhds
    have hfinal := tendsto_nhds_unique hsum_lim hconst_lim
    linarith

/-- Extraction of a weak-$L^2((0, T] \times \mathbb{T}^d)$ vanishing-viscosity limit solving the
weak transport equation from a family of weak advection-diffusion solutions satisfying a uniform
spacetime-$L^2$ bound. -/
public theorem exists_weakL2_vanishingViscosity_limit_of_l2_bound {T B : ℝ}
    (hT : 0 < T) (hB : 0 ≤ B) {u : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ}
    (hu : MemLinftySpacetime T u) {θ₀ : UnitAddTorus (Fin d) → ℝ}
    (hθ₀ : Integrable θ₀ volume) {θFam : ℝ → ℝ → UnitAddTorus (Fin d) → ℝ}
    (hwad : ∀ κ > 0, IsWeakAdvectionDiffusionSolution T κ u θ₀ (θFam κ))
    (hl2 : ∀ κ > 0,
      MemLp (Function.uncurry (θFam κ)) 2 ((volume.restrict (Set.Ioc 0 T)).prod volume) ∧
        (∫ p, (θFam κ p.1 p.2) ^ 2 ∂((volume.restrict (Set.Ioc 0 T)).prod volume)) ≤ B) :
    ∃ (κSeq : ℕ → ℝ) (θ : ℝ → UnitAddTorus (Fin d) → ℝ),
      (∀ n : ℕ, 0 < κSeq n) ∧
      StrictAnti κSeq ∧
      Tendsto κSeq atTop (nhds 0) ∧
      MemLp (Function.uncurry θ) 2 ((volume.restrict (Set.Ioc 0 T)).prod volume) ∧
      (∀ w : ℝ → UnitAddTorus (Fin d) → ℝ,
        MemLp (Function.uncurry w) 2 ((volume.restrict (Set.Ioc 0 T)).prod volume) →
        Tendsto (fun n : ℕ ↦
          ∫ p, θFam (κSeq n) p.1 p.2 * w p.1 p.2 ∂((volume.restrict (Set.Ioc 0 T)).prod volume))
          atTop
          (nhds (∫ p, θ p.1 p.2 * w p.1 p.2 ∂((volume.restrict (Set.Ioc 0 T)).prod volume)))) ∧
      IsWeakTransportSolution T u θ₀ θ := by
  let μ : Measure (ℝ × UnitAddTorus (Fin d)) := (volume.restrict (Set.Ioc 0 T)).prod volume
  let κBase : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hκBase_pos : ∀ m : ℕ, 0 < κBase m := fun m ↦ by positivity
  have hκBase_anti : StrictAnti κBase := fun m n hmn ↦
    inv_strictAnti₀ (by positivity) (by gcongr)
  have hκBase_lim : Tendsto κBase atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let xSeq : ℕ → Lp ℝ 2 μ := fun m ↦
    (hl2 (κBase m) (hκBase_pos m)).1.toLp (Function.uncurry (θFam (κBase m)))
  have hxSeq_norm : ∀ m : ℕ, ‖xSeq m‖ ≤ Real.sqrt B := fun m ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg B)).mp ?_
    rw [Real.sq_sqrt hB, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun p : ℝ × UnitAddTorus (Fin d) ↦ inner ℝ (xSeq m p) (xSeq m p)) =ᵐ[μ]
        fun p ↦ (θFam (κBase m) p.1 p.2) ^ 2 := by
      filter_upwards [(hl2 (κBase m) (hκBase_pos m)).1.coeFn_toLp] with p hp
      change xSeq m p * xSeq m p = (θFam (κBase m) p.1 p.2) ^ 2
      rw [hp, Function.uncurry_apply_pair, sq]
    rw [integral_congr_ae hae]
    exact (hl2 (κBase m) (hκBase_pos m)).2
  obtain ⟨σ, θLp, hσ_mono, -, hweak_Lp⟩ :=
    InnerProductSpace.exists_weak_tendsto_subseq_of_norm_le hxSeq_norm
  let κSeq : ℕ → ℝ := fun n ↦ κBase (σ n)
  let θ : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦ θLp (t, x)
  have hκSeq_pos : ∀ n : ℕ, 0 < κSeq n := fun n ↦ hκBase_pos (σ n)
  have hκSeq_anti : StrictAnti κSeq := hκBase_anti.comp_strictMono hσ_mono
  have hκSeq_lim : Tendsto κSeq atTop (nhds 0) := hκBase_lim.comp hσ_mono.tendsto_atTop
  have hθ_memLp : MemLp (Function.uncurry θ) 2 μ := Lp.memLp θLp
  have hweak_L2 : ∀ w : ℝ → UnitAddTorus (Fin d) → ℝ, MemLp (Function.uncurry w) 2 μ →
      Tendsto (fun n : ℕ ↦ ∫ p, θFam (κSeq n) p.1 p.2 * w p.1 p.2 ∂μ) atTop
        (nhds (∫ p, θ p.1 p.2 * w p.1 p.2 ∂μ)) := by
    intro w hw
    let wLp : Lp ℝ 2 μ := hw.toLp (Function.uncurry w)
    have hlim := hweak_Lp wLp
    have h_lhs : ∀ n : ℕ, inner ℝ (xSeq (σ n)) wLp =
        ∫ p, θFam (κSeq n) p.1 p.2 * w p.1 p.2 ∂μ := fun n ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hl2 (κSeq n) (hκSeq_pos n)).1.coeFn_toLp, hw.coeFn_toLp] with p hp1 hp2
      change wLp p * xSeq (σ n) p = θFam (κSeq n) p.1 p.2 * w p.1 p.2
      dsimp only [κSeq] at hp1
      rw [hp1, hp2, Function.uncurry_apply_pair, Function.uncurry_apply_pair, mul_comm]
    have h_rhs : inner ℝ θLp wLp = ∫ p, θ p.1 p.2 * w p.1 p.2 ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hw.coeFn_toLp] with p hp2
      change wLp p * θLp p = θ p.1 p.2 * w p.1 p.2
      rw [hp2, Function.uncurry_apply_pair, mul_comm]
    simpa only [h_lhs, h_rhs] using hlim
  exact ⟨κSeq, θ, hκSeq_pos, hκSeq_anti, hκSeq_lim, hθ_memLp, hweak_L2,
    weakTransport_of_weakL2_vanishingViscosity hT hu hθ₀ hκSeq_pos hκSeq_lim hwad
      (fun κ hκ ↦ (hl2 κ hκ).1) hθ_memLp hweak_L2⟩

/-- Subinterval weak-$L^2$ lower semicontinuity: if `θSeq n ⇀ θ` weakly in
$L^2((0, T] \times \mathbb{T}^d)$ and each `θSeq n` has spacetime-$L^2$ norm squared bounded by
`C` on `[a, b] ⊆ [0, T]`, then the weak limit `θ` satisfies the same bound. -/
public theorem subinterval_l2_le_of_weakL2_tendsto {T a b C : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {θ : ℝ → UnitAddTorus (Fin d) → ℝ} {θSeq : ℕ → ℝ → UnitAddTorus (Fin d) → ℝ}
    (hθ : MemLp (Function.uncurry θ) 2 ((volume.restrict (Set.Ioc 0 T)).prod volume))
    (hseq : ∀ n : ℕ,
      MemLp (Function.uncurry (θSeq n)) 2 ((volume.restrict (Set.Ioc 0 T)).prod volume))
    (hweak : ∀ w : ℝ → UnitAddTorus (Fin d) → ℝ,
      MemLp (Function.uncurry w) 2 ((volume.restrict (Set.Ioc 0 T)).prod volume) →
      Tendsto (fun n : ℕ ↦
        ∫ p, θSeq n p.1 p.2 * w p.1 p.2 ∂((volume.restrict (Set.Ioc 0 T)).prod volume))
        atTop
        (nhds (∫ p, θ p.1 p.2 * w p.1 p.2 ∂((volume.restrict (Set.Ioc 0 T)).prod volume))))
    (hbound : ∀ n : ℕ, (∫ t in a..b, ∫ x : UnitAddTorus (Fin d), (θSeq n t x) ^ 2) ≤ C) :
    (∫ t in a..b, ∫ x : UnitAddTorus (Fin d), (θ t x) ^ 2) ≤ C := by
  let μ : Measure (ℝ × UnitAddTorus (Fin d)) := (volume.restrict (Set.Ioc 0 T)).prod volume
  let μ_ab : Measure (ℝ × UnitAddTorus (Fin d)) := (volume.restrict (Set.Ioc a b)).prod volume
  let S : Set (ℝ × UnitAddTorus (Fin d)) := Set.Ioc a b ×ˢ (Set.univ : Set (UnitAddTorus (Fin d)))
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  have hsub : Set.Ioc a b ⊆ Set.Ioc 0 T := fun t ht ↦ ⟨lt_of_le_of_lt ha ht.1, ht.2.trans hbT⟩
  have hμ_ab_le : μ_ab ≤ μ := Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have hμ_ab_eq : μ_ab = μ.restrict S := by
    rw [← Measure.restrict_prod_eq_prod_univ]
    dsimp [μ_ab, μ]
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
  let w : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦ if t ∈ Set.Ioc a b then θ t x else 0
  have hw_eq : Function.uncurry w = S.indicator (Function.uncurry θ) := by
    ext ⟨t, x⟩
    simp only [Function.uncurry_apply_pair, w, S, Set.indicator_apply, Set.mem_prod,
      Set.mem_univ, and_true]
  have hw_memLp : MemLp (Function.uncurry w) 2 μ := by
    rw [hw_eq]
    exact hθ.indicator hS_meas.nullMeasurableSet
  have hθ_ab : MemLp (Function.uncurry θ) 2 μ_ab := hθ.mono_measure hμ_ab_le
  have hθ_sq_int : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ (θ p.1 p.2) ^ 2) μ_ab :=
    (memLp_two_iff_integrable_sq hθ_ab.aestronglyMeasurable).mp hθ_ab
  have hθ_sq_eq : (∫ t in a..b, ∫ x : UnitAddTorus (Fin d), (θ t x) ^ 2) =
      ∫ p, (θ p.1 p.2) ^ 2 ∂μ_ab :=
    intervalIntegral_integral_eq_integral_prod hab hθ_sq_int
  have hw_self : (∫ p, θ p.1 p.2 * w p.1 p.2 ∂μ) = ∫ p, (θ p.1 p.2) ^ 2 ∂μ_ab := by
    have hind : (fun p : ℝ × UnitAddTorus (Fin d) ↦ θ p.1 p.2 * w p.1 p.2) =
        S.indicator (fun p ↦ (θ p.1 p.2) ^ 2) := by
      ext ⟨t, x⟩
      simp only [w, S, Set.indicator_apply, Set.mem_prod, Set.mem_univ, and_true, sq]
      split_ifs <;> simp
    rw [hind, integral_indicator hS_meas, ← hμ_ab_eq]
  have hle_seq : ∀ n : ℕ, 2 * ∫ p, θSeq n p.1 p.2 * w p.1 p.2 ∂μ ≤
      C + ∫ p, (θ p.1 p.2) ^ 2 ∂μ_ab := fun n ↦ by
    have hn_ab : MemLp (Function.uncurry (θSeq n)) 2 μ_ab := (hseq n).mono_measure hμ_ab_le
    have hn_sq_int : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ (θSeq n p.1 p.2) ^ 2) μ_ab :=
      (memLp_two_iff_integrable_sq hn_ab.aestronglyMeasurable).mp hn_ab
    have hprod_int : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ θSeq n p.1 p.2 * θ p.1 p.2)
        μ_ab := hn_ab.integrable_mul hθ_ab
    have hw_n : (∫ p, θSeq n p.1 p.2 * w p.1 p.2 ∂μ) =
        ∫ p, θSeq n p.1 p.2 * θ p.1 p.2 ∂μ_ab := by
      have hind : (fun p : ℝ × UnitAddTorus (Fin d) ↦ θSeq n p.1 p.2 * w p.1 p.2) =
          S.indicator (fun p ↦ θSeq n p.1 p.2 * θ p.1 p.2) := by
        ext ⟨t, x⟩
        simp only [w, S, Set.indicator_apply, Set.mem_prod, Set.mem_univ, and_true]
        split_ifs <;> simp
      rw [hind, integral_indicator hS_meas, ← hμ_ab_eq]
    have hpt : (∫ p, 2 * (θSeq n p.1 p.2 * θ p.1 p.2) ∂μ_ab) ≤
        ∫ p, ((θSeq n p.1 p.2) ^ 2 + (θ p.1 p.2) ^ 2) ∂μ_ab := by
      refine integral_mono (hprod_int.const_mul 2) (hn_sq_int.add hθ_sq_int) fun p ↦ ?_
      rw [← mul_assoc]
      exact two_mul_le_add_sq (θSeq n p.1 p.2) (θ p.1 p.2)
    rw [integral_const_mul, integral_add hn_sq_int hθ_sq_int, ← hw_n] at hpt
    have h_ab_eq : (∫ t in a..b, ∫ x : UnitAddTorus (Fin d), (θSeq n t x) ^ 2) =
        ∫ p, (θSeq n p.1 p.2) ^ 2 ∂μ_ab :=
      intervalIntegral_integral_eq_integral_prod hab hn_sq_int
    linarith [hbound n, hpt, h_ab_eq]
  have hlim := le_of_tendsto ((hweak w hw_memLp).const_mul 2) (Eventually.of_forall hle_seq)
  rw [hw_self, ← hθ_sq_eq] at hlim
  linarith

end UnitAddTorus
