/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PaperLib.Analysis.PDE.Tolksdorf.FluxChainRule
import PaperLib.Analysis.PDE.Tolksdorf.MirandaTalenti
import PaperLib.Analysis.PDE.Tolksdorf.RegularizedInhomog
import PaperLib.Analysis.Sobolev.Duality.Basic
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Unit-Ball $W^{1,2}$ Flux Estimate for the Inhomogeneous $p$-Laplacian

## Main results

* `PaperLib.NonlinearPotentialPDE.pLaplace_unitBall_flux_w12`: normalized unit-ball $W^{1,2}$
  flux estimate for weak solutions of $-\Delta_p u = f$ ($p \ge 2$).

## References

* P. Tolksdorf, J. Differential Equations 51 (1984), no. 1, 126--150, Proposition 1.
* A. Cianchi and V. G. Maz'ya, Arch. Ration. Mech. Anal. 229 (2018), no. 2, 569--599, Theorem 1.1.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open PaperLib.Analysis.PDE TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix Topology

namespace PaperLib.NonlinearPotentialPDE

section UnitBallFlux

private lemma memLp_pLaplaceVec_unitBall {N : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hgrad_u : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1), ‖W1p.gradient u x‖ ≤
      1) :
    MemLp (fun x ↦ pLaplaceVec p (W1p.gradient u x)) 2
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) :=
    isFiniteMeasure_restrict.2 isBounded_ball.measure_lt_top.ne
  refine (memLp_const (1 : ℝ)).mono ((continuous_pLaplaceVec hp).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable (W1p.gradient u))) (hgrad_u.mono fun _ hx ↦ by
      rw [norm_pLaplaceVec hp, Real.norm_of_nonneg zero_le_one]
      exact Real.rpow_le_one (norm_nonneg _) hx (sub_nonneg.mpr hp.le))

private lemma memLp_bounded_unitBall {N : ℕ} {M_f : ℝ} (hMf : 0 ≤ M_f)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)))
    (hf_bdd : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1), |f x| ≤ M_f) :
    MemLp f 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) :=
    isFiniteMeasure_restrict.2 isBounded_ball.measure_lt_top.ne
  exact (memLp_const M_f).mono hf_meas (hf_bdd.mono fun _ hx ↦ by
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg hMf])

private lemma norm_radialWeight_flux_le (w : RadialEllipticWeight)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ξ : E) : ‖w.flux ξ‖ ≤ w.cHi * ‖ξ‖ := by
  rw [RadialEllipticWeight.norm_flux]
  exact mul_le_mul_of_nonneg_right (w.hμ_bounds (‖ξ‖ ^ 2) (sq_nonneg _)).2 (norm_nonneg _)

private lemma memLp_flux_weight_ball {N : ℕ} (w : RadialEllipticWeight) (hw : 0 ≤ w.cHi)
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : MemLp g 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1))) :
    MemLp (fun x ↦ w.flux (g x)) 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) :=
  (hg.norm.const_mul w.cHi).mono
    (w.contDiff_flux.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg hw (norm_nonneg _))]; exact norm_radialWeight_flux_le w _)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma w1p_inner_sub_eq {N : ℕ} {U : Opens (EuclideanSpace ℝ (Fin N))}
    (J : Lp (EuclideanSpace ℝ (Fin N)) 2 (volume.restrict (U : Set _)))
    (f : Lp ℝ 2 (volume.restrict (U : Set _)))
    {Jfn : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {ffn : EuclideanSpace ℝ (Fin N) → ℝ}
    (hJ : (J : _ → _) =ᵐ[volume.restrict (U : Set _)] Jfn)
    (hf : (f : _ → _) =ᵐ[volume.restrict (U : Set _)] ffn) (v : W1p volume U 2) :
    ⟪J, W1p.gradient v⟫_ℝ - ⟪f, W1p.value v⟫_ℝ =
      (∫ x in (U : Set _), ⟪Jfn x, W1p.gradient v x⟫_ℝ) -
        ∫ x in (U : Set _), ffn x * W1p.value v x := by
  have h1 : ⟪J, W1p.gradient v⟫_ℝ = ∫ x in (U : Set _), ⟪Jfn x, W1p.gradient v x⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (hJ.mono fun x hx ↦ by dsimp only; rw [hx, real_inner_comm])
  have h2 : ⟪f, W1p.value v⟫_ℝ = ∫ x in (U : Set _), ffn x * W1p.value v x := by
    rw [L2.inner_def]
    exact integral_congr_ae (hf.mono fun x hx ↦ by dsimp only; rw [hx]; exact mul_comm _ _)
  rw [h1, h2]

private lemma pLaplace_weakEq_bounded_mem_w1p0_two {N : ℕ} {p M_f : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)))
    (hf_bdd : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1), |f x| ≤ M_f)
    (hMf : 0 ≤ M_f)
    {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hgrad_u : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1), ‖W1p.gradient u x‖ ≤
      1)
    (hpde : ∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩, ℝ),
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, f x * φ x) :
    ∀ φ : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ 2,
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪pLaplaceVec p (W1p.gradient u x),
        W1p.gradient (φ : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ 2) x⟫_ℝ =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, f x *
        W1p.value (φ : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ 2) x := by
  let B1 : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 1, isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (B1 : Set (EuclideanSpace ℝ (Fin N)))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin N))) (r := 1)).measure_lt_top⟩
  let J : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ pLaplaceVec p (W1p.gradient u x)
  have hJ_mem : MemLp J 2 (volume.restrict (B1 : Set _)) := memLp_pLaplaceVec_unitBall hp hgrad_u
  have hf_mem : MemLp f 2 (volume.restrict (B1 : Set _)) :=
    memLp_bounded_unitBall hMf hf_meas hf_bdd
  let L : W1p volume B1 2 →L[ℝ] ℝ :=
    (innerSL ℝ (hJ_mem.toLp J)).comp W1p.gradientL - (innerSL ℝ (hf_mem.toLp f)).comp W1p.valueL
  have eval_L : ∀ v : W1p volume B1 2, L v =
      (∫ x in (B1 : Set _), ⟪J x, W1p.gradient v x⟫_ℝ) -
        ∫ x in (B1 : Set _), f x * W1p.value v x := fun v ↦ by
    simp only [L, sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      W1p.gradientL_apply, W1p.valueL_apply]
    exact w1p_inner_sub_eq (hJ_mem.toLp J) (hf_mem.toLp f) hJ_mem.coeFn_toLp hf_mem.coeFn_toLp v
  have htest : ∀ φ : 𝓓(B1, ℝ), L (W1p.ofTestFunctionₗ volume B1 2 φ) = 0 := fun φ ↦ by
    have h1 : ∫ x in (B1 : Set _), ⟪J x, gradientTestFunctionLp 2 φ x⟫_ℝ =
        ∫ x in (B1 : Set _), ⟪J x, ∇ (⇑φ) x⟫_ℝ :=
      integral_congr_ae ((gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).mono
        fun x hx ↦ by dsimp only; rw [hx])
    have h2 : ∫ x in (B1 : Set _), f x * W1p.value (W1p.ofTestFunctionₗ volume B1 2 φ) x =
        ∫ x in (B1 : Set _), f x * φ x :=
      integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).mono
        fun x hx ↦ by dsimp only; rw [hx])
    rw [eval_L, W1p.gradient_ofTestFunctionₗ, h1, h2]
    change (∫ x in ball 0 1, ⟪J x, ∇ (⇑φ) x⟫_ℝ) - ∫ x in ball 0 1, f x * φ x = 0
    rw [hpde φ, sub_self]
  intro φ
  have hmem := w1p0Submodule_subset_of_isClosed (isClosed_singleton.preimage L.continuous) htest φ.2
  rw [Set.mem_preimage, Set.mem_singleton_iff, eval_L] at hmem; exact sub_eq_zero.mp hmem

private lemma integral_norm_sq_toLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : α → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by
    dsimp only; rw [hx, real_inner_self_eq_norm_sq])

private lemma integral_sq_coord_le_norm_sq {N : ℕ} {s t : Set (EuclideanSpace ℝ (Fin N))}
    (hst : s ⊆ t) {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : MemLp f 2 (volume.restrict t)) (i : Fin N) :
    ∫ x in s, (f x i) ^ 2 ≤ ∫ x in t, ‖f x‖ ^ 2 := by
  have hfs := hf.mono_measure (Measure.restrict_mono hst le_rfl)
  exact (integral_mono (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).comp_memLp'
    hfs).norm.integrable_sq.congr (.of_forall fun _ ↦ by simp)) hfs.norm.integrable_sq fun x ↦ by
      have := PiLp.norm_apply_le (f x) i; rw [Real.norm_eq_abs] at this
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2).trans
    (setIntegral_mono_set hf.norm.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
      hst.eventuallySubset)

private lemma integrable_inner_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
    (hf.coeFn_toLp.and hg.coeFn_toLp |>.mono fun _ ⟨h1, h2⟩ ↦ by
      dsimp only; rw [h1, h2, real_inner_comm])

private lemma tendsto_flux_regularized_L2 {N : ℕ} {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {f : EuclideanSpace ℝ (Fin N) → ℝ}
    [IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1))]
    {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hgrad_u : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1), ‖W1p.gradient u x‖ ≤
      1)
    (hpde_two : ∀ φ : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ 2,
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪pLaplaceVec p (W1p.gradient u x),
        W1p.gradient (φ : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ 2) x⟫_ℝ =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        f x * W1p.value (φ : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ 2) x)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hε1 : ∀ k, ε k ≤ 1) (hε_lim : Tendsto ε atTop (𝓝 0))
    {uk : ℕ → W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ 2}
    (huk_sub : ∀ k, uk k - W1p.ofExponentLE (by simpa using ENNReal.ofReal_le_ofReal hp :
        (2 : ℝ≥0∞) ≤ ENNReal.ofReal p) u ∈
      w1p0Submodule volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ 2)
    (huk_weq : ∀ k (φ : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ 2),
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ⟪(smoothTruncatedSuperquadWeight hp (hε k) two_pos).flux (W1p.gradient (uk k) x),
          W1p.gradient (φ : W1p volume
            ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ 2) x⟫_ℝ =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        f x * W1p.value (φ : W1p volume
          ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ 2) x)
    {M_grad : ℝ} (hM_grad : ∀ k, ‖W1p.gradient (uk k)‖ ≤ M_grad) :
    Tendsto (fun k ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      ‖(smoothTruncatedSuperquadWeight hp (hε k) two_pos).flux (W1p.gradient (uk k) x) -
        pLaplaceVec p (W1p.gradient u x)‖ ^ 2) atTop (𝓝 0) := by
  let B1 : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 1, isOpen_ball⟩
  let u₂ : W1p volume B1 2 := W1p.ofExponentLE (by simpa using ENNReal.ofReal_le_ofReal hp) u
  have hu₂_grad : ∀ x, W1p.gradient u₂ x = W1p.gradient u x := fun x ↦ by
    rw [W1p.coeFn_gradient_ofExponentLE]
  let wk : ℕ → RadialEllipticWeight := fun k ↦ smoothTruncatedSuperquadWeight hp (hε k) two_pos
  let J : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ pLaplaceVec p (W1p.gradient u x)
  let Vk : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun k x ↦ (wk k).flux (W1p.gradient (uk k) x)
  let W : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun k x ↦ (wk k).flux (W1p.gradient u x)
  have hp1 : 1 < p := by linarith
  have hJ_mem := memLp_pLaplaceVec_unitBall hp1 hgrad_u
  have hcHi_nn : ∀ k, 0 ≤ (wk k).cHi := fun k ↦ by
    dsimp only [wk]; simp only [smoothTruncatedSuperquadWeight_cHi]; positivity
  have hcHi_le : ∀ k, (wk k).cHi ≤ (5 : ℝ) ^ ((p - 2) / 2) := fun k ↦ by
    dsimp only [wk]; rw [smoothTruncatedSuperquadWeight_cHi]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [hε k, hε1 k]) (by linarith)
  have hVk_mem : ∀ k, MemLp (Vk k) 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) :=
    fun k ↦ memLp_flux_weight_ball (wk k) (hcHi_nn k) (Lp.memLp (W1p.gradient (uk k)))
  have hW_mem : ∀ k, MemLp (W k) 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) :=
    fun k ↦ (memLp_flux_weight_ball (wk k) (hcHi_nn k) (Lp.memLp (W1p.gradient u₂))).ae_eq
      (.of_forall fun x ↦ by simp [W, hu₂_grad])
  have hW_tend : Tendsto (fun k ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖W k x - J x‖ ^ 2)
      atTop (𝓝 0) := by
    rw [← show ∫ _ in ball (0 : EuclideanSpace ℝ (Fin N)) 1, (0 : ℝ) = 0 from integral_zero _ _]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (5 ^ ((p - 2) / 2) + 1) ^ 2)
      (fun k ↦ ((hW_mem k).sub hJ_mem).aestronglyMeasurable.norm.pow 2)
      (integrable_const ((5 ^ ((p - 2) / 2) + 1) ^ 2)) (fun k ↦ ?_) ?_
    · filter_upwards [hgrad_u] with x hx
      have hW2 : ‖W k x‖ ≤ (5 : ℝ) ^ ((p - 2) / 2) := (norm_radialWeight_flux_le (wk k) _).trans
        ((mul_le_mul_of_nonneg_right (hcHi_le k) (norm_nonneg _)).trans
          (mul_le_of_le_one_right (by positivity) hx))
      have hJ1 : ‖J x‖ ≤ 1 := by
        rw [show ‖J x‖ = ‖W1p.gradient u x‖ ^ (p - 1) from norm_pLaplaceVec hp1 _]
        exact Real.rpow_le_one (norm_nonneg _) hx (sub_nonneg.mpr hp1.le)
      have h5 : (0 : ℝ) ≤ 5 ^ ((p - 2) / 2) := by positivity
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [norm_nonneg (W k x - J x)])
        ((norm_sub_le _ _).trans (add_le_add hW2 hJ1))
    · filter_upwards [hgrad_u] with x hx
      have hsq_le : ‖W1p.gradient u x‖ ^ 2 ≤ 2 :=
        ((sq_le_one_iff₀ (norm_nonneg _)).mpr hx).trans (by norm_num)
      have hW_eq : ∀ k, W k x = (ε k ^ 2 + ‖W1p.gradient u x‖ ^ 2) ^ ((p - 2) / 2) •
          W1p.gradient u x := fun k ↦ by dsimp only [W, wk]; rw [RadialEllipticWeight.flux_def,
            smoothTruncatedSuperquadWeight_μ_eq_of_le hp (hε k) two_pos hsq_le]
      have hlim_x : Tendsto (fun k ↦ W k x) atTop (𝓝 (J x)) := by
        by_cases h0x : W1p.gradient u x = 0
        · simp [hW_eq, J, h0x]
        · have hpos : 0 < ‖W1p.gradient u x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0x)
          have hpow := ((by simpa using (hε_lim.pow 2).add tendsto_const_nhds :
            Tendsto (fun k ↦ ε k ^ 2 + ‖W1p.gradient u x‖ ^ 2) atTop
              (𝓝 (‖W1p.gradient u x‖ ^ 2)))).rpow_const (p := (p - 2) / 2) (Or.inl hpos.ne')
          rw [show (‖W1p.gradient u x‖ ^ 2) ^ ((p - 2) / 2) = ‖W1p.gradient u x‖ ^ (p - 2) by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring] at hpow
          have hJ_eq : J x = ‖W1p.gradient u x‖ ^ (p - 2) • W1p.gradient u x := by
            dsimp only [J]; rw [pLaplaceVec_def]
          rw [hJ_eq]
          exact (hpow.smul (tendsto_const_nhds (x := W1p.gradient u x))).congr
            fun k ↦ (hW_eq k).symm
      simpa using (((hlim_x.sub (tendsto_const_nhds (x := J x))).norm).pow 2)
  have hdiff_grad_mem : ∀ k, MemLp (fun x ↦ W1p.gradient (uk k) x - W1p.gradient u x) 2
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) := fun k ↦
    ((Lp.memLp (W1p.gradient (uk k))).sub (Lp.memLp (W1p.gradient u₂))).ae_eq
      (.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; rw [hu₂_grad])
  have hcs_rhs : ∀ k, |∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ⟪J x - W k x, W1p.gradient (uk k) x - W1p.gradient u x⟫_ℝ| ≤
      Real.sqrt (∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖W k x - J x‖ ^ 2) *
        (M_grad + ‖W1p.gradient u₂‖) := fun k ↦ by
    let A := (hJ_mem.sub (hW_mem k)).toLp _; let B := (hdiff_grad_mem k).toLp _
    have heq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          ⟪J x - W k x, W1p.gradient (uk k) x - W1p.gradient u x⟫_ℝ = ⟪A, B⟫_ℝ := by
      rw [L2.inner_def]; exact integral_congr_ae ((hJ_mem.sub (hW_mem k)).coeFn_toLp.and
        (hdiff_grad_mem k).coeFn_toLp |>.mono fun x ⟨hx1, hx2⟩ ↦ by
          dsimp only; rw [hx1, hx2, Pi.sub_apply, real_inner_comm])
    have hA_sq : ‖A‖ ^ 2 = ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖W k x - J x‖ ^ 2 := by
      rw [integral_norm_sq_toLp (hJ_mem.sub (hW_mem k))]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [Pi.sub_apply, norm_sub_rev])
    have hB_le : ‖B‖ ≤ M_grad + ‖W1p.gradient u₂‖ := by
      have heqB : B = W1p.gradient (uk k) - W1p.gradient u₂ := by
        ext1; exact (hdiff_grad_mem k).coeFn_toLp.and (Lp.coeFn_sub (W1p.gradient (uk k))
          (W1p.gradient u₂)) |>.mono fun x ⟨hx1, hx2⟩ ↦ by rw [hx1, hx2, Pi.sub_apply, hu₂_grad]
      rw [heqB]; exact (norm_sub_le _ _).trans (by linarith [hM_grad k])
    rw [heq]; refine (abs_real_inner_le_norm A B).trans ?_
    rw [← Real.sqrt_sq (norm_nonneg A), hA_sq]
    exact mul_le_mul_of_nonneg_left hB_le (Real.sqrt_nonneg _)
  have hmono_lim : Tendsto (fun k ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      ‖Vk k x - W k x‖ ^ 2) atTop (𝓝 0) := by
    let C : ℝ := (p - 1) * 5 ^ ((p - 2) / 2)
    have hC_nn : 0 ≤ C := mul_nonneg (by linarith) (by positivity)
    have hs : Tendsto (fun k ↦ Real.sqrt (∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ‖W k x - J x‖ ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hW_tend
    refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using (hs.mul (tendsto_const_nhds (x := M_grad + ‖W1p.gradient u₂‖))).const_mul C)
    let φk : W1p0 volume B1 2 := ⟨uk k - u₂, huk_sub k⟩
    have hgrad_φk : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1),
        W1p.gradient (φk : W1p volume B1 2) x = W1p.gradient (uk k) x - W1p.gradient u x := by
      change ∀ᵐ x ∂volume.restrict (ball 0 1), W1p.gradient (uk k - u₂) x = _
      rw [W1p.gradient_sub]; exact (Lp.coeFn_sub (W1p.gradient (uk k)) (W1p.gradient u₂)).mono
        fun x hx ↦ by rw [hx, Pi.sub_apply, hu₂_grad]
    have hweq_diff : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          ⟪Vk k x - W k x, W1p.gradient (uk k) x - W1p.gradient u x⟫_ℝ =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          ⟪J x - W k x, W1p.gradient (uk k) x - W1p.gradient u x⟫_ℝ := by
      have h1' : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            ⟪Vk k x, W1p.gradient (uk k) x - W1p.gradient u x⟫_ℝ =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            f x * W1p.value (φk : W1p volume B1 2) x := by
        rw [← huk_weq k φk]
        exact integral_congr_ae (hgrad_φk.mono fun x hx ↦ by dsimp only; rw [hx])
      have h2' : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            ⟪J x, W1p.gradient (uk k) x - W1p.gradient u x⟫_ℝ =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            f x * W1p.value (φk : W1p volume B1 2) x := by
        rw [← hpde_two φk]
        exact integral_congr_ae (hgrad_φk.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [show (fun x ↦ ⟪Vk k x - W k x, W1p.gradient (uk k) x - W1p.gradient u x⟫_ℝ) =
          fun x ↦ ⟪Vk k x, W1p.gradient (uk k) x - W1p.gradient u x⟫_ℝ -
            ⟪W k x, W1p.gradient (uk k) x - W1p.gradient u x⟫_ℝ from funext fun x ↦
              inner_sub_left _ _ _,
        integral_sub (integrable_inner_memLp (hVk_mem k) (hdiff_grad_mem k))
          (integrable_inner_memLp (hW_mem k) (hdiff_grad_mem k)), h1', ← h2',
        ← integral_sub (integrable_inner_memLp hJ_mem (hdiff_grad_mem k))
          (integrable_inner_memLp (hW_mem k) (hdiff_grad_mem k))]
      exact integral_congr_ae (.of_forall fun x ↦ (inner_sub_left _ _ _).symm)
    have hint_pt : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖Vk k x - W k x‖ ^ 2 ≤
        C * ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          ⟪Vk k x - W k x, W1p.gradient (uk k) x - W1p.gradient u x⟫_ℝ := by
      rw [← integral_const_mul]
      refine integral_mono (((hVk_mem k).sub (hW_mem k)).norm.integrable_sq)
        ((integrable_inner_memLp ((hVk_mem k).sub (hW_mem k)) (hdiff_grad_mem k)).const_mul C)
        fun x ↦ ?_
      have h1 := flux_sub_sq_le_inner_flux_sub hp (wk k) rfl rfl
        (W1p.gradient (uk k) x) (W1p.gradient u x)
      have hnn : 0 ≤ ⟪Vk k x - W k x, W1p.gradient (uk k) x - W1p.gradient u x⟫_ℝ :=
        le_trans (mul_nonneg (mul_nonneg (wk k).one_sub_θ_lo_pos.le (wk k).hc_lo.le) (sq_nonneg _))
          ((wk k).inner_flux_sub_ge (W1p.gradient (uk k) x) (W1p.gradient u x))
      have hC_ge : (p - 1) * (wk k).cHi ≤ C :=
        mul_le_mul_of_nonneg_left (hcHi_le k) (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_right hC_ge hnn)
    exact (hweq_diff ▸ hint_pt).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hcs_rhs k)) hC_nn)
  refine squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (by simpa using (hmono_lim.const_mul 2).add (hW_tend.const_mul 2))
  have hi1 : Integrable (fun x ↦ 2 * ‖Vk k x - W k x‖ ^ 2) (volume.restrict (ball 0 1)) :=
    (((hVk_mem k).sub (hW_mem k)).norm.integrable_sq).const_mul 2
  have hi2 : Integrable (fun x ↦ 2 * ‖W k x - J x‖ ^ 2) (volume.restrict (ball 0 1)) :=
    (((hW_mem k).sub hJ_mem).norm.integrable_sq).const_mul 2
  calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖Vk k x - J x‖ ^ 2
      ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, (2 * ‖Vk k x - W k x‖ ^ 2 +
          2 * ‖W k x - J x‖ ^ 2) := by
        refine integral_mono (((hVk_mem k).sub hJ_mem).norm.integrable_sq) (hi1.add hi2) fun x ↦ ?_
        have htri : ‖Vk k x - J x‖ ≤ ‖Vk k x - W k x‖ + ‖W k x - J x‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (Vk k x - W k x) (W k x - J x)
        have hsq := sq_le_sq' (by linarith [norm_nonneg (Vk k x - J x)]) htri
        nlinarith [sq_nonneg (‖Vk k x - W k x‖ - ‖W k x - J x‖)]
    _ = 2 * (∫ x in ball 0 1, ‖Vk k x - W k x‖ ^ 2) + 2 * ∫ x in ball 0 1, ‖W k x - J x‖ ^ 2 := by
        rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]

private lemma flux_matrix_frobenius_pointwise {N : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (w_wt : RadialEllipticWeight) (hθLo : w_wt.θLo = 0) (hθHi : w_wt.θHi = p - 2)
    (ξ : EuclideanSpace ℝ (Fin N)) (H_val : Fin N → EuclideanSpace ℝ (Fin N))
    (H_sym : ∀ i j : Fin N, H_val j i = H_val i j)
    (W_grad : Fin N → Fin N → ℝ)
    (hW : ∀ i l : Fin N, W_grad i l =
      ∑ j : Fin N, fderiv ℝ w_wt.flux ξ (EuclideanSpace.single j 1) i * H_val j l) :
    ∑ i : Fin N, ∑ j : Fin N, (W_grad j i) ^ 2 ≤
      (p - 1) * ∑ i : Fin N, ∑ j : Fin N, W_grad j i * W_grad i j := by
  have hder := w_wt.hμ_deriv (‖ξ‖ ^ 2) (sq_nonneg _)
  rw [hθLo, hθHi] at hder
  let b : ℝ := 2 * deriv w_wt.μ (‖ξ‖ ^ 2)
  let M : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ w_wt.μ (‖ξ‖ ^ 2) * (if i = j then 1 else 0) + b * ξ i * ξ j
  let H : Matrix (Fin N) (Fin N) ℝ := fun m l ↦ H_val m l
  have hMH_eq : ∀ i l : Fin N, W_grad i l = (M * H) i l := fun i l ↦ by
    rw [hW i l, Matrix.mul_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfd : fderiv ℝ w_wt.flux ξ (EuclideanSpace.single m 1) i = M i m := by
      rw [(w_wt.hasFDerivAt_flux ξ).fderiv, RadialEllipticWeight.fluxDeriv_apply]
      simp only [M, Matrix.of_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
      rw [show (EuclideanSpace.single m (1 : ℝ)) i = (if i = m then 1 else 0) by simp]
      dsimp only [b]; ring
    rw [hfd]
  have hfrob := symmetric_radialDiffMatrix_frobenius_le (b := b) (H := H) hp
    (w_wt.μ_nonneg (sq_nonneg _)) (by dsimp only [b]; linarith [hder.1])
    (by dsimp only [b]; linarith [hder.2]) (Matrix.IsSymm.ext fun i j ↦ H_sym i j)
  rw [Finset.sum_comm]
  refine ((Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [hMH_eq i j]).trans_le hfrob).trans_eq ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ W_grad j i * W_grad i j)]
  exact congrArg ((p - 1) * ·) (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [hMH_eq i j, hMH_eq j i])

private lemma regularized_flux_energy_bound {N : ℕ} {p ε C_MT : ℝ} (hp : 2 ≤ p)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)))
    {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ 2}
    (hweq : ∀ φ : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ 2,
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        ⟪(smoothTruncatedSuperquadWeight hp hε two_pos).flux (W1p.gradient u x), W1p.gradient
          (φ : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ 2) x⟫_ℝ =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, f x * W1p.value
        (φ : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ 2) x)
    (hMT : ∀ {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
      {w : Fin N → W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), isOpen_ball⟩ 2},
      (∀ j : Fin N, W1p.value (w j) =ᵐ[volume.restrict (ball 0 (3 / 4))] fun x ↦ V x j) →
      ∀ {f : EuclideanSpace ℝ (Fin N) → ℝ}, MemLp f 2 (volume.restrict (ball 0 (3 / 4))) →
        (∀ φ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), isOpen_ball⟩, ℝ),
          ∫ x in ball 0 (3 / 4), ⟪V x, ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
          ∫ x in ball 0 (3 / 4), f x * φ x) →
        (∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4)),
          ∑ i : Fin N, ∑ j : Fin N, (W1p.gradient (w j) x i) ^ 2 ≤
            (p - 1) * ∑ i : Fin N, ∑ j : Fin N, W1p.gradient (w j) x i * W1p.gradient (w i) x j) →
        ∑ j : Fin N, ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2),
          ‖W1p.gradient (w j) x‖ ^ 2 ≤
        C_MT * ((∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), ‖V x‖ ^ 2) +
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), f x ^ 2)) :
    let V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun x ↦ (smoothTruncatedSuperquadWeight hp hε two_pos).flux (W1p.gradient u x)
    ∃ w : Fin N → W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), isOpen_ball⟩ 2,
      (∀ i : Fin N, W1p.value (w i) =ᵐ[volume.restrict (ball 0 (3 / 4))] fun x ↦ V x i) ∧
      ∑ i : Fin N, ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), ‖W1p.gradient (w i) x‖ ^ 2 ≤
        C_MT * ((∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), ‖V x‖ ^ 2) +
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), f x ^ 2) := by
  intro V; set w_wt := smoothTruncatedSuperquadWeight hp hε two_pos
  let B1 : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 1, isOpen_ball⟩
  let B34 : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 (3 / 4), isOpen_ball⟩
  have h34_sub : (B34 : Set (EuclideanSpace ℝ (Fin N))) ⊆ (B1 : Set _) :=
    ball_subset_ball (by norm_num)
  have hV_cl : closure (B34 : Set (EuclideanSpace ℝ (Fin N))) ⊆ closedBall 0 (3 / 4) :=
    closure_ball_subset_closedBall
  have hVc : IsCompact (closure (B34 : Set (EuclideanSpace ℝ (Fin N)))) :=
    (isCompact_closedBall 0 (3 / 4)).of_isClosed_subset isClosed_closure hV_cl
  have hVΩ : closure (B34 : Set (EuclideanSpace ℝ (Fin N))) ⊆ (B1 : Set _) :=
    hV_cl.trans (closedBall_subset_ball (by norm_num))
  obtain ⟨d, hd_val, hd_symm⟩ := inhomog_nirenberg_w22 w_wt hf hweq hVc hVΩ
  let L : ℝ := (p - 1) * 5 ^ ((p - 2) / 2)
  have hL : 0 ≤ L := mul_nonneg (by linarith) (by positivity)
  have hDF : ∀ ξ : EuclideanSpace ℝ (Fin N), ‖fderiv ℝ w_wt.flux ξ‖ ≤ L := fun ξ ↦ by
    rw [(w_wt.hasFDerivAt_flux ξ).fderiv]; refine (w_wt.opNorm_fluxDeriv_le ξ).trans ?_
    have hc : w_wt.cHi ≤ 5 ^ ((p - 2) / 2) := by
      dsimp only [w_wt]; rw [smoothTruncatedSuperquadWeight_cHi]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
    have hθ : w_wt.θHi = p - 2 := rfl
    calc (1 + w_wt.θHi) * w_wt.μ (‖ξ‖ ^ 2)
        ≤ (1 + w_wt.θHi) * w_wt.cHi := mul_le_mul_of_nonneg_left (w_wt.hμ_bounds (‖ξ‖ ^ 2)
          (sq_nonneg _)).2 (by rw [hθ]; linarith)
      _ ≤ L := by rw [hθ]; dsimp only [L]; nlinarith
  obtain ⟨w, hw_val, hw_grad⟩ := flux_chain_rule_w12 isBounded_ball.measure_lt_top.ne (d := d)
    (w_wt.contDiff_flux.of_le (by simp)) hL hDF
  have hd_val_all : ∀ᵐ x ∂volume.restrict (ball 0 (3 / 4)),
      ∀ j : Fin N, W1p.value (d j) x = W1p.gradient u x j := ae_all_iff.mpr hd_val
  have hw_val_V : ∀ i : Fin N, W1p.value (w i) =ᵐ[volume.restrict (ball 0 (3 / 4))] fun x ↦ V x i :=
    fun i ↦ (hw_val i).mp (hd_val_all.mono fun x hxd hxi ↦ by
      dsimp only at hxi ⊢; rw [hxi, show (WithLp.toLp 2 fun m ↦ W1p.value (d m) x) =
        W1p.gradient u x from by ext m; exact hxd m])
  have hdiv : ∀ φ : 𝓓(B34, ℝ), ∫ x in ball 0 (3 / 4), ⟪V x, ∇ (φ : EuclideanSpace ℝ (Fin N) →
      ℝ) x⟫_ℝ = ∫ x in ball 0 (3 / 4), f x * φ x := fun φ ↦ by
    let φ₁ : 𝓓(B1, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans h34_sub⟩
    let ψ₁ : W1p0 volume B1 2 :=
      ⟨W1p.ofTestFunctionₗ volume B1 2 φ₁, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ₁⟩
    have hgrad_ae : W1p.gradient (ψ₁ : W1p volume B1 2) =ᵐ[volume.restrict (ball 0 1)]
        ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) := by
      dsimp only [ψ₁]; rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae 2 φ₁
    have h0L : ∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4),
        ⟪V x, ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ = 0 := fun x hx ↦ by
      rw [gradient, image_eq_zero_of_notMem_tsupport fun h ↦
        hx (φ.tsupport_subset (tsupport_fderiv_subset ℝ h)), map_zero, inner_zero_right]
    have h0R : ∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), f x * φ x = 0 := fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), mul_zero]
    calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), ⟪V x, ∇ (⇑φ) x⟫_ℝ
        = ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, ⟪V x, ∇ (⇑φ) x⟫_ℝ := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0L,
            ← setIntegral_eq_integral_of_forall_compl_eq_zero
              (s := ball (0 : EuclideanSpace ℝ (Fin N)) 1) fun x hx ↦ h0L x fun h ↦ hx (h34_sub h)]
      _ = ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            ⟪V x, W1p.gradient (ψ₁ : W1p volume B1 2) x⟫_ℝ :=
          integral_congr_ae (hgrad_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      _ = ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            f x * W1p.value (ψ₁ : W1p volume B1 2) x := by dsimp only [V]; exact hweq ψ₁
      _ = ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, f x * φ x :=
          integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ₁).mono
            fun x hx ↦ by dsimp only; rw [hx]; rfl)
      _ = ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), f x * φ x := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero
            (s := ball (0 : EuclideanSpace ℝ (Fin N)) 1) fun x hx ↦ h0R x fun h ↦ hx (h34_sub h),
            ← setIntegral_eq_integral_of_forall_compl_eq_zero h0R]
  have hstruct : ∀ᵐ x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4)),
      ∑ i : Fin N, ∑ j : Fin N, (W1p.gradient (w j) x i) ^ 2 ≤
        (p - 1) * ∑ i : Fin N, ∑ j : Fin N, W1p.gradient (w j) x i * W1p.gradient (w i) x j := by
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hw_grad i),
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hd_symm i), hd_val_all] with x hxg hxs hxd
    have hdx_eq : (WithLp.toLp 2 fun r ↦ W1p.value (d r) x) = W1p.gradient u x := by
      ext r; exact hxd r
    exact flux_matrix_frobenius_pointwise hp w_wt rfl rfl (W1p.gradient u x)
      (fun j ↦ W1p.gradient (d j) x) (fun i j ↦ hxs i j) (fun i l ↦ W1p.gradient (w i) x l)
      fun i l ↦ by rw [hxg i l, hdx_eq]
  exact ⟨w, hw_val_V, @hMT V w hw_val_V f (hf.mono_measure (Measure.restrict_mono h34_sub le_rfl))
    hdiv hstruct⟩

private lemma exists_simultaneous_weak_subseq_w1p {N : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin N))} {seq : ℕ → Fin N → W1p volume U 2}
    {R : ℝ} (hbd : ∀ i k, ‖seq k i‖ ≤ R) (m : ℕ) (hm : m ≤ N) :
    ∃ (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ i : Fin N, i.val < m → ∃ w_i : W1p volume U 2,
      ∀ ℓ : StrongDual ℝ (W1p volume U 2),
        Tendsto (fun r ↦ ℓ (seq (ψ r) i)) atTop (𝓝 (ℓ w_i)) := by
  induction m with
  | zero => exact ⟨id, strictMono_id, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨ψ₀, hψ₀_mono, hψ₀_lim⟩ := ih (Nat.le_of_succ_le hm)
    let i₀ : Fin N := ⟨m, hm⟩
    obtain ⟨w_i₀, φ, hφ_mono, hφ_lim⟩ := W1p.exists_subseq_tendsto_toWeakSpace
      (u := fun r ↦ seq (ψ₀ r) i₀) (by norm_num : (1 : ℝ≥0∞) < 2) (by simp)
      (isBounded_iff_forall_norm_le.mpr ⟨R, by rintro _ ⟨r, rfl⟩; exact hbd i₀ (ψ₀ r)⟩)
    refine ⟨fun r ↦ ψ₀ (φ r), hψ₀_mono.comp hφ_mono, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · obtain ⟨w_i, hw_i⟩ := hψ₀_lim i hlt
      exact ⟨w_i, fun ℓ ↦ (hw_i ℓ).comp hφ_mono.tendsto_atTop⟩
    · have hi_eq : i = i₀ := Fin.ext heq; rw [hi_eq]
      exact ⟨w_i₀, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hφ_lim⟩

private lemma unitBall_flux_weak_limit {N : ℕ}
    {J : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hJ_mem : MemLp J 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)))
    {Vk : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hVk_mem : ∀ k, MemLp (Vk k) 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)))
    (hflux_L2 : Tendsto (fun k ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖Vk k x - J x‖ ^ 2)
      atTop (𝓝 0))
    {wk12 : ℕ → Fin N → W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), isOpen_ball⟩ 2}
    (hwk12_val : ∀ k i, W1p.value (wk12 k i) =ᵐ[volume.restrict (ball 0 (1 / 2))] fun x ↦ Vk k x i)
    {B : ℕ → ℝ} {B_lim : ℝ} (hB_lim : Tendsto B atTop (𝓝 B_lim))
    (hwk12_ener : ∀ k, ∑ i : Fin N, ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2),
      ‖W1p.gradient (wk12 k i) x‖ ^ 2 ≤ B k)
    {R : ℝ} (hwk12_bd : ∀ i k, ‖wk12 k i‖ ≤ R) :
    ∃ w : Fin N → W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), isOpen_ball⟩ 2,
      (∀ i : Fin N, W1p.value (w i) =ᵐ[volume.restrict (ball 0 (1 / 2))] fun x ↦ J x i) ∧
      ∑ i : Fin N, ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2),
        ‖W1p.gradient (w i) x‖ ^ 2 ≤ B_lim := by
  let B12 : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 (1 / 2), isOpen_ball⟩
  have h121 : ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2) ⊆ ball 0 1 :=
    ball_subset_ball (by norm_num)
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2))) :=
    isFiniteMeasure_restrict.2 isBounded_ball.measure_lt_top.ne
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ := exists_simultaneous_weak_subseq_w1p hwk12_bd N le_rfl
  choose w hw_lim using fun i : Fin N ↦ hψ_lim i i.isLt
  refine ⟨w, fun i ↦ ?_, ?_⟩
  · have hJ12_mem : MemLp (fun x ↦ J x i) 2 (volume.restrict (B12 : Set _)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).comp_memLp' hJ_mem).mono_measure
        (Measure.restrict_mono h121 le_rfl)
    let J_i := hJ12_mem.toLp (fun x ↦ J x i)
    have hval_strong : Tendsto (fun r ↦ ‖W1p.value (wk12 (ψ r) i) - J_i‖) atTop (𝓝 0) := by
      have heq : ∀ r, ‖W1p.value (wk12 (ψ r) i) - J_i‖ ^ 2 ≤
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖Vk (ψ r) x - J x‖ ^ 2 := fun r ↦ by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact (integral_congr_ae (Lp.coeFn_sub (W1p.value (wk12 (ψ r) i)) J_i |>.and
          ((hwk12_val (ψ r) i).and hJ12_mem.coeFn_toLp) |>.mono fun x ⟨hsub, hv, hj⟩ ↦ by
            dsimp only; rw [hsub, Pi.sub_apply, hv, hj, real_inner_self_eq_norm_sq,
              Real.norm_eq_abs, sq_abs, Pi.sub_apply, PiLp.sub_apply])).le.trans
          (integral_sq_coord_le_norm_sq h121 ((hVk_mem (ψ r)).sub hJ_mem) i)
      exact (by simpa only [Real.sqrt_zero, Function.comp_def] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (squeeze_zero (fun _ ↦ sq_nonneg _) heq
          (hflux_L2.comp hψ_mono.tendsto_atTop)) : Tendsto (fun r ↦
            Real.sqrt (‖W1p.value (wk12 (ψ r) i) - J_i‖ ^ 2)) atTop (𝓝 0)).congr
        fun r ↦ Real.sqrt_sq (norm_nonneg _)
    let ℓ : StrongDual ℝ (W1p volume B12 2) := (innerSL ℝ (W1p.value (w i) - J_i)).comp W1p.valueL
    have heq_in := tendsto_nhds_unique (hw_lim i ℓ) ((((innerSL ℝ (W1p.value (w i) -
      J_i)).continuous.tendsto J_i).comp (tendsto_iff_norm_sub_tendsto_zero.mpr
        hval_strong)).congr fun r ↦ by dsimp only [ℓ, B12]; rw [ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, W1p.valueL_apply]; rfl)
    have h0_in : ⟪W1p.value (w i) - J_i, W1p.value (w i) - J_i⟫_ℝ = 0 := by
      rw [inner_sub_right]; dsimp only [ℓ, B12] at heq_in
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.valueL_apply] at heq_in
      linarith
    rw [sub_eq_zero.mp (inner_self_eq_zero.mp h0_in)]; exact hJ12_mem.coeFn_toLp
  · have hlower : Tendsto (fun r ↦ ∑ i : Fin N,
        (2 * ⟪W1p.gradient (w i), W1p.gradient (wk12 (ψ r) i)⟫_ℝ - ‖W1p.gradient (w i)‖ ^ 2))
        atTop (𝓝 (∑ i : Fin N, ‖W1p.gradient (w i)‖ ^ 2)) :=
      tendsto_finset_sum_real Finset.univ fun i _ ↦ by
        let ℓ : StrongDual ℝ (W1p volume B12 2) :=
          (innerSL ℝ (W1p.gradient (w i))).comp W1p.gradientL
        have h1 : Tendsto (fun r ↦ ⟪W1p.gradient (w i), W1p.gradient (wk12 (ψ r) i)⟫_ℝ) atTop
            (𝓝 (‖W1p.gradient (w i)‖ ^ 2)) := by
          rw [← real_inner_self_eq_norm_sq, show ⟪W1p.gradient (w i), W1p.gradient (w i)⟫_ℝ =
              ℓ (w i) from by dsimp only [ℓ, B12]; rw [ContinuousLinearMap.comp_apply,
                innerSL_apply_apply, W1p.gradientL_apply]]
          exact (hw_lim i ℓ).congr fun r ↦ by
            dsimp only [ℓ, B12]; rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
              W1p.gradientL_apply]
        have h2 : Tendsto (fun r ↦ 2 * ⟪W1p.gradient (w i), W1p.gradient (wk12 (ψ r) i)⟫_ℝ -
              ‖W1p.gradient (w i)‖ ^ 2) atTop
            (𝓝 (2 * ‖W1p.gradient (w i)‖ ^ 2 - ‖W1p.gradient (w i)‖ ^ 2)) :=
          (h1.const_mul 2).sub tendsto_const_nhds
        rwa [show 2 * ‖W1p.gradient (w i)‖ ^ 2 - ‖W1p.gradient (w i)‖ ^ 2 =
          ‖W1p.gradient (w i)‖ ^ 2 by ring] at h2
    have hle_r : ∀ r, ∑ i : Fin N, (2 * ⟪W1p.gradient (w i), W1p.gradient (wk12 (ψ r) i)⟫_ℝ -
        ‖W1p.gradient (w i)‖ ^ 2) ≤ B (ψ r) := fun r ↦ ((Finset.sum_le_sum fun i _ ↦ by
      linarith [norm_sub_sq_real (W1p.gradient (w i)) (W1p.gradient (wk12 (ψ r) i)),
        sq_nonneg ‖W1p.gradient (w i) - W1p.gradient (wk12 (ψ r) i)‖]).trans_eq
      (Finset.sum_congr rfl fun i _ ↦
        (W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (wk12 (ψ r) i)).symm)).trans
      (hwk12_ener (ψ r))
    exact (Finset.sum_congr rfl fun i _ ↦
      W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (w i)).le.trans
      (le_of_tendsto_of_tendsto hlower (hB_lim.comp hψ_mono.tendsto_atTop)
        (Eventually.of_forall hle_r))

/-- **Normalized Unit-Ball $W^{1,2}$ Flux Estimate for the Inhomogeneous $p$-Laplacian.**
For $N \ge 1$ and $p \ge 2$, any weak solution $u \in W^{1,p}(B_1(0))$ of $-\Delta_p u = f$ with
$|\nabla u| \le 1$ and $|f| \le M_f$ a.e. on $B_1(0)$ satisfies $J_p(\nabla u) \in
W^{1,2}(B_{1/2}(0);\mathbb{R}^N)$ with $\sum_{i=0}^{N-1} \int_{B_{1/2}(0)}
|\nabla (J_p(\nabla u)_i)|^2\,dx \le C_{\mathrm{flux}}(N, p)\,|B_{1/2}(0)|\,(1 + M_f^2)$. -/
theorem pLaplace_unitBall_flux_w12 {N : ℕ} [NeZero N] {p : ℝ} (hp : 2 ≤ p) :
    ∃ C_flux : ℝ, 0 < C_flux ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)] {M_f : ℝ}, 0 ≤ M_f → {f : EuclideanSpace ℝ (Fin N) → ℝ} →
        AEStronglyMeasurable f (volume.restrict (ball 0 1)) →
        (∀ᵐ x ∂volume.restrict (ball 0 1), |f x| ≤ M_f) →
        ∀ {u : W1p volume ⟨ball 0 1, isOpen_ball⟩ (ENNReal.ofReal p)},
          (∀ᵐ x ∂volume.restrict (ball 0 1), ‖W1p.gradient u x‖ ≤ 1) →
          (∀ φ : 𝓓(⟨ball 0 1, isOpen_ball⟩, ℝ),
            ∫ x in ball 0 1,
              ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
            ∫ x in ball 0 1, f x * φ x) →
          ∃ w : Fin N → W1p volume ⟨ball 0 (1 / 2), isOpen_ball⟩ 2,
            (∀ i : Fin N, W1p.value (w i) =ᵐ[volume.restrict (ball 0 (1 / 2))]
              fun x ↦ (pLaplaceVec p (W1p.gradient u x)) i) ∧
            (∑ i : Fin N, ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2),
              ‖W1p.gradient (w i) x‖ ^ 2) ≤
            C_flux * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)) * (1 + M_f ^ 2) := by
  have hP_ball : SupportsPPoincare volume
      ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ 2 (2 * 1) := by
    cases N with
    | zero => exact absurd rfl (NeZero.ne (0 : ℕ))
    | succ n => exact supportsPPoincare_of_subset_ball zero_le_one subset_rfl
  obtain ⟨C_E, _, hreg⟩ := exists_regularized_inhomog_sol hP_ball
    isBounded_ball.measure_lt_top.ne hp two_pos zero_lt_one
  obtain ⟨C_MT, hCMT_pos, hMT⟩ := mirandaTalenti_flux_energy_bound (N := N) hp
  refine ⟨(2 : ℝ) ^ N * C_MT, by positivity, ?_⟩
  intro _ M_f hMf f hf_meas hf_bdd u hgrad_u hpde
  let B1 : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 1, isOpen_ball⟩
  let B34 : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 (3 / 4), isOpen_ball⟩
  let B12 : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 (1 / 2), isOpen_ball⟩
  have h1234 : B12 ≤ B34 := ball_subset_ball (by norm_num)
  have h341 : ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4) ⊆ ball 0 1 :=
    ball_subset_ball (by norm_num)
  have h121 : ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2) ⊆ ball 0 1 :=
    ball_subset_ball (by norm_num)
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) :=
    isFiniteMeasure_restrict.2 isBounded_ball.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2))) :=
    isFiniteMeasure_restrict.2 isBounded_ball.measure_lt_top.ne
  have hf_mem := memLp_bounded_unitBall hMf hf_meas hf_bdd
  let u₂ : W1p volume B1 2 := W1p.ofExponentLE (by simpa using ENNReal.ofReal_le_ofReal hp) u
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hε1 : ∀ k, ε k ≤ 1 := fun k ↦ div_le_one_of_le₀
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  choose uk huk_sub huk_weq huk_bd using fun k ↦ (hreg (hε k) (hε1 k) u₂ hf_mem).exists
  have hM_grad : ∀ k, ‖W1p.gradient (uk k)‖ ≤ Real.sqrt (C_E *
      ((∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖W1p.gradient u₂ x‖ ^ 2) +
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, f x ^ 2) +
        volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1))) := fun k ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact Real.sqrt_le_sqrt (huk_bd k)
  have hflux_L2 := tendsto_flux_regularized_L2 hp hgrad_u
    (pLaplace_weakEq_bounded_mem_w1p0_two (by linarith) hf_meas hf_bdd hMf hgrad_u hpde)
    hε hε1 hε_lim huk_sub huk_weq hM_grad
  let Vk : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun k x ↦ (smoothTruncatedSuperquadWeight hp (hε k) two_pos).flux (W1p.gradient (uk k) x)
  let J : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ pLaplaceVec p (W1p.gradient u x)
  have hp1 : 1 < p := by linarith
  have hJ_mem := memLp_pLaplaceVec_unitBall hp1 hgrad_u
  have hVk_mem : ∀ k, MemLp (Vk k) 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) :=
    fun k ↦ memLp_flux_weight_ball (smoothTruncatedSuperquadWeight hp (hε k) two_pos)
      (by simp only [smoothTruncatedSuperquadWeight_cHi]; positivity)
        (Lp.memLp (W1p.gradient (uk k)))
  have hVk_norm_lim : Tendsto (fun k ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖Vk k x‖ ^ 2)
      atTop (𝓝 (∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖J x‖ ^ 2)) := by
    have hnorm_diff : Tendsto (fun k ↦ ‖(hVk_mem k).toLp (Vk k) - hJ_mem.toLp J‖) atTop (𝓝 0) := by
      have heq : ∀ k, ‖(hVk_mem k).toLp (Vk k) - hJ_mem.toLp J‖ = Real.sqrt
          (∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖Vk k x - J x‖ ^ 2) := fun k ↦ by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
        exact congrArg Real.sqrt (integral_congr_ae (Lp.coeFn_sub ((hVk_mem k).toLp (Vk k))
          (hJ_mem.toLp J) |>.and ((hVk_mem k).coeFn_toLp.and hJ_mem.coeFn_toLp) |>.mono
            fun x ⟨h0, hx1, hx2⟩ ↦ by
              dsimp only; rw [h0, Pi.sub_apply, hx1, hx2, real_inner_self_eq_norm_sq]))
      simp_rw [heq]; exact (Real.continuous_sqrt.continuousAt.tendsto.comp hflux_L2).trans_eq
        (by simp)
    simpa only [integral_norm_sq_toLp] using (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
      (fun _ ↦ norm_nonneg _) (fun k ↦ by rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _)
      hnorm_diff) : Tendsto (fun k ↦ ‖(hVk_mem k).toLp (Vk k)‖) atTop (𝓝 ‖hJ_mem.toLp J‖)).pow 2
  choose wk34 hwk34_val hwk34_bd using fun k ↦
    regularized_flux_energy_bound hp (hε k) (hε1 k) hf_mem (huk_weq k) hMT
  let wk12 : ℕ → Fin N → W1p volume B12 2 := fun k i ↦ W1p.restrictL h1234 (wk34 k i)
  have hwk12_val : ∀ k i, W1p.value (wk12 k i) =ᵐ[volume.restrict (ball 0 (1 / 2))]
      fun x ↦ Vk k x i := fun k i ↦ (W1p.value_restrictL_ae h1234 (wk34 k i)).trans
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num)) (hwk34_val k i))
  let B : ℕ → ℝ := fun k ↦ C_MT * ((∫ x in ball 0 1, ‖Vk k x‖ ^ 2) +
    M_f ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1))
  have hf_sq_le : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), f x ^ 2 ≤
      M_f ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    (setIntegral_mono_set (hf_mem.norm.integrable_sq.congr (.of_forall fun _ ↦ by simp))
      (.of_forall fun _ ↦ sq_nonneg _) h341.eventuallySubset).trans
      ((integral_mono_ae (hf_mem.norm.integrable_sq.congr (.of_forall fun _ ↦ by simp))
        (integrable_const (M_f ^ 2)) (hf_bdd.mono fun x hx ↦ by
          rw [← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2)).trans
        (by rw [setIntegral_const, smul_eq_mul, mul_comm]))
  have hwk12_ener : ∀ k, ∑ i : Fin N, ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2),
      ‖W1p.gradient (wk12 k i) x‖ ^ 2 ≤ B k := fun k ↦ by
    have heq : ∑ i : Fin N, ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2),
          ‖W1p.gradient (wk12 k i) x‖ ^ 2 = ∑ i : Fin N, ∫ x in ball 0 (1 / 2),
          ‖W1p.gradient (wk34 k i) x‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ integral_congr_ae
        ((W1p.gradient_restrictL_ae h1234 (wk34 k i)).mono fun x hx ↦ by dsimp only; rw [hx])
    exact heq ▸ (hwk34_bd k).trans (mul_le_mul_of_nonneg_left (add_le_add (setIntegral_mono_set
      (hVk_mem k).norm.integrable_sq (.of_forall fun _ ↦ sq_nonneg _) h341.eventuallySubset)
      hf_sq_le) hCMT_pos.le)
  have hB_lim : Tendsto B atTop (𝓝 (C_MT * ((∫ x in ball 0 1, ‖J x‖ ^ 2) +
      M_f ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)))) :=
    (hVk_norm_lim.add tendsto_const_nhds).const_mul C_MT
  obtain ⟨M_B, hM_B⟩ := hB_lim.bddAbove_range; obtain ⟨M_V, hM_V⟩ := hVk_norm_lim.bddAbove_range
  have hwk12_bd : ∀ i k, ‖wk12 k i‖ ≤ Real.sqrt (max M_V 0 + max M_B 0) := fun i k ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      ← W1p.integral_value_sq_eq_norm_value_sq, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    refine Real.sqrt_le_sqrt (add_le_add ((integral_congr_ae ((hwk12_val k i).mono fun x hx ↦ by
      dsimp only; rw [hx] : (fun x ↦ W1p.value (wk12 k i) x ^ 2) =ᵐ[_] fun x ↦ (Vk k x i) ^ 2) ▸
      (integral_sq_coord_le_norm_sq h121 (hVk_mem k) i).trans (hM_V ⟨k, rfl⟩)).trans
        (le_max_left _ _)) (((Finset.single_le_sum (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans ((hwk12_ener k).trans (hM_B ⟨k, rfl⟩))).trans (le_max_left _ _)))
  obtain ⟨w, hw_val, hw_ener⟩ :=
    unitBall_flux_weak_limit hJ_mem hVk_mem hflux_L2 hwk12_val hB_lim hwk12_ener hwk12_bd
  have hJ_int_le : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, ‖J x‖ ^ 2 ≤
      volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    (integral_mono_ae hJ_mem.norm.integrable_sq (integrable_const (1 : ℝ)) (hgrad_u.mono fun x hx ↦
      by have h1 : ‖J x‖ ≤ 1 := by
           rw [show ‖J x‖ = ‖W1p.gradient u x‖ ^ (p - 1) from norm_pLaplaceVec hp1 _]
           exact Real.rpow_le_one (norm_nonneg _) hx (sub_nonneg.mpr hp1.le)
         nlinarith [norm_nonneg (J x)])).trans_eq (by simp)
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1,
    fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, NeZero.pos N⟩) h⟩⟩
  have hball_vol : volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) =
      (2 : ℝ) ^ N * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)) := by
    have hr := congrArg ENNReal.toReal (Measure.addHaar_ball volume
      (0 : EuclideanSpace ℝ (Fin N)) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    rw [finrank_euclideanSpace_fin] at hr
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 2) ^ N)]
      at hr
    change volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)) =
      (1 / 2 : ℝ) ^ N * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) at hr
    rw [hr, one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  refine ⟨w, hw_val, hw_ener.trans ?_⟩
  calc C_MT * ((∫ x in ball 0 1, ‖J x‖ ^ 2) +
          M_f ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1))
      ≤ C_MT * (volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) +
          M_f ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hJ_int_le le_rfl) hCMT_pos.le
    _ = (2 : ℝ) ^ N * C_MT * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)) *
          (1 + M_f ^ 2) := by rw [hball_vol]; ring

end UnitBallFlux

end PaperLib.NonlinearPotentialPDE
