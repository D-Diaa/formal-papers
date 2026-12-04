/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.HardyEigenfunction
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Normed.Operator.RingOpNorm.Banach
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Global $W^{2,2}$ Regularity for Weak Coulomb Eigenfunctions

Pure-proof under standard Lean axioms of global $W^{2,2}(\mathrm{Config}\,N)$ regularity for every
weak Coulomb
eigenfunction `IsWeakCoulombEigenfunction R Z E ψ`, without any exponential decay hypothesis.

By the Schwartz Laplacian resolvent `SchwartzMap.laplacianResolvent` and the Coulomb-Hardy
bound `coulombPotential_sq_mul_le_gradient_sq`, the operator $I + V (-\Delta + \mu)^{-1}$ is
invertible on $L^2(\mathrm{Config}\,N)$ for $\mu = 4 C_{\mathrm{Hardy}}(N, Z) + 2$ via a
Banach contraction; cutoff approximation shows uniqueness at $-\mu$ and yields $u \in W^{2,2}$.

## Main declarations

* `IsWeakCoulombEigenfunction.exists_wkp_two_real`: global $W^{2,2}$ regularity for real-valued
  weak Coulomb eigenfunctions.
* `IsWeakCoulombEigenfunction.exists_wkp_two_re_im`,
  `IsWeakCoulombEigenfunction.exists_wkp_two`: global $W^{2,2}(\mathrm{Config}\,N)$ regularity
  without exponential decay.
-/

public section
noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace SchwartzMap

/-! ### Global $W^{2,2}$ Regularity Without Exponential Decay -/

section GlobalW22

private lemma memLp_schwartz_top {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (f : 𝓢(E, ℝ)) :
    (MemLp (f : E → ℝ) 2 (volume.restrict ((⊤ : Opens E) : Set E))) ∧
    (MemLp (∇ (f : E → ℝ)) 2 (volume.restrict ((⊤ : Opens E) : Set E))) ∧
    ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i (f : E → ℝ)) 2
      (volume.restrict ((⊤ : Opens E) : Set E)) := by
  have h0 : MemLp (f : E → ℝ) 2 volume := f.memLp 2 volume
  have h1 : MemLp (fderiv ℝ (f : E → ℝ)) 2 volume :=
    (SchwartzMap.fderivCLM ℝ E ℝ f).memLp 2 volume
  have h2 : MemLp (fderiv ℝ (fderiv ℝ (f : E → ℝ))) 2 volume :=
    (SchwartzMap.fderivCLM ℝ E (E →L[ℝ] ℝ) (SchwartzMap.fderivCLM ℝ E ℝ f)).memLp 2 volume
  have hg : MemLp (∇ (f : E → ℝ)) 2 volume :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp_memLp' h1).ae_eq
      (ae_of_all _ fun x ↦ by
        change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (f : E → ℝ) x) = ∇ (f : E → ℝ) x
        rfl)
  simp only [Opens.coe_top, Measure.restrict_univ]
  refine ⟨h0, hg, fun i hi ↦ ?_⟩
  interval_cases i
  · exact h0.congr_norm
      (((f.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simp [norm_iteratedFDeriv_zero])
  · exact h1.congr_norm
      (((f.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simp [norm_iteratedFDeriv_one])
  · exact h2.congr_norm
      (((f.smooth ⊤).continuous_iteratedFDeriv (by simp)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one])

private lemma exists_schwartzToW1p {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (f : 𝓢(E, ℝ)) :
    ∃ u : W1p (volume : Measure E) ⊤ 2,
      W1p.value u =ᵐ[volume] f ∧ W1p.gradient u =ᵐ[volume] ∇ (f : E → ℝ) := by
  have h := W1p.exists_value_gradient_ae_eq_of_contDiffOn
    ((f.smooth ⊤).of_le (by simp)).contDiffOn
    (memLp_schwartz_top f).1 (memLp_schwartz_top f).2.1
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

private def schwartzToW1p {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (f : 𝓢(E, ℝ)) :
    W1p (volume : Measure E) ⊤ 2 :=
  Classical.choose (exists_schwartzToW1p f)

private lemma value_schwartzToW1p_ae {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (f : 𝓢(E, ℝ)) :
    W1p.value (schwartzToW1p f) =ᵐ[volume] f :=
  (Classical.choose_spec (exists_schwartzToW1p f)).1

private lemma gradient_schwartzToW1p_ae {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (f : 𝓢(E, ℝ)) :
    W1p.gradient (schwartzToW1p f) =ᵐ[volume] ∇ (f : E → ℝ) :=
  (Classical.choose_spec (exists_schwartzToW1p f)).2

private lemma exists_schwartzToW2p {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (f : 𝓢(E, ℝ)) :
    ∃ u : Wkp (volume : Measure E) ⊤ 2 2, Wkp.value 2 u =ᵐ[volume] f := by
  have h := Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := ⊤) (p := 2) 2
    ((f.smooth ⊤).of_le (by simp)).contDiffOn (memLp_schwartz_top f).2.2
  simpa only [Opens.coe_top, Measure.restrict_univ] using h

private def schwartzToW2p {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (f : 𝓢(E, ℝ)) :
    Wkp (volume : Measure E) ⊤ 2 2 :=
  Classical.choose (exists_schwartzToW2p f)

private lemma value_schwartzToW2p_ae {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (f : 𝓢(E, ℝ)) :
    Wkp.value 2 (schwartzToW2p f) =ᵐ[volume] f :=
  Classical.choose_spec (exists_schwartzToW2p f)

private lemma schwartzToW2p_add {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (f g : 𝓢(E, ℝ)) :
    schwartzToW2p (f + g) = schwartzToW2p f + schwartzToW2p g := by
  refine Wkp.ext 2 (Lp.ext ?_)
  have h1 := value_schwartzToW2p_ae (f + g)
  have h2 := value_schwartzToW2p_ae f
  have h3 := value_schwartzToW2p_ae g
  have hsum : (Wkp.value 2 (schwartzToW2p f + schwartzToW2p g) : E → ℝ) =ᵐ[volume]
      fun x ↦ f x + g x := by
    rw [Wkp.value_add]
    have hadd : (⇑(Wkp.value 2 (schwartzToW2p f) + Wkp.value 2 (schwartzToW2p g)) :
        E → ℝ) =ᵐ[volume]
        ⇑(Wkp.value 2 (schwartzToW2p f)) + ⇑(Wkp.value 2 (schwartzToW2p g)) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_add (Wkp.value 2 (schwartzToW2p f)) (Wkp.value 2 (schwartzToW2p g))
    filter_upwards [hadd, h2, h3] with x hx hfx hgx
    rw [hx, Pi.add_apply, hfx, hgx]
  simpa only [Opens.coe_top, Measure.restrict_univ] using h1.trans hsum.symm

private lemma schwartzToW2p_smul {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (c : ℝ) (f : 𝓢(E, ℝ)) :
    schwartzToW2p (c • f) = c • schwartzToW2p f := by
  refine Wkp.ext 2 (Lp.ext ?_)
  have h1 := value_schwartzToW2p_ae (c • f)
  have h2 := value_schwartzToW2p_ae f
  have hsmul : (Wkp.value 2 (c • schwartzToW2p f) : E → ℝ) =ᵐ[volume]
      fun x ↦ c * f x := by
    rw [Wkp.value_smul]
    have hc : (⇑(c • Wkp.value 2 (schwartzToW2p f)) : E → ℝ) =ᵐ[volume]
        c • ⇑(Wkp.value 2 (schwartzToW2p f)) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_smul c (Wkp.value 2 (schwartzToW2p f))
    filter_upwards [hc, h2] with x hx hfx
    rw [hx, Pi.smul_apply, smul_eq_mul, hfx]
  simpa only [Opens.coe_top, Measure.restrict_univ] using h1.trans hsmul.symm

private lemma lp_norm_sq_eq_integral {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    {μ : Measure E} (u : Lp F 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have hlp : ‖u‖ = lpNorm (u : E → F) 2 μ := by rw [← toReal_eLpNorm, Lp.norm_def]
  rw [hlp, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero (by simp) (Lp.aestronglyMeasurable u)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

private lemma norm_laplacianResolvent_wkp_le {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : ℝ} (hμ : 1 ≤ μ) (f : 𝓢(E, ℝ)) :
    let v := SchwartzMap.laplacianResolvent μ f
    ‖schwartzToW1p v‖ ≤ ‖f.toLp 2 volume‖ ∧
    ‖W1p.gradient (schwartzToW1p v)‖ ≤ (Real.sqrt μ)⁻¹ * ‖f.toLp 2 volume‖ ∧
    ‖schwartzToW2p v‖ ≤ (3 + Real.sqrt (Module.finrank ℝ E + 1) * 2) * ‖f.toLp 2 volume‖ := by
  intro v
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  set b := stdOrthonormalBasis ℝ E
  have hEq := SchwartzMap.neg_laplacian_laplacianResolvent_add_smul hμ_pos f
  have hEn := SchwartzMap.integral_inner_neg_laplacian_add_smul_self (μ := (volume : Measure E))
    b μ v
  rw [hEq] at hEn
  have hv_norm : ‖W1p.value (schwartzToW1p v)‖ = ‖v.toLp 2 volume‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine congrArg ENNReal.toReal ?_
    have hae : (W1p.value (schwartzToW1p v) : E → ℝ) =ᵐ[volume] (v.toLp 2 volume : E → ℝ) :=
      (value_schwartzToW1p_ae v).trans (v.coeFn_toLp 2 volume).symm
    simpa only [Opens.coe_top, Measure.restrict_univ] using eLpNorm_congr_ae hae
  have hg_norm_sq : ‖W1p.gradient (schwartzToW1p v)‖ ^ 2 =
      ∑ i, ∫ x : E, ‖LineDeriv.lineDerivOp (b i) v x‖ ^ 2 := by
    have h1 : ‖W1p.gradient (schwartzToW1p v)‖ ^ 2 = ∫ x : E, ‖∇ (v : E → ℝ) x‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      simp only [Opens.coe_top, Measure.restrict_univ]
      exact integral_congr_ae ((gradient_schwartzToW1p_ae v).mono fun x hx ↦ by
        dsimp only; rw [hx])
    have h2 : ∀ x : E, ‖∇ (v : E → ℝ) x‖ ^ 2 = ∑ i, ‖LineDeriv.lineDerivOp (b i) v x‖ ^ 2 :=
      fun x ↦ by
        rw [← b.sum_sq_norm_inner_right (∇ (v : E → ℝ) x)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hld : LineDeriv.lineDerivOp (b i) v x = ⟪b i, ∇ (v : E → ℝ) x⟫_ℝ := by
          rw [real_inner_comm, inner_gradient_left, SchwartzMap.lineDerivOp_apply_eq_fderiv]
        rw [hld, Real.norm_eq_abs, sq_abs]
    rw [h1]
    simp_rw [h2]
    exact integral_finsetSum _ fun i _ ↦
      ((LineDeriv.lineDerivOp (b i) v).memLp 2 volume).integrable_norm_pow two_ne_zero
  have hEn_val : (∑ i, ∫ x : E, ‖LineDeriv.lineDerivOp (b i) v x‖ ^ 2) +
      μ * ‖v.toLp 2 volume‖ ^ 2 = ⟪v.toLp 2 volume, f.toLp 2 volume⟫_ℝ := by
    rw [lp_norm_sq_eq_integral (v.toLp 2 volume)]
    have hsq_eq : (∫ x : E, ‖(v.toLp 2 volume) x‖ ^ 2) = ∫ x : E, ‖v x‖ ^ 2 :=
      integral_congr_ae (by
        filter_upwards [v.coeFn_toLp 2 volume] with x hx
        rw [hx])
    rw [hsq_eq, ← hEn, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [v.coeFn_toLp 2 volume, f.coeFn_toLp 2 volume] with x hxv hxf
    simp [hxv, hxf]
  have hCS : ⟪v.toLp 2 volume, f.toLp 2 volume⟫_ℝ ≤ ‖v.toLp 2 volume‖ * ‖f.toLp 2 volume‖ :=
    real_inner_le_norm _ _
  have hsum_nn : 0 ≤ ∑ i, ∫ x : E, ‖LineDeriv.lineDerivOp (b i) v x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hEn_le : (∑ i, ∫ x : E, ‖LineDeriv.lineDerivOp (b i) v x‖ ^ 2) +
      μ * ‖v.toLp 2 volume‖ ^ 2 ≤ ‖v.toLp 2 volume‖ * ‖f.toLp 2 volume‖ := hEn_val ▸ hCS
  have hμv_sq : μ * ‖v.toLp 2 volume‖ ^ 2 ≤ ‖v.toLp 2 volume‖ * ‖f.toLp 2 volume‖ :=
    (le_add_of_nonneg_left hsum_nn).trans hEn_le
  have hv_sq_le : ‖v.toLp 2 volume‖ ^ 2 ≤ ‖v.toLp 2 volume‖ * ‖f.toLp 2 volume‖ :=
    (le_mul_of_one_le_left (sq_nonneg _) hμ).trans hμv_sq
  have hv_le : ‖v.toLp 2 volume‖ ≤ ‖f.toLp 2 volume‖ := by
    by_cases hv0 : ‖v.toLp 2 volume‖ = 0
    · simp [hv0, norm_nonneg]
    · exact le_of_mul_le_mul_left (by simpa [sq] using hv_sq_le)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0))
  have hv_prod : ‖v.toLp 2 volume‖ * ‖f.toLp 2 volume‖ ≤ ‖f.toLp 2 volume‖ ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hv_le (norm_nonneg _)
  have hv_le_inv : ‖v.toLp 2 volume‖ ≤ μ⁻¹ * ‖f.toLp 2 volume‖ := by
    rw [le_inv_mul_iff₀ hμ_pos]
    by_cases hv0 : ‖v.toLp 2 volume‖ = 0
    · simp [hv0, norm_nonneg]
    · exact le_of_mul_le_mul_left (by simpa [sq, mul_left_comm] using hμv_sq)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0))
  have hv_prod_mu : ‖v.toLp 2 volume‖ * ‖f.toLp 2 volume‖ ≤
      ((Real.sqrt μ)⁻¹ * ‖f.toLp 2 volume‖) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hμ_pos.le, sq]
    exact (mul_le_mul_of_nonneg_right hv_le_inv (norm_nonneg (f.toLp 2 volume))).trans_eq
      (mul_assoc _ _ _)
  have hg_le : ‖W1p.gradient (schwartzToW1p v)‖ ≤ (Real.sqrt μ)⁻¹ * ‖f.toLp 2 volume‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hg_norm_sq]
    exact (le_add_of_nonneg_right (mul_nonneg hμ_pos.le (sq_nonneg _))).trans
      (hEn_le.trans hv_prod_mu)
  have hw1p_le : ‖schwartzToW1p v‖ ≤ ‖f.toLp 2 volume‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hv_norm, hg_norm_sq]
    have h1 : ‖v.toLp 2 volume‖ ^ 2 ≤ μ * ‖v.toLp 2 volume‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hμ
    calc ‖v.toLp 2 volume‖ ^ 2 + ∑ i, ∫ x : E, ‖LineDeriv.lineDerivOp (b i) v x‖ ^ 2
        ≤ (∑ i, ∫ x : E, ‖LineDeriv.lineDerivOp (b i) v x‖ ^ 2) + μ * ‖v.toLp 2 volume‖ ^ 2 := by
          linarith
      _ ≤ ‖v.toLp 2 volume‖ * ‖f.toLp 2 volume‖ := hEn_le
      _ ≤ ‖f.toLp 2 volume‖ ^ 2 := hv_prod
  refine ⟨hw1p_le, hg_le, ?_⟩
  have hΔ_le : ‖(Δ v).toLp 2 volume‖ ≤ 2 * ‖f.toLp 2 volume‖ := by
    have hΔ_eq : (Δ v).toLp 2 volume = μ • v.toLp 2 volume - f.toLp 2 volume := by
      refine Lp.ext ?_
      filter_upwards [(Δ v).coeFn_toLp 2 volume, v.coeFn_toLp 2 volume,
        f.coeFn_toLp 2 volume, Lp.coeFn_smul μ (v.toLp 2 volume),
        Lp.coeFn_sub (μ • v.toLp 2 volume) (f.toLp 2 volume)] with x hx1 hx2 hx3 hxsm hxsub
      have hpx := congrArg (fun s : 𝓢(E, ℝ) ↦ s x) hEq
      simp only [add_apply, neg_apply, smul_apply, smul_eq_mul] at hpx
      rw [hx1, hxsub, Pi.sub_apply, hxsm, Pi.smul_apply, smul_eq_mul, hx2, hx3]
      linarith
    have hμv_le : ‖μ • v.toLp 2 volume‖ ≤ ‖f.toLp 2 volume‖ := by
      have hμv : μ * ‖v.toLp 2 volume‖ ≤ ‖f.toLp 2 volume‖ := by
        by_cases hv0 : ‖v.toLp 2 volume‖ = 0
        · simp [hv0, norm_nonneg]
        · exact le_of_mul_le_mul_left (by nlinarith [sq_nonneg ‖v.toLp 2 volume‖])
            (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0))
      simpa [norm_smul, Real.norm_of_nonneg hμ_pos.le] using hμv
    rw [hΔ_eq]
    exact (norm_sub_le _ _).trans (by linarith)
  let vc := v.postcompCLM Complex.ofRealCLM
  have hvc_op : ∀ i j : Fin (Module.finrank ℝ E),
      ∀ x, (LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b j) vc)) x =
        ((LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b j) v) x : ℝ) : ℂ) := by
    intro i j x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hd1 : LineDeriv.lineDerivOp (b j) vc =
        (LineDeriv.lineDerivOp (b j) v).postcompCLM Complex.ofRealCLM := by
      ext y
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.postcompCLM_apply,
        SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp y
        ((v.smooth ⊤).differentiable (by simp) y).hasFDerivAt).fderiv
      change (fderiv ℝ (Complex.ofRealCLM ∘ (v : E → ℝ)) y) (b j) =
        Complex.ofRealCLM ((fderiv ℝ (v : E → ℝ) y) (b j))
      rw [hcomp]; rfl
    rw [hd1]
    have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp x
      (((LineDeriv.lineDerivOp (b j) v).smooth ⊤).differentiable
        (by simp) x).hasFDerivAt).fderiv
    change (fderiv ℝ (Complex.ofRealCLM ∘
        (LineDeriv.lineDerivOp (b j) v : E → ℝ)) x) (b i) =
      Complex.ofRealCLM ((fderiv ℝ (LineDeriv.lineDerivOp (b j) v : E → ℝ) x) (b i))
    rw [hcomp]; rfl
  have hvc_Δ : ∀ x, Δ vc x = ((Δ v x : ℝ) : ℂ) := fun x ↦ by
    have h := congrArg (fun s : 𝓢(E, ℂ) ↦ s x)
      (TauCeti.laplacian_postcompCLM Complex.ofRealCLM v)
    change Δ vc x = Complex.ofRealCLM (Δ v x)
    exact h
  have hhess : ∑ i, ∑ j, ‖(LineDeriv.lineDerivOp (b i)
      (LineDeriv.lineDerivOp (b j) v)).toLp 2‖ ^ 2 = ‖(Δ v).toLp 2‖ ^ 2 := by
    have hC := SchwartzMap.sum_sum_norm_toLp_lineDerivOp_lineDerivOp_sq b vc
    have hnorm_ij : ∀ i j,
        ‖(LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b j) vc)).toLp 2‖ =
          ‖(LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b j) v)).toLp 2‖ := fun i j ↦ by
      rw [Lp.norm_def, Lp.norm_def]
      refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
        (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [SchwartzMap.coeFn_toLp
          (LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b j) vc)) 2 volume,
        SchwartzMap.coeFn_toLp
          (LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b j) v)) 2 volume] with
        x hx1 hx2
      rw [hx1, hx2, hvc_op i j x, Complex.norm_real]
    have hnorm_Δ : ‖(Δ vc).toLp 2‖ = ‖(Δ v).toLp 2‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
        (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [SchwartzMap.coeFn_toLp (Δ vc) 2 volume,
        SchwartzMap.coeFn_toLp (Δ v) 2 volume] with x hx1 hx2
      rw [hx1, hx2, hvc_Δ x, Complex.norm_real]
    simpa only [hnorm_ij, hnorm_Δ] using hC
  have h_it2_le : lpNorm (iteratedFDeriv ℝ 2 (v : E → ℝ)) 2 volume ≤
      Real.sqrt (Module.finrank ℝ E + 1) * (2 * ‖f.toLp 2 volume‖) := by
    have hpt : ∀ x : E, ‖iteratedFDeriv ℝ 2 (v : E → ℝ) x‖ ^ 2 ≤
        ∑ i, ∑ j, ‖LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b j) v) x‖ ^ 2 := by
      intro x
      have hnorm : ‖iteratedFDeriv ℝ 2 (v : E → ℝ) x‖ ≤
          Real.sqrt (∑ i, ∑ j, ‖LineDeriv.lineDerivOp (b i)
            (LineDeriv.lineDerivOp (b j) v) x‖ ^ 2) := by
        refine ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg _) fun w ↦ ?_
        have hw0 : w 0 = ∑ j, ⟪b j, w 0⟫_ℝ • b j := (b.sum_repr' (w 0)).symm
        have hw1 : w 1 = ∑ i, ⟪b i, w 1⟫_ℝ • b i := (b.sum_repr' (w 1)).symm
        have hexp : iteratedFDeriv ℝ 2 (v : E → ℝ) x w =
            ∑ i, ∑ j, (⟪b i, w 1⟫_ℝ * ⟪b j, w 0⟫_ℝ) *
              LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b j) v) x := by
          have hw_eq : w = ![w 0, w 1] := by ext k; fin_cases k <;> rfl
          rw [hw_eq, iteratedFDeriv_two_apply]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          conv_lhs =>
            rw [hw0]
            simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul,
              FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          have hterm : ∀ j, fderiv ℝ (fderiv ℝ (v : E → ℝ)) x (b j) (w 1) =
              ∑ i, ⟪b i, w 1⟫_ℝ * fderiv ℝ (fderiv ℝ (v : E → ℝ)) x (b j) (b i) := fun j ↦ by
            conv_lhs => rw [hw1]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, smul_eq_mul]
          simp_rw [hterm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hld : LineDeriv.lineDerivOp (b j) (LineDeriv.lineDerivOp (b i) v) x =
              fderiv ℝ (fderiv ℝ (v : E → ℝ)) x (b j) (b i) := by
            rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
            have hev : (LineDeriv.lineDerivOp (b i) v : E → ℝ) =
                fun y ↦ fderiv ℝ (v : E → ℝ) y (b i) := funext fun y ↦ by
              rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
            rw [hev, fderiv_clm_apply
              ((v.smooth ⊤).fderiv_right (m := 1) (by simp) |>.differentiable one_ne_zero x)
              (differentiableAt_const _)]
            simp
          have hsymm : fderiv ℝ (fderiv ℝ (v : E → ℝ)) x (b j) (b i) =
              fderiv ℝ (fderiv ℝ (v : E → ℝ)) x (b i) (b j) :=
            ((v.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq (b j) (b i)
          rw [hld, hsymm]
          ring
        rw [hexp, Real.norm_eq_abs]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ)
          (fun p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ↦
            ⟪b p.1, w 1⟫_ℝ * ⟪b p.2, w 0⟫_ℝ)
          (fun p ↦ LineDeriv.lineDerivOp (b p.1) (LineDeriv.lineDerivOp (b p.2) v) x)
        rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at hcs
        have hsum_w : ∑ i, ∑ j, (⟪b i, w 1⟫_ℝ * ⟪b j, w 0⟫_ℝ) ^ 2 =
            ‖w 1‖ ^ 2 * ‖w 0‖ ^ 2 := by
          have hb : ∀ u : E, ∑ k, ⟪b k, u⟫_ℝ ^ 2 = ‖u‖ ^ 2 := fun u ↦ by
            simpa only [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right u
          simp_rw [mul_pow, ← Finset.mul_sum, hb, ← Finset.sum_mul, hb]
        rw [hsum_w] at hcs
        have hsq := Real.sqrt_le_sqrt hcs
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (norm_nonneg _)] at hsq
        simpa only [Fin.prod_univ_two, Real.norm_eq_abs, sq_abs, mul_comm ‖w 0‖ ‖w 1‖,
          mul_comm (Real.sqrt _)] using hsq
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    have hint1 : Integrable (fun x : E ↦ ‖iteratedFDeriv ℝ 2 (v : E → ℝ) x‖ ^ 2) volume := by
      have hm := (memLp_schwartz_top v).2.2 2 le_rfl
      simp only [Opens.coe_top, Measure.restrict_univ] at hm
      exact hm.integrable_norm_pow two_ne_zero
    have hint2 : Integrable (fun x : E ↦ ∑ i, ∑ j,
        ‖LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b j) v) x‖ ^ 2) volume :=
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        ((LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b j) v)).memLp 2
          volume).integrable_norm_pow two_ne_zero
    have hInt := integral_mono hint1 hint2 hpt
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      ((LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b j) v)).memLp 2
        volume).integrable_norm_pow two_ne_zero] at hInt
    have hInt2 : ∑ i, ∫ x : E, ∑ j,
        ‖LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b j) v) x‖ ^ 2 =
        ‖(Δ v).toLp 2 volume‖ ^ 2 := by
      rw [← hhess]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦
        ((LineDeriv.lineDerivOp (b i) (LineDeriv.lineDerivOp (b j) v)).memLp 2
          volume).integrable_norm_pow two_ne_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [lp_norm_sq_eq_integral]
      exact integral_congr_ae ((SchwartzMap.coeFn_toLp _ 2 volume).mono fun x hx ↦ by
        dsimp only; rw [hx])
    rw [hInt2] at hInt
    have hlp : lpNorm (iteratedFDeriv ℝ 2 (v : E → ℝ)) 2 volume =
        Real.sqrt (∫ x : E, ‖iteratedFDeriv ℝ 2 (v : E → ℝ) x‖ ^ 2) := by
      have hm := (memLp_schwartz_top v).2.2 2 le_rfl
      simp only [Opens.coe_top, Measure.restrict_univ] at hm
      rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero (by simp) hm.aestronglyMeasurable,
        Real.sqrt_eq_rpow]
      simp
    rw [hlp]
    calc Real.sqrt (∫ x : E, ‖iteratedFDeriv ℝ 2 (v : E → ℝ) x‖ ^ 2)
        ≤ Real.sqrt (‖(Δ v).toLp 2 volume‖ ^ 2) := Real.sqrt_le_sqrt hInt
      _ = ‖(Δ v).toLp 2 volume‖ := Real.sqrt_sq (norm_nonneg _)
      _ ≤ 2 * ‖f.toLp 2 volume‖ := hΔ_le
      _ = 1 * (2 * ‖f.toLp 2 volume‖) := (one_mul _).symm
      _ ≤ Real.sqrt (Module.finrank ℝ E + 1) * (2 * ‖f.toLp 2 volume‖) := by
          gcongr; exact Real.le_sqrt_of_sq_le (by norm_num)
  have hw2_le := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 2 (schwartzToW2p v)
    ((v.smooth ⊤).of_le (by simp)).contDiffOn (by
      simpa only [Opens.coe_top, Measure.restrict_univ] using value_schwartzToW2p_ae v)
  simp only [Opens.coe_top, Measure.restrict_univ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at hw2_le
  have h0_eq : lpNorm (iteratedFDeriv ℝ 0 (v : E → ℝ)) 2 volume = ‖v.toLp 2 volume‖ := by
    have hm0 : MemLp (iteratedFDeriv ℝ 0 (v : E → ℝ)) 2 volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (memLp_schwartz_top v).2.2 0 (by omega)
    rw [← toReal_eLpNorm, Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae hm0.aestronglyMeasurable
      (Lp.aestronglyMeasurable _) (by
        filter_upwards [v.coeFn_toLp 2 volume] with x hx
        rw [norm_iteratedFDeriv_zero, hx]))
  have h1_eq : lpNorm (iteratedFDeriv ℝ 1 (v : E → ℝ)) 2 volume =
      ‖W1p.gradient (schwartzToW1p v)‖ := by
    have hm1 : MemLp (iteratedFDeriv ℝ 1 (v : E → ℝ)) 2 volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (memLp_schwartz_top v).2.2 1 (by omega)
    rw [← toReal_eLpNorm, Lp.norm_def]
    refine congrArg ENNReal.toReal ?_
    have hae : (fun x ↦ ‖iteratedFDeriv ℝ 1 (v : E → ℝ) x‖) =ᵐ[volume]
        fun x ↦ ‖(W1p.gradient (schwartzToW1p v) : E → _) x‖ := by
      filter_upwards [gradient_schwartzToW1p_ae v] with x hx
      rw [norm_iteratedFDeriv_one, hx, ← TauCeti.norm_gradient_eq_norm_fderiv]
    have hg_m : AEStronglyMeasurable (W1p.gradient (schwartzToW1p v) : E → _) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.aestronglyMeasurable (W1p.gradient (schwartzToW1p v))
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      eLpNorm_congr_norm_ae hm1.aestronglyMeasurable hg_m hae
  rw [h0_eq, h1_eq] at hw2_le
  have hg_le1 : ‖W1p.gradient (schwartzToW1p v)‖ ≤ ‖f.toLp 2 volume‖ :=
    hg_le.trans (mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hμ)))
  calc ‖schwartzToW2p v‖
      ≤ ‖v.toLp 2 volume‖ + ‖W1p.gradient (schwartzToW1p v)‖ +
          lpNorm (iteratedFDeriv ℝ 2 (v : E → ℝ)) 2 volume := hw2_le
    _ ≤ ‖f.toLp 2 volume‖ + ‖f.toLp 2 volume‖ +
          Real.sqrt (Module.finrank ℝ E + 1) * (2 * ‖f.toLp 2 volume‖) := by
        gcongr
    _ ≤ (3 + Real.sqrt (Module.finrank ℝ E + 1) * 2) * ‖f.toLp 2 volume‖ := by
        linarith [norm_nonneg (f.toLp 2 volume)]

private lemma schwartzToW1p_add {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (f g : 𝓢(E, ℝ)) :
    schwartzToW1p (f + g) = schwartzToW1p f + schwartzToW1p g := by
  refine W1p.ext_value (Lp.ext ?_)
  have h1 := value_schwartzToW1p_ae (f + g)
  have h2 := value_schwartzToW1p_ae f
  have h3 := value_schwartzToW1p_ae g
  have hsum : (W1p.value (schwartzToW1p f + schwartzToW1p g) : E → ℝ) =ᵐ[volume]
      fun x ↦ f x + g x := by
    rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
    have hadd : (⇑(W1p.value (schwartzToW1p f) + W1p.value (schwartzToW1p g)) :
        E → ℝ) =ᵐ[volume]
        ⇑(W1p.value (schwartzToW1p f)) + ⇑(W1p.value (schwartzToW1p g)) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_add (W1p.value (schwartzToW1p f)) (W1p.value (schwartzToW1p g))
    filter_upwards [hadd, h2, h3] with x hx hfx hgx
    rw [hx, Pi.add_apply, hfx, hgx]
  simpa only [Opens.coe_top, Measure.restrict_univ] using h1.trans hsum.symm

private lemma schwartzToW1p_smul {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (c : ℝ) (f : 𝓢(E, ℝ)) :
    schwartzToW1p (c • f) = c • schwartzToW1p f := by
  refine W1p.ext_value (Lp.ext ?_)
  have h1 := value_schwartzToW1p_ae (c • f)
  have h2 := value_schwartzToW1p_ae f
  have hsmul : (W1p.value (c • schwartzToW1p f) : E → ℝ) =ᵐ[volume]
      fun x ↦ c * f x := by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    have hc : (⇑(c • W1p.value (schwartzToW1p f)) : E → ℝ) =ᵐ[volume]
        c • ⇑(W1p.value (schwartzToW1p f)) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_smul c (W1p.value (schwartzToW1p f))
    filter_upwards [hc, h2] with x hx hfx
    rw [hx, Pi.smul_apply, smul_eq_mul, hfx]
  simpa only [Opens.coe_top, Measure.restrict_univ] using h1.trans hsmul.symm

private lemma top_restrict_eq_volume {E : Type*} [TopologicalSpace E] [MeasureSpace E] :
    (volume : Measure E) = volume.restrict ((⊤ : Opens E) : Set E) := by simp

private def schwartzToLpTop {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] :
    𝓢(E, ℝ) →ₗ[ℝ] Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E)) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) (top_restrict_eq_volume (E := E))).toLinearMap.comp
    (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure E)).toLinearMap

private lemma norm_schwartzToLpTop {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (f : 𝓢(E, ℝ)) :
    ‖schwartzToLpTop f‖ = ‖f.toLp 2 volume‖ := by
  change ‖TauCeti.castLpₗᵢ (𝕜 := ℝ) (top_restrict_eq_volume (E := E))
    (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure E) f)‖ = _
  rw [LinearIsometryEquiv.norm_map, SchwartzMap.toLpCLM_apply]

private lemma denseRange_schwartzToLpTop {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] :
    DenseRange (schwartzToLpTop (E := E)) := by
  have hL : Continuous (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      (top_restrict_eq_volume (E := E))) :=
    (TauCeti.castLpₗᵢ (𝕜 := ℝ) _).continuous
  have hS := (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
    (top_restrict_eq_volume (E := E))).surjective
  exact hS.denseRange.comp
    (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℝ) (μ := volume) ENNReal.ofNat_ne_top) hL

private def laplacianResolventW22 {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : ℝ) :
    Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E)) →L[ℝ]
      Wkp (volume : Measure E) ⊤ 2 2 :=
  let F : 𝓢(E, ℝ) →ₗ[ℝ] Wkp (volume : Measure E) ⊤ 2 2 :=
    { toFun := fun f ↦ schwartzToW2p (SchwartzMap.laplacianResolvent μ f)
      map_add' := fun f g ↦ by simp [map_add, schwartzToW2p_add]
      map_smul' := fun c f ↦ by simp [map_smul, schwartzToW2p_smul] }
  F.extendOfNorm (schwartzToLpTop (E := E))

private def laplacianResolventW12 {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : ℝ) :
    Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E)) →L[ℝ]
      W1p (volume : Measure E) ⊤ 2 :=
  let F : 𝓢(E, ℝ) →ₗ[ℝ] W1p (volume : Measure E) ⊤ 2 :=
    { toFun := fun f ↦ schwartzToW1p (SchwartzMap.laplacianResolvent μ f)
      map_add' := fun f g ↦ by simp [map_add, schwartzToW1p_add]
      map_smul' := fun c f ↦ by simp [map_smul, schwartzToW1p_smul] }
  F.extendOfNorm (schwartzToLpTop (E := E))

private lemma laplacianResolventW12_eq_lowerOrder {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : ℝ} (hμ : 1 ≤ μ) (f : Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E))) :
    Wkp.lowerOrder 1 (laplacianResolventW22 μ f) = laplacianResolventW12 μ f := by
  let A : Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E)) →L[ℝ]
      W1p (volume : Measure E) ⊤ 2 :=
    (Wkp.lowerOrderL (mu := volume) (Omega := (⊤ : Opens E)) (p := 2) 1).comp
      (laplacianResolventW22 μ)
  have heq : A = laplacianResolventW12 μ := by
    refine DFunLike.coe_injective (denseRange_schwartzToLpTop.equalizer A.continuous
      (laplacianResolventW12 μ).continuous (funext fun g ↦ ?_))
    have hbd2 : ∃ C, ∀ φ : 𝓢(E, ℝ),
        ‖schwartzToW2p (SchwartzMap.laplacianResolvent μ φ)‖ ≤ C * ‖schwartzToLpTop φ‖ :=
      ⟨3 + Real.sqrt (Module.finrank ℝ E + 1) * 2, fun φ ↦ by
        rw [norm_schwartzToLpTop]; exact (norm_laplacianResolvent_wkp_le hμ φ).2.2⟩
    have hbd1 : ∃ C, ∀ φ : 𝓢(E, ℝ),
        ‖schwartzToW1p (SchwartzMap.laplacianResolvent μ φ)‖ ≤ C * ‖schwartzToLpTop φ‖ :=
      ⟨1, fun φ ↦ by
        rw [norm_schwartzToLpTop, one_mul]; exact (norm_laplacianResolvent_wkp_le hμ φ).1⟩
    have h2 : laplacianResolventW22 μ (schwartzToLpTop g) =
        schwartzToW2p (SchwartzMap.laplacianResolvent μ g) :=
      LinearMap.extendOfNorm_eq denseRange_schwartzToLpTop hbd2 g
    have h1 : laplacianResolventW12 μ (schwartzToLpTop g) =
        schwartzToW1p (SchwartzMap.laplacianResolvent μ g) :=
      LinearMap.extendOfNorm_eq denseRange_schwartzToLpTop hbd1 g
    change Wkp.lowerOrderL 1 (laplacianResolventW22 μ (schwartzToLpTop g)) =
      laplacianResolventW12 μ (schwartzToLpTop g)
    rw [h2, h1]
    refine W1p.ext_value (Lp.ext ?_)
    have h1v : (W1p.value (Wkp.lowerOrderL 1
        (schwartzToW2p (SchwartzMap.laplacianResolvent μ g))) : E → ℝ) =ᵐ[volume]
        SchwartzMap.laplacianResolvent μ g := by
      rw [Wkp.lowerOrderL_apply, Wkp.value_lowerOrder_one]
      exact value_schwartzToW2p_ae _
    have h2v := value_schwartzToW1p_ae (SchwartzMap.laplacianResolvent μ g)
    simpa only [Opens.coe_top, Measure.restrict_univ] using h1v.trans h2v.symm
  rw [← Wkp.lowerOrderL_apply]
  exact congrFun (congrArg DFunLike.coe heq) f

private lemma norm_gradient_laplacianResolventW12_le {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : ℝ} (hμ : 1 ≤ μ) (f : Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E))) :
    ‖W1p.gradient (laplacianResolventW12 μ f)‖ ≤ (Real.sqrt μ)⁻¹ * ‖f‖ := by
  let T : Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E)) →L[ℝ]
      Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E)) :=
    W1p.gradientL.comp (laplacianResolventW12 μ)
  have hbd1 : ∀ φ : 𝓢(E, ℝ),
      ‖schwartzToW1p (SchwartzMap.laplacianResolvent μ φ)‖ ≤ 1 * ‖schwartzToLpTop φ‖ :=
    fun φ ↦ by rw [norm_schwartzToLpTop, one_mul]; exact (norm_laplacianResolvent_wkp_le hμ φ).1
  have hT_le : ‖T‖ ≤ (Real.sqrt μ)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    refine isClosed_property denseRange_schwartzToLpTop
      (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)) fun φ ↦ ?_
    dsimp only [T, ContinuousLinearMap.comp_apply, laplacianResolventW12]
    rw [LinearMap.extendOfNorm_eq denseRange_schwartzToLpTop ⟨1, hbd1⟩, W1p.gradientL_apply,
      norm_schwartzToLpTop]
    exact (norm_laplacianResolvent_wkp_le hμ φ).2.1
  rw [← W1p.gradientL_apply]
  exact (T.le_opNorm f).trans (mul_le_mul_of_nonneg_right hT_le (norm_nonneg f))

private lemma laplacianResolventW22_pde_ae {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : ℝ} (hμ : 1 ≤ μ) (f : Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E))) :
    (fun x : E ↦ -LinearMap.trace ℝ E
        (Wkp.iteratedGradient 1 (laplacianResolventW22 μ f) x) +
        μ * Wkp.value 2 (laplacianResolventW22 μ f) x) =ᵐ[volume] (f : E → ℝ) := by
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  let L : Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E)) →L[ℝ]
      Lp ℝ 2 (volume.restrict ((⊤ : Opens E) : Set E)) :=
    (-((traceCLM ℝ E).compLpL 2 _).comp
      (Wkp.iteratedGradientL (mu := volume) (Omega := (⊤ : Opens E)) (p := 2) 1)).comp
      (laplacianResolventW22 μ) +
      μ • (Wkp.valueL (mu := volume) (Omega := (⊤ : Opens E)) (p := 2) 2).comp
        (laplacianResolventW22 μ)
  have hL_id : L = ContinuousLinearMap.id ℝ _ := by
    refine DFunLike.coe_injective (denseRange_schwartzToLpTop.equalizer L.continuous
      continuous_id (funext fun g ↦ ?_))
    have hbd2 : ∃ C, ∀ φ : 𝓢(E, ℝ),
        ‖schwartzToW2p (SchwartzMap.laplacianResolvent μ φ)‖ ≤ C * ‖schwartzToLpTop φ‖ :=
      ⟨3 + Real.sqrt (Module.finrank ℝ E + 1) * 2, fun φ ↦ by
        rw [norm_schwartzToLpTop]; exact (norm_laplacianResolvent_wkp_le hμ φ).2.2⟩
    refine Lp.ext ?_
    set v := SchwartzMap.laplacianResolvent μ g
    have hv_eq : laplacianResolventW22 μ (schwartzToLpTop g) = schwartzToW2p v :=
      LinearMap.extendOfNorm_eq denseRange_schwartzToLpTop hbd2 g
    have hval_ae : (Wkp.value 2 (schwartzToW2p v) : E → ℝ) =ᵐ[volume] (v : E → ℝ) :=
      value_schwartzToW2p_ae v
    have htr_ae : ((traceCLM ℝ E).compLpL 2 (volume.restrict ((⊤ : Opens E) : Set E))
        (Wkp.iteratedGradient 1 (schwartzToW2p v)) : E → ℝ) =ᵐ[volume] Δ (v : E → ℝ) := by
      have hc := (traceCLM ℝ E).coeFn_compLpL (Wkp.iteratedGradient 1 (schwartzToW2p v))
      have hv2 : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (v : E → ℝ) :=
        (v.smooth ⊤).of_le (by simp)
      have hit := Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 (schwartzToW2p v) hv2.contDiffOn
        (by simpa only [Opens.coe_top, Measure.restrict_univ] using hval_ae)
      simp only [Opens.coe_top, Measure.restrict_univ] at hc hit ⊢
      filter_upwards [hc, hit] with x hcx hitx
      rw [hcx, hitx, traceCLM_apply, ← laplacian_eq_trace_iteratedGradientChain_one]
    have hL_coe : (L (schwartzToLpTop g) : E → ℝ) =ᵐ[volume]
        fun x ↦ -Δ (v : E → ℝ) x + μ * v x := by
      have hsub : (L (schwartzToLpTop g) : E → ℝ) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)]
          fun x ↦ -((traceCLM ℝ E).compLpL 2 (volume.restrict ((⊤ : Opens E) : Set E))
            (Wkp.iteratedGradient 1 (schwartzToW2p v)) x) +
            μ * (Wkp.value 2 (schwartzToW2p v) x) := by
        have hadd := Lp.coeFn_add
          (-((traceCLM ℝ E).compLpL 2 (volume.restrict ((⊤ : Opens E) : Set E))
            (Wkp.iteratedGradient 1 (schwartzToW2p v))))
          (μ • Wkp.valueL 2 (schwartzToW2p v))
        have hneg := Lp.coeFn_neg
          ((traceCLM ℝ E).compLpL 2 (volume.restrict ((⊤ : Opens E) : Set E))
            (Wkp.iteratedGradient 1 (schwartzToW2p v)))
        have hsm := Lp.coeFn_smul μ (Wkp.valueL 2 (schwartzToW2p v))
        dsimp only [L]
        rw [add_apply, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.comp_apply,
          hv_eq, Wkp.iteratedGradientL_apply, smul_apply, ContinuousLinearMap.comp_apply, hv_eq]
        filter_upwards [hadd, hneg, hsm] with x ha hn hs
        rw [ha, Pi.add_apply, hn, Pi.neg_apply, hs, Pi.smul_apply, smul_eq_mul, Wkp.valueL_apply]
      simp only [Opens.coe_top, Measure.restrict_univ] at hsub
      filter_upwards [hsub, htr_ae, hval_ae] with x hx1 hx2 hx3
      simp only [Opens.coe_top] at hx2
      rw [hx1, hx2, hx3]
    have hSch : (schwartzToLpTop g : E → ℝ) =ᵐ[volume] (g : E → ℝ) := by
      have hg0 := g.coeFn_toLp 2 (volume : Measure E)
      filter_upwards [hg0] with x hx
      change (TauCeti.castLpₗᵢ (𝕜 := ℝ) (top_restrict_eq_volume (E := E))
        (g.toLp 2 volume) : E → ℝ) x = g x
      rw [TauCeti.coeFn_castLpₗᵢ, hx]
    have hEq := SchwartzMap.neg_laplacian_laplacianResolvent_add_smul hμ_pos g
    simp only [Opens.coe_top, Measure.restrict_univ] at hL_coe ⊢
    filter_upwards [hL_coe, hSch] with x hx1 hx2
    have hpx := congrArg (fun s : 𝓢(E, ℝ) ↦ s x) hEq
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, SchwartzMap.laplacian_apply] at hpx
    dsimp only [Function.comp_apply]
    rw [ContinuousLinearMap.id_apply, hx1, show -Δ (v : E → ℝ) x + μ * v x = g x from hpx, ← hx2]
  have hLf : L f = f := congrFun (congrArg DFunLike.coe hL_id) f
  have hL_coe : (L f : E → ℝ) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)]
      fun x ↦ -LinearMap.trace ℝ E (Wkp.iteratedGradient 1 (laplacianResolventW22 μ f) x) +
        μ * Wkp.value 2 (laplacianResolventW22 μ f) x := by
    have hadd := Lp.coeFn_add
      (-((traceCLM ℝ E).compLpL 2 (volume.restrict ((⊤ : Opens E) : Set E))
        (Wkp.iteratedGradient 1 (laplacianResolventW22 μ f))))
      (μ • Wkp.valueL 2 (laplacianResolventW22 μ f))
    have hneg := Lp.coeFn_neg
      ((traceCLM ℝ E).compLpL 2 (volume.restrict ((⊤ : Opens E) : Set E))
        (Wkp.iteratedGradient 1 (laplacianResolventW22 μ f)))
    have hsm := Lp.coeFn_smul μ (Wkp.valueL 2 (laplacianResolventW22 μ f))
    have hc : ((traceCLM ℝ E).compLpL 2 (volume.restrict ((⊤ : Opens E) : Set E))
        (Wkp.iteratedGradient 1 (laplacianResolventW22 μ f)) : E → _) =ᵐ[
          volume.restrict ((⊤ : Opens E) : Set E)]
        fun x ↦ LinearMap.trace ℝ E (Wkp.iteratedGradient 1 (laplacianResolventW22 μ f) x) := by
      have hc0 :=
        (traceCLM ℝ E).coeFn_compLpL (Wkp.iteratedGradient 1 (laplacianResolventW22 μ f))
      filter_upwards [hc0] with x hx
      rw [hx, traceCLM_apply]
    dsimp only [L]
    rw [add_apply, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.comp_apply,
      Wkp.iteratedGradientL_apply, smul_apply, ContinuousLinearMap.comp_apply]
    filter_upwards [hadd, hneg, hsm, hc] with x ha hn hs hcx
    rw [ha, Pi.add_apply, hn, Pi.neg_apply, hs, Pi.smul_apply, smul_eq_mul, Wkp.valueL_apply, hcx]
  simp only [Opens.coe_top, Measure.restrict_univ] at hL_coe
  exact hL_coe.symm.trans (by rw [hLf])

private lemma norm_coulombHardy_div_le_half {N M : ℕ} (Z : Fin M → ℝ) :
    Real.sqrt (coulombHardyConst N Z) * (Real.sqrt (4 * coulombHardyConst N Z + 2))⁻¹ ≤ 1 / 2 := by
  have hC : 0 ≤ coulombHardyConst N Z := coulombHardyConst_nonneg N Z
  have hμ : 0 < 4 * coulombHardyConst N Z + 2 := by linarith
  rw [← Real.sqrt_inv, ← Real.sqrt_mul hC]
  have hq : coulombHardyConst N Z * (4 * coulombHardyConst N Z + 2)⁻¹ ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [mul_inv_le_iff₀ hμ]; linarith
  have h2 : Real.sqrt ((1 / 2 : ℝ) ^ 2) = 1 / 2 := Real.sqrt_sq (by norm_num)
  exact (Real.sqrt_le_sqrt hq).trans_eq h2

private def coulombVopFun {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (w : W1p (volume : Measure (Config N)) ⊤ 2) :
    Lp ℝ 2 (volume.restrict ((⊤ : Opens (Config N)) : Set (Config N))) :=
  TauCeti.castLpₗᵢ (𝕜 := ℝ) (top_restrict_eq_volume (E := Config N))
    ((memLp_coulombPotential_mul_w1p R Z w).toLp _)

private lemma coulombVopFun_add {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (u v : W1p (volume : Measure (Config N)) ⊤ 2) :
    coulombVopFun R Z (u + v) = coulombVopFun R Z u + coulombVopFun R Z v := by
  refine Lp.ext ?_
  have h1 := (memLp_coulombPotential_mul_w1p R Z (u + v)).coeFn_toLp
  have h2 := (memLp_coulombPotential_mul_w1p R Z u).coeFn_toLp
  have h3 := (memLp_coulombPotential_mul_w1p R Z v).coeFn_toLp
  have hval : (W1p.value (u + v) : Config N → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value u x + W1p.value v x := by
    rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
    have hadd0 := Lp.coeFn_add (W1p.value u) (W1p.value v)
    simp only [Opens.coe_top, Measure.restrict_univ] at hadd0
    exact hadd0
  have hadd := Lp.coeFn_add (coulombVopFun R Z u) (coulombVopFun R Z v)
  simp only [Opens.coe_top, Measure.restrict_univ] at hadd ⊢
  filter_upwards [h1, h2, h3, hval, hadd] with x hx1 hx2 hx3 hxv hxa
  dsimp only [coulombVopFun] at hxa ⊢
  rw [TauCeti.coeFn_castLpₗᵢ, hx1, hxa, Pi.add_apply, TauCeti.coeFn_castLpₗᵢ,
    TauCeti.coeFn_castLpₗᵢ, hx2, hx3, hxv]
  ring

private lemma coulombVopFun_smul {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (c : ℝ) (u : W1p (volume : Measure (Config N)) ⊤ 2) :
    coulombVopFun R Z (c • u) = c • coulombVopFun R Z u := by
  refine Lp.ext ?_
  have h1 := (memLp_coulombPotential_mul_w1p R Z (c • u)).coeFn_toLp
  have h2 := (memLp_coulombPotential_mul_w1p R Z u).coeFn_toLp
  have hval : (W1p.value (c • u) : Config N → ℝ) =ᵐ[volume] fun x ↦ c * W1p.value u x := by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    have hsm0 := Lp.coeFn_smul c (W1p.value u)
    simp only [Opens.coe_top, Measure.restrict_univ] at hsm0
    exact hsm0
  have hsm := Lp.coeFn_smul c (coulombVopFun R Z u)
  simp only [Opens.coe_top, Measure.restrict_univ] at hsm ⊢
  filter_upwards [h1, h2, hval, hsm] with x hx1 hx2 hxv hxs
  dsimp only [coulombVopFun] at hxs ⊢
  rw [TauCeti.coeFn_castLpₗᵢ, hx1, hxs, Pi.smul_apply, smul_eq_mul,
    TauCeti.coeFn_castLpₗᵢ, hx2, hxv]
  ring

private def coulombVop {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) :
    W1p (volume : Measure (Config N)) ⊤ 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict ((⊤ : Opens (Config N)) : Set (Config N))) :=
  LinearMap.mkContinuous
    { toFun := coulombVopFun R Z
      map_add' := coulombVopFun_add R Z
      map_smul' := coulombVopFun_smul R Z }
    (Real.sqrt (coulombHardyConst N Z)) fun w ↦ by
      change ‖coulombVopFun R Z w‖ ≤ _
      dsimp only [coulombVopFun]
      rw [LinearIsometryEquiv.norm_map]
      have hbd : ‖(memLp_coulombPotential_mul_w1p R Z w).toLp _‖ ≤
          Real.sqrt (coulombHardyConst N Z) * ‖W1p.gradient w‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
          mul_pow, Real.sq_sqrt (coulombHardyConst_nonneg N Z),
          lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
        simp only [Opens.coe_top, Measure.restrict_univ]
        have hsq : (∫ x, ‖((memLp_coulombPotential_mul_w1p R Z w).toLp _) x‖ ^ 2) =
            ∫ x, (coulombPotential R Z x) ^ 2 * (W1p.value w x) ^ 2 :=
          integral_congr_ae ((memLp_coulombPotential_mul_w1p R Z w).coeFn_toLp.mono fun x hx ↦ by
            dsimp only; rw [hx, Real.norm_eq_abs, sq_abs, mul_pow])
        rw [hsq]
        exact (coulombPotential_sq_mul_le_gradient_sq R Z w).2
      exact hbd.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le w) (Real.sqrt_nonneg _))

private lemma coulombVop_apply_ae {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (w : W1p (volume : Measure (Config N)) ⊤ 2) :
    (coulombVop R Z w : Config N → ℝ) =ᵐ[volume]
      fun x ↦ coulombPotential R Z x * W1p.value w x := by
  have h1 := (memLp_coulombPotential_mul_w1p R Z w).coeFn_toLp
  filter_upwards [h1] with x hx
  change (coulombVopFun R Z w : Config N → ℝ) x = _
  dsimp only [coulombVopFun]
  rw [TauCeti.coeFn_castLpₗᵢ, hx]

private lemma norm_coulombVop_le {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (w : W1p (volume : Measure (Config N)) ⊤ 2) :
    ‖coulombVop R Z w‖ ≤ Real.sqrt (coulombHardyConst N Z) * ‖W1p.gradient w‖ := by
  change ‖TauCeti.castLpₗᵢ (𝕜 := ℝ) (top_restrict_eq_volume (E := Config N))
    ((memLp_coulombPotential_mul_w1p R Z w).toLp _)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt (coulombHardyConst_nonneg N Z),
    lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
  simp only [Opens.coe_top, Measure.restrict_univ]
  have hsq : (∫ x, ‖((memLp_coulombPotential_mul_w1p R Z w).toLp _) x‖ ^ 2) =
      ∫ x, (coulombPotential R Z x) ^ 2 * (W1p.value w x) ^ 2 :=
    integral_congr_ae ((memLp_coulombPotential_mul_w1p R Z w).coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx, Real.norm_eq_abs, sq_abs, mul_pow])
  rw [hsq]
  exact (coulombPotential_sq_mul_le_gradient_sq R Z w).2

private lemma exists_fixedPoint_add_coulombVop_comp {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (g : Lp ℝ 2 (volume.restrict ((⊤ : Opens (Config N)) : Set (Config N)))) :
    let μ : ℝ := 4 * coulombHardyConst N Z + 2
    ∃ f : Lp ℝ 2 (volume.restrict ((⊤ : Opens (Config N)) : Set (Config N))),
      f + coulombVop R Z (laplacianResolventW12 μ f) = g := by
  intro μ
  have hμ : 1 ≤ μ := by have := coulombHardyConst_nonneg N Z; dsimp [μ]; linarith
  let L2 := Lp ℝ 2 (volume.restrict ((⊤ : Opens (Config N)) : Set (Config N)))
  let T : L2 →L[ℝ] L2 := (coulombVop R Z).comp (laplacianResolventW12 μ)
  have hT_le : ‖T‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_
    calc ‖T f‖ ≤ Real.sqrt (coulombHardyConst N Z) *
          ‖W1p.gradient (laplacianResolventW12 μ f)‖ := norm_coulombVop_le R Z _
      _ ≤ Real.sqrt (coulombHardyConst N Z) * ((Real.sqrt μ)⁻¹ * ‖f‖) :=
          mul_le_mul_of_nonneg_left (norm_gradient_laplacianResolventW12_le hμ f)
            (Real.sqrt_nonneg _)
      _ = (Real.sqrt (coulombHardyConst N Z) * (Real.sqrt μ)⁻¹) * ‖f‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖f‖ := mul_le_mul_of_nonneg_right (norm_coulombHardy_div_le_half Z)
          (norm_nonneg _)
  let Φ : L2 → L2 := fun y ↦ g - T y
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, show Φ y₁ - Φ y₂ = T (y₂ - y₁) by simp [Φ, map_sub]]
    calc ‖T (y₂ - y₁)‖ ≤ ‖T‖ * ‖y₂ - y₁‖ := T.le_opNorm _
      _ ≤ (1 / 2 : ℝ) * ‖y₂ - y₁‖ := mul_le_mul_of_nonneg_right hT_le (norm_nonneg _)
      _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖y₁ - y₂‖ := by rw [norm_sub_rev]; norm_num
  refine ⟨hcontr.fixedPoint Φ, ?_⟩
  have hfix : g - T (hcontr.fixedPoint Φ) = hcontr.fixedPoint Φ := hcontr.fixedPoint_isFixedPt
  dsimp only [T] at hfix
  exact (eq_add_of_sub_eq hfix).symm

private lemma memLp_coulombPotential_mul_compact {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) {φ : Config N → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    MemLp (fun x : Config N ↦ coulombPotential R Z x * φ x) 2 volume := by
  obtain ⟨C₀, hC₀⟩ := hφc.exists_bound_of_continuousOn hφ.continuousOn
  let C : ℝ := max C₀ 0
  have hC : ∀ x ∈ tsupport φ, ‖φ x‖ ≤ C := fun x hx ↦ (hC₀ x hx).trans (le_max_left _ _)
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hV := memLp_coulombPotential_isCompact (N := N) R Z hφc
  have hm : AEStronglyMeasurable (fun x : Config N ↦ coulombPotential R Z x * φ x) volume :=
    ((locallyIntegrable_coulombPotential N R Z).aestronglyMeasurable.mul hφ.aestronglyMeasurable)
  let g : Config N → ℝ := (tsupport φ).indicator (fun x ↦ C * |coulombPotential R Z x|)
  have hg : MemLp g 2 volume := by
    rw [memLp_indicator_iff_restrict (isClosed_tsupport φ).measurableSet.nullMeasurableSet]
    exact hV.abs.const_mul C
  refine hg.mono' hm (ae_of_all _ fun x ↦ ?_)
  dsimp only [g]
  by_cases hx : x ∈ tsupport φ
  · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
    calc |coulombPotential R Z x| * |φ x| ≤ |coulombPotential R Z x| * C :=
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC x hx) (abs_nonneg _)
      _ = C * |coulombPotential R Z x| := mul_comm _ _
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero, norm_zero]

private lemma integral_mul_cutoff_resolvent_eq_zero {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) {μ : ℝ} (hμ_pos : 0 < μ)
    {d : Config N → ℝ} (hd_re : MemLp d 2 volume)
    (hd_eig : IsWeakCoulombEigenfunction R Z (-μ) (fun x ↦ (d x : ℂ)))
    (g : 𝓢(Config N, ℝ))
    (hOp_Lp : MemLp (fun x ↦ g x + coulombPotential R Z x *
      SchwartzMap.laplacianResolvent μ g x) 2 volume) :
    ∫ x : Config N, d x * (g x + coulombPotential R Z x *
      SchwartzMap.laplacianResolvent μ g x) = 0 := by
  set v := SchwartzMap.laplacianResolvent μ g
  have hv_Eq : ∀ x, g x = -Δ (v : Config N → ℝ) x + μ * v x := fun x ↦ by
    have h := congrArg (fun s : 𝓢(Config N, ℝ) ↦ s x)
      (SchwartzMap.neg_laplacian_laplacianResolvent_add_smul hμ_pos g)
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, SchwartzMap.laplacian_apply] at h
    exact h.symm
  obtain ⟨C₀, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := Config N)
  have hC₀_nn : 0 ≤ C₀ := by
    obtain ⟨χ, -, -, -, -, hχg, -, -⟩ := hcut 1 zero_lt_one
    linarith [norm_nonneg (fderiv ℝ χ 0), hχg 0]
  let χ : ℕ → Config N → ℝ := fun k ↦ Classical.choose (hcut ((k : ℝ) + 1) (by positivity))
  have hχ_spec : ∀ k : ℕ, ContDiff ℝ ∞ (χ k) ∧ HasCompactSupport (χ k) ∧
      (∀ x, ‖x‖ < (k : ℝ) + 1 → χ k =ᶠ[𝓝 x] fun _ ↦ 1) ∧
      (∀ x, 2 * ((k : ℝ) + 1) < ‖x‖ → χ k =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      (∀ x, ‖fderiv ℝ (χ k) x‖ ≤ C₀ / ((k : ℝ) + 1)) ∧
      (∀ x, ‖Δ (χ k) x‖ ≤ C₀ / ((k : ℝ) + 1) ^ 2) ∧
      ∀ x, χ k x ∈ Set.Icc (0 : ℝ) 1 :=
    fun k ↦ Classical.choose_spec (hcut ((k : ℝ) + 1) (by positivity))
  let h : Config N → ℝ := fun x ↦ g x + coulombPotential R Z x * v x
  let err : ℕ → ℝ := fun k ↦ 4 * (
    (∫ x : Config N, ((1 - χ k x) * g x) ^ 2) +
    4 * (C₀ / ((k : ℝ) + 1)) ^ 2 * (∫ x : Config N, ‖∇ (v : Config N → ℝ) x‖ ^ 2) +
    (C₀ / ((k : ℝ) + 1) ^ 2) ^ 2 * (∫ x : Config N, (v x) ^ 2) +
    2 * coulombHardyConst N Z * ((∫ x : Config N, (1 - χ k x) ^ 2 * ‖∇ (v : Config N → ℝ) x‖ ^ 2) +
      (C₀ / ((k : ℝ) + 1)) ^ 2 * (∫ x : Config N, (v x) ^ 2)))
  have herr_bound : ∀ k : ℕ, ‖∫ x : Config N, d x * h x‖ ≤
      ‖hd_re.toLp d‖ * Real.sqrt (err k) := by
    intro k
    obtain ⟨hχ, hχc, -, -, hχg, hχΔ, hχr⟩ := hχ_spec k
    let φ : Config N → ℝ := fun x ↦ χ k x * v x
    have hφ_cd : ContDiff ℝ ∞ φ := hχ.mul (v.smooth ⊤)
    have hφ_cs : HasCompactSupport φ := hχc.mul_right
    have hφ_mem : MemLp φ 2 volume := hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs
    have hφ_2 : ContDiff ℝ 2 φ := hφ_cd.of_le (by simp)
    have hΔφ_mem : MemLp (fun x ↦ -Δ φ x) 2 volume :=
      hφ_2.continuous_laplacian.neg.memLp_of_hasCompactSupport hφ_cs.laplacian.neg
    have hVφ_mem : MemLp (fun x ↦ coulombPotential R Z x * φ x) 2 volume :=
      memLp_coulombPotential_mul_compact R Z hφ_cd.continuous hφ_cs
    let hk : Config N → ℝ := fun x ↦ -Δ φ x + μ * φ x + coulombPotential R Z x * φ x
    have hhk_mem : MemLp hk 2 volume := (hΔφ_mem.add (hφ_mem.const_mul μ)).add hVφ_mem
    have hhk_zero : ∫ x : Config N, d x * hk x = 0 := by
      have hEq := ((isWeakCoulombEigenfunction_iff_real R Z (-μ) _).mp hd_eig).2 φ hφ_cd hφ_cs
      have hI1 : Integrable (fun x : Config N ↦ d x * (-Δ φ x)) volume :=
        hd_re.integrable_mul hΔφ_mem
      have hI2 : Integrable (fun x : Config N ↦ d x * (coulombPotential R Z x * φ x)) volume :=
        hd_re.integrable_mul hVφ_mem
      have hI3 : Integrable (fun x : Config N ↦ d x * φ x) volume :=
        hd_re.integrable_mul hφ_mem
      have hc1 := Complex.ofRealCLM.integral_comp_comm hI1
      have hc2 := Complex.ofRealCLM.integral_comp_comm hI2
      have hc3 := Complex.ofRealCLM.integral_comp_comm hI3
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_neg] at hc1 hc2 hc3
      have hI2' : (∫ x : Config N, (coulombPotential R Z x : ℂ) * (d x : ℂ) * (φ x : ℂ)) =
          ((∫ x : Config N, d x * (coulombPotential R Z x * φ x) : ℝ) : ℂ) := by
        rw [← hc2]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      rw [hc1, hI2', hc3, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_inj] at hEq
      have hadd1 := integral_add (hI1.add (hI3.const_mul μ)) hI2
      have hadd2 := integral_add hI1 (hI3.const_mul μ)
      simp only [Pi.add_apply] at hadd1 hadd2
      have hsum : (∫ x : Config N, d x * hk x) =
          (∫ x : Config N, d x * (-Δ φ x)) + μ * (∫ x : Config N, d x * φ x) +
            ∫ x : Config N, d x * (coulombPotential R Z x * φ x) := by
        rw [show (fun x : Config N ↦ d x * hk x) = (fun x ↦ (d x * (-Δ φ x) + μ * (d x * φ x)) +
              d x * (coulombPotential R Z x * φ x)) from funext fun x ↦ by dsimp [hk]; ring,
          hadd1, hadd2, integral_const_mul]
      rw [hsum]; linarith
    have hdiff_mem : MemLp (fun x ↦ h x - hk x) 2 volume := hOp_Lp.sub hhk_mem
    have h_inner_diff : ∫ x : Config N, d x * h x =
        ⟪hd_re.toLp d, hdiff_mem.toLp _⟫_ℝ := by
      have his := integral_sub (hd_re.integrable_mul hOp_Lp) (hd_re.integrable_mul hhk_mem)
      simp only [Pi.mul_apply] at his
      have hint_eq : ∫ x : Config N, d x * h x = ∫ x : Config N, d x * (h x - hk x) := by
        rw [← sub_zero (∫ x, d x * h x), ← hhk_zero, ← his]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
      rw [hint_eq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hd_re.coeFn_toLp, hdiff_mem.coeFn_toLp] with x hdx hdiffx
      rw [hdx, hdiffx, RCLike.inner_apply, conj_trivial, mul_comm]
    have hcs : ‖∫ x : Config N, d x * h x‖ ≤ ‖hd_re.toLp d‖ * ‖hdiff_mem.toLp _‖ := by
      rw [h_inner_diff, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
    refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have hnorm_sq : ‖hdiff_mem.toLp _‖ ^ 2 = ∫ x : Config N, (h x - hk x) ^ 2 := by
      rw [lp_norm_sq_eq_integral]
      exact integral_congr_ae (hdiff_mem.coeFn_toLp.mono fun x hx ↦ by
        dsimp only; rw [hx, Real.norm_eq_abs, sq_abs])
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
    refine Real.sqrt_le_sqrt ?_
    have h1χ_cd : ContDiff ℝ ∞ (fun x ↦ 1 - χ k x) := contDiff_const.sub hχ
    have h1χ_bdd : ∀ x, |1 - χ k x| ≤ max 1 C₀ := fun x ↦ by
      have := hχr x
      rw [abs_of_nonneg (by linarith [this.2])]
      exact (by linarith [this.1] : 1 - χ k x ≤ 1).trans (le_max_left _ _)
    have h1χ_grad : ∀ x, ‖∇ (fun y ↦ 1 - χ k y) x‖ ≤ C₀ / ((k : ℝ) + 1) := fun x ↦ by
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      have hd : HasFDerivAt (fun y ↦ 1 - χ k y) (-(fderiv ℝ (χ k) x)) x :=
        (hχ.differentiable (by simp) x).hasFDerivAt.const_sub 1
      rw [hd.fderiv, norm_neg]; exact hχg x
    have h1χ_grad_bdd : ∀ x, ‖∇ (fun y ↦ 1 - χ k y) x‖ ≤ max 1 C₀ := fun x ↦ by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (h1χ_grad x).trans ((div_le_self hC₀_nn hk1).trans (le_max_right _ _))
    let w : W1p (volume : Measure (Config N)) ⊤ 2 :=
      W1p.contDiffSMul (fun x ↦ 1 - χ k x) h1χ_cd (by positivity)
        (fun x _ ↦ h1χ_bdd x) (fun x _ ↦ h1χ_grad_bdd x) (schwartzToW1p v)
    have hw_val : (W1p.value w : Config N → ℝ) =ᵐ[volume] fun x ↦ (1 - χ k x) * v x := by
      have h1 := W1p.value_contDiffSMul_ae h1χ_cd (by positivity) (fun x _ ↦ h1χ_bdd x)
        (fun x _ ↦ h1χ_grad_bdd x) (schwartzToW1p v)
      simp only [Opens.coe_top, Measure.restrict_univ, smul_eq_mul] at h1
      filter_upwards [h1, value_schwartzToW1p_ae v] with x hx1 hx2; rw [hx1, hx2]
    have hw_grad : (W1p.gradient w : Config N → Config N) =ᵐ[volume]
        fun x ↦ (1 - χ k x) • ∇ (v : Config N → ℝ) x + v x • ∇ (fun y ↦ 1 - χ k y) x := by
      have h1 := W1p.gradient_contDiffSMul_ae h1χ_cd (by positivity) (fun x _ ↦ h1χ_bdd x)
        (fun x _ ↦ h1χ_grad_bdd x) (schwartzToW1p v)
      simp only [Opens.coe_top, Measure.restrict_univ] at h1
      filter_upwards [h1, value_schwartzToW1p_ae v, gradient_schwartzToW1p_ae v] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
    have hhardy := (coulombPotential_sq_mul_le_gradient_sq R Z w).2
    have hV_w_eq : (∫ x : Config N, (coulombPotential R Z x) ^ 2 * (W1p.value w x) ^ 2) =
        ∫ x : Config N, (coulombPotential R Z x * ((1 - χ k x) * v x)) ^ 2 :=
      integral_congr_ae (hw_val.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
    have h4_le : ∫ x : Config N, (coulombPotential R Z x * ((1 - χ k x) * v x)) ^ 2 ≤
        2 * coulombHardyConst N Z *
          ((∫ x : Config N, (1 - χ k x) ^ 2 * ‖∇ (v : Config N → ℝ) x‖ ^ 2) +
            (C₀ / ((k : ℝ) + 1)) ^ 2 * (∫ x : Config N, (v x) ^ 2)) := by
      rw [← hV_w_eq, show 2 * coulombHardyConst N Z *
          ((∫ x : Config N, (1 - χ k x) ^ 2 * ‖∇ (v : Config N → ℝ) x‖ ^ 2) +
            (C₀ / ((k : ℝ) + 1)) ^ 2 * (∫ x : Config N, (v x) ^ 2)) =
          coulombHardyConst N Z * (2 *
            ((∫ x : Config N, (1 - χ k x) ^ 2 * ‖∇ (v : Config N → ℝ) x‖ ^ 2) +
              (C₀ / ((k : ℝ) + 1)) ^ 2 * (∫ x : Config N, (v x) ^ 2))) from by ring]
      refine hhardy.trans (mul_le_mul_of_nonneg_left ?_ (coulombHardyConst_nonneg N Z))
      have hIg1 : Integrable (fun x : Config N ↦ (1 - χ k x) ^ 2 * ‖∇ (v : Config N → ℝ) x‖ ^ 2)
          volume := by
        have hm := (memLp_schwartz_top v).2.1
        simp only [Opens.coe_top, Measure.restrict_univ] at hm
        exact (hm.norm.integrable_sq).mono'
          (((h1χ_cd.continuous.pow 2).aestronglyMeasurable).mul
            (hm.norm.aestronglyMeasurable.pow 2))
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (by positivity)]; have := hχr x
            exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [this.1, this.2]))
      have hIg2 : Integrable (fun x : Config N ↦ (v x) ^ 2) volume :=
        (v.memLp 2 volume).integrable_sq
      have hIw : Integrable (fun x : Config N ↦ ‖W1p.gradient w x‖ ^ 2) volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          (Lp.memLp (W1p.gradient w)).norm.integrable_sq
      rw [mul_add, ← integral_const_mul 2, ← integral_const_mul ((C₀ / ((k : ℝ) + 1)) ^ 2),
        ← integral_const_mul 2,
        ← integral_add (hIg1.const_mul 2) ((hIg2.const_mul _).const_mul 2)]
      refine integral_mono_ae hIw ((hIg1.const_mul 2).add ((hIg2.const_mul _).const_mul 2)) ?_
      filter_upwards [hw_grad] with x hwx; rw [hwx]
      have htri : ‖(1 - χ k x) • ∇ (v : Config N → ℝ) x + v x • ∇ (fun y ↦ 1 - χ k y) x‖ ≤
          |1 - χ k x| * ‖∇ (v : Config N → ℝ) x‖ + |v x| * (C₀ / ((k : ℝ) + 1)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (h1χ_grad x) (abs_nonneg _)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2sq : (|1 - χ k x| * ‖∇ (v : Config N → ℝ) x‖ + |v x| * (C₀ / ((k : ℝ) + 1))) ^ 2 ≤
          2 * ((1 - χ k x) ^ 2 * ‖∇ (v : Config N → ℝ) x‖ ^ 2) +
            2 * ((C₀ / ((k : ℝ) + 1)) ^ 2 * (v x) ^ 2) := by
        nlinarith [sq_nonneg
            (|1 - χ k x| * ‖∇ (v : Config N → ℝ) x‖ - |v x| * (C₀ / ((k : ℝ) + 1))),
          sq_abs (1 - χ k x), sq_abs (v x)]
      exact hsq.trans h2sq
    have hpt : ∀ x : Config N, h x - hk x =
        (1 - χ k x) * g x + 2 * ⟪∇ (χ k) x, ∇ (v : Config N → ℝ) x⟫_ℝ +
          v x * Δ (χ k) x + coulombPotential R Z x * ((1 - χ k x) * v x) := fun x ↦ by
      have hχa : ContDiffAt ℝ 2 (χ k) x := (hχ.contDiffAt).of_le (by simp)
      have hva : ContDiffAt ℝ 2 (v : Config N → ℝ) x := ((v.smooth ⊤).contDiffAt).of_le (by simp)
      have hlap := hχa.laplacian_fun_mul hva
      change Δ φ x = _ at hlap
      dsimp only [h, hk, φ]
      rw [hlap, hv_Eq x]; ring
    have hI1 : Integrable (fun x : Config N ↦ ((1 - χ k x) * g x) ^ 2) volume := by
      refine (g.memLp 2 volume).integrable_sq.mono'
        (((h1χ_cd.continuous.mul g.continuous).aestronglyMeasurable).pow 2)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
          have := hχr x
          exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [this.1, this.2]))
    have hI2_base : Integrable (fun x : Config N ↦ ‖∇ (v : Config N → ℝ) x‖ ^ 2) volume := by
      have hm := (memLp_schwartz_top v).2.1
      simp only [Opens.coe_top, Measure.restrict_univ] at hm; exact hm.norm.integrable_sq
    have hI2 : Integrable (fun x : Config N ↦ (2 * ⟪∇ (χ k) x, ∇ (v : Config N → ℝ) x⟫_ℝ) ^ 2)
        volume := by
      refine (hI2_base.const_mul (4 * (C₀ / ((k : ℝ) + 1)) ^ 2)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact ((continuous_const.mul ((hχ.continuous_gradient (by simp)).inner
          ((v.smooth ⊤).continuous_gradient (by simp)))).aestronglyMeasurable).pow 2
      · rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (⟪_, _⟫_ℝ)]
        have hgr : ‖∇ (χ k) x‖ ≤ C₀ / ((k : ℝ) + 1) := by
          rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact hχg x
        have hb := (abs_real_inner_le_norm (∇ (χ k) x) (∇ (v : Config N → ℝ) x)).trans
          (mul_le_mul_of_nonneg_right hgr (norm_nonneg _))
        have hsq2 := (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans_eq (mul_pow _ _ 2)
        linarith
    have hI3_base : Integrable (fun x : Config N ↦ (v x) ^ 2) volume :=
      (v.memLp 2 volume).integrable_sq
    have hI3 : Integrable (fun x : Config N ↦ (v x * Δ (χ k) x) ^ 2) volume := by
      have hχ_2 : ContDiff ℝ 2 (χ k) := hχ.of_le (by simp)
      refine (hI3_base.const_mul ((C₀ / ((k : ℝ) + 1) ^ 2) ^ 2)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · exact ((v.continuous.mul hχ_2.continuous_laplacian).aestronglyMeasurable).pow 2
      · rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_comm ((C₀ / _) ^ 2) _]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← sq_abs (Δ (χ k) x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hχΔ x) 2
    have hI4 : Integrable (fun x : Config N ↦
        (coulombPotential R Z x * ((1 - χ k x) * v x)) ^ 2) volume :=
      (coulombPotential_sq_mul_le_gradient_sq R Z w).1.congr
        (hw_val.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
    have hI_lhs : Integrable (fun x : Config N ↦ (h x - hk x) ^ 2) volume :=
      hdiff_mem.integrable_sq
    have hI2_le : ∫ x : Config N, (2 * ⟪∇ (χ k) x, ∇ (v : Config N → ℝ) x⟫_ℝ) ^ 2 ≤
        4 * (C₀ / ((k : ℝ) + 1)) ^ 2 * (∫ x : Config N, ‖∇ (v : Config N → ℝ) x‖ ^ 2) := by
      rw [← integral_const_mul]
      refine integral_mono hI2 (hI2_base.const_mul _) fun x ↦ ?_
      rw [mul_pow, ← sq_abs (⟪_, _⟫_ℝ)]
      have hgr : ‖∇ (χ k) x‖ ≤ C₀ / ((k : ℝ) + 1) := by
        rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact hχg x
      have hb := (abs_real_inner_le_norm (∇ (χ k) x) (∇ (v : Config N → ℝ) x)).trans
        (mul_le_mul_of_nonneg_right hgr (norm_nonneg _))
      have hsq2 := (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans_eq (mul_pow _ _ 2)
      nlinarith
    have hI3_le : ∫ x : Config N, (v x * Δ (χ k) x) ^ 2 ≤
        (C₀ / ((k : ℝ) + 1) ^ 2) ^ 2 * (∫ x : Config N, (v x) ^ 2) := by
      rw [← integral_const_mul]
      refine integral_mono hI3 (hI3_base.const_mul _) fun x ↦ ?_
      rw [mul_pow, mul_comm ((C₀ / _) ^ 2) _]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← sq_abs (Δ (χ k) x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hχΔ x) 2
    have hmono : ∫ x : Config N, (h x - hk x) ^ 2 ≤
        4 * ((∫ x : Config N, ((1 - χ k x) * g x) ^ 2) +
          (∫ x : Config N, (2 * ⟪∇ (χ k) x, ∇ (v : Config N → ℝ) x⟫_ℝ) ^ 2) +
          (∫ x : Config N, (v x * Δ (χ k) x) ^ 2) +
          (∫ x : Config N, (coulombPotential R Z x * ((1 - χ k x) * v x)) ^ 2)) := by
      have ha1 := integral_add ((hI1.add hI2).add hI3) hI4
      have ha2 := integral_add (hI1.add hI2) hI3
      have ha3 := integral_add hI1 hI2
      simp only [Pi.add_apply] at ha1 ha2 ha3
      have hsum_int :
          (∫ x : Config N,
            (((1 - χ k x) * g x) ^ 2 + (2 * ⟪∇ (χ k) x, ∇ (v : Config N → ℝ) x⟫_ℝ) ^ 2 +
              (v x * Δ (χ k) x) ^ 2 + (coulombPotential R Z x * ((1 - χ k x) * v x)) ^ 2)) =
            (∫ x : Config N, ((1 - χ k x) * g x) ^ 2) +
              (∫ x : Config N, (2 * ⟪∇ (χ k) x, ∇ (v : Config N → ℝ) x⟫_ℝ) ^ 2) +
              (∫ x : Config N, (v x * Δ (χ k) x) ^ 2) +
              (∫ x : Config N, (coulombPotential R Z x * ((1 - χ k x) * v x)) ^ 2) := by
        rw [ha1, ha2, ha3]
      have h1234 := ((hI1.add hI2).add hI3).add hI4
      rw [← hsum_int, ← integral_const_mul]
      refine integral_mono hI_lhs (h1234.const_mul 4) fun x ↦ ?_
      dsimp only; rw [hpt x]
      set a := (1 - χ k x) * g x
      set b := 2 * ⟪∇ (χ k) x, ∇ (v : Config N → ℝ) x⟫_ℝ
      set c := v x * Δ (χ k) x
      set e := coulombPotential R Z x * ((1 - χ k x) * v x)
      nlinarith only [sq_nonneg (a - b), sq_nonneg (c - e), sq_nonneg ((a + b) - (c + e))]
    dsimp only [err]; linarith only [hmono, hI2_le, hI3_le, h4_le]
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    have h_inv_tendsto : Tendsto (fun k : ℕ ↦ C₀ / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h_inv2_tendsto : Tendsto (fun k : ℕ ↦ C₀ / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have h_ev : ∀ x : Config N, ∀ᶠ k : ℕ in atTop, χ k x = 1 := fun x ↦ by
      obtain ⟨K, hK⟩ := exists_nat_gt ‖x‖
      refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
      have hlt : ‖x‖ < (k : ℝ) + 1 := hK.trans_le (by exact_mod_cast (by omega : K ≤ k + 1))
      exact ((hχ_spec k).2.2.1 x hlt).eq_of_nhds
    have h_t1 : Tendsto (fun k : ℕ ↦ ∫ x : Config N, ((1 - χ k x) * g x) ^ 2) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : Config N, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ (g x) ^ 2)
        (fun k ↦ (((contDiff_const.sub (hχ_spec k).1).continuous.mul
          g.continuous).aestronglyMeasurable).pow 2)
        (g.memLp 2 volume).integrable_sq (fun k ↦ ae_of_all _ fun x ↦ ?_)
        (ae_of_all _ fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
        have := (hχ_spec k).2.2.2.2.2.2 x
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [this.1, this.2])
      · refine tendsto_const_nhds.congr' ((h_ev x).mono fun k hk ↦ ?_); simp [hk]
    have h_t4_grad : Tendsto (fun k : ℕ ↦
        ∫ x : Config N, (1 - χ k x) ^ 2 * ‖∇ (v : Config N → ℝ) x‖ ^ 2) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : Config N, (0 : ℝ) by simp]
      have hI2_base : Integrable (fun x : Config N ↦ ‖∇ (v : Config N → ℝ) x‖ ^ 2) volume := by
        have hm := (memLp_schwartz_top v).2.1
        simp only [Opens.coe_top, Measure.restrict_univ] at hm; exact hm.norm.integrable_sq
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖∇ (v : Config N → ℝ) x‖ ^ 2)
        (fun k ↦ (((contDiff_const.sub (hχ_spec k).1).continuous.pow 2).aestronglyMeasurable).mul
          hI2_base.aestronglyMeasurable)
        hI2_base (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (by positivity)]
        have := (hχ_spec k).2.2.2.2.2.2 x
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [this.1, this.2])
      · refine tendsto_const_nhds.congr' ((h_ev x).mono fun k hk ↦ ?_); simp [hk]
    have h_t2 := ((h_inv_tendsto.pow 2).const_mul 4).mul_const
      (∫ x : Config N, ‖∇ (v : Config N → ℝ) x‖ ^ 2)
    have h_t3 := (h_inv2_tendsto.pow 2).mul_const (∫ x : Config N, (v x) ^ 2)
    have h_t4 :=
      (h_t4_grad.add ((h_inv_tendsto.pow 2).mul_const (∫ x : Config N, (v x) ^ 2))).const_mul
        (2 * coulombHardyConst N Z)
    simpa [err] using (((h_t1.add h_t2).add h_t3).add h_t4).const_mul 4
  have h_rhs_tendsto : Tendsto (fun k : ℕ ↦ ‖hd_re.toLp d‖ * Real.sqrt (err k)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul herr_tendsto.sqrt
  have hnorm_zero : ‖∫ x : Config N, d x * h x‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds h_rhs_tendsto herr_bound
  exact norm_eq_zero.mp (le_antisymm hnorm_zero (norm_nonneg _))

private lemma eq_zero_of_isWeakCoulombEigenfunction_neg_mu {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {d : Config N → ℝ}
    (hd : IsWeakCoulombEigenfunction R Z (-(4 * coulombHardyConst N Z + 2))
      (fun x ↦ (d x : ℂ))) :
    d =ᵐ[volume] 0 := by
  let μ : ℝ := 4 * coulombHardyConst N Z + 2
  have hμ : 1 ≤ μ := by have := coulombHardyConst_nonneg N Z; dsimp [μ]; linarith
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  let L2Top := Lp ℝ 2 (volume.restrict ((⊤ : Opens (Config N)) : Set (Config N)))
  let T : L2Top →L[ℝ] L2Top := (coulombVop R Z).comp (laplacianResolventW12 μ)
  have hd_re : MemLp d 2 volume :=
    (Complex.reCLM.comp_memLp' hd.memLp).ae_eq (ae_of_all _ fun _ ↦ rfl)
  let d_Lp : L2Top := TauCeti.castLpₗᵢ (𝕜 := ℝ) (top_restrict_eq_volume (E := Config N))
    (hd_re.toLp d)
  have hd_ae : (d_Lp : Config N → ℝ) =ᵐ[volume] d := by
    filter_upwards [hd_re.coeFn_toLp] with x hx
    change (TauCeti.castLpₗᵢ (𝕜 := ℝ) (top_restrict_eq_volume (E := Config N))
      (hd_re.toLp d) : Config N → ℝ) x = _
    rw [TauCeti.coeFn_castLpₗᵢ, hx]
  have hSch_orth : ∀ g : 𝓢(Config N, ℝ),
      ⟪d_Lp, (ContinuousLinearMap.id ℝ L2Top + T) (schwartzToLpTop g)⟫_ℝ = 0 := by
    intro g
    set v := SchwartzMap.laplacianResolvent μ g
    have hbd1 : ∃ C, ∀ φ : 𝓢(Config N, ℝ),
        ‖schwartzToW1p (SchwartzMap.laplacianResolvent μ φ)‖ ≤ C * ‖schwartzToLpTop φ‖ :=
      ⟨1, fun φ ↦ by
        rw [norm_schwartzToLpTop, one_mul]; exact (norm_laplacianResolvent_wkp_le hμ φ).1⟩
    have hR1 : laplacianResolventW12 μ (schwartzToLpTop g) = schwartzToW1p v :=
      LinearMap.extendOfNorm_eq denseRange_schwartzToLpTop hbd1 g
    have hT_ae : (T (schwartzToLpTop g) : Config N → ℝ) =ᵐ[volume]
        fun x ↦ coulombPotential R Z x * v x := by
      dsimp only [T, ContinuousLinearMap.comp_apply]; rw [hR1]
      filter_upwards [coulombVop_apply_ae R Z (schwartzToW1p v), value_schwartzToW1p_ae v] with
        x hx1 hx2
      rw [hx1, hx2]
    have hg_ae : (schwartzToLpTop g : Config N → ℝ) =ᵐ[volume] (g : Config N → ℝ) := by
      filter_upwards [g.coeFn_toLp 2 volume] with x hx
      change (TauCeti.castLpₗᵢ (𝕜 := ℝ) (top_restrict_eq_volume (E := Config N))
        (g.toLp 2 volume) : Config N → ℝ) x = g x
      rw [TauCeti.coeFn_castLpₗᵢ, hx]
    have hadd : ((schwartzToLpTop g + T (schwartzToLpTop g) : L2Top) : Config N → ℝ) =ᵐ[volume]
        ⇑(schwartzToLpTop g) + ⇑(T (schwartzToLpTop g)) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_add (schwartzToLpTop g) (T (schwartzToLpTop g))
    have hOp_Lp : MemLp (fun x ↦ g x + coulombPotential R Z x * v x) 2 volume := by
      have hm :
          MemLp ((schwartzToLpTop g + T (schwartzToLpTop g) : L2Top) : Config N → ℝ) 2 volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          Lp.memLp (schwartzToLpTop g + T (schwartzToLpTop g))
      refine hm.ae_eq ?_
      filter_upwards [hadd, hg_ae, hT_ae] with x ha hx1 hx2; rw [ha, Pi.add_apply, hx1, hx2]
    have h_inner_eq : ⟪d_Lp, (ContinuousLinearMap.id ℝ L2Top + T) (schwartzToLpTop g)⟫_ℝ =
        ∫ x : Config N, d x * (g x + coulombPotential R Z x * v x) := by
      rw [add_apply, ContinuousLinearMap.id_apply, L2.inner_def]
      simp only [Opens.coe_top, Measure.restrict_univ]
      refine integral_congr_ae ?_
      filter_upwards [hd_ae, hadd, hg_ae, hT_ae] with x hdx ha hxg hxT
      rw [ha, Pi.add_apply, hxg, hxT, hdx, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h_inner_eq]
    exact integral_mul_cutoff_resolvent_eq_zero R Z hμ_pos hd_re hd g hOp_Lp
  have hAll_orth : ∀ f : L2Top, ⟪d_Lp, (ContinuousLinearMap.id ℝ L2Top + T) f⟫_ℝ = 0 := by
    have hclosed : IsClosed {f : L2Top | ⟪d_Lp, (ContinuousLinearMap.id ℝ L2Top + T) f⟫_ℝ = 0} :=
      isClosed_eq (continuous_const.inner (continuous_id.add T.continuous)) continuous_const
    exact fun f ↦ denseRange_schwartzToLpTop.induction_on f hclosed hSch_orth
  obtain ⟨f, hf⟩ := exists_fixedPoint_add_coulombVop_comp R Z d_Lp
  have hself : ⟪d_Lp, d_Lp⟫_ℝ = 0 := by
    have h1 := hAll_orth f
    have hEq : (ContinuousLinearMap.id ℝ L2Top + T) f = d_Lp := by simpa [T] using hf
    rwa [hEq] at h1
  have hd_Lp_zero : d_Lp = 0 := inner_self_eq_zero.mp hself
  have hzero_ae : (d_Lp : Config N → ℝ) =ᵐ[volume] 0 := by
    simpa only [Opens.coe_top, Measure.restrict_univ, hd_Lp_zero] using
      (Lp.coeFn_zero ℝ 2 (volume.restrict ((⊤ : Opens (Config N)) : Set (Config N))))
  exact hd_ae.symm.trans hzero_ae

/-- **Global $W^{2,2}$ regularity (real-valued case) without exponential decay:**
every real-valued weak Coulomb eigenfunction $\psi \in L^2(\mathrm{Config}\,N)$ agrees
almost everywhere with an element of $W^{2,2}(\mathrm{Config}\,N)$. -/
theorem IsWeakCoulombEigenfunction.exists_wkp_two_real {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ} {ψ : Config N → ℝ}
    (hψ : IsWeakCoulombEigenfunction R Z E (fun x ↦ (ψ x : ℂ))) :
    ∃ u : Wkp (volume : Measure (Config N)) ⊤ 2 2, Wkp.value 2 u =ᵐ[volume] ψ := by
  let μ : ℝ := 4 * coulombHardyConst N Z + 2
  have hμ : 1 ≤ μ := by have := coulombHardyConst_nonneg N Z; dsimp [μ]; linarith
  let L2Top := Lp ℝ 2 (volume.restrict ((⊤ : Opens (Config N)) : Set (Config N)))
  have hψ_mem : MemLp ψ 2 volume :=
    (Complex.reCLM.comp_memLp' hψ.memLp).ae_eq (ae_of_all _ fun _ ↦ rfl)
  let ψ_Lp : L2Top := TauCeti.castLpₗᵢ (𝕜 := ℝ) (top_restrict_eq_volume (E := Config N))
    (hψ_mem.toLp ψ)
  have hψ_ae : (ψ_Lp : Config N → ℝ) =ᵐ[volume] ψ := by
    filter_upwards [hψ_mem.coeFn_toLp] with x hx
    change (TauCeti.castLpₗᵢ (𝕜 := ℝ) (top_restrict_eq_volume (E := Config N))
      (hψ_mem.toLp ψ) : Config N → ℝ) x = _
    rw [TauCeti.coeFn_castLpₗᵢ, hx]
  obtain ⟨f, hf⟩ := exists_fixedPoint_add_coulombVop_comp R Z ((E + μ) • ψ_Lp)
  let u : Wkp (volume : Measure (Config N)) ⊤ 2 2 := laplacianResolventW22 μ f
  refine ⟨u, ?_⟩
  let u1 : W1p (volume : Measure (Config N)) ⊤ 2 := Wkp.lowerOrder 1 u
  have hu1_eq : u1 = laplacianResolventW12 μ f := laplacianResolventW12_eq_lowerOrder hμ f
  have hu1_val : W1p.value u1 = Wkp.value 2 u := Wkp.value_lowerOrder_one u
  have h_pde_u := laplacianResolventW22_pde_ae hμ f
  have h_f_ae : (f : Config N → ℝ) =ᵐ[volume]
      fun x ↦ (E + μ) * ψ x - coulombPotential R Z x * Wkp.value 2 u x := by
    have hV_ae : (coulombVop R Z (laplacianResolventW12 μ f) : Config N → ℝ) =ᵐ[volume]
        fun x ↦ coulombPotential R Z x * Wkp.value 2 u x := by
      rw [← hu1_eq, ← hu1_val]; exact coulombVop_apply_ae R Z u1
    have hadd : ((f + coulombVop R Z (laplacianResolventW12 μ f) : L2Top) : Config N → ℝ) =ᵐ[volume]
        ⇑f + ⇑(coulombVop R Z (laplacianResolventW12 μ f)) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_add f (coulombVop R Z (laplacianResolventW12 μ f))
    have hsm : (((E + μ) • ψ_Lp : L2Top) : Config N → ℝ) =ᵐ[volume] (E + μ) • ⇑ψ_Lp := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.coeFn_smul (E + μ) ψ_Lp
    filter_upwards [hadd, hsm, hV_ae, hψ_ae] with x ha hs hVx hψx
    have hfx : ((f + coulombVop R Z (laplacianResolventW12 μ f) : L2Top) : Config N → ℝ) x =
        (((E + μ) • ψ_Lp : L2Top) : Config N → ℝ) x := by rw [hf]
    rw [ha, Pi.add_apply, hVx, hs, Pi.smul_apply, smul_eq_mul, hψx] at hfx
    linarith
  have h_str_u : (fun x : Config N ↦ -LinearMap.trace ℝ (Config N) (Wkp.iteratedGradient 1 u x) +
      μ * Wkp.value 2 u x + coulombPotential R Z x * Wkp.value 2 u x) =ᵐ[volume]
      fun x ↦ (E + μ) * ψ x := by
    filter_upwards [h_pde_u, h_f_ae] with x hx1 hx2
    change -LinearMap.trace ℝ (Config N) (Wkp.iteratedGradient 1 u x) + μ * Wkp.value 2 u x =
      (f : Config N → ℝ) x at hx1
    linarith
  let d : Config N → ℝ := fun x ↦ Wkp.value 2 u x - ψ x
  have hd_eig : IsWeakCoulombEigenfunction R Z (-μ) (fun x ↦ (d x : ℂ)) := by
    rw [isWeakCoulombEigenfunction_iff_real]
    have hu_mem : MemLp (Wkp.value 2 u : Config N → ℝ) 2 volume := by
      rw [← hu1_val]; exact W1p.memLp_value u1
    have hd_mem : MemLp d 2 volume := hu_mem.sub hψ_mem
    refine ⟨Complex.ofRealCLM.comp_memLp' hd_mem, fun φ hφ hφc ↦ ?_⟩
    let Φ : 𝓓((⊤ : Opens (Config N)), ℝ) := ⟨φ, hφ, hφc, subset_univ _⟩
    have hibp_u := Wkp.integral_laplacian_smul_value_eq u Φ
    have hV_u_mem : MemLp (fun x ↦ coulombPotential R Z x * Wkp.value 2 u x) 2 volume := by
      rw [← hu1_val]; exact memLp_coulombPotential_mul_w1p R Z u1
    have hV_φ_mem : MemLp (fun x ↦ coulombPotential R Z x * φ x) 2 volume :=
      memLp_coulombPotential_mul_compact R Z hφ.continuous hφc
    have htr_mem : MemLp (fun x ↦ LinearMap.trace ℝ (Config N) (Wkp.iteratedGradient 1 u x))
        2 volume := by
      have hm : MemLp (Wkp.iteratedGradient 1 u : Config N → _) 2 volume := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (Wkp.iteratedGradient 1 u)
      exact ((traceCLM ℝ (Config N)).comp_memLp' hm).ae_eq
        (ae_of_all _ fun x ↦ traceCLM_apply (Wkp.iteratedGradient 1 u x))
    have hφ_mem : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
    have hφ_2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    have hΔφ_mem : MemLp (fun x ↦ -Δ φ x) 2 volume :=
      hφ_2.continuous_laplacian.neg.memLp_of_hasCompactSupport hφc.laplacian.neg
    have hu_eq : (∫ x : Config N, Wkp.value 2 u x * (-Δ φ x)) +
        (∫ x : Config N, coulombPotential R Z x * Wkp.value 2 u x * φ x) =
        ∫ x : Config N, ((E + μ) * ψ x - μ * Wkp.value 2 u x) * φ x := by
      have h1 : (∫ x : Config N, Wkp.value 2 u x * (-Δ φ x)) =
          ∫ x : Config N, (-LinearMap.trace ℝ (Config N) (Wkp.iteratedGradient 1 u x)) * φ x := by
        have hL : (∫ x : Config N, Wkp.value 2 u x * (-Δ φ x)) =
            -∫ x : Config N, Δ φ x • Wkp.value 2 u x := by
          rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp; ring)
        have hibp_u' : ∫ x : Config N, Δ φ x • Wkp.value 2 u x =
            ∫ x : Config N, φ x • LinearMap.trace ℝ (Config N) (Wkp.iteratedGradient 1 u x) :=
          hibp_u
        rw [hL, hibp_u', ← integral_neg]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp; ring)
      have hadd := integral_add (htr_mem.neg.integrable_mul hφ_mem)
        (hV_u_mem.integrable_mul hφ_mem)
      simp only [Pi.mul_apply, Pi.neg_apply] at hadd
      rw [h1, ← hadd]
      refine integral_congr_ae (h_str_u.mono fun x hx ↦ ?_)
      dsimp only
      have : -LinearMap.trace ℝ (Config N) (Wkp.iteratedGradient 1 u x) +
          coulombPotential R Z x * Wkp.value 2 u x = (E + μ) * ψ x - μ * Wkp.value 2 u x := by
        linarith
      rw [← add_mul, this]
    have hψ_eq : (∫ x : Config N, ψ x * (-Δ φ x)) +
        (∫ x : Config N, coulombPotential R Z x * ψ x * φ x) =
        E * ∫ x : Config N, ψ x * φ x := by
      have hC := ((isWeakCoulombEigenfunction_iff_real R Z E _).mp hψ).2 φ hφ hφc
      have hc1 := Complex.ofRealCLM.integral_comp_comm (hψ_mem.integrable_mul hΔφ_mem)
      have hc2 := Complex.ofRealCLM.integral_comp_comm (hψ_mem.integrable_mul hV_φ_mem)
      have hc3 := Complex.ofRealCLM.integral_comp_comm (hψ_mem.integrable_mul hφ_mem)
      simp only [Complex.ofRealCLM_apply, Pi.mul_apply, Complex.ofReal_mul] at hc1 hc2 hc3
      have h1_neg : (∫ x : Config N, (ψ x : ℂ) * -(Δ φ x : ℂ)) =
          ((∫ x : Config N, ψ x * (-Δ φ x) : ℝ) : ℂ) := by
        rw [← hc1]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp)
      have h2_mul : (∫ x : Config N, (coulombPotential R Z x : ℂ) * (ψ x : ℂ) * (φ x : ℂ)) =
          ((∫ x : Config N, coulombPotential R Z x * ψ x * φ x : ℝ) : ℂ) := by
        rw [show (fun x ↦ (coulombPotential R Z x : ℂ) * (ψ x : ℂ) * (φ x : ℂ)) =
            (fun x ↦ (ψ x : ℂ) * ((coulombPotential R Z x : ℂ) * (φ x : ℂ))) from
          funext fun _ ↦ by ring, hc2]
        exact congrArg Complex.ofReal (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
      rw [h1_neg, h2_mul, hc3, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_inj] at hC
      exact hC
    have hd_real : (∫ x : Config N, d x * (-Δ φ x)) +
        (∫ x : Config N, coulombPotential R Z x * d x * φ x) =
        (-μ) * ∫ x : Config N, d x * φ x := by
      have hI1u := hu_mem.integrable_mul hΔφ_mem
      have hI1ψ := hψ_mem.integrable_mul hΔφ_mem
      have hI2u : Integrable (fun x : Config N ↦ coulombPotential R Z x * Wkp.value 2 u x * φ x)
          volume := (hu_mem.integrable_mul hV_φ_mem).congr
            (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply]; ring)
      have hI2ψ : Integrable (fun x : Config N ↦ coulombPotential R Z x * ψ x * φ x) volume :=
        (hψ_mem.integrable_mul hV_φ_mem).congr
          (ae_of_all _ fun _ ↦ by simp only [Pi.mul_apply]; ring)
      have hI3u := hu_mem.integrable_mul hφ_mem
      have hI3ψ := hψ_mem.integrable_mul hφ_mem
      have hs1u := integral_sub hI1u hI1ψ
      have hs2u := integral_sub hI2u hI2ψ
      have hs3u := integral_sub hI3u hI3ψ
      simp only [Pi.mul_apply] at hs1u hs2u hs3u
      have hd1 : (∫ x : Config N, d x * (-Δ φ x)) =
          (∫ x, Wkp.value 2 u x * (-Δ φ x)) - ∫ x, ψ x * (-Δ φ x) :=
        (integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [d]; ring)).trans hs1u
      have hd2 : (∫ x : Config N, coulombPotential R Z x * d x * φ x) =
          (∫ x, coulombPotential R Z x * Wkp.value 2 u x * φ x) -
            ∫ x, coulombPotential R Z x * ψ x * φ x :=
        (integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [d]; ring)).trans hs2u
      have hd3 : (∫ x : Config N, d x * φ x) =
          (∫ x, Wkp.value 2 u x * φ x) - ∫ x, ψ x * φ x :=
        (integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [d]; ring)).trans hs3u
      have hrhs : (∫ x : Config N, ((E + μ) * ψ x - μ * Wkp.value 2 u x) * φ x) =
          (E + μ) * (∫ x, ψ x * φ x) - μ * ∫ x, Wkp.value 2 u x * φ x := by
        have hsub := integral_sub (hI3ψ.const_mul (E + μ)) (hI3u.const_mul μ)
        simp only [Pi.mul_apply] at hsub
        rw [← integral_const_mul (E + μ), ← integral_const_mul μ, ← hsub]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      rw [hd1, hd2, hd3]; rw [hrhs] at hu_eq; linarith
    have hc1 := Complex.ofRealCLM.integral_comp_comm (hd_mem.integrable_mul hΔφ_mem)
    have hc2 := Complex.ofRealCLM.integral_comp_comm (hd_mem.integrable_mul hV_φ_mem)
    have hc3 := Complex.ofRealCLM.integral_comp_comm (hd_mem.integrable_mul hφ_mem)
    simp only [Complex.ofRealCLM_apply, Pi.mul_apply, Complex.ofReal_mul] at hc1 hc2 hc3
    have hd1_neg : (∫ x : Config N, (d x : ℂ) * -(Δ φ x : ℂ)) =
        ((∫ x : Config N, d x * (-Δ φ x) : ℝ) : ℂ) := by
      rw [← hc1]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp)
    have hd2_mul : (∫ x : Config N, (coulombPotential R Z x : ℂ) * (d x : ℂ) * (φ x : ℂ)) =
        ((∫ x : Config N, coulombPotential R Z x * d x * φ x : ℝ) : ℂ) := by
      rw [show (fun x ↦ (coulombPotential R Z x : ℂ) * (d x : ℂ) * (φ x : ℂ)) =
          (fun x ↦ (d x : ℂ) * ((coulombPotential R Z x : ℂ) * (φ x : ℂ))) from
        funext fun _ ↦ by ring, hc2]
      exact congrArg Complex.ofReal (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))
    rwa [hd1_neg, hd2_mul, hc3, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_inj]
  exact (eq_zero_of_isWeakCoulombEigenfunction_neg_mu hd_eig).mono fun _ ↦ sub_eq_zero.mp

/-- **Global $W^{2,2}$ regularity (real and imaginary parts) without exponential decay:**
every weak Coulomb eigenfunction $\psi \in L^2(\mathrm{Config}\,N)$ has real and imaginary parts
represented almost everywhere by elements of $W^{2,2}(\mathrm{Config}\,N)$. -/
theorem IsWeakCoulombEigenfunction.exists_wkp_two_re_im {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ} {ψ : Config N → ℂ}
    (hψ : IsWeakCoulombEigenfunction R Z E ψ) :
    ∃ uRe uIm : Wkp (volume : Measure (Config N)) ⊤ 2 2,
      (Wkp.value 2 uRe : Config N → ℝ) =ᵐ[volume] (fun x ↦ (ψ x).re) ∧
      (Wkp.value 2 uIm : Config N → ℝ) =ᵐ[volume] (fun x ↦ (ψ x).im) :=
  ⟨((isWeakCoulombEigenfunction_re hψ).exists_wkp_two_real).choose,
   ((isWeakCoulombEigenfunction_im hψ).exists_wkp_two_real).choose,
   ((isWeakCoulombEigenfunction_re hψ).exists_wkp_two_real).choose_spec,
   ((isWeakCoulombEigenfunction_im hψ).exists_wkp_two_real).choose_spec⟩

/-- **Global $W^{2,2}$ regularity without exponential decay:** every weak Coulomb eigenfunction
$\psi \in L^2(\mathrm{Config}\,N)$ agrees almost everywhere with
$(u_{\mathrm{re}} + i\,u_{\mathrm{im}})$ for Sobolev functions
$u_{\mathrm{re}}, u_{\mathrm{im}} \in W^{2,2}(\mathrm{Config}\,N)$. -/
theorem IsWeakCoulombEigenfunction.exists_wkp_two {N M : ℕ}
    {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ} {ψ : Config N → ℂ}
    (hψ : IsWeakCoulombEigenfunction R Z E ψ) :
    ∃ uRe uIm : Wkp (volume : Measure (Config N)) ⊤ 2 2,
      (fun x ↦ (Wkp.value 2 uRe x : ℂ) + Complex.I * (Wkp.value 2 uIm x : ℂ)) =ᵐ[volume] ψ := by
  obtain ⟨uRe, uIm, hRe, hIm⟩ := hψ.exists_wkp_two_re_im
  exact ⟨uRe, uIm, (hRe.and hIm).mono fun x ⟨h1, h2⟩ ↦ by
    dsimp only; rw [h1, h2, mul_comm Complex.I, Complex.re_add_im]⟩

end GlobalW22

end CoulombEigenfunction
