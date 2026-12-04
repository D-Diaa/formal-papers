/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceCampanato
import PaperLib.Analysis.PDE.PLaplaceHarnack.Caccioppoli
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.SpecificLimits.DecayIteration
import TauCeti.MeasureTheory.Function.Campanato
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Unit-Ball $C^{1,\alpha}$ Gradient Regularity for the Inhomogeneous $p$-Laplacian

This module proves the normalized unit-ball Tolksdorf--DiBenedetto interior $C^{1,\alpha}$
gradient estimate for weak solutions $u \in W^{1,p}(B_1(0))$ ($1 < p < \infty$, $N \ge 1$) of
$-\Delta_p u = f$ with $\lvert u\rvert \le 1$ and $\lvert f\rvert \le 1$ almost everywhere on
$B_1(0)$, combining an interior $L^p$ Caccioppoli gradient estimate on $B_{3/4}(0)$ with
quantitative Morrey--Campanato excess decay.

## Main results

* `PaperLib.NonlinearPotentialPDE.pLaplace_unitBall_caccioppoli`: uniform interior $L^p$
  gradient energy bound $\int_{B_{3/4}(0)} \lvert\nabla u\rvert^p \le C_{\mathrm{cac}}(N, p)$.
* `PaperLib.NonlinearPotentialPDE.pLaplace_unitBall_c1alpha_bound`: existence of a $C^1$
  representative $v$ on $B_{1/2}(0)$ agreeing almost everywhere with $u$ and $\nabla u$, with
  universal exponent $\alpha(N, p) \in (0, 1)$ and uniform $L^\infty$ and $\alpha$-Hölder
  gradient bounds $\lvert\nabla v\rvert \le C(N, p)$ and
  $\lvert\nabla v(x) - \nabla v(y)\rvert \le C(N, p)\,\lvert x - y\rvert^\alpha$.

## References

* P. Tolksdorf, *Regularity for a more general class of quasilinear elliptic equations*,
  J. Differential Equations 51 (1984), no. 1, 126--150, Theorem 1.
* E. DiBenedetto, *$C^{1+\alpha}$ local regularity of weak solutions of degenerate elliptic
  equations*, Nonlinear Anal. 7 (1983), no. 8, 827--850.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.MeasureTheory TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.NonlinearPotentialPDE

/-! ### 1. Interior $L^p$ Caccioppoli gradient estimate on the unit ball -/

section UnitBallCaccioppoli

private lemma integrable_norm_grad_rpow_ball {N : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (u : W1p volume Ω (ENNReal.ofReal p)) :
    Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ p) (volume.restrict (Ω : Set _)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h := (Lp.memLp (W1p.gradient u)).integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.2 hp0) ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hp0.le] at h

private lemma gradient_pow_cutoff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (m : ℕ) (x : E) :
    ∇ (fun y ↦ ψ y ^ m) x = ((m : ℝ) * ψ x ^ (m - 1)) • ∇ ψ x := by
  have hd : HasFDerivAt ψ (fderiv ℝ ψ x) x := (hψ.differentiable (by decide) x).hasFDerivAt
  have hpow : HasFDerivAt (fun y ↦ ψ y ^ m) (((m : ℝ) * ψ x ^ (m - 1)) • fderiv ℝ ψ x) x := by
    simpa only [nsmul_eq_mul] using hd.pow m
  simp only [_root_.gradient, hpow.fderiv, map_smul]

private lemma pointwise_young_unitBall {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : p ≤ (m : ℝ))
    {s G D : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hG : 0 ≤ G) (hD : 0 ≤ D) :
    (m : ℝ) * s ^ (m - 1) * G ^ (p - 1) * D ≤
      (1 / 2) * (s ^ m * G ^ p) + (2 : ℝ) ^ (p - 1) * ((m : ℝ) * D) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := hp.trans_le hm
    exact_mod_cast this.le
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · have hm2 : 2 ≤ m := by
      have hlt : (1 : ℝ) < (m : ℝ) := hp.trans_le hm
      have : 1 < m := by exact_mod_cast hlt
      omega
    rw [zero_pow (by omega : m - 1 ≠ 0)]
    simp only [mul_zero, zero_mul]
    positivity
  · set p' : ℝ := p / (p - 1)
    have hp'_gt1 : 1 < p' := by
      rw [one_lt_div hp1]
      linarith
    have hconj : p'.HolderConjugate p := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp'_gt1, ?_⟩
      simp only [p']
      field_simp [hp0.ne', hp1.ne']
      ring
    set A : ℝ := (1 / 2 : ℝ) ^ ((p - 1) / p) * s ^ ((m : ℝ) * (p - 1) / p) * G ^ (p - 1)
    set B : ℝ := (2 : ℝ) ^ ((p - 1) / p) * ((m : ℝ) * D)
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := by positivity
    have hAB_le : (m : ℝ) * s ^ (m - 1) * G ^ (p - 1) * D ≤ A * B := by
      have hcoef : (1 / 2 : ℝ) ^ ((p - 1) / p) * (2 : ℝ) ^ ((p - 1) / p) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        norm_num
      have hs_le : s ^ (m - 1) ≤ s ^ ((m : ℝ) * (p - 1) / p) := by
        rw [← Real.rpow_natCast s (m - 1), Nat.cast_sub hm1, Nat.cast_one]
        refine Real.rpow_le_rpow_of_exponent_ge hs_pos hs1 ?_
        have : (m : ℝ) * (p - 1) ≤ ((m : ℝ) - 1) * p := by nlinarith
        exact (div_le_iff₀ hp0).2 this
      have hAB_eq : A * B =
          (m : ℝ) * s ^ ((m : ℝ) * (p - 1) / p) * G ^ (p - 1) * D := by
        calc A * B
            = ((1 / 2 : ℝ) ^ ((p - 1) / p) * (2 : ℝ) ^ ((p - 1) / p)) * (m : ℝ) *
                s ^ ((m : ℝ) * (p - 1) / p) * G ^ (p - 1) * D := by ring
          _ = (m : ℝ) * s ^ ((m : ℝ) * (p - 1) / p) * G ^ (p - 1) * D := by
                rw [hcoef, one_mul]
      rw [hAB_eq]
      gcongr
    have hAp' : A ^ p' = (1 / 2 : ℝ) * (s ^ m * G ^ p) := by
      have e1 : ((p - 1) / p) * p' = 1 := by simp only [p']; field_simp [hp0.ne', hp1.ne']
      have e2 : ((m : ℝ) * (p - 1) / p) * p' = (m : ℝ) := by
        simp only [p']; field_simp [hp0.ne', hp1.ne']
      have e4 : (p - 1) * p' = p := by simp only [p']; field_simp [hp1.ne']
      simp only [A]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), e1, Real.rpow_one,
        ← Real.rpow_mul hs0, e2, Real.rpow_natCast,
        ← Real.rpow_mul hG, e4]
      ring
    have hBp : B ^ p = (2 : ℝ) ^ (p - 1) * ((m : ℝ) * D) ^ p := by
      have e1 : ((p - 1) / p) * p = p - 1 := div_mul_cancel₀ _ hp0.ne'
      simp only [B]
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), e1]
    have hyoung := Real.young_inequality_of_nonneg hA hB hconj
    calc (m : ℝ) * s ^ (m - 1) * G ^ (p - 1) * D
        ≤ A * B := hAB_le
      _ ≤ A ^ p' / p' + B ^ p / p := hyoung
      _ ≤ A ^ p' + B ^ p :=
          add_le_add (div_le_self (Real.rpow_nonneg hA _) hp'_gt1.le)
            (div_le_self (Real.rpow_nonneg hB _) hp.le)
      _ = (1 / 2 : ℝ) * (s ^ m * G ^ p) + (2 : ℝ) ^ (p - 1) * ((m : ℝ) * D) ^ p := by
          rw [hAp', hBp]

private lemma integrable_unitBall_cacc_T1 {N : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ (ENNReal.ofReal p))
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1) (m : ℕ) :
    Integrable (fun x ↦ η x ^ m * ‖W1p.gradient u x‖ ^ p) (volume.restrict (ball 0 1)) := by
  have hgp : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ p) (volume.restrict (ball 0 1)) :=
    integrable_norm_grad_rpow_ball hp u
  refine hgp.bdd_mul (c := (1 : ℝ)) (hη_cd.continuous.pow m).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hη0 x) m)]
  exact pow_le_one₀ (hη0 x) (hη1 x)

private lemma integrable_unitBall_cacc_T2 {N : ℕ} {p M_η : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hu_bdd : ∀ᵐ x ∂volume.restrict (ball 0 1), |W1p.value u x| ≤ 1)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1) (hgradM : ∀ x, ‖∇ η x‖ ≤ M_η) (m : ℕ) :
    Integrable (fun x ↦ η x ^ (m - 1) * W1p.value u x *
        ⟪pLaplaceVec p (W1p.gradient u x), ∇ η x⟫_ℝ) (volume.restrict (ball 0 1)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hgp : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ p) (volume.restrict (ball 0 1)) :=
    integrable_norm_grad_rpow_ball hp u
  have hgη_cont : Continuous (∇ η) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη_cd.continuous_fderiv (by decide))
  have hmeas : AEStronglyMeasurable
      (fun x ↦ η x ^ (m - 1) * W1p.value u x *
        ⟪pLaplaceVec p (W1p.gradient u x), ∇ η x⟫_ℝ) (volume.restrict (ball 0 1)) :=
    ((hη_cd.continuous.pow (m - 1)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (W1p.value u))).mul
      (((continuous_pLaplaceVec hp).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (W1p.gradient u))).inner hgη_cont.aestronglyMeasurable)
  refine (((integrable_const (1 : ℝ)).add hgp).const_mul M_η).mono' hmeas ?_
  filter_upwards [hu_bdd] with x hux
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (hη0 x) _)]
  have hpow_le : ‖W1p.gradient u x‖ ^ (p - 1) ≤ 1 + ‖W1p.gradient u x‖ ^ p := by
    rcases le_or_gt ‖W1p.gradient u x‖ 1 with hle | hgt
    · calc ‖W1p.gradient u x‖ ^ (p - 1)
          ≤ 1 ^ (p - 1) := Real.rpow_le_rpow (norm_nonneg _) hle (by linarith)
        _ = 1 := Real.one_rpow _
        _ ≤ 1 + ‖W1p.gradient u x‖ ^ p := le_add_of_nonneg_right (by positivity)
    · calc ‖W1p.gradient u x‖ ^ (p - 1)
          ≤ ‖W1p.gradient u x‖ ^ p := Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
        _ ≤ 1 + ‖W1p.gradient u x‖ ^ p := le_add_of_nonneg_left zero_le_one
  calc η x ^ (m - 1) * |W1p.value u x| *
        |⟪pLaplaceVec p (W1p.gradient u x), ∇ η x⟫_ℝ|
      ≤ 1 * 1 * (‖W1p.gradient u x‖ ^ (p - 1) * ‖∇ η x‖) := by
        gcongr
        · exact pow_le_one₀ (hη0 x) (hη1 x)
        · exact abs_inner_pLaplaceVec_le hp _ _
    _ ≤ (1 + ‖W1p.gradient u x‖ ^ p) * M_η := by
        rw [one_mul, one_mul]
        exact mul_le_mul hpow_le (hgradM x) (norm_nonneg _) (by positivity)
    _ = M_η * (1 + ‖W1p.gradient u x‖ ^ p) := mul_comm _ _

private lemma caccioppoli_cutoff_identity {N : ℕ} {p M_η : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (ball 0 1)))
    (hf_bdd : ∀ᵐ x ∂volume.restrict (ball 0 1), |f x| ≤ 1)
    {u : W1p volume ⟨ball 0 1, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hu_bdd : ∀ᵐ x ∂volume.restrict (ball 0 1), |W1p.value u x| ≤ 1)
    (hpde : ∀ φ : 𝓓(⟨ball 0 1, isOpen_ball⟩, ℝ),
      ∫ x in ball 0 1, ⟪pLaplaceVec p (W1p.gradient u x),
        ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ = ∫ x in ball 0 1, f x * φ x)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hη_cpt : HasCompactSupport η) (hη_ts : tsupport η ⊆ ball 0 1)
    (hgradM : ∀ x, ‖∇ η x‖ ≤ M_η) (m : ℕ) (hm0 : m ≠ 0) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, η x ^ m * ‖W1p.gradient u x‖ ^ p =
      (∫ x in ball 0 1, f x * (η x ^ m * W1p.value u x)) -
        (m : ℝ) * ∫ x in ball 0 1,
          η x ^ (m - 1) * W1p.value u x * ⟪pLaplaceVec p (W1p.gradient u x), ∇ η x⟫_ℝ := by
  let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨ball 0 1, isOpen_ball⟩
  let ζ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ η x ^ m
  have hζ_cd : ContDiff ℝ ∞ ζ := hη_cd.pow m
  have hζ_cpt : HasCompactSupport ζ := hη_cpt.comp_left (zero_pow hm0)
  have hζ_ts : tsupport ζ ⊆ (B : Set (EuclideanSpace ℝ (Fin N))) :=
    (tsupport_comp_subset (g := fun t : ℝ ↦ t ^ m) (zero_pow hm0) η).trans hη_ts
  let M_ζ : ℝ := max 1 ((m : ℝ) * M_η)
  have hMζ0 : 0 ≤ M_ζ := le_trans zero_le_one (le_max_left _ _)
  have hζM : ∀ x, |ζ x| ≤ M_ζ := fun x ↦ by
    dsimp only [ζ]
    rw [abs_of_nonneg (pow_nonneg (hη0 x) m)]
    exact (pow_le_one₀ (hη0 x) (hη1 x)).trans (le_max_left _ _)
  have hgradζM : ∀ x, ‖∇ ζ x‖ ≤ M_ζ := fun x ↦ by
    dsimp only [ζ]
    rw [gradient_pow_cutoff hη_cd m x, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (hη0 x) _))]
    calc (m : ℝ) * η x ^ (m - 1) * ‖∇ η x‖
        ≤ (m : ℝ) * 1 * M_η := by
          gcongr
          · exact pow_le_one₀ (hη0 x) (hη1 x)
          · exact hgradM x
      _ = (m : ℝ) * M_η := by ring
      _ ≤ M_ζ := le_max_right _ _
  let w : W1p volume B (ENNReal.ofReal p) :=
    W1p.contDiffSMul ζ hζ_cd hMζ0 (fun x _ ↦ hζM x) (fun x _ ↦ hgradζM x) u
  have hw_mem : w ∈ w1p0Submodule volume B (ENNReal.ofReal p) :=
    W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport ENNReal.ofReal_ne_top hζ_cd hMζ0
      (fun x _ ↦ hζM x) (fun x _ ↦ hgradζM x) hζ_cpt hζ_ts u
  have hweq := pLaplace_weakEq_of_mem_w1p0 hp
    (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin N))) (r := 1)).ne
    hf_meas hf_bdd hpde hw_mem
  change ∫ x in ball 0 1, ⟪pLaplaceVec p (W1p.gradient u x), W1p.gradient w x⟫_ℝ =
      ∫ x in ball 0 1, f x * W1p.value w x at hweq
  have hw_val : ∀ᵐ x ∂volume.restrict (ball 0 1), W1p.value w x = η x ^ m * W1p.value u x := by
    filter_upwards [W1p.value_contDiffSMul_ae hζ_cd hMζ0 (fun x _ ↦ hζM x)
      (fun x _ ↦ hgradζM x) u] with x hx
    simpa [ζ, smul_eq_mul] using hx
  have hw_grad : ∀ᵐ x ∂volume.restrict (ball 0 1), W1p.gradient w x =
      η x ^ m • W1p.gradient u x +
        ((m : ℝ) * η x ^ (m - 1) * W1p.value u x) • ∇ η x := by
    filter_upwards [W1p.gradient_contDiffSMul_ae hζ_cd hMζ0 (fun x _ ↦ hζM x)
      (fun x _ ↦ hgradζM x) u] with x hx
    rw [hx]
    dsimp only [ζ]
    rw [gradient_pow_cutoff hη_cd m x, smul_smul]
    congr 2; ring
  have hT₁_int := integrable_unitBall_cacc_T1 hp u hη_cd hη0 hη1 m
  have hT₂_int := integrable_unitBall_cacc_T2 hp hu_bdd hη_cd hη0 hη1 hgradM m
  have hlhs_eq : ∫ x in ball 0 1, ⟪pLaplaceVec p (W1p.gradient u x), W1p.gradient w x⟫_ℝ =
      (∫ x in ball 0 1, η x ^ m * ‖W1p.gradient u x‖ ^ p) +
        (m : ℝ) * ∫ x in ball 0 1,
          η x ^ (m - 1) * W1p.value u x * ⟪pLaplaceVec p (W1p.gradient u x), ∇ η x⟫_ℝ := by
    have hae : (fun x ↦ ⟪pLaplaceVec p (W1p.gradient u x), W1p.gradient w x⟫_ℝ)
        =ᵐ[volume.restrict (ball 0 1)]
        fun x ↦ η x ^ m * ‖W1p.gradient u x‖ ^ p +
          (m : ℝ) * (η x ^ (m - 1) * W1p.value u x *
            ⟪pLaplaceVec p (W1p.gradient u x), ∇ η x⟫_ℝ) := by
      filter_upwards [hw_grad] with x hx
      rw [hx, inner_add_right, inner_smul_right, inner_smul_right, inner_pLaplaceVec_self hp]
      ring
    rw [integral_congr_ae hae, integral_add hT₁_int (hT₂_int.const_mul (m : ℝ)),
      integral_const_mul]
  have hrhs_eq : ∫ x in ball 0 1, f x * W1p.value w x =
      ∫ x in ball 0 1, f x * (η x ^ m * W1p.value u x) :=
    integral_congr_ae (hw_val.mono fun x hx ↦ by dsimp only; rw [hx])
  linarith [hweq, hlhs_eq, hrhs_eq]

/-- **Interior $L^p$ Caccioppoli gradient estimate on the unit ball.**
For every $1 < p < \infty$, every measurable forcing $|f| \le 1$ a.e. on $B_1(0)$, and every
weak solution $u \in W^{1,p}(B_1(0))$ of $-\Delta_p u = f$ with $|u| \le 1$ a.e. on $B_1(0)$,
one has $\int_{B_{3/4}(0)} |\nabla u|^p \le C_{\mathrm{cac}}(N, p)$ for a constant depending
only on $N$ and $p$. -/
theorem pLaplace_unitBall_caccioppoli {N : ℕ} {p : ℝ} (hp : 1 < p) :
    ∃ C_cac : ℝ, 0 < C_cac ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)] {f : EuclideanSpace ℝ (Fin N) → ℝ},
        AEStronglyMeasurable f (volume.restrict (ball 0 1)) →
        (∀ᵐ x ∂volume.restrict (ball 0 1), |f x| ≤ 1) →
        ∀ {u : W1p volume ⟨ball 0 1, isOpen_ball⟩ (ENNReal.ofReal p)},
          (∀ᵐ x ∂volume.restrict (ball 0 1), |W1p.value u x| ≤ 1) →
          (∀ φ : 𝓓(⟨ball 0 1, isOpen_ball⟩, ℝ),
            ∫ x in ball 0 1,
              ⟪pLaplaceVec p (W1p.gradient u x),
                ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
            ∫ x in ball 0 1, f x * φ x) →
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), ‖W1p.gradient u x‖ ^ p ≤ C_cac := by
  obtain ⟨η, M_η, hη_cd, hη_rng, hη_one, hη_cpt, hη_ts, hMη0, _, hgradM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (3 / 4)).exists_contDiff_cutoff_with_bounds
      isOpen_ball (closedBall_subset_ball (by norm_num : (3 / 4 : ℝ) < 1))
  have hη0 : ∀ x, 0 ≤ η x := fun x ↦ (hη_rng (mem_range_self x)).1
  have hη1 : ∀ x, η x ≤ 1 := fun x ↦ (hη_rng (mem_range_self x)).2
  let m : ℕ := Nat.ceil p
  have hm : p ≤ (m : ℝ) := Nat.le_ceil p
  have hm0 : m ≠ 0 := (Nat.ceil_pos.mpr (zero_lt_one.trans hp)).ne'
  let v₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hv₁_pos : 0 < v₁ := measureReal_ball_pos volume 0 one_pos
  let C_y : ℝ := (2 : ℝ) ^ (p - 1) * ((m : ℝ) * M_η) ^ p
  let C_cac : ℝ := 2 * v₁ * (1 + C_y)
  have hCcac_pos : 0 < C_cac := by positivity
  refine ⟨C_cac, hCcac_pos, ?_⟩
  intro _ f hf_meas hf_bdd u hu_bdd hpde
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hid := caccioppoli_cutoff_identity hp hf_meas hf_bdd hu_bdd hpde hη_cd hη0 hη1 hη_cpt
    hη_ts hgradM m hm0
  have hT₁_int := integrable_unitBall_cacc_T1 hp u hη_cd hη0 hη1 m
  have hT₂_int := integrable_unitBall_cacc_T2 hp hu_bdd hη_cd hη0 hη1 hgradM m
  have hT₃_int : Integrable (fun x ↦ f x * (η x ^ m * W1p.value u x))
      (volume.restrict (ball 0 1)) := by
    have hmeas : AEStronglyMeasurable (fun x ↦ f x * (η x ^ m * W1p.value u x))
        (volume.restrict (ball 0 1)) :=
      hf_meas.mul ((hη_cd.continuous.pow m).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (W1p.value u)))
    refine (integrable_const (1 : ℝ)).mono' hmeas ?_
    filter_upwards [hf_bdd, hu_bdd] with x hfx hux
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (hη0 x) m)]
    calc |f x| * (η x ^ m * |W1p.value u x|)
        ≤ 1 * (1 * 1) :=
          mul_le_mul hfx
            (mul_le_mul (pow_le_one₀ (hη0 x) (hη1 x)) hux (abs_nonneg _) zero_le_one)
            (mul_nonneg (pow_nonneg (hη0 x) m) (abs_nonneg _)) zero_le_one
      _ = 1 := by ring
  have hT₃_le : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      f x * (η x ^ m * W1p.value u x) ≤ v₁ := by
    calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, f x * (η x ^ m * W1p.value u x)
        ≤ ∫ _ in ball (0 : EuclideanSpace ℝ (Fin N)) 1, (1 : ℝ) := by
          refine integral_mono_ae hT₃_int (integrable_const (1 : ℝ)) ?_
          filter_upwards [hf_bdd, hu_bdd] with x hfx hux
          calc f x * (η x ^ m * W1p.value u x)
              ≤ |f x * (η x ^ m * W1p.value u x)| := le_abs_self _
            _ = |f x| * (η x ^ m * |W1p.value u x|) := by
                rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (hη0 x) m)]
            _ ≤ 1 * (1 * 1) :=
                mul_le_mul hfx
                  (mul_le_mul (pow_le_one₀ (hη0 x) (hη1 x)) hux (abs_nonneg _) zero_le_one)
                  (mul_nonneg (pow_nonneg (hη0 x) m) (abs_nonneg _)) zero_le_one
            _ = 1 := by ring
      _ = v₁ := by simp [v₁]
  have hT₂_le : -(m : ℝ) * ∫ x in ball 0 1,
        η x ^ (m - 1) * W1p.value u x * ⟪pLaplaceVec p (W1p.gradient u x), ∇ η x⟫_ℝ ≤
      (1 / 2 : ℝ) * (∫ x in ball 0 1, η x ^ m * ‖W1p.gradient u x‖ ^ p) + v₁ * C_y := by
    have hrhs_int : Integrable (fun x ↦ (1 / 2 : ℝ) * (η x ^ m * ‖W1p.gradient u x‖ ^ p) + C_y)
        (volume.restrict (ball 0 1)) :=
      (hT₁_int.const_mul _).add (integrable_const _)
    have hpt : ∀ᵐ x ∂volume.restrict (ball 0 1),
        -(m : ℝ) * (η x ^ (m - 1) * W1p.value u x *
          ⟪pLaplaceVec p (W1p.gradient u x), ∇ η x⟫_ℝ) ≤
          (1 / 2 : ℝ) * (η x ^ m * ‖W1p.gradient u x‖ ^ p) + C_y := by
      filter_upwards [hu_bdd] with x hux
      have hη_nn : 0 ≤ η x := hη0 x
      have h1 : -(m : ℝ) * (η x ^ (m - 1) * W1p.value u x *
            ⟪pLaplaceVec p (W1p.gradient u x), ∇ η x⟫_ℝ) ≤
          (m : ℝ) * η x ^ (m - 1) * ‖W1p.gradient u x‖ ^ (p - 1) * M_η := by
        calc -(m : ℝ) * (η x ^ (m - 1) * W1p.value u x *
              ⟪pLaplaceVec p (W1p.gradient u x), ∇ η x⟫_ℝ)
            = -((m : ℝ) * (η x ^ (m - 1) * W1p.value u x *
                ⟪pLaplaceVec p (W1p.gradient u x), ∇ η x⟫_ℝ)) := neg_mul _ _
          _ ≤ |(m : ℝ) * (η x ^ (m - 1) * W1p.value u x *
                ⟪pLaplaceVec p (W1p.gradient u x), ∇ η x⟫_ℝ)| := neg_le_abs _
          _ = (m : ℝ) * η x ^ (m - 1) * |W1p.value u x| *
                |⟪pLaplaceVec p (W1p.gradient u x), ∇ η x⟫_ℝ| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
                abs_of_nonneg (pow_nonneg (hη0 x) _)]
              ring
          _ ≤ (m : ℝ) * η x ^ (m - 1) * 1 * (‖W1p.gradient u x‖ ^ (p - 1) * ‖∇ η x‖) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left hux (by positivity))
                (abs_inner_pLaplaceVec_le hp _ _) (abs_nonneg _) (by positivity)
          _ ≤ (m : ℝ) * η x ^ (m - 1) * 1 * (‖W1p.gradient u x‖ ^ (p - 1) * M_η) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hgradM x) (by positivity)) (by positivity)
          _ = (m : ℝ) * η x ^ (m - 1) * ‖W1p.gradient u x‖ ^ (p - 1) * M_η := by ring
      exact h1.trans (pointwise_young_unitBall hp hm (hη0 x) (hη1 x) (norm_nonneg _) hMη0)
    calc -(m : ℝ) * ∫ x in ball 0 1,
          η x ^ (m - 1) * W1p.value u x * ⟪pLaplaceVec p (W1p.gradient u x), ∇ η x⟫_ℝ
        = ∫ x in ball 0 1, -(m : ℝ) * (η x ^ (m - 1) * W1p.value u x *
            ⟪pLaplaceVec p (W1p.gradient u x), ∇ η x⟫_ℝ) := by rw [← integral_const_mul]
      _ ≤ ∫ x in ball 0 1, ((1 / 2 : ℝ) * (η x ^ m * ‖W1p.gradient u x‖ ^ p) + C_y) :=
          integral_mono_ae (hT₂_int.const_mul _) hrhs_int hpt
      _ = (1 / 2 : ℝ) * (∫ x in ball 0 1, η x ^ m * ‖W1p.gradient u x‖ ^ p) + v₁ * C_y := by
          rw [integral_add (hT₁_int.const_mul _) (integrable_const _), integral_const_mul,
            setIntegral_const, smul_eq_mul, mul_comm v₁ C_y]
  have hT₁_le : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      η x ^ m * ‖W1p.gradient u x‖ ^ p ≤ C_cac := by
    have _hcomb : (1 / 2 : ℝ) * ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
        η x ^ m * ‖W1p.gradient u x‖ ^ p ≤ v₁ * (1 + C_y) := by linarith
    calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, η x ^ m * ‖W1p.gradient u x‖ ^ p
        = 2 * ((1 / 2 : ℝ) * ∫ x in ball 0 1, η x ^ m * ‖W1p.gradient u x‖ ^ p) := by ring
      _ ≤ 2 * (v₁ * (1 + C_y)) := by linarith
      _ = C_cac := by dsimp only [C_cac]; ring
  have hsub_ball : ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4) ⊆ ball 0 1 :=
    ball_subset_ball (by norm_num)
  have hball_le_T₁ :
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), ‖W1p.gradient u x‖ ^ p ≤
        ∫ x in ball 0 1, η x ^ m * ‖W1p.gradient u x‖ ^ p := by
    have heq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), ‖W1p.gradient u x‖ ^ p =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) (3 / 4), η x ^ m * ‖W1p.gradient u x‖ ^ p := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      have hηx : η x = 1 := interior_subset (hη_one (ball_subset_closedBall hx))
      simp only [hηx, one_pow, one_mul]
    rw [heq]
    exact setIntegral_mono_set hT₁_int
      (Eventually.of_forall fun x ↦ mul_nonneg (pow_nonneg (hη0 x) m) (by positivity))
      (Eventually.of_forall hsub_ball)
  exact hball_le_T₁.trans hT₁_le

end UnitBallCaccioppoli

/-! ### 2. Unit-ball $C^{1,\alpha}$ gradient regularity via Campanato excess decay -/

section UnitBallC1Alpha

private lemma metricPLaplaceVec_id_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (ξ : E) :
    metricPLaplaceVec p (ContinuousLinearMap.id ℝ E) ξ = pLaplaceVec p ξ := by
  rw [metricPLaplaceVec_def, pLaplaceVec_def, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg ξ)]
  congr 2; ring

private lemma restrict_closedBall_eq_restrict_ball' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (z : E) (r : ℝ) :
    (volume : Measure E).restrict (closedBall z r) =
      (volume : Measure E).restrict (ball z r) :=
  Measure.restrict_congr_set <| ae_eq_set.mpr
    ⟨by rw [closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume z r,
      by rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]⟩

private lemma volume_real_ball_eq' {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ}
    (hr : 0 < r) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (ball z r) =
      r ^ ((n : ℝ) + 1) *
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real
          (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 :=
    finrank_euclideanSpace_fin
  rw [measureReal_def, volume.addHaar_ball_of_pos z hr, hdim, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le (n + 1)), ← measureReal_def,
    ← Real.rpow_natCast r (n + 1)]
  norm_cast

private lemma setAverage_norm_le_rpow_setAverage_rpow' {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F]
    {p : ℝ} (hp : 1 < p) {s : Set E}
    (hs_pos : 0 < (volume : Measure E).real s) (hs_fin : (volume : Measure E) s ≠ ⊤)
    {g : E → F} (hg : MemLp g (ENNReal.ofReal p) (volume.restrict s)) :
    ⨍ x in s, ‖g x‖ ≤ (⨍ x in s, ‖g x‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set q : ℝ := p / (p - 1)
  have hq1 : 1 < q := by dsimp only [q]; rw [one_lt_div hp1]; linarith
  have hconj : Real.HolderConjugate q p :=
    Real.holderConjugate_iff.mpr ⟨hq1, by dsimp only [q]; field_simp [hp0.ne', hp1.ne']; ring⟩
  have : IsFiniteMeasure ((volume : Measure E).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs_fin.lt_top⟩
  have hhold : ∫ x in s, (1 : ℝ) * ‖g x‖ ≤
      (∫ _ in s, (1 : ℝ) ^ q) ^ (1 / q) * (∫ x in s, ‖g x‖ ^ p) ^ (1 / p) :=
    integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Eventually.of_forall fun (_ : E) ↦ zero_le_one)
      (Eventually.of_forall fun x ↦ norm_nonneg (g x))
      (memLp_const (1 : ℝ)) hg.norm
  simp only [one_mul, Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one] at hhold
  have hq_exp : 1 / q = 1 - 1 / p := by dsimp only [q]; field_simp [hp0.ne', hp1.ne']
  have havg_eq : (volume : Measure E).real s ^ (1 / q) / (volume : Measure E).real s =
      ((volume : Measure E).real s)⁻¹ ^ (1 / p) := by
    rw [hq_exp, Real.rpow_sub hs_pos, Real.rpow_one, div_div, mul_comm, ← div_div,
      div_self hs_pos.ne', Real.inv_rpow hs_pos.le, one_div]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  calc ((volume : Measure E).real s)⁻¹ * ∫ x in s, ‖g x‖
      ≤ ((volume : Measure E).real s)⁻¹ *
          ((volume : Measure E).real s ^ (1 / q) * (∫ x in s, ‖g x‖ ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hhold (inv_nonneg.mpr hs_pos.le)
    _ = ((volume : Measure E).real s ^ (1 / q) / (volume : Measure E).real s) *
          (∫ x in s, ‖g x‖ ^ p) ^ (1 / p) := by ring
    _ = ((volume : Measure E).real s)⁻¹ ^ (1 / p) * (∫ x in s, ‖g x‖ ^ p) ^ (1 / p) := by
        rw [havg_eq]
    _ = (((volume : Measure E).real s)⁻¹ * ∫ x in s, ‖g x‖ ^ p) ^ (1 / p) := by
        rw [← Real.mul_rpow (inv_nonneg.mpr hs_pos.le)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]

private lemma ball_subset_three_quarters {E : Type*} [NormedAddCommGroup E]
    {z : E} (hz : z ∈ ball (0 : E) (1 / 2)) {r : ℝ} (hr : r ≤ 1 / 4) :
    ball z r ⊆ ball (0 : E) (3 / 4) := fun y hy ↦ by
  rw [mem_ball] at hz hy ⊢
  calc dist y 0 ≤ dist y z + dist z 0 := dist_triangle y z 0
    _ < r + 1 / 2 := add_lt_add hy hz
    _ ≤ 3 / 4 := by linarith

private lemma unitBall_morrey_step {n : ℕ} {p η δ A_G B_G ε₀ C_it r₀ C_cac : ℝ}
    (hp0 : 0 < p) (hη0 : 0 < η) (hδ0 : 0 < δ) (hAG : 0 < A_G) (hBG : 0 < B_G)
    (hCit : 0 < C_it) (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 4) (hr₀_η : r₀ ^ η ≤ ε₀)
    (hiter : ∀ {φ : ℝ → ℝ} {R' B ε : ℝ}, 0 ≤ B → ε ≤ ε₀ →
      MonotoneOn φ (Ioc 0 R') → (∀ r ∈ Ioc 0 R', 0 ≤ φ r) →
      (∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R' →
        φ ρ ≤ A_G * ((ρ / r) ^ ((n : ℝ) + 1) + ε) * φ r + B * r ^ ((n : ℝ) + 1 - δ)) →
      ∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R' →
        φ ρ ≤ C_it * ((ρ / r) ^ ((n : ℝ) + 1 - δ) * φ r + B * ρ ^ ((n : ℝ) + 1 - δ)))
    [Fact (1 ≤ ENNReal.ofReal p)]
    {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hcac : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4), ‖W1p.gradient u x‖ ^ p ≤
      C_cac)
    (hdecay_G : ∀ {z : EuclideanSpace ℝ (Fin (n + 1))}, z ∈ ball 0 (1 / 2) → ∀ {s r : ℝ},
      0 < s → s ≤ r → r ≤ r₀ →
      ∫ x in ball z s, ‖W1p.gradient u x‖ ^ p ≤
        A_G * ((s / r) ^ ((n : ℝ) + 1) + r ^ η) *
          (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) + B_G * r ^ ((n : ℝ) + 2)) :
    ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2), ∀ r, 0 < r → r ≤ r₀ →
      ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p ≤
        (C_it * (r₀ ^ (-((n : ℝ) + 1 - δ)) * C_cac + B_G)) * r ^ ((n : ℝ) + 1 - δ) := by
  have hu_int_1 :
      IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ p)
        (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) volume := by
    change Integrable _ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    simpa only [ENNReal.toReal_ofReal hp0.le, Opens.coe_mk] using
      (Lp.memLp (W1p.gradient u)).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hu_int_34 :
      IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ p)
        (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4)) volume :=
    hu_int_1.mono_set (ball_subset_ball (by norm_num))
  have hr₀_le1 : r₀ ≤ 1 := hr₀_le.trans (by norm_num)
  intro z hz r hr0 hrr₀
  let φ : ℝ → ℝ := fun t ↦ ∫ x in ball z t, ‖W1p.gradient u x‖ ^ p
  have hφ_nn : ∀ t ∈ Ioc 0 r₀, 0 ≤ φ t := fun _ _ ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hφ_mono : MonotoneOn φ (Ioc 0 r₀) := fun _ _ _ hb hab ↦
    setIntegral_mono_set
      (hu_int_34.mono_set (ball_subset_three_quarters hz (hb.2.trans hr₀_le)))
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (Eventually.of_forall (ball_subset_ball hab))
  have hφ_step : ∀ s t, 0 < s → s ≤ t → t ≤ r₀ →
      φ s ≤ A_G * ((s / t) ^ ((n : ℝ) + 1) + r₀ ^ η) * φ t +
        B_G * t ^ ((n : ℝ) + 1 - δ) := fun s t hs hst htr₀ ↦ by
    have ht0 : 0 < t := hs.trans_le hst
    exact (hdecay_G hz hs hst htr₀).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Real.rpow_le_rpow ht0.le htr₀ hη0.le)) hAG.le) (hφ_nn t ⟨ht0, htr₀⟩))
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht0 (htr₀.trans hr₀_le1) (by linarith)) hBG.le))
  have hbound := hiter hBG.le hr₀_η hφ_mono hφ_nn hφ_step r r₀ hr0 hrr₀ le_rfl
  have hφr₀_le : φ r₀ ≤ C_cac := (setIntegral_mono_set hu_int_34
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (Eventually.of_forall (ball_subset_three_quarters hz hr₀_le))).trans hcac
  refine (hbound.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hφr₀_le
    (Real.rpow_nonneg (div_nonneg hr0.le hr₀_pos.le) _)) le_rfl) hCit.le)).trans_eq ?_
  rw [Real.div_rpow hr0.le hr₀_pos.le, div_eq_mul_inv, ← Real.rpow_neg hr₀_pos.le]
  ring

private lemma unitBall_osc_step {n : ℕ} {p α₀ η β δ σ A_E B_E r₀ K_M : ℝ}
    (hp : 1 < p) (hη1 : η ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hδ0 : 0 < δ)
    (hδ_le_η2 : δ ≤ η / 2) (hδ_le_α : δ ≤ (1 - β) * α₀ / 2)
    (hσ_le_η : σ ≤ η / 4) (hσ_le_α : σ ≤ (1 - β) * α₀ / 2)
    (hβ_eq : β * ((n : ℝ) + 1 + η / 2) = (n : ℝ) + 1 + η / 4)
    (hAE : 0 < A_E) (hBE : 0 < B_E) (hKM : 0 < K_M)
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 4)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hdecay_E : ∀ {z : EuclideanSpace ℝ (Fin (n + 1))}, z ∈ ball 0 (1 / 2) → ∀ {s r : ℝ},
      0 < s → s ≤ r → r ≤ r₀ →
      ∫ x in ball z s, ‖W1p.gradient u x - ⨍ y in ball z s, W1p.gradient u y‖ ^ p ≤
        A_E * ((s / r) ^ ((n : ℝ) + 1 + α₀) + r ^ η) *
          (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) + B_E * r ^ ((n : ℝ) + 2))
    (hMorrey : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2),
      ∀ r, 0 < r → r ≤ r₀ →
      ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p ≤ K_M * r ^ ((n : ℝ) + 1 - δ)) :
    let r₁ := min r₀ (r₀ ^ (1 / β))
    let M_osc := ((2 * A_E * K_M + B_E) /
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real
        (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ^ (1 / p)
    ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2), ∀ t, 0 < t → t ≤ r₁ →
      ⨍ y in closedBall z t,
          ‖W1p.gradient u y - ⨍ w in closedBall z t, W1p.gradient u w‖ ≤
        M_osc * t ^ (σ / p) := by
  intro r₁ M_osc z hz t ht0 htr₁
  have hv₀_pos :
      0 < (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real
        (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    measureReal_ball_pos volume 0 one_pos
  have htr₀ : t ≤ r₀ := htr₁.trans (min_le_left _ _)
  have ht1 : t ≤ 1 := htr₀.trans (hr₀_le.trans (by norm_num))
  have hr_pos : 0 < t ^ β := Real.rpow_pos_of_pos ht0 β
  have htr : t ≤ t ^ β := by
    conv_lhs => rw [← Real.rpow_one t]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hβ1.le
  have hrr₀ : t ^ β ≤ r₀ := by
    have h2 := Real.rpow_le_rpow ht0.le (htr₁.trans (min_le_right _ _)) hβ0.le
    rwa [← Real.rpow_mul hr₀_pos.le, one_div_mul_cancel hβ0.ne', Real.rpow_one] at h2
  have hexp1 : (t / t ^ β) ^ ((n : ℝ) + 1 + α₀) * (t ^ β) ^ ((n : ℝ) + 1 - δ) ≤
      t ^ ((n : ℝ) + 1 + σ) := by
    rw [Real.div_rpow ht0.le hr_pos.le, div_eq_mul_inv, ← Real.rpow_mul ht0.le,
      ← Real.rpow_neg ht0.le, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
    refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_
    have hβδ : β * δ ≤ δ := mul_le_of_le_one_left hδ0.le hβ1.le
    linarith [show ((n : ℝ) + 1 + α₀) + -(β * ((n : ℝ) + 1 + α₀)) + β * ((n : ℝ) + 1 - δ) =
      ((n : ℝ) + 1) + (1 - β) * α₀ - β * δ by ring]
  have hexp2 : (t ^ β) ^ η * (t ^ β) ^ ((n : ℝ) + 1 - δ) ≤ t ^ ((n : ℝ) + 1 + σ) := by
    rw [← Real.rpow_add hr_pos, ← Real.rpow_mul ht0.le]
    refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_
    linarith [mul_le_mul_of_nonneg_left
      (show (n : ℝ) + 1 + η / 2 ≤ η + ((n : ℝ) + 1 - δ) by linarith) hβ0.le]
  have hexp3 : (t ^ β) ^ ((n : ℝ) + 2) ≤ t ^ ((n : ℝ) + 1 + σ) := by
    rw [← Real.rpow_mul ht0.le]
    refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_
    linarith [mul_le_mul_of_nonneg_left
      (show (n : ℝ) + 1 + η / 2 ≤ (n : ℝ) + 2 by linarith) hβ0.le]
  have hLp_int : ∫ y in ball z t, ‖W1p.gradient u y - ⨍ w in ball z t, W1p.gradient u w‖ ^ p ≤
      (2 * A_E * K_M + B_E) * t ^ ((n : ℝ) + 1 + σ) := by
    have h1 := (hdecay_E hz ht0 htr hrr₀).trans (add_le_add (mul_le_mul_of_nonneg_left
      (hMorrey z hz (t ^ β) hr_pos hrr₀) (mul_nonneg hAE.le (by positivity))) le_rfl)
    have hAK : 0 ≤ A_E * K_M := mul_nonneg hAE.le hKM.le
    calc ∫ y in ball z t, ‖W1p.gradient u y - ⨍ w in ball z t, W1p.gradient u w‖ ^ p
        ≤ A_E * K_M * ((t / t ^ β) ^ ((n : ℝ) + 1 + α₀) * (t ^ β) ^ ((n : ℝ) + 1 - δ)) +
            A_E * K_M * ((t ^ β) ^ η * (t ^ β) ^ ((n : ℝ) + 1 - δ)) +
            B_E * (t ^ β) ^ ((n : ℝ) + 2) := by linarith
      _ ≤ A_E * K_M * t ^ ((n : ℝ) + 1 + σ) + A_E * K_M * t ^ ((n : ℝ) + 1 + σ) +
            B_E * t ^ ((n : ℝ) + 1 + σ) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hexp1 hAK)
            (mul_le_mul_of_nonneg_left hexp2 hAK)) (mul_le_mul_of_nonneg_left hexp3 hBE.le)
      _ = (2 * A_E * K_M + B_E) * t ^ ((n : ℝ) + 1 + σ) := by ring
  have hLp_avg : ⨍ y in ball z t, ‖W1p.gradient u y - ⨍ w in ball z t, W1p.gradient u w‖ ^ p ≤
      ((2 * A_E * K_M + B_E) /
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real
          (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) * t ^ σ := by
    rw [setAverage_eq, smul_eq_mul, volume_real_ball_eq' z ht0]
    refine (mul_le_mul_of_nonneg_left hLp_int (by positivity :
      (0 : ℝ) ≤ (t ^ ((n : ℝ) + 1) *
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real
          (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))⁻¹)).trans_eq ?_
    rw [Real.rpow_add ht0 ((n : ℝ) + 1) σ]
    field_simp [(Real.rpow_pos_of_pos ht0 _).ne', hv₀_pos.ne']
  have hsub_t : ball z t ⊆ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    (ball_subset_three_quarters hz (htr₀.trans hr₀_le)).trans (ball_subset_ball (by norm_num))
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin (n +
    1)))).restrict (ball z t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have h1 := setAverage_norm_le_rpow_setAverage_rpow' hp (measureReal_ball_pos volume z ht0)
    measure_ball_lt_top.ne (((Lp.memLp (W1p.gradient u)).mono_measure
      (Measure.restrict_mono_set volume hsub_t)).sub
        (memLp_const (⨍ w in ball z t, W1p.gradient u w)))
  have h2 := Real.rpow_le_rpow (average_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    hLp_avg (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht0.le σ),
    ← Real.rpow_mul ht0.le, mul_one_div] at h2
  simpa only [Pi.sub_apply, restrict_closedBall_eq_restrict_ball'] using h1.trans h2

private lemma unitBall_avg_bound {n : ℕ} {p r₁ C_cac : ℝ} (hp : 1 < p)
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ 1 / 4)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {u : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hcac : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4), ‖W1p.gradient u x‖ ^ p ≤
      C_cac)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ ball 0 (1 / 2)) :
    let B_avg := (C_cac / (r₁ ^ ((n : ℝ) + 1) *
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real
        (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) ^ (1 / p)
    IntegrableOn (W1p.gradient u : _ → EuclideanSpace ℝ (Fin (n + 1))) (closedBall z r₁) volume ∧
      (⨍ y in ball z r₁, ‖W1p.gradient u y‖ ≤ B_avg) ∧
      ‖⨍ y in closedBall z r₁, W1p.gradient u y‖ ≤ B_avg := by
  intro B_avg
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv₀_pos :
      0 < (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real
        (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    measureReal_ball_pos volume 0 one_pos
  have hsub_34 : ball z r₁ ⊆ ball 0 (3 / 4) := ball_subset_three_quarters hz hr₁_le
  have hsub_1 : ball z r₁ ⊆ ball 0 1 := hsub_34.trans (ball_subset_ball (by norm_num))
  have hinc : IntegrableOn (W1p.gradient u : _ → EuclideanSpace ℝ (Fin (n + 1)))
      (closedBall z r₁) volume := by
    change Integrable _ (volume.restrict (closedBall z r₁))
    rw [restrict_closedBall_eq_restrict_ball']
    have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
        (ball z r₁)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact ((Lp.memLp (W1p.gradient u)).mono_measure
      (Measure.restrict_mono_set volume hsub_1)).integrable
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le)
  have hu_int_34 :
      IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ p)
        (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4)) volume := by
    have h1 : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ p)
        (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) volume := by
      change Integrable _ (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
      simpa only [ENNReal.toReal_ofReal hp0.le, Opens.coe_mk] using
        (Lp.memLp (W1p.gradient u)).integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    exact h1.mono_set (ball_subset_ball (by norm_num))
  have hvol_pos := measureReal_ball_pos volume z hr₁_pos
  have h2 := setAverage_norm_le_rpow_setAverage_rpow' hp hvol_pos measure_ball_lt_top.ne
    ((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono_set volume hsub_1))
  have h3 : ⨍ y in ball z r₁, ‖W1p.gradient u y‖ ^ p ≤
      C_cac / (r₁ ^ ((n : ℝ) + 1) *
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real
          (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
    rw [setAverage_eq, smul_eq_mul, volume_real_ball_eq' z hr₁_pos, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (setIntegral_mono_set hu_int_34
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (Eventually.of_forall hsub_34)).trans hcac
  have havg_norm_le : ⨍ y in ball z r₁, ‖W1p.gradient u y‖ ≤ B_avg :=
    h2.trans (Real.rpow_le_rpow
      (average_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) h3 (by positivity))
  refine ⟨hinc, havg_norm_le, ?_⟩
  rw [restrict_closedBall_eq_restrict_ball']
  have h1 : ‖⨍ y in ball z r₁, W1p.gradient u y‖ ≤ ⨍ y in ball z r₁, ‖W1p.gradient u y‖ := by
    rw [setAverage_eq, setAverage_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hvol_pos.le), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (inv_nonneg.mpr hvol_pos.le)
  exact h1.trans havg_norm_le

/-- **Normalized unit-ball Tolksdorf--DiBenedetto $C^{1,\alpha}$ gradient estimate.**
For every $N \ge 1$ and $1 < p < \infty$, there exist constants $C(N, p) > 0$ and
$\alpha(N, p) \in (0, 1)$ depending only on $N$ and $p$ such that every weak solution
$u \in W^{1,p}(B_1(0))$ of $-\Delta_p u = f$ with $|u| \le 1$ and $|f| \le 1$ a.e. on $B_1(0)$
admits a $C^1$ representative $v$ on $B_{1/2}(0)$ agreeing a.e. with $u$ and $\nabla u$, with
$\|\nabla v(x)\| \le C$ and $\|\nabla v(x) - \nabla v(y)\| \le C \|x - y\|^\alpha$ for all
$x, y \in B_{1/2}(0)$. -/
theorem pLaplace_unitBall_c1alpha_bound {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p) :
    ∃ C α : ℝ, 0 < C ∧ α ∈ Set.Ioo 0 1 ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)] {f : EuclideanSpace ℝ (Fin N) → ℝ},
        AEStronglyMeasurable f (volume.restrict (ball 0 1)) →
        (∀ᵐ x ∂volume.restrict (ball 0 1), |f x| ≤ 1) →
        ∀ {u : W1p volume ⟨ball 0 1, isOpen_ball⟩ (ENNReal.ofReal p)},
          (∀ᵐ x ∂volume.restrict (ball 0 1), |W1p.value u x| ≤ 1) →
          (∀ φ : 𝓓(⟨ball 0 1, isOpen_ball⟩, ℝ),
            ∫ x in ball 0 1,
              ⟪pLaplaceVec p (W1p.gradient u x),
                ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
            ∫ x in ball 0 1, f x * φ x) →
          ∃ v : EuclideanSpace ℝ (Fin N) → ℝ,
            ContDiffOn ℝ 1 v (ball 0 (1 / 2)) ∧
            W1p.value u =ᵐ[volume.restrict (ball 0 (1 / 2))] v ∧
            W1p.gradient u =ᵐ[volume.restrict (ball 0 (1 / 2))] ∇ v ∧
            (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), ‖∇ v x‖ ≤ C) ∧
            (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), ∀ y ∈ ball 0 (1 / 2),
              ‖∇ v x - ∇ v y‖ ≤ C * ‖x - y‖ ^ α) := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne N) with ⟨n, rfl⟩
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨C_cac, hCcac_pos, hcac⟩ := pLaplace_unitBall_caccioppoli (N := n + 1) hp
  obtain ⟨α₀, hα₀0, _, hGE⟩ := exists_metricPLaplace_growth_and_excess (n := n) hp
  obtain ⟨A_G, B_G, A_E, B_E, hAG, hBG, hAE, hBE, hdecay⟩ :=
    hGE zero_lt_one le_rfl le_rfl zero_lt_one le_rfl le_rfl zero_le_one
  let η : ℝ := min (p / 2) 1
  have hη0 : 0 < η := lt_min (half_pos hp0) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  let β : ℝ := ((n : ℝ) + 1 + η / 4) / ((n : ℝ) + 1 + η / 2)
  have hden_pos : 0 < (n : ℝ) + 1 + η / 2 := by positivity
  have hβ0 : 0 < β := div_pos (by positivity) hden_pos
  have hβ1 : β < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hβ_eq : β * ((n : ℝ) + 1 + η / 2) = (n : ℝ) + 1 + η / 4 := by
    dsimp only [β]; field_simp [hden_pos.ne']
  let δ : ℝ := min (η / 2) ((1 - β) * α₀ / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hη0) (by linarith [mul_pos (sub_pos.mpr hβ1) hα₀0])
  let σ : ℝ := min (η / 4) ((1 - β) * α₀ / 2)
  have hσ0 : 0 < σ := lt_min (by positivity) (by linarith [mul_pos (sub_pos.mpr hβ1) hα₀0])
  have hσ_lt1 : σ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let α : ℝ := σ / p
  have hα0 : 0 < α := div_pos hσ0 hp0
  have hα1 : α < 1 := (div_lt_one hp0).mpr (hσ_lt1.trans hp)
  obtain ⟨ε₀, C_it, hε₀, hCit, hiter⟩ :=
    TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add
      (A := A_G) (α := (n : ℝ) + 1) (β := (n : ℝ) + 1 - δ) (γ := (n : ℝ) + 1 - δ)
      hAG.le (by linarith) (by linarith)
  let r₀ : ℝ := min (1 / 4 : ℝ) (min ε₀ 1 ^ (1 / η))
  have hr₀_pos : 0 < r₀ :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (lt_min hε₀ one_pos) _)
  have hr₀_le : r₀ ≤ 1 / 4 := min_le_left _ _
  have hr₀_η : r₀ ^ η ≤ ε₀ := by
    have h2 := Real.rpow_le_rpow hr₀_pos.le (min_le_right (1 / 4 : ℝ) _) hη0.le
    rw [← Real.rpow_mul (lt_min hε₀ one_pos).le, one_div_mul_cancel hη0.ne', Real.rpow_one] at h2
    exact h2.trans (min_le_left _ _)
  let K_M : ℝ := C_it * (r₀ ^ (-((n : ℝ) + 1 - δ)) * C_cac + B_G)
  have hKM_pos : 0 < K_M := by positivity
  let r₁ : ℝ := min r₀ (r₀ ^ (1 / β))
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (Real.rpow_pos_of_pos hr₀_pos _)
  have hr₁_le : r₁ ≤ 1 / 4 := (min_le_left _ _).trans hr₀_le
  let v₀ : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  have hv₀_pos : 0 < v₀ := measureReal_ball_pos volume 0 one_pos
  let M_osc : ℝ := ((2 * A_E * K_M + B_E) / v₀) ^ (1 / p)
  have _hMosc_pos : 0 < M_osc := by positivity
  let B_avg : ℝ := (C_cac / (r₁ ^ ((n : ℝ) + 1) * v₀)) ^ (1 / p)
  have hBavg_pos : 0 < B_avg := by positivity
  let αnn : ℝ≥0 := Real.toNNReal α
  have hαnn_pos : (0 : ℝ≥0) < αnn := Real.toNNReal_pos.mpr hα0
  have hαnn_coe : (αnn : ℝ) = α := Real.coe_toNNReal α hα0.le
  let K_hold : ℝ :=
    2 * 2 ^ (αnn : ℝ) *
      (2 ^ Module.finrank ℝ E / (1 - 2 ^ (-(αnn : ℝ))) * M_osc + B_avg * r₁ ^ (-(αnn : ℝ)))
  have hden2_pos : 0 < 1 - (2 : ℝ) ^ (-(αnn : ℝ)) := by
    rw [sub_pos, Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by rwa [hαnn_coe]))
  have hKhold_pos : 0 < K_hold := by positivity
  let C : ℝ := K_hold + B_avg
  have hC_pos : 0 < C := add_pos hKhold_pos hBavg_pos
  refine ⟨C, α, hC_pos, ⟨hα0, hα1⟩, ?_⟩
  intro _ f hf_meas hf_bdd u hu_bdd hpde
  have hcac_u := hcac hf_meas hf_bdd hu_bdd hpde
  have hpde_metric : ∀ φ : 𝓓(⟨ball (0 : E) 1, isOpen_ball⟩, ℝ),
      ∫ x in (⟨ball (0 : E) 1, isOpen_ball⟩ : Opens E),
        ⟪(1 : ℝ) • metricPLaplaceVec p (ContinuousLinearMap.id ℝ E) (W1p.gradient u x),
          ∇ (φ : E → ℝ) x⟫_ℝ =
      ∫ x in (⟨ball (0 : E) 1, isOpen_ball⟩ : Opens E), f x * φ x := fun φ ↦ by
    change ∫ x in ball (0 : E) 1,
        ⟪(1 : ℝ) • metricPLaplaceVec p (ContinuousLinearMap.id ℝ E) (W1p.gradient u x),
          ∇ (φ : E → ℝ) x⟫_ℝ =
      ∫ x in ball (0 : E) 1, f x * φ x
    have h := hpde φ
    simpa only [one_smul, metricPLaplaceVec_id_eq] using h
  have hball_decay : ∀ {z : E}, z ∈ ball (0 : E) (1 / 2) → ∀ {s r : ℝ},
      0 < s → s ≤ r → r ≤ r₀ →
      (∫ x in ball z s, ‖W1p.gradient u x‖ ^ p ≤
        A_G * ((s / r) ^ ((n : ℝ) + 1) + r ^ η) *
          (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) + B_G * r ^ ((n : ℝ) + 2)) ∧
      (∫ x in ball z s, ‖W1p.gradient u x - ⨍ y in ball z s, W1p.gradient u y‖ ^ p ≤
        A_E * ((s / r) ^ ((n : ℝ) + 1 + α₀) + r ^ η) *
          (∫ x in ball z r, ‖W1p.gradient u x‖ ^ p) + B_E * r ^ ((n : ℝ) + 2)) := by
    intro z hz s r hs hsr hrr₀
    have hsub : ball z r ⊆ ball (0 : E) 1 :=
      (ball_subset_three_quarters hz (hrr₀.trans hr₀_le)).trans (ball_subset_ball (by norm_num))
    exact hdecay (hs.trans_le hsr) (hrr₀.trans (hr₀_le.trans (by norm_num))) hsub
      aestronglyMeasurable_const aestronglyMeasurable_const
      (hf_meas.mono_measure (Measure.restrict_mono_set volume hsub))
      (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ _ ↦ by rw [sub_self, abs_zero, zero_mul])
      (fun _ _ _ _ ↦ rfl)
      (fun _ _ ξ ↦ by
        rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]
        exact ⟨le_rfl, le_rfl⟩)
      (fun _ _ ↦ by rw [sub_self, norm_zero, zero_mul])
      (ae_restrict_of_ae_restrict_of_subset hsub hf_bdd) hpde_metric hs hsr
  have hMorrey := unitBall_morrey_step (n := n) hp0 hη0 hδ0 hAG hBG hCit hr₀_pos hr₀_le hr₀_η
    hiter hcac_u (fun {_} hz {_ _} hs hsr hrr₀ ↦ (hball_decay hz hs hsr hrr₀).1)
  have hosc := unitBall_osc_step (n := n) hp hη1 hβ0 hβ1 hδ0
    (min_le_left _ _) (min_le_right _ _) (min_le_left _ _) (min_le_right _ _) hβ_eq
    hAE hBE hKM_pos hr₀_pos hr₀_le (u := u)
    (fun {_} hz {_ _} hs hsr hrr₀ ↦ (hball_decay hz hs hsr hrr₀).2) hMorrey
  have havg_closed : ∀ z ∈ ball (0 : E) (1 / 2),
      IntegrableOn (W1p.gradient u : E → E) (closedBall z r₁) volume ∧
        (⨍ y in ball z r₁, ‖W1p.gradient u y‖ ≤ B_avg) ∧
        ‖⨍ y in closedBall z r₁, W1p.gradient u y‖ ≤ B_avg :=
    fun z hz ↦ unitBall_avg_bound (n := n) hp hr₁_pos hr₁_le hcac_u hz
  have hhold_G := holderOnWith_preciseRepresentative_of_setAverage_norm_sub_le
    (μ := (volume : Measure E)) (f := (W1p.gradient u : E → E))
    (α := αnn) (S := ball (0 : E) (1 / 2)) (ρ := r₁) (M := M_osc) (B := B_avg)
    hαnn_pos hr₁_pos (fun z hz ↦ (havg_closed z hz).1)
    (fun z hz t ht0 htr₁ ↦ by rw [hαnn_coe]; exact hosc z hz t ht0 htr₁)
    (fun z hz ↦ (havg_closed z hz).2.2)
  let G_rep : E → E := preciseRepresentative volume (W1p.gradient u : E → E)
  have hG_cont : ContinuousOn G_rep (ball (0 : E) (1 / 2)) := hhold_G.continuousOn hαnn_pos
  have hhalf_sub : ball (0 : E) (1 / 2) ⊆ ball (0 : E) 1 := ball_subset_ball (by norm_num)
  have hgrad_ae : (W1p.gradient u : E → E) =ᵐ[volume.restrict (ball (0 : E) (1 / 2))] G_rep :=
    ae_restrict_of_ae_restrict_of_subset hhalf_sub
      (ae_eq_restrict_preciseRepresentative isOpen_ball (W1p.locallyIntegrableOn_gradient u))
  let Bhalf : Opens E := ⟨ball 0 (1 / 2), isOpen_ball⟩
  have hweak : HasWeakFDerivOn volume Bhalf (W1p.value u) (fun x ↦ innerSL ℝ (G_rep x)) :=
    ((W1p.hasWeakFDerivOn u).mono (SetLike.coe_subset_coe.mp hhalf_sub)).congr_ae_deriv
      (hgrad_ae.fun_comp (innerSL ℝ))
  obtain ⟨v, hv_c1, huv_ae, hv_fderiv⟩ :=
    hweak.exists_contDiffOn_one_ae_eq ((innerSL ℝ).continuous.comp_continuousOn hG_cont)
  have hgrad_v : EqOn (∇ v) G_rep (ball (0 : E) (1 / 2)) := fun x hx ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (hv_fderiv x hx)).gradient
  have hgrad_v_ae : W1p.gradient u =ᵐ[volume.restrict (ball (0 : E) (1 / 2))] ∇ v :=
    hgrad_ae.trans (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact (hgrad_v hx).symm)
  have hholder_Khold : ∀ x ∈ ball (0 : E) (1 / 2), ∀ y ∈ ball (0 : E) (1 / 2),
      ‖∇ v x - ∇ v y‖ ≤ K_hold * ‖x - y‖ ^ α := fun x hx y hy ↦ by
    rw [hgrad_v hx, hgrad_v hy]
    calc ‖G_rep x - G_rep y‖
        = dist (G_rep x) (G_rep y) := (dist_eq_norm _ _).symm
      _ ≤ (Real.toNNReal K_hold : ℝ) * dist x y ^ (αnn : ℝ) :=
          hhold_G.dist_le hx hy
      _ = K_hold * ‖x - y‖ ^ α := by
          rw [Real.coe_toNNReal K_hold hKhold_pos.le, hαnn_coe, dist_eq_norm]
  refine ⟨v, hv_c1, huv_ae, hgrad_v_ae, ?_, fun x hx y hy ↦ ?_⟩
  · intro x hx
    have hr₁_half : ball (0 : E) r₁ ⊆ ball (0 : E) (1 / 2) :=
      ball_subset_ball (hr₁_le.trans (by norm_num))
    have hgrad_r₁ : W1p.gradient u =ᵐ[volume.restrict (ball (0 : E) r₁)] ∇ v :=
      ae_restrict_of_ae_restrict_of_subset hr₁_half hgrad_v_ae
    have hpt : ∀ᵐ y ∂volume.restrict (ball (0 : E) r₁),
        ‖∇ v x‖ ≤ K_hold + ‖W1p.gradient u y‖ := by
      filter_upwards [hgrad_r₁, ae_restrict_mem measurableSet_ball] with y hy hyB
      have hxy : ‖x - y‖ ≤ 1 := by
        have hx1 : ‖x‖ < 1 / 2 := by simpa [mem_ball, dist_zero_right] using hx
        have hy1 : ‖y‖ < r₁ := by simpa [mem_ball, dist_zero_right] using hyB
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ ≤ 1 / 2 + 1 / 4 := by linarith
          _ ≤ 1 := by norm_num
      have hdiff_le : ‖∇ v x - ∇ v y‖ ≤ K_hold := by
        calc ‖∇ v x - ∇ v y‖
            ≤ K_hold * ‖x - y‖ ^ α := hholder_Khold x hx y (hr₁_half hyB)
          _ ≤ K_hold * (1 : ℝ) ^ α := by gcongr
          _ = K_hold := by rw [Real.one_rpow, mul_one]
      calc ‖∇ v x‖ ≤ ‖∇ v x - ∇ v y‖ + ‖∇ v y‖ := norm_le_norm_sub_add _ _
        _ ≤ K_hold + ‖W1p.gradient u y‖ := by rw [hy]; gcongr
    have h0_mem : (0 : E) ∈ ball (0 : E) (1 / 2) := mem_ball_self (by norm_num)
    have hnorm_int : IntegrableOn (fun y ↦ ‖W1p.gradient u y‖) (ball (0 : E) r₁) volume :=
      (havg_closed 0 h0_mem).1.congr_set_ae
        (volume.addHaar_closedBall_ae_eq_ball 0 r₁).symm |>.norm
    have hvol_pos := measureReal_ball_pos volume (0 : E) hr₁_pos
    have : IsFiniteMeasure ((volume : Measure E).restrict (ball (0 : E) r₁)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hconst_int : Integrable (fun _ : E ↦ K_hold) (volume.restrict (ball (0 : E) r₁)) :=
      integrable_const K_hold
    have hsum_int : Integrable (fun y ↦ K_hold + ‖W1p.gradient u y‖)
        (volume.restrict (ball (0 : E) r₁)) :=
      hconst_int.add hnorm_int
    have hint_mono := integral_mono_ae (integrable_const ‖∇ v x‖) hsum_int hpt
    rw [integral_add hconst_int hnorm_int] at hint_mono
    simp only [integral_const, Measure.real_def, Measure.restrict_apply_univ,
      smul_eq_mul] at hint_mono
    rw [← Measure.real_def] at hint_mono
    have havg_le : ‖∇ v x‖ ≤ K_hold + ⨍ y in ball (0 : E) r₁, ‖W1p.gradient u y‖ := by
      have h1 := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr hvol_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul, mul_add, ← mul_assoc,
        inv_mul_cancel₀ hvol_pos.ne', one_mul, ← smul_eq_mul, ← setAverage_eq] at h1
      exact h1
    exact havg_le.trans (add_le_add le_rfl (havg_closed 0 h0_mem).2.1)
  · exact (hholder_Khold x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hBavg_pos.le)
        (Real.rpow_nonneg (norm_nonneg _) _))

end UnitBallC1Alpha

end PaperLib.NonlinearPotentialPDE
end
