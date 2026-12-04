module

public import PaperLib.Analysis.Fourier.HyperbolicCross

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Periodic Mixed-Smoothness Function Spaces and Hyperbolic-Cross Approximation Bounds

This module defines dyadic block projections $\delta_{\mathbf{s}}(f)$, step hyperbolic cross
Fourier projections $P_{Q_\ell}(f)$, and the unit balls of the periodic Nikol'skii–Besov
($\mathbf{H}^r_p$), mixed Sobolev ($\mathbf{W}^r_p$), mixed Wiener ($\mathcal{A}^r_{\mathrm{mix}}$),
and Korobov ($\mathbf{E}^r_d$) spaces on $\mathbb{T}^d$, and proves unconditional $L_2$
hyperbolic-cross approximation upper bounds and Bessel / Rademacher $L_2$ sampling lower bounds
under standard Lean axioms.

## Main definitions

* `PaperLib.Fourier.dyadicBlockProj`, `PaperLib.Fourier.hyperbolicCrossProj`: Fourier partial sums
  over $\rho(\mathbf{s})$ and $\Omega_\ell$.
* `PaperLib.Fourier.nikolskiiBesovBall`, `PaperLib.Fourier.mixedSobolevBall`,
  `PaperLib.Fourier.mixedWienerBall`, `PaperLib.Fourier.korobovBall`: unit balls of
  $\mathbf{H}^r_p(\mathbb{T}^d)$, $\mathbf{W}^r_p(\mathbb{T}^d)$,
  $\mathcal{A}^r_{\mathrm{mix}}(\mathbb{T}^d)$, and $\mathbf{E}^r_d(\mathbb{T}^d)$.

## Main results

* `PaperLib.Fourier.eLpNorm_dyadicBlockProj_two_le` and
  `PaperLib.Fourier.nikolskiiBesovBall_hyperbolicCross_l2_le`: Hausdorff–Young / Riesz–Thorin block
  and step hyperbolic cross $L_2$ upper bounds on $\mathbf{H}^r_p(\mathbb{T}^d)$ for all
  $1 < p < \infty$, $r > \max(1/2, 1/p)$.
* `PaperLib.Fourier.mixedWienerBall_hyperbolicCross_l2_le` and
  `PaperLib.Fourier.korobovBall_hyperbolicCross_l2_le`: step hyperbolic cross $L_2$ upper bounds on
  $\mathcal{A}^r_{\mathrm{mix}}(\mathbb{T}^d)$ and $\mathbf{E}^r_d(\mathbb{T}^d)$.

## References

* D. Dũng, V. Temlyakov, and T. Ullrich, *Hyperbolic Cross Approximation*, Advanced Courses in
  Mathematics — CRM Barcelona, Birkhäuser/Springer, Cham, 2018,
  `doi:10.1007/978-3-319-92240-9`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace PaperLib.Fourier

/-! ### 1. Dyadic block projections, hyperbolic-cross projections, and Parseval tail identity -/

/-- Dyadic block Fourier projection $\delta_{\mathbf{s}}(f)(\mathbf{x}) =
\sum_{\mathbf{k} \in \rho(\mathbf{s})} \hat{f}(\mathbf{k}) e_{\mathbf{k}}(\mathbf{x})$. -/
@[expose]
def dyadicBlockProj {d : ℕ} (s : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ k ∈ dyadicFreqBlock s, UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x

/-- Step hyperbolic cross Fourier projection $P_{Q_\ell}(f)(\mathbf{x}) =
\sum_{\mathbf{k} \in \Omega_\ell} \hat{f}(\mathbf{k}) e_{\mathbf{k}}(\mathbf{x})$. -/
@[expose]
def hyperbolicCrossProj {d : ℕ} (ℓ : ℕ) (f : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ k ∈ stepHyperbolicCross d ℓ, UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x

/-- Continuity of `dyadicBlockProj s f` on `UnitAddTorus (Fin d)`. -/
@[fun_prop]
theorem continuous_dyadicBlockProj {d : ℕ} (s : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    Continuous (dyadicBlockProj s f) := by
  unfold dyadicBlockProj; fun_prop

/-- Continuity of `hyperbolicCrossProj ℓ f` on `UnitAddTorus (Fin d)`. -/
@[fun_prop]
theorem continuous_hyperbolicCrossProj {d : ℕ} (ℓ : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    Continuous (hyperbolicCrossProj ℓ f) := by
  unfold hyperbolicCrossProj; fun_prop

/-- Basis-vector linear-combination form of `dyadicBlockProj s f`. -/
theorem dyadicBlockProj_eq_sum_smul {d : ℕ} (s : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    dyadicBlockProj s f =
      ∑ k ∈ dyadicFreqBlock s,
        UnitAddTorus.mFourierCoeff f k •
          (UnitAddTorus.mFourier k : UnitAddTorus (Fin d) → ℂ) := by
  ext x; simp [dyadicBlockProj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Basis-vector linear-combination form of `hyperbolicCrossProj ℓ f`. -/
theorem hyperbolicCrossProj_eq_sum_smul {d : ℕ} (ℓ : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    hyperbolicCrossProj ℓ f =
      ∑ k ∈ stepHyperbolicCross d ℓ,
        UnitAddTorus.mFourierCoeff f k •
          (UnitAddTorus.mFourier k : UnitAddTorus (Fin d) → ℂ) := by
  ext x; simp [hyperbolicCrossProj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- At level `ℓ = 0`, `hyperbolicCrossProj 0 f` agrees with `dyadicBlockProj 0 f`. -/
@[simp]
theorem hyperbolicCrossProj_zero_eq_dyadicBlockProj {d : ℕ} (f : UnitAddTorus (Fin d) → ℂ) :
    hyperbolicCrossProj 0 f = dyadicBlockProj 0 f := by
  ext x; simp only [hyperbolicCrossProj, dyadicBlockProj]
  congr 1; ext k; rw [mem_stepHyperbolicCross_iff, mem_dyadicFreqBlock_iff]
  simp only [Nat.le_zero, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    funext_iff, Pi.zero_apply]

/-- At level `ℓ = 0`, `hyperbolicCrossProj 0 f` is the constant function `mFourierCoeff f 0`. -/
theorem hyperbolicCrossProj_zero_eq_const {d : ℕ} (f : UnitAddTorus (Fin d) → ℂ) :
    hyperbolicCrossProj 0 f = fun _ ↦ UnitAddTorus.mFourierCoeff f 0 := by
  have h0_mem : (0 : Fin d → ℤ) ∈ dyadicFreqBlock (0 : Fin d → ℕ) := by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp
      (by rw [card_dyadicFreqBlock]; simp : 0 < (dyadicFreqBlock (0 : Fin d → ℕ)).card)
    suffices hz0 : z = 0 by rwa [← hz0]
    ext j
    have hb := (int_bounds_of_mem_dyadicIntBlock (Fintype.mem_piFinset.mp hz j)).2.2
    norm_num at hb; exact hb
  have hΩ0 : stepHyperbolicCross d 0 = {0} := by
    ext k; rw [mem_stepHyperbolicCross_iff, Finset.mem_singleton]
    refine ⟨fun hk ↦ ?_, ?_⟩
    · have hk_prof : freqProfile k = 0 := funext fun j ↦
        (Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)) j (Finset.mem_univ j)
      have hk_blk : k ∈ dyadicFreqBlock 0 := (mem_dyadicFreqBlock_iff 0 k).mpr hk_prof
      ext j
      have hb := (int_bounds_of_mem_dyadicIntBlock (Fintype.mem_piFinset.mp hk_blk j)).2.2
      norm_num at hb; exact hb
    · rintro rfl; rw [(mem_dyadicFreqBlock_iff 0 0).mp h0_mem]; simp
  ext x
  rw [hyperbolicCrossProj, hΩ0, Finset.sum_singleton, UnitAddTorus.mFourier_zero,
    ContinuousMap.one_apply, mul_one]

private lemma memLp_sub_hyperbolicCrossProj {d ℓ : ℕ} {f : UnitAddTorus (Fin d) → ℂ}
    (hf : Continuous f) :
    MemLp (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 (torusHaarMeasure d) := by
  have hc : Continuous (fun x ↦ f x - hyperbolicCrossProj ℓ f x) := by fun_prop
  obtain ⟨M_bd, hM_bd⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable M_bd
    (Eventually.of_forall fun x ↦ hM_bd x (Set.mem_univ x))

/-- Every projected function `hyperbolicCrossProj ℓ f` belongs to `hyperbolicCrossSubspace d ℓ`. -/
theorem hyperbolicCrossProj_mem_subspace (d ℓ : ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    hyperbolicCrossProj ℓ f ∈ hyperbolicCrossSubspace d ℓ := by
  rw [hyperbolicCrossProj_eq_sum_smul]
  exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨k, hk, rfl⟩)

private lemma mFourierCoeff_mFourier_eq {d : ℕ} (j k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier j) k = if j = k then 1 else 0 := by
  have h1 := UnitAddTorus.mFourierCoeff_toLp (d := Fin d) (UnitAddTorus.mFourier j) k
  rw [← h1, ← UnitAddTorus.mFourierBasis_repr, HilbertBasis.repr_apply_apply,
    UnitAddTorus.coe_mFourierBasis]
  have horth := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d)) k j
  simpa [eq_comm] using horth

/-- Fourier coefficients of a finite trigonometric polynomial `∑ j ∈ S, c j * mFourier j`. -/
theorem mFourierCoeff_finset_sum {d : ℕ} (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff
        (fun x ↦ ∑ j ∈ S, c j * UnitAddTorus.mFourier j x) k =
      if k ∈ S then c k else 0 := by
  classical
  change (∫ x, UnitAddTorus.mFourier (-k) x *
    (∑ j ∈ S, c j * UnitAddTorus.mFourier j x) ∂torusHaarMeasure d) = _
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum S fun j _ ↦ by
    have hc : Continuous fun x : UnitAddTorus (Fin d) ↦
        UnitAddTorus.mFourier (-k) x * (c j * UnitAddTorus.mFourier j x) := by fun_prop
    exact MemLp.integrable one_le_two
      (MemLp.of_bound hc.aestronglyMeasurable ‖c j‖ (Eventually.of_forall fun x ↦ by
        simp [UnitAddTorus.norm_mFourier_apply]))]
  have hterm : ∀ j ∈ S,
      (∫ t : UnitAddTorus (Fin d),
        UnitAddTorus.mFourier (-k) t * (c j * UnitAddTorus.mFourier j t) ∂torusHaarMeasure d) =
        if j = k then c j else 0 := by
    intro j _
    have hmul : (fun t : UnitAddTorus (Fin d) ↦
        UnitAddTorus.mFourier (-k) t * (c j * UnitAddTorus.mFourier j t)) =
        fun t ↦ c j * (UnitAddTorus.mFourier (-k) t • UnitAddTorus.mFourier j t) := by
      ext t; simp [smul_eq_mul]; ring
    rw [hmul, integral_const_mul]
    have hcoeff : (∫ t, UnitAddTorus.mFourier (-k) t • UnitAddTorus.mFourier j t
        ∂torusHaarMeasure d) = UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier j) k := rfl
    rw [hcoeff, mFourierCoeff_mFourier_eq j k]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

/-- Parseval identity for `dyadicBlockProj s f`:
`‖dyadicBlockProj s f‖_{L_2}^2 = ∑ k ∈ dyadicFreqBlock s, ‖mFourierCoeff f k‖^2`. -/
theorem eLpNorm_dyadicBlockProj_two_sq {d : ℕ} (s : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) :
    (eLpNorm (dyadicBlockProj s f) 2 (torusHaarMeasure d)).toReal ^ 2 =
      ∑ k ∈ dyadicFreqBlock s, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
  classical
  have hcont : Continuous (dyadicBlockProj s f) := by
    unfold dyadicBlockProj; fun_prop
  let gC : C(UnitAddTorus (Fin d), ℂ) := ⟨dyadicBlockProj s f, hcont⟩
  let gL2 := gC.toLp 2 (torusHaarMeasure d) ℂ
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin d) gL2
  have hcoeff : ∀ k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff gL2 k =
        if k ∈ dyadicFreqBlock s then UnitAddTorus.mFourierCoeff f k else 0 := by
    intro k
    have h1 : UnitAddTorus.mFourierCoeff gL2 k = UnitAddTorus.mFourierCoeff gC k :=
      UnitAddTorus.mFourierCoeff_toLp gC k
    rw [h1]
    exact mFourierCoeff_finset_sum (dyadicFreqBlock s) (UnitAddTorus.mFourierCoeff f) k
  have htsum_eq : (∫ t, ‖gL2 t‖ ^ 2 ∂torusHaarMeasure d) =
      ∑ k ∈ dyadicFreqBlock s, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
    have hfin2 : HasSum (fun k : Fin d → ℤ ↦
        ‖if k ∈ dyadicFreqBlock s then UnitAddTorus.mFourierCoeff f k else 0‖ ^ 2)
        (∑ k ∈ dyadicFreqBlock s,
          ‖if k ∈ dyadicFreqBlock s then UnitAddTorus.mFourierCoeff f k else 0‖ ^ 2) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by simp [hk]
    simp_rw [← hcoeff] at hfin2
    have heq : (∫ t, ‖gL2 t‖ ^ 2 ∂torusHaarMeasure d) =
        ∑ k ∈ dyadicFreqBlock s, ‖UnitAddTorus.mFourierCoeff gL2 k‖ ^ 2 :=
      hparseval.unique hfin2
    rw [heq]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hcoeff k, hk]
  have hint_norm : ∫ t, ‖gL2 t‖ ^ 2 ∂torusHaarMeasure d =
      (eLpNorm (dyadicBlockProj s f) 2 (torusHaarMeasure d)).toReal ^ 2 := by
    have hinner := L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := torusHaarMeasure d) gL2 gL2
    have hre := congrArg RCLike.re hinner
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner _ _)] at hre
    have hint_eq : ∫ t, RCLike.re ⟪gL2 t, gL2 t⟫_ℂ ∂torusHaarMeasure d =
        ∫ t, ‖gL2 t‖ ^ 2 ∂torusHaarMeasure d :=
      integral_congr_ae (Eventually.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (gL2 t))
    rw [← hint_eq, ← hre]
    have heLp : eLpNorm (dyadicBlockProj s f) 2 (torusHaarMeasure d) = ‖gL2‖ₑ := by
      rw [Lp.eNorm_def]
      exact eLpNorm_congr_ae (gC.coeFn_toLp (torusHaarMeasure d)).symm
    rw [heLp, toReal_eNorm]
  linarith

/-- Parseval tail identity for `f - hyperbolicCrossProj ℓ f` (`Continuous f`):
`‖f - hyperbolicCrossProj ℓ f‖_{L_2}^2 = ∑' k : {k // k ∉ Ω_ℓ}, ‖mFourierCoeff f k‖^2`. -/
theorem eLpNorm_sub_hyperbolicCrossProj_two_sq {d ℓ : ℕ} {f : UnitAddTorus (Fin d) → ℂ}
    (hf : Continuous f) :
    (eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 (torusHaarMeasure d)).toReal ^ 2 =
      ∑' k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ},
        ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2 := by
  classical
  have hcont_rem : Continuous (fun x ↦ f x - hyperbolicCrossProj ℓ f x) :=
    hf.sub (by unfold hyperbolicCrossProj; fun_prop)
  let rC : C(UnitAddTorus (Fin d), ℂ) := ⟨fun x ↦ f x - hyperbolicCrossProj ℓ f x, hcont_rem⟩
  let rL2 := rC.toLp 2 (torusHaarMeasure d) ℂ
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin d) rL2
  have hcoeff : ∀ k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff rL2 k =
        if k ∈ stepHyperbolicCross d ℓ then 0 else UnitAddTorus.mFourierCoeff f k := by
    intro k
    have h1 : UnitAddTorus.mFourierCoeff rL2 k = UnitAddTorus.mFourierCoeff rC k :=
      UnitAddTorus.mFourierCoeff_toLp rC k
    rw [h1]
    change (∫ t, UnitAddTorus.mFourier (-k) t • (f t - hyperbolicCrossProj ℓ f t)
      ∂torusHaarMeasure d) = _
    have hint_f : Integrable (fun t ↦ UnitAddTorus.mFourier (-k) t • f t) (torusHaarMeasure d) := by
      have hc : Continuous (fun t ↦ UnitAddTorus.mFourier (-k) t • f t) := by fun_prop
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      exact Integrable.of_bound hc.aestronglyMeasurable C
        (Eventually.of_forall fun t ↦ hC t (Set.mem_univ t))
    have hint_p : Integrable (fun t ↦ UnitAddTorus.mFourier (-k) t • hyperbolicCrossProj ℓ f t)
        (torusHaarMeasure d) := by
      have hc : Continuous (fun t ↦ UnitAddTorus.mFourier (-k) t • hyperbolicCrossProj ℓ f t) := by
        unfold hyperbolicCrossProj; fun_prop
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      exact Integrable.of_bound hc.aestronglyMeasurable C
        (Eventually.of_forall fun t ↦ hC t (Set.mem_univ t))
    have hsub_eq : (fun t ↦ UnitAddTorus.mFourier (-k) t • (f t - hyperbolicCrossProj ℓ f t)) =
        fun t ↦ UnitAddTorus.mFourier (-k) t • f t -
          UnitAddTorus.mFourier (-k) t • hyperbolicCrossProj ℓ f t := by
      ext t; simp [mul_sub]
    rw [hsub_eq, integral_sub hint_f hint_p]
    have hp_val : UnitAddTorus.mFourierCoeff (hyperbolicCrossProj ℓ f) k =
        if k ∈ stepHyperbolicCross d ℓ then UnitAddTorus.mFourierCoeff f k else 0 :=
      mFourierCoeff_finset_sum (stepHyperbolicCross d ℓ) (UnitAddTorus.mFourierCoeff f) k
    change UnitAddTorus.mFourierCoeff f k -
      UnitAddTorus.mFourierCoeff (hyperbolicCrossProj ℓ f) k = _
    rw [hp_val]
    split_ifs <;> simp
  have hint_norm : ∫ t, ‖rL2 t‖ ^ 2 ∂torusHaarMeasure d =
      (eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 (torusHaarMeasure d)).toReal ^ 2 := by
    have hinner := L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := torusHaarMeasure d) rL2 rL2
    have hre := congrArg RCLike.re hinner
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner _ _)] at hre
    have hint_eq : ∫ t, RCLike.re ⟪rL2 t, rL2 t⟫_ℂ ∂torusHaarMeasure d =
        ∫ t, ‖rL2 t‖ ^ 2 ∂torusHaarMeasure d :=
      integral_congr_ae (Eventually.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (rL2 t))
    rw [← hint_eq, ← hre]
    have heLp : eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 (torusHaarMeasure d) =
        ‖rL2‖ₑ := by
      rw [Lp.eNorm_def]
      exact eLpNorm_congr_ae (rC.coeFn_toLp (torusHaarMeasure d)).symm
    rw [heLp, toReal_eNorm]
  have htsum_eq : (∫ t, ‖rL2 t‖ ^ 2 ∂torusHaarMeasure d) =
      ∑' k, ‖UnitAddTorus.mFourierCoeff rL2 k‖ ^ 2 := hparseval.tsum_eq.symm
  rw [← hint_norm, htsum_eq]
  rw [← hparseval.summable.sum_add_tsum_compl (s := stepHyperbolicCross d ℓ)]
  have hsum0 : ∑ k ∈ stepHyperbolicCross d ℓ, ‖UnitAddTorus.mFourierCoeff rL2 k‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [hcoeff k, hk]
  rw [hsum0, zero_add,
    ← Equiv.tsum_eq (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe.not)]
  refine tsum_congr fun k ↦ ?_
  have hk_not : k.1 ∉ stepHyperbolicCross d ℓ := Finset.mem_coe.not.mp k.2
  simp [hcoeff k.1, hk_not]

/-! ### 2. Unit balls of periodic mixed-smoothness spaces on $\mathbb{T}^d$ -/

/-- Unit ball of the periodic Nikol'skii–Besov space $\mathbf{H}^r_p(\mathbb{T}^d)$ of functions
with bounded mixed difference: continuous functions `f` satisfying
$2^{r |\mathbf{s}|_1} \|\delta_{\mathbf{s}}(f)\|_{L_p(\mathbb{T}^d)} \le 1$ for all
$\mathbf{s} \in \mathbb{N}^d$. -/
@[expose]
def nikolskiiBesovBall (d : ℕ) (r p : ℝ) : Set (UnitAddTorus (Fin d) → ℂ) :=
  {f : UnitAddTorus (Fin d) → ℂ | Continuous f ∧
    ∀ s : Fin d → ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ (r * (∑ j : Fin d, s j : ℝ))) *
        eLpNorm (dyadicBlockProj s f) (ENNReal.ofReal p) (torusHaarMeasure d) ≤ 1}

/-- Unit ball of the periodic mixed Sobolev space $\mathbf{W}^r_p(\mathbb{T}^d)$ of functions with
bounded mixed derivative: continuous functions `f` whose Littlewood–Paley square function satisfies
$\big\|\big(\sum_{\mathbf{s} \in \mathbb{N}^d} 2^{2r|\mathbf{s}|_1}
|\delta_{\mathbf{s}}(f)|^2\big)^{1/2}\big\|_{L_p(\mathbb{T}^d)} \le 1$. -/
@[expose]
def mixedSobolevBall (d : ℕ) (r p : ℝ) : Set (UnitAddTorus (Fin d) → ℂ) :=
  {f : UnitAddTorus (Fin d) → ℂ | Continuous f ∧
    (∀ x : UnitAddTorus (Fin d),
      Summable fun s : Fin d → ℕ ↦
        (2 : ℝ) ^ (2 * r * (∑ j : Fin d, s j : ℝ)) * ‖dyadicBlockProj s f x‖ ^ 2) ∧
    eLpNorm (fun x ↦ Real.sqrt (∑' s : Fin d → ℕ,
      (2 : ℝ) ^ (2 * r * (∑ j : Fin d, s j : ℝ)) * ‖dyadicBlockProj s f x‖ ^ 2))
      (ENNReal.ofReal p) (torusHaarMeasure d) ≤ 1}

/-- Unit ball of the periodic mixed Wiener algebra $\mathcal{A}^r_{\mathrm{mix}}(\mathbb{T}^d)$:
continuous functions `f` satisfying
$\sum_{\mathbf{k} \in \mathbb{Z}^d} |\hat{f}(\mathbf{k})| \prod_{j=1}^d \max(1, |k_j|)^r \le 1$. -/
@[expose]
def mixedWienerBall (d : ℕ) (r : ℝ) : Set (UnitAddTorus (Fin d) → ℂ) :=
  {f : UnitAddTorus (Fin d) → ℂ | Continuous f ∧
    Summable (fun k : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff f k‖ * maxFreqWeight r k) ∧
    (∑' k : Fin d → ℤ, ‖UnitAddTorus.mFourierCoeff f k‖ * maxFreqWeight r k) ≤ 1}

/-- Unit ball of the periodic Korobov class $\mathbf{E}^r_d(\mathbb{T}^d)$: continuous functions
`f` satisfying
$\sup_{\mathbf{k} \in \mathbb{Z}^d} |\hat{f}(\mathbf{k})| \prod_{j=1}^d \max(1, |k_j|)^r \le 1$. -/
@[expose]
def korobovBall (d : ℕ) (r : ℝ) : Set (UnitAddTorus (Fin d) → ℂ) :=
  {f : UnitAddTorus (Fin d) → ℂ | Continuous f ∧
    ∀ k : Fin d → ℤ, ‖UnitAddTorus.mFourierCoeff f k‖ * maxFreqWeight r k ≤ 1}

/-! ### 3. Hausdorff–Young / Riesz–Thorin bounds for $\mathbf{H}^r_p$ -/

/-- **Hausdorff–Young / Bernstein $L_p$-to-$L_2$ dyadic block inequality** (proved via `TauCeti`'s
Riesz–Thorin interpolation theorem under standard Lean axioms): for every `1 < p`, `s : Fin d → ℕ`,
and continuous `f : UnitAddTorus (Fin d) → ℂ`,
`eLpNorm (dyadicBlockProj s f) 2 μ ≤
  2 ^ (max 0 (1 / p - 1 / 2) * ∑ j, s j) * eLpNorm (dyadicBlockProj s f) p μ`. -/
theorem eLpNorm_dyadicBlockProj_two_le {d : ℕ} {p : ℝ} (hp : 1 < p) (s : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) :
    eLpNorm (dyadicBlockProj s f) 2 (torusHaarMeasure d) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (max 0 (1 / p - 1 / 2) * (∑ j : Fin d, s j : ℝ))) *
        eLpNorm (dyadicBlockProj s f) (ENNReal.ofReal p) (torusHaarMeasure d) := by
  classical
  set μ := torusHaarMeasure d
  set g := dyadicBlockProj s f
  have hg_cont : Continuous g := by unfold g dyadicBlockProj; fun_prop
  rcases le_or_gt 2 p with hp2 | hp_lt2
  · -- Regime `2 ≤ p`: `max 0 (1 / p - 1 / 2) = 0`, and `‖g‖_2 ≤ ‖g‖_p` on probability space `μ`
    have hmax0 : max (0 : ℝ) (1 / p - 1 / 2) = 0 := by
      refine max_eq_left ?_
      have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
      linarith
    rw [hmax0, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    have h2_le_p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      simpa using ENNReal.ofReal_le_ofReal hp2
    exact eLpNorm_le_eLpNorm_of_exponent_le h2_le_p
  · -- Regime `1 < p < 2`: Riesz–Thorin Hausdorff–Young on finite block `B = dyadicFreqBlock s`
    let B := {k : Fin d → ℤ // k ∈ dyadicFreqBlock s}
    let _instMeasB : MeasurableSpace B := ⊤
    let _instDiscB : DiscreteMeasurableSpace B := ⟨fun _ ↦ trivial⟩
    let ν : Measure B := Measure.count
    let delta (k : B) : B → ℂ := fun b ↦ if b = k then 1 else 0
    have hsingle_mem : ∀ k : B, MemLp (delta k) 2 ν := fun k ↦ by
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        Measurable.of_discrete.aestronglyMeasurable,
        lintegral_fintype (fun b : B ↦ ‖delta k b‖ₑ ^ (2 : ℝ≥0∞).toReal)]
      simp only [ν, Measure.count_singleton, mul_one]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.sum_lt_top.mpr fun b _ ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity)
          eNorm_ne_top).ne
    let T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν :=
      ∑ k : B, (innerSL ℂ (UnitAddTorus.mFourierLp (d := Fin d) 2 k.1)).smulRight
        ((hsingle_mem k).toLp (delta k))
    have hT_apply : ∀ (u : Lp ℂ 2 μ) (b : B),
        (T u : B → ℂ) b = ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 b.1, u⟫_ℂ := by
      intro u b
      have hae_sum : ((T u : Lp ℂ 2 ν) : B → ℂ) =ᵐ[ν]
          fun b' : B ↦ ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 b'.1, u⟫_ℂ := by
        have hTu : T u = ∑ k : B,
            ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k.1, u⟫_ℂ •
              (hsingle_mem k).toLp (delta k) := by simp [T]
        rw [hTu]
        have h1 : ∀ k : B,
            ((⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k.1, u⟫_ℂ •
              (hsingle_mem k).toLp (delta k) : Lp ℂ 2 ν) : B → ℂ) =ᵐ[ν]
              fun b' : B ↦ ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k.1, u⟫_ℂ *
                delta k b' := fun k ↦ by
          filter_upwards [Lp.coeFn_smul (⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k.1, u⟫_ℂ)
            ((hsingle_mem k).toLp (delta k)), (hsingle_mem k).coeFn_toLp] with b' hb1 hb2
          rw [hb1, Pi.smul_apply, hb2, smul_eq_mul]
        have hsum_step : ∀ (S : Finset B),
            ((∑ k ∈ S, ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k.1, u⟫_ℂ •
              (hsingle_mem k).toLp (delta k) : Lp ℂ 2 ν) : B → ℂ) =ᵐ[ν]
              fun b' : B ↦ ∑ k ∈ S, ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k.1, u⟫_ℂ *
                delta k b' := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            filter_upwards [Lp.coeFn_zero ℂ 2 ν] with _ hb'; exact hb'
          | @insert k₀ S hk₀ ih =>
            rw [Finset.sum_insert hk₀]
            filter_upwards [Lp.coeFn_add
              (⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k₀.1, u⟫_ℂ •
                (hsingle_mem k₀).toLp (delta k₀))
              (∑ k ∈ S, ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k.1, u⟫_ℂ •
                (hsingle_mem k).toLp (delta k)), h1 k₀, ih] with b' ha hk hi
            rw [ha, Pi.add_apply, hk, hi, Finset.sum_insert hk₀]
        filter_upwards [hsum_step Finset.univ] with b' hb'
        rw [hb']
        simp [delta]
      rw [Filter.EventuallyEq, ae_iff] at hae_sum
      by_contra hne
      have hmem : b ∈ {x : B | ¬ (T u : B → ℂ) x =
          ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 x.1, u⟫_ℂ} := hne
      have hge1 : (1 : ℝ≥0∞) ≤ ν {x : B | ¬ (T u : B → ℂ) x =
          ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 x.1, u⟫_ℂ} := by
        calc
          (1 : ℝ≥0∞) = ν {b} := (Measure.count_singleton b).symm
          _ ≤ _ := measure_mono (Set.singleton_subset_iff.mpr hmem)
      rw [hae_sum] at hge1
      norm_num at hge1
    have hM₀ : ∀ u : Lp ℂ 2 μ, Integrable u μ →
        eLpNorm (T u) ∞ ν ≤ (1 : ℝ≥0) * eLpNorm u 1 μ := by
      intro u hu
      rw [ENNReal.coe_one, one_mul,
        eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable, eLpNormEssSup]
      refine essSup_le_of_ae_le _ (Eventually.of_forall fun b ↦ ?_)
      dsimp only
      rw [hT_apply u b, L2.inner_def]
      have hnorm_le : ‖∫ x, ⟪(UnitAddTorus.mFourierLp (d := Fin d) 2 b.1 :
          UnitAddTorus (Fin d) → ℂ) x, (u : UnitAddTorus (Fin d) → ℂ) x⟫_ℂ ∂μ‖ ≤
          ∫ x, ‖(u : UnitAddTorus (Fin d) → ℂ) x‖ ∂μ := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
          (L2.integrable_inner _ _).norm hu.norm ?_)
        filter_upwards [UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 b.1] with x hx
        rw [hx]
        simp [UnitAddTorus.norm_mFourier_apply]
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal hnorm_le).trans ?_
      rw [ofReal_integral_norm_eq_lintegral_eNorm hu,
        eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable]
    have hM₁ : ‖T‖ ≤ (1 : ℝ≥0) := by
      refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun u ↦ ?_
      rw [NNReal.coe_one, one_mul]
      have hnorm_Tu : ‖T u‖ ^ 2 =
          ∑ b : B, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 b.1, u⟫_ℂ‖ ^ 2 := by
        have hen : ‖T u‖ₑ ^ (2 : ℝ) = ∑ b : B, ‖(T u : B → ℂ) b‖ₑ ^ (2 : ℝ) := by
          rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            Measurable.of_discrete.aestronglyMeasurable]
          simp only [ENNReal.toReal_ofNat, one_div]
          rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
            lintegral_fintype (fun b : B ↦ ‖(T u : B → ℂ) b‖ₑ ^ (2 : ℝ))]
          simp [ν]
        simp_rw [hT_apply u] at hen
        have hlhs : ‖T u‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖T u‖ ^ 2) := by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
            Real.rpow_two]
        have hrhs : (∑ b : B, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 b.1, u⟫_ℂ‖ₑ ^ (2 : ℝ)) =
            ENNReal.ofReal (∑ b : B,
              ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 b.1, u⟫_ℂ‖ ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
            Real.rpow_two]
        rw [hlhs, hrhs] at hen
        exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hen
      have horth_B : Orthonormal ℂ fun b : B ↦ UnitAddTorus.mFourierLp (d := Fin d) 2 b.1 :=
        (UnitAddTorus.orthonormal_mFourier (d := Fin d)).comp Subtype.val Subtype.val_injective
      have hsq : ‖T u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [hnorm_Tu]
        exact horth_B.sum_inner_products_le (s := Finset.univ) u
      nlinarith [norm_nonneg (T u), norm_nonneg u]
    -- Conjugate exponent `q := p / (p - 1) > 2`
    set q : ℝ := p / (p - 1)
    have hp_sub_pos : 0 < p - 1 := by linarith
    have hq_gt2 : 2 < q := by
      rw [lt_div_iff₀ hp_sub_pos]
      linarith
    have hq_pos : 0 < q := by linarith
    let _instConj : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
      rw [ENNReal.holderConjugate_iff]
      have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
      rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_inv_of_pos hq_pos,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hsum1 : p⁻¹ + q⁻¹ = 1 := by
        dsimp only [q]
        field_simp [hp_sub_pos.ne', (by linarith : p ≠ 0)]
        ring
      rw [hsum1, ENNReal.ofReal_one]
    have hq_ge2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      simpa using ENNReal.ofReal_le_ofReal hq_gt2.le
    -- Apply `T` to `gL2 := (ContinuousMap.mk g hg_cont).toLp 2 μ`
    let gC : C(UnitAddTorus (Fin d), ℂ) := ⟨g, hg_cont⟩
    let gL2 : Lp ℂ 2 μ := gC.toLp 2 μ ℂ
    have hgL2_mem_p : MemLp gL2 (ENNReal.ofReal p) μ := by
      have hmem_g : MemLp g (ENNReal.ofReal p) μ := by
        obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
        exact MemLp.of_bound hg_cont.aestronglyMeasurable C
          (Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))
      exact hmem_g.ae_eq (gC.coeFn_toLp μ).symm
    have hRT := ContinuousLinearMap.eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm
      T hM₀ hM₁ hq_ge2 gL2 hgL2_mem_p
    simp only [NNReal.one_rpow, mul_one, ENNReal.coe_one, one_mul] at hRT
    have hν_univ : ν Set.univ = ((2 : ℝ≥0∞) ^ (∑ j : Fin d, s j)) := by
      rw [← lintegral_one, lintegral_fintype (fun _ : B ↦ (1 : ℝ≥0∞))]
      simp only [ν, Measure.count_singleton, mul_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rw [Fintype.card_coe, card_dyadicFreqBlock, Nat.cast_pow, Nat.cast_ofNat]
    have hholder_ν := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := ν)
      (f := (T gL2 : B → ℂ)) hq_ge2 two_pos
    have hnorm_eq : eLpNorm g 2 μ = eLpNorm (T gL2) 2 ν := by
      have h1 : (eLpNorm g 2 μ).toReal ^ 2 =
          ∑ k ∈ dyadicFreqBlock s, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
        eLpNorm_dyadicBlockProj_two_sq s f
      have h2 : (eLpNorm (T gL2) 2 ν).toReal ^ 2 =
          ∑ k ∈ dyadicFreqBlock s, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          Measurable.of_discrete.aestronglyMeasurable,
          lintegral_fintype (fun b : B ↦ ‖(T gL2 : B → ℂ) b‖ₑ ^ (2 : ℝ≥0∞).toReal)]
        simp only [ENNReal.toReal_ofNat, one_div, ν, Measure.count_singleton, mul_one]
        rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast _ 2]
        simp only [Nat.cast_ofNat]
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
          ENNReal.toReal_sum fun b _ ↦
            (ENNReal.rpow_lt_top_of_nonneg (by positivity) eNorm_ne_top).ne]
        simp_rw [hT_apply gL2]
        have hb_eq : ∀ b : B, ⟪UnitAddTorus.mFourierLp (d := Fin d) 2 b.1, gL2⟫_ℂ =
            UnitAddTorus.mFourierCoeff f b.1 := by
          intro b
          rw [← UnitAddTorus.coe_mFourierBasis, ← HilbertBasis.repr_apply_apply,
            UnitAddTorus.mFourierBasis_repr]
          have htoLp_eq : UnitAddTorus.mFourierCoeff gL2 b.1 = UnitAddTorus.mFourierCoeff gC b.1 :=
            UnitAddTorus.mFourierCoeff_toLp gC b.1
          rw [htoLp_eq]
          have hgk := mFourierCoeff_finset_sum (dyadicFreqBlock s)
            (UnitAddTorus.mFourierCoeff f) b.1
          change UnitAddTorus.mFourierCoeff
            (fun x ↦ ∑ j ∈ dyadicFreqBlock s, UnitAddTorus.mFourierCoeff f j *
              UnitAddTorus.mFourier j x) b.1 = UnitAddTorus.mFourierCoeff f b.1
          simpa [b.2] using hgk
        simp_rw [hb_eq]
        rw [← Finset.sum_attach (s := dyadicFreqBlock s)]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
          Real.rpow_two, ENNReal.toReal_ofReal (sq_nonneg _)]
      have hfin1 : eLpNorm g 2 μ ≠ ⊤ := by
        have heq : eLpNorm g 2 μ = ‖gL2‖ₑ := by
          rw [Lp.eNorm_def]; exact eLpNorm_congr_ae (gC.coeFn_toLp μ).symm
        rw [heq]; exact eNorm_ne_top
      have hfin2 : eLpNorm (T gL2) 2 ν ≠ ⊤ := (Lp.memLp (T gL2)).eLpNorm_lt_top.ne
      exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp
        ((abs_le_of_sq_le_sq' (h1.trans h2.symm).le ENNReal.toReal_nonneg).2.antisymm
          (abs_le_of_sq_le_sq' (h2.trans h1.symm).le ENNReal.toReal_nonneg).2)
    have heLp_g_p : eLpNorm gL2 (ENNReal.ofReal p) μ = eLpNorm g (ENNReal.ofReal p) μ :=
      eLpNorm_congr_ae (gC.coeFn_toLp μ)
    rw [hν_univ] at hholder_ν
    simp only [one_div] at hholder_ν
    rw [hnorm_eq]
    -- Compute `(2 ^ ∑ s j) ^ (1 / 2 - 1 / q) = ofReal (2 ^ (max 0 (1 / p - 1 / 2) * ∑ s j))`
    have hexp_val : (ENNReal.toReal 2)⁻¹ - (ENNReal.ofReal q).toReal⁻¹ =
        max 0 (1 / p - 1 / 2) := by
      rw [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hq_pos.le]
      have hmax_pos : 0 < 1 / p - 1 / 2 := by
        have : 1 / 2 < 1 / p := one_div_lt_one_div_of_lt (by linarith) hp_lt2
        linarith
      rw [max_eq_right hmax_pos.le]
      dsimp only [q]
      field_simp [hp_sub_pos.ne', (by linarith : p ≠ 0)]
      ring
    have hrpow_two : ((2 : ℝ≥0∞) ^ (∑ j : Fin d, s j)) ^
        ((ENNReal.toReal 2)⁻¹ - (ENNReal.ofReal q).toReal⁻¹) =
        ENNReal.ofReal ((2 : ℝ) ^ (max 0 (1 / p - 1 / 2) * (∑ j : Fin d, s j : ℝ))) := by
      rw [hexp_val, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_rpow_of_pos (pow_pos two_pos _),
        ← Real.rpow_natCast 2, ← Real.rpow_mul two_pos.le, mul_comm, Nat.cast_sum]
    calc
      eLpNorm (T gL2) 2 ν
          ≤ eLpNorm (T gL2) (ENNReal.ofReal q) ν *
              ((2 : ℝ≥0∞) ^ (∑ j : Fin d, s j)) ^
                ((ENNReal.toReal 2)⁻¹ - (ENNReal.ofReal q).toReal⁻¹) := hholder_ν
      _ = ((2 : ℝ≥0∞) ^ (∑ j : Fin d, s j)) ^
            ((ENNReal.toReal 2)⁻¹ - (ENNReal.ofReal q).toReal⁻¹) *
            eLpNorm (T gL2) (ENNReal.ofReal q) ν := mul_comm _ _
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (max 0 (1 / p - 1 / 2) * (∑ j : Fin d, s j : ℝ))) *
            eLpNorm g (ENNReal.ofReal p) μ := by
        rw [hrpow_two, ← heLp_g_p]
        gcongr

/-- **Step hyperbolic cross $L_2$ approximation upper bound on $\mathbf{H}^r_p(\mathbb{T}^d)$**
(`[DTU18, Theorem 4.2.6]`, proved unconditionally under standard Lean axioms):
for `d ≥ 1`, `1 < p`, and `r > max (1 / 2) (1 / p)`, there exists `C > 0` such that for every
`ℓ : ℕ` and every `f ∈ nikolskiiBesovBall d r p`,
`eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 μ ≤
  ENNReal.ofReal (C * ((ℓ +
    1 : ℕ) : ℝ) ^ ((d - 1 : ℝ) / 2) * 2 ^ (-(r - max 0 (1 / p - 1 / 2)) * ℓ))`. -/
theorem nikolskiiBesovBall_hyperbolicCross_l2_le {d : ℕ} (hd : 0 < d) {r p : ℝ}
    (hp : 1 < p) (hr : max (1 / 2) (1 / p) < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ℓ : ℕ) {f : UnitAddTorus (Fin d) → ℂ}, f ∈ nikolskiiBesovBall d r p →
        eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 (torusHaarMeasure d) ≤
          ENNReal.ofReal (C * ((ℓ + 1 : ℕ) : ℝ) ^ (((d - 1 : ℕ) : ℝ) / 2) *
            (2 : ℝ) ^ (-(r - max 0 (1 / p - 1 / 2)) * (ℓ : ℝ))) := by
  classical
  set α : ℝ := r - max 0 (1 / p - 1 / 2)
  have hα_pos : 0 < α := by
    dsimp only [α]
    rcases le_total 0 (1 / p - 1 / 2) with hpos | hneg
    · rw [max_eq_right hpos]
      have : 1 / p < r := (le_max_right _ _).trans_lt hr
      linarith
    · rw [max_eq_left hneg]
      have : 1 / 2 < r := (le_max_left _ _).trans_lt hr
      linarith
  set q : ℝ := (2 : ℝ) ^ (-2 * α)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  -- Summability of `((t + 2)^(d - 1)) * q^t`
  have hbase_sum : ∀ k : ℕ, Summable fun t : ℕ ↦ (t : ℝ) ^ k * q ^ t := fun k ↦
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hq_pos.le])
  have hpoly_sum : Summable fun t : ℕ ↦ ((t + 2 : ℕ) : ℝ) ^ (d - 1) * q ^ t := by
    have hexp : (fun t : ℕ ↦ ((t + 2 : ℕ) : ℝ) ^ (d - 1) * q ^ t) =
        fun t : ℕ ↦ ∑ j ∈ Finset.range (d - 1 + 1),
          (((d - 1).choose j : ℝ) * (2 : ℝ) ^ (d - 1 - j)) * ((t : ℝ) ^ j * q ^ t) := by
      ext t; push_cast; rw [add_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp]
    exact summable_sum fun j _ ↦ (hbase_sum j).mul_left _
  set S_tot : ℝ := ∑' t : ℕ, ((t + 2 : ℕ) : ℝ) ^ (d - 1) * q ^ t
  have hS_pos : 0 < S_tot := by
    have h0 := hpoly_sum.le_tsum 0 (fun _ _ ↦ by positivity)
    have h0_pos : 0 < ((0 + 2 : ℕ) : ℝ) ^ (d - 1) * q ^ 0 := by positivity
    linarith
  refine ⟨Real.sqrt S_tot, Real.sqrt_pos.mpr hS_pos, fun ℓ {f} hf ↦ ?_⟩
  rcases hf with ⟨hf_cont, hf_blocks⟩
  -- Bound each block `‖dyadicBlockProj s f‖_2^2 ≤ 2^(-2 * α * ∑ s j)`
  have hblock_l2 : ∀ s : Fin d → ℕ,
      ∑ k ∈ dyadicFreqBlock s, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 ≤
        (2 : ℝ) ^ (-2 * α * (∑ j : Fin d, s j : ℝ)) := by
    intro s
    rw [← eLpNorm_dyadicBlockProj_two_sq s f]
    have h1 := eLpNorm_dyadicBlockProj_two_le hp s f
    have h2 := hf_blocks s
    have hpow_pos : 0 < (2 : ℝ) ^ (r * (∑ j : Fin d, s j : ℝ)) := by positivity
    have hp_le : eLpNorm (dyadicBlockProj s f) (ENNReal.ofReal p) (torusHaarMeasure d) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-r * (∑ j : Fin d, s j : ℝ))) := by
      have hmul : ENNReal.ofReal ((2 : ℝ) ^ (-r * (∑ j : Fin d, s j : ℝ))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (r * (∑ j : Fin d, s j : ℝ))) *
            eLpNorm (dyadicBlockProj s f) (ENNReal.ofReal p) (torusHaarMeasure d)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-r * (∑ j : Fin d, s j : ℝ))) * 1 := by gcongr
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add two_pos] at hmul
      have h0 : -r * (∑ j : Fin d, s j : ℝ) + r * (∑ j : Fin d, s j : ℝ) = 0 := by ring
      rw [h0, Real.rpow_zero, ENNReal.ofReal_one, one_mul, mul_one] at hmul
      exact hmul
    have htot : eLpNorm (dyadicBlockProj s f) 2 (torusHaarMeasure d) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (max 0 (1 / p - 1 / 2) * (∑ j : Fin d, s j : ℝ))) *
          ENNReal.ofReal ((2 : ℝ) ^ (-r * (∑ j : Fin d, s j : ℝ))) :=
      h1.trans (by gcongr)
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos] at htot
    have hexp_eq : max 0 (1 / p - 1 / 2) * (∑ j : Fin d, s j : ℝ) +
        -r * (∑ j : Fin d, s j : ℝ) = -α * (∑ j : Fin d, s j : ℝ) := by
      dsimp only [α]; ring
    rw [hexp_eq] at htot
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
    rwa [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le,
      show (-α * (∑ j : Fin d, s j : ℝ)) * ((2 : ℕ) : ℝ) =
        -2 * α * (∑ j : Fin d, s j : ℝ) by push_cast; ring] at hsq
  -- Sum over shells `ℓ + 1 + t` via `eLpNorm_sub_hyperbolicCrossProj_two_sq`
  have hrem_mem : MemLp (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 (torusHaarMeasure d) :=
    memLp_sub_hyperbolicCrossProj hf_cont
  have hparseval_sq := eLpNorm_sub_hyperbolicCrossProj_two_sq (ℓ := ℓ) hf_cont
  have htail_le : (∑' k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ},
      ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2) ≤
      S_tot * ((ℓ + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ (-2 * α * (ℓ : ℝ)) := by
    have hsum_f : Summable fun k : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
      (UnitAddTorus.hasSum_sq_mFourierCoeff
        ((ContinuousMap.mk f hf_cont).toLp 2 (torusHaarMeasure d) ℂ)).summable.congr
        fun k ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
          (UnitAddTorus.mFourierCoeff_toLp (ContinuousMap.mk f hf_cont) k)
    refine (hsum_f.subtype _).tsum_le_of_sum_le fun F_sub ↦ ?_
    let T_max := F_sub.sup (fun k ↦ (∑ j : Fin d, freqProfile k.1 j) - (ℓ + 1)) + 1
    have hsub_union : F_sub.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        (Finset.range T_max).biUnion (fun t ↦ freqShell d (ℓ + 1 + t)) := by
      intro k hk
      obtain ⟨k_sub, hk_mem, rfl⟩ := Finset.mem_map.mp hk
      have hgt : ℓ < ∑ j : Fin d, freqProfile k_sub.1 j :=
        not_le.mp (mt (mem_stepHyperbolicCross_iff k_sub.1).mpr k_sub.2)
      let t := (∑ j : Fin d, freqProfile k_sub.1 j) - (ℓ + 1)
      have ht_lt : t < T_max :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun u ↦ (∑ j, freqProfile u.1 j) - (ℓ + 1)) hk_mem)
      rw [Finset.mem_biUnion]
      refine ⟨t, Finset.mem_range.mpr ht_lt, (mem_freqShell_iff _).mpr ?_⟩
      dsimp only [t, Function.Embedding.coeFn_mk]
      omega
    calc
      ∑ k ∈ F_sub, ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2
          = ∑ k ∈ F_sub.map ⟨Subtype.val, Subtype.val_injective⟩,
              ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
        (Finset.sum_map F_sub ⟨Subtype.val, Subtype.val_injective⟩
          (fun k ↦ ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2)).symm
      _ ≤ ∑ t ∈ Finset.range T_max,
            ∑ k ∈ freqShell d (ℓ + 1 + t), ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun _ _ _ ↦ sq_nonneg _)).trans_eq
          (Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
            rw [mem_freqShell_iff] at h1 h2; omega)
      _ ≤ ∑ t ∈ Finset.range T_max,
            ((ℓ + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ (-2 * α * (ℓ : ℝ)) *
              (((t + 2 : ℕ) : ℝ) ^ (d - 1) * q ^ t) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [sum_freqShell]
        have hprof_le : ∀ s ∈ profileShell d (ℓ + 1 + t),
            ∑ k ∈ dyadicFreqBlock s, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 ≤
              (2 : ℝ) ^ (-2 * α * ((ℓ + 1 + t : ℕ) : ℝ)) := by
          intro s hs
          have hsum_s : (∑ j : Fin d, s j : ℝ) = ((ℓ + 1 + t : ℕ) : ℝ) := by
            rw [← Nat.cast_sum, (mem_profileShell_iff s).mp hs]
          simpa [hsum_s] using hblock_l2 s
        have hcard_p : ((profileShell d (ℓ + 1 + t)).card : ℝ) ≤
            ((ℓ + 1 : ℕ) : ℝ) ^ (d - 1) * ((t + 2 : ℕ) : ℝ) ^ (d - 1) := by
          have hp_le := card_profileShell_le hd (ℓ + 1 + t)
          have hmul_le : ℓ + 1 + t + 1 ≤ (ℓ + 1) * (t + 2) := by nlinarith
          have hpow := Nat.pow_le_pow_left hmul_le (d - 1)
          rw [Nat.mul_pow] at hpow
          exact_mod_cast hp_le.trans hpow
        have hexp_split : (2 : ℝ) ^ (-2 * α * ((ℓ + 1 + t : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ (-2 * α * (ℓ : ℝ)) * q ^ t := by
          have hqt : q ^ t = (2 : ℝ) ^ (-2 * α * (t : ℝ)) := by
            rw [← Real.rpow_natCast q, ← Real.rpow_mul two_pos.le]
          rw [hqt, ← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_lt_two.le ?_
          push_cast; nlinarith [hα_pos]
        calc
          ∑ s ∈ profileShell d (ℓ + 1 + t),
              ∑ k ∈ dyadicFreqBlock s, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2
              ≤ ((profileShell d (ℓ + 1 + t)).card : ℝ) *
                  (2 : ℝ) ^ (-2 * α * ((ℓ + 1 + t : ℕ) : ℝ)) := by
            refine (Finset.sum_le_sum hprof_le).trans_eq ?_; simp
          _ ≤ (((ℓ + 1 : ℕ) : ℝ) ^ (d - 1) * ((t + 2 : ℕ) : ℝ) ^ (d - 1)) *
                ((2 : ℝ) ^ (-2 * α * (ℓ : ℝ)) * q ^ t) :=
            mul_le_mul hcard_p hexp_split (by positivity) (by positivity)
          _ = ((ℓ + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ (-2 * α * (ℓ : ℝ)) *
                (((t + 2 : ℕ) : ℝ) ^ (d - 1) * q ^ t) := by ring
      _ = (((ℓ + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ (-2 * α * (ℓ : ℝ))) *
            ∑ t ∈ Finset.range T_max, ((t + 2 : ℕ) : ℝ) ^ (d - 1) * q ^ t :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ S_tot * ((ℓ + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ (-2 * α * (ℓ : ℝ)) := by
        have htsum := hpoly_sum.sum_le_tsum (Finset.range T_max) (fun _ _ ↦ by positivity)
        have := mul_le_mul_of_nonneg_left htsum
          (by positivity : 0 ≤ ((ℓ + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ (-2 * α * (ℓ : ℝ)))
        linarith
  rw [← hparseval_sq] at htail_le
  have hsqrt := Real.le_sqrt_of_sq_le htail_le
  have hrhs_eq : Real.sqrt (S_tot * ((ℓ + 1 : ℕ) : ℝ) ^ (d - 1) *
      (2 : ℝ) ^ (-2 * α * (ℓ : ℝ))) =
      Real.sqrt S_tot * ((ℓ + 1 : ℕ) : ℝ) ^ (((d - 1 : ℕ) : ℝ) / 2) *
        (2 : ℝ) ^ (-α * (ℓ : ℝ)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hS_pos.le]
    congr 1
    · congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((ℓ + 1 : ℕ) : ℝ),
        ← Real.rpow_mul (by positivity)]
      ring_nf
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]
      congr 1; ring
  rw [hrhs_eq] at hsqrt
  rw [← ENNReal.ofReal_toReal hrem_mem.eLpNorm_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal hsqrt

/-! ### 4. Step hyperbolic cross upper bounds for Wiener and Korobov spaces -/

/-- **Step hyperbolic cross $L_2$ upper bound on $\mathcal{A}^r_{\mathrm{mix}}(\mathbb{T}^d)$**:
for `0 ≤ r`, `ℓ : ℕ`, and `f ∈ mixedWienerBall d r`,
`eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 μ ≤
  ENNReal.ofReal (2 ^ (r * d) * 2 ^ (-r * (ℓ + 1)))`. -/
theorem mixedWienerBall_hyperbolicCross_l2_le {d ℓ : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : f ∈ mixedWienerBall d r) :
    eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 (torusHaarMeasure d) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ))) := by
  rcases hf with ⟨hf_cont, hf_sum, hf_le1⟩
  have hrem_mem : MemLp (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 (torusHaarMeasure d) :=
    memLp_sub_hyperbolicCrossProj hf_cont
  -- For `k ∉ stepHyperbolicCross d ℓ`, `∑ freqProfile k ≥ ℓ + 1`, so `maxFreqWeight r k ≥ 2^(r * (ℓ
  -- + 1 - d))`
  have hw_ge : ∀ k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ},
      (2 : ℝ) ^ (r * (((ℓ + 1 : ℕ) : ℝ) - (d : ℝ))) ≤ maxFreqWeight r k.1 := by
    intro k
    have hgt : ℓ + 1 ≤ ∑ j : Fin d, freqProfile k.1 j := by
      have := mt (mem_stepHyperbolicCross_iff k.1).mpr k.2; omega
    have hprod_ge : (2 : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) - (d : ℝ)) ≤
        ∏ j : Fin d, (max 1 (k.1 j).natAbs : ℝ) := by
      have hj : ∀ j : Fin d,
          (2 : ℝ) ^ ((freqProfile k.1 j : ℝ) - 1) ≤ (max 1 (k.1 j).natAbs : ℝ) := fun j ↦ by
        have hm := (int_bounds_of_mem_dyadicIntBlock
          ((mem_dyadicIntBlock_iff _ _).mpr rfl : k.1 j ∈ dyadicIntBlock (freqProfile k.1 j))).1
        rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_natCast]
        linarith
      have hp : ∏ j : Fin d, (2 : ℝ) ^ ((freqProfile k.1 j : ℝ) - 1) ≤
          ∏ j : Fin d, (max 1 (k.1 j).natAbs : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hj j
      rw [← Real.rpow_sum_of_pos two_pos, Finset.sum_sub_distrib, ← Nat.cast_sum] at hp
      refine (Real.rpow_le_rpow_of_exponent_le one_lt_two.le ?_).trans hp
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hcast : ((ℓ + 1 : ℕ) : ℝ) ≤ ((∑ j : Fin d, freqProfile k.1 j : ℕ) : ℝ) := by
        exact_mod_cast hgt
      linarith
    rw [maxFreqWeight_eq_prod_rpow]
    exact (Real.rpow_le_rpow (by positivity) hprod_ge hr).trans_eq'
      (by rw [← Real.rpow_mul two_pos.le, mul_comm])
  have hl1_sub : (∑' k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ},
      ‖UnitAddTorus.mFourierCoeff f k.1‖) ≤
      (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ)) := by
    have hsub_sum : Summable fun k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ} ↦
        ‖UnitAddTorus.mFourierCoeff f k.1‖ * maxFreqWeight r k.1 := hf_sum.subtype _
    have h1 : (∑' k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ},
        ‖UnitAddTorus.mFourierCoeff f k.1‖ * maxFreqWeight r k.1) ≤ 1 := by
      refine hsub_sum.tsum_le_of_sum_le fun F ↦ ?_
      have hmap_eq : (∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f k.1‖ * maxFreqWeight r k.1) =
          ∑ k ∈ F.map ⟨Subtype.val, Subtype.val_injective⟩,
            ‖UnitAddTorus.mFourierCoeff f k‖ * maxFreqWeight r k :=
        (Finset.sum_map F ⟨Subtype.val, Subtype.val_injective⟩
          (fun k ↦ ‖UnitAddTorus.mFourierCoeff f k‖ * maxFreqWeight r k)).symm
      rw [hmap_eq]
      exact (hf_sum.sum_le_tsum _ fun _ _ ↦
        mul_nonneg (norm_nonneg _) (maxFreqWeight_pos r _).le).trans hf_le1
    have hterm : ∀ k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ},
        ‖UnitAddTorus.mFourierCoeff f k.1‖ ≤
          ((2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ))) *
            (‖UnitAddTorus.mFourierCoeff f k.1‖ * maxFreqWeight r k.1) := fun k ↦ by
      have hcancel : ((2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ))) *
          (2 : ℝ) ^ (r * (((ℓ + 1 : ℕ) : ℝ) - (d : ℝ))) = 1 := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        have : r * (d : ℝ) + -r * ((ℓ + 1 : ℕ) : ℝ) + r * (((ℓ + 1 : ℕ) : ℝ) - (d : ℝ)) = 0 := by
          ring
        rw [this, Real.rpow_zero]
      calc
        ‖UnitAddTorus.mFourierCoeff f k.1‖
            = ‖UnitAddTorus.mFourierCoeff f k.1‖ *
                (((2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ))) *
                  (2 : ℝ) ^ (r * (((ℓ + 1 : ℕ) : ℝ) - (d : ℝ)))) := by rw [hcancel, mul_one]
        _ ≤ ‖UnitAddTorus.mFourierCoeff f k.1‖ *
              (((2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ))) *
                maxFreqWeight r k.1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw_ge k) (by positivity))
            (norm_nonneg _)
        _ = _ := by ring
    have hl1_summable : Summable fun k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ} ↦
        ‖UnitAddTorus.mFourierCoeff f k.1‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hsub_sum.mul_left _)
    calc
      ∑' k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ}, ‖UnitAddTorus.mFourierCoeff f k.1‖
          ≤ ∑' k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ},
              ((2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ))) *
                (‖UnitAddTorus.mFourierCoeff f k.1‖ * maxFreqWeight r k.1) :=
        hl1_summable.tsum_le_tsum hterm (hsub_sum.mul_left _)
      _ = ((2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ))) *
            ∑' k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ},
              ‖UnitAddTorus.mFourierCoeff f k.1‖ * maxFreqWeight r k.1 := tsum_mul_left
      _ ≤ (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ)) :=
        mul_le_of_le_one_right (by positivity) h1
  -- `∑ |c_k|^2 ≤ (∑ |c_k|)^2`
  have hl2_le_l1_sq : (∑' k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ},
      ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2) ≤
      ((2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ))) ^ 2 := by
    have hsum_sq : Summable fun k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ} ↦
        ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2 :=
      ((UnitAddTorus.hasSum_sq_mFourierCoeff
        ((ContinuousMap.mk f hf_cont).toLp 2 (torusHaarMeasure d) ℂ)).summable.congr
        fun k ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
          (UnitAddTorus.mFourierCoeff_toLp (ContinuousMap.mk f hf_cont) k)).subtype _
    refine hsum_sq.tsum_le_of_sum_le fun F ↦ ?_
    have hfin_sq : (∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2) ≤
        (∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f k.1‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    have hl1_summable : Summable fun k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ} ↦
        ‖UnitAddTorus.mFourierCoeff f k.1‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hf_sum.subtype _)
      have h1 : 1 ≤ maxFreqWeight r k.1 := one_le_maxFreqWeight hr k.1
      dsimp only [Function.comp_apply]
      nlinarith [norm_nonneg (UnitAddTorus.mFourierCoeff f k.1)]
    have hfin_l1 : ∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f k.1‖ ≤
        (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ)) :=
      (hl1_summable.sum_le_tsum F (fun _ _ ↦ norm_nonneg _)).trans hl1_sub
    exact hfin_sq.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hfin_l1 2)
  rw [← eLpNorm_sub_hyperbolicCrossProj_two_sq hf_cont] at hl2_le_l1_sq
  have hreal_le : (eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2
      (torusHaarMeasure d)).toReal ≤
      (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ)) := by
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2
      (torusHaarMeasure d)),
      (by positivity : 0 ≤ (2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * ((ℓ + 1 : ℕ) : ℝ)))]
  rw [← ENNReal.ofReal_toReal hrem_mem.eLpNorm_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- **Step hyperbolic cross $L_2$ upper bound on $\mathbf{E}^r_d(\mathbb{T}^d)$**:
for `d ≥ 1` and `1 / 2 < r`, there exists `C > 0` such that for every `ℓ : ℕ` and
`f ∈ korobovBall d r`,
`eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 μ ≤
  ENNReal.ofReal (C * ((ℓ + 2 : ℕ) : ℝ) ^ ((d - 1 : ℝ) / 2) * 2 ^ (-(r - 1 / 2) * (ℓ + 1)))`. -/
theorem korobovBall_hyperbolicCross_l2_le {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 1 / 2 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ℓ : ℕ) {f : UnitAddTorus (Fin d) → ℂ}, f ∈ korobovBall d r →
        eLpNorm (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 (torusHaarMeasure d) ≤
          ENNReal.ofReal (C * ((ℓ + 2 : ℕ) : ℝ) ^ (((d - 1 : ℕ) : ℝ) / 2) *
            (2 : ℝ) ^ (-(r - 1 / 2) * ((ℓ + 1 : ℕ) : ℝ))) := by
  classical
  have hr0 : 0 < r := by linarith
  set q : ℝ := (2 : ℝ) ^ (-(2 * r - 1))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hbase_sum : ∀ k : ℕ, Summable fun t : ℕ ↦ (t : ℝ) ^ k * q ^ t := fun k ↦
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hq_pos.le])
  have hpoly_sum : Summable fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) ^ (d - 1) * q ^ t := by
    have hexp : (fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) ^ (d - 1) * q ^ t) =
        fun t : ℕ ↦ ∑ j ∈ Finset.range (d - 1 + 1),
          ((d - 1).choose j : ℝ) * ((t : ℝ) ^ j * q ^ t) := by
      ext t; push_cast; rw [add_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [one_pow]; ring
    rw [hexp]
    exact summable_sum fun j _ ↦ (hbase_sum j).mul_left _
  set S_tot : ℝ := (2 : ℝ) ^ (2 * r * (d : ℝ)) *
    ∑' t : ℕ, ((t + 1 : ℕ) : ℝ) ^ (d - 1) * q ^ t
  have hS_pos : 0 < S_tot := by
    have h0 := hpoly_sum.le_tsum 0 (fun _ _ ↦ by positivity)
    have h0_pos : 0 < ((0 + 1 : ℕ) : ℝ) ^ (d - 1) * q ^ 0 := by positivity
    have : 0 < ∑' t : ℕ, ((t + 1 : ℕ) : ℝ) ^ (d - 1) * q ^ t := lt_of_lt_of_le h0_pos h0
    positivity
  refine ⟨Real.sqrt S_tot, Real.sqrt_pos.mpr hS_pos, fun ℓ {f} hf ↦ ?_⟩
  rcases hf with ⟨hf_cont, hf_sup⟩
  have hrem_mem : MemLp (fun x ↦ f x - hyperbolicCrossProj ℓ f x) 2 (torusHaarMeasure d) :=
    memLp_sub_hyperbolicCrossProj hf_cont
  have hcoeff_le : ∀ k : Fin d → ℤ,
      ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 ≤ (maxFreqWeight r k)⁻¹ ^ 2 := fun k ↦ by
    have hw_pos := maxFreqWeight_pos r k
    have hle : ‖UnitAddTorus.mFourierCoeff f k‖ ≤ (maxFreqWeight r k)⁻¹ := by
      simpa using (le_inv_mul_iff₀' hw_pos).mpr (hf_sup k)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hmax_shell : ∀ {m : ℕ} {k : Fin d → ℤ}, k ∈ freqShell d m →
      (maxFreqWeight r k)⁻¹ ^ 2 ≤ (2 : ℝ) ^ (2 * r * (d : ℝ)) * (2 : ℝ) ^ (-2 * r * (m : ℝ)) := by
    intro m k hk
    rw [mem_freqShell_iff] at hk
    have hprod_ge : (2 : ℝ) ^ ((m : ℝ) - (d : ℝ)) ≤ ∏ j : Fin d, (max 1 (k j).natAbs : ℝ) := by
      have hj : ∀ j : Fin d,
          (2 : ℝ) ^ ((freqProfile k j : ℝ) - 1) ≤ (max 1 (k j).natAbs : ℝ) := fun j ↦ by
        have hm := (int_bounds_of_mem_dyadicIntBlock
          ((mem_dyadicIntBlock_iff _ _).mpr rfl : k j ∈ dyadicIntBlock (freqProfile k j))).1
        rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_natCast]
        linarith
      have hp : ∏ j : Fin d, (2 : ℝ) ^ ((freqProfile k j : ℝ) - 1) ≤
          ∏ j : Fin d, (max 1 (k j).natAbs : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hj j
      rwa [← Real.rpow_sum_of_pos two_pos, Finset.sum_sub_distrib, ← Nat.cast_sum, hk,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hp
    set P := ∏ j : Fin d, (max 1 (k j).natAbs : ℝ)
    have hP_pos : 0 < P := Finset.prod_pos fun _ _ ↦ by positivity
    have heq : (maxFreqWeight r k)⁻¹ ^ 2 = P ^ (-2 * r) := by
      rw [maxFreqWeight_eq_prod_rpow, ← Real.rpow_neg hP_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hP_pos.le]
      ring_nf
    rw [heq]
    have hrp := Real.rpow_le_rpow (by positivity) hprod_ge (by positivity : 0 ≤ 2 * r)
    have hinv := inv_anti₀ (by positivity) hrp
    rw [← Real.rpow_neg hP_pos.le, ← Real.rpow_neg (by positivity),
      ← Real.rpow_mul two_pos.le, show -(2 * r) = -2 * r by ring] at hinv
    refine hinv.trans_eq ?_
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  have hsum_f : Summable fun k : Fin d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
    (UnitAddTorus.hasSum_sq_mFourierCoeff
      ((ContinuousMap.mk f hf_cont).toLp 2 (torusHaarMeasure d) ℂ)).summable.congr
      fun k ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
        (UnitAddTorus.mFourierCoeff_toLp (ContinuousMap.mk f hf_cont) k)
  have htail_le : (∑' k : {k : Fin d → ℤ // k ∉ stepHyperbolicCross d ℓ},
      ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2) ≤
      S_tot * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ (-(2 * r - 1) * ((ℓ + 1 : ℕ) : ℝ)) := by
    refine (hsum_f.subtype _).tsum_le_of_sum_le fun F_sub ↦ ?_
    let T_max := F_sub.sup (fun k ↦ (∑ j : Fin d, freqProfile k.1 j) - (ℓ + 1)) + 1
    have hsub_union : F_sub.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        (Finset.range T_max).biUnion (fun t ↦ freqShell d (ℓ + 1 + t)) := by
      intro k hk
      obtain ⟨k_sub, hk_mem, rfl⟩ := Finset.mem_map.mp hk
      have hgt : ℓ < ∑ j : Fin d, freqProfile k_sub.1 j :=
        not_le.mp (mt (mem_stepHyperbolicCross_iff k_sub.1).mpr k_sub.2)
      let t := (∑ j : Fin d, freqProfile k_sub.1 j) - (ℓ + 1)
      have ht_lt : t < T_max :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun u ↦ (∑ j, freqProfile u.1 j) - (ℓ + 1)) hk_mem)
      rw [Finset.mem_biUnion]
      refine ⟨t, Finset.mem_range.mpr ht_lt, (mem_freqShell_iff _).mpr ?_⟩
      dsimp only [t, Function.Embedding.coeFn_mk]
      omega
    calc
      ∑ k ∈ F_sub, ‖UnitAddTorus.mFourierCoeff f k.1‖ ^ 2
          ≤ ∑ t ∈ Finset.range T_max,
              ∑ k ∈ freqShell d (ℓ + 1 + t), (maxFreqWeight r k)⁻¹ ^ 2 := by
        refine (Finset.sum_le_sum fun k _ ↦ hcoeff_le k.1).trans ?_
        have hmap_eq : (∑ k ∈ F_sub, (maxFreqWeight r k.1)⁻¹ ^ 2) =
            ∑ k ∈ F_sub.map ⟨Subtype.val, Subtype.val_injective⟩, (maxFreqWeight r k)⁻¹ ^ 2 :=
          (Finset.sum_map F_sub ⟨Subtype.val, Subtype.val_injective⟩
            (fun k ↦ (maxFreqWeight r k)⁻¹ ^ 2)).symm
        rw [hmap_eq]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_union (fun _ _ _ ↦ sq_nonneg _)).trans_eq
          (Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
            rw [mem_freqShell_iff] at h1 h2; omega)
      _ ≤ ∑ t ∈ Finset.range T_max,
            (2 : ℝ) ^ (2 * r * (d : ℝ)) * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) *
              (2 : ℝ) ^ (-(2 * r - 1) * ((ℓ + 1 : ℕ) : ℝ)) *
              (((t + 1 : ℕ) : ℝ) ^ (d - 1) * q ^ t) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hcard_le : ((freqShell d (ℓ + 1 + t)).card : ℝ) ≤
            ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) * ((t + 1 : ℕ) : ℝ) ^ (d - 1) *
              (2 : ℝ) ^ ((ℓ + 1 + t : ℕ) : ℝ) := by
          rw [card_freqShell, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hp_le := card_profileShell_le hd (ℓ + 1 + t)
          have hmul_le : ℓ + 1 + t + 1 ≤ (ℓ + 2) * (t + 1) := by nlinarith
          have hpow := Nat.pow_le_pow_left hmul_le (d - 1)
          rw [Nat.mul_pow] at hpow
          exact_mod_cast hp_le.trans hpow
        have hqt : q ^ t = (2 : ℝ) ^ (-(2 * r - 1) * (t : ℝ)) := by
          rw [← Real.rpow_natCast q, ← Real.rpow_mul two_pos.le]
        have hexp_eq : (2 : ℝ) ^ ((ℓ + 1 + t : ℕ) : ℝ) *
            (2 : ℝ) ^ (-2 * r * ((ℓ + 1 + t : ℕ) : ℝ)) =
            (2 : ℝ) ^ (-(2 * r - 1) * ((ℓ + 1 : ℕ) : ℝ)) * q ^ t := by
          rw [hqt, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1; push_cast; ring
        calc
          ∑ k ∈ freqShell d (ℓ + 1 + t), (maxFreqWeight r k)⁻¹ ^ 2
              ≤ ((freqShell d (ℓ + 1 + t)).card : ℝ) *
                  ((2 : ℝ) ^ (2 * r * (d : ℝ)) *
                    (2 : ℝ) ^ (-2 * r * ((ℓ + 1 + t : ℕ) : ℝ))) :=
            (Finset.sum_le_sum fun k hk ↦ hmax_shell hk).trans_eq (by simp)
          _ ≤ (((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) * ((t + 1 : ℕ) : ℝ) ^ (d - 1) *
                (2 : ℝ) ^ ((ℓ + 1 + t : ℕ) : ℝ)) *
                ((2 : ℝ) ^ (2 * r * (d : ℝ)) *
                  (2 : ℝ) ^ (-2 * r * ((ℓ + 1 + t : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = (2 : ℝ) ^ (2 * r * (d : ℝ)) * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) *
                ((t + 1 : ℕ) : ℝ) ^ (d - 1) *
                ((2 : ℝ) ^ ((ℓ + 1 + t : ℕ) : ℝ) *
                  (2 : ℝ) ^ (-2 * r * ((ℓ + 1 + t : ℕ) : ℝ))) := by ring
          _ = _ := by rw [hexp_eq]; ring
      _ = ((2 : ℝ) ^ (2 * r * (d : ℝ)) * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) *
            (2 : ℝ) ^ (-(2 * r - 1) * ((ℓ + 1 : ℕ) : ℝ))) *
            ∑ t ∈ Finset.range T_max, ((t + 1 : ℕ) : ℝ) ^ (d - 1) * q ^ t :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ S_tot * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) *
            (2 : ℝ) ^ (-(2 * r - 1) * ((ℓ + 1 : ℕ) : ℝ)) := by
        have htsum := hpoly_sum.sum_le_tsum (Finset.range T_max) (fun _ _ ↦ by positivity)
        have hnn : 0 ≤ (2 : ℝ) ^ (2 * r * (d : ℝ)) * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) *
            (2 : ℝ) ^ (-(2 * r - 1) * ((ℓ + 1 : ℕ) : ℝ)) := by positivity
        have := mul_le_mul_of_nonneg_left htsum hnn
        dsimp only [S_tot]
        linarith
  rw [← eLpNorm_sub_hyperbolicCrossProj_two_sq hf_cont] at htail_le
  have hsqrt := Real.le_sqrt_of_sq_le htail_le
  have hrhs_eq : Real.sqrt (S_tot * ((ℓ + 2 : ℕ) : ℝ) ^ (d - 1) *
      (2 : ℝ) ^ (-(2 * r - 1) * ((ℓ + 1 : ℕ) : ℝ))) =
      Real.sqrt S_tot * ((ℓ + 2 : ℕ) : ℝ) ^ (((d - 1 : ℕ) : ℝ) / 2) *
        (2 : ℝ) ^ (-(r - 1 / 2) * ((ℓ + 1 : ℕ) : ℝ)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hS_pos.le]
    congr 1
    · congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((ℓ + 2 : ℕ) : ℝ),
        ← Real.rpow_mul (by positivity)]
      ring_nf
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]
      congr 1; ring
  rw [hrhs_eq] at hsqrt
  rw [← ENNReal.ofReal_toReal hrem_mem.eLpNorm_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal hsqrt

end PaperLib.Fourier
