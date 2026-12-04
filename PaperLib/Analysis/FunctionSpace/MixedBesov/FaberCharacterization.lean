/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.FaberSchauder.Multivariate
public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.Basic
public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.Sobolev

import PaperLib.Analysis.FunctionSpace.MixedBesov.FaberKernel
import PaperLib.Analysis.FunctionalSpaces.MixedBesov.PeetreMaximal
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Faber–Schauder Characterization of Periodic Mixed Besov and Sobolev Spaces

This module bridges the periodic tensorized Faber–Schauder basis and sequence spaces
(`PaperLib.Analysis.Approximation.FaberSchauder.Multivariate`) with periodic mixed Besov spaces
$S^r_{p,q} B(\mathbb{T}^d)$ (`PaperLib.Analysis.FunctionalSpaces.MixedBesov.Basic`) and mixed
Sobolev spaces $H^s_{\mathrm{mix}}(\mathbb{T}^d)$ (`MixedBesov.Sobolev`), combining the local
dyadic cell and transfer-kernel estimates from `MixedBesov.FaberKernel`:

1. **Exact Bridge to Mixed Second Differences and $H^2_{\mathrm{mix}}$ Bound**:
   `PaperLib.FaberSchauder.faberCoeff` and `PaperLib.FaberSchauder.dyadicIndices` coincide with
   `UnitAddTorus.mixedSecondDiffCoeff` and `UnitAddTorus.mixedFaberGridBox`, yielding the endpoint
   estimate `faberSeqENorm_faberCoeff_le_mixedSobolevENorm_two`.
2. **Full-Range Faber–Schauder Besov Embedding**:
   For $1 / 2 < p \le \infty$, $0 < q \le \infty$, and $1 / p < r < 2$ (with $1 / \infty := 0$),
   every $f \in C(\mathbb{T}^d)$ satisfies
   $\|d_{\mathbf{j}, \mathbf{k}}(f)\|_{s^r_{p,q} b} \le C \|f\|_{S^r_{p,q} B(\mathbb{T}^d)}$.
3. **Nonconstant Trigonometric Witness**:
   `PaperLib.UnitAddTorus.firstCoordCosine` has strictly positive and finite $s^r_{p,q} b$ sequence
   norm.

## Main definitions

* `PaperLib.UnitAddTorus.firstCoordCosine`: periodic cosine along the first coordinate on
  `UnitAddTorus (Fin d)`.

## Main results

* `PaperLib.UnitAddTorus.dyadicCard_eq_faberGridSize`,
  `PaperLib.UnitAddTorus.dyadicIndices_eq_mixedFaberGridBox`,
  `PaperLib.UnitAddTorus.faberCoeff_eq_mixedSecondDiffCoeff`,
  `PaperLib.UnitAddTorus.faberSeqENorm_faberCoeff_le_mixedSobolevENorm_two`.
* `PaperLib.UnitAddTorus.faberSeqENorm_faberCoeff_le_mixedBesovENorm`,
  `PaperLib.UnitAddTorus.faberSeqENorm_faberCoeff_ne_top_of_memMixedBesov`.
* `PaperLib.UnitAddTorus.firstCoordCosine_def`, `PaperLib.UnitAddTorus.firstCoordCosine_zero`,
  `PaperLib.UnitAddTorus.exists_ne_firstCoordCosine`,
  `PaperLib.UnitAddTorus.continuous_firstCoordCosine`,
  `PaperLib.UnitAddTorus.faberSeqENorm_faberCoeff_firstCoordCosine_pos`,
  `PaperLib.UnitAddTorus.faberSeqENorm_faberCoeff_firstCoordCosine_ne_top`.

## References

* H. Triebel, *Bases in Function Spaces, Sampling, Discrepancy, Numerical Integration*,
  EMS Tracts in Mathematics, EMS Press, 2010 (DOI: `10.4171/085`).
* D. Dũng, V. Temlyakov, and T. Ullrich, *Hyperbolic Cross Approximation*,
  Advanced Courses in Mathematics — CRM Barcelona, Birkhäuser, 2018
  (DOI: `10.1007/978-3-319-92240-9`).
* T. Figiel and T. Wojtaszczyk, *Special Bases in Function Spaces*,
  Handbook of the Geometry of Banach Spaces, Elsevier, 2001
  (DOI: `10.1016/s1874-5849(01)80016-4`).
* J. Vybíral, *Function spaces with dominating mixed smoothness*,
  Dissertationes Mathematicae 436, 2006 (DOI: `10.4064/dm436-0-1`).
* W. Sickel and T. Ullrich, *Tensor products of Sobolev–Besov spaces and applications to
  approximation from the hyperbolic cross*, J. Approx. Theory 161 (2009), 748–786
  (DOI: `10.1016/j.jat.2009.01.001`).
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set AddCircle
open scoped BigOperators ENNReal NNReal Real ComplexConjugate ContDiff

namespace PaperLib.UnitAddTorus

open PaperLib
open _root_.UnitAddTorus

open PaperLib.UnitAddTorus

/-! ### 1. Exact Bridge to `Sobolev.lean` and the $H^2_{\mathrm{mix}}$ Bound -/

/-- `FaberSchauder.dyadicCard` and `UnitAddTorus.faberGridSize` coincide for every `j : ℤ`. -/
theorem dyadicCard_eq_faberGridSize (j : ℤ) :
    FaberSchauder.dyadicCard j = faberGridSize j := by
  rw [FaberSchauder.dyadicCard_def, faberGridSize_def]
  split_ifs with hj <;> [rw [Int.toNat_of_nonpos hj.le, pow_zero]; rfl]

/-- `FaberSchauder.dyadicIndices` and `UnitAddTorus.mixedFaberGridBox` coincide for every
level vector `j : Fin d → ℤ`. -/
theorem dyadicIndices_eq_mixedFaberGridBox {d : ℕ} (j : Fin d → ℤ) :
    FaberSchauder.dyadicIndices j = mixedFaberGridBox j := by
  rw [FaberSchauder.dyadicIndices_def, mixedFaberGridBox_def]; simp_rw [dyadicCard_eq_faberGridSize]

private lemma stencil1D_fourier_eq (j m : ℤ) (k : ℕ) :
    (-(1 / 2 : ℂ)) ^ (if 0 ≤ j then 1 else 0) *
        ∑ l ∈ FaberSchauder.stencilSet1D j, (-2 : ℂ) ^ (if l = 1 then 1 else 0) *
          fourier m (FaberSchauder.samplePoint1D j k l) =
      univarFaberDiffSymbol j m *
        fourier m (((k : ℝ) / (faberGridSize j : ℝ) : ℝ) : UnitAddCircle) := by
  by_cases hj : j < 0
  · rw [FaberSchauder.stencilSet1D_of_neg hj, ite_eq_right (not_le.mpr hj), pow_zero, one_mul,
      Finset.sum_singleton, ite_eq_right (by decide : (0 : ℕ) ≠ 1), pow_zero, one_mul,
      univarFaberDiffSymbol_def, ite_eq_left hj, faberGridSize_def, ite_eq_left hj, one_mul]
    congr 1; simp [FaberSchauder.samplePoint1D_def, Int.toNat_of_nonpos hj.le]
  · have hj0 : 0 ≤ j := not_lt.mp hj
    rw [FaberSchauder.stencilSet1D_of_nonneg hj0, ite_eq_left hj0, pow_one,
      univarFaberDiffSymbol_def, ite_eq_right hj, faberGridSize_def, ite_eq_right hj]
    set n := j.toNat
    have hadd (x y : UnitAddCircle) : fourier m (x + y) = fourier m x * fourier m y := by
      rw [fourier_apply, fourier_apply, fourier_apply, smul_add, toCircle_add, Circle.coe_mul]
    have hstep (l : ℕ) : FaberSchauder.samplePoint1D j k l =
        (((k : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : UnitAddCircle) +
          (((l : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹ : ℝ) : UnitAddCircle) := by
      rw [FaberSchauder.samplePoint1D_def, ← QuotientAddGroup.mk_add]; congr 1
      rw [zpow_neg, zpow_natCast]; push_cast [pow_succ]; ring
    set z : ℂ := fourier m ((((2 : ℝ) ^ (n + 1))⁻¹ : ℝ) : UnitAddCircle)
    set b : ℂ := fourier m (((k : ℝ) / ((2 ^ n : ℕ) : ℝ) : ℝ) : UnitAddCircle)
    have h0 : fourier m (FaberSchauder.samplePoint1D j k 0) = b := by rw [hstep 0]; simp [b]
    have h1 : fourier m (FaberSchauder.samplePoint1D j k 1) = b * z := by
      rw [hstep 1, Nat.cast_one, one_mul, hadd]
    have h2 : fourier m (FaberSchauder.samplePoint1D j k 2) = b * (z * z) := by
      rw [hstep 2, hadd, show ((2 : ℕ) : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹ =
          ((2 : ℝ) ^ (n + 1))⁻¹ + ((2 : ℝ) ^ (n + 1))⁻¹ by push_cast; ring,
        QuotientAddGroup.mk_add, hadd]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
      show (0 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
      pow_zero, pow_one, one_mul, h0, h1, h2]
    ring

private def faberCoeffComplex {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ)
    (F : UnitAddTorus (Fin d) → ℂ) : ℂ :=
  (-(1 / 2 : ℂ)) ^ (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i).card *
    ∑ l ∈ FaberSchauder.stencilSet j,
      (-2 : ℂ) ^ (Finset.univ.filter fun i : Fin d ↦ l i = 1).card *
        F (FaberSchauder.samplePoint j k l)

private lemma faberCoeffComplex_mFourier {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ)
    (m : Fin d → ℤ) :
    faberCoeffComplex j k (mFourier m) =
      (∏ i : Fin d, univarFaberDiffSymbol (j i) (m i)) * ∏ i : Fin d,
        fourier (m i) (((k i : ℝ) / (faberGridSize (j i) : ℝ) : ℝ) : UnitAddCircle) := by
  classical
  unfold faberCoeffComplex
  have hc1 : (-(1 / 2 : ℂ)) ^ (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i).card =
      ∏ i : Fin d, (-(1 / 2 : ℂ)) ^ (if 0 ≤ j i then 1 else 0) := by
    rw [Finset.card_filter, Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ l ∈ FaberSchauder.stencilSet j,
        (-2 : ℂ) ^ (Finset.univ.filter fun i : Fin d ↦ l i = 1).card *
          mFourier m (FaberSchauder.samplePoint j k l) =
      ∏ i : Fin d, ∑ l ∈ FaberSchauder.stencilSet1D (j i),
        (-2 : ℂ) ^ (if l = 1 then 1 else 0) *
          fourier (m i) (FaberSchauder.samplePoint1D (j i) (k i) l) := by
    rw [FaberSchauder.stencilSet_def, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.card_filter]
    congr 1
    rw [show FaberSchauder.samplePoint j k l =
        fun i ↦ FaberSchauder.samplePoint1D (j i) (k i) (l i) from
      funext fun i ↦ by rw [FaberSchauder.samplePoint_def, FaberSchauder.samplePoint1D_def]]
    rfl
  rw [hc1, hsum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ stencil1D_fourier_eq (j i) (m i) (k i)

private lemma faberCoeff_eq_mixedSecondDiffCoeff_of_smooth {d : ℕ} (j : Fin d → ℤ)
    (k : Fin d → ℕ) {g : UnitAddTorus (Fin d) → ℝ}
    (hg : (fun x ↦ (g x : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d)) :
    FaberSchauder.faberCoeff j k g = mixedSecondDiffCoeff j k g := by
  have hg_cont : Continuous g := Complex.continuous_re.comp
    (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hg)
  have hg_sob : mixedSobolevENorm 2 g ≠ ⊤ :=
    ((memMixedSobolev_iff 2 g).mp (memMixedSobolev_of_smooth 2 hg)).2
  have hhs : HasSum (fun m : Fin d → ℤ ↦
      mFourierCoeff (fun z ↦ (g z : ℂ)) m * faberCoeffComplex j k (mFourier m))
      (FaberSchauder.faberCoeff j k g : ℂ) := by
    have h1 := ((hasSum_sum (s := FaberSchauder.stencilSet j) fun l _ ↦
      (hasSum_mFourier_of_memMixedSobolev (s := 2) (by norm_num) hg_cont hg_sob
        (FaberSchauder.samplePoint j k l)).mul_left
        ((-2 : ℂ) ^ (Finset.univ.filter fun i : Fin d ↦ l i = 1).card)).mul_left
        ((-(1 / 2 : ℂ)) ^ (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i).card))
    rw [show (-(1 / 2 : ℂ)) ^ (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i).card *
        ∑ l ∈ FaberSchauder.stencilSet j,
          (-2 : ℂ) ^ (Finset.univ.filter fun i : Fin d ↦ l i = 1).card *
            (g (FaberSchauder.samplePoint j k l) : ℂ) =
        (FaberSchauder.faberCoeff j k g : ℂ) by
      rw [FaberSchauder.faberCoeff_def]; push_cast; rfl] at h1
    refine h1.congr_fun fun m ↦ ?_
    unfold faberCoeffComplex; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [faberCoeffComplex_mFourier, ← mul_assoc] at hhs
  exact Complex.ofReal_injective (hhs.tsum_eq.symm.trans
    (mixedSecondDiffCoeff_eq_tsum_mFourierCoeff (s := 2) (by norm_num) j k hg_cont hg_sob).symm)

private lemma fourier_one_eq_one_iff (t : UnitAddCircle) : fourier 1 t = 1 ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, fourier_eval_zero]⟩
  let r := AddCircle.equivIco (1 : ℝ) 0 t
  have ht_eq : ((r.1 : ℝ) : UnitAddCircle) = t := AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0)
  have hr := r.2; simp only [zero_add] at hr
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp
    (show Complex.exp (2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (r.1 : ℂ) / (1 : ℝ)) = 1 by
      rw [← fourier_coe_apply, ht_eq, h])
  have hpiI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hr_eq : r.1 = (n : ℝ) := by
    exact_mod_cast mul_right_cancel₀ hpiI
      (show (r.1 : ℂ) * (2 * ↑Real.pi * Complex.I) = (n : ℂ) * (2 * ↑Real.pi * Complex.I) by
        convert hn using 1; push_cast; ring)
  have hz0 : (0 : ℤ) ≤ n := by exact_mod_cast (hr_eq ▸ hr.1 : (0 : ℝ) ≤ (n : ℝ))
  have hz1 : n < (1 : ℤ) := by exact_mod_cast (hr_eq ▸ hr.2 : (n : ℝ) < 1)
  rw [← ht_eq, hr_eq, show n = 0 by omega, Int.cast_zero, QuotientAddGroup.mk_zero]

/-- `FaberSchauder.faberCoeff` and `UnitAddTorus.mixedSecondDiffCoeff` coincide for every
`j : Fin d → ℤ`, `k : Fin d → ℕ`, and `f : UnitAddTorus (Fin d) → ℝ`. -/
theorem faberCoeff_eq_mixedSecondDiffCoeff {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℝ) :
    FaberSchauder.faberCoeff j k f = mixedSecondDiffCoeff j k f := by
  classical
  let pt : (Fin d → ℕ) → UnitAddTorus (Fin d) := fun l i ↦
    (((k i : ℝ) + (l i : ℝ) / 2) / (faberGridSize (j i) : ℝ) : UnitAddCircle)
  have hpt (l : Fin d → ℕ) : FaberSchauder.samplePoint j k l = pt l := by
    ext i; dsimp only [pt]
    rw [FaberSchauder.samplePoint_def, ← dyadicCard_eq_faberGridSize, FaberSchauder.dyadicCard_def]
    congr 1; rw [zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul]; ring
  let S : Finset (UnitAddTorus (Fin d)) := (FaberSchauder.stencilSet j).image pt ∪
    (Fintype.piFinset fun i : Fin d ↦ faberStencilIdx (j i)).image pt
  let sep (z x : UnitAddTorus (Fin d)) : ℝ :=
    ∑ i : Fin d, Complex.normSq (fourier 1 (x i - z i) - 1)
  have hsep_pos {y z : UnitAddTorus (Fin d)} (hyz : y ≠ z) : 0 < sep z y := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hyz
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ Complex.normSq_nonneg _)
      (Finset.mem_univ i₀))
    exact Complex.normSq_pos.mpr (sub_ne_zero.mpr fun h ↦
      hi₀ (sub_eq_zero.mp ((fourier_one_eq_one_iff _).mp h)))
  have hsep_cd (z : UnitAddTorus (Fin d)) :
      ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ (sep z (fun i ↦ (x i : UnitAddCircle)) : ℂ)) := by
    have hfun : (fun x : Fin d → ℝ ↦ (sep z (fun i ↦ (x i : UnitAddCircle)) : ℂ)) =
        fun x ↦ ∑ i : Fin d, Complex.ofRealCLM
          (let w := fourier 1 ((x i : UnitAddCircle) - z i) - 1
           Complex.reCLM w * Complex.reCLM w + Complex.imCLM w * Complex.imCLM w) :=
      funext fun _ ↦ by simp [sep, Complex.normSq_apply]
    rw [hfun]; refine ContDiff.sum fun i _ ↦ Complex.ofRealCLM.contDiff.comp ?_
    obtain ⟨zi, hzi⟩ := QuotientAddGroup.mk_surjective (z i)
    have hw : ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ fourier 1 ((x i : UnitAddCircle) - z i) - 1) := by
      have h1 : (fun x : Fin d → ℝ ↦ fourier 1 ((x i : UnitAddCircle) - z i) - 1) =
          fun x ↦ Complex.exp ((2 * ↑Real.pi * Complex.I) * Complex.ofRealCLM (x i - zi)) - 1 :=
        funext fun x ↦ by
          rw [← hzi, ← QuotientAddGroup.mk_sub, fourier_coe_apply, Complex.ofRealCLM_apply]
          congr 1; apply congrArg Complex.exp; push_cast; ring
      rw [h1]; exact (ContDiff.cexp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).sub contDiff_const)))).sub contDiff_const
    exact ((Complex.reCLM.contDiff.comp hw).mul (Complex.reCLM.contDiff.comp hw)).add
      ((Complex.imCLM.contDiff.comp hw).mul (Complex.imCLM.contDiff.comp hw))
  let lagrange (y x : UnitAddTorus (Fin d)) : ℝ := ∏ z ∈ S.erase y, (sep z x / sep z y)
  let g (x : UnitAddTorus (Fin d)) : ℝ := ∑ y ∈ S, f y * lagrange y x
  have hlag_eval {y w : UnitAddTorus (Fin d)} (hw : w ∈ S) :
      lagrange y w = if y = w then 1 else 0 := by
    by_cases hyw : y = w
    · subst hyw; simp only [↓reduceIte, lagrange]
      exact Finset.prod_eq_one fun z hz ↦ div_self (hsep_pos (Finset.ne_of_mem_erase hz).symm).ne'
    · simp only [hyw, ↓reduceIte, lagrange]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hyw, hw⟩) (by simp [sep])
  have hg_eq_on_S {w : UnitAddTorus (Fin d)} (hw : w ∈ S) : g w = f w := by
    dsimp only [g]
    rw [Finset.sum_congr rfl fun y _ ↦ (by rw [hlag_eval hw]; split_ifs <;> ring :
      f y * lagrange y w = if y = w then f y else 0), Finset.sum_ite_eq', ite_eq_left hw]
  have hg_smooth : (fun x ↦ (g x : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d) := by
    have hcd_prod (y : UnitAddTorus (Fin d)) (T : Finset (UnitAddTorus (Fin d))) :
        ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ ∏ z ∈ T,
          ((sep z (fun i ↦ (x i : UnitAddCircle)) : ℂ) * (((sep z y)⁻¹ : ℝ) : ℂ))) := by
      induction T using Finset.induction_on with
      | empty => simp [contDiff_const]
      | insert z T hz ih =>
        simp_rw [Finset.prod_insert hz]; exact ((hsep_cd z).mul contDiff_const).mul ih
    rw [TauCeti.UnitAddTorus.mem_smoothFunctions, show (fun x : Fin d → ℝ ↦
        (g (fun i ↦ (x i : UnitAddCircle)) : ℂ)) = fun x ↦ ∑ y ∈ S, (f y : ℂ) *
        ∏ z ∈ S.erase y, ((sep z (fun i ↦ (x i : UnitAddCircle)) : ℂ) *
          (((sep z y)⁻¹ : ℝ) : ℂ)) from funext fun _ ↦ by
      simp only [g, lagrange, div_eq_mul_inv]; push_cast; rfl]
    exact ContDiff.sum fun y _ ↦ contDiff_const.mul (hcd_prod y (S.erase y))
  have hfaber_fg : FaberSchauder.faberCoeff j k f = FaberSchauder.faberCoeff j k g := by
    rw [FaberSchauder.faberCoeff_def, FaberSchauder.faberCoeff_def]; congr 1
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [hpt l, hg_eq_on_S (Finset.mem_union_left _ (Finset.mem_image_of_mem pt hl))]
  have hmsd_fg : mixedSecondDiffCoeff j k f = mixedSecondDiffCoeff j k g := by
    rw [mixedSecondDiffCoeff_def, mixedSecondDiffCoeff_def]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    change _ * f (pt l) = _ * g (pt l)
    rw [hg_eq_on_S (Finset.mem_union_right _ (Finset.mem_image_of_mem pt hl))]
  rw [hfaber_fg, hmsd_fg]; exact faberCoeff_eq_mixedSecondDiffCoeff_of_smooth j k hg_smooth

/-- Endpoint $H^2_{\mathrm{mix}}(\mathbb{T}^d) \hookrightarrow s^2_{2,\infty} b$ Faber–Schauder
sequence bound: for every continuous $f : \mathbb{T}^d \to \mathbb{R}$,
$\|d_{\mathbf{j}, \mathbf{k}}(f)\|_{s^2_{2,\infty} b} \le 96^d
\|f\|_{H^2_{\mathrm{mix}}(\mathbb{T}^d)}$. -/
theorem faberSeqENorm_faberCoeff_le_mixedSobolevENorm_two {d : ℕ}
    {f : UnitAddTorus (Fin d) → ℝ} (hf : Continuous f) :
    FaberSchauder.faberSeqENorm d 2 2 ⊤ (fun j k ↦ FaberSchauder.faberCoeff j k f) ≤
      ENNReal.ofReal ((96 : ℝ) ^ d) * mixedSobolevENorm 2 f := by
  by_cases htop : mixedSobolevENorm 2 f = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  rw [FaberSchauder.faberSeqENorm_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  refine iSup_le fun j ↦ ?_
  have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [FaberSchauder.faberSeqWeight_def, FaberSchauder.faberSeqInnerENorm_def,
    ite_eq_right h2ne, ite_eq_right h2ne, ENNReal.toReal_ofNat]
  have hsum_eq :
      (∑ k ∈ FaberSchauder.dyadicIndices j.1,
          (ENNReal.ofReal |FaberSchauder.faberCoeff j.1 k f|) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal
          (Real.sqrt (∑ k ∈ mixedFaberGridBox j.1, |mixedSecondDiffCoeff j.1 k f| ^ 2)) := by
    rw [dyadicIndices_eq_mixedFaberGridBox, Finset.sum_congr rfl fun k _ ↦ (by
        rw [faberCoeff_eq_mixedSecondDiffCoeff, ENNReal.rpow_two,
          ENNReal.ofReal_pow (abs_nonneg _)] :
        (ENNReal.ofReal |FaberSchauder.faberCoeff j.1 k f|) ^ (2 : ℝ) =
          ENNReal.ofReal (|mixedSecondDiffCoeff j.1 k f| ^ 2)),
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity),
      Real.sqrt_eq_rpow]
  rw [hsum_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal htop,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hj_le : ∑ i : Fin d, ((j.1 i).natAbs : ℝ) ≤ ∑ i : Fin d, ((j.1 i : ℝ) + 2) :=
    Finset.sum_le_sum fun i _ ↦ by
      have hi := j.2 i; rw [Nat.cast_natAbs, Int.cast_abs]
      rcases lt_or_ge (j.1 i) 0 with hneg | hnn
      · rw [show j.1 i = -1 by omega]; norm_num
      · rw [abs_of_nonneg (Int.cast_nonneg_iff.mpr hnn)]; linarith
  have hexp : (∑ i : Fin d, ((j.1 i).natAbs : ℝ)) * (2 - 1 / 2) ≤
      (3 : ℝ) * (∑ i : Fin d, (j.1 i : ℝ)) / 2 + 3 * (d : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hj_le; linarith
  have hw_le : (2 : ℝ) ^ ((∑ i : Fin d, ((j.1 i).natAbs : ℝ)) * (2 - 1 / 2)) ≤
      (8 : ℝ) ^ d * (2 : ℝ) ^ ((3 : ℝ) * (∑ i : Fin d, (j.1 i : ℝ)) / 2) :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq <| by
      rw [Real.rpow_add two_pos, mul_comm, show (3 : ℝ) * (d : ℝ) = 3 * (d : ℕ) by rfl,
        Real.rpow_mul zero_le_two, Real.rpow_natCast,
        show ((2 : ℝ) ^ (3 : ℝ)) ^ d = 8 ^ d by norm_num]
  have hsqrt_nn :=
    Real.sqrt_nonneg (∑ k ∈ mixedFaberGridBox j.1, |mixedSecondDiffCoeff j.1 k f| ^ 2)
  calc (2 : ℝ) ^ ((∑ i : Fin d, ((j.1 i).natAbs : ℝ)) * (2 - 1 / 2)) *
        Real.sqrt (∑ k ∈ mixedFaberGridBox j.1, |mixedSecondDiffCoeff j.1 k f| ^ 2)
      ≤ (8 : ℝ) ^ d * ((2 : ℝ) ^ ((3 : ℝ) * (∑ i : Fin d, (j.1 i : ℝ)) / 2) *
          Real.sqrt (∑ k ∈ mixedFaberGridBox j.1, |mixedSecondDiffCoeff j.1 k f| ^ 2)) := by
        nlinarith
    _ ≤ (8 : ℝ) ^ d * ((12 : ℝ) ^ d * (mixedSobolevENorm 2 f).toReal) :=
        mul_le_mul_of_nonneg_left (mixedSobolev_two_secondDiff_l2_sqrt_bound j.1 j.2 hf htop)
          (by positivity)
    _ = (96 : ℝ) ^ d * (mixedSobolevENorm 2 f).toReal := by rw [← mul_assoc, ← mul_pow]; norm_num

/-! ### 2. Full-Range Faber–Schauder Besov Embedding -/

section FullRangeBesov

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma rpow_tsum_le_tsum_rpow {ι : Type*} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (a : ι → ℝ≥0∞) : (∑' m, a m) ^ θ ≤ ∑' m, (a m) ^ θ := by
  classical
  have hfin (s : Finset ι) : (∑ m ∈ s, a m) ^ θ ≤ ∑ m ∈ s, (a m) ^ θ := by
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hθ0]
    | insert m₀ s hm₀ ih =>
      rw [Finset.sum_insert hm₀, Finset.sum_insert hm₀]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hθ0.le hθ1).trans (add_le_add le_rfl ih)
  exact le_of_tendsto_of_tendsto
    ((ENNReal.continuous_rpow_const.tendsto _).comp CompleteLattice.summable.hasSum)
    CompleteLattice.summable.hasSum (Eventually.of_forall hfin)

private lemma finset_lp_tsum_le {ι κ : Type*} (S : Finset κ) {s : ℝ} (hs : 1 ≤ s)
    (A : ι → κ → ℝ≥0∞) :
    (∑ k ∈ S, (∑' m : ι, A m k) ^ s) ^ (1 / s) ≤
      ∑' m : ι, (∑ k ∈ S, (A m k) ^ s) ^ (1 / s) := by
  classical
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hcont_sum : Continuous (fun f : κ → ℝ≥0∞ ↦ ∑ k ∈ S, (f k) ^ s) := by
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k₀ S' hk₀ ihS =>
      simp_rw [Finset.sum_insert hk₀]
      exact (ENNReal.continuous_rpow_const.comp (continuous_apply k₀)).add ihS
  have hcont : Continuous (fun f : κ → ℝ≥0∞ ↦ (∑ k ∈ S, (f k) ^ s) ^ (1 / s)) :=
    ENNReal.continuous_rpow_const.comp hcont_sum
  have hfin (T : Finset ι) :
      (∑ k ∈ S, (∑ m ∈ T, A m k) ^ s) ^ (1 / s) ≤
        ∑ m ∈ T, (∑ k ∈ S, (A m k) ^ s) ^ (1 / s) := by
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      simp_rw [Finset.sum_empty, ENNReal.zero_rpow_of_pos hs0]
      rw [Finset.sum_const_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hs0)]
    | insert m₀ T hm₀ ih =>
      simp_rw [Finset.sum_insert hm₀]
      exact (ENNReal.Lp_add_le S (fun k ↦ A m₀ k) (fun k ↦ ∑ m ∈ T, A m k) hs).trans
        (add_le_add le_rfl ih)
  have hsup_lhs : (∑ k ∈ S, (∑' m : ι, A m k) ^ s) ^ (1 / s) =
      ⨆ T : Finset ι, (∑ k ∈ S, (∑ m ∈ T, A m k) ^ s) ^ (1 / s) := by
    have hmono : Monotone (fun T : Finset ι ↦ fun k : κ ↦ ∑ m ∈ T, A m k) :=
      fun T₁ T₂ hT k ↦ Finset.sum_le_sum_of_subset hT
    have htend := tendsto_pi_nhds.mpr fun k ↦
      (CompleteLattice.summable (f := fun m ↦ A m k)).hasSum
    have hlim := Tendsto.comp (hcont.tendsto _) htend
    exact tendsto_nhds_unique hlim (tendsto_atTop_iSup fun T₁ T₂ hT ↦ by
      have h1 : ∀ k ∈ S, (∑ m ∈ T₁, A m k) ^ s ≤ (∑ m ∈ T₂, A m k) ^ s :=
        fun k _ ↦ ENNReal.rpow_le_rpow (hmono hT k) hs0.le
      exact ENNReal.rpow_le_rpow (Finset.sum_le_sum h1) (one_div_pos.mpr hs0).le)
  rw [hsup_lhs, tsum_eq_iSup_sum]
  exact iSup_mono hfin

private lemma faberSeqInnerENorm_rpow_theta_le {d : ℕ} {p : ℝ≥0∞} {θ : ℝ}
    (hp0 : p ≠ 0) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hθp : θ ≤ if p = ⊤ then 1 else p.toReal)
    (dF : (Fin d → ℤ) → (Fin d → ℕ) → ℝ)
    (dG : (Fin d → ℕ) → (Fin d → ℤ) → (Fin d → ℕ) → ℝ) (j : Fin d → ℤ)
    (hpt : ∀ k ∈ FaberSchauder.dyadicIndices j,
      ENNReal.ofReal |dF j k| ≤ ∑' m : Fin d → ℕ, ENNReal.ofReal |dG m j k|) :
    (FaberSchauder.faberSeqInnerENorm p dF j) ^ θ ≤
      ∑' m : Fin d → ℕ, (FaberSchauder.faberSeqInnerENorm p (dG m) j) ^ θ := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    set B : ℝ≥0∞ := ∑' m : Fin d → ℕ, (FaberSchauder.faberSeqInnerENorm ⊤ (dG m) j) ^ θ
    have hk_le : FaberSchauder.faberSeqInnerENorm ⊤ dF j ≤ B ^ (1 / θ) := by
      rw [FaberSchauder.faberSeqInnerENorm_def, ite_eq_left rfl]
      refine iSup₂_le fun k hk ↦ ?_
      have h1 : (ENNReal.ofReal |dF j k|) ^ θ ≤ B :=
        ((ENNReal.rpow_le_rpow (hpt k hk) hθ0.le).trans
          (rpow_tsum_le_tsum_rpow hθ0 hθ1 _)).trans
          (tsum_le_tsum fun m ↦ ENNReal.rpow_le_rpow
            (by rw [FaberSchauder.faberSeqInnerENorm_def, ite_eq_left rfl]
                exact le_iSup₂ (f := fun k' _ ↦ ENNReal.ofReal |dG m j k'|) k hk) hθ0.le)
      have hr := ENNReal.rpow_le_rpow h1 (one_div_pos.mpr hθ0).le
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne', ENNReal.rpow_one] at hr
    have hr := ENNReal.rpow_le_rpow hk_le hθ0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hθ0.ne', ENNReal.rpow_one] at hr
  · simp only [hp_top, ↓reduceIte] at hθp
    set pR : ℝ := p.toReal
    have hpR_pos : 0 < pR := ENNReal.toReal_pos hp0 hp_top
    set s : ℝ := pR / θ
    have hs1 : 1 ≤ s := (one_le_div hθ0).mpr hθp
    have hrw (lam : (Fin d → ℤ) → (Fin d → ℕ) → ℝ) :
        (FaberSchauder.faberSeqInnerENorm p lam j) ^ θ =
          (∑ k ∈ FaberSchauder.dyadicIndices j,
            ((ENNReal.ofReal |lam j k|) ^ θ) ^ s) ^ (1 / s) := by
      rw [FaberSchauder.faberSeqInnerENorm_def, ite_eq_right hp_top, ← ENNReal.rpow_mul,
        show 1 / pR * θ = 1 / s by dsimp only [s]; field_simp [hpR_pos.ne', hθ0.ne']]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← ENNReal.rpow_mul, show θ * s = pR from mul_div_cancel₀ pR hθ0.ne']
    simp_rw [hrw]
    refine (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k hk ↦ ENNReal.rpow_le_rpow
      ((ENNReal.rpow_le_rpow (hpt k hk) hθ0.le).trans (rpow_tsum_le_tsum_rpow hθ0 hθ1 _))
      (by positivity)) (by positivity)).trans
      (finset_lp_tsum_le (FaberSchauder.dyadicIndices j) hs1 _)

private lemma tsum_pi_prod_ennreal_nat :
    ∀ (d : ℕ) (a : Fin d → ℕ → ℝ≥0∞),
      (∑' x : Fin d → ℕ, ∏ i : Fin d, a i (x i)) = ∏ i : Fin d, ∑' y : ℕ, a i y
  | 0, _ => by simp [tsum_fintype]
  | d + 1, a => by
      let e : (ℕ × (Fin d → ℕ)) ≃ (Fin (d + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
      rw [← e.tsum_eq]
      have hbody (p : ℕ × (Fin d → ℕ)) :
          (∏ i : Fin (d + 1), a i (e p i)) = a 0 p.1 * ∏ i : Fin d, a i.succ (p.2 i) := by
        rw [Fin.prod_univ_succ]; rfl
      simp_rw [hbody, tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
        tsum_pi_prod_ennreal_nat d (fun i ↦ a i.succ), Fin.prod_univ_succ]

private lemma abs_faberCoeff_le_tsum_mixedDyadicBlock {d : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ : IsDyadicUnityDecomp φ) {r : ℝ} {p q : ℝ≥0∞} (hp : (1 / 2 : ℝ≥0∞) < p) (hq : 0 < q)
    (hr₁ : (if p = ⊤ then (0 : ℝ) else 1 / p.toReal) < r) {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Continuous f) (hfin : mixedBesovENorm φ r p q f ≠ ⊤) (j : Fin d → ℤ)
    (k : Fin d → ℕ) :
    ENNReal.ofReal |FaberSchauder.faberCoeff j k f| ≤
      ∑' m : Fin d → ℕ, ENNReal.ofReal |FaberSchauder.faberCoeff j k
        (fun x ↦ (mixedDyadicBlock φ m (fun z ↦ (f z : ℂ)) x).re)| := by
  obtain ⟨Cb, hCb, hBern⟩ := norm_trigPoly_le_eLpNorm_of_half_lt (d := d) hp
  set α : ℝ := if p = ⊤ then 0 else 1 / p.toReal
  set ρ : ℝ := (2 : ℝ) ^ (-(r - α))
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  have hρ1 : ρ < 1 := (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
    (by linarith : -(r - α) < 0)).trans_eq (Real.rpow_zero 2)
  have hgeom : Summable (fun m : Fin d → ℕ ↦ ∏ i : Fin d, ρ ^ (m i)) := by
    have h1 : ∑' n : ℕ, ENNReal.ofReal (ρ ^ n) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hρ0.le _)
        (summable_geometric_of_lt_one hρ0.le hρ1)]
      exact ENNReal.ofReal_ne_top
    set S₀ : ℝ≥0∞ := ∑' m : Fin d → ℕ, ENNReal.ofReal (∏ i : Fin d, ρ ^ (m i))
    have hS₀_top : S₀ ≠ ⊤ := by
      have hfac (m : Fin d → ℕ) : ENNReal.ofReal (∏ i : Fin d, ρ ^ (m i)) =
          ∏ i : Fin d, ENNReal.ofReal (ρ ^ (m i)) :=
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ pow_nonneg hρ0.le _
      dsimp only [S₀]; simp_rw [hfac]
      rw [tsum_pi_prod_ennreal_nat d (fun _ n ↦ ENNReal.ofReal (ρ ^ n)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact ENNReal.pow_ne_top h1
    refine summable_of_sum_le (c := S₀.toReal)
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρ0.le _) fun T ↦ ?_
    have hle : ENNReal.ofReal (∑ m ∈ T, ∏ i : Fin d, ρ ^ (m i)) ≤ S₀ := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρ0.le _]
      exact sum_le_tsum T
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hS₀_top).mpr hle |>.trans'
      (le_of_eq (ENNReal.toReal_ofReal
        (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρ0.le _)).symm)
  set B : ℝ := (mixedBesovENorm φ r p q f).toReal
  have hbound (m : Fin d → ℕ) (y : UnitAddTorus (Fin d)) :
      ‖mixedDyadicBlock φ m (fun z ↦ (f z : ℂ)) y‖ ≤
        Cb * B * ∏ i : Fin d, ρ ^ (m i) := by
    have hterm_le := mixedBesovBlockTerm_le_mixedBesovENorm φ r p hq f m
    have hterm_toReal : (2 : ℝ) ^ ((∑ i : Fin d, (m i : ℝ)) * r) *
        (eLpNorm (mixedDyadicBlock φ m (fun z ↦ (f z : ℂ))) p volume).toReal ≤ B := by
      have h := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin hterm_le) hfin).mpr hterm_le
      rwa [mixedBesovBlockTerm_def, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_two _)] at h
    have heLp_le : (eLpNorm (mixedDyadicBlock φ m (fun z ↦ (f z : ℂ))) p volume).toReal ≤
        (2 : ℝ) ^ (-((∑ i : Fin d, (m i : ℝ)) * r)) * B := by
      rw [Real.rpow_neg zero_le_two]
      exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos two_pos _)).mpr hterm_toReal
    have hprod_eq : ∏ i : Fin d, ρ ^ (m i) = (2 : ℝ) ^ ((∑ i : Fin d, (m i : ℝ)) * α) *
        (2 : ℝ) ^ (-((∑ i : Fin d, (m i : ℝ)) * r)) := by
      rw [← Real.rpow_add two_pos]
      simp_rw [show ∀ i : Fin d, ρ ^ (m i) = (2 : ℝ) ^ ((m i : ℝ) * -(r - α)) from fun i ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]]
      rw [← Real.rpow_sum_of_pos two_pos, ← Finset.sum_mul]; congr 1; ring
    have hb_raw := hBern m (fun n ↦ mFourierCoeff (fun z ↦ (f z : ℂ)) n *
      ∏ i : Fin d, (φ (m i) (n i : ℝ) : ℂ)) y
    have hg_eq : (fun u : UnitAddTorus (Fin d) ↦ ∑ n ∈ mixedFreqBox m,
        (mFourierCoeff (fun z ↦ (f z : ℂ)) n * ∏ i : Fin d, (φ (m i) (n i : ℝ) : ℂ)) *
          mFourier n u) = mixedDyadicBlock φ m (fun z ↦ (f z : ℂ)) :=
      (mixedDyadicBlock_def φ m (fun z ↦ (f z : ℂ))).symm
    have hb_norm : ‖mixedDyadicBlock φ m (fun z ↦ (f z : ℂ)) y‖ ≤
        Cb * (2 : ℝ) ^ ((∑ i : Fin d, (m i : ℝ)) * α) *
          (eLpNorm (mixedDyadicBlock φ m (fun z ↦ (f z : ℂ))) p volume).toReal := by
      rw [← congrFun hg_eq y, ← hg_eq]; exact hb_raw
    exact hb_norm.trans ((mul_le_mul_of_nonneg_left heLp_le (by positivity)).trans_eq
      (by rw [hprod_eq]; ring))
  have hsum_pt (x : UnitAddTorus (Fin d)) :
      HasSum (fun m : Fin d → ℕ ↦ (mixedDyadicBlock φ m (fun z ↦ (f z : ℂ)) x).re) (f x) :=
    Complex.reCLM.hasSum (hasSum_mixedDyadicBlock_of_summable_sup hφ
      (Complex.continuous_ofReal.comp hf) (hgeom.mul_left (Cb * B)) hbound x)
  have hhs_coeff : HasSum (fun m : Fin d → ℕ ↦ FaberSchauder.faberCoeff j k
      (fun x ↦ (mixedDyadicBlock φ m (fun z ↦ (f z : ℂ)) x).re))
      (FaberSchauder.faberCoeff j k f) := by
    have h1 := (hasSum_sum (s := FaberSchauder.stencilSet j) fun l _ ↦
      (hsum_pt (FaberSchauder.samplePoint j k l)).mul_left
        ((-2 : ℝ) ^ (Finset.univ.filter fun i : Fin d ↦ l i = 1).card)).mul_left
      ((-(1 / 2 : ℝ)) ^ (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i).card)
    rw [← FaberSchauder.faberCoeff_def] at h1
    exact h1.congr_fun fun m ↦ by
      rw [FaberSchauder.faberCoeff_def]
  exact le_of_tendsto_of_tendsto
    (((ENNReal.continuous_ofReal.comp continuous_abs).tendsto _).comp hhs_coeff)
    CompleteLattice.summable.hasSum (Eventually.of_forall fun s ↦
      (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ s)).trans_eq
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _))

private lemma tsum_geom_natAbs_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (u : ℕ) :
    ∑' m : ℕ, ENNReal.ofReal (ρ ^ Int.natAbs ((u : ℤ) - (m : ℤ))) ≤
      ENNReal.ofReal (2 * (1 - ρ)⁻¹) := by
  let g : ℕ → Bool × ℕ := fun m ↦ if m ≤ u then (false, u - m) else (true, m - u)
  have hg_inj : Function.Injective g := fun m₁ m₂ h ↦ by
    dsimp only [g] at h; split_ifs at h <;> simp_all <;> omega
  have hg_snd (m : ℕ) : (g m).2 = Int.natAbs ((u : ℤ) - (m : ℤ)) := by
    dsimp only [g]; split_ifs <;> omega
  have hgeom : ∑' k : ℕ, ENNReal.ofReal (ρ ^ k) = ENNReal.ofReal (1 - ρ)⁻¹ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hρ0 _)
      (summable_geometric_of_lt_one hρ0 hρ1), tsum_geometric_of_lt_one hρ0 hρ1]
  simp_rw [← hg_snd]
  refine (tsum_comp_le_tsum_of_injective hg_inj
    (fun p : Bool × ℕ ↦ ENNReal.ofReal (ρ ^ p.2))).trans_eq ?_
  rw [tsum_prod', tsum_bool, hgeom, ← two_mul, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two]

private lemma schur_lq_tsum_le {d : ℕ} {qR : ℝ} (hqR : 1 ≤ qR) {B : ℝ≥0∞}
    {M : (Fin d → ℕ) → (Fin d → ℕ) → ℝ≥0∞}
    (hrow : ∀ u : Fin d → ℕ, ∑' m : Fin d → ℕ, M u m ≤ B)
    (hcol : ∀ m : Fin d → ℕ, ∑' u : Fin d → ℕ, M u m ≤ B)
    (X : (Fin d → ℕ) → ℝ≥0∞) :
    (∑' u : Fin d → ℕ, (∑' m : Fin d → ℕ, M u m * X m) ^ qR) ^ (1 / qR) ≤
      B * (∑' m : Fin d → ℕ, (X m) ^ qR) ^ (1 / qR) := by
  classical
  have hqR_pos : 0 < qR := lt_of_lt_of_le zero_lt_one hqR
  rcases eq_or_lt_of_le hqR with hq1 | hq_gt1
  · rw [← hq1, div_one, ENNReal.rpow_one, ENNReal.rpow_one]
    simp_rw [ENNReal.rpow_one]
    rw [tsum_comm]
    calc ∑' m : Fin d → ℕ, ∑' u : Fin d → ℕ, M u m * X m
        = ∑' m : Fin d → ℕ, (∑' u : Fin d → ℕ, M u m) * X m := by
          simp_rw [ENNReal.tsum_mul_right]
      _ ≤ ∑' m : Fin d → ℕ, B * X m := tsum_le_tsum fun m ↦ by gcongr; exact hcol m
      _ = B * ∑' m : Fin d → ℕ, X m := ENNReal.tsum_mul_left
  · set q' := qR.conjExponent
    have hpq : qR.HolderConjugate q' := Real.HolderConjugate.conjExponent hq_gt1
    have hq'_pos : 0 < q' := hpq.symm.pos
    have hrow_rpow (u : Fin d → ℕ) :
        (∑' m : Fin d → ℕ, M u m * X m) ^ qR ≤
          B ^ (qR - 1) * ∑' m : Fin d → ℕ, M u m * (X m) ^ qR := by
      have hfin (T : Finset (Fin d → ℕ)) :
          (∑ m ∈ T, M u m * X m) ^ qR ≤
            B ^ (qR - 1) * ∑' m : Fin d → ℕ, M u m * (X m) ^ qR := by
        let f₁ : (Fin d → ℕ) → ℝ≥0∞ := fun m ↦ (M u m) ^ (1 / q')
        let f₂ : (Fin d → ℕ) → ℝ≥0∞ := fun m ↦ (M u m) ^ (1 / qR) * X m
        have hf_prod (m : Fin d → ℕ) : M u m * X m = f₁ m * f₂ m := by
          dsimp only [f₁, f₂]
          rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / q') (1 / qR)
            (by positivity) (by positivity), hpq.symm.one_div_add_one_div, div_one,
            ENNReal.rpow_one]
        have hhold := ENNReal.inner_le_Lp_mul_Lq T f₁ f₂ hpq.symm
        simp_rw [← hf_prod] at hhold
        have hf1_pow (m : Fin d → ℕ) : f₁ m ^ q' = M u m := by
          dsimp only [f₁]; rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'_pos.ne', ENNReal.rpow_one]
        have hf2_pow (m : Fin d → ℕ) : f₂ m ^ qR = M u m * (X m) ^ qR := by
          dsimp only [f₂]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hqR_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hqR_pos.ne', ENNReal.rpow_one]
        simp_rw [hf1_pow, hf2_pow] at hhold
        have hrpow := ENNReal.rpow_le_rpow hhold hqR_pos.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hqR_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hqR_pos.ne', ENNReal.rpow_one, show 1 / q' * qR = qR - 1 by
            have hmul := congrArg (· * qR) hpq.one_div_add_one_div
            rw [add_mul, one_div_mul_cancel hqR_pos.ne', div_one, one_mul] at hmul; linarith]
          at hrpow
        refine hrpow.trans ?_
        have h1 : (∑ m ∈ T, M u m) ^ (qR - 1) ≤ B ^ (qR - 1) :=
          ENNReal.rpow_le_rpow ((sum_le_tsum T).trans (hrow u)) (sub_nonneg.mpr hqR)
        have h2 : ∑ m ∈ T, M u m * (X m) ^ qR ≤ ∑' m : Fin d → ℕ, M u m * (X m) ^ qR :=
          sum_le_tsum T
        exact mul_le_mul' h1 h2
      have hsup_le : ∑' m : Fin d → ℕ, M u m * X m ≤
          (B ^ (qR - 1) * ∑' m : Fin d → ℕ, M u m * (X m) ^ qR) ^ (1 / qR) := by
        rw [tsum_eq_iSup_sum]
        refine iSup_le fun T ↦ ?_
        have hr := ENNReal.rpow_le_rpow (hfin T) (one_div_pos.mpr hqR_pos).le
        rwa [← ENNReal.rpow_mul, mul_one_div_cancel hqR_pos.ne', ENNReal.rpow_one] at hr
      have hr := ENNReal.rpow_le_rpow hsup_le hqR_pos.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hqR_pos.ne', ENNReal.rpow_one] at hr
    have hBq : B ^ (qR - 1) * B = B ^ qR := by
      have h := (ENNReal.rpow_add_of_nonneg (x := B) (qR - 1) 1 (sub_nonneg.mpr hqR)
        zero_le_one).symm
      rwa [sub_add_cancel, ENNReal.rpow_one] at h
    have hsum_le : ∑' u : Fin d → ℕ, (∑' m : Fin d → ℕ, M u m * X m) ^ qR ≤
        B ^ qR * ∑' m : Fin d → ℕ, (X m) ^ qR := by
      calc ∑' u : Fin d → ℕ, (∑' m : Fin d → ℕ, M u m * X m) ^ qR
          ≤ ∑' u : Fin d → ℕ, B ^ (qR - 1) * ∑' m : Fin d → ℕ, M u m * (X m) ^ qR :=
            tsum_le_tsum hrow_rpow
        _ = B ^ (qR - 1) * ∑' m : Fin d → ℕ, (∑' u : Fin d → ℕ, M u m) * (X m) ^ qR := by
            rw [ENNReal.tsum_mul_left, tsum_comm]
            congr 1; exact tsum_congr fun m ↦ ENNReal.tsum_mul_right
        _ ≤ B ^ (qR - 1) * ∑' m : Fin d → ℕ, B * (X m) ^ qR := by
            gcongr with m; exact hcol m
        _ = B ^ qR * ∑' m : Fin d → ℕ, (X m) ^ qR := by
            rw [ENNReal.tsum_mul_left, ← mul_assoc, hBq]
    exact (ENNReal.rpow_le_rpow hsum_le (by positivity)).trans_eq <| by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hqR_pos.ne', ENNReal.rpow_one]

/-- **Full-range Faber–Schauder Besov embedding** (`\label{thm:an-fs-faber-characterization}`):
for every smooth dyadic decomposition of unity `φ`,
`1 / 2 < p ≤ ⊤`, `0 < q ≤ ⊤`, and `(if p = ⊤ then 0 else 1 / p.toReal) < r < 2`, there exists
`C > 0` such that every continuous `f : UnitAddTorus (Fin d) → ℝ` satisfies
`faberSeqENorm d r p q (fun j k ↦ faberCoeff j k f) ≤ ENNReal.ofReal C * mixedBesovENorm φ r p q f`.
-/
theorem faberSeqENorm_faberCoeff_le_mixedBesovENorm {d : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ : IsDyadicUnityDecomp φ) {r : ℝ} {p q : ℝ≥0∞}
    (hp : (1 / 2 : ℝ≥0∞) < p) (hq : 0 < q)
    (hr₁ : (if p = ⊤ then (0 : ℝ) else 1 / p.toReal) < r) (hr₂ : r < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : UnitAddTorus (Fin d) → ℝ, Continuous f →
      FaberSchauder.faberSeqENorm d r p q (fun j k ↦ FaberSchauder.faberCoeff j k f) ≤
        ENNReal.ofReal C * mixedBesovENorm φ r p q f := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_trans (by norm_num) hp)
  set α : ℝ := if p = ⊤ then 0 else 1 / p.toReal
  set θ : ℝ := min 1 (min (if p = ⊤ then 1 else p.toReal) (if q = ⊤ then 1 else q.toReal))
  have hθ0 : 0 < θ := lt_min one_pos (lt_min
    (by split_ifs with h <;> [exact one_pos; exact ENNReal.toReal_pos hp0 h])
    (by split_ifs with h <;> [exact one_pos; exact ENNReal.toReal_pos hq.ne' h]))
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθp : θ ≤ if p = ⊤ then 1 else p.toReal := (min_le_right _ _).trans (min_le_left _ _)
  have hθq : θ ≤ if q = ⊤ then 1 else q.toReal := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C₁, hC₁, hblock⟩ := exists_faberSeqWeight_mul_inner_mixedDyadicBlock_le (d := d) φ r hp
  set δ : ℝ := min ((r - α) * θ) ((2 - r) * θ)
  have hδ_pos : 0 < δ := lt_min (mul_pos (sub_pos.mpr hr₁) hθ0) (mul_pos (sub_pos.mpr hr₂) hθ0)
  set ρ : ℝ := (2 : ℝ) ^ (-δ)
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  have hρ1 : ρ < 1 := (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
    (neg_lt_zero.mpr hδ_pos)).trans_eq (Real.rpow_zero 2)
  set A₁ : ℝ := (2 : ℝ) ^ ((r - α) * θ) * (2 * (1 - ρ)⁻¹)
  have hA₁_pos : 0 < A₁ := mul_pos (by positivity) (mul_pos two_pos (inv_pos.mpr (by linarith)))
  set Bθ : ℝ := C₁ ^ θ * A₁ ^ d
  have hBθ_pos : 0 < Bθ := by positivity
  set C : ℝ := Bθ ^ (1 / θ)
  refine ⟨C, by positivity, fun f hf ↦ ?_⟩
  by_cases htop : mixedBesovENorm φ r p q f = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  let eIdx : (Fin d → ℕ) ≃ {j : Fin d → ℤ // ∀ i, -1 ≤ j i} :=
    { toFun := fun u ↦ ⟨fun i ↦ (u i : ℤ) - 1, fun i ↦ by
        dsimp only; linarith [Int.natCast_nonneg (u i)]⟩
      invFun := fun j i ↦ (j.1 i + 1).toNat
      left_inv := fun u ↦ funext fun i ↦ by dsimp only; omega
      right_inv := fun j ↦ Subtype.ext (funext fun i ↦ by have := j.2 i; dsimp only; omega) }
  let M (u m : Fin d → ℕ) : ℝ≥0∞ :=
    (ENNReal.ofReal (C₁ * ∏ i : Fin d, faberKernel1D r α ((eIdx u).1 i) (m i))) ^ θ
  have hM_fac (u m : Fin d → ℕ) : M u m = ENNReal.ofReal (C₁ ^ θ) *
      ∏ i : Fin d, ENNReal.ofReal ((faberKernel1D r α ((u i : ℤ) - 1) (m i)) ^ θ) := by
    have he_val (i : Fin d) : (eIdx u).1 i = (u i : ℤ) - 1 := rfl
    dsimp only [M]; simp_rw [he_val]
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₁.le
        (Finset.prod_nonneg fun _ _ ↦ (faberKernel1D_pos _ _ _ _).le)) hθ0.le,
      Real.mul_rpow hC₁.le (Finset.prod_nonneg fun _ _ ↦ (faberKernel1D_pos _ _ _ _).le),
      ENNReal.ofReal_mul (by positivity),
      prod_rpow_nonneg Finset.univ _ (fun _ _ ↦ (faberKernel1D_pos _ _ _ _).le),
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦
        Real.rpow_nonneg (faberKernel1D_pos _ _ _ _).le _]
  have h1D_row (u : ℕ) :
      ∑' m : ℕ, ENNReal.ofReal ((faberKernel1D r α ((u : ℤ) - 1) m) ^ θ) ≤ ENNReal.ofReal A₁ := by
    refine (tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal
      (faberKernel1D_rpow_le hr₁ hr₂ hθ0 u m)).trans ?_
    simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
    rw [ENNReal.tsum_mul_left]
    exact (mul_le_mul' le_rfl (tsum_geom_natAbs_le hρ0.le hρ1 u)).trans_eq
      (by rw [← ENNReal.ofReal_mul (by positivity)])
  have h1D_col (m : ℕ) :
      ∑' u : ℕ, ENNReal.ofReal ((faberKernel1D r α ((u : ℤ) - 1) m) ^ θ) ≤ ENNReal.ofReal A₁ := by
    refine (tsum_le_tsum fun u ↦ ENNReal.ofReal_le_ofReal
      (faberKernel1D_rpow_le hr₁ hr₂ hθ0 u m)).trans ?_
    simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
      show ∀ u : ℕ, Int.natAbs ((u : ℤ) - (m : ℤ)) = Int.natAbs ((m : ℤ) - (u : ℤ)) from
        fun u ↦ by rw [← Int.natAbs_neg, neg_sub]]
    rw [ENNReal.tsum_mul_left]
    exact (mul_le_mul' le_rfl (tsum_geom_natAbs_le hρ0.le hρ1 m)).trans_eq
      (by rw [← ENNReal.ofReal_mul (by positivity)])
  have hrow (u : Fin d → ℕ) : ∑' m : Fin d → ℕ, M u m ≤ ENNReal.ofReal Bθ := by
    simp_rw [hM_fac u]
    rw [ENNReal.tsum_mul_left, tsum_pi_prod_ennreal_nat d
      (fun i y ↦ ENNReal.ofReal ((faberKernel1D r α ((u i : ℤ) - 1) y) ^ θ))]
    exact (mul_le_mul' le_rfl
      (Finset.prod_le_prod₀ (g := fun _ ↦ ENNReal.ofReal A₁) (fun _ _ ↦ bot_le)
        fun i _ ↦ h1D_row (u i))).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow hA₁_pos.le, ← ENNReal.ofReal_mul (by positivity)])
  have hcol (m : Fin d → ℕ) : ∑' u : Fin d → ℕ, M u m ≤ ENNReal.ofReal Bθ := by
    simp_rw [fun u ↦ hM_fac u m]
    rw [ENNReal.tsum_mul_left, tsum_pi_prod_ennreal_nat d
      (fun i y ↦ ENNReal.ofReal ((faberKernel1D r α ((y : ℤ) - 1) (m i)) ^ θ))]
    exact (mul_le_mul' le_rfl
      (Finset.prod_le_prod₀ (g := fun _ ↦ ENNReal.ofReal A₁) (fun _ _ ↦ bot_le)
        fun i _ ↦ h1D_col (m i))).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow hA₁_pos.le, ← ENNReal.ofReal_mul (by positivity)])
  let Y (u : Fin d → ℕ) : ℝ≥0∞ :=
    (FaberSchauder.faberSeqWeight d r p (eIdx u).1 *
      FaberSchauder.faberSeqInnerENorm p (fun j' k ↦ FaberSchauder.faberCoeff j' k f)
        (eIdx u).1) ^ θ
  let X (m : Fin d → ℕ) : ℝ≥0∞ := (mixedBesovBlockTerm φ r p f m) ^ θ
  have hY_le (u : Fin d → ℕ) : Y u ≤ ∑' m : Fin d → ℕ, M u m * X m := by
    dsimp only [Y]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le]
    have hinner_θ := faberSeqInnerENorm_rpow_theta_le hp0 hθ0 hθ1 hθp
      (fun j' k ↦ FaberSchauder.faberCoeff j' k f)
      (fun m j' k ↦ FaberSchauder.faberCoeff j' k
        (fun x ↦ (mixedDyadicBlock φ m (fun z ↦ (f z : ℂ)) x).re)) (eIdx u).1
      fun k _ ↦ abs_faberCoeff_le_tsum_mixedDyadicBlock hφ hp hq hr₁ hf htop (eIdx u).1 k
    refine (mul_le_mul' le_rfl hinner_θ).trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun m ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hθ0.le]
    exact (ENNReal.rpow_le_rpow (hblock f (eIdx u) m) hθ0.le).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ hθ0.le)
  have hC_enn : (ENNReal.ofReal Bθ) ^ (1 / θ) = ENNReal.ofReal C :=
    ENNReal.ofReal_rpow_of_nonneg hBθ_pos.le (one_div_pos.mpr hθ0).le
  rw [FaberSchauder.faberSeqENorm_def]
  by_cases hq_top : q = ⊤
  · subst hq_top; simp only [↓reduceIte]
    refine iSup_le fun j ↦ ?_
    let u : Fin d → ℕ := eIdx.symm j
    have heu : eIdx u = j := eIdx.apply_symm_apply j
    have hj_theta : (FaberSchauder.faberSeqWeight d r p j.1 *
        FaberSchauder.faberSeqInnerENorm p (fun j' k ↦ FaberSchauder.faberCoeff j' k f) j.1) ^ θ ≤
        ENNReal.ofReal Bθ * (mixedBesovENorm φ r p ⊤ f) ^ θ := by
      rw [← heu]
      refine (hY_le u).trans ?_
      calc ∑' m : Fin d → ℕ, M u m * X m
          ≤ ∑' m : Fin d → ℕ, M u m * (mixedBesovENorm φ r p ⊤ f) ^ θ :=
            tsum_le_tsum fun m ↦ mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
              (mixedBesovBlockTerm_le_mixedBesovENorm φ r p hq f m) hθ0.le)
        _ = (∑' m : Fin d → ℕ, M u m) * (mixedBesovENorm φ r p ⊤ f) ^ θ := ENNReal.tsum_mul_right
        _ ≤ ENNReal.ofReal Bθ * (mixedBesovENorm φ r p ⊤ f) ^ θ :=
            mul_le_mul' (hrow u) le_rfl
    have hrpow := ENNReal.rpow_le_rpow hj_theta (one_div_pos.mpr hθ0).le
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hθ0).le, hC_enn,
      ← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne', ENNReal.rpow_one] at hrpow
  · simp only [hq_top, ↓reduceIte] at hθq ⊢
    set qR : ℝ := q.toReal
    have hqR_pos : 0 < qR := ENNReal.toReal_pos hq.ne' hq_top
    set s : ℝ := qR / θ
    have hs1 : 1 ≤ s := (one_le_div hθ0).mpr hθq
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have hschur := ((ENNReal.rpow_le_rpow (tsum_le_tsum fun u ↦ ENNReal.rpow_le_rpow (hY_le u)
      hs_pos.le) (one_div_pos.mpr hs_pos).le).trans (schur_lq_tsum_le hs1 hrow hcol X))
    have hrpow := ENNReal.rpow_le_rpow hschur (one_div_pos.mpr hθ0).le
    have hexp1 : 1 / s * (1 / θ) = 1 / qR := by
      dsimp only [s]; field_simp [hqR_pos.ne', hθ0.ne']
    have hexp2 : θ * s = qR := mul_div_cancel₀ qR hθ0.ne'
    have hLHS : ((∑' u : Fin d → ℕ, (Y u) ^ s) ^ (1 / s)) ^ (1 / θ) =
        (∑' j : {j : Fin d → ℤ // ∀ i, -1 ≤ j i},
          (FaberSchauder.faberSeqWeight d r p j.1 *
            FaberSchauder.faberSeqInnerENorm p (fun j' k ↦ FaberSchauder.faberCoeff j' k f)
              j.1) ^ qR) ^ (1 / qR) := by
      rw [← ENNReal.rpow_mul, hexp1, ← eIdx.tsum_eq]
      congr 1; refine tsum_congr fun u ↦ ?_
      dsimp only [Y]; rw [← ENNReal.rpow_mul, hexp2]
    have hRHS : (ENNReal.ofReal Bθ * (∑' m : Fin d → ℕ, (X m) ^ s) ^ (1 / s)) ^ (1 / θ) =
        ENNReal.ofReal C * mixedBesovENorm φ r p q f := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hθ0).le, hC_enn, ← ENNReal.rpow_mul,
        hexp1, mixedBesovENorm_of_ne_top φ r p hq_top]
      congr 2; refine tsum_congr fun m ↦ ?_
      dsimp only [X]; rw [← ENNReal.rpow_mul, hexp2]
    rwa [hLHS, hRHS] at hrpow

/-- Finiteness of the $s^r_{p,q} b$ Faber–Schauder sequence norm for continuous functions in
`MemMixedBesov φ r p q` across the full range `1 / 2 < p ≤ ⊤`, `0 < q ≤ ⊤`, `1 / p < r < 2`. -/
theorem faberSeqENorm_faberCoeff_ne_top_of_memMixedBesov {d : ℕ} {φ : ℕ → ℝ → ℝ}
    (hφ : IsDyadicUnityDecomp φ) {r : ℝ} {p q : ℝ≥0∞}
    (hp : (1 / 2 : ℝ≥0∞) < p) (hq : 0 < q)
    (hr₁ : (if p = ⊤ then (0 : ℝ) else 1 / p.toReal) < r) (hr₂ : r < 2)
    {f : UnitAddTorus (Fin d) → ℝ} (hf_cont : Continuous f) (hf : MemMixedBesov φ r p q f) :
    FaberSchauder.faberSeqENorm d r p q (fun j k ↦ FaberSchauder.faberCoeff j k f) ≠ ⊤ := by
  obtain ⟨C, _, hle⟩ := faberSeqENorm_faberCoeff_le_mixedBesovENorm hφ hp hq hr₁ hr₂
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((memMixedBesov_iff φ r p q f).mp hf).2)
    (hle f hf_cont)

end FullRangeBesov

/-! ### 3. Nonconstant Trigonometric Faber–Schauder Witness -/

/-- Periodic cosine along the first coordinate on `UnitAddTorus (Fin d)`
(`(fourier 1 (x ⟨0, hd⟩)).re` when `0 < d`, and constant `1` when `d = 0`). -/
def firstCoordCosine {d : ℕ} (x : UnitAddTorus (Fin d)) : ℝ :=
  if hd : 0 < d then (fourier 1 (x ⟨0, hd⟩)).re else 1

/-- Definitional unfolding of `PaperLib.UnitAddTorus.firstCoordCosine`. -/
theorem firstCoordCosine_def {d : ℕ} (x : UnitAddTorus (Fin d)) :
    firstCoordCosine x = if hd : 0 < d then (fourier 1 (x ⟨0, hd⟩)).re else 1 := by rfl

@[simp]
theorem firstCoordCosine_zero {d : ℕ} : firstCoordCosine (0 : UnitAddTorus (Fin d)) = 1 := by
  rw [firstCoordCosine_def]; split_ifs <;> simp

/-- For `1 ≤ d`, `firstCoordCosine` is genuinely nonconstant on `UnitAddTorus (Fin d)`. -/
theorem exists_ne_firstCoordCosine {d : ℕ} (hd : 1 ≤ d) :
    ∃ x y : UnitAddTorus (Fin d), firstCoordCosine x ≠ firstCoordCosine y := by
  refine ⟨0, fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle), fun h ↦ ?_⟩
  rw [firstCoordCosine_zero, firstCoordCosine_def, dite_eq_left (by omega), fourier_coe_apply,
    show 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) / (1 : ℝ) =
      ↑Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I] at h
  norm_num at h

/-- Continuity of `firstCoordCosine`. -/
@[fun_prop]
theorem continuous_firstCoordCosine {d : ℕ} :
    Continuous (firstCoordCosine : UnitAddTorus (Fin d) → ℝ) := by
  by_cases hd : 0 < d
  · have h : (firstCoordCosine : UnitAddTorus (Fin d) → ℝ) =
        fun x ↦ (fourier 1 (x ⟨0, hd⟩)).re :=
      funext fun x ↦ by simp [firstCoordCosine_def, hd]
    rw [h]; fun_prop
  · have h : (firstCoordCosine : UnitAddTorus (Fin d) → ℝ) = fun _ ↦ 1 :=
      funext fun x ↦ by simp [firstCoordCosine_def, hd]
    rw [h]; exact continuous_const

private lemma firstCoordCosine_mem_smoothFunctions {d : ℕ} :
    (fun x : UnitAddTorus (Fin d) ↦ (firstCoordCosine x : ℂ)) ∈
      TauCeti.UnitAddTorus.smoothFunctions (Fin d) := by
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
  by_cases hd : 0 < d
  · have hfun : (fun x : Fin d → ℝ ↦ (firstCoordCosine (fun i ↦ (x i : UnitAddCircle)) : ℂ)) =
        fun x ↦ Complex.ofRealCLM (Complex.reCLM (Complex.exp
          ((2 * ↑Real.pi * Complex.I) * Complex.ofRealCLM (x ⟨0, hd⟩)))) := funext fun x ↦ by
      simp only [firstCoordCosine_def, hd, ↓reduceDIte, fourier_coe_apply,
        Complex.ofRealCLM_apply, Complex.reCLM_apply]
      congr 2; apply congrArg Complex.exp; push_cast; ring
    rw [hfun]; exact Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp (ContDiff.cexp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) ⟨0, hd⟩)))))
  · simp [firstCoordCosine_def, hd, contDiff_const]

/-- Strictly positive $s^r_{p,q} b$ Faber–Schauder sequence norm of `firstCoordCosine`
(`\label{prop:an-fs-faber-witness}`). -/
theorem faberSeqENorm_faberCoeff_firstCoordCosine_pos {d : ℕ} (r : ℝ) {p q : ℝ≥0∞}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    0 < FaberSchauder.faberSeqENorm d r p q
      (fun j k ↦ FaberSchauder.faberCoeff j k firstCoordCosine) := by
  let j₀ : Fin d → ℤ := fun _ ↦ -1
  have hj₀ : ∀ i : Fin d, -1 ≤ j₀ i := fun _ ↦ le_rfl
  have hst : FaberSchauder.stencilSet j₀ = {0} := by
    ext l; simp only [FaberSchauder.mem_stencilSet, j₀,
      FaberSchauder.stencilSet1D_of_neg (by decide : (-1 : ℤ) < 0), Finset.mem_singleton]
    exact ⟨fun hl ↦ funext hl, fun hl i ↦ by rw [hl]; rfl⟩
  have hdy : FaberSchauder.dyadicIndices j₀ = {0} := by
    ext k; simp only [FaberSchauder.mem_dyadicIndices, j₀, FaberSchauder.dyadicCard_neg_one,
      Nat.lt_one_iff, Finset.mem_singleton]
    exact ⟨fun hk ↦ funext hk, fun hk i ↦ by rw [hk]; rfl⟩
  have hcoeff_eq : ∀ k ∈ FaberSchauder.dyadicIndices j₀,
      FaberSchauder.faberCoeff j₀ k firstCoordCosine =
        FaberSchauder.faberCoeff j₀ k (fun _ ↦ 1) := by
    intro k hk; rw [hdy, Finset.mem_singleton] at hk; subst hk
    have hsp : FaberSchauder.samplePoint j₀ 0 0 = 0 := by
      ext i; simp [FaberSchauder.samplePoint_def]
    rw [FaberSchauder.faberCoeff_def, FaberSchauder.faberCoeff_def, hst, Finset.sum_singleton,
      Finset.sum_singleton, hsp, firstCoordCosine_zero]
  have hinner_eq : FaberSchauder.faberSeqInnerENorm p
      (fun j k ↦ FaberSchauder.faberCoeff j k firstCoordCosine) j₀ =
      FaberSchauder.faberSeqInnerENorm p
        (fun j k ↦ FaberSchauder.faberCoeff j k (fun _ ↦ 1)) j₀ := by
    rw [FaberSchauder.faberSeqInnerENorm_def, FaberSchauder.faberSeqInnerENorm_def]
    split_ifs
    · exact iSup_congr fun k ↦ iSup_congr fun hk ↦ by rw [hcoeff_eq k hk]
    · congr 1; exact Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff_eq k hk]
  have hconst_le : FaberSchauder.faberSeqENorm d r p q
      (fun j k ↦ FaberSchauder.faberCoeff j k (fun _ ↦ 1)) ≤
      FaberSchauder.faberSeqENorm d r p q
        (fun j k ↦ FaberSchauder.faberCoeff j k firstCoordCosine) := by
    have hsupp : ∀ j : {j : Fin d → ℤ // ∀ i, -1 ≤ j i}, j ≠ ⟨j₀, hj₀⟩ →
        ∀ k ∈ FaberSchauder.dyadicIndices j.1,
          FaberSchauder.faberCoeff j.1 k (fun _ ↦ 1) = 0 := by
      intro j hj k _
      have hnot : ¬ ∀ i : Fin d, j.1 i < 0 := fun hall ↦ hj (Subtype.ext (funext fun i ↦ by
        have := j.2 i; have := hall i; dsimp [j₀]; omega))
      rw [FaberSchauder.faberCoeff_const]; simp [hnot]
    by_cases hq_top : q = ⊤
    · subst hq_top
      rw [FaberSchauder.faberSeqENorm_def, ite_eq_left rfl]
      refine iSup_le fun j ↦ ?_
      by_cases hj : j = ⟨j₀, hj₀⟩
      · subst hj; rw [← hinner_eq]
        exact FaberSchauder.faberSeqInnerENorm_le_of_faberSeqENorm hq _ hj₀
      · rw [FaberSchauder.faberSeqInnerENorm_eq_zero_of_forall hp (hsupp j hj), mul_zero]
        exact bot_le
    · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq hq_top
      rw [FaberSchauder.faberSeqENorm_eq_sum_of_support hp hq hq_top _ {⟨j₀, hj₀⟩}
          (fun j hj ↦ hsupp j (by simpa using hj)),
        Finset.sum_singleton, ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne',
        ENNReal.rpow_one, ← hinner_eq]
      exact FaberSchauder.faberSeqInnerENorm_le_of_faberSeqENorm hq _ hj₀
  have hpos_const : 0 < FaberSchauder.faberSeqENorm d r p q
      (fun j k ↦ FaberSchauder.faberCoeff j k (fun _ ↦ 1)) := by
    rw [FaberSchauder.faberSeqENorm_faberCoeff_const_one d r hp hq]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  exact hpos_const.trans_le hconst_le

/-- Finiteness of the $s^r_{p,q} b$ Faber–Schauder sequence norm of `firstCoordCosine` across
the full parameter range `1 / 2 < p ≤ ⊤`, `0 < q ≤ ⊤`, `1 / p < r < 2`
(`\label{prop:an-fs-faber-witness}`). -/
theorem faberSeqENorm_faberCoeff_firstCoordCosine_ne_top {d : ℕ} {r : ℝ} {p q : ℝ≥0∞}
    (hp : (1 / 2 : ℝ≥0∞) < p) (hq : 0 < q)
    (hr₁ : (if p = ⊤ then (0 : ℝ) else 1 / p.toReal) < r) (hr₂ : r < 2) :
    FaberSchauder.faberSeqENorm d r p q
      (fun j k ↦ FaberSchauder.faberCoeff j k firstCoordCosine) ≠ ⊤ :=
  faberSeqENorm_faberCoeff_ne_top_of_memMixedBesov isDyadicUnityDecomp_canonical hp hq hr₁ hr₂
    continuous_firstCoordCosine
    (memMixedBesov_of_smooth isDyadicUnityDecomp_canonical r p hq
      firstCoordCosine_mem_smoothFunctions)

end PaperLib.UnitAddTorus
