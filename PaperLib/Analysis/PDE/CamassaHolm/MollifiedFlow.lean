module

public import PaperLib.Analysis.PDE.CamassaHolm.BesselBridge

import PaperLib.Analysis.Sobolev.BesselPotential.FourierEstimates
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Mollified Generalized Camassa–Holm Flow and Uniform Energy Bootstrap

Ball bounds, local Lipschitz regularity, real-valuedness preservation, uniform-in-`ε` `H^s`
energy derivative estimates, and uniform-in-`ε` local-in-time existence for the mollified
generalized Camassa–Holm ordinary differential equation on `H^{s}(ℝ, ℂ)` (`3 / 2 < s`, `1 ≤ n`),
proved under standard Lean axioms only.

## Main results
* `PaperLib.CamassaHolm.exists_norm_chNonlocal_le`: uniform ball bound on `chNonlocal` in
  `H^{s}(ℝ, ℂ)`.
* `PaperLib.CamassaHolm.exists_norm_chRhsSub1_le`: `ε`- and `dir`-uniform ball bound on `chRhsSub1`
  in `H^{s - 1}(ℝ, ℂ)`.
* `PaperLib.CamassaHolm.exists_lipschitzOn_chMollRhs`: ball bound and local Lipschitz regularity of
  the mollified vector field `chMollRhs` on `H^{s}(ℝ, ℂ)`.
* `PaperLib.CamassaHolm.besselConj_eq_of_mollified_ode`: preservation of conjugation invariance
  (real-valuedness) along solutions of the mollified ODE.
* `PaperLib.CamassaHolm.exists_ch_mollified_hs_energy_deriv_le`: `ε`-uniform `H^s` energy
  derivative bound via the high-order Bessel commutator and real-valued scalar integration by parts.
* `PaperLib.CamassaHolm.exists_ch_mollified_solution`: uniform-in-`ε` local-in-time existence and
  `H^s` energy bootstrap for the mollified Camassa–Holm ODE on `[0, T_unif]`.

## References

* S. Hakkaev and K. Kirchev, *Commun. Partial Differential Equations* 30 (2005), 761–781.
* S. Lai and Y. Wu, *J. Differential Equations* 248 (2010), 2038–2063.
-/

public section
noncomputable section

open BesselPotentialSpace CamassaHolm Filter MeasureTheory Metric PaperLib.Analysis.Sobolev Set
  TauCeti
open scoped BesselPotentialSpace NNReal Real Topology

namespace PaperLib.CamassaHolm

/-! ### 1. Private Real-Inner-Product and Conjugation Calculus Helpers -/

private def besselConjCLM (r : ℝ) (hr : 0 ≤ r) : H^{r}(ℝ, ℂ) →L[ℝ] H^{r}(ℝ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := TauCeti.besselConj hr
      map_add' := besselConj_add hr
      map_smul' c u := by
        simp only [RingHom.id_apply]
        rw [← Complex.coe_smul c u, ← Complex.coe_smul c (TauCeti.besselConj hr u)]
        exact besselConj_real_smul hr c u }
    1 fun u ↦ by
      change ‖TauCeti.besselConj hr u‖ ≤ 1 * ‖u‖
      rw [one_mul]
      exact (TauCeti.norm_besselConj hr u).le

private lemma besselConjCLM_apply (r : ℝ) (hr : 0 ≤ r) (u : H^{r}(ℝ, ℂ)) :
    besselConjCLM r hr u = TauCeti.besselConj hr u := rfl

private def realInnerLp :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun x :=
        { toFun y := (inner ℂ x y).re
          map_add' y₁ y₂ := by simp only [inner_add_right, Complex.add_re]
          map_smul' c y := by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [← algebraMap_smul ℂ c y, Complex.coe_algebraMap, inner_smul_right, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }
      map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp only [inner_add_left, Complex.add_re]; rfl
      map_smul' c x := LinearMap.ext fun y ↦ by
        simp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]
        change (inner ℂ (c • x) y).re = c * (inner ℂ x y).re
        rw [← algebraMap_smul ℂ c x, Complex.coe_algebraMap, inner_smul_left, Complex.conj_ofReal,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }
    1 fun x y ↦ by
      change |(inner ℂ x y).re| ≤ 1 * ‖x‖ * ‖y‖
      rw [one_mul]
      exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm x y)

private lemma realInnerLp_apply (x y : Lp ℂ 2 (volume : Measure ℝ)) :
    realInnerLp x y = (inner ℂ x y).re := rfl

private lemma realInnerLp_symm (x y : Lp ℂ 2 (volume : Measure ℝ)) :
    realInnerLp x y = realInnerLp y x := by
  simp only [realInnerLp_apply]
  rw [← inner_conj_symm (𝕜 := ℂ) x y, Complex.conj_re]

private lemma realInnerLp_self (x : Lp ℂ 2 (volume : Measure ℝ)) :
    realInnerLp x x = ‖x‖ ^ 2 := by
  simpa only [realInnerLp_apply, Complex.coe_algebraMap, ← Complex.ofReal_pow,
    Complex.ofReal_re] using congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x)

private lemma hasDerivWithinAt_norm_sq_bessel {s : ℝ} {s_t : Set ℝ} {t : ℝ}
    {u : ℝ → H^{s}(ℝ, ℂ)} {u' : H^{s}(ℝ, ℂ)} (hu : HasDerivWithinAt u u' s_t t) :
    HasDerivWithinAt (fun τ ↦ ‖u τ‖ ^ 2) (2 * (inner ℂ (u t).toLp u'.toLp).re) s_t t := by
  let L : H^{s}(ℝ, ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    (BesselPotentialSpace.toLpₗᵢ ℝ ℂ s 2).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hL_apply (v : H^{s}(ℝ, ℂ)) : L v = v.toLp := BesselPotentialSpace.toLpₗᵢ_apply v
  have hL : HasDerivWithinAt (fun τ ↦ L (u τ)) (L u') s_t t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t hu
  have hB : HasDerivWithinAt (fun τ ↦ realInnerLp (L (u τ))) (realInnerLp (L u')) s_t t :=
    realInnerLp.hasFDerivAt.comp_hasDerivWithinAt t hL
  have hprod := hB.clm_apply hL
  have hfun : (fun τ ↦ realInnerLp (L (u τ)) (L (u τ))) = fun τ ↦ ‖u τ‖ ^ 2 := funext fun τ ↦ by
    rw [realInnerLp_self, hL_apply, BesselPotentialSpace.norm_toLp_eq]
  have hder : realInnerLp (L u') (L (u t)) + realInnerLp (L (u t)) (L u') =
      2 * (inner ℂ (u t).toLp u'.toLp).re := by
    rw [realInnerLp_symm (L u') (L (u t)), hL_apply, hL_apply, realInnerLp_apply]; ring
  rw [hfun, hder] at hprod
  exact hprod

private lemma antitoneOn_Icc_of_hasDerivWithinAt_nonpos {a b : ℝ} {g : ℝ → ℝ}
    {g' : ℝ → ℝ} (hg : ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (g' t) (Set.Icc a b) t)
    (hnonpos : ∀ t ∈ Set.Ioo a b, g' t ≤ 0) :
    AntitoneOn g (Set.Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht ↦ (hg t ht).continuousWithinAt) ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact ((hg t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [((hg t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
    exact hnonpos t ht

/-! ### 2. Ball Bounds and Local Lipschitz Regularity -/

private lemma exists_norm_and_lip_chSource {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ (M L : ℝ), 0 ≤ M ∧ 0 ≤ L ∧
      (∀ u : H^{s}(ℝ, ℂ), ‖u‖ ≤ R → ‖chSource n hn hs u‖ ≤ M) ∧
      (∀ u v : H^{s}(ℝ, ℂ), ‖u‖ ≤ R → ‖v‖ ≤ R →
        ‖chSource n hn hs u - chSource n hn hs v‖ ≤ L * ‖u - v‖) := by
  set hs1 := FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1)
  set I : H^{s}(ℝ, ℂ) →L[ℂ] H^{s - 1}(ℝ, ℂ) :=
    BesselPotentialSpace.inclusion (sub_le_self s zero_le_one)
  set D := besselLineDerivCLM (E := ℝ) (F := ℂ) s (1 : ℝ)
  set Bm := TauCeti.besselMul (E := ℝ) hs1
  set cI := ‖I‖
  set cD := ‖D‖
  set cB := ‖Bm‖
  have hcI : 0 ≤ cI := norm_nonneg I
  have hcD : 0 ≤ cD := norm_nonneg D
  have hcB : 0 ≤ cB := norm_nonneg Bm
  obtain ⟨Cp2, hCp2_nn, hCp2⟩ :=
    exists_norm_chPow_le (n + 1) (by omega) (by linarith : 1 / 2 < s - 1)
  obtain ⟨Lp2, hLp2_nn, hLp2⟩ :=
    exists_norm_chPow_sub_le (n + 1) (by omega) (by linarith : 1 / 2 < s - 1)
  set α₂ : ℝ := (n : ℝ) * ((n : ℝ) + 3) / (2 * ((n : ℝ) + 1))
  have hα₂ : 0 ≤ α₂ := by positivity
  set M₂ : ℝ := α₂ * (Cp2 * (cI * R) ^ (n + 1))
  set L₂ : ℝ := α₂ * (Lp2 * (cI * R) ^ n * cI)
  have ht2_bd (u : H^{s}(ℝ, ℂ)) (hu : ‖u‖ ≤ R) :
      ‖((α₂ : ℝ) : ℂ) • chPow (n + 1) (by omega) (by linarith) (I u)‖ ≤ M₂ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα₂]
    refine mul_le_mul_of_nonneg_left ((hCp2 (I u)).trans ?_) hα₂
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) hCp2_nn
    exact (I.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu hcI)
  have ht2_lip (u v : H^{s}(ℝ, ℂ)) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
      ‖((α₂ : ℝ) : ℂ) • chPow (n + 1) (by omega) (by linarith) (I u) -
        ((α₂ : ℝ) : ℂ) • chPow (n + 1) (by omega) (by linarith) (I v)‖ ≤ L₂ * ‖u - v‖ := by
    rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα₂]
    have hmax : max ‖I u‖ ‖I v‖ ≤ cI * R := max_le
      ((I.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu hcI))
      ((I.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv hcI))
    have hdiff : ‖I u - I v‖ ≤ cI * ‖u - v‖ := by rw [← map_sub]; exact I.le_opNorm (u - v)
    have hpow := hLp2 (I u) (I v)
    simp only [Nat.add_sub_cancel] at hpow
    calc α₂ * ‖chPow (n + 1) (by omega) (by linarith) (I u) -
            chPow (n + 1) (by omega) (by linarith) (I v)‖
        ≤ α₂ * (Lp2 * (max ‖I u‖ ‖I v‖) ^ n * ‖I u - I v‖) :=
          mul_le_mul_of_nonneg_left hpow hα₂
      _ ≤ α₂ * (Lp2 * (cI * R) ^ n * (cI * ‖u - v‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ hα₂
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax n) hLp2_nn)
            hdiff (norm_nonneg _) (by positivity)
      _ = L₂ * ‖u - v‖ := by ring
  set Mux2 : ℝ := cB * (cD * R) * (cD * R)
  set Lux2 : ℝ := 2 * cB * cD ^ 2 * R
  have hux2_bd (u : H^{s}(ℝ, ℂ)) (hu : ‖u‖ ≤ R) : ‖Bm (D u) (D u)‖ ≤ Mux2 := by
    calc ‖Bm (D u) (D u)‖ ≤ cB * ‖D u‖ * ‖D u‖ := Bm.le_opNorm₂ (D u) (D u)
      _ ≤ cB * (cD * R) * (cD * R) := mul_le_mul
          (mul_le_mul_of_nonneg_left ((D.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu hcD)) hcB)
          ((D.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu hcD)) (norm_nonneg _) (by positivity)
  have hux2_lip (u v : H^{s}(ℝ, ℂ)) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
      ‖Bm (D u) (D u) - Bm (D v) (D v)‖ ≤ Lux2 * ‖u - v‖ := by
    have hsplit : Bm (D u) (D u) - Bm (D v) (D v) =
        Bm (D (u - v)) (D u) + Bm (D v) (D (u - v)) := by
      simp only [map_sub, sub_apply]; abel
    rw [hsplit]
    have h1 : ‖Bm (D (u - v)) (D u)‖ ≤ cB * cD ^ 2 * R * ‖u - v‖ := by
      calc ‖Bm (D (u - v)) (D u)‖ ≤ cB * ‖D (u - v)‖ * ‖D u‖ := Bm.le_opNorm₂ _ _
        _ ≤ cB * (cD * ‖u - v‖) * (cD * R) := mul_le_mul
            (mul_le_mul_of_nonneg_left (D.le_opNorm _) hcB)
            ((D.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu hcD))
            (norm_nonneg _) (by positivity)
        _ = cB * cD ^ 2 * R * ‖u - v‖ := by ring
    have h2 : ‖Bm (D v) (D (u - v))‖ ≤ cB * cD ^ 2 * R * ‖u - v‖ := by
      calc ‖Bm (D v) (D (u - v))‖ ≤ cB * ‖D v‖ * ‖D (u - v)‖ := Bm.le_opNorm₂ _ _
        _ ≤ cB * (cD * R) * (cD * ‖u - v‖) := mul_le_mul
            (mul_le_mul_of_nonneg_left ((D.le_opNorm v).trans
              (mul_le_mul_of_nonneg_left hv hcD)) hcB)
            (D.le_opNorm _) (norm_nonneg _) (by positivity)
        _ = cB * cD ^ 2 * R * ‖u - v‖ := by ring
    exact (norm_add_le _ _).trans (by dsimp only [Lux2]; linarith)
  by_cases h2 : 2 ≤ n
  · obtain ⟨Cp1, hCp1_nn, hCp1⟩ :=
      exists_norm_chPow_le (n - 1) (by omega) (by linarith : 1 / 2 < s - 1)
    obtain ⟨Lp1, hLp1_nn, hLp1⟩ :=
      exists_norm_chPow_sub_le (n - 1) (by omega) (by linarith : 1 / 2 < s - 1)
    set α₁ : ℝ := (n : ℝ) / 2
    have hα₁ : 0 ≤ α₁ := by positivity
    set Mp1 : ℝ := Cp1 * (cI * R) ^ (n - 1)
    set Lp1R : ℝ := Lp1 * (cI * R) ^ (n - 1 - 1) * cI
    set M₁ : ℝ := α₁ * (cB * Mp1 * Mux2)
    set L₁ : ℝ := α₁ * (cB * Lp1R * Mux2 + cB * Mp1 * Lux2)
    refine ⟨M₁ + M₂, L₁ + L₂, by positivity, by positivity, fun u hu ↦ ?_, fun u v hu hv ↦ ?_⟩
    · rw [chSource_def]; split_ifs
      have hp1 : ‖chPow (n - 1) (by omega) (by linarith) (I u)‖ ≤ Mp1 :=
        (hCp1 (I u)).trans <| mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _)
            ((I.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu hcI)) _) hCp1_nn
      have ht1 : ‖((α₁ : ℝ) : ℂ) • Bm (chPow (n - 1) (by omega) (by linarith) (I u))
            (Bm (D u) (D u))‖ ≤ M₁ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα₁]
        refine mul_le_mul_of_nonneg_left ?_ hα₁
        exact (Bm.le_opNorm₂ _ _).trans <|
          mul_le_mul (mul_le_mul_of_nonneg_left hp1 hcB) (hux2_bd u hu) (norm_nonneg _)
            (by positivity)
      exact (norm_add_le _ _).trans (add_le_add ht1 (ht2_bd u hu))
    · rw [chSource_def, chSource_def]; split_ifs
      have hrearr :
          (((α₁ : ℝ) : ℂ) • Bm (chPow (n - 1) (by omega) (by linarith) (I u)) (Bm (D u) (D u)) +
            ((α₂ : ℝ) : ℂ) • chPow (n + 1) (by omega) (by linarith) (I u)) -
          (((α₁ : ℝ) : ℂ) • Bm (chPow (n - 1) (by omega) (by linarith) (I v)) (Bm (D v) (D v)) +
            ((α₂ : ℝ) : ℂ) • chPow (n + 1) (by omega) (by linarith) (I v)) =
          ((α₁ : ℝ) : ℂ) • (Bm (chPow (n - 1) (by omega) (by linarith) (I u)) (Bm (D u) (D u)) -
              Bm (chPow (n - 1) (by omega) (by linarith) (I v)) (Bm (D v) (D v))) +
          (((α₂ : ℝ) : ℂ) • chPow (n + 1) (by omega) (by linarith) (I u) -
            ((α₂ : ℝ) : ℂ) • chPow (n + 1) (by omega) (by linarith) (I v)) := by
        rw [smul_sub]; abel
      rw [hrearr]
      have hprod_split :
          Bm (chPow (n - 1) (by omega) (by linarith) (I u)) (Bm (D u) (D u)) -
            Bm (chPow (n - 1) (by omega) (by linarith) (I v)) (Bm (D v) (D v)) =
          Bm (chPow (n - 1) (by omega) (by linarith) (I u) -
              chPow (n - 1) (by omega) (by linarith) (I v)) (Bm (D u) (D u)) +
            Bm (chPow (n - 1) (by omega) (by linarith) (I v))
              (Bm (D u) (D u) - Bm (D v) (D v)) := by
        simp only [map_sub, sub_apply]; abel
      have hp1_v : ‖chPow (n - 1) (by omega) (by linarith) (I v)‖ ≤ Mp1 :=
        (hCp1 (I v)).trans <| mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _)
            ((I.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv hcI)) _) hCp1_nn
      have hp1_diff : ‖chPow (n - 1) (by omega) (by linarith) (I u) -
            chPow (n - 1) (by omega) (by linarith) (I v)‖ ≤ Lp1R * ‖u - v‖ := by
        have hmax : max ‖I u‖ ‖I v‖ ≤ cI * R := max_le
          ((I.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu hcI))
          ((I.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv hcI))
        have hdiff : ‖I u - I v‖ ≤ cI * ‖u - v‖ := by rw [← map_sub]; exact I.le_opNorm (u - v)
        calc ‖chPow (n - 1) (by omega) (by linarith) (I u) -
                chPow (n - 1) (by omega) (by linarith) (I v)‖
            ≤ Lp1 * (max ‖I u‖ ‖I v‖) ^ (n - 1 - 1) * ‖I u - I v‖ := hLp1 (I u) (I v)
          _ ≤ Lp1 * (cI * R) ^ (n - 1 - 1) * (cI * ‖u - v‖) := mul_le_mul
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax _) hLp1_nn)
              hdiff (norm_nonneg _) (by positivity)
          _ = Lp1R * ‖u - v‖ := by ring
      have ht1_lip : ‖((α₁ : ℝ) : ℂ) •
            (Bm (chPow (n - 1) (by omega) (by linarith) (I u)) (Bm (D u) (D u)) -
              Bm (chPow (n - 1) (by omega) (by linarith) (I v)) (Bm (D v) (D v)))‖ ≤
          L₁ * ‖u - v‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα₁, hprod_split]
        have ha : ‖Bm (chPow (n - 1) (by omega) (by linarith) (I u) -
              chPow (n - 1) (by omega) (by linarith) (I v)) (Bm (D u) (D u))‖ ≤
            cB * Lp1R * Mux2 * ‖u - v‖ := by
          calc _ ≤ cB * ‖chPow (n - 1) (by omega) (by linarith) (I u) -
                chPow (n - 1) (by omega) (by linarith) (I v)‖ * ‖Bm (D u) (D u)‖ :=
                Bm.le_opNorm₂ _ _
            _ ≤ cB * (Lp1R * ‖u - v‖) * Mux2 := mul_le_mul
                (mul_le_mul_of_nonneg_left hp1_diff hcB) (hux2_bd u hu) (norm_nonneg _)
                (by positivity)
            _ = cB * Lp1R * Mux2 * ‖u - v‖ := by ring
        have hb : ‖Bm (chPow (n - 1) (by omega) (by linarith) (I v))
              (Bm (D u) (D u) - Bm (D v) (D v))‖ ≤ cB * Mp1 * Lux2 * ‖u - v‖ := by
          calc _ ≤ cB * ‖chPow (n - 1) (by omega) (by linarith) (I v)‖ *
                ‖Bm (D u) (D u) - Bm (D v) (D v)‖ := Bm.le_opNorm₂ _ _
            _ ≤ cB * Mp1 * (Lux2 * ‖u - v‖) := mul_le_mul
                (mul_le_mul_of_nonneg_left hp1_v hcB) (hux2_lip u v hu hv) (norm_nonneg _)
                (by positivity)
            _ = cB * Mp1 * Lux2 * ‖u - v‖ := by ring
        calc α₁ * ‖Bm _ (Bm (D u) (D u)) + Bm _ (Bm (D u) (D u) - Bm (D v) (D v))‖
            ≤ α₁ * (cB * Lp1R * Mux2 * ‖u - v‖ + cB * Mp1 * Lux2 * ‖u - v‖) :=
              mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ha hb)) hα₁
          _ = L₁ * ‖u - v‖ := by dsimp only [L₁]; ring
      exact (norm_add_le _ _).trans <| by linarith [ht1_lip, ht2_lip u v hu hv]
  · set M₁ : ℝ := (1 / 2 : ℝ) * Mux2
    set L₁ : ℝ := (1 / 2 : ℝ) * Lux2
    refine ⟨M₁ + M₂, L₁ + L₂, by positivity, by positivity, fun u hu ↦ ?_, fun u v hu hv ↦ ?_⟩
    · rw [chSource_def]; split_ifs
      have ht1 : ‖(((1 : ℝ) / 2 : ℝ) : ℂ) • Bm (D u) (D u)‖ ≤ M₁ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hux2_bd u hu) (by positivity)
      exact (norm_add_le _ _).trans (add_le_add ht1 (ht2_bd u hu))
    · rw [chSource_def, chSource_def]; split_ifs
      have hrearr :
          ((((1 : ℝ) / 2 : ℝ) : ℂ) • Bm (D u) (D u) +
            ((α₂ : ℝ) : ℂ) • chPow (n + 1) (by omega) (by linarith) (I u)) -
          ((((1 : ℝ) / 2 : ℝ) : ℂ) • Bm (D v) (D v) +
            ((α₂ : ℝ) : ℂ) • chPow (n + 1) (by omega) (by linarith) (I v)) =
          (((1 : ℝ) / 2 : ℝ) : ℂ) • (Bm (D u) (D u) - Bm (D v) (D v)) +
          (((α₂ : ℝ) : ℂ) • chPow (n + 1) (by omega) (by linarith) (I u) -
            ((α₂ : ℝ) : ℂ) • chPow (n + 1) (by omega) (by linarith) (I v)) := by
        rw [smul_sub]; abel
      rw [hrearr]
      have ht1 : ‖(((1 : ℝ) / 2 : ℝ) : ℂ) • (Bm (D u) (D u) - Bm (D v) (D v))‖ ≤
          L₁ * ‖u - v‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc (1 / 2 : ℝ) * ‖Bm (D u) (D u) - Bm (D v) (D v)‖
            ≤ (1 / 2 : ℝ) * (Lux2 * ‖u - v‖) :=
              mul_le_mul_of_nonneg_left (hux2_lip u v hu hv) (by positivity)
          _ = L₁ * ‖u - v‖ := by dsimp only [L₁]; ring
      exact (norm_add_le _ _).trans <| by linarith [ht1, ht2_lip u v hu hv]

/-- Uniform ball bound on the nonlocal Camassa–Holm operator `chNonlocal` in `H^{s}(ℝ, ℂ)`. -/
theorem exists_norm_chNonlocal_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{s}(ℝ, ℂ), ‖u‖ ≤ R → ‖chNonlocal n hn hs u‖ ≤ C := by
  obtain ⟨M, _, hM0, _, hM, _⟩ := exists_norm_and_lip_chSource hn hs hR
  refine ⟨M, hM0, fun u hu ↦ ?_⟩
  rw [chNonlocal_def, norm_neg]
  calc ‖helmholtzDerivCLM s (chSource n hn hs u)‖
      ≤ ‖helmholtzDerivCLM s‖ * ‖chSource n hn hs u‖ := (helmholtzDerivCLM s).le_opNorm _
    _ ≤ 1 * M := mul_le_mul (norm_helmholtzDerivCLM_le s) (hM u hu) (norm_nonneg _) zero_le_one
    _ = M := one_mul M

/-- `ε`- and `dir`-uniform ball bound on the lower-regularity Camassa–Holm right-hand side
`chRhsSub1` in `H^{s - 1}(ℝ, ℂ)`. -/
theorem exists_norm_chRhsSub1_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {dir ε : ℝ}, |dir| ≤ 1 → ∀ u : H^{s}(ℝ, ℂ), ‖u‖ ≤ R →
      ‖chRhsSub1 n hn hs dir ε u‖ ≤ C := by
  obtain ⟨Cnl, hCnl0, hCnl⟩ := exists_norm_chNonlocal_le hn hs hR
  obtain ⟨Cp, hCp0, hCp⟩ := exists_norm_chPow_le n hn (by linarith : 1 / 2 < s)
  set I : H^{s}(ℝ, ℂ) →L[ℂ] H^{s - 1}(ℝ, ℂ) :=
    BesselPotentialSpace.inclusion (sub_le_self s zero_le_one)
  set D := besselLineDerivCLM (E := ℝ) (F := ℂ) s (1 : ℝ)
  set Bm := TauCeti.besselMul (E := ℝ)
    (FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1))
  refine ⟨‖Bm‖ * (‖I‖ * (Cp * R ^ n)) * (‖D‖ * R) + ‖I‖ * Cnl, by positivity,
    fun {dir ε} hdir u hu ↦ ?_⟩
  rw [chRhsSub1_def, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hflux : ‖chMollFluxSub1 n hn hs ε u‖ ≤ ‖Bm‖ * (‖I‖ * (Cp * R ^ n)) * (‖D‖ * R) := by
    rw [chMollFluxSub1_def]
    refine (TauCeti.norm_kmMollCLM_apply_le (s - 1) ε _).trans ?_
    refine (Bm.le_opNorm₂ _ _).trans ?_
    have hp : ‖I (chPow n hn (by linarith) u)‖ ≤ ‖I‖ * (Cp * R ^ n) :=
      (I.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
        ((hCp u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu n) hCp0))
        (norm_nonneg I)
    have hd : ‖kmMollCLM (s - 1) ε (D u)‖ ≤ ‖D‖ * R :=
      (TauCeti.norm_kmMollCLM_apply_le (s - 1) ε _).trans <|
        (D.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg D))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp (norm_nonneg Bm)) hd (norm_nonneg _)
      (by positivity)
  have hnl : ‖I (chNonlocal n hn hs u)‖ ≤ ‖I‖ * Cnl :=
    (I.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCnl u hu) (norm_nonneg I))
  have hsum : ‖-chMollFluxSub1 n hn hs ε u + I (chNonlocal n hn hs u)‖ ≤
      ‖Bm‖ * (‖I‖ * (Cp * R ^ n)) * (‖D‖ * R) + ‖I‖ * Cnl := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]; exact add_le_add hflux hnl
  calc |dir| * ‖-chMollFluxSub1 n hn hs ε u + I (chNonlocal n hn hs u)‖
      ≤ 1 * (‖Bm‖ * (‖I‖ * (Cp * R ^ n)) * (‖D‖ * R) + ‖I‖ * Cnl) :=
        mul_le_mul hdir hsum (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Ball bound and local Lipschitz regularity of the mollified Camassa–Holm right-hand side
`chMollRhs` on `Metric.closedBall (0 : H^{s}(ℝ, ℂ)) R`. -/
theorem exists_lipschitzOn_chMollRhs {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s) (dir : ℝ)
    {ε : ℝ} (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (Mr : ℝ) (L : NNReal), 0 ≤ Mr ∧
      (∀ u ∈ Metric.closedBall (0 : H^{s}(ℝ, ℂ)) R, ‖chMollRhs n hn hs dir ε hε u‖ ≤ Mr) ∧
      LipschitzOnWith L (chMollRhs n hn hs dir ε hε) (Metric.closedBall (0 : H^{s}(ℝ, ℂ)) R) := by
  obtain ⟨Ms, Ls, hMs0, hLs0, hMs, hLs⟩ := exists_norm_and_lip_chSource hn hs hR
  obtain ⟨Cp, hCp0, hCp⟩ := exists_norm_chPow_le n hn (by linarith : 1 / 2 < s)
  obtain ⟨Lp, hLp0, hLp⟩ := exists_norm_chPow_sub_le n hn (by linarith : 1 / 2 < s)
  set Bm := TauCeti.besselMul (E := ℝ)
    (FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s))
  set T : H^{s}(ℝ, ℂ) →L[ℂ] H^{s}(ℝ, ℂ) :=
    TauCeti.kmMollLiftCLM s ε hε ∘L besselLineDerivCLM s (1 : ℝ)
  set Mf : ℝ := ‖Bm‖ * (Cp * R ^ n) * (‖T‖ * R)
  set Lf : ℝ := ‖Bm‖ * (Lp * R ^ (n - 1)) * (‖T‖ * R) + ‖Bm‖ * (Cp * R ^ n) * ‖T‖
  set Mr : ℝ := |dir| * (Mf + Ms)
  set Lr : ℝ := |dir| * (Lf + Ls)
  have hMr0 : 0 ≤ Mr := by positivity
  have hLr0 : 0 ≤ Lr := by positivity
  refine ⟨Mr, ⟨Lr, hLr0⟩, hMr0, fun u hu ↦ ?_, ?_⟩
  · have huR : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    rw [chMollRhs_def, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg dir)
    have hf : ‖chMollFlux n hn hs ε hε u‖ ≤ Mf := by
      rw [chMollFlux_def]
      refine (TauCeti.norm_kmMollCLM_apply_le s ε _).trans ?_
      refine (Bm.le_opNorm₂ _ _).trans ?_
      have hp : ‖chPow n hn (by linarith) u‖ ≤ Cp * R ^ n :=
        (hCp u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) huR n) hCp0)
      have hT : ‖T u‖ ≤ ‖T‖ * R :=
        (T.le_opNorm u).trans (mul_le_mul_of_nonneg_left huR (norm_nonneg T))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp (norm_nonneg Bm)) hT (norm_nonneg _)
        (by positivity)
    have hnl : ‖chNonlocal n hn hs u‖ ≤ Ms := by
      rw [chNonlocal_def, norm_neg]
      calc ‖helmholtzDerivCLM s (chSource n hn hs u)‖
          ≤ ‖helmholtzDerivCLM s‖ * ‖chSource n hn hs u‖ := (helmholtzDerivCLM s).le_opNorm _
        _ ≤ 1 * Ms := mul_le_mul (norm_helmholtzDerivCLM_le s) (hMs u huR)
            (norm_nonneg _) zero_le_one
        _ = Ms := one_mul Ms
    exact (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add hf hnl)
  · refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    have huR : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hvR : ‖v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
    rw [dist_eq_norm, dist_eq_norm]
    change ‖chMollRhs n hn hs dir ε hε u - chMollRhs n hn hs dir ε hε v‖ ≤ Lr * ‖u - v‖
    rw [chMollRhs_def, chMollRhs_def, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hrearr :
        (-chMollFlux n hn hs ε hε u + chNonlocal n hn hs u) -
          (-chMollFlux n hn hs ε hε v + chNonlocal n hn hs v) =
        -(chMollFlux n hn hs ε hε u - chMollFlux n hn hs ε hε v) +
          (chNonlocal n hn hs u - chNonlocal n hn hs v) := by abel
    rw [hrearr]
    have hf_lip : ‖chMollFlux n hn hs ε hε u - chMollFlux n hn hs ε hε v‖ ≤ Lf * ‖u - v‖ := by
      rw [chMollFlux_def, chMollFlux_def, ← map_sub]
      refine (TauCeti.norm_kmMollCLM_apply_le s ε _).trans ?_
      have hsplit : Bm (chPow n hn (by linarith) u) (T u) - Bm (chPow n hn (by linarith) v) (T v) =
          Bm (chPow n hn (by linarith) u - chPow n hn (by linarith) v) (T u) +
            Bm (chPow n hn (by linarith) v) (T (u - v)) := by
        simp only [map_sub, sub_apply]; abel
      change ‖Bm (chPow n hn (by linarith) u) (T u) - Bm (chPow n hn (by linarith) v) (T v)‖ ≤ _
      rw [hsplit]
      have h1 : ‖Bm (chPow n hn (by linarith) u - chPow n hn (by linarith) v) (T u)‖ ≤
          ‖Bm‖ * (Lp * R ^ (n - 1)) * (‖T‖ * R) * ‖u - v‖ := by
        have hpd : ‖chPow n hn (by linarith) u - chPow n hn (by linarith) v‖ ≤
            Lp * R ^ (n - 1) * ‖u - v‖ :=
          (hLp u v).trans <| mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (max_le huR hvR) _) hLp0) (norm_nonneg _)
        calc _ ≤ ‖Bm‖ * ‖chPow n hn (by linarith) u - chPow n hn (by linarith) v‖ * ‖T u‖ :=
              Bm.le_opNorm₂ _ _
          _ ≤ ‖Bm‖ * (Lp * R ^ (n - 1) * ‖u - v‖) * (‖T‖ * R) := mul_le_mul
              (mul_le_mul_of_nonneg_left hpd (norm_nonneg Bm))
              ((T.le_opNorm u).trans (mul_le_mul_of_nonneg_left huR (norm_nonneg T)))
              (norm_nonneg _) (by positivity)
          _ = ‖Bm‖ * (Lp * R ^ (n - 1)) * (‖T‖ * R) * ‖u - v‖ := by ring
      have h2 : ‖Bm (chPow n hn (by linarith) v) (T (u - v))‖ ≤
          ‖Bm‖ * (Cp * R ^ n) * ‖T‖ * ‖u - v‖ := by
        have hpv : ‖chPow n hn (by linarith) v‖ ≤ Cp * R ^ n :=
          (hCp v).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hvR n) hCp0)
        calc _ ≤ ‖Bm‖ * ‖chPow n hn (by linarith) v‖ * ‖T (u - v)‖ := Bm.le_opNorm₂ _ _
          _ ≤ ‖Bm‖ * (Cp * R ^ n) * (‖T‖ * ‖u - v‖) := mul_le_mul
              (mul_le_mul_of_nonneg_left hpv (norm_nonneg Bm)) (T.le_opNorm _)
              (norm_nonneg _) (by positivity)
          _ = ‖Bm‖ * (Cp * R ^ n) * ‖T‖ * ‖u - v‖ := by ring
      exact (norm_add_le _ _).trans (by dsimp only [Lf]; linarith)
    have hnl_lip : ‖chNonlocal n hn hs u - chNonlocal n hn hs v‖ ≤ Ls * ‖u - v‖ := by
      rw [chNonlocal_def, chNonlocal_def, neg_sub_neg, norm_sub_rev, ← map_sub]
      calc ‖helmholtzDerivCLM s (chSource n hn hs u - chSource n hn hs v)‖
          ≤ ‖helmholtzDerivCLM s‖ * ‖chSource n hn hs u - chSource n hn hs v‖ :=
            (helmholtzDerivCLM s).le_opNorm _
        _ ≤ 1 * (Ls * ‖u - v‖) := mul_le_mul (norm_helmholtzDerivCLM_le s) (hLs u v huR hvR)
            (norm_nonneg _) zero_le_one
        _ = Ls * ‖u - v‖ := one_mul _
    calc |dir| * ‖-(chMollFlux n hn hs ε hε u - chMollFlux n hn hs ε hε v) +
            (chNonlocal n hn hs u - chNonlocal n hn hs v)‖
        ≤ |dir| * (Lf * ‖u - v‖ + Ls * ‖u - v‖) := mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add hf_lip hnl_lip))
          (abs_nonneg dir)
      _ = Lr * ‖u - v‖ := by dsimp only [Lr]; ring

/-! ### 3. Real-Valuedness Preservation Along Mollified ODE Solutions -/

/-- Conjugation invariance (`TauCeti.besselConj _ (u t) = u t`) is preserved along any solution
of the mollified Camassa–Holm ODE on `[a, b]` remaining in a bounded `H^s` ball. -/
theorem besselConj_eq_of_mollified_ode {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    {dir ε a b R : ℝ} (hε : 0 < ε) (hab : a ≤ b) (hR : 0 ≤ R) {u : ℝ → H^{s}(ℝ, ℂ)}
    (hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt u (chMollRhs n hn hs dir ε hε (u t)) (Set.Icc a b) t)
    (hbd : ∀ t ∈ Set.Icc a b, ‖u t‖ ≤ R)
    (hinit : TauCeti.besselConj (by linarith) (u a) = u a) :
    ∀ t ∈ Set.Icc a b, TauCeti.besselConj (by linarith) (u t) = u t := by
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨_, L, _, _, hLip⟩ := exists_lipschitzOn_chMollRhs hn hs dir hε hR
  let v : ℝ → H^{s}(ℝ, ℂ) := fun τ ↦ besselConjCLM s hs0 (u τ)
  let w : ℝ → H^{s}(ℝ, ℂ) := fun τ ↦ u τ - v τ
  have hw_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt w (chMollRhs n hn hs dir ε hε (u t) - chMollRhs n hn hs dir ε hε (v t))
        (Set.Icc a b) t := fun t ht ↦ by
    have hv : HasDerivWithinAt v (chMollRhs n hn hs dir ε hε (v t)) (Set.Icc a b) t := by
      have h1 := (besselConjCLM s hs0).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
      rwa [besselConjCLM_apply, besselConj_chMollRhs n hn hs dir ε hε (u t)] at h1
    exact (hderiv t ht).sub hv
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-2 * (L : ℝ) * (τ - a)) * ‖w τ‖ ^ 2
  let g' : ℝ → ℝ := fun τ ↦
    Real.exp (-2 * (L : ℝ) * (τ - a)) *
      (2 * (inner ℂ (w τ).toLp
          (chMollRhs n hn hs dir ε hε (u τ) - chMollRhs n hn hs dir ε hε (v τ)).toLp).re -
        2 * (L : ℝ) * ‖w τ‖ ^ 2)
  have hg_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (g' t) (Set.Icc a b) t := fun t ht ↦ by
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (-2 * (L : ℝ) * (τ - a)))
        (Real.exp (-2 * (L : ℝ) * (t - a)) * (-2 * (L : ℝ))) (Set.Icc a b) t := by
      have hid : HasDerivWithinAt (fun τ : ℝ ↦ τ) 1 (Set.Icc a b) t :=
        hasDerivWithinAt_id t (Set.Icc a b)
      have hlin : HasDerivWithinAt (fun τ ↦ -2 * (L : ℝ) * (τ - a)) (-2 * (L : ℝ))
          (Set.Icc a b) t := by
        simpa only [mul_one] using (hid.sub_const a).const_mul (-2 * (L : ℝ))
      exact hlin.exp
    have hnorm := hasDerivWithinAt_norm_sq_bessel (hw_deriv t ht)
    have hmul := hexp.mul hnorm
    convert hmul using 1
    dsimp only [g']
    ring
  have hg_nonpos : ∀ t ∈ Set.Ioo a b, g' t ≤ 0 := fun t ht ↦ by
    have htI : t ∈ Set.Icc a b := Ioo_subset_Icc_self ht
    have huB : u t ∈ Metric.closedBall (0 : H^{s}(ℝ, ℂ)) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hbd t htI
    have hvB : v t ∈ Metric.closedBall (0 : H^{s}(ℝ, ℂ)) R := by
      simpa [Metric.mem_closedBall, dist_zero_right, v, besselConjCLM_apply,
        TauCeti.norm_besselConj] using hbd t htI
    have hlip_t : ‖chMollRhs n hn hs dir ε hε (u t) - chMollRhs n hn hs dir ε hε (v t)‖ ≤
        (L : ℝ) * ‖w t‖ := by
      simpa [dist_eq_norm, w] using hLip.dist_le_mul (u t) huB (v t) hvB
    have hre : (inner ℂ (w t).toLp
          (chMollRhs n hn hs dir ε hε (u t) - chMollRhs n hn hs dir ε hε (v t)).toLp).re ≤
        (L : ℝ) * ‖w t‖ ^ 2 := by
      calc (inner ℂ (w t).toLp
              (chMollRhs n hn hs dir ε hε (u t) - chMollRhs n hn hs dir ε hε (v t)).toLp).re
          ≤ ‖inner ℂ (w t).toLp
              (chMollRhs n hn hs dir ε hε (u t) - chMollRhs n hn hs dir ε hε (v t)).toLp‖ :=
            (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ ≤ ‖(w t).toLp‖ *
              ‖(chMollRhs n hn hs dir ε hε (u t) - chMollRhs n hn hs dir ε hε (v t)).toLp‖ :=
            norm_inner_le_norm _ _
        _ = ‖w t‖ * ‖chMollRhs n hn hs dir ε hε (u t) - chMollRhs n hn hs dir ε hε (v t)‖ := by
            rw [BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.norm_toLp_eq]
        _ ≤ ‖w t‖ * ((L : ℝ) * ‖w t‖) := mul_le_mul_of_nonneg_left hlip_t (norm_nonneg _)
        _ = (L : ℝ) * ‖w t‖ ^ 2 := by ring
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hanti := antitoneOn_Icc_of_hasDerivWithinAt_nonpos hg_deriv hg_nonpos
  intro t ht
  have hga : g a = 0 := by
    simp only [g, w, v, besselConjCLM_apply, hinit, sub_self, norm_zero, sq, mul_zero]
  have hgt : g t ≤ 0 := hga ▸ hanti (left_mem_Icc.mpr hab) ht ht.1
  have hw0 : ‖w t‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hgt (Real.exp_pos _)
  have hw_eq : w t = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (w t)])
  exact (sub_eq_zero.mp hw_eq).symm

/-! ### 4. Uniform-in-`ε` `H^s` Energy Derivative Bound -/

/-- Uniform-in-`ε` `H^s` energy derivative bound for real-valued solutions of the mollified
Camassa–Holm ODE on a ball of radius `R`. -/
theorem exists_ch_mollified_hs_energy_deriv_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ Φ : ℝ, 0 < Φ ∧ ∀ {dir ε : ℝ} (_hdir : |dir| ≤ 1) (hε : 0 < ε) {s_t : Set ℝ} {t : ℝ}
      {u : ℝ → H^{s}(ℝ, ℂ)},
      HasDerivWithinAt u (chMollRhs n hn hs dir ε hε (u t)) s_t t →
      ‖u t‖ ≤ R →
      TauCeti.besselConj (by linarith) (u t) = u t →
      ∃ dE : ℝ, HasDerivWithinAt (fun τ ↦ ‖u τ‖ ^ 2) dE s_t t ∧ dE ≤ Φ := by
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_chNonlocal_le hn hs hR
  obtain ⟨Cp, hCp0, hCp⟩ := exists_norm_chPow_le n hn (by linarith : 1 / 2 < s)
  obtain ⟨Cc, hCc0, hCc⟩ := exists_norm_bessel_hs_commutator_le hs
  set hs0 := FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s)
  set hs1 := FractionalSobolev.finrank_real_lt_two_mul (by linarith : 1 / 2 < s - 1)
  set Memb := ‖BesselPotentialSpace.toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs1‖
  set Br : ℝ := Cp * R ^ n
  set Φnl : ℝ := R * Cf
  set Φcomm : ℝ := R * (Cc * Br * (2 * Real.pi * R))
  set Φibp : ℝ := (1 / 2) * (Memb * (2 * Real.pi * Br)) * R ^ 2
  set Φ : ℝ := 2 * (Φnl + Φcomm + Φibp) + 1
  have hΦpos : 0 < Φ := by positivity
  refine ⟨Φ, hΦpos, fun {dir ε} hdir hε {s_t} {t} {u} hderiv huR hreal ↦ ?_⟩
  refine ⟨2 * (inner ℂ (u t).toLp (chMollRhs n hn hs dir ε hε (u t)).toLp).re,
    hasDerivWithinAt_norm_sq_bessel hderiv, ?_⟩
  set b : H^{s}(ℝ, ℂ) := chPow n hn (by linarith) (u t)
  set v : H^{s}(ℝ, ℂ) := TauCeti.kmMollLiftCLM s ε hε (besselLineDerivCLM s (1 : ℝ) (u t))
  set uε : H^{s}(ℝ, ℂ) := TauCeti.kmMollCLM s ε (u t)
  have hb_bd : ‖b‖ ≤ Br :=
    (hCp (u t)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) huR n) hCp0)
  have huε_bd : ‖uε.toLp‖ ≤ R := by
    rw [BesselPotentialSpace.norm_toLp_eq]
    exact (TauCeti.norm_kmMollCLM_apply_le s ε (u t)).trans huR
  have hnl_re : |(inner ℂ (u t).toLp (chNonlocal n hn hs (u t)).toLp).re| ≤ Φnl := by
    calc |(inner ℂ (u t).toLp (chNonlocal n hn hs (u t)).toLp).re|
        ≤ ‖inner ℂ (u t).toLp (chNonlocal n hn hs (u t)).toLp‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(u t).toLp‖ * ‖(chNonlocal n hn hs (u t)).toLp‖ := norm_inner_le_norm _ _
      _ = ‖u t‖ * ‖chNonlocal n hn hs (u t)‖ := by
          rw [BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.norm_toLp_eq]
      _ ≤ R * Cf := mul_le_mul huR (hCf (u t) huR) (norm_nonneg _) hR
  set g : Lp ℂ 2 (volume : Measure ℝ) :=
    c0MulLp1D (BesselPotentialSpace.toZeroAtInftyCLM hs0 b) v.toLp
  have hflux_eq : inner ℂ (u t).toLp (chMollFlux n hn hs ε hε (u t)).toLp =
      inner ℂ uε.toLp ((TauCeti.besselMul hs0 b v).toLp - g) + inner ℂ uε.toLp g := by
    rw [chMollFlux_def, ← TauCeti.inner_toLp_kmMollCLM s ε (u t) (TauCeti.besselMul hs0 b v),
      ← inner_add_right, sub_add_cancel]
  have hcomm_re : |(inner ℂ uε.toLp ((TauCeti.besselMul hs0 b v).toLp - g)).re| ≤ Φcomm := by
    have hv_sub : ‖BesselPotentialSpace.inclusion (sub_le_self s zero_le_one) v‖ ≤
        2 * Real.pi * R := by
      dsimp only [v]
      rw [TauCeti.inclusion_kmMollLiftCLM s ε hε]
      refine (TauCeti.norm_kmMollCLM_apply_le (s - 1) ε _).trans ?_
      calc ‖besselLineDerivCLM s (1 : ℝ) (u t)‖
          ≤ ‖besselLineDerivCLM (E := ℝ) (F := ℂ) s (1 : ℝ)‖ * ‖u t‖ :=
            (besselLineDerivCLM s (1 : ℝ)).le_opNorm _
        _ ≤ (2 * Real.pi * ‖(1 : ℝ)‖) * R := mul_le_mul
            (BesselPotentialSpace.norm_besselLineDerivCLM_le s (1 : ℝ)) huR (norm_nonneg _)
            (by positivity)
        _ = 2 * Real.pi * R := by simp
    have hcomm_n : ‖(TauCeti.besselMul hs0 b v).toLp - g‖ ≤ Cc * Br * (2 * Real.pi * R) :=
      (hCc b v g (coeFn_c0MulLp1D _ _)).trans <| mul_le_mul
        (mul_le_mul_of_nonneg_left hb_bd hCc0.le) hv_sub (norm_nonneg _) (by positivity)
    calc |(inner ℂ uε.toLp ((TauCeti.besselMul hs0 b v).toLp - g)).re|
        ≤ ‖inner ℂ uε.toLp ((TauCeti.besselMul hs0 b v).toLp - g)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖uε.toLp‖ * ‖(TauCeti.besselMul hs0 b v).toLp - g‖ := norm_inner_le_norm _ _
      _ ≤ R * (Cc * Br * (2 * Real.pi * R)) := mul_le_mul huε_bd hcomm_n (norm_nonneg _) hR
  have hibp_re : |(inner ℂ uε.toLp g).re| ≤ Φibp := by
    have hbreal : TauCeti.besselConj (by linarith) b = b := by
      dsimp only [b]; rw [besselConj_chPow, hreal]
    have hibp := abs_re_inner_c0MulLp1D_lineDeriv_le hs hbreal (chMollLiftToH1 s ε hε (u t))
    rw [inclusion_chMollLiftToH1_toLp s ε hε (u t),
      lineDeriv_chMollLiftToH1_toLp s ε hε (u t)] at hibp
    have hdb : ‖BesselPotentialSpace.toZeroAtInftyCLM hs1 (besselLineDerivCLM s (1 : ℝ) b)‖ ≤
        Memb * (2 * Real.pi * Br) := by
      refine ((BesselPotentialSpace.toZeroAtInftyCLM (E := ℝ) (F := ℂ) hs1).le_opNorm _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖besselLineDerivCLM s (1 : ℝ) b‖
          ≤ ‖besselLineDerivCLM (E := ℝ) (F := ℂ) s (1 : ℝ)‖ * ‖b‖ :=
            (besselLineDerivCLM s (1 : ℝ)).le_opNorm b
        _ ≤ (2 * Real.pi * ‖(1 : ℝ)‖) * Br := mul_le_mul
            (BesselPotentialSpace.norm_besselLineDerivCLM_le s (1 : ℝ)) hb_bd (norm_nonneg _)
            (by positivity)
        _ = 2 * Real.pi * Br := by simp
    calc |(inner ℂ uε.toLp g).re|
        ≤ (1 / 2) * ‖BesselPotentialSpace.toZeroAtInftyCLM hs1 (besselLineDerivCLM s (1 : ℝ) b)‖ *
            ‖uε.toLp‖ ^ 2 := hibp
      _ ≤ (1 / 2) * (Memb * (2 * Real.pi * Br)) * R ^ 2 := mul_le_mul
          (mul_le_mul_of_nonneg_left hdb (by positivity))
          (pow_le_pow_left₀ (norm_nonneg _) huε_bd 2) (sq_nonneg _) (by positivity)
  have hflux_re : |(inner ℂ (u t).toLp (chMollFlux n hn hs ε hε (u t)).toLp).re| ≤
    Φcomm + Φibp := by
    rw [hflux_eq, Complex.add_re]
    exact (abs_add_le _ _).trans (add_le_add hcomm_re hibp_re)
  have hrhs_re : |(inner ℂ (u t).toLp (chMollRhs n hn hs dir ε hε (u t)).toLp).re| ≤
      Φnl + Φcomm + Φibp := by
    have hlin : inner ℂ (u t).toLp (chMollRhs n hn hs dir ε hε (u t)).toLp =
        (dir : ℂ) * (-inner ℂ (u t).toLp (chMollFlux n hn hs ε hε (u t)).toLp +
          inner ℂ (u t).toLp (chNonlocal n hn hs (u t)).toLp) := by
      rw [chMollRhs_def, BesselPotentialSpace.toLp_smul, BesselPotentialSpace.toLp_add,
        BesselPotentialSpace.toLp_neg, inner_smul_right, inner_add_right, inner_neg_right]
    rw [hlin, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.neg_re, abs_mul]
    calc |dir| * |-(inner ℂ (u t).toLp (chMollFlux n hn hs ε hε (u t)).toLp).re +
            (inner ℂ (u t).toLp (chNonlocal n hn hs (u t)).toLp).re|
        ≤ 1 * (Φcomm + Φibp + Φnl) := mul_le_mul hdir
          ((abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add hflux_re hnl_re))
          (abs_nonneg _) zero_le_one
      _ = Φnl + Φcomm + Φibp := by ring
  have hle := le_abs_self (inner ℂ (u t).toLp (chMollRhs n hn hs dir ε hε (u t)).toLp).re
  dsimp only [Φ]; linarith

/-! ### 5. Uniform-in-`ε` Mollified Existence and Energy Bootstrap -/

private lemma glue_ode_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {u₁ u₂ : ℝ → E} (hmatch : u₁ b = u₂ b)
    (h₁ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt u₁ (f (u₁ t)) (Set.Icc a b) t)
    (h₂ : ∀ t ∈ Set.Icc b c, HasDerivWithinAt u₂ (f (u₂ t)) (Set.Icc b c) t) :
    ∀ t ∈ Set.Icc a c,
      HasDerivWithinAt (fun τ ↦ if τ ≤ b then u₁ τ else u₂ τ)
        (f (if t ≤ b then u₁ t else u₂ t)) (Set.Icc a c) t := by
  let u : ℝ → E := fun τ ↦ if τ ≤ b then u₁ τ else u₂ τ
  have hu_le : ∀ τ ≤ b, u τ = u₁ τ := fun τ hτ ↦ by dsimp only [u]; split_ifs; rfl
  have hu_ge : ∀ τ, b ≤ τ → u τ = u₂ τ := fun τ hτ ↦ by
    dsimp only [u]; split_ifs with h
    · rw [le_antisymm h hτ, hmatch]
    · rfl
  intro t ht
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · have hmem : Set.Icc a b ∈ 𝓝[Set.Icc a c] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Iio b, Iio_mem_nhds hlt, fun x hx ↦ ⟨hx.2.1, hx.1.le⟩⟩
    have hev : u =ᶠ[𝓝[Set.Icc a c] t] u₁ := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with x hx
      exact hu_le x hx.le
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    exact ((h₁ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev
      (hu_le t hlt.le)
  · have hleft : HasDerivWithinAt u (f (u₁ t)) (Set.Icc a t) t :=
      (h₁ t ⟨ht.1, le_rfl⟩).congr (fun x hx ↦ hu_le x hx.2) (hu_le t le_rfl)
    have hright : HasDerivWithinAt u (f (u₁ t)) (Set.Icc t c) t := by
      rw [hmatch]
      exact (h₂ t ⟨le_rfl, ht.2⟩).congr (fun x hx ↦ hu_ge x hx.1) (hu_ge t le_rfl)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, ← Set.Icc_union_Icc_eq_Icc hab hbc]
    exact hleft.union hright
  · have hmem : Set.Icc b c ∈ 𝓝[Set.Icc a c] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Ioi b, Ioi_mem_nhds hgt, fun x hx ↦ ⟨hx.1.le, hx.2.2⟩⟩
    have hev : u =ᶠ[𝓝[Set.Icc a c] t] u₂ := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with x hx
      exact hu_ge x hx.le
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    exact ((h₂ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hev
      (hu_ge t hgt.le)

private lemma energy_bound_on_Icc {s a b Φ : ℝ} (hab : a ≤ b) {u : ℝ → H^{s}(ℝ, ℂ)}
    (hstep : ∀ t ∈ Set.Icc a b,
      ∃ dE : ℝ, HasDerivWithinAt (fun τ ↦ ‖u τ‖ ^ 2) dE (Set.Icc a b) t ∧ dE ≤ Φ) :
    ∀ t ∈ Set.Icc a b, ‖u t‖ ^ 2 ≤ ‖u a‖ ^ 2 + Φ * (t - a) := by
  classical
  let dE : ℝ → ℝ := fun t ↦ if h : t ∈ Set.Icc a b then (hstep t h).choose else 0
  have hdE_eq : ∀ t (ht : t ∈ Set.Icc a b), dE t = (hstep t ht).choose := fun t ht ↦ by
    dsimp only [dE]; split_ifs; rfl
  have hd : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun τ ↦ ‖u τ‖ ^ 2 - Φ * τ) (dE t - Φ) (Set.Icc a b) t := fun t ht ↦ by
    have h1 : HasDerivWithinAt (fun τ ↦ ‖u τ‖ ^ 2) (dE t) (Set.Icc a b) t := by
      rw [hdE_eq t ht]; exact (hstep t ht).choose_spec.1
    have hid : HasDerivWithinAt (fun τ : ℝ ↦ τ) 1 (Set.Icc a b) t :=
      hasDerivWithinAt_id t (Set.Icc a b)
    have h2 : HasDerivWithinAt (fun τ ↦ Φ * τ) Φ (Set.Icc a b) t := by
      simpa only [mul_one] using hid.const_mul Φ
    exact h1.sub h2
  have hnonpos : ∀ t ∈ Set.Ioo a b, dE t - Φ ≤ 0 := fun t ht ↦ by
    have htI : t ∈ Set.Icc a b := Ioo_subset_Icc_self ht
    have hle : dE t ≤ Φ := by rw [hdE_eq t htI]; exact (hstep t htI).choose_spec.2
    linarith
  have hanti := antitoneOn_Icc_of_hasDerivWithinAt_nonpos hd hnonpos
  intro t ht
  have hle := hanti (left_mem_Icc.mpr hab) ht ht.1
  dsimp only at hle
  linarith

private lemma single_picard_step {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    {dir ε R R₁ Mr : ℝ} (hε : 0 < ε) {L : NNReal}
    (hR₁R : R₁ < R) (hMr : 0 ≤ Mr)
    (hbound : ∀ u ∈ Metric.closedBall (0 : H^{s}(ℝ, ℂ)) R, ‖chMollRhs n hn hs dir ε hε u‖ ≤ Mr)
    (hlip : LipschitzOnWith L (chMollRhs n hn hs dir ε hε)
      (Metric.closedBall (0 : H^{s}(ℝ, ℂ)) R))
    {T₀ T₁ : ℝ} (hT₀₁ : T₀ ≤ T₁) (hstep_len : T₁ - T₀ ≤ (R - R₁) / (Mr + 1))
    {u₀ : H^{s}(ℝ, ℂ)} (hu₀ : ‖u₀‖ ≤ R₁) :
    ∃ v : ℝ → H^{s}(ℝ, ℂ),
      v T₀ = u₀ ∧
      (∀ t ∈ Set.Icc T₀ T₁,
        HasDerivWithinAt v (chMollRhs n hn hs dir ε hε (v t)) (Set.Icc T₀ T₁) t) ∧
      (∀ t ∈ Set.Icc T₀ T₁, ‖v t‖ ≤ R) := by
  let a : NNReal := ⟨R - R₁, sub_nonneg.mpr hR₁R.le⟩
  let Mnn : NNReal := ⟨Mr + 1, by linarith⟩
  have hsub : Metric.closedBall u₀ a ⊆ Metric.closedBall (0 : H^{s}(ℝ, ℂ)) R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖x‖ = ‖(x - u₀) + u₀‖ := by abel_nf
      _ ≤ ‖x - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ ≤ (R - R₁) + R₁ := add_le_add hx hu₀
      _ = R := by ring
  have hpl : IsPicardLindelof (fun _ ↦ chMollRhs n hn hs dir ε hε)
      (tmin := T₀) (tmax := T₁) ⟨T₀, left_mem_Icc.mpr hT₀₁⟩ u₀ a 0 Mnn L :=
    IsPicardLindelof.of_time_independent
      (fun x hx ↦ (hbound x (hsub hx)).trans (by change Mr ≤ Mr + 1; linarith))
      (hlip.mono hsub)
      (by
        change (Mr + 1) * max (T₁ - T₀) (T₀ - T₀) ≤ (R - R₁) - 0
        rw [sub_self, sub_zero, max_eq_left (sub_nonneg.mpr hT₀₁)]
        exact (le_div_iff₀' (by linarith : (0 : ℝ) < Mr + 1)).mp hstep_len)
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (Metric.mem_closedBall_self le_rfl)
  refine ⟨α.compProj,
    by rw [ODE.FunSpace.compProj_of_mem (left_mem_Icc.mpr hT₀₁), ← hα, ODE.FunSpace.next_apply₀],
    fun t ht ↦ ?_, fun t _ ↦ ?_⟩
  · have hder := ODE.hasDerivWithinAt_picard_Icc (left_mem_Icc.mpr hT₀₁)
      hpl.continuousOn_uncurry α.continuous_compProj.continuousOn
      (fun _ _ ↦ α.compProj_mem_closedBall hpl.mul_max_le) u₀ ht
    refine hder.congr_of_mem (fun t' ht' ↦ ?_) ht
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  · have hmem : α.compProj t ∈ Metric.closedBall (0 : H^{s}(ℝ, ℂ)) R :=
      hsub (α.compProj_mem_closedBall hpl.mul_max_le)
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem

/-- **Uniform-in-`ε` mollified Camassa–Holm existence and `H^s` energy bootstrap**:
for `1 ≤ n`, `3 / 2 < s`, `|dir| ≤ 1`, and conjugation-invariant initial data `U₀ ∈ H^{s}(ℝ, ℂ)`,
there exist `R > 0`, `Φ > 0`, and `T_unif > 0` independent of `ε` such that for every `ε > 0`
the mollified ODE admits a conjugation-invariant solution on `[0, T_unif]` obeying the uniform
ball bound `‖u t‖ ≤ R` and energy inequality `‖u t‖ ^ 2 ≤ ‖U₀‖ ^ 2 + Φ * t`. -/
theorem exists_ch_mollified_solution {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 3 / 2 < s)
    {dir : ℝ} (hdir : |dir| ≤ 1) {U₀ : H^{s}(ℝ, ℂ)}
    (hU₀ : TauCeti.besselConj (by linarith) U₀ = U₀) :
    ∃ (R Φ T_unif : ℝ), 0 < R ∧ 0 < Φ ∧ 0 < T_unif ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ∃ u : ℝ → H^{s}(ℝ, ℂ),
        u 0 = U₀ ∧
        ContinuousOn u (Set.Icc 0 T_unif) ∧
        (∀ t ∈ Set.Icc 0 T_unif,
          HasDerivWithinAt u (chMollRhs n hn hs dir ε hε (u t)) (Set.Icc 0 T_unif) t) ∧
        (∀ t ∈ Set.Icc 0 T_unif, ‖u t‖ ≤ R) ∧
        (∀ t ∈ Set.Icc 0 T_unif, ‖u t‖ ^ 2 ≤ ‖U₀‖ ^ 2 + Φ * t) ∧
        (∀ t ∈ Set.Icc 0 T_unif, TauCeti.besselConj (by linarith) (u t) = u t) := by
  set Rsq : ℝ := 2 * (‖U₀‖ ^ 2 + 1)
  have hRsq_pos : 0 < Rsq := by positivity
  set R : ℝ := Real.sqrt Rsq
  set R₁ : ℝ := Real.sqrt (Rsq / 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hRsq_pos
  have hR₁R : R₁ < R := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hR₁_sq : R₁ ^ 2 = ‖U₀‖ ^ 2 + 1 := by
    rw [Real.sq_sqrt (by positivity)]; dsimp only [Rsq]; ring
  obtain ⟨Φ, hΦ_pos, hΦ⟩ := exists_ch_mollified_hs_energy_deriv_le hn hs hR_pos.le
  set T_unif : ℝ := (Rsq / 2 - ‖U₀‖ ^ 2) / (2 * Φ)
  have hT_pos : 0 < T_unif := by
    have hnum : 0 < Rsq / 2 - ‖U₀‖ ^ 2 := by dsimp only [Rsq]; linarith
    exact div_pos hnum (by positivity)
  refine ⟨R, Φ, T_unif, hR_pos, hΦ_pos, hT_pos, fun ε hε ↦ ?_⟩
  obtain ⟨Mr, L, hMr0, hbound, hlip⟩ := exists_lipschitzOn_chMollRhs hn hs dir hε hR_pos.le
  set δ : ℝ := (R - R₁) / (Mr + 1)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hR₁R) (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T_unif / δ)
  set N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set h : ℝ := T_unif / (N : ℝ)
  have hh_pos : 0 < h := div_pos hT_pos hN_pos
  have hh_le_δ : h ≤ δ := by
    rw [div_le_iff₀ hN_pos]
    have h1 : T_unif < δ * (N₀ : ℝ) := by
      have := (div_lt_iff₀ hδ_pos).mp hN₀; linarith
    have h2 : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N₀
    nlinarith
  have hstep_ind : ∀ k : ℕ, k ≤ N →
      ∃ u : ℝ → H^{s}(ℝ, ℂ),
        u 0 = U₀ ∧
        (∀ t ∈ Set.Icc 0 ((k : ℝ) * h),
          HasDerivWithinAt u (chMollRhs n hn hs dir ε hε (u t))
            (Set.Icc 0 ((k : ℝ) * h)) t) ∧
        (∀ t ∈ Set.Icc 0 ((k : ℝ) * h), ‖u t‖ ≤ R) ∧
        (∀ t ∈ Set.Icc 0 ((k : ℝ) * h), ‖u t‖ ^ 2 ≤ ‖U₀‖ ^ 2 + Φ * t) ∧
        (∀ t ∈ Set.Icc 0 ((k : ℝ) * h), TauCeti.besselConj (by linarith) (u t) = u t) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ U₀, rfl, ?_, ?_, ?_, ?_⟩
      · intro t ht
        simp only [Nat.cast_zero, zero_mul, Set.Icc_self, Set.mem_singleton_iff] at ht ⊢
        subst ht
        rw [HasDerivWithinAt, hasDerivAtFilter_iff_isLittleO]
        simp [nhdsWithin_singleton]
      · intro _ _
        have hsq : ‖U₀‖ ^ 2 ≤ R ^ 2 := by
          rw [Real.sq_sqrt hRsq_pos.le]; dsimp only [Rsq]; nlinarith [sq_nonneg ‖U₀‖]
        nlinarith [norm_nonneg U₀]
      · intro t ht
        simp only [Nat.cast_zero, zero_mul, Set.Icc_self, Set.mem_singleton_iff] at ht
        subst ht; linarith
      · intro _ _; exact hU₀
    | succ k ih =>
      intro hkN
      obtain ⟨u₁, hu₁0, hu₁d, hu₁bd, hu₁E, hu₁conj⟩ := ih (Nat.le_of_succ_le hkN)
      set T₀ : ℝ := (k : ℝ) * h
      set T₁ : ℝ := ((k + 1 : ℕ) : ℝ) * h
      have h0T₀ : 0 ≤ T₀ := by positivity
      have hT₀T₁ : T₀ ≤ T₁ := by
        dsimp only [T₀, T₁]; push_cast; linarith
      have hT₀_le : T₀ ≤ T_unif := by
        have hk : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_succ_le hkN
        calc T₀ = (k : ℝ) * (T_unif / (N : ℝ)) := rfl
          _ ≤ (N : ℝ) * (T_unif / (N : ℝ)) := mul_le_mul_of_nonneg_right hk (by positivity)
          _ = T_unif := mul_div_cancel₀ T_unif hN_pos.ne'
      have hu₁T₀_le_R₁ : ‖u₁ T₀‖ ≤ R₁ := by
        have hE := hu₁E T₀ ⟨h0T₀, le_rfl⟩
        have hΦT : Φ * T₀ ≤ Φ * T_unif := mul_le_mul_of_nonneg_left hT₀_le hΦ_pos.le
        have hle_sq : ‖u₁ T₀‖ ^ 2 ≤ R₁ ^ 2 := by
          rw [hR₁_sq]
          have hTval : Φ * T_unif = (1 : ℝ) / 2 := by
            dsimp only [T_unif, Rsq]; field_simp [hΦ_pos.ne']; ring
          linarith
        nlinarith [norm_nonneg (u₁ T₀), Real.sqrt_nonneg (Rsq / 2)]
      have hlen : T₁ - T₀ ≤ δ := by
        have heq : T₁ - T₀ = h := by dsimp only [T₀, T₁]; push_cast; ring
        rw [heq]; exact hh_le_δ
      obtain ⟨u₂, hu₂0, hu₂d, hu₂bd⟩ :=
        single_picard_step hn hs hε hR₁R hMr0 hbound hlip hT₀T₁ hlen hu₁T₀_le_R₁
      have hu₂conj : ∀ t ∈ Set.Icc T₀ T₁, TauCeti.besselConj (by linarith) (u₂ t) = u₂ t :=
        besselConj_eq_of_mollified_ode hn hs hε hT₀T₁ hR_pos.le hu₂d hu₂bd
          (by rw [hu₂0]; exact hu₁conj T₀ ⟨h0T₀, le_rfl⟩)
      have hu₂E : ∀ t ∈ Set.Icc T₀ T₁, ‖u₂ t‖ ^ 2 ≤ ‖u₁ T₀‖ ^ 2 + Φ * (t - T₀) := by
        have hloc := energy_bound_on_Icc hT₀T₁ (u := u₂) (Φ := Φ)
          (fun t ht ↦ hΦ hdir hε (hu₂d t ht) (hu₂bd t ht) (hu₂conj t ht))
        intro t ht; simpa only [hu₂0] using hloc t ht
      refine ⟨fun τ ↦ if τ ≤ T₀ then u₁ τ else u₂ τ, by simp [h0T₀, hu₁0],
        glue_ode_Icc h0T₀ hT₀T₁ hu₂0.symm hu₁d hu₂d, ?_, ?_, ?_⟩
      · intro t ht; dsimp only
        split_ifs with hle
        · exact hu₁bd t ⟨ht.1, hle⟩
        · exact hu₂bd t ⟨le_of_not_ge hle, ht.2⟩
      · intro t ht; dsimp only
        split_ifs with hle
        · exact hu₁E t ⟨ht.1, hle⟩
        · have h1 := hu₁E T₀ ⟨h0T₀, le_rfl⟩
          have h2 := hu₂E t ⟨le_of_not_ge hle, ht.2⟩
          linarith
      · intro t ht; dsimp only
        split_ifs with hle
        · exact hu₁conj t ⟨ht.1, hle⟩
        · exact hu₂conj t ⟨le_of_not_ge hle, ht.2⟩
  obtain ⟨u, hu0, hud, hubd, huE, huconj⟩ := hstep_ind N le_rfl
  have hNT : (N : ℝ) * h = T_unif := mul_div_cancel₀ T_unif hN_pos.ne'
  rw [hNT] at hud hubd huE huconj
  exact ⟨u, hu0, fun t ht ↦ (hud t ht).continuousWithinAt, hud, hubd, huE, huconj⟩

end PaperLib.CamassaHolm
