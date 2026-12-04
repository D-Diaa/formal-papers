module

public import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicSolutionDecay
import Mathlib.Analysis.Calculus.ParametricIntegral
import PaperLib.Analysis.Matrix.NormInterop.EuclideanWithLpNormBridge

/-!
# Forward-Backward Duality and `L¹₁` A Priori Bounds for Regularized Parabolic Flows

This module establishes the `ε`-independent and `L_y`-independent backward `L^∞` estimates,
forward–backward duality pairing, `L¹₁` a priori and initial-data stability bounds, and reusable
`L²` / `H¹` differentiation, flux decay, and double integration-by-parts helpers for classical
rapidly decaying forward solutions `DecayingForwardSolution` and bracket-growing backward
solutions `BracketBackwardSolution`.

## Main declarations

* `PaperLib.Analysis.ParabolicCauchyRegularity.BracketBackwardSolution.abs_v_le`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.BracketBackwardSolution.abs_psi_le`: explicit
  `ε`-independent and `L_y`-independent backward `L^∞` and bracket-weighted pointwise bounds.
* `PaperLib.Analysis.ParabolicCauchyRegularity.DecayingForwardSolution.duality_pairing`:
  forward–backward duality identity `∫ u(t', x) ⟨x⟩ F(x) dx = ∫ g(x) ψ(t₀, x) dx`.
* `DecayingForwardSolution.integral_japaneseBracket_abs_le` and
  `DecayingForwardSolution.integral_japaneseBracket_abs_sub_le`
  (in `PaperLib.Analysis.ParabolicCauchyRegularity`): `ε`-independent and `L_y`-independent
  `L¹₁` a priori and initial-data difference bounds.
* `PaperLib.Analysis.ParabolicCauchyRegularity.sq_abs_le_rpow_of_decay`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.continuousOn_integral_sq_of_decay`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.continuousOn_and_hasDerivAt_integral_sq_of_decay`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.continuous_ut`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.continuous_dkt`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.continuous_partialDeriv_partialDeriv_u`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.flux_contDiff_and_decay`,
  `PaperLib.Analysis.ParabolicCauchyRegularity.integral_partialDeriv_partialDeriv_mul_div_eq`:
  reusable `L²` / `H¹` energy differentiation, continuity, spatial flux decay, and double-IBP
  helpers.
-/

open scoped Topology NNReal ContDiff
open MeasureTheory Filter Set TauCeti TauCeti.PDE TauCeti.ParabolicSpaceTime
  TauCeti.ParabolicC2HolderSpace
open PaperLib.Analysis.SpecialFunctions PaperLib.PDE

namespace PaperLib.Analysis.ParabolicCauchyRegularity

public section

/-! ### 1. Explicit `ε`-independent backward `L^∞` bound -/

section BackwardLinfty

/-- Explicit `ε`-independent and `L_y`-independent `L^∞` bound on the weighted backward solution
`bsol.v` over `[t₀, t₁] × ℝ^d`. -/
theorem BracketBackwardSolution.abs_v_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (bsol : BracketBackwardSolution A y hε ht F)
    {M_F : ℝ} (hF_bd : ∀ x, |F x| ≤ M_F)
    (p : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁) :
    |bsol.v p| ≤
      Real.exp ((d : ℝ) ^ 2 * (3 * Lam + C_A) * (t₁ - slabTime p)) * M_F := by
  let b_w := euclideanWeightedFirstOrderCoeff bsol.coeffs.a bsol.coeffs.b
    (dLogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1)
  let c_w := euclideanWeightedZerothOrderCoeff bsol.coeffs.a bsol.coeffs.b 0
    (dLogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1)
    (d2LogJapaneseBracketHolder (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) 1)
  have ha_nonneg : ∀ (q : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁)
      (ξ : EuclideanSpace ℝ (Fin d)),
      0 ≤ (Matrix.of fun i j ↦ bsol.coeffs.a i j q).toQuadraticForm' ξ := fun q ξ ↦ by
    have heq : (Matrix.of fun i j ↦ bsol.coeffs.a i j q) =
        mollifyDiffusion (mollifierBump d hε) (A (y (slabTime q))) q.1.space := by
      ext i j
      rw [Matrix.of_apply, mollifyDiffusion_apply, ← bsol.coeffs.a_eq, slabMk_space_slabTime]
    rw [heq, EuclideanSpace.WithLpInterop.toQuadraticForm'_eq_inner_toEuclideanLin]
    exact le_trans (mul_nonneg hB.lam_pos.le (sq_nonneg ‖ξ‖))
      (hB.mollifyDiffusion_elliptic (mollifierBump d hε) (hyK _ (slabTime q).2) _ ξ).1
  have hLam0 : 0 ≤ Lam := (lt_of_lt_of_le hB.lam_pos hB.lam_le_Lam).le
  have hc_le : ∀ q : slab (E := EuclideanSpace ℝ (Fin d)) t₀ t₁,
      c_w q ≤ (d : ℝ) ^ 2 * (3 * Lam + C_A) := fun q ↦ by
    let x := q.1.space
    let t := slabTime q
    have hq_eq : q = slabMk x t := (slabMk_space_slabTime q).symm
    have ha_bd : ∀ i j, |bsol.coeffs.a i j q| ≤ Lam := fun i j ↦ by
      rw [hq_eq, bsol.coeffs.a_eq]
      exact hB.mollifyDiffusionEntry_abs_le (mollifierBump d hε) (hyK t t.2) i j x
    have hb_bd : ∀ j, |bsol.coeffs.b j q| ≤ (d : ℝ) * C_A := fun j ↦ by
      rw [hq_eq, bsol.coeffs.b_eq]
      calc |∑ i : Fin d,
              fderiv ℝ (mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j) x
                (EuclideanSpace.single i 1)|
          ≤ ∑ i : Fin d,
              |fderiv ℝ (mollifyDiffusionEntry (mollifierBump d hε) (A (y t)) i j) x
                (EuclideanSpace.single i 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, C_A := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simpa using hB.mollifyDiffusionEntry_abs_fderiv_le (mollifierBump d hε) (hyK t t.2)
              i j x (EuclideanSpace.single i 1)
        _ = (d : ℝ) * C_A := by simp [Finset.sum_const]
    have hd1 : ∀ i, |dLogJapaneseBracket 1 i x| ≤ 1 := fun i ↦ by
      simpa using PaperLib.Analysis.SpecialFunctions.abs_dLogJapaneseBracket_le 1 i x
    have hd2 : ∀ i j, |d2LogJapaneseBracket 1 i j x| ≤ 2 := fun i j ↦ by
      simpa using PaperLib.Analysis.SpecialFunctions.abs_d2LogJapaneseBracket_le 1 i j x
    have hs1 : ∑ i : Fin d, ∑ j : Fin d, bsol.coeffs.a i j q *
        (d2LogJapaneseBracket 1 i j x +
          dLogJapaneseBracket 1 i x *
            dLogJapaneseBracket 1 j x) ≤ (d : ℝ) ^ 2 * (3 * Lam) := by
      calc ∑ i : Fin d, ∑ j : Fin d, bsol.coeffs.a i j q *
            (d2LogJapaneseBracket 1 i j x +
              dLogJapaneseBracket 1 i x *
                dLogJapaneseBracket 1 j x)
          ≤ ∑ _i : Fin d, ∑ _j : Fin d, 3 * Lam := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            refine (le_abs_self _).trans ?_
            rw [abs_mul]
            have hprod : |dLogJapaneseBracket 1 i x *
                dLogJapaneseBracket 1 j x| ≤ 1 := by
              rw [abs_mul]
              simpa using mul_le_mul (hd1 i) (hd1 j) (abs_nonneg _) zero_le_one
            have hsum : |d2LogJapaneseBracket 1 i j x +
                dLogJapaneseBracket 1 i x *
                  dLogJapaneseBracket 1 j x| ≤ 3 :=
              (abs_add_le _ _).trans (by linarith [hd2 i j])
            have hmul := mul_le_mul (ha_bd i j) hsum (abs_nonneg _) hLam0
            linarith
        _ = (d : ℝ) ^ 2 * (3 * Lam) := by simp [Finset.sum_const]; ring
    have hs2 : ∑ i : Fin d, bsol.coeffs.b i q * dLogJapaneseBracket 1 i x ≤
        (d : ℝ) ^ 2 * C_A := by
      calc ∑ i : Fin d, bsol.coeffs.b i q * dLogJapaneseBracket 1 i x
          ≤ ∑ _i : Fin d, (d : ℝ) * C_A := by
            refine Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans ?_
            rw [abs_mul]
            simpa using mul_le_mul (hb_bd i) (hd1 i) (abs_nonneg _)
              (mul_nonneg (Nat.cast_nonneg d) hB.C_A_nonneg)
        _ = (d : ℝ) ^ 2 * C_A := by simp [Finset.sum_const]; ring
    have hcw : c_w q = ∑ i : Fin d, ∑ j : Fin d, bsol.coeffs.a i j q *
          (d2LogJapaneseBracket 1 i j x +
            dLogJapaneseBracket 1 i x *
              dLogJapaneseBracket 1 j x) +
        ∑ i : Fin d, bsol.coeffs.b i q * dLogJapaneseBracket 1 i x := by
      simp [c_w, x, euclideanWeightedZerothOrderCoeff_apply]
    rw [hcw]; linarith
  have hγ : 0 ≤ (d : ℝ) ^ 2 * (3 * Lam + C_A) := by
    have := hB.C_A_nonneg; positivity
  have hbd := abs_le_exp_mul_mul_add_mul_of_abs_euclideanBackwardParabolicOperatorL_le
    (b := b_w) (c := c_w) (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) ha_nonneg hc_le hγ (M := M_F) (K := 0)
    bsol.v
    (fun q ↦ by rw [bsol.v_pde, HolderSpace.zero_apply, abs_zero])
    (fun x ↦ by rw [bsol.v_term]; exact hF_bd x) p
  simpa using hbd

/-- Explicit `ε`-independent and `L_y`-independent bracket-weighted pointwise bound on
`bsol.psi s x = ⟨x⟩ bsol.v(s, x)` for `s ∈ [t₀, t₁]`. -/
theorem BracketBackwardSolution.abs_psi_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (bsol : BracketBackwardSolution A y hε ht F)
    {M_F : ℝ} (hF_bd : ∀ x, |F x| ≤ M_F)
    {s : ℝ} (hs : s ∈ Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin d)) :
    |bsol.psi s x| ≤
      Real.exp ((d : ℝ) ^ 2 * (3 * Lam + C_A) * (t₁ - s)) * M_F * japaneseBracket x := by
  rw [bsol.psi_apply, projIcc_of_mem ht.le hs, abs_mul,
    abs_of_nonneg (japaneseBracket_nonneg x), mul_comm (japaneseBracket x)]
  refine mul_le_mul_of_nonneg_right ?_ (japaneseBracket_nonneg x)
  simpa [slabTime_slabMk] using bsol.abs_v_le hB hyK hF_bd (slabMk x ⟨s, hs⟩)

end BackwardLinfty

/-! ### 2. Forward–backward duality and `L¹₁` a priori / difference bounds -/

section DualityAndL1

/-- Forward–backward duality pairing relating a decaying forward solution `sol` at `t' ∈ (t₀, t₁]`
against terminal data `⟨x⟩ F(x)` to its initial datum `g` paired with `bsol.psi t₀`. -/
theorem DecayingForwardSolution.duality_pairing {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (sol : DecayingForwardSolution A y hε ht g)
    {t' : ℝ} (ht' : t₀ < t') (ht'le : t' ≤ t₁)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (bsol : BracketBackwardSolution A y hε ht' F) :
    ∫ x, sol.u t' x * (japaneseBracket x * F x) = ∫ x, g x * bsol.psi t₀ x := by
  obtain ⟨Cu, hCu, hbu⟩ := sol.exists_decay_bound
  obtain ⟨Cp, hCp, hbp⟩ := bsol.exists_growth_bound
  have hbr_mul : ∀ x : EuclideanSpace ℝ (Fin d),
      japaneseBracket x ^ (-((d : ℝ) + 3)) * japaneseBracket x =
        japaneseBracket x ^ (-((d : ℝ) + 2)) := fun x ↦ by
    conv_lhs => arg 2; rw [← Real.rpow_one (japaneseBracket x)]
    rw [← Real.rpow_add (japaneseBracket_pos x)]; congr 1; ring
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
    (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul (Cu * Cp)
  have hprod_le : ∀ {a b : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      |a| ≤ Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) → |b| ≤ Cp * japaneseBracket x →
      ‖a * b‖ ≤ Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2)) := fun {a b x} ha hb ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    calc |a| * |b| ≤ (Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) * (Cp * japaneseBracket x) :=
          mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hCu (Real.rpow_nonneg
            (japaneseBracket_nonneg x) _))
      _ = Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2)) := by rw [← hbr_mul x]; ring
  let Φ : ℝ → ℝ := fun s ↦ ∫ x, sol.u s x * bsol.psi s x
  have hΦ_cont : ContinuousOn Φ (Icc t₀ t') := by
    refine continuousOn_of_dominated
      (fun s _ ↦ ((sol.contDiff_u s).continuous.mul (bsol.contDiff_psi s).continuous
        ).aestronglyMeasurable)
      (fun s hs ↦ Eventually.of_forall fun x ↦
        hprod_le (hbu s ⟨hs.1, hs.2.trans ht'le⟩ x).1 (hbp s hs x).1)
      hdom
      (Eventually.of_forall fun x ↦
        ((sol.continuous_time_fields x).1.mul (bsol.continuous_time_fields x).1).continuousOn)
  have hΦ_deriv : ∀ s ∈ Ioo t₀ t', HasDerivAt Φ 0 s := fun s hs ↦ by
    have hs_icc' : s ∈ Icc t₀ t' := Ioo_subset_Icc_self hs
    have hs_icc : s ∈ Icc t₀ t₁ := ⟨hs_icc'.1, hs_icc'.2.trans ht'le⟩
    have hs_oo : s ∈ Ioo t₀ t₁ := ⟨hs.1, lt_of_lt_of_le hs.2 ht'le⟩
    have hdom2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (2 * (Cu * Cp)) * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
      (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul _
    have hmeas_d : AEStronglyMeasurable
        (fun x ↦ sol.ut s x * bsol.psi s x + sol.u s x * bsol.psit s x) volume := by
      have hut_c : Continuous (sol.ut s) := by
        have heq : sol.ut s = fun x ↦ japaneseBracket x ^ (-((d : ℝ) + 3)) *
            timeDerivL sol.v (slabMk x (projIcc t₀ t₁ ht.le s)) := funext fun x ↦ sol.ut_apply s x
        rw [heq]
        exact (continuous_japaneseBracket_rpow _).mul
          ((timeDerivL sol.v).continuous.comp
            (continuous_slabMk.comp (continuous_id.prodMk continuous_const)))
      have hpt_c : Continuous (bsol.psit s) := by
        have heq : bsol.psit s = fun x ↦ japaneseBracket x *
            timeDerivL bsol.v (slabMk x (projIcc t₀ t' ht'.le s)) :=
          funext fun x ↦ bsol.psit_apply s x
        rw [heq]
        exact continuous_japaneseBracket.mul
          ((timeDerivL bsol.v).continuous.comp
            (continuous_slabMk.comp (continuous_id.prodMk continuous_const)))
      exact ((hut_c.mul (bsol.contDiff_psi s).continuous).add
        ((sol.contDiff_u s).continuous.mul hpt_c)).aestronglyMeasurable
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds hs.1 hs.2)
      (Eventually.of_forall fun τ ↦
        ((sol.contDiff_u τ).continuous.mul (bsol.contDiff_psi τ).continuous).aestronglyMeasurable)
      (hdom.mono' ((sol.contDiff_u s).continuous.mul
          (bsol.contDiff_psi s).continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hprod_le (hbu s hs_icc x).1 (hbp s hs_icc' x).1))
      hmeas_d
      (Eventually.of_forall fun x τ hτ ↦ by
        have hτ' := Ioo_subset_Icc_self hτ
        have hτ1 : τ ∈ Icc t₀ t₁ := ⟨hτ'.1, hτ'.2.trans ht'le⟩
        have h1 := hprod_le (hbu τ hτ1 x).2.1 (hbp τ hτ' x).1
        have h2 := hprod_le (hbu τ hτ1 x).1 (hbp τ hτ' x).2.1
        calc ‖sol.ut τ x * bsol.psi τ x + sol.u τ x * bsol.psit τ x‖
            ≤ ‖sol.ut τ x * bsol.psi τ x‖ + ‖sol.u τ x * bsol.psit τ x‖ := norm_add_le _ _
          _ ≤ 2 * (Cu * Cp) * japaneseBracket x ^ (-((d : ℝ) + 2)) := by linarith)
      hdom2
      (Eventually.of_forall fun x τ hτ ↦ by
        have hτ1 : τ ∈ Ioo t₀ t₁ := ⟨hτ.1, lt_of_lt_of_le hτ.2 ht'le⟩
        have hmul := (sol.hasDerivAt_u x hτ1).mul (bsol.hasDerivAt_psi x hτ)
        exact hmul.congr_deriv (by ring))).2
    refine hd.congr_deriv ?_
    have hys : y s ∈ K := hyK s hs_icc
    have hLam0 : 0 ≤ Lam := (lt_of_lt_of_le hB.lam_pos hB.lam_le_Lam).le
    have hM0 : 0 ≤ (d : ℝ) * (Lam + C_A) * Cu * Cp := by
      have := hB.C_A_nonneg; positivity
    have hdomA : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ((d : ℝ) * (Lam + C_A) * Cu * Cp) * japaneseBracket x ^ (-((d : ℝ) + 2))) volume :=
      (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 2) (by linarith)).const_mul _
    have hA_cd : ∀ i j,
        ContDiff ℝ ∞ (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) := fun i j ↦
      hB.mollifyDiffusionEntry_contDiff (mollifierBump d hε) hys i j
    have hA_bd : ∀ i j x,
        |mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x| ≤ Lam := fun i j x ↦
      hB.mollifyDiffusionEntry_abs_le (mollifierBump d hε) hys i j x
    have hdA_bd : ∀ i j k x,
        |partialDeriv k (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x| ≤ C_A :=
      fun i j k x ↦ by
        rw [partialDeriv_apply]
        simpa using hB.mollifyDiffusionEntry_abs_fderiv_le (mollifierBump d hε) hys i j x
          (EuclideanSpace.single k 1)
    have hpd_psi_cont : ∀ i, Continuous (partialDeriv i (bsol.psi s)) := fun i ↦ by
      have hfn : partialDeriv i (bsol.psi s) =
          fun x ↦ fderiv ℝ (bsol.psi s) x (EuclideanSpace.single i 1) :=
        funext fun x ↦ partialDeriv_apply i (bsol.psi s) x
      rw [hfn]
      exact ((bsol.contDiff_psi s).continuous_fderiv (by simp)).clm_apply continuous_const
    have hpd_psi_diff : ∀ i x, DifferentiableAt ℝ (partialDeriv i (bsol.psi s)) x := fun i x ↦ by
      have hfn : partialDeriv i (bsol.psi s) =
          fun w ↦ fderiv ℝ (bsol.psi s) w (EuclideanSpace.single i 1) :=
        funext fun w ↦ partialDeriv_apply i (bsol.psi s) w
      rw [hfn]
      exact (((bsol.contDiff_psi s).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiff_const).differentiable one_ne_zero x
    let Fu : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
      ∑ j : Fin d,
        mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x * partialDeriv j (sol.u s) x
    let Fp : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦
      ∑ i : Fin d,
        mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i x * partialDeriv i (bsol.psi s) x
    have hFu_diff : ∀ i x, DifferentiableAt ℝ (Fu i) x := fun i x ↦
      DifferentiableAt.fun_sum fun j _ ↦
        ((hA_cd i j).differentiable (by simp) x).mul
          ((sol.contDiff_partialDeriv_u j s).differentiable (by simp) x)
    have hFp_diff : ∀ j x, DifferentiableAt ℝ (Fp j) x := fun j x ↦
      DifferentiableAt.fun_sum fun i _ ↦
        ((hA_cd j i).differentiable (by simp) x).mul (hpd_psi_diff i x)
    have hFu_cont : ∀ i, Continuous (Fu i) := fun i ↦
      continuous_finsetSum _ fun j _ ↦
        (hA_cd i j).continuous.mul (sol.contDiff_partialDeriv_u j s).continuous
    have hFp_cont : ∀ j, Continuous (Fp j) := fun j ↦
      continuous_finsetSum _ fun i _ ↦ (hA_cd j i).continuous.mul (hpd_psi_cont i)
    have hdFu_eq : ∀ i x, partialDeriv i (Fu i) x =
        ∑ j : Fin d, (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
            partialDeriv i (partialDeriv j (sol.u s)) x +
          partialDeriv i (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
            partialDeriv j (sol.u s) x) := fun i x ↦ by
      have hs_eq := partialDeriv_sum Finset.univ i
        (f := fun j w ↦
          mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j w * partialDeriv j (sol.u s) w)
        (x := x) fun j _ ↦
        ((hA_cd i j).differentiable (by simp) x).mul
          ((sol.contDiff_partialDeriv_u j s).differentiable (by simp) x)
      rw [show partialDeriv i (Fu i) x = _ from hs_eq]
      refine Finset.sum_congr rfl fun j _ ↦
        partialDeriv_mul i ((hA_cd i j).differentiable (by simp) x)
          ((sol.contDiff_partialDeriv_u j s).differentiable (by simp) x)
    have hdFp_eq : ∀ j x, partialDeriv j (Fp j) x =
        ∑ i : Fin d, (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i x *
            partialDeriv j (partialDeriv i (bsol.psi s)) x +
          partialDeriv j (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i) x *
            partialDeriv i (bsol.psi s) x) := fun j x ↦ by
      have hs_eq := partialDeriv_sum Finset.univ j
        (f := fun i w ↦
          mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i w *
            partialDeriv i (bsol.psi s) w)
        (x := x) fun i _ ↦
        ((hA_cd j i).differentiable (by simp) x).mul (hpd_psi_diff i x)
      rw [show partialDeriv j (Fp j) x = _ from hs_eq]
      refine Finset.sum_congr rfl fun i _ ↦
        partialDeriv_mul j ((hA_cd j i).differentiable (by simp) x) (hpd_psi_diff i x)
    have hdFu_cont : ∀ i, Continuous (partialDeriv i (Fu i)) := fun i ↦ by
      have heq : partialDeriv i (Fu i) = fun x ↦
          ∑ j : Fin d, (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
              partialDeriv i (partialDeriv j (sol.u s)) x +
            partialDeriv i (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
              partialDeriv j (sol.u s) x) := funext (hdFu_eq i)
      rw [heq]
      refine continuous_finsetSum _ fun j _ ↦ ?_
      have h1 : Continuous (partialDeriv i (partialDeriv j (sol.u s))) := by
        have hfn : partialDeriv i (partialDeriv j (sol.u s)) =
            fun x ↦ fderiv ℝ (partialDeriv j (sol.u s)) x (EuclideanSpace.single i 1) :=
          funext fun x ↦ partialDeriv_apply i _ x
        rw [hfn]
        exact ((sol.contDiff_partialDeriv_u j s).continuous_fderiv (by simp)).clm_apply
          continuous_const
      have h2 :
          Continuous (partialDeriv i (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j)) :=
        by
        have hfn : partialDeriv i (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) =
            fun x ↦ fderiv ℝ (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x
              (EuclideanSpace.single i 1) :=
          funext fun x ↦ partialDeriv_apply i _ x
        rw [hfn]
        exact ((hA_cd i j).continuous_fderiv (by simp)).clm_apply continuous_const
      exact ((hA_cd i j).continuous.mul h1).add
        (h2.mul (sol.contDiff_partialDeriv_u j s).continuous)
    have hdFp_cont : ∀ j, Continuous (partialDeriv j (Fp j)) := fun j ↦ by
      have heq : partialDeriv j (Fp j) = fun x ↦
          ∑ i : Fin d, (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i x *
              partialDeriv j (partialDeriv i (bsol.psi s)) x +
            partialDeriv j (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i) x *
              partialDeriv i (bsol.psi s) x) := funext (hdFp_eq j)
      rw [heq]
      refine continuous_finsetSum _ fun i _ ↦ ?_
      have h1 : Continuous (partialDeriv j (partialDeriv i (bsol.psi s))) := by
        have hfn : partialDeriv j (partialDeriv i (bsol.psi s)) =
            fun x ↦ fderiv ℝ (fderiv ℝ (bsol.psi s)) x (EuclideanSpace.single j 1)
              (EuclideanSpace.single i 1) :=
          funext fun x ↦ partialDeriv_eq_fderiv_fderiv (bsol.contDiff_psi s) j i x
        rw [hfn]
        exact (((((bsol.contDiff_psi s).fderiv_right (m := 1) (by norm_num)).continuous_fderiv
          one_ne_zero).clm_apply continuous_const).clm_apply continuous_const)
      have h2 :
          Continuous (partialDeriv j (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i)) :=
        by
        have hfn : partialDeriv j (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i) =
            fun x ↦ fderiv ℝ (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i) x
              (EuclideanSpace.single j 1) :=
          funext fun x ↦ partialDeriv_apply j _ x
        rw [hfn]
        exact ((hA_cd j i).continuous_fderiv (by simp)).clm_apply continuous_const
      exact ((hA_cd j i).continuous.mul h1).add (h2.mul (hpd_psi_cont i))
    have hFu_bd : ∀ i x, |Fu i x| ≤ (d : ℝ) * Lam * Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) :=
      fun i x ↦ by
        calc |Fu i x|
            ≤ ∑ j : Fin d,
                |mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
                  partialDeriv j (sol.u s) x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin d, Lam * (Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul (hA_bd i j x) ((hbu s hs_icc x).2.2.1 j) (abs_nonneg _) hLam0
          _ = (d : ℝ) * Lam * Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) := by
              simp [Finset.sum_const]; ring
    have hdFu_bd : ∀ i x, |partialDeriv i (Fu i) x| ≤
        (d : ℝ) * (Lam + C_A) * Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) := fun i x ↦ by
      rw [hdFu_eq i x]
      calc _ ≤ ∑ j : Fin d, |mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
                partialDeriv i (partialDeriv j (sol.u s)) x +
              partialDeriv i (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
                partialDeriv j (sol.u s) x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, (Lam + C_A) * (Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) := by
            refine Finset.sum_le_sum fun j _ ↦ (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            have h1 := mul_le_mul (hA_bd i j x) ((hbu s hs_icc x).2.2.2.2.1 i j)
              (abs_nonneg _) hLam0
            have h2 := mul_le_mul (hdA_bd i j i x) ((hbu s hs_icc x).2.2.1 j)
              (abs_nonneg _) hB.C_A_nonneg
            linarith
        _ = (d : ℝ) * (Lam + C_A) * Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) := by
            simp [Finset.sum_const]; ring
    have hFp_bd : ∀ j x, |Fp j x| ≤ (d : ℝ) * Lam * Cp * japaneseBracket x := fun j x ↦ by
      calc |Fp j x|
          ≤ ∑ i : Fin d,
              |mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i x *
                partialDeriv i (bsol.psi s) x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, Lam * (Cp * japaneseBracket x) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul (hA_bd j i x) ((hbp s hs_icc' x).2.2.1 i) (abs_nonneg _) hLam0
        _ = (d : ℝ) * Lam * Cp * japaneseBracket x := by simp [Finset.sum_const]; ring
    have hdFp_bd : ∀ j x, |partialDeriv j (Fp j) x| ≤
        (d : ℝ) * (Lam + C_A) * Cp * japaneseBracket x := fun j x ↦ by
      rw [hdFp_eq j x]
      calc _ ≤ ∑ i : Fin d, |mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i x *
                partialDeriv j (partialDeriv i (bsol.psi s)) x +
              partialDeriv j (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i) x *
                partialDeriv i (bsol.psi s) x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, (Lam + C_A) * (Cp * japaneseBracket x) := by
            refine Finset.sum_le_sum fun i _ ↦ (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            have h1 := mul_le_mul (hA_bd j i x) ((hbp s hs_icc' x).2.2.2 j i) (abs_nonneg _) hLam0
            have h2 := mul_le_mul (hdA_bd j i j x) ((hbp s hs_icc' x).2.2.1 i)
              (abs_nonneg _) hB.C_A_nonneg
            linarith
        _ = (d : ℝ) * (Lam + C_A) * Cp * japaneseBracket x := by simp [Finset.sum_const]; ring
    have hboundA : ∀ {a b : ℝ} {x : EuclideanSpace ℝ (Fin d)},
        |a| ≤ (d : ℝ) * (Lam + C_A) * Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) →
        |b| ≤ Cp * japaneseBracket x →
        ‖a * b‖ ≤ (d : ℝ) * (Lam + C_A) * Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2)) :=
      fun {a b x} ha hb ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := mul_le_mul ha hb (abs_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d)
            (add_nonneg hLam0 hB.C_A_nonneg)) hCu)
            (Real.rpow_nonneg (japaneseBracket_nonneg x) _))
        have h2 : (d : ℝ) * (Lam + C_A) * Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) *
            (Cp * japaneseBracket x) =
            (d : ℝ) * (Lam + C_A) * Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2)) := by
          rw [← hbr_mul x]; ring
        linarith
    have hboundB : ∀ {a b : ℝ} {x : EuclideanSpace ℝ (Fin d)},
        |a| ≤ Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) →
        |b| ≤ (d : ℝ) * (Lam + C_A) * Cp * japaneseBracket x →
        ‖a * b‖ ≤ (d : ℝ) * (Lam + C_A) * Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2)) :=
      fun {a b x} ha hb ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := mul_le_mul ha hb (abs_nonneg _)
          (mul_nonneg hCu (Real.rpow_nonneg (japaneseBracket_nonneg x) _))
        have h2 : Cu * japaneseBracket x ^ (-((d : ℝ) + 3)) *
            ((d : ℝ) * (Lam + C_A) * Cp * japaneseBracket x) =
            (d : ℝ) * (Lam + C_A) * Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2)) := by
          rw [← hbr_mul x]; ring
        linarith
    have hLam_le : (d : ℝ) * Lam ≤ (d : ℝ) * (Lam + C_A) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB.C_A_nonneg) (Nat.cast_nonneg d)
    have hstep1 : ∫ x, sol.ut s x * bsol.psi s x =
        -∑ i : Fin d, ∫ x, Fu i x * partialDeriv i (bsol.psi s) x := by
      have heq1 : (fun x ↦ sol.ut s x * bsol.psi s x) =
          fun x ↦ ∑ i : Fin d, partialDeriv i (Fu i) x * bsol.psi s x :=
        funext fun x ↦ by rw [sol.ut_eq_div hB hs_icc hys x, Finset.sum_mul]
      rw [heq1, integral_finsetSum]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmul_c : (fun x ↦ partialDeriv i (Fu i) x * bsol.psi s x) =
            fun x ↦ bsol.psi s x * partialDeriv i (Fu i) x := funext fun x ↦ mul_comm _ _
        have hmul_c2 : (fun x ↦ Fu i x * partialDeriv i (bsol.psi s) x) =
            fun x ↦ partialDeriv i (bsol.psi s) x * Fu i x := funext fun x ↦ mul_comm _ _
        rw [hmul_c, hmul_c2]
        have hibp := integral_mul_partialDeriv_eq_neg i
          (f := bsol.psi s) (g := Fu i)
          (hdomA.mono' ((hpd_psi_cont i).mul (hFu_cont i)).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by
              rw [mul_comm]
              exact hboundA ((hFu_bd i x).trans
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLam_le hCu)
                  (Real.rpow_nonneg (japaneseBracket_nonneg x) _)))
                ((hbp s hs_icc' x).2.2.1 i)))
          (hdomA.mono' ((bsol.contDiff_psi s).continuous.mul (hdFu_cont i)).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by
              rw [mul_comm]
              exact hboundA (hdFu_bd i x) (hbp s hs_icc' x).1))
          (hdomA.mono' ((bsol.contDiff_psi s).continuous.mul (hFu_cont i)).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by
              rw [mul_comm]
              exact hboundA ((hFu_bd i x).trans
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLam_le hCu)
                  (Real.rpow_nonneg (japaneseBracket_nonneg x) _)))
                (hbp s hs_icc' x).1))
          (fun x ↦ (bsol.contDiff_psi s).differentiable (by simp) x) (hFu_diff i)
        exact hibp
      · intro i _
        exact hdomA.mono' ((hdFu_cont i).mul (bsol.contDiff_psi s).continuous).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ hboundA (hdFu_bd i x) (hbp s hs_icc' x).1)
    have hstep2 : ∑ i : Fin d, ∫ x, Fu i x * partialDeriv i (bsol.psi s) x =
        ∑ j : Fin d, ∫ x, partialDeriv j (sol.u s) x * Fp j x := by
      have hint_ij : ∀ i j : Fin d, Integrable (fun x ↦
          mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x * partialDeriv j (sol.u s) x *
            partialDeriv i (bsol.psi s) x) volume := fun i j ↦
        (hdom.const_mul Lam).mono'
          (((hA_cd i j).continuous.mul (sol.contDiff_partialDeriv_u j s).continuous).mul
            (hpd_psi_cont i)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have h1 := mul_le_mul (hA_bd i j x) ((hbu s hs_icc x).2.2.1 j) (abs_nonneg _) hLam0
            have h2 := mul_le_mul h1 ((hbp s hs_icc' x).2.2.1 i) (abs_nonneg _)
              (mul_nonneg hLam0 (mul_nonneg hCu (Real.rpow_nonneg (japaneseBracket_nonneg x) _)))
            have h3 : Lam * (Cu * japaneseBracket x ^ (-((d : ℝ) + 3))) * (Cp * japaneseBracket x) =
                Lam * (Cu * Cp * japaneseBracket x ^ (-((d : ℝ) + 2))) := by
              rw [← hbr_mul x]; ring
            linarith)
      have hlhs : ∑ i : Fin d, ∫ x, Fu i x * partialDeriv i (bsol.psi s) x =
          ∑ i : Fin d, ∑ j : Fin d, ∫ x,
            mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
              partialDeriv j (sol.u s) x * partialDeriv i (bsol.psi s) x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have heq : (fun x ↦ Fu i x * partialDeriv i (bsol.psi s) x) =
            fun x ↦ ∑ j : Fin d, mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
              partialDeriv j (sol.u s) x * partialDeriv i (bsol.psi s) x :=
          funext fun x ↦ by simp only [Fu, Finset.sum_mul]
        rw [heq, integral_finsetSum _ fun j _ ↦ hint_ij i j]
      have hrhs : ∑ j : Fin d, ∫ x, partialDeriv j (sol.u s) x * Fp j x =
          ∑ j : Fin d, ∑ i : Fin d, ∫ x,
            mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
              partialDeriv j (sol.u s) x * partialDeriv i (bsol.psi s) x := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have heq : (fun x ↦ partialDeriv j (sol.u s) x * Fp j x) =
            fun x ↦ ∑ i : Fin d, mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
              partialDeriv j (sol.u s) x * partialDeriv i (bsol.psi s) x :=
          funext fun x ↦ by
            simp only [Fp, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hsymm : mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) j i x =
                mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x := by
              have hM := congrFun (congrFun
                (hB.mollifyDiffusion_isSymm (mollifierBump d hε) hys x) i) j
              simpa [Matrix.transpose_apply, mollifyDiffusion_apply] using hM
            rw [hsymm]; ring
        rw [heq, integral_finsetSum _ fun i _ ↦ hint_ij i j]
      rw [hlhs, hrhs, Finset.sum_comm]
    have hstep3 : -∑ j : Fin d, ∫ x, partialDeriv j (sol.u s) x * Fp j x =
        -∫ x, sol.u s x * bsol.psit s x := by
      have heq2 : (fun x ↦ sol.u s x * bsol.psit s x) =
          fun x ↦ -(∑ j : Fin d, sol.u s x * partialDeriv j (Fp j) x) :=
        funext fun x ↦ by rw [bsol.psit_eq_neg_div hB hs_icc' hys x, mul_neg, Finset.mul_sum]
      rw [heq2, integral_neg, neg_neg, integral_finsetSum]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hibp := integral_mul_partialDeriv_eq_neg j
          (f := sol.u s) (g := Fp j)
          (hdomA.mono' ((sol.contDiff_partialDeriv_u j s).continuous.mul
            (hFp_cont j)).aestronglyMeasurable
            (Eventually.of_forall fun x ↦
              hboundB ((hbu s hs_icc x).2.2.1 j)
                ((hFp_bd j x).trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hLam_le hCp) (japaneseBracket_nonneg x)))))
          (hdomA.mono' ((sol.contDiff_u s).continuous.mul (hdFp_cont j)).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ hboundB (hbu s hs_icc x).1 (hdFp_bd j x)))
          (hdomA.mono' ((sol.contDiff_u s).continuous.mul (hFp_cont j)).aestronglyMeasurable
            (Eventually.of_forall fun x ↦
              hboundB (hbu s hs_icc x).1
                ((hFp_bd j x).trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hLam_le hCp) (japaneseBracket_nonneg x)))))
          (fun x ↦ (sol.contDiff_u s).differentiable (by simp) x) (hFp_diff j)
        linarith
      · intro j _
        exact hdomA.mono' ((sol.contDiff_u s).continuous.mul (hdFp_cont j)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ hboundB (hbu s hs_icc x).1 (hdFp_bd j x))
    have hint1 : Integrable (fun x ↦ sol.ut s x * bsol.psi s x) volume := by
      have hut_c : Continuous (sol.ut s) := by
        have heq : sol.ut s = fun x ↦ japaneseBracket x ^ (-((d : ℝ) + 3)) *
            timeDerivL sol.v (slabMk x (projIcc t₀ t₁ ht.le s)) := funext fun x ↦ sol.ut_apply s x
        rw [heq]
        exact (continuous_japaneseBracket_rpow _).mul
          ((timeDerivL sol.v).continuous.comp
            (continuous_slabMk.comp (continuous_id.prodMk continuous_const)))
      exact hdom.mono' (hut_c.mul (bsol.contDiff_psi s).continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hprod_le (hbu s hs_icc x).2.1 (hbp s hs_icc' x).1)
    have hint2 : Integrable (fun x ↦ sol.u s x * bsol.psit s x) volume := by
      have hpt_c : Continuous (bsol.psit s) := by
        have heq : bsol.psit s = fun x ↦ japaneseBracket x *
            timeDerivL bsol.v (slabMk x (projIcc t₀ t' ht'.le s)) :=
          funext fun x ↦ bsol.psit_apply s x
        rw [heq]
        exact continuous_japaneseBracket.mul
          ((timeDerivL bsol.v).continuous.comp
            (continuous_slabMk.comp (continuous_id.prodMk continuous_const)))
      exact hdom.mono' ((sol.contDiff_u s).continuous.mul hpt_c).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hprod_le (hbu s hs_icc x).1 (hbp s hs_icc' x).2.1)
    rw [integral_add hint1 hint2, hstep1, hstep2, hstep3]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht'.le hΦ_cont hΦ_deriv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hΦ_eq : Φ t' = Φ t₀ := by linarith
  have hlhs : Φ t' = ∫ x, sol.u t' x * (japaneseBracket x * F x) := by
    simp only [Φ, bsol.psi_term]
  have hrhs : Φ t₀ = ∫ x, g x * bsol.psi t₀ x := by
    simp only [Φ, sol.u_init]
  rw [← hlhs, ← hrhs, hΦ_eq]

/-- `ε`-independent and `L_y`-independent `L¹₁` a priori bound for a decaying forward solution. -/
theorem DecayingForwardSolution.integral_japaneseBracket_abs_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {L_y : ℝ} (hLy0 : 0 ≤ L_y)
    {ε : ℝ} {hε : 0 < ε} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    (hyLip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y t - y s‖ ≤ L_y * |t - s|)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (sol : DecayingForwardSolution A y hε ht g)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    ∫ x, japaneseBracket x * |sol.u t x| ≤
      Real.exp ((d : ℝ) ^ 2 * (3 * Lam + C_A) * (t - t₀)) *
        ∫ x, japaneseBracket x * |g x| := by
  rcases eq_or_lt_of_le htmem.1 with rfl | ht_gt
  · simp_rw [sol.u_init]; simp
  refine integral_japaneseBracket_abs_le_of_pairing (sol.memParabolicInitialSpace_u htmem).1.1
    fun F hF_cd hF_supp hF_abs ↦ ?_
  have hyK' : ∀ s ∈ Icc t₀ t, y s ∈ K := fun s hs ↦ hyK s ⟨hs.1, hs.2.trans htmem.2⟩
  have hyLip' : ∀ s ∈ Icc t₀ t, ∀ r ∈ Icc t₀ t, ‖y s - y r‖ ≤ L_y * |s - r| :=
    fun s hs r hr ↦ hyLip s ⟨hs.1, hs.2.trans htmem.2⟩ r ⟨hr.1, hr.2.trans htmem.2⟩
  obtain ⟨bsol⟩ := exists_bracketBackwardSolution hB hU_open ht_gt hLy0 hyK' hyLip' hε hF_cd hF_supp
  rw [sol.duality_pairing hB hyK ht_gt htmem.2 bsol]
  set E := Real.exp ((d : ℝ) ^ 2 * (3 * Lam + C_A) * (t - t₀))
  have hg_mem : MemWeightedL1 1 g := by
    have h0 := (sol.memParabolicInitialSpace_u (left_mem_Icc.2 ht.le)).1.1
    have heq : sol.u t₀ = g := funext sol.u_init
    rwa [heq] at h0
  have hg_abs_int : Integrable (fun x ↦ japaneseBracket x * |g x|) volume := by
    have h1 : Integrable (fun x ↦ japaneseBracket x * g x) volume := by
      simpa [memWeightedL1_iff, Real.rpow_one] using hg_mem
    refine h1.norm.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (japaneseBracket_nonneg x)]
  have hgp_int : Integrable (fun x ↦ g x * bsol.psi t₀ x) volume := by
    have hg_meas : AEStronglyMeasurable g volume := by
      have heq : g = sol.u t₀ := (funext sol.u_init).symm
      rw [heq]; exact (sol.contDiff_u t₀).continuous.aestronglyMeasurable
    refine (hg_abs_int.const_mul E).mono'
      (hg_meas.mul (bsol.contDiff_psi t₀).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hpsi := bsol.abs_psi_le hB hyK' hF_abs (left_mem_Icc.2 ht_gt.le) x
    simp only [mul_one] at hpsi
    have h1 := mul_le_mul_of_nonneg_left hpsi (abs_nonneg (g x))
    linarith
  calc ∫ x, g x * bsol.psi t₀ x
      ≤ ∫ x, E * (japaneseBracket x * |g x|) := by
        refine integral_mono hgp_int (hg_abs_int.const_mul E) fun x ↦ ?_
        have hpsi := bsol.abs_psi_le hB hyK' hF_abs (left_mem_Icc.2 ht_gt.le) x
        simp only [mul_one] at hpsi
        have h1 : g x * bsol.psi t₀ x ≤ |g x| * |bsol.psi t₀ x| := by
          simpa [abs_mul] using le_abs_self (g x * bsol.psi t₀ x)
        have h2 := mul_le_mul_of_nonneg_left hpsi (abs_nonneg (g x))
        linarith
    _ = E * ∫ x, japaneseBracket x * |g x| := integral_const_mul E _

/-- `ε`-independent and `L_y`-independent `L¹₁` initial-data stability for two forward solutions
sharing the same diffusion `A_ε` and curve `y`. -/
theorem DecayingForwardSolution.integral_japaneseBracket_abs_sub_le {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A) (hU_open : IsOpen U)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {L_y : ℝ} (hLy0 : 0 ≤ L_y)
    {ε : ℝ} {hε : 0 < ε} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (hyK : ∀ t ∈ Icc t₀ t₁, y t ∈ K)
    (hyLip : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ‖y t - y s‖ ≤ L_y * |t - s|)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol₁ : DecayingForwardSolution A y hε ht g₁)
    (sol₂ : DecayingForwardSolution A y hε ht g₂)
    {t : ℝ} (htmem : t ∈ Icc t₀ t₁) :
    ∫ x, japaneseBracket x * |sol₁.u t x - sol₂.u t x| ≤
      Real.exp ((d : ℝ) ^ 2 * (3 * Lam + C_A) * (t - t₀)) *
        ∫ x, japaneseBracket x * |g₁ x - g₂ x| := by
  rcases eq_or_lt_of_le htmem.1 with rfl | ht_gt
  · simp_rw [sol₁.u_init, sol₂.u_init]; simp
  have hsub_mem : MemWeightedL1 1 (fun x ↦ sol₁.u t x - sol₂.u t x) := by
    have h1 : Integrable (fun x ↦ japaneseBracket x ^ (1 : ℝ) * sol₁.u t x) volume :=
      (sol₁.memParabolicInitialSpace_u htmem).1.1
    have h2 : Integrable (fun x ↦ japaneseBracket x ^ (1 : ℝ) * sol₂.u t x) volume :=
      (sol₂.memParabolicInitialSpace_u htmem).1.1
    refine (h1.sub h2).congr (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
  refine integral_japaneseBracket_abs_le_of_pairing hsub_mem fun F hF_cd hF_supp hF_abs ↦ ?_
  have hyK' : ∀ s ∈ Icc t₀ t, y s ∈ K := fun s hs ↦ hyK s ⟨hs.1, hs.2.trans htmem.2⟩
  have hyLip' : ∀ s ∈ Icc t₀ t, ∀ r ∈ Icc t₀ t, ‖y s - y r‖ ≤ L_y * |s - r| :=
    fun s hs r hr ↦ hyLip s ⟨hs.1, hs.2.trans htmem.2⟩ r ⟨hr.1, hr.2.trans htmem.2⟩
  obtain ⟨bsol⟩ := exists_bracketBackwardSolution hB hU_open ht_gt hLy0 hyK' hyLip' hε hF_cd hF_supp
  set E := Real.exp ((d : ℝ) ^ 2 * (3 * Lam + C_A) * (t - t₀))
  have hint_u : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ} (sol : DecayingForwardSolution A y hε ht g),
      Integrable (fun x ↦ sol.u t x * (japaneseBracket x * F x)) volume := fun {g} sol ↦ by
    have h1 : Integrable (fun x ↦ japaneseBracket x * sol.u t x) volume := by
      simpa [memWeightedL1_iff, Real.rpow_one] using (sol.memParabolicInitialSpace_u htmem).1.1
    refine h1.norm.mono'
      ((sol.contDiff_u t).continuous.mul (continuous_japaneseBracket.mul hF_cd.continuous)
        ).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (japaneseBracket_nonneg x)]
    have hle := mul_le_mul_of_nonneg_left (hF_abs x)
      (mul_nonneg (abs_nonneg (sol.u t x)) (japaneseBracket_nonneg x))
    linarith
  have hint_g : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ} (sol : DecayingForwardSolution A y hε ht g),
      Integrable (fun x ↦ g x * bsol.psi t₀ x) volume := fun {g} sol ↦ by
    have h1 : Integrable (fun x ↦ japaneseBracket x * g x) volume := by
      have h0 := (sol.memParabolicInitialSpace_u (left_mem_Icc.2 ht.le)).1.1
      have heq : sol.u t₀ = g := funext sol.u_init
      rw [heq] at h0
      simpa [memWeightedL1_iff, Real.rpow_one] using h0
    have hg_c : Continuous g := by
      have heq : g = sol.u t₀ := (funext sol.u_init).symm
      rw [heq]; exact (sol.contDiff_u t₀).continuous
    refine (h1.norm.const_mul E).mono'
      (hg_c.mul (bsol.contDiff_psi t₀).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (japaneseBracket_nonneg x)]
    have hpsi := bsol.abs_psi_le hB hyK' hF_abs (left_mem_Icc.2 ht_gt.le) x
    simp only [mul_one] at hpsi
    have h2 := mul_le_mul_of_nonneg_left hpsi (abs_nonneg (g x))
    linarith
  have hpair_sub : ∫ x, (sol₁.u t x - sol₂.u t x) * (japaneseBracket x * F x) =
      ∫ x, (g₁ x - g₂ x) * bsol.psi t₀ x := by
    have hl : (fun x ↦ (sol₁.u t x - sol₂.u t x) * (japaneseBracket x * F x)) =
        fun x ↦ sol₁.u t x * (japaneseBracket x * F x) -
          sol₂.u t x * (japaneseBracket x * F x) := funext fun x ↦ sub_mul _ _ _
    have hr : (fun x ↦ (g₁ x - g₂ x) * bsol.psi t₀ x) =
        fun x ↦ g₁ x * bsol.psi t₀ x - g₂ x * bsol.psi t₀ x := funext fun x ↦ sub_mul _ _ _
    rw [hl, hr, integral_sub (hint_u sol₁) (hint_u sol₂),
      integral_sub (hint_g sol₁) (hint_g sol₂),
      sol₁.duality_pairing hB hyK ht_gt htmem.2 bsol,
      sol₂.duality_pairing hB hyK ht_gt htmem.2 bsol]
  rw [hpair_sub]
  have hg_sub_abs : Integrable (fun x ↦ japaneseBracket x * |g₁ x - g₂ x|) volume := by
    have h1 : Integrable (fun x ↦ japaneseBracket x * g₁ x) volume := by
      have h0 := (sol₁.memParabolicInitialSpace_u (left_mem_Icc.2 ht.le)).1.1
      rw [show sol₁.u t₀ = g₁ from funext sol₁.u_init] at h0
      simpa [memWeightedL1_iff, Real.rpow_one] using h0
    have h2 : Integrable (fun x ↦ japaneseBracket x * g₂ x) volume := by
      have h0 := (sol₂.memParabolicInitialSpace_u (left_mem_Icc.2 ht.le)).1.1
      rw [show sol₂.u t₀ = g₂ from funext sol₂.u_init] at h0
      simpa [memWeightedL1_iff, Real.rpow_one] using h0
    refine (h1.sub h2).norm.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.sub_apply]
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (japaneseBracket_nonneg x)]
  have hsub_int : Integrable (fun x ↦ (g₁ x - g₂ x) * bsol.psi t₀ x) volume :=
    ((hint_g sol₁).sub (hint_g sol₂)).congr
      (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
  calc ∫ x, (g₁ x - g₂ x) * bsol.psi t₀ x
      ≤ ∫ x, E * (japaneseBracket x * |g₁ x - g₂ x|) := by
        refine integral_mono hsub_int (hg_sub_abs.const_mul E) fun x ↦ ?_
        have hpsi := bsol.abs_psi_le hB hyK' hF_abs (left_mem_Icc.2 ht_gt.le) x
        simp only [mul_one] at hpsi
        have h1 : (g₁ x - g₂ x) * bsol.psi t₀ x ≤ |g₁ x - g₂ x| * |bsol.psi t₀ x| := by
          simpa [abs_mul] using le_abs_self ((g₁ x - g₂ x) * bsol.psi t₀ x)
        have h2 := mul_le_mul_of_nonneg_left hpsi (abs_nonneg (g₁ x - g₂ x))
        linarith
    _ = E * ∫ x, japaneseBracket x * |g₁ x - g₂ x| := integral_const_mul E _

end DualityAndL1

/-! ### 3. Reusable `L²` / `H¹` differentiation & flux integration-by-parts helpers -/

section EnergyHelpers

/-- Product decay bound: if `|a|, |b| ≤ C ⟨x⟩^{-(d+3)}` with `C ≥ 0`, then
`‖a * b‖ ≤ C ^ 2 ⟨x⟩^{-(d+3)}`. -/
theorem sq_abs_le_rpow_of_decay {d : ℕ} {a b C : ℝ} (hC : 0 ≤ C)
    {x : EuclideanSpace ℝ (Fin d)}
    (ha : |a| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3)))
    (hb : |b| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) :
    ‖a * b‖ ≤ C ^ 2 * japaneseBracket x ^ (-((d : ℝ) + 3)) := by
  have hW0 : 0 ≤ japaneseBracket x ^ (-((d : ℝ) + 3)) :=
    Real.rpow_nonneg (japaneseBracket_nonneg x) _
  have hW1 : japaneseBracket x ^ (-((d : ℝ) + 3)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket x) (by linarith)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hC hW0)
  nlinarith [sq_nonneg C, mul_le_of_le_one_right hW0 hW1]

/-- Continuity of `s ↦ ∫ x, (w s x) ^ 2` on `[t₀, t₁]` under uniform `O(⟨x⟩^{-(d+3)})` decay. -/
theorem continuousOn_integral_sq_of_decay {d : ℕ} {t₀ t₁ : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hcont_x : ∀ s ∈ Icc t₀ t₁, Continuous (w s))
    (hcont_t : ∀ x, Continuous (fun s ↦ w s x))
    (hbd : ∀ s ∈ Icc t₀ t₁, ∀ x, |w s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) :
    ContinuousOn (fun s ↦ ∫ x, (w s x) ^ 2) (Icc t₀ t₁) := by
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      C ^ 2 * japaneseBracket x ^ (-((d : ℝ) + 3))) volume :=
    (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 3) (by linarith)).const_mul (C ^ 2)
  refine continuousOn_of_dominated
    (fun s hs ↦ ((hcont_x s hs).pow 2).aestronglyMeasurable)
    (fun s hs ↦ Eventually.of_forall fun x ↦ by
      rw [sq]
      exact sq_abs_le_rpow_of_decay hC (hbd s hs x) (hbd s hs x))
    hdom
    (Eventually.of_forall fun x ↦ ((hcont_t x).pow 2).continuousOn)

/-- Continuity and time-differentiation under the integral sign for `s ↦ ∫ x, (w s x) ^ 2`
on `[t₀, t₁]` under uniform `O(⟨x⟩^{-(d+3)})` decay of `w` and `wt`. -/
theorem continuousOn_and_hasDerivAt_integral_sq_of_decay {d : ℕ} {t₀ t₁ : ℝ}
    {w wt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hcont_x : ∀ s, Continuous (w s))
    (hcont_xt : ∀ s ∈ Icc t₀ t₁, Continuous (wt s))
    (hcont_t : ∀ x, Continuous (fun s ↦ w s x))
    (hcont_tt : ∀ x, Continuous (fun s ↦ wt s x))
    (hderiv : ∀ x, ∀ s ∈ Ioo t₀ t₁, HasDerivAt (fun τ ↦ w τ x) (wt s x) s)
    (hbd : ∀ s ∈ Icc t₀ t₁, ∀ x,
      |w s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      |wt s x| ≤ C * japaneseBracket x ^ (-((d : ℝ) + 3))) :
    ContinuousOn (fun s ↦ ∫ x, (w s x) ^ 2) (Icc t₀ t₁) ∧
    ContinuousOn (fun s ↦ 2 * ∫ x, w s x * wt s x) (Icc t₀ t₁) ∧
    ∀ s ∈ Ioo t₀ t₁,
      HasDerivAt (fun τ ↦ ∫ x, (w τ x) ^ 2) (2 * ∫ x, w s x * wt s x) s := by
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      C ^ 2 * japaneseBracket x ^ (-((d : ℝ) + 3))) volume :=
    (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 3) (by linarith)).const_mul (C ^ 2)
  have hE_cont := continuousOn_integral_sq_of_decay hC (fun s _ ↦ hcont_x s) hcont_t
    (fun s hs x ↦ (hbd s hs x).1)
  have hE'_cont : ContinuousOn (fun s ↦ 2 * ∫ x, w s x * wt s x) (Icc t₀ t₁) := by
    refine continuousOn_const.mul (continuousOn_of_dominated
      (fun s hs ↦ ((hcont_x s).mul (hcont_xt s hs)).aestronglyMeasurable)
      (fun s hs ↦ Eventually.of_forall fun x ↦
        sq_abs_le_rpow_of_decay hC (hbd s hs x).1 (hbd s hs x).2)
      hdom
      (Eventually.of_forall fun x ↦ ((hcont_t x).mul (hcont_tt x)).continuousOn))
  refine ⟨hE_cont, hE'_cont, fun s hs ↦ ?_⟩
  have hs_icc := Ioo_subset_Icc_self hs
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun τ x ↦ 2 * w τ x * wt τ x) (Ioo_mem_nhds hs.1 hs.2)
    (Eventually.of_forall fun τ ↦ ((hcont_x τ).pow 2).aestronglyMeasurable)
    (hdom.mono' ((hcont_x s).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [sq]; exact sq_abs_le_rpow_of_decay hC (hbd s hs_icc x).1 (hbd s hs_icc x).1))
    (((continuous_const.mul (hcont_x s)).mul (hcont_xt s hs_icc)).aestronglyMeasurable)
    (Eventually.of_forall fun x τ hτ ↦ by
      have hτ_icc := Ioo_subset_Icc_self hτ
      have h1 := sq_abs_le_rpow_of_decay hC (hbd τ hτ_icc x).1 (hbd τ hτ_icc x).2
      rw [mul_assoc, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      linarith)
    (hdom.const_mul 2)
    (Eventually.of_forall fun x τ hτ ↦ by
      have h1 := (hderiv x τ hτ).pow 2
      exact h1.congr_deriv (by ring))).2
  refine hd.congr_deriv ?_
  simp_rw [mul_assoc]
  exact integral_const_mul 2 _

/-- Spatial continuity of the time derivative `sol.ut s` of a decaying forward solution. -/
theorem continuous_ut {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (s : ℝ) :
    Continuous (sol.ut s) := by
  have heq : sol.ut s = fun x ↦ japaneseBracket x ^ (-((d : ℝ) + 3)) *
      timeDerivL sol.v (slabMk x (projIcc t₀ t₁ ht.le s)) := funext fun x ↦ sol.ut_apply s x
  rw [heq]
  exact (continuous_japaneseBracket_rpow _).mul
    ((timeDerivL sol.v).continuous.comp
      (continuous_slabMk.comp (continuous_id.prodMk continuous_const)))

/-- Spatial continuity of the mixed derivative `sol.dkt k s` of a decaying forward solution. -/
theorem continuous_dkt {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (k : Fin d) (s : ℝ) :
    Continuous (sol.dkt k s) := by
  have hdlog : Continuous
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        dLogJapaneseBracket (-((d : ℝ) + 3)) k x) := by
    have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦
        dLogJapaneseBracket (-((d : ℝ) + 3)) k x) =
        fun x ↦ fderiv ℝ (logJapaneseBracket (-((d : ℝ) + 3))) x (EuclideanSpace.single k 1) :=
      funext fun x ↦ (fderiv_logJapaneseBracket_single _ k x).symm
    rw [hfn]
    exact ((contDiff_logJapaneseBracket _).continuous_fderiv (by simp)).clm_apply continuous_const
  have heq : sol.dkt k s = fun x ↦
      dLogJapaneseBracket (-((d : ℝ) + 3)) k x *
          japaneseBracket x ^ (-((d : ℝ) + 3)) *
          timeDerivL sol.v (slabMk x (projIcc t₀ t₁ ht.le s)) +
        japaneseBracket x ^ (-((d : ℝ) + 3)) *
          timeDerivL (sol.dv k) (slabMk x (projIcc t₀ t₁ ht.le s)) :=
    funext fun x ↦ sol.dkt_apply k s x
  rw [heq]
  exact ((hdlog.mul (continuous_japaneseBracket_rpow _)).mul
      ((timeDerivL sol.v).continuous.comp
        (continuous_slabMk.comp (continuous_id.prodMk continuous_const)))).add
    ((continuous_japaneseBracket_rpow _).mul
      ((timeDerivL (sol.dv k)).continuous.comp
        (continuous_slabMk.comp (continuous_id.prodMk continuous_const))))

/-- Spatial continuity of the second partial derivative `∂_i ∂_k (sol.u s)`. -/
theorem continuous_partialDeriv_partialDeriv_u {d m : ℕ}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (sol : DecayingForwardSolution A y hε ht g) (i k : Fin d) (s : ℝ) :
    Continuous (partialDeriv i (partialDeriv k (sol.u s))) := by
  have hfn : partialDeriv i (partialDeriv k (sol.u s)) =
      fun x ↦ fderiv ℝ (partialDeriv k (sol.u s)) x (EuclideanSpace.single i 1) :=
    funext fun x ↦ partialDeriv_apply i _ x
  rw [hfn]
  exact ((sol.contDiff_partialDeriv_u k s).continuous_fderiv (by simp)).clm_apply continuous_const

/-- Regularity and `O(⟨x⟩^{-(d+3)})` decay up to order 2 for the spatial flux
`F_i(x) = ∑_j A_ε^{ij}(s, x) ∂_j u(s, x)`. -/
theorem flux_contDiff_and_decay {d m : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {lam Lam C_A : ℝ} (hB : DiffusionBoundsOn U K A lam Lam C_A)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {ε : ℝ} {hε : 0 < ε}
    {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (sol : DecayingForwardSolution A y hε ht g)
    {s : ℝ} (hs : s ∈ Icc t₀ t₁) (hys : y s ∈ K) (i : Fin d) :
    let F : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ∑ j : Fin d,
        mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x * partialDeriv j (sol.u s) x
    ContDiff ℝ 2 F ∧
    ∃ C_F ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d),
      |F x| ≤ C_F * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      (∀ a : Fin d, |partialDeriv a F x| ≤ C_F * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
      (∀ a b : Fin d,
        |partialDeriv a (partialDeriv b F) x| ≤ C_F * japaneseBracket x ^ (-((d : ℝ) + 3))) := by
  intro F
  have hA_cd : ∀ j, ContDiff ℝ 2 (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) :=
    fun j ↦ (hB.mollifyDiffusionEntry_contDiff (mollifierBump d hε) hys i j).of_le (by simp)
  have hF_cd : ContDiff ℝ 2 F :=
    ContDiff.sum fun j _ ↦ (hA_cd j).mul (sol.contDiff_partialDeriv_u j s)
  obtain ⟨Cu, hCu, hbu⟩ := sol.exists_decay_bound
  have hLam0 : 0 ≤ Lam := (lt_of_lt_of_le hB.lam_pos hB.lam_le_Lam).le
  have hA0 : ∀ j x, |mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x| ≤ Lam :=
    fun j x ↦ hB.mollifyDiffusionEntry_abs_le (mollifierBump d hε) hys i j x
  have hA1 : ∀ j a x,
      |partialDeriv a (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x| ≤ C_A :=
    fun j a x ↦ by
      rw [partialDeriv_apply]
      simpa using hB.mollifyDiffusionEntry_abs_fderiv_le (mollifierBump d hε) hys i j x
        (EuclideanSpace.single a 1)
  have hA2 : ∀ j a b x,
      |partialDeriv a (partialDeriv b
        (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j)) x| ≤ C_A :=
    fun j a b x ↦ by
      have hfn : partialDeriv b (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) =
          fun w ↦ fderiv ℝ (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) w
            (EuclideanSpace.single b 1) :=
        funext fun w ↦ partialDeriv_apply b _ w
      rw [hfn, partialDeriv_apply]
      simpa using hB.mollifyDiffusionEntry_abs_fderiv_fderiv_le (mollifierBump d hε) hys i j x
        (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)
  have hdA_diff : ∀ j b x,
      DifferentiableAt ℝ
        (partialDeriv b (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j)) x :=
    fun j b x ↦ by
      have hfn : partialDeriv b (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) =
          fun w ↦ fderiv ℝ (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) w
            (EuclideanSpace.single b 1) :=
        funext fun w ↦ partialDeriv_apply b _ w
      rw [hfn]
      exact (((hA_cd j).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiff_const).differentiable one_ne_zero x
  have hdu_diff : ∀ j b x, DifferentiableAt ℝ (partialDeriv b (partialDeriv j (sol.u s))) x :=
    fun j b x ↦ by
      have hfn : partialDeriv b (partialDeriv j (sol.u s)) =
          fun w ↦ fderiv ℝ (partialDeriv j (sol.u s)) w (EuclideanSpace.single b 1) :=
        funext fun w ↦ partialDeriv_apply b _ w
      rw [hfn]
      exact (((sol.contDiff_partialDeriv_u j s).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiff_const).differentiable one_ne_zero x
  refine ⟨hF_cd, (d : ℝ) * (Lam + 3 * C_A) * Cu, by
    have := hB.C_A_nonneg; positivity, fun x ↦ ?_⟩
  set W := japaneseBracket x ^ (-((d : ℝ) + 3))
  have hW : 0 ≤ W := Real.rpow_nonneg (japaneseBracket_nonneg x) _
  have h0 : |F x| ≤ (d : ℝ) * (Lam + 3 * C_A) * Cu * W := by
    calc |F x|
        ≤ ∑ j : Fin d,
            |mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
              partialDeriv j (sol.u s) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, (Lam + 3 * C_A) * (Cu * W) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have h1 := mul_le_mul (hA0 j x) ((hbu s hs x).2.2.1 j) (abs_nonneg _) hLam0
          nlinarith [hB.C_A_nonneg, mul_nonneg hCu hW]
      _ = (d : ℝ) * (Lam + 3 * C_A) * Cu * W := by simp [Finset.sum_const]; ring
  have hd1_eq : ∀ b w, partialDeriv b F w =
      ∑ j : Fin d, (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j w *
          partialDeriv b (partialDeriv j (sol.u s)) w +
        partialDeriv b (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) w *
          partialDeriv j (sol.u s) w) := fun b w ↦ by
    have hs_eq := partialDeriv_sum Finset.univ b
      (f := fun j z ↦
        mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j z * partialDeriv j (sol.u s) z)
      (x := w) fun j _ ↦
      ((hA_cd j).differentiable (by simp) w).mul
        ((sol.contDiff_partialDeriv_u j s).differentiable (by simp) w)
    rw [show partialDeriv b F w = _ from hs_eq]
    refine Finset.sum_congr rfl fun j _ ↦
      partialDeriv_mul b ((hA_cd j).differentiable (by simp) w)
        ((sol.contDiff_partialDeriv_u j s).differentiable (by simp) w)
  have h1 : ∀ a, |partialDeriv a F x| ≤ (d : ℝ) * (Lam + 3 * C_A) * Cu * W := fun a ↦ by
    rw [hd1_eq a x]
    calc _ ≤ ∑ j : Fin d, |mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
              partialDeriv a (partialDeriv j (sol.u s)) x +
            partialDeriv a (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
              partialDeriv j (sol.u s) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, (Lam + 3 * C_A) * (Cu * W) := by
          refine Finset.sum_le_sum fun j _ ↦ (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have ha := mul_le_mul (hA0 j x) ((hbu s hs x).2.2.2.2.1 a j) (abs_nonneg _) hLam0
          have hb := mul_le_mul (hA1 j a x) ((hbu s hs x).2.2.1 j) (abs_nonneg _) hB.C_A_nonneg
          nlinarith [hB.C_A_nonneg, mul_nonneg hCu hW]
      _ = (d : ℝ) * (Lam + 3 * C_A) * Cu * W := by simp [Finset.sum_const]; ring
  have h2 : ∀ a b, |partialDeriv a (partialDeriv b F) x| ≤
      (d : ℝ) * (Lam + 3 * C_A) * Cu * W := fun a b ↦ by
    have hfun : partialDeriv b F = fun w ↦
        ∑ j : Fin d, (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j w *
            partialDeriv b (partialDeriv j (sol.u s)) w +
          partialDeriv b (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) w *
            partialDeriv j (sol.u s) w) := funext (hd1_eq b)
    have hs_eq := partialDeriv_sum Finset.univ a
      (f := fun j w ↦
        mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j w *
          partialDeriv b (partialDeriv j (sol.u s)) w +
        partialDeriv b (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) w *
          partialDeriv j (sol.u s) w)
      (x := x) fun j _ ↦
      (((hA_cd j).differentiable (by simp) x).mul (hdu_diff j b x)).add
        ((hdA_diff j b x).mul ((sol.contDiff_partialDeriv_u j s).differentiable (by simp) x))
    rw [hfun, hs_eq]
    calc _ ≤ ∑ j : Fin d, |partialDeriv a (fun w ↦
              mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j w *
                partialDeriv b (partialDeriv j (sol.u s)) w +
              partialDeriv b (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) w *
                partialDeriv j (sol.u s) w) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, (Lam + 3 * C_A) * (Cu * W) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hadd := partialDeriv_add a
            (f := fun w ↦ mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j w *
              partialDeriv b (partialDeriv j (sol.u s)) w)
            (g := fun w ↦
              partialDeriv b (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) w *
                partialDeriv j (sol.u s) w)
            (((hA_cd j).differentiable (by simp) x).mul (hdu_diff j b x))
            ((hdA_diff j b x).mul ((sol.contDiff_partialDeriv_u j s).differentiable (by simp) x))
          rw [hadd,
            partialDeriv_mul a ((hA_cd j).differentiable (by simp) x) (hdu_diff j b x),
            partialDeriv_mul a (hdA_diff j b x)
              ((sol.contDiff_partialDeriv_u j s).differentiable (by simp) x)]
          have t1 : |mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j x *
              partialDeriv a (partialDeriv b (partialDeriv j (sol.u s))) x| ≤ Lam * (Cu * W) := by
            rw [abs_mul]
            exact mul_le_mul (hA0 j x) ((hbu s hs x).2.2.2.2.2 a b j) (abs_nonneg _) hLam0
          have t2 : |partialDeriv a (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
              partialDeriv b (partialDeriv j (sol.u s)) x| ≤ C_A * (Cu * W) := by
            rw [abs_mul]
            exact mul_le_mul (hA1 j a x) ((hbu s hs x).2.2.2.2.1 b j) (abs_nonneg _) hB.C_A_nonneg
          have t3 : |partialDeriv b (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j) x *
              partialDeriv a (partialDeriv j (sol.u s)) x| ≤ C_A * (Cu * W) := by
            rw [abs_mul]
            exact mul_le_mul (hA1 j b x) ((hbu s hs x).2.2.2.2.1 a j) (abs_nonneg _) hB.C_A_nonneg
          have t4 : |partialDeriv a (partialDeriv b
                (mollifyDiffusionEntry (mollifierBump d hε) (A (y s)) i j)) x *
              partialDeriv j (sol.u s) x| ≤ C_A * (Cu * W) := by
            rw [abs_mul]
            exact mul_le_mul (hA2 j a b x) ((hbu s hs x).2.2.1 j) (abs_nonneg _) hB.C_A_nonneg
          calc _ ≤ _ + _ := abs_add_le _ _
            _ ≤ (Lam * (Cu * W) + C_A * (Cu * W)) + (C_A * (Cu * W) + C_A * (Cu * W)) :=
                add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2))
                  ((abs_add_le _ _).trans (add_le_add t3 t4))
            _ = (Lam + 3 * C_A) * (Cu * W) := by ring
      _ = (d : ℝ) * (Lam + 3 * C_A) * Cu * W := by simp [Finset.sum_const]; ring
  exact ⟨h0, h1, h2⟩

/-- Factored double-IBP identity for `H¹` energy and `H¹` difference estimates:
`∫ (∂_k ∂_k w)(∂_i F) = ∫ (∂_i ∂_k w)(∂_k F)` via IBP in `x_k`, Schwarz symmetry on `F`,
and IBP in `x_i`. -/
theorem integral_partialDeriv_partialDeriv_mul_div_eq {d : ℕ} (k i : Fin d)
    {w F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiff ℝ 2 (partialDeriv k w)) (hF : ContDiff ℝ 2 F)
    {Cw CF : ℝ} (hCw : 0 ≤ Cw)
    (hbw : ∀ x, |partialDeriv k w x| ≤ Cw * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      (∀ a, |partialDeriv a (partialDeriv k w) x| ≤ Cw * japaneseBracket x ^ (-((d : ℝ) + 3))))
    (hbF : ∀ x, |F x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)) ∧
      (∀ a, |partialDeriv a F x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3))) ∧
      (∀ a b, |partialDeriv a (partialDeriv b F) x| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)))) :
    ∫ x, partialDeriv k (partialDeriv k w) x * partialDeriv i F x =
      ∫ x, partialDeriv i (partialDeriv k w) x * partialDeriv k F x := by
  set M := max Cw CF
  have hM : 0 ≤ M := le_trans hCw (le_max_left _ _)
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      M ^ 2 * japaneseBracket x ^ (-((d : ℝ) + 3))) volume :=
    (integrable_japaneseBracket_rpow_neg (r := (d : ℝ) + 3) (by linarith)).const_mul (M ^ 2)
  have hpd_c : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 2 f →
      ∀ a, Continuous (partialDeriv a f) := fun {f} hf a ↦ by
    have hfn : partialDeriv a f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single a 1) :=
      funext fun x ↦ partialDeriv_apply a f x
    rw [hfn]; exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpd_d : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 2 f →
      ∀ a x, DifferentiableAt ℝ (partialDeriv a f) x := fun {f} hf a x ↦ by
    have hfn : partialDeriv a f = fun w ↦ fderiv ℝ f w (EuclideanSpace.single a 1) :=
      funext fun w ↦ partialDeriv_apply a f w
    rw [hfn]
    exact (((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero x)
  have hpd2_c : ∀ a b, Continuous (partialDeriv a (partialDeriv b F)) := fun a b ↦ by
    have hfn : partialDeriv a (partialDeriv b F) =
        fun x ↦ fderiv ℝ (fderiv ℝ F) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) :=
      funext fun x ↦ partialDeriv_eq_fderiv_fderiv hF a b x
    rw [hfn]
    exact ((((hF.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).clm_apply continuous_const)
  have hle_M : ∀ {a b : ℝ} {x : EuclideanSpace ℝ (Fin d)},
      |a| ≤ Cw * japaneseBracket x ^ (-((d : ℝ) + 3)) →
      |b| ≤ CF * japaneseBracket x ^ (-((d : ℝ) + 3)) →
      ‖a * b‖ ≤ M ^ 2 * japaneseBracket x ^ (-((d : ℝ) + 3)) := fun {a b x} ha hb ↦
    sq_abs_le_rpow_of_decay hM
      (ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (japaneseBracket_nonneg x) _)))
      (hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (japaneseBracket_nonneg x) _)))
  have hstep1 : ∫ x, partialDeriv k (partialDeriv k w) x * partialDeriv i F x =
      -∫ x, partialDeriv k w x * partialDeriv k (partialDeriv i F) x := by
    have h1 := integral_mul_partialDeriv_eq_neg k (f := partialDeriv i F) (g := partialDeriv k w)
      (hdom.mono' ((hpd2_c k i).mul hw.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [mul_comm]; exact hle_M (hbw x).1 ((hbF x).2.2 k i)))
      (hdom.mono' ((hpd_c hF i).mul (hpd_c hw k)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [mul_comm]; exact hle_M ((hbw x).2 k) ((hbF x).2.1 i)))
      (hdom.mono' ((hpd_c hF i).mul hw.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [mul_comm]; exact hle_M (hbw x).1 ((hbF x).2.1 i)))
      (hpd_d hF i) (fun x ↦ hw.differentiable (by simp) x)
    have hl : (fun x ↦ partialDeriv k (partialDeriv k w) x * partialDeriv i F x) =
        fun x ↦ partialDeriv i F x * partialDeriv k (partialDeriv k w) x :=
      funext fun x ↦ mul_comm _ _
    have hr : (fun x ↦ partialDeriv k w x * partialDeriv k (partialDeriv i F) x) =
        fun x ↦ partialDeriv k (partialDeriv i F) x * partialDeriv k w x :=
      funext fun x ↦ mul_comm _ _
    rw [hl, hr, h1]
  have hstep2 : ∫ x, partialDeriv k w x * partialDeriv k (partialDeriv i F) x =
      ∫ x, partialDeriv k w x * partialDeriv i (partialDeriv k F) x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [partialDeriv_comm hF k i x]
  have hstep3 : ∫ x, partialDeriv k w x * partialDeriv i (partialDeriv k F) x =
      -∫ x, partialDeriv i (partialDeriv k w) x * partialDeriv k F x :=
    integral_mul_partialDeriv_eq_neg i (f := partialDeriv k w) (g := partialDeriv k F)
      (hdom.mono' ((hpd_c hw i).mul (hpd_c hF k)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hle_M ((hbw x).2 i) ((hbF x).2.1 k)))
      (hdom.mono' (hw.continuous.mul (hpd2_c i k)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hle_M (hbw x).1 ((hbF x).2.2 i k)))
      (hdom.mono' (hw.continuous.mul (hpd_c hF k)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ hle_M (hbw x).1 ((hbF x).2.1 k)))
      (fun x ↦ hw.differentiable (by simp) x) (hpd_d hF k)
  rw [hstep1, hstep2, hstep3, neg_neg]

end EnergyHelpers


end

end PaperLib.Analysis.ParabolicCauchyRegularity
