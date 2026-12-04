module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.BirkhoffRatioDichotomy
public import PaperLib.Dynamics.ThermodynamicFormalism.MultifractalSlope
public import PaperLib.Dynamics.ThermodynamicFormalism.RuelleAnalytics
import PaperLib.Dynamics.HyperbolicMarkovCoding.BranchEntropy
import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Concrete Witnesses for Multifractal Slope and Proportional Potentials

Provides verified concrete instantiations of the multifractal slope function
`Dynamics.sftSlopeBeta`, invariant-measure ratio endpoints `Dynamics.invRatioInf` /
`Dynamics.invRatioSup`, and Legendre conjugate `Dynamics.sftBetaStar` from
`PaperLib.Dynamics.ThermodynamicFormalism.MultifractalSlope`:

- Non-degenerate Bernoulli `(1/3, 2/3)` multifractal witness on the full shift `FullRel (Fin 2)`
  (`Dynamics.bernoulli_negLogTwo_cylinder_witness`): `P(ψ) = 0`, explicit slope formula
  `β(q) = log((1/3)^q + (2/3)^q) / log 2`, strict ratio interval `log(3/2) / log 2 < log 3 / log 2`,
  and positive Legendre value at the `q = 1` interior slope.
- General proportional-potential reduction (`Dynamics.sftSlopeBeta_smul_self`): for any primitive
  SFT `T`, `ψ = s • φ`, `β(q) = β_0 - s * q` and `invRatioInf = s = invRatioSup`.
- Degenerate balanced proportional witness (`Dynamics.bernoulli_proportional_witness`):
  `φ = ψ ≡ -log 2` on `FullRel (Fin 2)`, with `β(q) = 1 - q`, `invRatioInf = invRatioSup = 1`,
  and `β*(1) = 1`.

## Main declarations

- `Dynamics.bernoulli_negLogTwo_cylinder_witness`
- `Dynamics.sftSlopeBeta_smul_self`
- `Dynamics.bernoulli_proportional_witness`
-/

public section

open Filter MeasureTheory

namespace Dynamics

private lemma convexOn_le_add_deriv_witness {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {q r : ℝ} (hq : DifferentiableAt ℝ f q) :
    f q + deriv f q * (r - q) ≤ f r := by
  rcases lt_trichotomy q r with hlt | rfl | hgt
  · have hs := hf.deriv_le_slope (Set.mem_univ q) (Set.mem_univ r) hlt hq
    rw [slope_def_field] at hs
    have hmul := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hlt.le)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul
    linarith
  · simp
  · have hs := hf.slope_le_deriv (Set.mem_univ r) (Set.mem_univ q) hgt hq
    rw [slope_def_field] at hs
    have hmul := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hgt.le)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')] at hmul
    linarith

private lemma isOneSidedHolder_coordZero_finTwo {f : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ x, |f x| ≤ B)
    (hdep : ∀ x y : OneSidedMarkovSpace (FullRel (Fin 2)), x.1 0 = y.1 0 → f x = f y) :
    IsOneSidedHolder (1 / 2) f := by
  refine (isOneSidedHolder_of_bounds (by norm_num : (0 : ℝ) < 1 / 2) hB (by positivity : 0 ≤ 2 * B)
    hfB fun k x y hxy ↦ ?_).1
  cases k with
  | zero =>
    rw [pow_zero, mul_one]
    exact (abs_sub _ _).trans (by linarith [hfB x, hfB y])
  | succ k =>
    have h0 : x.1 0 = y.1 0 := hxy 0 (Nat.zero_lt_succ k)
    rw [hdep x y h0, sub_self, abs_zero]
    positivity

private lemma sftTopologicalPressure_coordZero_finTwo
    (a b : ℝ) :
    sftTopologicalPressure (FullRel (Fin 2))
      (fun x : OneSidedMarkovSpace (FullRel (Fin 2)) ↦ if x.1 0 = 0 then a else b) =
      Real.log (Real.exp a + Real.exp b) := by
  let f : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ := fun x ↦ if x.1 0 = 0 then a else b
  let c := Real.exp a + Real.exp b
  have hstep : ∀ x : OneSidedMarkovSpace (FullRel (Fin 2)),
      sftTransferOp (FullRel (Fin 2)) f (fun _ ↦ 1) x = c := fun x ↦ by
    rw [sftTransferOp_apply, sftBranchTransferOp_def, Fin.sum_univ_two]
    have hdom0 : x ∈ oneSidedBranchDomain (FullRel (Fin 2)) (0 : Fin 2) :=
      mem_oneSidedBranchDomain_iff.mpr trivial
    have hdom1 : x ∈ oneSidedBranchDomain (FullRel (Fin 2)) (1 : Fin 2) :=
      mem_oneSidedBranchDomain_iff.mpr trivial
    rw [branchWeight_of_mem hdom0, branchWeight_of_mem hdom1]
    have h0 : (oneSidedInverseBranch (FullRel (Fin 2)) 0 x).1 0 = 0 := by
      rw [oneSidedInverseBranch_of_mem hdom0, oneSidedMarkovCons_val_zero]
    have h1 : (oneSidedInverseBranch (FullRel (Fin 2)) 1 x).1 0 = 1 := by
      rw [oneSidedInverseBranch_of_mem hdom1, oneSidedMarkovCons_val_zero]
    simp [f, h0, h1, c]
  have hiter : ∀ (n : ℕ) (x : OneSidedMarkovSpace (FullRel (Fin 2))),
      (sftTransferOp (FullRel (Fin 2)) f)^[n] (fun _ ↦ 1) x = c ^ n := fun n x ↦ by
    induction n generalizing x with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',
        show (sftTransferOp (FullRel (Fin 2)) f)^[k] (fun _ ↦ 1) = (c ^ k) • (fun _ ↦ 1) from
          funext fun y ↦ by simp [ih y],
        sftTransferOp_smul, hstep x, pow_succ', mul_comm]
  have hZ : ∀ n : ℕ, sftPartitionSum (FullRel (Fin 2)) f n = c ^ n := fun n ↦ by
    rw [sftPartitionSum_def]
    have hx₀ : OneSidedMarkovSpace (FullRel (Fin 2)) := constOneSidedFull 0
    have hr : (Set.range fun x : OneSidedMarkovSpace (FullRel (Fin 2)) ↦
        (sftTransferOp (FullRel (Fin 2)) f)^[n] (fun _ ↦ 1) x) = {c ^ n} := by
      ext r
      simp only [Set.mem_range, hiter n, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨hx₀, h.symm⟩⟩
    rw [hr, csSup_singleton]
  refine sftTopologicalPressure_eq_of_tendsto ?_
  have hconst : (fun n : ℕ ↦ Real.log (sftPartitionSum (FullRel (Fin 2)) f n) / (n : ℝ))
      =ᶠ[atTop] (fun _ : ℕ ↦ Real.log c) :=
    eventually_atTop.mpr ⟨1, fun n hn ↦ by
      dsimp only
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hZ n, Real.log_pow, mul_div_cancel_left₀ _ hn0]⟩
  exact tendsto_const_nhds.congr' hconst.symm

/-- **Non-degenerate Bernoulli `(1/3, 2/3)` multifractal witness** on `FullRel (Fin 2)`:
for `φ ≡ -log 2` and `ψ(x) = log(1/3)` on `[0]` and `log(2/3)` on `[1]`, we have
`P(ψ) = 0`, closed-form slope `β(q) = log((1/3)^q + (2/3)^q) / log 2` with `β(0) = 1, β(1) = 0`,
non-degenerate ratio spectrum `invRatioInf = log(3/2) / log 2 < log 3 / log 2 = invRatioSup`,
and positive Legendre value at the `q = 1` interior slope. -/
theorem bernoulli_negLogTwo_cylinder_witness :
    let φ : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ := fun _ ↦ -Real.log 2
    let ψ : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ :=
      fun x ↦ if x.1 0 = 0 then Real.log (1 / 3) else Real.log (2 / 3)
    IsOneSidedHolder (1 / 2) φ ∧ IsOneSidedHolder (1 / 2) ψ ∧ (∀ x, φ x < 0) ∧
      sftTopologicalPressure (FullRel (Fin 2)) ψ = 0 ∧
      (∀ q : ℝ, sftSlopeBeta (FullRel (Fin 2)) φ ψ q =
        Real.log ((1 / 3 : ℝ) ^ q + (2 / 3 : ℝ) ^ q) / Real.log 2) ∧
      sftSlopeBeta (FullRel (Fin 2)) φ ψ 0 = 1 ∧
      sftSlopeBeta (FullRel (Fin 2)) φ ψ 1 = 0 ∧
      invRatioInf (FullRel (Fin 2)) φ ψ = Real.log (3 / 2) / Real.log 2 ∧
      invRatioSup (FullRel (Fin 2)) φ ψ = Real.log 3 / Real.log 2 ∧
      invRatioInf (FullRel (Fin 2)) φ ψ < invRatioSup (FullRel (Fin 2)) φ ψ ∧
      sftBetaStar (FullRel (Fin 2)) φ ψ
        ((1 / 3 * Real.log 3 + 2 / 3 * Real.log (3 / 2)) / Real.log 2) =
        (1 / 3 * Real.log 3 + 2 / 3 * Real.log (3 / 2)) / Real.log 2 := by
  intro φ ψ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hφ : IsOneSidedHolder (1 / 2) φ := isOneSidedHolder_const (by norm_num) (-Real.log 2)
  have hψ : IsOneSidedHolder (1 / 2) ψ :=
    isOneSidedHolder_coordZero_finTwo
      (B := max |Real.log (1 / 3)| |Real.log (2 / 3)|)
      (le_max_of_le_left (abs_nonneg _))
      (fun x ↦ by dsimp [ψ]; split_ifs <;> simp)
      (fun x y hxy ↦ by simp [ψ, hxy])
  have hφ_neg : ∀ x, φ x < 0 := fun _ ↦ neg_lt_zero.mpr hlog2
  have hprim : (Matrix.transitionMatrix ℝ (FullRel (Fin 2))).IsPrimitive :=
    isPrimitive_transitionMatrix_fullRel
  have hPψ : sftTopologicalPressure (FullRel (Fin 2)) ψ = 0 := by
    have h := sftTopologicalPressure_coordZero_finTwo (Real.log (1 / 3)) (Real.log (2 / 3))
    rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at h
    norm_num at h
    exact h
  have hβ_eq : ∀ q : ℝ, sftSlopeBeta (FullRel (Fin 2)) φ ψ q =
      Real.log ((1 / 3 : ℝ) ^ q + (2 / 3 : ℝ) ^ q) / Real.log 2 := fun q ↦ by
    let β := Real.log ((1 / 3 : ℝ) ^ q + (2 / 3 : ℝ) ^ q) / Real.log 2
    have hpot : β • φ + q • ψ =
        fun x : OneSidedMarkovSpace (FullRel (Fin 2)) ↦
          if x.1 0 = 0 then β * (-Real.log 2) + q * Real.log (1 / 3)
          else β * (-Real.log 2) + q * Real.log (2 / 3) := by
      ext x; dsimp [φ, ψ]; split_ifs <;> ring
    have hP0 : sftTopologicalPressure (FullRel (Fin 2)) (β • φ + q • ψ) = 0 := by
      rw [hpot, sftTopologicalPressure_coordZero_finTwo, Real.exp_add, Real.exp_add]
      have he1 : Real.exp (β * -Real.log 2) = ((1 / 3 : ℝ) ^ q + (2 / 3 : ℝ) ^ q)⁻¹ := by
        rw [show β * -Real.log 2 = -Real.log ((1 / 3 : ℝ) ^ q + (2 / 3 : ℝ) ^ q) by
            dsimp [β]; field_simp [hlog2.ne'],
          Real.exp_neg, Real.exp_log (by positivity)]
      have he2 : Real.exp (q * Real.log (1 / 3)) = (1 / 3 : ℝ) ^ q := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      have he3 : Real.exp (q * Real.log (2 / 3)) = (2 / 3 : ℝ) ^ q := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      rw [he1, he2, he3, ← mul_add, inv_mul_cancel₀ (by positivity), Real.log_one]
    exact (eq_sftSlopeBeta_of_sftTopologicalPressure_eq_zero hprim (by norm_num) (by norm_num)
      hφ hψ hφ_neg hP0).symm
  have hβ0 : sftSlopeBeta (FullRel (Fin 2)) φ ψ 0 = 1 := by
    rw [hβ_eq 0]; norm_num [div_self hlog2.ne']
  have hβ1 : sftSlopeBeta (FullRel (Fin 2)) φ ψ 1 = 0 := by
    rw [hβ_eq 1]; norm_num
  have h13 : -Real.log (1 / 3 : ℝ) = Real.log 3 := by rw [← Real.log_inv]; norm_num
  have h23 : -Real.log (2 / 3 : ℝ) = Real.log (3 / 2) := by rw [← Real.log_inv]; norm_num
  have hratio_Icc : ∀ r ∈ invariantMeasureRatios (FullRel (Fin 2)) φ ψ,
      r ∈ Set.Icc (Real.log (3 / 2) / Real.log 2) (Real.log 3 / Real.log 2) := by
    rintro _ ⟨ν, hprob, _, rfl⟩
    have hIφ : ∫ x, φ x ∂ν = -Real.log 2 := by simp [φ, probReal_univ]
    have hlo : ∀ x, Real.log (1 / 3) ≤ ψ x := fun x ↦ by
      dsimp [ψ]; split_ifs
      · exact le_rfl
      · exact Real.log_le_log (by norm_num) (by norm_num)
    have hhi : ∀ x, ψ x ≤ Real.log (2 / 3) := fun x ↦ by
      dsimp [ψ]; split_ifs
      · exact Real.log_le_log (by norm_num) (by norm_num)
      · exact le_rfl
    have hI_lo : Real.log (1 / 3) ≤ ∫ x, ψ x ∂ν := by
      simpa [probReal_univ] using integral_mono (integrable_const _)
        (hψ.integrable (by norm_num) ν) hlo
    have hI_hi : ∫ x, ψ x ∂ν ≤ Real.log (2 / 3) := by
      simpa [probReal_univ] using integral_mono (hψ.integrable (by norm_num) ν)
        (integrable_const _) hhi
    rw [hIφ, div_neg, ← neg_div]
    exact ⟨div_le_div_of_nonneg_right (by linarith [h23]) hlog2.le,
      div_le_div_of_nonneg_right (by linarith [h13]) hlog2.le⟩
  have hφ_m : Measurable φ := hφ.measurable (by norm_num)
  have hψ_m : Measurable ψ := hψ.measurable (by norm_num)
  have hmem_top : Real.log 3 / Real.log 2 ∈ invariantMeasureRatios (FullRel (Fin 2)) φ ψ := by
    have hp := periodic_measure_mem_invariantRatios hφ_m hψ_m (l := 1) (by decide) ![0]
      (fun _ ↦ trivial)
    have heq0 : periodicSeq (by decide : 0 < 1) ![0] = constOneSidedFull (0 : Fin 2) := by
      ext n; simp
    rw [periodicMarkovSeq_fullRel_eq_periodicSeq, heq0, birkhoffSum_one, birkhoffSum_one] at hp
    have hval : ψ (constOneSidedFull 0) / φ (constOneSidedFull 0) = Real.log 3 / Real.log 2 := by
      simp [φ, ψ, div_neg, ← neg_div]
    rwa [hval] at hp
  have hmem_bot : Real.log (3 / 2) / Real.log 2 ∈ invariantMeasureRatios (FullRel (Fin 2)) φ ψ := by
    have hp := periodic_measure_mem_invariantRatios hφ_m hψ_m (l := 1) (by decide) ![1]
      (fun _ ↦ trivial)
    have heq1 : periodicSeq (by decide : 0 < 1) ![1] = constOneSidedFull (1 : Fin 2) := by
      ext n; simp
    rw [periodicMarkovSeq_fullRel_eq_periodicSeq, heq1, birkhoffSum_one, birkhoffSum_one] at hp
    have hval : ψ (constOneSidedFull 1) / φ (constOneSidedFull 1) =
        Real.log (3 / 2) / Real.log 2 := by
      simp [φ, ψ, div_neg, ← neg_div, h23]
    rwa [hval] at hp
  obtain ⟨_, hbb, hba⟩ := invariantMeasureRatios_nonempty_bddBelow_bddAbove hprim
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hφ hψ hφ_neg
  have hinf_eq : invRatioInf (FullRel (Fin 2)) φ ψ = Real.log (3 / 2) / Real.log 2 :=
    le_antisymm (csInf_le hbb hmem_bot) (le_csInf ⟨_, hmem_bot⟩ fun r hr ↦ (hratio_Icc r hr).1)
  have hsup_eq : invRatioSup (FullRel (Fin 2)) φ ψ = Real.log 3 / Real.log 2 :=
    le_antisymm (csSup_le ⟨_, hmem_top⟩ fun r hr ↦ (hratio_Icc r hr).2) (le_csSup hba hmem_top)
  have hinf_lt_sup : invRatioInf (FullRel (Fin 2)) φ ψ < invRatioSup (FullRel (Fin 2)) φ ψ := by
    rw [hinf_eq, hsup_eq]
    exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) hlog2
  let α₁ := (1 / 3 * Real.log 3 + 2 / 3 * Real.log (3 / 2)) / Real.log 2
  have hstar_eq : sftBetaStar (FullRel (Fin 2)) φ ψ α₁ = α₁ := by
    have hd_pow1 : HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) ^ t)
        ((1 / 3 : ℝ) ^ (1 : ℝ) * Real.log (1 / 3)) 1 :=
      (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 1 / 3) 1).hasDerivAt
    have hd_pow2 : HasDerivAt (fun t : ℝ ↦ (2 / 3 : ℝ) ^ t)
        ((2 / 3 : ℝ) ^ (1 : ℝ) * Real.log (2 / 3)) 1 :=
      (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 2 / 3) 1).hasDerivAt
    have hd_sum : HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) ^ t + (2 / 3 : ℝ) ^ t)
        ((1 / 3 : ℝ) ^ (1 : ℝ) * Real.log (1 / 3) + (2 / 3 : ℝ) ^ (1 : ℝ) * Real.log (2 / 3)) 1 :=
      hd_pow1.add hd_pow2
    have hd_log : HasDerivAt
        (fun t : ℝ ↦ Real.log ((1 / 3 : ℝ) ^ t + (2 / 3 : ℝ) ^ t) / Real.log 2)
        (((1 / 3 : ℝ) ^ (1 : ℝ) * Real.log (1 / 3) + (2 / 3 : ℝ) ^ (1 : ℝ) * Real.log (2 / 3)) /
          ((1 / 3 : ℝ) ^ (1 : ℝ) + (2 / 3 : ℝ) ^ (1 : ℝ)) / Real.log 2) 1 :=
      (hd_sum.log (by norm_num)).div_const (Real.log 2)
    have hd_val : (((1 / 3 : ℝ) ^ (1 : ℝ) * Real.log (1 / 3) +
          (2 / 3 : ℝ) ^ (1 : ℝ) * Real.log (2 / 3)) /
          ((1 / 3 : ℝ) ^ (1 : ℝ) + (2 / 3 : ℝ) ^ (1 : ℝ)) / Real.log 2) = -α₁ := by
      have h13' : Real.log (1 / 3 : ℝ) = -Real.log 3 := by linarith [h13]
      have h23' : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2) := by linarith [h23]
      rw [Real.rpow_one, Real.rpow_one, h13', h23']
      dsimp [α₁]; norm_num; ring
    have hd_β : HasDerivAt (sftSlopeBeta (FullRel (Fin 2)) φ ψ) (-α₁) 1 := by
      have hcongr : sftSlopeBeta (FullRel (Fin 2)) φ ψ =
          fun t : ℝ ↦ Real.log ((1 / 3 : ℝ) ^ t + (2 / 3 : ℝ) ^ t) / Real.log 2 :=
        funext hβ_eq
      rw [hcongr, ← hd_val]
      exact hd_log
    have hconv := convexOn_sftSlopeBeta hprim (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      hφ hψ hφ_neg
    have htan : ∀ q : ℝ, sftSlopeBeta (FullRel (Fin 2)) φ ψ 1 + α₁ * 1 ≤
        sftSlopeBeta (FullRel (Fin 2)) φ ψ q + α₁ * q := fun q ↦ by
      have hle := convexOn_le_add_deriv_witness hconv (r := q) hd_β.differentiableAt
      rw [hd_β.deriv] at hle
      linarith
    have hbdd : BddBelow (Set.range fun q : ℝ ↦ sftSlopeBeta (FullRel (Fin 2)) φ ψ q + α₁ * q) :=
      ⟨sftSlopeBeta (FullRel (Fin 2)) φ ψ 1 + α₁ * 1, by rintro _ ⟨q, rfl⟩; exact htan q⟩
    have hinf_eq_1 : sftBetaStar (FullRel (Fin 2)) φ ψ α₁ =
        sftSlopeBeta (FullRel (Fin 2)) φ ψ 1 + α₁ * 1 :=
      le_antisymm (csInf_le hbdd ⟨1, rfl⟩) (le_csInf (Set.range_nonempty _) (by
        rintro _ ⟨q, rfl⟩; exact htan q))
    rw [hinf_eq_1, hβ1, zero_add, mul_one]
  exact ⟨hφ, hψ, hφ_neg, hPψ, hβ_eq, hβ0, hβ1, hinf_eq, hsup_eq, hinf_lt_sup, hstar_eq⟩

/-- For any proportional Hölder potential `ψ = s • φ` (`φ < 0`) on a primitive SFT `T`,
`sftSlopeBeta T φ (s • φ) q = sftSlopeBeta T φ 0 0 - s * q` and `invRatioInf = s = invRatioSup`. -/
theorem sftSlopeBeta_smul_self
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hφ_neg : ∀ x, φ x < 0)
    (s q : ℝ) :
    sftSlopeBeta T φ (s • φ) q = sftSlopeBeta T φ 0 0 - s * q ∧
      invRatioInf T φ (s • φ) = s ∧ invRatioSup T φ (s • φ) = s := by
  have hβ0 : sftTopologicalPressure T
      (sftSlopeBeta T φ 0 0 • φ + (0 : ℝ) • (0 : OneSidedMarkovSpace T → ℝ)) = 0 :=
    sftTopologicalPressure_sftSlopeBeta hprim hρ0 hρ1 hφ (isOneSidedHolder_const hρ0 0) hφ_neg 0
  have hpot : (sftSlopeBeta T φ 0 0 - s * q) • φ + q • (s • φ) =
      sftSlopeBeta T φ 0 0 • φ + (0 : ℝ) • (0 : OneSidedMarkovSpace T → ℝ) := by
    ext x; simp; ring
  have hP : sftTopologicalPressure T ((sftSlopeBeta T φ 0 0 - s * q) • φ + q • (s • φ)) = 0 := by
    rw [hpot]; exact hβ0
  have hβ_eq := (eq_sftSlopeBeta_of_sftTopologicalPressure_eq_zero hprim hρ0 hρ1 hφ (hφ.smul s)
    hφ_neg hP).symm
  have hsing : invariantMeasureRatios T φ (s • φ) = {s} := by
    ext r
    simp only [mem_invariantMeasureRatios_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ ?_⟩
    · rintro ⟨ν, hprob, _, rfl⟩
      obtain ⟨δ, _, _, hbd⟩ := invariantMeasureRatios_bdd hρ1 hφ (hφ.smul s) hφ_neg
      have hIφ_neg : ∫ x, φ x ∂ν < 0 := by linarith [(hbd hprob).1]
      have hnum : ∫ x, (s • φ) x ∂ν = s * ∫ x, φ x ∂ν := by
        simpa [smul_eq_mul] using integral_const_mul s φ
      rw [hnum, mul_div_cancel_right₀ _ hIφ_neg.ne]
    · rw [hr]
      obtain ⟨ν, ⟨hprob, hmp, _⟩, _⟩ := existsUnique_oneSided_equilibrium hprim hρ0 hρ1 hφ
      obtain ⟨δ, _, _, hbd⟩ := invariantMeasureRatios_bdd hρ1 hφ (hφ.smul s) hφ_neg
      have hIφ_neg : ∫ x, φ x ∂ν < 0 := by linarith [(hbd hprob).1]
      have hnum : ∫ x, (s • φ) x ∂ν = s * ∫ x, φ x ∂ν := by
        simpa [smul_eq_mul] using integral_const_mul s φ
      exact ⟨ν, hprob, hmp, by rw [hnum, mul_div_cancel_right₀ _ hIφ_neg.ne]⟩
  refine ⟨hβ_eq, ?_, ?_⟩
  · rw [invRatioInf_def, hsing, csInf_singleton]
  · rw [invRatioSup_def, hsing, csSup_singleton]

/-- **Degenerate proportional-potential witness** on `FullRel (Fin 2)` with `φ = ψ ≡ -log 2`:
`sftSlopeBeta (FullRel (Fin 2)) φ φ q = 1 - q`, `invRatioInf = invRatioSup = 1`, and
`sftBetaStar (FullRel (Fin 2)) φ φ 1 = 1`. -/
theorem bernoulli_proportional_witness :
    let φ : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ := fun _ ↦ -Real.log 2
    (∀ q : ℝ, sftSlopeBeta (FullRel (Fin 2)) φ φ q = 1 - q) ∧
      invRatioInf (FullRel (Fin 2)) φ φ = 1 ∧
      invRatioSup (FullRel (Fin 2)) φ φ = 1 ∧
      sftBetaStar (FullRel (Fin 2)) φ φ 1 = 1 := by
  intro φ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hφ : IsOneSidedHolder (1 / 2) φ := isOneSidedHolder_const (by norm_num) (-Real.log 2)
  have hφ_neg : ∀ x, φ x < 0 := fun _ ↦ neg_lt_zero.mpr hlog2
  have hprim : (Matrix.transitionMatrix ℝ (FullRel (Fin 2))).IsPrimitive :=
    isPrimitive_transitionMatrix_fullRel
  have hβ0_1 : sftSlopeBeta (FullRel (Fin 2)) φ 0 0 = 1 := by
    have hP : sftTopologicalPressure (FullRel (Fin 2))
        ((1 : ℝ) • φ + (0 : ℝ) • (0 : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ)) = 0 := by
      have hpot : (1 : ℝ) • φ + (0 : ℝ) • (0 : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ) =
          fun x ↦ if x.1 0 = 0 then -Real.log 2 else -Real.log 2 := by
        ext x; simp [φ]
      rw [hpot, sftTopologicalPressure_coordZero_finTwo, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    exact (eq_sftSlopeBeta_of_sftTopologicalPressure_eq_zero hprim (by norm_num) (by norm_num)
      hφ (isOneSidedHolder_const (by norm_num) 0) hφ_neg hP).symm
  have hsmul := fun q : ℝ ↦ sftSlopeBeta_smul_self hprim (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) hφ hφ_neg 1 q
  have hβ_eq : ∀ q : ℝ, sftSlopeBeta (FullRel (Fin 2)) φ φ q = 1 - q := fun q ↦ by
    have h := (hsmul q).1
    simpa [one_smul, hβ0_1] using h
  have hinf : invRatioInf (FullRel (Fin 2)) φ φ = 1 := by
    simpa [one_smul] using (hsmul 0).2.1
  have hsup : invRatioSup (FullRel (Fin 2)) φ φ = 1 := by
    simpa [one_smul] using (hsmul 0).2.2
  have hstar : sftBetaStar (FullRel (Fin 2)) φ φ 1 = 1 := by
    rw [sftBetaStar_def]
    have hrange : (Set.range fun q : ℝ ↦ sftSlopeBeta (FullRel (Fin 2)) φ φ q + 1 * q) = {1} := by
      ext r
      simp only [Set.mem_range, hβ_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨q, h⟩ ↦ by linarith, fun h ↦ ⟨0, by linarith⟩⟩
    rw [hrange, csInf_singleton]
  exact ⟨hβ_eq, hinf, hsup, hstar⟩

end Dynamics
