module

public import PaperLib.NumberTheory.ClassFieldHecke.Linnik.ZeroBounds

/-!
# Explicit-Formula Assembly and Power-Saving Bounds for Linnik's Theorem

We assemble the explicit-formula decomposition, main-term lower bounds, total critical-strip
zero-sum bound, power-saving analytic error bounds, and Linnik's theorem for large moduli over `ℚ`.

## Main declarations

- `TauCeti.LFunctions.exists_linnik_large`: existence of an absolute constant `L > 1` and threshold
  `d₀ ≥ 4` such that every coprime residue class `a mod d` with `d ≥ d₀` contains a prime
  `p ≡ a [MOD d]` with `(p : ℝ) ≤ (d : ℝ) ^ L`.
-/

public noncomputable section

open Complex Filter MeasureTheory _root_.NumberField Real Set
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators NumberField Topology

namespace TauCeti.LFunctions

/-! ### Section 1: Main Term and Explicit-Formula Identity -/

private def deuringFactor (d : ℕ) (hd : d ≠ 0)
    (exc : Option (RayClassCharacter (ratModulus d hd) × ℝ)) : ℝ :=
  match exc with
  | none => 1
  | some (_, β₁) => 3 * min 1 ((1 - β₁) * Real.log (d : ℝ))

private def mainTerm {d : ℕ} (hd : d ≠ 0) (ℓ : ℕ) (x : ℝ)
    (c_a : RayClassGroup (ratModulus d hd))
    (exc : Option (RayClassCharacter (ratModulus d hd) × ℝ)) : ℝ :=
  (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re -
    match exc with
    | none => 0
    | some (χ₁, β₁) =>
      ((((χ₁ c_a)⁻¹ : ℂˣ) : ℂ) *
        ((analyticOrderNatAt (rayClassHeckeL χ₁) (β₁ : ℂ) : ℂ) *
          bilatLaplace (linnikWeight ℓ) (-(β₁ : ℂ) * (Real.log x : ℂ)))).re

private def zeroTerm {d : ℕ} (hd : d ≠ 0) (ℓ : ℕ) (x : ℝ)
    (c_a : RayClassGroup (ratModulus d hd))
    (exc : Option (RayClassCharacter (ratModulus d hd) × ℝ))
    (χ : RayClassCharacter (ratModulus d hd)) (ρ : ℂ) : ℂ := by
  classical
  exact if exc = some (χ, ρ.re) ∧ ρ.im = 0 then 0
    else (((χ c_a)⁻¹ : ℂˣ) : ℂ) * criticalStrip.indicator (fun z : ℂ ↦
      (analyticOrderNatAt (rayClassHeckeL χ) z : ℂ) *
        bilatLaplace (linnikWeight ℓ) (-z * (Real.log x : ℂ))) ρ

private abbrev BandBound {d : ℕ} (hd : d ≠ 0) (C_LO : ℝ) : Prop :=
  ∀ (χ : RayClassCharacter (ratModulus d hd)) (t : ℝ),
    (rayClassBandZeroCount χ t 1 : ℝ) ≤
      C_LO * (Real.log ((NumberField.discr ℚ).natAbs * Ideal.absNorm
          (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
        (Module.finrank ℚ ℚ : ℝ) * Real.log (|t| + 3))

private abbrev ExcSpec {d : ℕ} (hd : d ≠ 0) (c_ZFR : ℝ)
    (exc : Option (RayClassCharacter (ratModulus d hd) × ℝ)) : Prop :=
  ∀ χ₁ β₁, exc = some (χ₁, β₁) →
    IsRealGaloisChar χ₁ ∧ 1 - c_ZFR / Real.log ((d : ℝ) * 3) < β₁ ∧ β₁ < 1 ∧
      rayClassHeckeL χ₁ (β₁ : ℂ) = 0 ∧ deriv (rayClassHeckeL χ₁) (β₁ : ℂ) ≠ 0

private abbrev ZFRBound {d : ℕ} (hd : d ≠ 0) (c_ZFR : ℝ)
    (exc : Option (RayClassCharacter (ratModulus d hd) × ℝ)) : Prop :=
  ∀ (χ : RayClassCharacter (ratModulus d hd)) (ρ : ℂ),
    ρ ∈ criticalStrip → rayClassHeckeL χ ρ = 0 →
      exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0 →
        c_ZFR / Real.log ((d : ℝ) * (|ρ.im| + 3)) ≤ 1 - ρ.re

private abbrev ZDEBound {d : ℕ} (hd : d ≠ 0) (δ₀ C_ZDE c_ZDE : ℝ) : Prop :=
  ∀ (σ T : ℝ), 1 - δ₀ ≤ σ → σ < 1 → 1 ≤ T →
    (rayClassFamilyZeroCount ℚ (ratModulus d hd) σ T : ℝ) ≤
        C_ZDE * T * ((d : ℝ) * T) ^ (c_ZDE * (1 - σ)) ∧
      ∀ (χ₁ : RayClassCharacter (ratModulus d hd)) (β₁ : ℝ),
        IsRealGaloisChar χ₁ → 0 < β₁ → β₁ < 1 → rayClassHeckeL χ₁ (β₁ : ℂ) = 0 →
          (rayClassFamilyZeroCountExcept ℚ (ratModulus d hd) χ₁ β₁ σ T : ℝ) ≤
            C_ZDE * min 1 ((1 - β₁) * Real.log ((d : ℝ) * T)) *
              ((d : ℝ) * T) ^ (c_ZDE * (1 - σ))

private def siegelTerm {d : ℕ} (hd : d ≠ 0) (ℓ : ℕ) (x : ℝ)
    (c_a : RayClassGroup (ratModulus d hd))
    (exc : Option (RayClassCharacter (ratModulus d hd) × ℝ))
    (χ : RayClassCharacter (ratModulus d hd)) : ℂ := by
  classical
  exact match exc with
    | none => 0
    | some (χ₁, β₁) => if χ = χ₁ then
        (((χ₁ c_a)⁻¹ : ℂˣ) : ℂ) * ((analyticOrderNatAt (rayClassHeckeL χ₁) (β₁ : ℂ) : ℂ) *
          bilatLaplace (linnikWeight ℓ) (-(β₁ : ℂ) * (Real.log x : ℂ))) else 0

private lemma mainTerm_lower_bounds {d ℓ : ℕ} (hd : d ≠ 0) (hd2 : 2 ≤ d) (hℓ : 4 ≤ ℓ)
    {L c_ZFR c_Stark : ℝ} (hL_gt1 : 1 < L)
    (hd_exp : Real.exp (2 * c_ZFR) ≤ (d : ℝ))
    (c_a : RayClassGroup (ratModulus d hd))
    (exc : Option (RayClassCharacter (ratModulus d hd) × ℝ))
    (hexc_spec : ExcSpec hd c_ZFR exc)
    (hStark_rat : ∀ {χ₁ : RayClassCharacter (ratModulus d hd)}, IsRealGaloisChar χ₁ →
      ∀ {β₁ : ℝ}, 0 < β₁ → β₁ < 1 → rayClassHeckeL χ₁ (β₁ : ℂ) = 0 →
        c_Stark / ((d : ℝ) ^ 2 * Real.log (d : ℝ)) ≤ 1 - β₁) :
    0 < deuringFactor d hd exc ∧
      (∀ χ₁ β₁, exc = some (χ₁, β₁) → 0 < β₁ ∧ (β₁ : ℂ) ∈ criticalStrip) ∧
      (1 / 4 : ℝ) * min 1 (c_Stark / ((d : ℝ) ^ 2)) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log ((d : ℝ) ^ L) : ℂ))).re ≤
          mainTerm hd ℓ ((d : ℝ) ^ L) c_a exc ∧
      (1 / 12 : ℝ) * deuringFactor d hd exc *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log ((d : ℝ) ^ L) : ℂ))).re ≤
          mainTerm hd ℓ ((d : ℝ) ^ L) c_a exc := by
  set x : ℝ := (d : ℝ) ^ L
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlogd_ge : (1 / 2 : ℝ) ≤ Real.log (d : ℝ) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hd_ge2]
  have hx1 : 1 < x := Real.one_lt_rpow (by linarith) (by linarith)
  have hF_pos : 0 < (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re :=
    bilatLaplace_linnikWeight_neg_log_re_pos (by omega) hx1
  have hβ₁_mem : ∀ χ₁ β₁, exc = some (χ₁, β₁) →
      0 < β₁ ∧ (β₁ : ℂ) ∈ criticalStrip := fun χ₁ β₁ hex ↦ by
    obtain ⟨_, hβ_lo, hβ_hi, _, _⟩ := hexc_spec χ₁ β₁ hex
    have hlog3d : 2 * c_ZFR ≤ Real.log ((d : ℝ) * 3) := by
      have h1 := Real.log_le_log (Real.exp_pos _)
        (hd_exp.trans (by linarith : (d : ℝ) ≤ (d : ℝ) * 3))
      rwa [Real.log_exp] at h1
    have hdiv : c_ZFR / Real.log ((d : ℝ) * 3) ≤ 1 / 2 :=
      (div_le_iff₀ (Real.log_pos (by linarith))).mpr (by linarith)
    have hβ0 : 0 < β₁ := by linarith
    exact ⟨hβ0, (mem_criticalStrip_iff _).mpr ⟨by simp [hβ0], by simp [hβ_hi]⟩⟩
  have hμ_pos : 0 < deuringFactor d hd exc := by
    cases hex : exc with
    | none => simp [deuringFactor]
    | some p =>
      obtain ⟨_, _, hβ₁1, _, _⟩ := hexc_spec p.1 p.2 hex
      simp only [deuringFactor]
      have h1 : 0 < (1 - p.2) * Real.log (d : ℝ) := mul_pos (by linarith) (by linarith)
      positivity
  refine ⟨hμ_pos, hβ₁_mem, ?_⟩
  cases hex : exc with
  | none =>
    simp only [mainTerm, deuringFactor, sub_zero]
    have hmin1 : min 1 (c_Stark / ((d : ℝ) ^ 2)) ≤ 1 := min_le_left _ _
    exact ⟨by nlinarith, by nlinarith⟩
  | some p =>
    rcases p with ⟨χ₁, β₁⟩
    obtain ⟨hreal, _, hβ₁1, hz₁, hd₁⟩ := hexc_spec χ₁ β₁ hex
    have hβ₁0 : 0 < β₁ := (hβ₁_mem χ₁ β₁ hex).1
    have hord1 := analyticOrderNatAt_rayClassHeckeL_eq_one_of_simple χ₁ hβ₁1 hz₁ hd₁
    have hcoef : ((((χ₁ c_a)⁻¹ : ℂˣ) : ℂ) *
        bilatLaplace (linnikWeight ℓ) (-(β₁ : ℂ) * (Real.log x : ℂ))).re ≤
        (bilatLaplace (linnikWeight ℓ) (-(β₁ : ℂ) * (Real.log x : ℂ))).re := by
      have hre_le : (((χ₁ c_a)⁻¹ : ℂˣ) : ℂ).re ≤ 1 := by
        rcases hreal.apply_eq_one_or_neg_one c_a with h1 | h1
        · rw [show ((χ₁ c_a)⁻¹ : ℂˣ) = 1 by simp [Units.ext_iff, h1]]; norm_num
        · rw [show ((χ₁ c_a)⁻¹ : ℂˣ) = -1 by simp [Units.ext_iff, h1]]; norm_num
      have him0 := bilatLaplace_linnikWeight_neg_real_im (by omega : 1 ≤ ℓ) β₁ x
      have hFβ_nn : 0 ≤ (bilatLaplace (linnikWeight ℓ) (-(β₁ : ℂ) * (Real.log x : ℂ))).re := by
        have hxβ : 1 < x ^ β₁ := Real.one_lt_rpow hx1 hβ₁0
        have harg : -(β₁ : ℂ) * (Real.log x : ℂ) = -(Real.log (x ^ β₁) : ℂ) := by
          rw [Real.log_rpow (zero_lt_one.trans hx1)]; push_cast; ring
        rw [harg]
        exact (bilatLaplace_linnikWeight_neg_log_re_pos (by omega) hxβ).le
      simp only [Complex.mul_re, him0, mul_zero, sub_zero]
      nlinarith
    have hsub_ge := (by
      simpa only [one_mul] using
        bilatLaplace_linnikWeight_sub_siegel_ge (ℓ := ℓ) (by omega) hx1 hβ₁0 hβ₁1 (le_refl 1) :
      (1 / 4 : ℝ) * min 1 ((1 - β₁) * Real.log x) *
          (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re ≤
        (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re -
          (bilatLaplace (linnikWeight ℓ) (-(β₁ : ℂ) * (Real.log x : ℂ))).re).trans
      (sub_le_sub_left hcoef _)
    have hst := hStark_rat hreal hβ₁0 hβ₁1 hz₁
    have hlog_le_logx : Real.log (d : ℝ) ≤ Real.log x := by
      dsimp only [x]; rw [Real.log_rpow hd_pos]
      exact le_mul_of_one_le_left (by linarith) hL_gt1.le
    have hmin_stark : min 1 (c_Stark / ((d : ℝ) ^ 2)) ≤ min 1 ((1 - β₁) * Real.log x) := by
      refine min_le_min le_rfl ?_
      have h1 : c_Stark / ((d : ℝ) ^ 2) ≤ (1 - β₁) * Real.log (d : ℝ) :=
        (div_le_iff₀ (Real.log_pos (by linarith))).mp (by simpa [div_div, mul_comm] using hst)
      exact h1.trans (mul_le_mul_of_nonneg_left hlog_le_logx (by linarith))
    have hmin_μ : deuringFactor d hd (some (χ₁, β₁)) / 3 ≤ min 1 ((1 - β₁) * Real.log x) := by
      simp only [deuringFactor, show 3 * min 1 ((1 - β₁) * Real.log (d : ℝ)) / 3 =
        min 1 ((1 - β₁) * Real.log (d : ℝ)) by ring]
      exact min_le_min le_rfl (mul_le_mul_of_nonneg_left hlog_le_logx (by linarith))
    simp only [mainTerm, hord1, Nat.cast_one, one_mul]
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin_stark (by norm_num))
        hF_pos.le).trans hsub_ge
    · have h12 : (1 / 12 : ℝ) * deuringFactor d hd (some (χ₁, β₁)) ≤
          (1 / 4 : ℝ) * min 1 ((1 - β₁) * Real.log x) := by linarith
      exact (mul_le_mul_of_nonneg_right h12 hF_pos.le).trans hsub_ge

private lemma explicitFormula_sum_re_eq {d ℓ : ℕ} (hd : d ≠ 0) (hℓ : 4 ≤ ℓ) {x : ℝ} (hx1 : 1 < x)
    (c_a : RayClassGroup (ratModulus d hd))
    (exc : Option (RayClassCharacter (ratModulus d hd) × ℝ))
    (hβ₁_mem : ∀ χ₁ β₁, exc = some (χ₁, β₁) → 0 < β₁ ∧ (β₁ : ℂ) ∈ criticalStrip) :
    (∀ χ : RayClassCharacter (ratModulus d hd), Summable (zeroTerm hd ℓ x c_a exc χ)) ∧
      (∑ χ : RayClassCharacter (ratModulus d hd), (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
        ((Real.log x : ℂ)⁻¹ * ∑ᶠ n : ℕ, rayClassLogDerivCoeff χ n *
          (linnikWeight ℓ (Real.log (n : ℝ) / Real.log x) : ℂ))).re =
      mainTerm hd ℓ x c_a exc -
        (∑ χ : RayClassCharacter (ratModulus d hd), ∑' ρ : ℂ, zeroTerm hd ℓ x c_a exc χ ρ).re -
        (∑ χ : RayClassCharacter (ratModulus d hd), (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
          ((analyticOrderNatAt (rayClassHeckeL χ) 0 : ℂ) *
            bilatLaplace (linnikWeight ℓ) 0)).re +
        (∑ χ : RayClassCharacter (ratModulus d hd), (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ t : ℝ, (-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
                rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))) *
              bilatLaplace (linnikWeight ℓ)
                (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ)))).re := by
  classical
  let 𝔪 := ratModulus d hd
  have hEF (χ : RayClassCharacter 𝔪) :=
    heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}.2.2.2.2.1 ℚ 𝔪 χ
      (isAdmissibleContourWeight_linnikWeight (by omega : 3 ≤ ℓ)) hx1
  have hsum_zero (χ : RayClassCharacter 𝔪) : Summable (zeroTerm hd ℓ x c_a exc χ) := by
    have hs := ((hEF χ).1.mul_left (((χ c_a)⁻¹ : ℂˣ) : ℂ)).norm
    refine Summable.of_norm_bounded hs fun ρ ↦ ?_
    dsimp only [zeroTerm]; split_ifs with h
    · simp
    · exact le_rfl
  refine ⟨hsum_zero, ?_⟩
  have heq (χ : RayClassCharacter 𝔪) :
      (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
        ((Real.log x : ℂ)⁻¹ * ∑ᶠ n : ℕ, rayClassLogDerivCoeff χ n *
          (linnikWeight ℓ (Real.log (n : ℝ) / Real.log x) : ℂ)) =
      (((χ c_a)⁻¹ : ℂˣ) : ℂ) * Set.indicator ({1} : Set (RayClassCharacter 𝔪))
        (fun _ ↦ bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))) χ -
      (∑' ρ : ℂ, zeroTerm hd ℓ x c_a exc χ ρ + siegelTerm hd ℓ x c_a exc χ) -
      (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
        ((analyticOrderNatAt (rayClassHeckeL χ) 0 : ℂ) * bilatLaplace (linnikWeight ℓ) 0) +
      (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ, (-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
              rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))) *
            bilatLaplace (linnikWeight ℓ)
              (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))) := by
    rw [(hEF χ).2.2, mul_add, mul_sub, mul_sub, ← tsum_mul_left]
    congr 1; congr 1; congr 1
    cases hex : exc with
    | none =>
      simp only [siegelTerm, add_zero]
      exact tsum_congr fun ρ ↦ by simp [zeroTerm]
    | some p =>
      rcases p with ⟨χ₁, β₁⟩
      by_cases hχ : χ = χ₁
      · subst hχ
        simp only [siegelTerm, ↓reduceIte]
        have hmem := (hβ₁_mem χ β₁ hex).2
        have hs' := (hEF χ).1.mul_left (((χ c_a)⁻¹ : ℂˣ) : ℂ)
        rw [hs'.tsum_eq_add_tsum_ite (β₁ : ℂ), add_comm]
        congr 1
        · refine tsum_congr fun ρ ↦ ?_
          dsimp only [zeroTerm]; split_ifs with h1 h2 h3
          · rfl
          · exfalso; apply h2; exact ⟨by rw [h1]; simp, by rw [h1]; simp⟩
          · exact absurd (Complex.ext (by simpa using h3.1.symm) (by simp [h3.2])) h1
          · rfl
        · simp [Set.indicator_of_mem hmem]
      · simp only [siegelTerm, ite_eq_right (fun h ↦ absurd h hχ), add_zero]
        exact tsum_congr fun ρ ↦ by simp [zeroTerm, Ne.symm hχ]
  have hsum_all := Finset.sum_congr
    (rfl : (Finset.univ : Finset (RayClassCharacter 𝔪)) = Finset.univ) fun χ _ ↦ heq χ
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_all
  have hmain_sum : (∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
      Set.indicator ({1} : Set (RayClassCharacter 𝔪))
        (fun _ ↦ bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))) χ) =
      bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ)) := by
    rw [Finset.sum_eq_single 1
      (fun χ _ hχ1 ↦ by simp [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hχ1)])
      (fun h ↦ absurd (Finset.mem_univ 1) h)]
    simp
  have hsieg_sum : (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re -
      (∑ χ : RayClassCharacter 𝔪, siegelTerm hd ℓ x c_a exc χ).re =
      mainTerm hd ℓ x c_a exc := by
    cases exc with
    | none => simp [siegelTerm, mainTerm]
    | some p =>
      rcases p with ⟨χ₁, β₁⟩
      rw [Finset.sum_eq_single χ₁ (fun χ _ hne ↦ by simp [siegelTerm, hne])
        (fun h ↦ absurd (Finset.mem_univ χ₁) h)]
      simp [siegelTerm, mainTerm]
  rw [hmain_sum] at hsum_all
  have hre := congrArg Complex.re hsum_all
  simp only [Complex.add_re, Complex.sub_re] at hre
  linarith [hre, hsieg_sum]

/-! ### Section 2: Critical-Strip Zero-Sum Assembly and Power-Saving Error Bounds -/

private lemma zeroTerm_finite_sum_le {d ℓ M₀ : ℕ} (hd : d ≠ 0) (hd4 : 4 ≤ d) (hℓ4 : 4 ≤ ℓ)
    {C_LO c_ZFR δ₀ C_ZDE c_ZDE L : ℝ} (hCLO : 0 < C_LO) (hcZFR : 0 < c_ZFR)
    (hδ₀_pos : 0 < δ₀) (hδ₀_half : δ₀ < 1 / 2) (hCZDE : 0 < C_ZDE) (hcZDE : 1 ≤ c_ZDE)
    (hℓ_ge : c_ZDE * δ₀ + 2 ≤ (ℓ : ℝ)) (hL_ZDE : 2 * c_ZDE + 2 ≤ L)
    (hx_ge : Real.exp (2 * (ℓ : ℝ)) ≤ (d : ℝ) ^ L)
    (c_a : RayClassGroup (ratModulus d hd))
    (exc : Option (RayClassCharacter (ratModulus d hd) × ℝ))
    (hμ_pos : 0 < deuringFactor d hd exc)
    (hβ₁_mem : ∀ χ₁ β₁, exc = some (χ₁, β₁) → 0 < β₁ ∧ (β₁ : ℂ) ∈ criticalStrip)
    (hexc_spec : ExcSpec hd c_ZFR exc) (hband : BandBound hd C_LO)
    (hZFR : ZFRBound hd c_ZFR exc) (hZDE_d : ZDEBound hd δ₀ C_ZDE c_ZDE)
    (S : Finset ℂ) :
    (∑ ρ ∈ S, ∑ χ : RayClassCharacter (ratModulus d hd),
        ‖zeroTerm hd ℓ ((d : ℝ) ^ L) c_a exc χ ρ‖) ≤
      (5 * C_LO * Real.log (d : ℝ) * (Real.log ((d : ℝ) ^ L) / (ℓ : ℝ)) ^ ℓ +
        80 * C_LO * (4 : ℝ) ^ ℓ * Real.log (d : ℝ)) * ((d : ℝ) ^ L) ^ (-δ₀) * (d : ℝ) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log ((d : ℝ) ^ L) : ℂ))).re +
      4 * C_ZDE * deuringFactor d hd exc * (16 : ℝ) ^ ℓ * Real.exp c_ZDE *
        (Real.exp (-((L - c_ZDE) * c_ZFR / ((M₀ : ℝ) + 2))) + ((1 / 2 : ℝ) ^ M₀)) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log ((d : ℝ) ^ L) : ℂ))).re := by
  classical
  let 𝔪 := ratModulus d hd
  set x : ℝ := (d : ℝ) ^ L
  set μ : ℝ := deuringFactor d hd exc
  have hd2 : 2 ≤ d := by omega
  have hd_real4 : (4 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd4
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hx1 : 1 < x := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity)) hx_ge
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hF_pos : 0 < (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re :=
    bilatLaplace_linnikWeight_neg_log_re_pos (by omega) hx1
  let S_fl := S.filter fun ρ : ℂ ↦ ρ.re < 1 - δ₀
  let S_nr := S.filter fun ρ : ℂ ↦ ¬ ρ.re < 1 - δ₀
  have hS_split : (∑ ρ ∈ S, ∑ χ : RayClassCharacter 𝔪, ‖zeroTerm hd ℓ x c_a exc χ ρ‖) =
      (∑ χ : RayClassCharacter 𝔪, ∑ ρ ∈ S_fl, ‖zeroTerm hd ℓ x c_a exc χ ρ‖) +
      (∑ χ : RayClassCharacter 𝔪, ∑ ρ ∈ S_nr, ‖zeroTerm hd ℓ x c_a exc χ ρ‖) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun χ _ ↦
      (Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ ↦ ρ.re < 1 - δ₀) _).symm
  let F_fl : RayClassCharacter 𝔪 → Finset ℂ := fun χ ↦
    S_fl.filter fun ρ ↦ ρ ∈ criticalStrip ∧ ¬ (exc = some (χ, ρ.re) ∧ ρ.im = 0)
  let F_nr : RayClassCharacter 𝔪 → Finset ℂ := fun χ ↦
    S_nr.filter fun ρ ↦ ρ ∈ criticalStrip ∧ ¬ (exc = some (χ, ρ.re) ∧ ρ.im = 0)
  have hfilt_eq (T : Finset ℂ) (χ : RayClassCharacter 𝔪) :
      ∑ ρ ∈ T, ‖zeroTerm hd ℓ x c_a exc χ ρ‖ =
        ∑ ρ ∈ T.filter (fun ρ ↦ ρ ∈ criticalStrip ∧ ¬ (exc = some (χ, ρ.re) ∧ ρ.im = 0)),
          ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
            bilatLaplace (linnikWeight ℓ) (-ρ * (Real.log x : ℂ))‖ := by
    rw [← Finset.sum_filter_of_ne (p := fun ρ ↦
      ρ ∈ criticalStrip ∧ ¬ (exc = some (χ, ρ.re) ∧ ρ.im = 0))]
    · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      have ⟨_, hcs, hne⟩ := Finset.mem_filter.mp hρ; dsimp only [zeroTerm]
      rw [ite_eq_right (fun h ↦ absurd h hne), Set.indicator_of_mem hcs, norm_mul,
        norm_character_inv_apply, one_mul]
    · intro ρ _ hnz; dsimp only [zeroTerm] at hnz
      by_contra hnot; apply hnz
      by_cases hex' : exc = some (χ, ρ.re) ∧ ρ.im = 0
      · simp [hex']
      · have hcs : ρ ∉ criticalStrip := fun h ↦ hnot ⟨h, hex'⟩
        simp [hex', Set.indicator_of_notMem hcs]
  have hfl_tot : ∑ χ : RayClassCharacter 𝔪, ∑ ρ ∈ S_fl, ‖zeroTerm hd ℓ x c_a exc χ ρ‖ ≤
      (5 * C_LO * Real.log (d : ℝ) * (Real.log x / (ℓ : ℝ)) ^ ℓ +
        80 * C_LO * (4 : ℝ) ^ ℓ * Real.log (d : ℝ)) * x ^ (-δ₀) * (d : ℝ) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re := by
    calc ∑ χ : RayClassCharacter 𝔪, ∑ ρ ∈ S_fl, ‖zeroTerm hd ℓ x c_a exc χ ρ‖
        = ∑ χ : RayClassCharacter 𝔪, ∑ ρ ∈ F_fl χ, _ :=
            Finset.sum_congr rfl fun χ _ ↦ hfilt_eq S_fl χ
      _ ≤ ∑ _χ : RayClassCharacter 𝔪,
            (5 * C_LO * Real.log (d : ℝ) * (Real.log x / (ℓ : ℝ)) ^ ℓ +
              80 * C_LO * (4 : ℝ) ^ ℓ * Real.log (d : ℝ)) * x ^ (-δ₀) *
              (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re :=
            Finset.sum_le_sum fun χ _ ↦ farLeft_zeros_sum_le hd hd2 hℓ4 hCLO hx_ge hband χ
              (F_fl χ) fun ρ hρ ↦ by
                have ⟨h1, hcs, _⟩ := Finset.mem_filter.mp hρ
                exact ⟨hcs, (Finset.mem_filter.mp h1).2⟩
      _ ≤ _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              card_rayClassCharacter_ratModulus hd]
            have htot : (d.totient : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.totient_le d)
            nlinarith [show 0 ≤ (5 * C_LO * Real.log (d : ℝ) * (Real.log x / (ℓ : ℝ)) ^ ℓ +
              80 * C_LO * (4 : ℝ) ^ ℓ * Real.log (d : ℝ)) * x ^ (-δ₀) *
              (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re by positivity]
  have hZDE_F : ∀ (σ T : ℝ) (G : RayClassCharacter 𝔪 → Finset ℂ),
      1 - δ₀ ≤ σ → σ < 1 → 1 ≤ T → (∀ χ, G χ ⊆ F_nr χ) →
      (∀ χ, ∀ ρ ∈ G χ, ρ ∈ criticalStrip ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
      (∑ χ : RayClassCharacter 𝔪,
          ∑ ρ ∈ G χ, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
        C_ZDE * μ * T * ((d : ℝ) * T) ^ (c_ZDE * (1 - σ)) := by
    intro σ T G hσ_lo hσ_hi hT1 hsub hGbox
    obtain ⟨hZ1, hZ2⟩ := hZDE_d σ T hσ_lo hσ_hi hT1
    cases hex : exc with
    | none =>
      dsimp only [μ, deuringFactor]; rw [hex, mul_one]
      exact (rayClassFamilyZeroCount_bound hd G hGbox).trans hZ1
    | some p =>
      rcases p with ⟨χ₁, β₁⟩
      obtain ⟨hreal, _, hβ₁1, hz₁, _⟩ := hexc_spec χ₁ β₁ hex
      have hβ₁0 : 0 < β₁ := (hβ₁_mem χ₁ β₁ hex).1
      have hG' : ∀ χ, ∀ ρ ∈ G χ, ρ ∈ criticalStrip ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T ∧
          (χ, ρ) ≠ (χ₁, (β₁ : ℂ)) := fun χ ρ hρ ↦ by
        have hmem := hGbox χ ρ hρ
        refine ⟨hmem.1, hmem.2.1, hmem.2.2, fun heq ↦ ?_⟩
        have ⟨_, _, hne⟩ := Finset.mem_filter.mp (hsub χ hρ)
        apply hne; rw [hex]
        have hχeq : χ = χ₁ := (Prod.mk.inj heq).1
        have hρeq : ρ = (β₁ : ℂ) := (Prod.mk.inj heq).2
        exact ⟨by rw [hχeq, hρeq]; simp, by rw [hρeq]; simp⟩
      have hbd := (rayClassFamilyZeroCountExcept_bound hd χ₁ G hG').trans
        (hZ2 χ₁ β₁ hreal hβ₁0 hβ₁1 hz₁)
      have hmin := min_one_log_mul_le hd2 hβ₁1 hT1
      dsimp only [μ, deuringFactor]; rw [hex]
      calc _ ≤ C_ZDE * min 1 ((1 - β₁) * Real.log ((d : ℝ) * T)) *
            ((d : ℝ) * T) ^ (c_ZDE * (1 - σ)) := hbd
        _ ≤ C_ZDE * (3 * T * min 1 ((1 - β₁) * Real.log (d : ℝ))) *
            ((d : ℝ) * T) ^ (c_ZDE * (1 - σ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hCZDE.le) (by positivity)
        _ = _ := by ring
  have hnr_tot : ∑ χ : RayClassCharacter 𝔪, ∑ ρ ∈ S_nr, ‖zeroTerm hd ℓ x c_a exc χ ρ‖ ≤
      4 * C_ZDE * μ * (16 : ℝ) ^ ℓ * Real.exp c_ZDE *
        (Real.exp (-((L - c_ZDE) * c_ZFR / ((M₀ : ℝ) + 2))) + ((1 / 2 : ℝ) ^ M₀)) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re := by
    calc ∑ χ : RayClassCharacter 𝔪, ∑ ρ ∈ S_nr, ‖zeroTerm hd ℓ x c_a exc χ ρ‖
        = ∑ χ : RayClassCharacter 𝔪, ∑ ρ ∈ F_nr χ, _ :=
            Finset.sum_congr rfl fun χ _ ↦ hfilt_eq S_nr χ
      _ ≤ _ := nearRight_zeros_family_sum_le hd hδ₀_pos hδ₀_half hCZDE hcZDE hℓ4 hℓ_ge
            hL_ZDE hcZFR hμ_pos hd_real4 hx_ge F_nr hZDE_F fun χ ρ hρ ↦ by
            have ⟨h1, hcs, hne⟩ := Finset.mem_filter.mp hρ
            have hre : 1 - δ₀ ≤ ρ.re := by linarith [(Finset.mem_filter.mp h1).2]
            refine ⟨hcs, hre, fun hord ↦ ?_⟩
            have hρ1 : ρ ≠ 1 := fun h1 ↦ by
              have := (mem_criticalStrip_iff ρ).mp hcs |>.2
              rw [h1] at this; norm_num at this
            exact hZFR χ ρ hcs (rayClassHeckeL_eq_zero_of_pos_analyticOrderNatAt χ hρ1 hord)
              (by rw [not_and_or] at hne; exact hne)
  rw [hS_split]; exact add_le_add hfl_tot hnr_tot

private lemma zeroTerm_sum_norm_le {d ℓ M₀ : ℕ} (hd : d ≠ 0) (hd4 : 4 ≤ d) (hℓ4 : 4 ≤ ℓ)
    {C_LO c_ZFR δ₀ C_ZDE c_ZDE L : ℝ} (hCLO : 0 < C_LO) (hcZFR : 0 < c_ZFR)
    (hδ₀_pos : 0 < δ₀) (hδ₀_half : δ₀ < 1 / 2) (hCZDE : 0 < C_ZDE) (hcZDE : 1 ≤ c_ZDE)
    (hℓ_ge : c_ZDE * δ₀ + 2 ≤ (ℓ : ℝ)) (hL_ZDE : 2 * c_ZDE + 2 ≤ L)
    (hx_ge : Real.exp (2 * (ℓ : ℝ)) ≤ (d : ℝ) ^ L)
    (c_a : RayClassGroup (ratModulus d hd))
    (exc : Option (RayClassCharacter (ratModulus d hd) × ℝ))
    (hμ_pos : 0 < deuringFactor d hd exc)
    (hβ₁_mem : ∀ χ₁ β₁, exc = some (χ₁, β₁) → 0 < β₁ ∧ (β₁ : ℂ) ∈ criticalStrip)
    (hexc_spec : ExcSpec hd c_ZFR exc) (hband : BandBound hd C_LO)
    (hZFR : ZFRBound hd c_ZFR exc) (hZDE_d : ZDEBound hd δ₀ C_ZDE c_ZDE)
    (hsum_zero : ∀ χ : RayClassCharacter (ratModulus d hd),
      Summable (zeroTerm hd ℓ ((d : ℝ) ^ L) c_a exc χ)) :
    ‖∑ χ : RayClassCharacter (ratModulus d hd),
        ∑' ρ : ℂ, zeroTerm hd ℓ ((d : ℝ) ^ L) c_a exc χ ρ‖ ≤
      (5 * C_LO * Real.log (d : ℝ) * (Real.log ((d : ℝ) ^ L) / (ℓ : ℝ)) ^ ℓ +
        80 * C_LO * (4 : ℝ) ^ ℓ * Real.log (d : ℝ)) * ((d : ℝ) ^ L) ^ (-δ₀) * (d : ℝ) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log ((d : ℝ) ^ L) : ℂ))).re +
      4 * C_ZDE * deuringFactor d hd exc * (16 : ℝ) ^ ℓ * Real.exp c_ZDE *
        (Real.exp (-((L - c_ZDE) * c_ZFR / ((M₀ : ℝ) + 2))) + ((1 / 2 : ℝ) ^ M₀)) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log ((d : ℝ) ^ L) : ℂ))).re := by
  let 𝔪 := ratModulus d hd
  set x : ℝ := (d : ℝ) ^ L
  calc ‖∑ χ : RayClassCharacter 𝔪, ∑' ρ : ℂ, zeroTerm hd ℓ x c_a exc χ ρ‖
      ≤ ∑ χ : RayClassCharacter 𝔪, ‖∑' ρ : ℂ, zeroTerm hd ℓ x c_a exc χ ρ‖ := norm_sum_le _ _
    _ ≤ ∑ χ : RayClassCharacter 𝔪, ∑' ρ : ℂ, ‖zeroTerm hd ℓ x c_a exc χ ρ‖ :=
        Finset.sum_le_sum fun χ _ ↦ norm_tsum_le_tsum_norm (hsum_zero χ).norm
    _ = ∑' ρ : ℂ, ∑ χ : RayClassCharacter 𝔪, ‖zeroTerm hd ℓ x c_a exc χ ρ‖ :=
        (Summable.tsum_finsetSum (fun χ _ ↦ (hsum_zero χ).norm)).symm
    _ ≤ _ := Real.tsum_le_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (zeroTerm_finite_sum_le (M₀ := M₀) hd hd4 hℓ4 hCLO hcZFR hδ₀_pos hδ₀_half hCZDE hcZDE
          hℓ_ge hL_ZDE hx_ge c_a exc hμ_pos hβ₁_mem hexc_spec hband hZFR hZDE_d)

private lemma farLeft_power_saving {d ℓ : ℕ} (hℓ4 : 4 ≤ ℓ)
    {C_LO δ₀ L : ℝ} (hCLO : 0 < C_LO) (hδ₀_pos : 0 < δ₀) (hL_δ₀ : 4 / δ₀ + 10 ≤ L)
    (hL_gt1 : 1 < L) (hd_real4 : (4 : ℝ) ≤ (d : ℝ)) :
    let x : ℝ := (d : ℝ) ^ L
    let α : ℝ := 1 / (4 * ((ℓ : ℝ) + 2))
    let F : ℝ := (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re
    (5 * C_LO * Real.log (d : ℝ) * (Real.log x / (ℓ : ℝ)) ^ ℓ +
        80 * C_LO * (4 : ℝ) ^ ℓ * Real.log (d : ℝ)) * x ^ (-δ₀) * (d : ℝ) * F ≤
      (5 * C_LO * (L / (ℓ : ℝ)) ^ ℓ * α⁻¹ ^ (ℓ + 1) + 80 * C_LO * (4 : ℝ) ^ ℓ * α⁻¹) *
        (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) * F := by
  intro x α F
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hx1 : 1 < x := Real.one_lt_rpow (by linarith) (by linarith)
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_sum : α * ((ℓ : ℝ) + 1) ≤ 1 / 4 := by dsimp only [α]; field_simp; linarith
  have hF_pos : 0 < F := bilatLaplace_linnikWeight_neg_log_re_pos (by omega) hx1
  have hlogd_bd : Real.log (d : ℝ) ≤ α⁻¹ * (d : ℝ) ^ α :=
    (Real.log_le_rpow_div (by positivity) hα_pos).trans_eq (div_eq_inv_mul _ _)
  have hlogx_bd : Real.log x ≤ L * α⁻¹ * (d : ℝ) ^ α := by
    rw [show Real.log x = L * Real.log (d : ℝ) from Real.log_rpow hd_pos L]; nlinarith [hlogd_bd]
  have hlogx_pow : (Real.log x) ^ ℓ ≤ (L * α⁻¹) ^ ℓ * (d : ℝ) ^ ((ℓ : ℝ) * α) := by
    calc (Real.log x) ^ ℓ ≤ (L * α⁻¹ * (d : ℝ) ^ α) ^ ℓ := pow_le_pow_left₀ hlogx.le hlogx_bd ℓ
      _ = (L * α⁻¹) ^ ℓ * ((d : ℝ) ^ α) ^ ℓ := by rw [mul_pow]
      _ = (L * α⁻¹) ^ ℓ * (d : ℝ) ^ ((ℓ : ℝ) * α) := by
          rw [← Real.rpow_natCast ((d : ℝ) ^ α) ℓ, ← Real.rpow_mul hd_pos.le, mul_comm α]
  have hxd_1 : (d : ℝ) ^ α * (d : ℝ) ^ ((ℓ : ℝ) * α) * x ^ (-δ₀) * (d : ℝ) ≤
      (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) := by
    have hxδ : x ^ (-δ₀) = (d : ℝ) ^ (-(L * δ₀)) := by
      dsimp only [x]; rw [← Real.rpow_mul hd_pos.le]; ring_nf
    rw [hxδ, ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos, ← Real.rpow_add_one hd_pos.ne']
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have hLδ : 4 ≤ L * δ₀ := by
      have := mul_le_mul_of_nonneg_right hL_δ₀ hδ₀_pos.le
      rw [add_mul, div_mul_cancel₀ _ hδ₀_pos.ne'] at this; linarith [hδ₀_pos]
    linarith
  have hdx_2 : (d : ℝ) ^ α * x ^ (-δ₀) * (d : ℝ) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) := by
    have hge1 : (1 : ℝ) ≤ (d : ℝ) ^ ((ℓ : ℝ) * α) := Real.one_le_rpow (by linarith) (by positivity)
    exact (by nlinarith [show 0 ≤ (d : ℝ) ^ α * x ^ (-δ₀) * (d : ℝ) by positivity] :
      (d : ℝ) ^ α * x ^ (-δ₀) * (d : ℝ) ≤
        (d : ℝ) ^ α * (d : ℝ) ^ ((ℓ : ℝ) * α) * x ^ (-δ₀) * (d : ℝ)).trans hxd_1
  have ht1 : 5 * C_LO * Real.log (d : ℝ) * (Real.log x / (ℓ : ℝ)) ^ ℓ * x ^ (-δ₀) * (d : ℝ) ≤
      5 * C_LO * (L / (ℓ : ℝ)) ^ ℓ * α⁻¹ ^ (ℓ + 1) * (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) := by
    have hlog_pow : Real.log (d : ℝ) * (Real.log x / (ℓ : ℝ)) ^ ℓ ≤
        (L / (ℓ : ℝ)) ^ ℓ * α⁻¹ ^ (ℓ + 1) * ((d : ℝ) ^ α * (d : ℝ) ^ ((ℓ : ℝ) * α)) := by
      have h1 : (Real.log x / (ℓ : ℝ)) ^ ℓ ≤
          (L / (ℓ : ℝ)) ^ ℓ * α⁻¹ ^ ℓ * (d : ℝ) ^ ((ℓ : ℝ) * α) := by
        rw [div_pow, div_pow]
        calc (Real.log x) ^ ℓ / (ℓ : ℝ) ^ ℓ
            ≤ ((L * α⁻¹) ^ ℓ * (d : ℝ) ^ ((ℓ : ℝ) * α)) / (ℓ : ℝ) ^ ℓ :=
              div_le_div_of_nonneg_right hlogx_pow (by positivity)
          _ = _ := by rw [mul_pow]; ring
      calc Real.log (d : ℝ) * (Real.log x / (ℓ : ℝ)) ^ ℓ
          ≤ (α⁻¹ * (d : ℝ) ^ α) * ((L / (ℓ : ℝ)) ^ ℓ * α⁻¹ ^ ℓ * (d : ℝ) ^ ((ℓ : ℝ) * α)) :=
            mul_le_mul hlogd_bd h1 (by positivity) (by positivity)
        _ = _ := by rw [pow_succ]; ring
    calc 5 * C_LO * Real.log (d : ℝ) * (Real.log x / (ℓ : ℝ)) ^ ℓ * x ^ (-δ₀) * (d : ℝ)
        = 5 * C_LO * (Real.log (d : ℝ) * (Real.log x / (ℓ : ℝ)) ^ ℓ) * (x ^ (-δ₀) * (d : ℝ)) := by
          ring
      _ ≤ 5 * C_LO * ((L / (ℓ : ℝ)) ^ ℓ * α⁻¹ ^ (ℓ + 1) *
            ((d : ℝ) ^ α * (d : ℝ) ^ ((ℓ : ℝ) * α))) * (x ^ (-δ₀) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_pow (by positivity))
            (by positivity)
      _ = 5 * C_LO * (L / (ℓ : ℝ)) ^ ℓ * α⁻¹ ^ (ℓ + 1) *
            ((d : ℝ) ^ α * (d : ℝ) ^ ((ℓ : ℝ) * α) * x ^ (-δ₀) * (d : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hxd_1 (by positivity)
  have ht2 : 80 * C_LO * (4 : ℝ) ^ ℓ * Real.log (d : ℝ) * x ^ (-δ₀) * (d : ℝ) ≤
      80 * C_LO * (4 : ℝ) ^ ℓ * α⁻¹ * (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) := by
    calc 80 * C_LO * (4 : ℝ) ^ ℓ * Real.log (d : ℝ) * x ^ (-δ₀) * (d : ℝ)
        ≤ 80 * C_LO * (4 : ℝ) ^ ℓ * (α⁻¹ * (d : ℝ) ^ α) * x ^ (-δ₀) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlogd_bd (by positivity)) (by positivity)) (by positivity)
      _ = 80 * C_LO * (4 : ℝ) ^ ℓ * α⁻¹ * ((d : ℝ) ^ α * x ^ (-δ₀) * (d : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdx_2 (by positivity)
  rw [add_mul, add_mul, add_mul, add_mul, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (by simpa [mul_assoc] using ht1) hF_pos.le)
    (mul_le_mul_of_nonneg_right (by simpa [mul_assoc] using ht2) hF_pos.le)

/-! ### Section 3: Main Proof of Linnik's Theorem for Large Moduli -/

private lemma exists_M0_dyadic_tail (A : ℝ) :
    ∃ M₀ : ℕ, 4 * A * ((1 / 2 : ℝ) ^ M₀) ≤ 1 / 64 := by
  have htend : Tendsto (fun M : ℕ ↦ 4 * A * ((1 / 2 : ℝ) ^ M)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (4 * A)
  obtain ⟨M₀, hM⟩ := Filter.eventually_atTop.mp
    (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64)))
  exact ⟨M₀, (hM M₀ le_rfl).le⟩

private lemma exists_L_nr_exp_tail (A : ℝ) {c_ZDE c_ZFR : ℝ} (hcZFR : 0 < c_ZFR) (M₀ : ℕ) :
    ∃ L_exp : ℝ, 0 < L_exp ∧
      ∀ (L : ℝ), L_exp ≤ L →
        4 * A * Real.exp (-((L - c_ZDE) * c_ZFR / ((M₀ : ℝ) + 2))) ≤ 1 / 64 := by
  have htend : Tendsto (fun L : ℝ ↦ 4 * A * Real.exp (-((L - c_ZDE) * c_ZFR / ((M₀ : ℝ) + 2))))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun L : ℝ ↦ -((L - c_ZDE) * c_ZFR / ((M₀ : ℝ) + 2))) atTop atBot := by
      rw [tendsto_atBot]; intro b
      refine Filter.eventually_atTop.mpr
        ⟨c_ZDE + (-b) * ((M₀ : ℝ) + 2) / c_ZFR + 1, fun L hL ↦ ?_⟩
      nlinarith [show (L - c_ZDE) * c_ZFR / ((M₀ : ℝ) + 2) ≥ -b by
        rw [ge_iff_le, le_div_iff₀ (by positivity)]
        have : (-b) * ((M₀ : ℝ) + 2) ≤ (L - c_ZDE) * c_ZFR := by
          have := mul_le_mul_of_nonneg_right hL hcZFR.le
          linarith [(div_mul_cancel₀ ((-b) * ((M₀ : ℝ) + 2)) hcZFR.ne')]
        linarith]
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (4 * A)
  obtain ⟨L1, hL1⟩ := Filter.eventually_atTop.mp
    (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 64)))
  exact ⟨max L1 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun L hL ↦ (hL1 L ((le_max_left L1 1).trans hL)).le⟩

private noncomputable def errCoeff (ℓ : ℕ) (C_LO c_Stark L : ℝ) : ℝ :=
  let α : ℝ := 1 / (4 * ((ℓ : ℝ) + 2))
  (4 * (ℓ : ℝ) * (ℓ : ℝ) ^ (-((ℓ : ℝ))) * L ^ (ℓ + 1) * α⁻¹ ^ (ℓ + 1) +
      ((ℓ : ℝ) ^ (-((ℓ : ℝ))) * L ^ ℓ * α⁻¹ ^ ℓ) +
      3 * C_LO * (16 * (ℓ : ℝ)) ^ ℓ * (ℓ : ℝ) ^ (-((ℓ : ℝ))) * α⁻¹ +
      5 * C_LO * (L / (ℓ : ℝ)) ^ ℓ * α⁻¹ ^ (ℓ + 1) +
      80 * C_LO * (4 : ℝ) ^ ℓ * α⁻¹) /
    ((1 / 4 : ℝ) * min 1 c_Stark)

private lemma exists_d0_threshold (ℓ : ℕ) {c_ZFR C_err : ℝ} :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ Real.exp (2 * (ℓ : ℝ)) ≤ (d₀ : ℝ) ∧
      Real.exp (2 * c_ZFR) ≤ (d₀ : ℝ) ∧ C_err / (d₀ : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / 16 := by
  have htend : Tendsto (fun d : ℕ ↦ C_err / (d : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨d1, hd1⟩ := Filter.eventually_atTop.mp
    (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)))
  set d₀ := max (max 4 ⌈Real.exp (2 * (ℓ : ℝ))⌉₊) (max ⌈Real.exp (2 * c_ZFR)⌉₊ d1)
  refine ⟨d₀, (le_max_left _ _).trans (le_max_left _ _), ?_, ?_,
    (hd1 d₀ ((le_max_right _ _).trans (le_max_right _ _))).le⟩
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_left _ _)))
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))

private lemma linnik_large_contra_step {d a d₀ ℓ M₀ : ℕ} (hℓ4 : 4 ≤ ℓ)
    {C_LO c_ZFR δ₀ C_ZDE c_ZDE c_Stark L : ℝ} (hCLO : 0 < C_LO) (hcZFR : 0 < c_ZFR)
    (hδ₀_pos : 0 < δ₀) (hδ₀_half : δ₀ < 1 / 2) (hCZDE : 0 < C_ZDE) (hcZDE : 1 ≤ c_ZDE)
    (hcStark : 0 < c_Stark) (hℓ_ge : c_ZDE * δ₀ + 2 ≤ (ℓ : ℝ))
    (hL_gt1 : 1 < L) (hL_ZDE : 2 * c_ZDE + 2 ≤ L) (hL_δ₀ : 4 / δ₀ + 10 ≤ L)
    (hL_ℓ : 2 * (ℓ : ℝ) + 10 ≤ L) (hL_nr :
      4 * (12 * C_ZDE * (16 : ℝ) ^ ℓ * Real.exp c_ZDE) *
        Real.exp (-((L - c_ZDE) * c_ZFR / ((M₀ : ℝ) + 2))) ≤ 1 / 64)
    (hM₀ : 4 * (12 * C_ZDE * (16 : ℝ) ^ ℓ * Real.exp c_ZDE) * ((1 / 2 : ℝ) ^ M₀) ≤ 1 / 64)
    (hd₀_large : 4 ≤ d₀ ∧ Real.exp (2 * (ℓ : ℝ)) ≤ (d₀ : ℝ) ∧ Real.exp (2 * c_ZFR) ≤ (d₀ : ℝ) ∧
      errCoeff ℓ C_LO c_Stark L / (d₀ : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / 16)
    (fZFR : ∀ (hd : d ≠ 0), BandBound hd C_LO ∧
      (∀ (χ : RayClassCharacter (ratModulus d hd)),
        (∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 0 → s ≠ 0 → rayClassHeckeL χ s ≠ 0) ∧
        analyticOrderNatAt (rayClassHeckeL χ) 0 ≤ Module.finrank ℚ ℚ ∧
        ∀ t : ℝ,
          ‖-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
              rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
            C_LO * (Real.log ((NumberField.discr ℚ).natAbs * Ideal.absNorm
                (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
              (Module.finrank ℚ ℚ : ℝ) * Real.log (|t| + 3))) ∧
      ∃ exc : Option (RayClassCharacter (ratModulus d hd) × ℝ),
        ExcSpec hd c_ZFR exc ∧ ZFRBound hd c_ZFR exc)
    (hZDE_all : ∀ (hd : d ≠ 0), ZDEBound hd δ₀ C_ZDE c_ZDE)
    (hStark : ∀ (hd : d ≠ 0) {χ₁ : RayClassCharacter (ratModulus d hd)}, IsRealGaloisChar χ₁ →
      ∀ {β₁ : ℝ}, 0 < β₁ → β₁ < 1 → rayClassHeckeL χ₁ (β₁ : ℂ) = 0 →
        c_Stark / ((d : ℝ) ^ 2 * Real.log (d : ℝ)) ≤ 1 - β₁)
    (hd_ge : d₀ ≤ d) (hcop : Nat.Coprime a d) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD d] ∧ (p : ℝ) ≤ (d : ℝ) ^ L := by
  by_contra! hno
  have hd : d ≠ 0 := by omega
  have hd_real4 : (4 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr (hd₀_large.1.trans hd_ge)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  set x : ℝ := (d : ℝ) ^ L
  have hd_le_x : (d : ℝ) ≤ x :=
    (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) hL_gt1.le)
  have hx_ge : Real.exp (2 * (ℓ : ℝ)) ≤ x :=
    hd₀_large.2.1.trans ((Nat.cast_le.mpr hd_ge).trans hd_le_x)
  have hx1 : 1 < x := by linarith
  have hxd : (d : ℝ) < x ^ (1 / 2 : ℝ) := by
    calc (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (d : ℝ) ^ (L / 2) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
      _ = x ^ (1 / 2 : ℝ) := by dsimp only [x]; rw [← Real.rpow_mul hd_pos.le]; ring_nf
  let 𝔪 := ratModulus d hd
  let c_a : RayClassGroup 𝔪 := (ratModulusEquivZMod d hd).symm (ZMod.unitOfCoprime a hcop)
  obtain ⟨exc, hexc_spec, hZFR⟩ := (fZFR hd).2.2
  obtain ⟨hμ_pos, hβ₁_mem, hM_ge, hM_μ⟩ := mainTerm_lower_bounds hd (by omega) hℓ4 hL_gt1
    (hd₀_large.2.2.1.trans (Nat.cast_le.mpr hd_ge)) c_a exc hexc_spec
    (fun {_} hreal {_} hβ0 hβ1 hz ↦ hStark hd hreal hβ0 hβ1 hz)
  obtain ⟨hsum_zero, hEF_sum⟩ := explicitFormula_sum_re_eq hd hℓ4 hx1 c_a exc hβ₁_mem
  have hzero_sum_bd := zeroTerm_sum_norm_le (M₀ := M₀) hd (by omega) hℓ4 hCLO hcZFR hδ₀_pos
    hδ₀_half hCZDE hcZDE hℓ_ge hL_ZDE hx_ge c_a exc hμ_pos hβ₁_mem hexc_spec
    (fZFR hd).1 hZFR (hZDE_all hd) hsum_zero
  have hF_pos : 0 < (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re :=
    bilatLaplace_linnikWeight_neg_log_re_pos (by omega) hx1
  set A : ℝ := 12 * C_ZDE * (16 : ℝ) ^ ℓ * Real.exp c_ZDE
  have hnr_le_M : 4 * C_ZDE * deuringFactor d hd exc * (16 : ℝ) ^ ℓ * Real.exp c_ZDE *
      (Real.exp (-((L - c_ZDE) * c_ZFR / ((M₀ : ℝ) + 2))) + ((1 / 2 : ℝ) ^ M₀)) *
      (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re ≤
      (1 / 8 : ℝ) * mainTerm hd ℓ x c_a exc := by
    have hcoeff_le : 4 * C_ZDE * (16 : ℝ) ^ ℓ * Real.exp c_ZDE *
        (Real.exp (-((L - c_ZDE) * c_ZFR / ((M₀ : ℝ) + 2))) + ((1 / 2 : ℝ) ^ M₀)) ≤
        (1 / 96 : ℝ) := by
      rw [show 4 * C_ZDE * (16 : ℝ) ^ ℓ * Real.exp c_ZDE = A / 3 by dsimp only [A]; ring]
      nlinarith [hM₀, hL_nr]
    calc _ = (4 * C_ZDE * (16 : ℝ) ^ ℓ * Real.exp c_ZDE *
          (Real.exp (-((L - c_ZDE) * c_ZFR / ((M₀ : ℝ) + 2))) + ((1 / 2 : ℝ) ^ M₀))) *
          (deuringFactor d hd exc *
            (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re) := by ring
      _ ≤ (1 / 96 : ℝ) * (deuringFactor d hd exc *
            (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re) :=
          mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
      _ ≤ (1 / 8 : ℝ) * mainTerm hd ℓ x c_a exc := by linarith [hM_μ]
  have hM_d_low : (1 / 4 : ℝ) * min 1 c_Stark * (d : ℝ) ^ (-2 : ℝ) *
      (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re ≤
      mainTerm hd ℓ x c_a exc := by
    have hmin_d2 : min 1 c_Stark * (d : ℝ) ^ (-2 : ℝ) ≤ min 1 (c_Stark / (d : ℝ) ^ 2) := by
      have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hd_pos.le, Real.rpow_natCast,
        min_mul_of_nonneg _ _ (by positivity)]
      exact min_le_min (by simpa using inv_le_one_of_one_le₀ hd2_ge1) (by rw [div_eq_mul_inv])
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin_d2 (by norm_num))
      hF_pos.le).trans_eq' (by ring) |>.trans hM_ge
  obtain ⟨hlhs_d, horig_d, hleft_d⟩ := lhs_origin_left_power_saving hℓ4 hCLO hL_ℓ hd_real4 hx_ge
  have hfl_d := farLeft_power_saving hℓ4 hCLO hδ₀_pos hL_δ₀ hL_gt1 hd_real4
  set C_err : ℝ := errCoeff ℓ C_LO c_Stark L
  have hCerr_nn : 0 ≤ C_err := by dsimp only [C_err, errCoeff]; positivity
  have h4_le_M : 4 * (ℓ : ℝ) * (d : ℝ) * x ^ (1 / 2 : ℝ) * Real.log x + (d : ℝ) +
      3 * C_LO * (d : ℝ) * Real.log (d : ℝ) * (16 * (ℓ : ℝ) / Real.log x) ^ ℓ * x ^ (-(1 / 4 : ℝ)) +
      (5 * C_LO * Real.log (d : ℝ) * (Real.log x / (ℓ : ℝ)) ^ ℓ +
        80 * C_LO * (4 : ℝ) ^ ℓ * Real.log (d : ℝ)) * x ^ (-δ₀) * (d : ℝ) *
        (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re ≤
      (1 / 16 : ℝ) * mainTerm hd ℓ x c_a exc := by
    set α : ℝ := 1 / (4 * ((ℓ : ℝ) + 2))
    have hC_eq : C_err * ((1 / 4 : ℝ) * min 1 c_Stark) =
        4 * (ℓ : ℝ) * (ℓ : ℝ) ^ (-((ℓ : ℝ))) * L ^ (ℓ + 1) * α⁻¹ ^ (ℓ + 1) +
          ((ℓ : ℝ) ^ (-((ℓ : ℝ))) * L ^ ℓ * α⁻¹ ^ ℓ) +
          3 * C_LO * (16 * (ℓ : ℝ)) ^ ℓ * (ℓ : ℝ) ^ (-((ℓ : ℝ))) * α⁻¹ +
          (5 * C_LO * (L / (ℓ : ℝ)) ^ ℓ * α⁻¹ ^ (ℓ + 1) + 80 * C_LO * (4 : ℝ) ^ ℓ * α⁻¹) := by
      dsimp only [C_err, errCoeff, α]
      field_simp [show (0 : ℝ) < (1 / 4 : ℝ) * min 1 c_Stark by positivity]; ring
    have hpow_d0 : (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) =
        (d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hd_pos, sub_eq_add_neg]
    have hCerr_d : C_err * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 16 := by
      have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      calc C_err * (d : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ C_err * (d₀ : ℝ) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hd₀_pos (Nat.cast_le.mpr hd_ge) (by norm_num)) hCerr_nn
        _ = C_err / (d₀ : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_neg (Nat.cast_nonneg d₀), ← div_eq_mul_inv]
        _ ≤ 1 / 16 := hd₀_large.2.2.2
    calc _ ≤ (C_err * ((1 / 4 : ℝ) * min 1 c_Stark)) * (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) *
          (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re :=
          (add_le_add (add_le_add (add_le_add hlhs_d horig_d) hleft_d) hfl_d).trans_eq <| by
            rw [hC_eq]; dsimp only [x, α]; ring
      _ = (C_err * (d : ℝ) ^ (-(1 / 2 : ℝ))) * ((1 / 4 : ℝ) * min 1 c_Stark * (d : ℝ) ^ (-2 : ℝ) *
            (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re) := by rw [hpow_d0]; ring
      _ ≤ (1 / 16 : ℝ) * mainTerm hd ℓ x c_a exc :=
          mul_le_mul hCerr_d hM_d_low (by positivity) (by norm_num)
  have hlhs_re_le := lhs_re_le_of_no_prime_modEq hd hcop (by omega : 1 ≤ ℓ)
    (hd_real4.trans hd_le_x) hxd (fun p hp hm ↦ not_le.mpr (hno p hp hm))
  have horig_le :=
    origin_sum_norm_le hd (by omega : 1 ≤ ℓ) (fun χ ↦ ((fZFR hd).2.1 χ).2.1) c_a
  have hleft_le :=
    left_vertical_sum_norm_le hd (by omega) hℓ4 hCLO hx1 (fun χ t ↦ ((fZFR hd).2.1 χ).2.2 t) c_a
  have hre_zero := Complex.re_le_norm
    (∑ χ : RayClassCharacter 𝔪, ∑' ρ : ℂ, zeroTerm hd ℓ x c_a exc χ ρ)
  have hre_orig := (Complex.re_le_norm _).trans horig_le
  have hre_left : -(∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
            rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))) *
          bilatLaplace (linnikWeight ℓ)
            (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ)))).re ≤
      3 * C_LO * (d : ℝ) * Real.log (d : ℝ) * (16 * (ℓ : ℝ) / Real.log x) ^ ℓ *
        x ^ (-(1 / 4 : ℝ)) :=
    Complex.neg_re _ ▸ (Complex.re_le_norm _).trans (by rw [norm_neg]; exact hleft_le)
  have hM_pos : 0 < mainTerm hd ℓ x c_a exc := lt_of_lt_of_le (by positivity) hM_d_low
  linarith [hEF_sum, hlhs_re_le, hre_zero, hre_orig, hre_left, hzero_sum_bd, hnr_le_M, h4_le_M]

/-- **Linnik's theorem for large moduli**: there exist an absolute exponent `L > 1` and threshold
`d₀ ≥ 4` such that for all `d ≥ d₀` and `a` coprime to `d`, there is a prime `p ≡ a [MOD d]`
satisfying `(p : ℝ) ≤ (d : ℝ) ^ L`. -/
theorem exists_linnik_large :
    ∃ (L : ℝ) (d₀ : ℕ), 1 < L ∧ 4 ≤ d₀ ∧
      ∀ {d a : ℕ}, d₀ ≤ d → Nat.Coprime a d →
        ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD d] ∧ (p : ℝ) ≤ (d : ℝ) ^ L := by
  obtain ⟨c_ZFR, hcZFR, C_LO, hCLO, hZFR_all⟩ :=
    heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}.2.2.1
  obtain ⟨δ₀, hδ₀_pos, hδ₀_half, C_ZDE, hCZDE, c_ZDE, hcZDE, hZDE_all⟩ :=
    heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}.2.2.2.1
  obtain ⟨c_Stark, hcStark, hStark_rat⟩ := stark_rayClass_ratModulus
  set ℓ : ℕ := max 4 (Nat.ceil (c_ZDE * δ₀ + 2))
  have hℓ4 : 4 ≤ ℓ := le_max_left _ _
  have hℓ_ge : c_ZDE * δ₀ + 2 ≤ (ℓ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  set A : ℝ := 12 * C_ZDE * (16 : ℝ) ^ ℓ * Real.exp c_ZDE
  obtain ⟨M₀, hM₀⟩ := exists_M0_dyadic_tail A
  obtain ⟨L_exp, _, hL_exp⟩ := exists_L_nr_exp_tail A (c_ZDE := c_ZDE) hcZFR M₀
  set L : ℝ := max (max L_exp (2 * c_ZDE + 2)) (max (4 / δ₀ + 10) (2 * (ℓ : ℝ) + 10))
  have hL_gt1 : 1 < L := lt_of_lt_of_le (by linarith [hcZDE])
    ((le_max_right _ _).trans (le_max_left _ _))
  have hL_ZDE : 2 * c_ZDE + 2 ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hL_nr := hL_exp L ((le_max_left _ _).trans (le_max_left _ _))
  have hL_δ₀ : 4 / δ₀ + 10 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL_ℓ : 2 * (ℓ : ℝ) + 10 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨d₀, hd₀_large⟩ :=
    exists_d0_threshold ℓ (c_ZFR := c_ZFR) (C_err := errCoeff ℓ C_LO c_Stark L)
  refine ⟨L, d₀, hL_gt1, hd₀_large.1, fun {d a} hd_ge hcop ↦ ?_⟩
  refine linnik_large_contra_step hℓ4 hCLO hcZFR hδ₀_pos hδ₀_half hCZDE hcZDE hcStark hℓ_ge
    hL_gt1 hL_ZDE hL_δ₀ hL_ℓ hL_nr hM₀ hd₀_large
    (fun hd ↦ by simpa only [BandBound, ExcSpec, ZFRBound, modulusAnalyticConductor_ratModulus hd,
      Module.finrank_self, pow_one] using hZFR_all ℚ (ratModulus d hd))
    (fun hd σ T hσ1 hσ2 hT1 ↦ ?_) hStark_rat hd_ge hcop
  have hZ := hZDE_all ℚ (ratModulus d hd) σ T hσ1 hσ2 hT1
  rw [modulusAnalyticConductor_ratModulus hd, Module.finrank_self, pow_one] at hZ
  exact ⟨hZ.1.trans (by
    calc C_ZDE * ((d : ℝ) * T) ^ (c_ZDE * (1 - σ))
        = C_ZDE * 1 * ((d : ℝ) * T) ^ (c_ZDE * (1 - σ)) := by ring
      _ ≤ C_ZDE * T * ((d : ℝ) * T) ^ (c_ZDE * (1 - σ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT1 hCZDE.le) (by positivity)),
    hZ.2⟩

end TauCeti.LFunctions
