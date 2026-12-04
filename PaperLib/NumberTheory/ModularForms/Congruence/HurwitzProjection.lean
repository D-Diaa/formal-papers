module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ModularForms.Congruence.HurwitzEisenstein
public import PaperLib.NumberTheory.ModularForms.Congruence.HurwitzFourierSlice

import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Weight-Two Holomorphic Projections of Hurwitz Theta Products

This module derives `@[megatheorem_corollary]` modularity, slash-equivariance, moderate-growth,
and `q`-expansion formulas for the weight-$2$ holomorphic projections of
`ModularForm.progProj a b zagierEisensteinSeries` multiplied by coset theta pairs or
progression-projected theta series.

## Main declarations

- `PaperLib.ModularForm.hasModerateWeightTwoGrowth_progProj_zagier_mul_pair`,
  `PaperLib.ModularForm.hasModerateWeightTwoGrowth_progProj_zagier_mul_progProj_theta`,
  `PaperLib.ModularForm.progProj_zagier_mul_progProj_theta_slash_eq`,
  `PaperLib.ModularForm.hasModerateWeightTwoGrowth_progProj_zagier_mul_progProj_theta_slash`,
  `PaperLib.ModularForm.holomorphicProjection_progProj_zagier_mul_pair_mem_quasiModular`,
  `PaperLib.ModularForm.qExpansion_holomorphicProjection_progProj_zagier_mul_pair_coeff_zero`,
  `PaperLib.ModularForm.qExpansion_holomorphicProjection_progProj_zagier_mul_pair_coeff_pos`,
  `PaperLib.ModularForm.holomorphicProjection_progProj_zagier_mul_progProj_theta_mem_quasiModular`,
  and the constant- and positive-index `q`-expansion formulas
  `qExpansion_holomorphicProjection_progProj_zagier_mul_progProj_theta_coeff_zero`,
  `qExpansion_holomorphicProjection_progProj_zagier_mul_progProj_theta_coeff_pos`.
-/

public noncomputable section

open Asymptotics Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup MeasureTheory
open Real Set
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups ModularForm Topology

open ModularForm

namespace PaperLib.ModularForm

section MegatheoremCorollaries

private lemma progProj_zagier_mul_split (a : ℕ) (b : ℤ) (g : ℍ → ℂ) :
    (fun τ : ℍ ↦ progProj a b zagierEisensteinSeries τ * g τ) =
      (fun τ : ℍ ↦ progProj a b zagierHolPart τ * g τ) +
      (fun τ : ℍ ↦ progProj a b zagierNonholPart τ * g τ) := by
  ext τ
  rw [show zagierEisensteinSeries = zagierHolPart + zagierNonholPart from
    funext zagierEisensteinSeries_def, progProj_add, Pi.add_apply]
  ring

private lemma progProj_zagierHol_mul_props (a : ℕ) (b : ℤ) {g : ℍ → ℂ} (hgm : MDiff g)
    (hgp : ∀ τ : ℍ, g ((1 : ℝ) +ᵥ τ) = g τ) (hgb : IsBoundedAtImInfty g) :
    MDiff (fun τ ↦ progProj a b zagierHolPart τ * g τ) ∧
      Function.Periodic ((fun τ ↦ progProj a b zagierHolPart τ * g τ) ∘
        UpperHalfPlane.ofComplex) 1 ∧
      IsBoundedAtImInfty (fun τ ↦ progProj a b zagierHolPart τ * g τ) :=
  ⟨(progProj_mdifferentiable a b zagierHolPart_mdifferentiable).mul hgm,
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      simp [progProj_periodic a b zagierHolPart_periodic, hgp τ],
    (progProj_isBoundedAtImInfty b zagierHolPart_isBoundedAtImInfty).mul hgb⟩

private lemma modEq_of_mem_Gamma1_four_mul_sq {a : ℕ} {σ : SL(2, ℤ)}
    (hσ : σ ∈ CongruenceSubgroup.Gamma1 (4 * a ^ 2)) : σ 0 0 ≡ 1 [ZMOD a] := by
  have h1 : ((σ 0 0 : ℤ) : ZMod (4 * a ^ 2)) = 1 := ((Gamma1_mem (4 * a ^ 2) σ).mp hσ).1
  rw [show (1 : ZMod (4 * a ^ 2)) = ((1 : ℤ) : ZMod (4 * a ^ 2)) by simp,
    ZMod.intCast_eq_intCast_iff] at h1
  exact h1.of_dvd ⟨4 * a, by exact_mod_cast (by ring : 4 * a ^ 2 = a * (4 * a))⟩

private lemma denom_cpow_three_halves_mul_half (g : GL (Fin 2) ℝ) (τ : ℍ) :
    (UpperHalfPlane.denom g τ) ^ ((3 : ℂ) / 2) * (UpperHalfPlane.denom g τ) ^ ((1 : ℂ) / 2) =
      (UpperHalfPlane.denom g τ) ^ (2 : ℤ) := by
  rw [← Complex.cpow_add _ _ (UpperHalfPlane.denom_ne_zero g τ),
    show (3 : ℂ) / 2 + 1 / 2 = ((2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]

private lemma slash_two_progProj_mul {a : ℕ} (ha : 0 < a) (b : ℤ) {f₁ f₂ f₂' : ℍ → ℂ}
    (hf₁ : ∀ M ∈ CongruenceSubgroup.Gamma0 4, ∀ τ : ℍ,
      f₁ (M • τ) = thetaMultiplier M ^ 3 *
        (UpperHalfPlane.denom (M : GL (Fin 2) ℝ) τ) ^ ((3 : ℂ) / 2) * f₁ τ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * a ^ 2))
    (hf₂ : ∀ τ : ℍ, f₂ (γ • τ) =
      thetaMultiplier γ * (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2) * f₂' τ) :
    ((fun τ : ℍ ↦ progProj a b f₁ τ * f₂ τ) ∣[(2 : ℤ)] γ) =
      fun τ : ℍ ↦ progProj a (b * γ 0 0 ^ 2) f₁ τ * f₂' τ := by
  have hγ4 : γ ∈ CongruenceSubgroup.Gamma0 4 := gamma0_four_of_four_mul_sq hγ
  have hf₁' : ∀ M ∈ CongruenceSubgroup.Gamma0 4, ∀ τ : ℍ,
      f₁ (M • τ) = thetaMultiplier M ^ (3 : ℤ) *
        (UpperHalfPlane.denom (M : GL (Fin 2) ℝ) τ) ^ (((3 : ℤ) : ℂ) / 2) * f₁ τ :=
    fun M hM τ ↦ hf₁ M hM τ
  ext τ
  rw [SL_slash_apply]
  rw [progProj_smul_of_gamma0_four_modularity ha b 3 hf₁' hγ τ, hf₂ τ]
  have hmult : thetaMultiplier γ ^ (3 : ℤ) * thetaMultiplier γ = 1 :=
    thetaMultiplier_cube_mul_self hγ4
  have hden := denom_cpow_three_halves_mul_half (γ : GL (Fin 2) ℝ) τ
  have hdz : (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ (2 : ℤ) *
      (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ (-(2 : ℤ)) = 1 := by
    rw [← zpow_add₀ (UpperHalfPlane.denom_ne_zero _ _), add_neg_cancel, zpow_zero]
  have hexp3 : (((3 : ℤ) : ℂ) / 2) = (3 : ℂ) / 2 := by norm_num
  rw [hexp3]
  calc (thetaMultiplier γ ^ (3 : ℤ) * (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ ((3 : ℂ) / 2) *
          progProj a (b * γ 0 0 ^ 2) f₁ τ) *
        (thetaMultiplier γ * (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2) * f₂' τ) *
        (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ (-(2 : ℤ))
      = (thetaMultiplier γ ^ (3 : ℤ) * thetaMultiplier γ) *
          ((UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ ((3 : ℂ) / 2) *
            (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2) *
            (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ (-(2 : ℤ))) *
          (progProj a (b * γ 0 0 ^ 2) f₁ τ * f₂' τ) := by ring
    _ = progProj a (b * γ 0 0 ^ 2) f₁ τ * f₂' τ := by rw [hmult, hden, hdz, one_mul, one_mul]

private lemma isBigO_slash_two_mul_of_halfWeightSLSlash {f₁ f₂ : ℍ → ℂ}
    (hf₁ : ∀ γ : SL(2, ℤ), ∃ c₁ : ℂ,
      (fun τ : ℍ ↦ halfWeightSLSlash 3 γ f₁ τ - c₁) =O[atImInfty]
        (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))))
    (hf₂ : ∀ γ : SL(2, ℤ), ∃ c₂ : ℂ,
      (fun τ : ℍ ↦ halfWeightSLSlash 1 γ f₂ τ - c₂) =O[atImInfty]
        (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ)))) (γ : SL(2, ℤ)) :
    ∃ c₀ : ℂ, (fun τ : ℍ ↦ ((f₁ * f₂) ∣[(2 : ℤ)] γ) τ - c₀) =O[atImInfty]
      (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨c₁, hc₁⟩ := hf₁ γ
  obtain ⟨c₂, hc₂⟩ := hf₂ γ
  refine ⟨c₁ * c₂, ?_⟩
  have h1 : (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) =O[atImInfty] (fun _ : ℍ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [preimage_mem_comap (Ici_mem_atTop (1 : ℝ))] with τ (hτ : 1 ≤ τ.im)
    rw [one_mul, Real.norm_of_nonneg (rpow_nonneg τ.im_pos.le _), norm_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos hτ (by norm_num)
  have hrew : (fun τ : ℍ ↦ ((f₁ * f₂) ∣[(2 : ℤ)] γ) τ - c₁ * c₂) =
      fun τ : ℍ ↦
        (halfWeightSLSlash 3 γ f₁ τ - c₁) * (halfWeightSLSlash 1 γ f₂ τ - c₂) +
          c₁ * (halfWeightSLSlash 1 γ f₂ τ - c₂) +
          c₂ * (halfWeightSLSlash 3 γ f₁ τ - c₁) := by
    ext τ; rw [← halfWeightSLSlash_three_mul_one γ f₁ f₂ τ]; ring
  rw [hrew]
  exact (((hc₁.mul (hc₂.trans h1)).trans (by simp [isBigO_refl])).add
    (hc₂.const_mul_left c₁)).add (hc₁.const_mul_left c₂)

private lemma continuous_horiz_slice {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ ↦ UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) := by
  have h1 : (fun x : ℝ ↦ UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) =
      fun x : ℝ ↦ (⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ : ℍ) := by
    ext x
    exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy))
  rw [h1]
  exact continuous_induced_rng.mpr (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I)

private lemma intervalIntegrable_slice_of_cont {f : ℍ → ℂ} (hf : Continuous f) (k : ℕ) {y : ℝ}
    (hy : 0 < y) :
    IntervalIntegrable
      (fun x : ℝ ↦ f (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
        cexp (-2 * π * I * ((k : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) / ((1 : ℕ) : ℂ)))
      volume 0 (1 : ℕ) := by
  let hcexp : Continuous (fun x : ℝ ↦ cexp (-2 * π * I * ((k : ℤ) : ℂ) *
      ((x : ℂ) + (y : ℂ) * I) / ((1 : ℕ) : ℂ))) := by
    simp only [Nat.cast_one, div_one]; fun_prop
  have hfn : Continuous (fun x : ℝ ↦ f (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
      cexp (-2 * π * I * ((k : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) / ((1 : ℕ) : ℂ))) :=
    (hf.comp (continuous_horiz_slice hy)).mul hcexp
  simpa using hfn.intervalIntegrable 0 1

private lemma isBigO_fourierCoeff_hol_plus_nhol {f_hol f_nhol : ℍ → ℂ} {n : ℕ}
    (hhol : MDiff f_hol) (hper : Function.Periodic (f_hol ∘ UpperHalfPlane.ofComplex) 1)
    (hbdd : IsBoundedAtImInfty f_hol) (hcont : Continuous f_nhol)
    (hnhol : (fun y : ℝ ↦ fourierCoeffAtHeight 1 f_nhol (n : ℤ) y)
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun y : ℝ ↦ y ^ ((1 / 2 : ℝ) - 1))) :
    ∃ ε : ℝ, 0 < ε ∧
      (fun y : ℝ ↦ fourierCoeffAtHeight 1 (f_hol + f_nhol) (n : ℤ) y)
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun y : ℝ ↦ y ^ (ε - 1)) := by
  have hper' : Function.Periodic (f_hol ∘ UpperHalfPlane.ofComplex) ((1 : ℕ) : ℝ) := by
    simpa using hper
  have hc : (fun y : ℝ ↦ fourierCoeffAtHeight 1 f_hol (n : ℤ) y)
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun y : ℝ ↦ y ^ ((1 / 2 : ℝ) - 1)) := by
    refine IsBigO.of_bound ‖(UpperHalfPlane.qExpansion 1 f_hol).coeff n‖ ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
    rw [fourierCoeffAtHeight_of_holomorphic_periodic one_pos hhol hper' hbdd (n : ℤ) hy.1,
      ite_eq_left (Nat.cast_nonneg n), Int.toNat_natCast,
      Real.norm_of_nonneg (rpow_nonneg hy.1.le _), show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
    have h1 : (1 : ℝ) ≤ y ^ (-(1 / 2 : ℝ)) := by
      simpa using Real.rpow_le_rpow_of_nonpos hy.1 hy.2.le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    simpa using mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  refine ⟨1 / 2, by norm_num, (hc.add hnhol).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (fourierCoeffAtHeight_add
    (intervalIntegrable_slice_of_cont hhol.continuous n hy)
    (intervalIntegrable_slice_of_cont hcont n hy)).symm

/-- Weight-`2` moderate growth for `progProj a b zagierEisensteinSeries *
(cosetTheta a β + cosetTheta a (-β))` on `Γ₁(4 a^2)`. -/
@[megatheorem_corollary]
theorem hasModerateWeightTwoGrowth_progProj_zagier_mul_pair {a : ℕ} (ha : 0 < a) (b β : ℤ) :
    HasModerateWeightTwoGrowth (CongruenceSubgroup.Gamma1 (4 * a ^ 2)) 1
      (fun τ ↦ progProj a b zagierEisensteinSeries τ *
        (cosetTheta a β τ + cosetTheta a (-β) τ)) := by
  rw [hasModerateWeightTwoGrowth_iff]
  have hT : ModularGroup.T ^ 1 ∈ CongruenceSubgroup.Gamma1 (4 * a ^ 2) := by
    simp
  have hcont : Continuous
      (fun τ ↦ progProj a b zagierEisensteinSeries τ * (cosetTheta a β τ + cosetTheta a (-β) τ)) :=
    (progProj_continuous a b zagierEisensteinSeries_continuous).mul
      ((cosetTheta_continuous a β).add (cosetTheta_continuous a (-β)))
  have hslash : ∀ σ ∈ CongruenceSubgroup.Gamma1 (4 * a ^ 2),
      (fun τ ↦ progProj a b zagierEisensteinSeries τ * (cosetTheta a β τ + cosetTheta a (-β) τ))
        ∣[(2 : ℤ)] σ =
      fun τ ↦ progProj a b zagierEisensteinSeries τ * (cosetTheta a β τ + cosetTheta a (-β) τ) := by
    intro σ hσ
    have hσ0 : σ ∈ CongruenceSubgroup.Gamma0 (4 * a ^ 2) := Gamma1_in_Gamma0 (4 * a ^ 2) hσ
    have hσ00 := modEq_of_mem_Gamma1_four_mul_sq hσ
    have hb_mod : b * σ 0 0 ^ 2 ≡ b [ZMOD a] := by simpa using (hσ00.pow 2).mul_left b
    have hβ_mod : σ 0 0 * β ≡ β [ZMOD a] := by simpa using hσ00.mul_right β
    have hpair_smul (τ : ℍ) :
        (cosetTheta a β (σ • τ) + cosetTheta a (-β) (σ • τ)) =
          thetaMultiplier σ * (UpperHalfPlane.denom (σ : GL (Fin 2) ℝ) τ) ^ ((1 : ℂ) / 2) *
            (cosetTheta a β τ + cosetTheta a (-β) τ) := by
      have h2 := cosetTheta_smul_eq_thetaMultiplier ha β hσ0 τ
      rw [cosetTheta_congr_modEq hβ_mod] at h2
      rw [cosetTheta_neg, cosetTheta_neg, h2]; ring
    rw [slash_two_progProj_mul ha b zagier_hurwitzEisenstein_modular.1 hσ0 hpair_smul]
    ext τ; rw [progProj_congr_modEq hb_mod]
  have hpair_asymp (γ : SL(2, ℤ)) : ∃ c₂ : ℂ,
      (fun τ : ℍ ↦ halfWeightSLSlash 1 γ (fun w ↦ cosetTheta a β w + cosetTheta a (-β) w) τ - c₂)
        =O[atImInfty] (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
    obtain ⟨d₀, hd₀⟩ := cosetTheta_slash_asymptotic ha β γ
    refine ⟨2 * d₀, ?_⟩
    rw [show (fun τ : ℍ ↦
        halfWeightSLSlash 1 γ (fun w ↦ cosetTheta a β w + cosetTheta a (-β) w) τ - 2 * d₀) =
        fun τ : ℍ ↦ 2 * (halfWeightSLSlash 1 γ (cosetTheta a β) τ - d₀) by
      ext τ; simp [halfWeightSLSlash_def, cosetTheta_neg]; ring]
    exact hd₀.const_mul_left 2
  have hcusp : ∃ α : ℝ, 0 < α ∧ ∀ γ : SL(2, ℤ), ∃ c₀ : ℂ,
      (fun τ : ℍ ↦
        ((fun w ↦ progProj a b zagierEisensteinSeries w * (cosetTheta a β w + cosetTheta a (-β) w))
          ∣[(2 : ℤ)] γ) τ - c₀) =O[atImInfty] (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-α)) :=
    ⟨1 / 2, by norm_num, fun γ ↦ isBigO_slash_two_mul_of_halfWeightSLSlash
      (progProj_slash_asymptotic ha b 3 zagier_hurwitzEisenstein_modular.2) hpair_asymp γ⟩
  have hzero : ∀ n : ℕ, 0 < n → ∃ ε : ℝ, 0 < ε ∧
      (fun y : ℝ ↦ fourierCoeffAtHeight 1
        (fun τ ↦ progProj a b zagierEisensteinSeries τ * (cosetTheta a β τ + cosetTheta a (-β) τ))
        (n : ℤ) y) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun y : ℝ ↦ y ^ (ε - 1)) := by
    intro n hn
    obtain ⟨hhol, hper, hbdd⟩ := progProj_zagierHol_mul_props a b
      (g := fun τ ↦ cosetTheta a β τ + cosetTheta a (-β) τ)
      ((cosetTheta_mdifferentiable a β).add (cosetTheta_mdifferentiable a (-β)))
      (fun τ ↦ by simp)
      ((cosetTheta_isBoundedAtImInfty ha β).add (cosetTheta_isBoundedAtImInfty ha (-β)))
    rw [progProj_zagier_mul_split]
    exact isBigO_fourierCoeff_hol_plus_nhol hhol hper hbdd
      ((progProj_continuous a b zagierNonholPart_continuous).mul
        ((cosetTheta_continuous a β).add (cosetTheta_continuous a (-β))))
      (fourierCoeffAtHeight_progProj_zagierNonhol_mul_pair_isBigO ha b β hn)
  exact ⟨one_pos, hT, hcont, hslash, hcusp, hzero⟩

/-- Exact weight-`2` slash action of `γ ∈ Γ₀(4 a^2)` on
`progProj a b zagierEisensteinSeries * progProj a b' thetaSeriesOne`. -/
@[megatheorem_corollary]
theorem progProj_zagier_mul_progProj_theta_slash_eq {a : ℕ} (ha : 0 < a) (b b' : ℤ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * a ^ 2)) :
    ((fun τ : ℍ ↦ progProj a b zagierEisensteinSeries τ * progProj a b' thetaSeriesOne τ)
        ∣[(2 : ℤ)] γ) =
      fun τ : ℍ ↦ progProj a (b * γ 0 0 ^ 2) zagierEisensteinSeries τ *
        progProj a (b' * γ 0 0 ^ 2) thetaSeriesOne τ := by
  have hθ_mod : ∀ M ∈ CongruenceSubgroup.Gamma0 4, ∀ τ : ℍ,
      thetaSeriesOne (M • τ) =
        thetaMultiplier M ^ (1 : ℤ) *
          (UpperHalfPlane.denom (M : GL (Fin 2) ℝ) τ) ^ (((1 : ℤ) : ℂ) / 2) *
          thetaSeriesOne τ := fun M hM τ ↦ by
    simpa [zpow_one] using thetaSeriesOne_smul_eq_thetaMultiplier hM τ
  exact slash_two_progProj_mul ha b zagier_hurwitzEisenstein_modular.1 hγ fun τ ↦ by
    simpa [zpow_one] using progProj_smul_of_gamma0_four_modularity ha b' 1 hθ_mod hγ τ

/-- Weight-`2` moderate growth for `progProj a b zagierEisensteinSeries *
progProj a b' thetaSeriesOne` on `Γ₁(4 a^2)`. -/
@[megatheorem_corollary]
theorem hasModerateWeightTwoGrowth_progProj_zagier_mul_progProj_theta {a : ℕ} (ha : 0 < a)
    (b b' : ℤ) :
    HasModerateWeightTwoGrowth (CongruenceSubgroup.Gamma1 (4 * a ^ 2)) 1
      (fun τ ↦ progProj a b zagierEisensteinSeries τ * progProj a b' thetaSeriesOne τ) := by
  rw [hasModerateWeightTwoGrowth_iff]
  have hT : ModularGroup.T ^ 1 ∈ CongruenceSubgroup.Gamma1 (4 * a ^ 2) := by
    simp
  have hcont : Continuous
      (fun τ ↦ progProj a b zagierEisensteinSeries τ * progProj a b' thetaSeriesOne τ) := by
    rw [show thetaSeriesOne = cosetTheta 1 0 from funext thetaSeriesOne_def]
    exact (progProj_continuous a b zagierEisensteinSeries_continuous).mul
      (progProj_continuous a b' (cosetTheta_continuous 1 0))
  have hslash : ∀ σ ∈ CongruenceSubgroup.Gamma1 (4 * a ^ 2),
      (fun τ ↦ progProj a b zagierEisensteinSeries τ * progProj a b' thetaSeriesOne τ)
        ∣[(2 : ℤ)] σ =
      fun τ ↦ progProj a b zagierEisensteinSeries τ * progProj a b' thetaSeriesOne τ := by
    intro σ hσ
    have hσ0 : σ ∈ CongruenceSubgroup.Gamma0 (4 * a ^ 2) := Gamma1_in_Gamma0 (4 * a ^ 2) hσ
    have hσ00 := modEq_of_mem_Gamma1_four_mul_sq hσ
    have hb_mod : b * σ 0 0 ^ 2 ≡ b [ZMOD a] := by simpa using (hσ00.pow 2).mul_left b
    have hb'_mod : b' * σ 0 0 ^ 2 ≡ b' [ZMOD a] := by simpa using (hσ00.pow 2).mul_left b'
    rw [progProj_zagier_mul_progProj_theta_slash_eq ha b b' hσ0]
    ext τ; rw [progProj_congr_modEq hb_mod, progProj_congr_modEq hb'_mod]
  have hcusp : ∃ α : ℝ, 0 < α ∧ ∀ γ : SL(2, ℤ), ∃ c₀ : ℂ,
      (fun τ : ℍ ↦
        ((fun w ↦ progProj a b zagierEisensteinSeries w * progProj a b' thetaSeriesOne w)
          ∣[(2 : ℤ)] γ) τ - c₀) =O[atImInfty] (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-α)) :=
    ⟨1 / 2, by norm_num, fun γ ↦ isBigO_slash_two_mul_of_halfWeightSLSlash
      (progProj_slash_asymptotic ha b 3 zagier_hurwitzEisenstein_modular.2)
      (progProj_slash_asymptotic ha b' 1 thetaSeriesOne_slash_asymptotic) γ⟩
  have hzero : ∀ n : ℕ, 0 < n → ∃ ε : ℝ, 0 < ε ∧
      (fun y : ℝ ↦ fourierCoeffAtHeight 1
        (fun τ ↦ progProj a b zagierEisensteinSeries τ * progProj a b' thetaSeriesOne τ)
        (n : ℤ) y) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun y : ℝ ↦ y ^ (ε - 1)) := by
    intro n hn
    obtain ⟨hhol, hper, hbdd⟩ := progProj_zagierHol_mul_props a b
      (g := progProj a b' thetaSeriesOne)
      (progProj_mdifferentiable a b' (by
        rw [show thetaSeriesOne = cosetTheta 1 0 from funext thetaSeriesOne_def]
        exact cosetTheta_mdifferentiable 1 0))
      (fun τ ↦ progProj_periodic a b'
        (fun w ↦ by simp only [thetaSeriesOne_def]; exact cosetTheta_periodic 1 0 w) τ)
      (by
        rw [show thetaSeriesOne = cosetTheta 1 0 from funext thetaSeriesOne_def]
        exact progProj_isBoundedAtImInfty b' (cosetTheta_isBoundedAtImInfty one_pos 0))
    rw [progProj_zagier_mul_split]
    exact isBigO_fourierCoeff_hol_plus_nhol hhol hper hbdd
      (by
        rw [show thetaSeriesOne = cosetTheta 1 0 from funext thetaSeriesOne_def]
        exact (progProj_continuous a b zagierNonholPart_continuous).mul
          (progProj_continuous a b' (cosetTheta_continuous 1 0)))
      (fourierCoeffAtHeight_progProj_zagierNonhol_mul_progProj_theta_isBigO ha b b' hn)
  exact ⟨one_pos, hT, hcont, hslash, hcusp, hzero⟩

/-- Weight-`2` moderate growth for the $\Gamma_0(4 a^2)$-slash of
`progProj a b zagierEisensteinSeries * progProj a b' thetaSeriesOne`. -/
@[megatheorem_corollary]
theorem hasModerateWeightTwoGrowth_progProj_zagier_mul_progProj_theta_slash {a : ℕ} (ha : 0 < a)
    (b b' : ℤ) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * a ^ 2)) :
    HasModerateWeightTwoGrowth (CongruenceSubgroup.Gamma1 (4 * a ^ 2)) 1
      ((fun τ : ℍ ↦ progProj a b zagierEisensteinSeries τ * progProj a b' thetaSeriesOne τ)
        ∣[(2 : ℤ)] γ) := by
  rw [progProj_zagier_mul_progProj_theta_slash_eq ha b b' hγ]
  exact hasModerateWeightTwoGrowth_progProj_zagier_mul_progProj_theta ha (b * γ 0 0 ^ 2)
    (b' * γ 0 0 ^ 2)

/-- Weight-`2`, depth-`≤ 1` quasimodularity on `Γ₁(4 a^2)` of the holomorphic projection of
`progProj a b zagierEisensteinSeries * (cosetTheta a β + cosetTheta a (-β))`. -/
@[megatheorem_corollary]
theorem holomorphicProjection_progProj_zagier_mul_pair_mem_quasiModular {a : ℕ} (ha : 0 < a)
    (b β : ℤ) :
    holomorphicProjection 2 1
        (fun τ ↦ progProj a b zagierEisensteinSeries τ * (cosetTheta a β τ + cosetTheta a (-β) τ))
      ∈ quasiModularSubmodule (CongruenceSubgroup.Gamma1 (4 * a ^ 2)) 2 1 := by
  let _ : NeZero (4 * a ^ 2) := ⟨by positivity⟩
  exact holomorphicProjection_mem_quasiModular
    (hasModerateWeightTwoGrowth_progProj_zagier_mul_pair ha b β)

/-- Exact positive `q`-expansion coefficients of the holomorphic projection of
`progProj a b zagierEisensteinSeries * (cosetTheta a β + cosetTheta a (-β))`. -/
@[megatheorem_corollary]
theorem qExpansion_holomorphicProjection_progProj_zagier_mul_pair_coeff_pos {a : ℕ} (ha : 0 < a)
    (b β : ℤ) {k : ℕ} (hk : 0 < k) :
    (UpperHalfPlane.qExpansion 1
        (holomorphicProjection 2 1
          (fun τ ↦ progProj a b zagierEisensteinSeries τ *
            (cosetTheta a β τ + cosetTheta a (-β) τ)))).coeff k =
      (UpperHalfPlane.qExpansion 1
        (fun τ ↦ progProj a b zagierHolPart τ * (cosetTheta a β τ + cosetTheta a (-β) τ))).coeff k +
        (((1 / 2 : ℚ) * ∑ p ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ
            (Finset.Icc (-(k : ℤ)) (k : ℤ)),
          if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ p.1 ≡ β [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a] then
            ((|p.1| - |p.2| : ℤ) : ℚ) else 0 : ℚ) : ℂ) := by
  let _ : NeZero (4 * a ^ 2) := ⟨by positivity⟩
  have h1 := qExpansion_holomorphicProjection_coeff_pos
    (hasModerateWeightTwoGrowth_progProj_zagier_mul_pair ha b β) hk
  rw [Nat.cast_one] at h1
  rw [h1, holProjCoeff_progProj_zagier_mul_pair ha b β hk]

/-- Weight-`2`, depth-`≤ 1` quasimodularity on `Γ₁(4 a^2)` of the holomorphic projection of
`progProj a b zagierEisensteinSeries * progProj a b' thetaSeriesOne`. -/
@[megatheorem_corollary]
theorem holomorphicProjection_progProj_zagier_mul_progProj_theta_mem_quasiModular {a : ℕ}
    (ha : 0 < a) (b b' : ℤ) :
    holomorphicProjection 2 1
        (fun τ ↦ progProj a b zagierEisensteinSeries τ * progProj a b' thetaSeriesOne τ)
      ∈ quasiModularSubmodule (CongruenceSubgroup.Gamma1 (4 * a ^ 2)) 2 1 := by
  let _ : NeZero (4 * a ^ 2) := ⟨by positivity⟩
  exact holomorphicProjection_mem_quasiModular
    (hasModerateWeightTwoGrowth_progProj_zagier_mul_progProj_theta ha b b')

/-- Exact positive `q`-expansion coefficients of the holomorphic projection of
`progProj a b zagierEisensteinSeries * progProj a b' thetaSeriesOne`. -/
@[megatheorem_corollary]
theorem qExpansion_holomorphicProjection_progProj_zagier_mul_progProj_theta_coeff_pos {a : ℕ}
    (ha : 0 < a) (b b' : ℤ) {k : ℕ} (hk : 0 < k) :
    (UpperHalfPlane.qExpansion 1
        (holomorphicProjection 2 1
          (fun τ ↦ progProj a b zagierEisensteinSeries τ *
            progProj a b' thetaSeriesOne τ))).coeff k =
      (UpperHalfPlane.qExpansion 1
        (fun τ ↦ progProj a b zagierHolPart τ * progProj a b' thetaSeriesOne τ)).coeff k +
        (((1 / 4 : ℚ) * ∑ p ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ
            (Finset.Icc (-(k : ℤ)) (k : ℤ)),
          if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ p.1 ^ 2 ≡ b' [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a] then
            ((|p.1| - |p.2| : ℤ) : ℚ) else 0 : ℚ) : ℂ) := by
  let _ : NeZero (4 * a ^ 2) := ⟨by positivity⟩
  have h1 := qExpansion_holomorphicProjection_coeff_pos
    (hasModerateWeightTwoGrowth_progProj_zagier_mul_progProj_theta ha b b') hk
  rw [Nat.cast_one] at h1
  rw [h1, holProjCoeff_progProj_zagier_mul_progProj_theta ha b b' hk]


/-- Constant `q`-expansion coefficient of the holomorphic projection of
`progProj a b zagierEisensteinSeries * (cosetTheta a β + cosetTheta a (-β))`. -/
@[megatheorem_corollary]
theorem qExpansion_holomorphicProjection_progProj_zagier_mul_pair_coeff_zero {a : ℕ}
    (ha : 0 < a) (b β : ℤ) :
    (UpperHalfPlane.qExpansion 1
        (holomorphicProjection 2 1
          (fun τ ↦ progProj a b zagierEisensteinSeries τ *
            (cosetTheta a β τ + cosetTheta a (-β) τ)))).coeff 0 =
      (UpperHalfPlane.qExpansion 1
        (fun τ ↦ progProj a b zagierHolPart τ *
          (cosetTheta a β τ + cosetTheta a (-β) τ))).coeff 0 := by
  let _ : NeZero (4 * a ^ 2) := ⟨by positivity⟩
  have h0 := qExpansion_holomorphicProjection_coeff_zero
    (hasModerateWeightTwoGrowth_progProj_zagier_mul_pair ha b β)
  rw [Nat.cast_one] at h0
  rw [h0, holProjConstTerm_progProj_zagier_mul_pair ha b β]

/-- Constant `q`-expansion coefficient of the holomorphic projection of
`progProj a b zagierEisensteinSeries * progProj a b' thetaSeriesOne`. -/
@[megatheorem_corollary]
theorem qExpansion_holomorphicProjection_progProj_zagier_mul_progProj_theta_coeff_zero {a : ℕ}
    (ha : 0 < a) (b b' : ℤ) :
    (UpperHalfPlane.qExpansion 1
        (holomorphicProjection 2 1
          (fun τ ↦ progProj a b zagierEisensteinSeries τ *
            progProj a b' thetaSeriesOne τ))).coeff 0 =
      (UpperHalfPlane.qExpansion 1
        (fun τ ↦ progProj a b zagierHolPart τ * progProj a b' thetaSeriesOne τ)).coeff 0 := by
  let _ : NeZero (4 * a ^ 2) := ⟨by positivity⟩
  have h0 := qExpansion_holomorphicProjection_coeff_zero
    (hasModerateWeightTwoGrowth_progProj_zagier_mul_progProj_theta ha b b')
  rw [Nat.cast_one] at h0
  rw [h0, holProjConstTerm_progProj_zagier_mul_progProj_theta ha b b']

end MegatheoremCorollaries

end PaperLib.ModularForm

end
