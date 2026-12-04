module

public import PaperLib.Analysis.Ultradifferentiable.PeriodicRoumieu.Silva

import Mathlib.Analysis.Calculus.SmoothSeries
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Fourier Characterization and Series Convergence in `PeriodicRoumieu`

Full Fourier-series characterization of the periodic Roumieu space
$\mathcal{E}_{\{\omega\}}(\mathbb{T}^n)$, Young–Legendre Fourier decay estimates, summability of
BMT exponential weights on $\mathbb{Z}^n$, and norm and Silva-topology convergence of Fourier
expansions.

## Main declarations

* `Ultradifferentiable.pow_mul_norm_torusFourierCoeff_le`,
  `Ultradifferentiable.torusFourierCoeff_partialDerivVec`: Fourier coefficients of partial
  derivatives and coordinate-wise decay bounds on `PeriodicTorus n`.
* `Ultradifferentiable.summable_exp_neg_mul_bmt_sum_abs`: summability of
  `ξ ↦ exp (-ε * ω (∑ i, |ξ i|))` over `Fin n → ℤ`.
* `Ultradifferentiable.isPeriodicRoumieu_iff_fourierDecay`: exact equivalence between
  `IsPeriodicRoumieu ω f` and sub-exponential BMT Fourier decay on `Fin n → ℤ`.
* `Ultradifferentiable.hasSum_torusFourier_roumieuBanach`,
  `Ultradifferentiable.hasSum_torusFourier_periodicRoumieu`: norm and Silva-topology convergence of
  the Fourier series `∑' ξ, torusFourierCoeff f.1 ξ • torusFourierElement ω ξ` to `f`.
-/

open Complex Filter Finset Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Ultradifferentiable

@[expose] public section

/-! ### 1. Torus Differentiation Identities and Summability of BMT Fourier Weights -/

section FourierDecayHelpers

private lemma torusLift_comp_torusToUnitHomeo_symm {n : ℕ} (f : PeriodicTorus n → ℂ)
    (y : Fin n → ℝ) :
    (f ∘ (torusToUnitHomeo n).symm) (fun i ↦ (y i : UnitAddCircle)) =
      torusLift f ((2 * Real.pi) • y) := by
  simp only [Function.comp_apply, torusLift_apply]
  congr 1; ext i; simp [mul_comm]

private lemma iteratedFDeriv_torusLift_smul_two_pi {n k : ℕ} {f : PeriodicTorus n → ℂ}
    (hf : IsSmoothTorus f) (y : Fin n → ℝ) (v : Fin k → Fin n → ℝ) :
    iteratedFDeriv ℝ k (fun x : Fin n → ℝ ↦
        (f ∘ (torusToUnitHomeo n).symm) (fun i ↦ (x i : UnitAddCircle))) y v =
      (2 * Real.pi) ^ k • iteratedFDeriv ℝ k (torusLift f) ((2 * Real.pi) • y) v := by
  have heq : (fun x : Fin n → ℝ ↦
      (f ∘ (torusToUnitHomeo n).symm) (fun i ↦ (x i : UnitAddCircle))) =
      torusLift f ∘ ((2 * Real.pi) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
    funext x; exact torusLift_comp_torusToUnitHomeo_symm f x
  let S : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (2 * Real.pi) • ContinuousLinearMap.id ℝ (Fin n → ℝ)
  have hcomp := S.iteratedFDeriv_comp_right hf y (i := k) (WithTop.coe_le_coe.2 le_top)
  rw [heq]
  have hcomp' := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin n → ℝ) ℂ ↦ M v)
    hcomp
  simpa [S, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_def,
    ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin] using hcomp'

/-- Coordinate-wise Fourier decay bound for `IsSmoothTorus` functions on `PeriodicTorus n`. -/
theorem pow_mul_norm_torusFourierCoeff_le {n k : ℕ} {f : PeriodicTorus n → ℂ}
    (hf : IsSmoothTorus f) (j : Fin n) {M : ℝ}
    (hM : ∀ x : Fin n → ℝ, ‖partialDerivVec ℝ (k • Pi.single j 1) (torusLift f) x‖ ≤ M)
    (ξ : Fin n → ℤ) :
    |(ξ j : ℝ)| ^ k * ‖torusFourierCoeff f ξ‖ ≤ M := by
  let f' : UnitAddTorus (Fin n) → ℂ := f ∘ (torusToUnitHomeo n).symm
  have hf'_cd : ContDiff ℝ k (fun x : Fin n → ℝ ↦ f' (fun i ↦ (x i : UnitAddCircle))) := by
    have heq : (fun x : Fin n → ℝ ↦ f' (fun i ↦ (x i : UnitAddCircle))) =
        torusLift f ∘ ((2 * Real.pi) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
      funext x; exact torusLift_comp_torusToUnitHomeo_symm f x
    rw [heq]
    exact (hf.comp ((2 * Real.pi) • ContinuousLinearMap.id ℝ (Fin n → ℝ)).contDiff).of_le
      (WithTop.coe_le_coe.2 le_top)
  let F : (Fin n → ℝ) → ℂ :=
    fun x ↦ (2 * Real.pi) ^ k • partialDerivVec ℝ (k • Pi.single j 1) (torusLift f) x
  have hF_cont : Continuous F := by
    have hpd : Continuous (partialDerivVec ℝ (k • Pi.single j 1) (torusLift f)) :=
      (ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin (k • Pi.single j 1 : MultiIndex n).degree ↦ Fin n → ℝ) ℂ _).continuous.comp
        (hf.continuous_iteratedFDeriv (by simp))
    exact (continuous_const : Continuous (fun _ : Fin n → ℝ ↦ (2 * Real.pi) ^ k)).smul hpd
  have hF_per : ∀ m : Fin n → ℤ,
      Function.Periodic F (fun i ↦ (m i : ℝ) * (2 * Real.pi)) := fun m x ↦ by
    have hev : (fun y ↦ torusLift f (y + fun i ↦ (m i : ℝ) * (2 * Real.pi))) = torusLift f :=
      funext fun y ↦ periodic_torusLift f m y
    simp only [F, partialDerivVec_def,
      ← congr_fun (iteratedFDeriv_comp_add_right' (k • Pi.single j 1 : MultiIndex n).degree _) x,
      hev]
  obtain ⟨gTorus, _, hgTorus⟩ := exists_continuous_descend_of_periodic hF_cont hF_per
  let g' : UnitAddTorus (Fin n) → ℂ := gTorus ∘ (torusToUnitHomeo n).symm
  have hg'_eq (y : Fin n → ℝ) :
      g' (fun i ↦ (y i : UnitAddCircle)) =
        iteratedFDeriv ℝ k (fun x : Fin n → ℝ ↦ f' (fun i ↦ (x i : UnitAddCircle))) y
          (fun _ ↦ Pi.single j 1) := by
    have hg'_y : g' (fun i ↦ (y i : UnitAddCircle)) = torusLift gTorus ((2 * Real.pi) • y) := by
      dsimp [g']; exact torusLift_comp_torusToUnitHomeo_symm gTorus y
    rw [hg'_y, torusLift_apply, hgTorus, iteratedFDeriv_torusLift_smul_two_pi hf]
    have hpd := iteratedFDeriv_piSingle_eq_partialDerivVec (j := k)
      (F := torusLift f) (x := (2 * Real.pi) • y)
      (hf.of_le (WithTop.coe_le_coe.2 le_top)) (fun _ : Fin k ↦ j)
    have hsum : (∑ _r : Fin k, Pi.single j 1 : MultiIndex n) = k • Pi.single j 1 := by
      simp [Finset.sum_const]
    rw [hsum] at hpd
    change (2 * Real.pi) ^ k • partialDerivVec ℝ (k • Pi.single j 1) (torusLift f)
      ((2 * Real.pi) • y) = (2 * Real.pi) ^ k • _
    rw [← hpd]
  have hcoeff := TauCeti.UnitAddTorus.mFourierCoeff_eq_prod_smul_of_iteratedFDeriv
    hf'_cd (fun _ : Fin k ↦ Pi.single j 1) hg'_eq ξ
  have hsum_j : (∑ i : Fin n, (ξ i : ℂ) * ((Pi.single j 1 : Fin n → ℝ) i : ℂ)) = (ξ j : ℂ) := by
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]; simp
  simp only [hsum_j, Finset.prod_const, Finset.card_fin] at hcoeff
  have hg'_bd : ∀ w : UnitAddTorus (Fin n), ‖g' w‖ ≤ (2 * Real.pi) ^ k * M := fun w ↦ by
    obtain ⟨x, hx⟩ := surjective_torusCoe ((torusToUnitHomeo n).symm w)
    have heq : g' w = F x := by dsimp [g']; rw [← hx, hgTorus x]
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM x) (by positivity)
  have hnorm_bd := TauCeti.UnitAddTorus.norm_mFourierCoeff_le hg'_bd ξ
  rw [hcoeff, norm_smul, norm_pow, ← torusFourierCoeff_eq_mFourierCoeff] at hnorm_bd
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
    Complex.norm_intCast] at hnorm_bd
  have h2pi_pow : (0 : ℝ) < (2 * Real.pi) ^ k := pow_pos (by positivity) k
  have hmul : (2 * Real.pi) ^ k * (|(ξ j : ℝ)| ^ k * ‖torusFourierCoeff f ξ‖) ≤
      (2 * Real.pi) ^ k * M := by
    calc (2 * Real.pi) ^ k * (|(ξ j : ℝ)| ^ k * ‖torusFourierCoeff f ξ‖)
        = (2 * Real.pi * |(ξ j : ℝ)|) ^ k * ‖torusFourierCoeff f ξ‖ := by ring
      _ ≤ (2 * Real.pi) ^ k * M := hnorm_bd
  exact le_of_mul_le_mul_left hmul h2pi_pow

private lemma torusFourierCoeff_single {n : ℕ} {f g : PeriodicTorus n → ℂ}
    (hf : IsSmoothTorus f) (j : Fin n)
    (hg : ∀ x : Fin n → ℝ, torusLift g x = partialDerivVec ℝ (Pi.single j 1) (torusLift f) x)
    (ξ : Fin n → ℤ) :
    torusFourierCoeff g ξ = (Complex.I * (ξ j : ℂ)) * torusFourierCoeff f ξ := by
  let f' : UnitAddTorus (Fin n) → ℂ := f ∘ (torusToUnitHomeo n).symm
  let g' : UnitAddTorus (Fin n) → ℂ := g ∘ (torusToUnitHomeo n).symm
  have hf'_cd : ContDiff ℝ 1 (fun x : Fin n → ℝ ↦ f' (fun i ↦ (x i : UnitAddCircle))) := by
    have heq : (fun x : Fin n → ℝ ↦ f' (fun i ↦ (x i : UnitAddCircle))) =
        torusLift f ∘ ((2 * Real.pi) • ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
      funext x; exact torusLift_comp_torusToUnitHomeo_symm f x
    rw [heq]
    exact (hf.comp ((2 * Real.pi) • ContinuousLinearMap.id ℝ (Fin n → ℝ)).contDiff).of_le
      (WithTop.coe_le_coe.2 le_top)
  let gs : UnitAddTorus (Fin n) → ℂ := fun w ↦ (2 * Real.pi : ℂ) * g' w
  have hgs_eq (y : Fin n → ℝ) :
      gs (fun i ↦ (y i : UnitAddCircle)) =
        iteratedFDeriv ℝ 1 (fun x : Fin n → ℝ ↦ f' (fun i ↦ (x i : UnitAddCircle))) y
          (fun _ : Fin 1 ↦ Pi.single j 1) := by
    have hg'_y : g' (fun i ↦ (y i : UnitAddCircle)) = torusLift g ((2 * Real.pi) • y) := by
      dsimp [g']; exact torusLift_comp_torusToUnitHomeo_symm g y
    dsimp [gs]
    rw [hg'_y, hg, iteratedFDeriv_torusLift_smul_two_pi hf, pow_one]
    have hpd := iteratedFDeriv_piSingle_eq_partialDerivVec (j := 1)
      (F := torusLift f) (x := (2 * Real.pi) • y)
      (hf.of_le (WithTop.coe_le_coe.2 le_top)) (fun _ : Fin 1 ↦ j)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hpd
    change (2 * Real.pi : ℂ) * partialDerivVec ℝ (Pi.single j 1) (torusLift f)
      ((2 * Real.pi) • y) = (2 * Real.pi : ℝ) • _
    rw [← hpd, Complex.real_smul]; push_cast; rfl
  have hcoeff := TauCeti.UnitAddTorus.mFourierCoeff_eq_prod_smul_of_iteratedFDeriv
    hf'_cd (fun _ : Fin 1 ↦ Pi.single j 1) hgs_eq ξ
  have hsum_j : (∑ i : Fin n, (ξ i : ℂ) * ((Pi.single j 1 : Fin n → ℝ) i : ℂ)) = (ξ j : ℂ) := by
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]; simp
  simp only [Finset.prod_const, Finset.card_fin, pow_one, hsum_j] at hcoeff
  have hgs_coeff : _root_.UnitAddTorus.mFourierCoeff gs ξ =
      (2 * Real.pi : ℂ) * torusFourierCoeff g ξ := by
    rw [torusFourierCoeff_eq_mFourierCoeff]
    change _root_.UnitAddTorus.mFourierCoeff ((2 * Real.pi : ℂ) • (g ∘ (torusToUnitHomeo n).symm))
      ξ = _
    rw [_root_.UnitAddTorus.mFourierCoeff_smul, smul_eq_mul]
  rw [hgs_coeff, smul_eq_mul, ← torusFourierCoeff_eq_mFourierCoeff f ξ] at hcoeff
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  exact mul_left_cancel₀ h2pi_ne (by linear_combination hcoeff)

private lemma torusFourierCoeff_partialDerivVec_aux {n : ℕ} :
    ∀ (k : ℕ) {f g : PeriodicTorus n → ℂ}, IsSmoothTorus f → (α : MultiIndex n) →
      α.degree = k →
      (∀ x : Fin n → ℝ, torusLift g x = partialDerivVec ℝ α (torusLift f) x) →
      ∀ ξ : Fin n → ℤ,
        torusFourierCoeff g ξ =
          (∏ i : Fin n, (Complex.I * (ξ i : ℂ)) ^ (α i)) * torusFourierCoeff f ξ
  | 0, f, g, _, α, hdeg, hg, ξ => by
    have hα : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    subst hα
    have hfg : g = f := funext fun z ↦ by
      obtain ⟨x, rfl⟩ := surjective_torusCoe z
      simpa [partialDerivVec_zero] using hg x
    subst hfg; simp
  | k + 1, f, g, hf, α, hdeg, hg, ξ => by
    have hα_ne : α ≠ 0 := fun h ↦ by subst h; simp at hdeg
    obtain ⟨j, hj⟩ : ∃ j : Fin n, 0 < α j := by
      by_contra! h; exact hα_ne (funext fun i ↦ Nat.eq_zero_of_le_zero (h i))
    let α' : MultiIndex n := α - Pi.single j 1
    have hα_eq : α = Pi.single j 1 + α' := by
      ext i; by_cases hij : i = j
      · subst hij; simp only [α', Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]; omega
      · simp [α', hij]
    have hα'_deg : α'.degree = k := by
      have h := congr_arg MultiIndex.degree hα_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hdeg] at h; omega
    have hpd_cd : ContDiff ℝ (⊤ : ℕ∞) (partialDerivVec ℝ α' (torusLift f)) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin α'.degree ↦ Fin n → ℝ) ℂ _).contDiff.comp
        (hf.iteratedFDeriv_right (by simp))
    have hpd_per : ∀ m : Fin n → ℤ,
        Function.Periodic (partialDerivVec ℝ α' (torusLift f))
          (fun i ↦ (m i : ℝ) * (2 * Real.pi)) := fun m x ↦ by
      have hev : (fun y ↦ torusLift f (y + fun i ↦ (m i : ℝ) * (2 * Real.pi))) = torusLift f :=
        funext fun y ↦ periodic_torusLift f m y
      simp only [partialDerivVec_def,
        ← congr_fun (iteratedFDeriv_comp_add_right' α'.degree _) x, hev]
    obtain ⟨g', _, hg'⟩ := exists_continuous_descend_of_periodic hpd_cd.continuous hpd_per
    have hg'_sm : IsSmoothTorus g' := by
      rw [isSmoothTorus_iff]
      have heq : torusLift g' = partialDerivVec ℝ α' (torusLift f) := funext hg'
      rwa [heq]
    have hstep1 : torusFourierCoeff g ξ = (Complex.I * (ξ j : ℂ)) * torusFourierCoeff g' ξ :=
      torusFourierCoeff_single hg'_sm j (fun x ↦ by
        rw [hg x, hα_eq, partialDerivVec_single_add (𝕜 := ℝ) j α' (hf.contDiffAt.of_le (by simp))]
        have heq : torusLift g' = partialDerivVec ℝ α' (torusLift f) := funext hg'
        rw [heq]
        have h0 : partialDerivVec ℝ (0 : MultiIndex n) (partialDerivVec ℝ α' (torusLift f)) =
            partialDerivVec ℝ α' (torusLift f) := funext fun y ↦ partialDerivVec_zero _ _
        have hstep := partialDerivVec_single_add (𝕜 := ℝ) (x := x) j (0 : MultiIndex n)
          (hpd_cd.contDiffAt.of_le (by simp))
        rw [h0] at hstep
        simpa using hstep.symm) ξ
    have hstep2 : torusFourierCoeff g' ξ =
        (∏ i : Fin n, (Complex.I * (ξ i : ℂ)) ^ (α' i)) * torusFourierCoeff f ξ :=
      torusFourierCoeff_partialDerivVec_aux k hf α' hα'_deg hg' ξ
    rw [hstep1, hstep2, ← mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ j)]
    have hpow : (Complex.I * (ξ j : ℂ)) ^ (α j) =
        (Complex.I * (ξ j : ℂ)) * (Complex.I * (ξ j : ℂ)) ^ (α' j) := by
      have : α j = α' j + 1 := by simp [α']; omega
      rw [this, pow_succ']
    have hrest :
        ∏ i ∈ Finset.univ.erase j, (Complex.I * (ξ i : ℂ)) ^ (α i) =
          ∏ i ∈ Finset.univ.erase j, (Complex.I * (ξ i : ℂ)) ^ (α' i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hij : i ≠ j := (Finset.mem_erase.1 hi).1
        simp [α', hij]
    rw [hpow, hrest]; ring

/-- Multi-index differentiation formula for Fourier coefficients on `PeriodicTorus n`. -/
theorem torusFourierCoeff_partialDerivVec {n : ℕ} {f g : PeriodicTorus n → ℂ}
    (hf : IsSmoothTorus f) (α : MultiIndex n)
    (hg : ∀ x : Fin n → ℝ, torusLift g x = partialDerivVec ℝ α (torusLift f) x)
    (ξ : Fin n → ℤ) :
    torusFourierCoeff g ξ =
      (∏ i : Fin n, (Complex.I * (ξ i : ℂ)) ^ (α i)) * torusFourierCoeff f ξ :=
  torusFourierCoeff_partialDerivVec_aux α.degree hf α rfl hg ξ

theorem norm_torusFourierCoeff_le_sup {n : ℕ} {f : PeriodicTorus n → ℂ} {M : ℝ}
    (hM : ∀ z, ‖f z‖ ≤ M) (ξ : Fin n → ℤ) : ‖torusFourierCoeff f ξ‖ ≤ M := by
  rw [torusFourierCoeff_eq_mFourierCoeff]
  exact TauCeti.UnitAddTorus.norm_mFourierCoeff_le (fun z ↦ hM _) ξ

private lemma exp_neg_mul_log_eq_rpow_neg {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Real.exp (-((k : ℝ) * Real.log r)) = (r ^ (k : ℝ))⁻¹ := by
  rw [Real.exp_neg, Real.rpow_def_of_pos hr, mul_comm]

/-- Legendre–Young Fourier decay bound: for any `λ > 0`, there exists `C > 0` such that for all
`r ≥ 1`, some derivative order `k : ℕ` achieves
`exp (λ⁻¹ * φ^*(k λ)) / r ^ k ≤ C * exp (-(2 λ)⁻¹ * ω r)`. -/
theorem exists_exp_youngConjugate_div_rpow_le {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ C > (0 : ℝ), ∀ r ≥ (1 : ℝ), ∃ k : ℕ,
      Real.exp (lam⁻¹ * youngConjugate ω (k * lam)) / r ^ k ≤
        C * Real.exp (-(2 * lam)⁻¹ * ω r) := by
  have hlog := (Asymptotics.isLittleO_iff.1 hω.log_isLittleO)
    (show (0 : ℝ) < (2 * lam)⁻¹ by positivity)
  rw [Filter.eventually_atTop] at hlog
  obtain ⟨R₀, hR₀⟩ := hlog
  let R₁ : ℝ := max R₀ 1
  have hC₀ : ∀ r, 1 ≤ r → r ≤ R₁ → Real.log r - (2 * lam)⁻¹ * ω r ≤ Real.log R₁ :=
    fun r hr1 hrR ↦ by
      have h1 : Real.log r ≤ Real.log R₁ := Real.log_le_log (zero_lt_one.trans_le hr1) hrR
      have h2 : 0 ≤ (2 * lam)⁻¹ * ω r :=
        mul_nonneg (by positivity) (hω.nonneg (zero_le_one.trans hr1))
      linarith
  let C₀ : ℝ := max (Real.log R₁) 0 + lam⁻¹
  refine ⟨Real.exp C₀, Real.exp_pos _, fun r hr ↦ ?_⟩
  let s : ℝ := Real.log r
  have hs : 0 ≤ s := Real.log_nonneg hr
  have hs_lt : ω (Real.exp s) - 1 <
      sSup {u : ℝ | ∃ t ≥ (0 : ℝ), u = s * t - youngConjugate ω t} := by
    rw [youngBiconjugate_eq hω hs]; linarith
  have hne : {u : ℝ | ∃ t ≥ (0 : ℝ), u = s * t - youngConjugate ω t}.Nonempty :=
    ⟨s * 0 - youngConjugate ω 0, 0, le_rfl, rfl⟩
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀_gt⟩ := exists_lt_of_lt_csSup hne hs_lt
  let k : ℕ := Nat.floor (t₀ / lam)
  have hk_le : (k : ℝ) * lam ≤ t₀ := (le_div_iff₀ hlam).1 (Nat.floor_le (div_nonneg ht₀ hlam.le))
  have hlt_k1 : t₀ < ((k : ℝ) + 1) * lam := by
    have := Nat.lt_floor_add_one (t₀ / lam)
    exact (div_lt_iff₀ hlam).1 (by simpa [k] using this)
  have hconj_le : youngConjugate ω (k * lam) ≤ youngConjugate ω t₀ :=
    monotone_youngConjugate hω hk_le
  have hexp_s : Real.exp s = r := Real.exp_log (zero_lt_one.trans_le hr)
  rw [hexp_s] at ht₀_gt
  have hdiff_s : Real.log r - (2 * lam)⁻¹ * ω r ≤ max (Real.log R₁) 0 := by
    by_cases hrR : r ≤ R₁
    · exact (hC₀ r hr hrR).trans (le_max_left _ _)
    · have hlt := hR₀ r ((le_max_left R₀ 1).trans (le_of_not_ge hrR))
      rw [Real.norm_of_nonneg hs, Real.norm_of_nonneg (hω.nonneg (zero_le_one.trans hr))] at hlt
      exact (sub_nonpos.2 hlt).trans (le_max_right _ _)
  have hmain : lam⁻¹ * youngConjugate ω (k * lam) - (k : ℝ) * Real.log r ≤
      C₀ + -(2 * lam)⁻¹ * ω r := by
    have h1 : lam⁻¹ * youngConjugate ω (k * lam) ≤ lam⁻¹ * youngConjugate ω t₀ :=
      mul_le_mul_of_nonneg_left hconj_le (inv_pos.mpr hlam).le
    have h2 : lam⁻¹ * (t₀ * Real.log r - youngConjugate ω t₀) ≥ lam⁻¹ * (ω r - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hlam).le
    have h3 : (k : ℝ) * Real.log r ≥ (lam⁻¹ * t₀ - 1) * Real.log r :=
      mul_le_mul_of_nonneg_right (by
        have := mul_lt_mul_of_pos_left hlt_k1 (inv_pos.mpr hlam)
        rw [mul_comm _ lam, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at this
        linarith) hs
    have h4 : lam⁻¹ * ω r - (2 * lam)⁻¹ * ω r = (2 * lam)⁻¹ * ω r := by
      field_simp [hlam.ne']; ring
    linarith
  refine ⟨k, ?_⟩
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rw [div_eq_mul_inv, ← Real.rpow_natCast r k, ← exp_neg_mul_log_eq_rpow_neg hr_pos k]
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Summability of `ξ ↦ exp (-ε * ω (∑ i, |ξ i|))` over `Fin n → ℤ`. -/
theorem summable_exp_neg_mul_bmt_sum_abs {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ}
    {ε : ℝ} (hε : 0 < ε) :
    Summable fun ξ : Fin n → ℤ ↦ Real.exp (-ε * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := by
  have hlog := (Asymptotics.isLittleO_iff.1 hω.log_isLittleO)
    (show (0 : ℝ) < ε / (2 * ((n : ℝ) + 1)) by positivity)
  rw [Filter.eventually_atTop] at hlog
  obtain ⟨R₀, hR₀⟩ := hlog
  let B₀ : ℝ := max R₀ 2
  have hdom : ∀ᶠ ξ : Fin n → ℤ in cofinite,
      ‖Real.exp (-ε * ω (∑ i : Fin n, |(ξ i : ℝ)|))‖ ≤
        ((1 + ‖ξ‖) ^ (n + 1))⁻¹ := by
    have hfin : Set.Finite {ξ : Fin n → ℤ | ‖ξ‖ ≤ B₀} := by
      have hsub : {ξ : Fin n → ℤ | ‖ξ‖ ≤ B₀} ⊆
          Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (Int.ceil (-B₀)) (Int.floor B₀) := by
        intro ξ hξ i _
        have hi : |(ξ i : ℝ)| ≤ B₀ := by
          rw [← Int.norm_eq_abs]; exact (norm_le_pi_norm ξ i).trans hξ
        exact ⟨Int.ceil_le.2 (by exact_mod_cast (abs_le.1 hi).1),
          Int.le_floor.2 (by exact_mod_cast (abs_le.1 hi).2)⟩
      exact (Set.Finite.pi fun _ ↦ Set.finite_Icc _ _).subset hsub
    filter_upwards [hfin.compl_mem_cofinite] with ξ hξ
    have hgt : B₀ < ‖ξ‖ := lt_of_not_ge hξ
    have hnorm_le_sum : ‖ξ‖ ≤ ∑ i : Fin n, |(ξ i : ℝ)| := by
      rcases isEmpty_or_nonempty (Fin n) with hem | hne
      · simp [Subsingleton.elim ξ 0]
      · obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n ↦ |(ξ j : ℝ)|)
          Finset.univ_nonempty
        have hsup : (Finset.univ.sup fun j : Fin n ↦ ‖ξ j‖₊) ≤ ‖ξ i‖₊ := by
          refine Finset.sup_le fun j _ ↦ ?_
          rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Int.norm_eq_abs, Int.norm_eq_abs]
          exact hi j (Finset.mem_univ j)
        have h1 : ‖ξ‖ ≤ |(ξ i : ℝ)| := by
          rw [Pi.norm_def]
          simpa [Int.norm_eq_abs] using NNReal.coe_le_coe.2 hsup
        exact h1.trans (Finset.single_le_sum (f := fun j : Fin n ↦ |(ξ j : ℝ)|)
          (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))
    have hsum_ge2 : 2 ≤ ∑ i : Fin n, |(ξ i : ℝ)| :=
      (le_max_right R₀ 2).trans (hgt.le.trans hnorm_le_sum)
    have hsum_geR : R₀ ≤ ∑ i : Fin n, |(ξ i : ℝ)| :=
      (le_max_left R₀ 2).trans (hgt.le.trans hnorm_le_sum)
    have h1_lt : 1 + ‖ξ‖ ≤ 2 * (∑ i : Fin n, |(ξ i : ℝ)|) := by linarith
    have h1pos : 0 < 1 + ‖ξ‖ := by positivity
    have hsum_pos : 0 < ∑ i : Fin n, |(ξ i : ℝ)| := by linarith
    have hlog_bd := hR₀ (∑ i : Fin n, |(ξ i : ℝ)|) hsum_geR
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_of_nonneg (hω.nonneg hsum_pos.le)] at hlog_bd
    have hlog_le : Real.log (1 + ‖ξ‖) ≤ 2 * Real.log (∑ i : Fin n, |(ξ i : ℝ)|) := by
      have hle := Real.log_le_log h1pos h1_lt
      rw [Real.log_mul two_ne_zero hsum_pos.ne'] at hle
      have hlog2 : Real.log 2 ≤ Real.log (∑ i : Fin n, |(ξ i : ℝ)|) :=
        Real.log_le_log two_pos hsum_ge2
      linarith
    have hmul_log : ((n : ℝ) + 1) * Real.log (1 + ‖ξ‖) ≤
        ε * ω (∑ i : Fin n, |(ξ i : ℝ)|) := by
      have h1 : 2 * Real.log (∑ i : Fin n, |(ξ i : ℝ)|) ≤
          2 * ((ε / (2 * ((n : ℝ) + 1))) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) :=
        mul_le_mul_of_nonneg_left hlog_bd zero_le_two
      have h2 :
          ((n : ℝ) + 1) * (2 * ((ε / (2 * ((n : ℝ) + 1))) * ω (∑ i : Fin n, |(ξ i : ℝ)|))) =
            ε * ω (∑ i : Fin n, |(ξ i : ℝ)|) := by
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn]
      have h3 := mul_le_mul_of_nonneg_left (hlog_le.trans h1)
        (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
      exact h3.trans_eq h2
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.rpow_natCast (1 + ‖ξ‖) (n + 1),
      ← exp_neg_mul_log_eq_rpow_neg h1pos (n + 1)]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hsum_base : Summable fun ξ : Fin n → ℤ ↦ ((1 + ‖ξ‖) ^ (n + 1))⁻¹ := by
    simpa [Fintype.card_fin] using (TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin n))
  exact Summable.of_norm_bounded_eventually hsum_base hdom

end FourierDecayHelpers

/-! ### 2. Full Fourier Characterization and Series Convergence in `PeriodicRoumieu` -/

section FullFourierCharacterization

/-- Every `f` satisfying `HasRoumieuBound ω lam f C` has sub-exponentially decaying Fourier
coefficients `‖torusFourierCoeff f ξ‖ ≤ C' * exp (-ε * ω (∑ i, |ξ i|))`. -/
theorem HasRoumieuBound.norm_torusFourierCoeff_le {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ}
    {lam C : ℝ} {f : PeriodicTorus n → ℂ} (hf : HasRoumieuBound ω lam f C) :
    ∃ C' > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ ξ : Fin n → ℤ,
      ‖torusFourierCoeff f ξ‖ ≤ C' * Real.exp (-ε * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := by
  have hC0 : 0 ≤ C := hf.2.2.1
  let B₁ : ℝ := max (n : ℝ) 1
  have hB₁ : 0 < B₁ := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨K₁, hK₁, lam₁, hlam₁, hB_abs⟩ := exists_const_mul_exp_youngConjugate_le hω hB₁ hf.1
  have hlam₁_pos : 0 < lam₁ := hf.1.trans hlam₁
  obtain ⟨C₂, hC₂, hleg⟩ := exists_exp_youngConjugate_div_rpow_le hω hlam₁_pos
  let ε : ℝ := (2 * lam₁)⁻¹
  have hε : 0 < ε := by positivity
  let C' : ℝ :=
    max ((C + 1) * K₁ * C₂) ((C + 1) * Real.exp (lam⁻¹ * youngConjugate ω 0 + ε * ω 1))
  refine ⟨C', lt_of_lt_of_le (by positivity) (le_max_left _ _), ε, hε, fun ξ ↦ ?_⟩
  let r : ℝ := ∑ i : Fin n, |(ξ i : ℝ)|
  by_cases hr : r ≤ 1
  · have hsup : ∀ z : PeriodicTorus n, ‖f z‖ ≤ C * Real.exp (lam⁻¹ * youngConjugate ω 0) :=
      fun z ↦ by
        obtain ⟨x, rfl⟩ := surjective_torusCoe z
        simpa [bmtMatrixSeq_eq_exp_youngConjugate] using hf.2.2.2 0 x
    have hbd0 := norm_torusFourierCoeff_le_sup hsup ξ
    have hω_le : ω r ≤ ω 1 := hω.monotoneOn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      zero_le_one hr
    have hexp1 : (1 : ℝ) ≤ Real.exp (ε * ω 1 - ε * ω r) := Real.one_le_exp (by nlinarith)
    have hE0 : 0 ≤ Real.exp (lam⁻¹ * youngConjugate ω 0) := (Real.exp_pos _).le
    calc ‖torusFourierCoeff f ξ‖
        ≤ C * Real.exp (lam⁻¹ * youngConjugate ω 0) := hbd0
      _ ≤ (C + 1) * Real.exp (lam⁻¹ * youngConjugate ω 0) := by nlinarith
      _ ≤ (C + 1) * Real.exp (lam⁻¹ * youngConjugate ω 0) * Real.exp (ε * ω 1 - ε * ω r) :=
          le_mul_of_one_le_right (by positivity) hexp1
      _ = (C + 1) * Real.exp (lam⁻¹ * youngConjugate ω 0 + ε * ω 1) * Real.exp (-ε * ω r) := by
          rw [show -ε * ω r = -(ε * ω r) by ring, Real.exp_sub, Real.exp_add, Real.exp_neg,
            div_eq_mul_inv]; ring
      _ ≤ C' * Real.exp (-ε * ω r) := by gcongr; exact le_max_right _ _
  · have hr1 : 1 ≤ r := (not_le.1 hr).le
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hem
      have h0 : r = 0 := by simp [r, hem]
      linarith
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n ↦ |(ξ j : ℝ)|) hne
    have hr_le : r ≤ B₁ * |(ξ j₀ : ℝ)| := by
      calc r = ∑ j : Fin n, |(ξ j : ℝ)| := rfl
        _ ≤ ∑ _j : Fin n, |(ξ j₀ : ℝ)| := Finset.sum_le_sum fun j _ ↦ hj₀ j (Finset.mem_univ j)
        _ = (n : ℝ) * |(ξ j₀ : ℝ)| := by simp [Finset.sum_const]
        _ ≤ B₁ * |(ξ j₀ : ℝ)| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    have hj₀_pos : 0 < |(ξ j₀ : ℝ)| := by
      by_contra! hle
      have h0 : r ≤ 0 := hr_le.trans (mul_nonpos_of_nonneg_of_nonpos hB₁.le hle)
      linarith
    obtain ⟨k, hk⟩ := hleg r hr1
    have hpow_bd : |(ξ j₀ : ℝ)| ^ k * ‖torusFourierCoeff f ξ‖ ≤
        C * Real.exp (lam⁻¹ * youngConjugate ω (k * lam)) := by
      refine pow_mul_norm_torusFourierCoeff_le hf.2.1 j₀ (fun x ↦ ?_) ξ
      have hdeg : (k • Pi.single j₀ 1 : MultiIndex n).degree = k := by
        simp [MultiIndex.degree_def, Pi.single_apply]
      have hbd := hf.2.2.2 (k • Pi.single j₀ 1) x
      rw [bmtMatrixSeq_eq_exp_youngConjugate] at hbd
      rwa [hdeg] at hbd
    have hr_div_le : (r / B₁) ^ k ≤ |(ξ j₀ : ℝ)| ^ k :=
      pow_le_pow_left₀ (div_nonneg (by positivity) hB₁.le) ((div_le_iff₀' hB₁).2 hr_le) k
    have hr_pow_pos : 0 < r ^ k := pow_pos (by positivity) k
    calc ‖torusFourierCoeff f ξ‖
        = (r / B₁) ^ k * ‖torusFourierCoeff f ξ‖ * (B₁ ^ k / r ^ k) := by
          rw [div_pow]; field_simp [hB₁.ne', hr_pow_pos.ne']
      _ ≤ (|(ξ j₀ : ℝ)| ^ k * ‖torusFourierCoeff f ξ‖) * (B₁ ^ k / r ^ k) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hr_div_le (norm_nonneg _)) (by positivity)
      _ ≤ (C * Real.exp (lam⁻¹ * youngConjugate ω (k * lam))) * (B₁ ^ k / r ^ k) :=
          mul_le_mul_of_nonneg_right hpow_bd (by positivity)
      _ = C * (B₁ ^ k * Real.exp (lam⁻¹ * youngConjugate ω (k * lam))) / r ^ k := by ring
      _ ≤ C * (K₁ * Real.exp (lam₁⁻¹ * youngConjugate ω (k * lam₁))) / r ^ k :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB_abs k) hC0) hr_pow_pos.le
      _ = C * K₁ * (Real.exp (lam₁⁻¹ * youngConjugate ω (k * lam₁)) / r ^ k) := by ring
      _ ≤ C * K₁ * (C₂ * Real.exp (-ε * ω r)) :=
          mul_le_mul_of_nonneg_left hk (mul_nonneg hC0 hK₁.le)
      _ = C * K₁ * C₂ * Real.exp (-ε * ω r) := by ring
      _ ≤ C' * Real.exp (-ε * ω r) := by
          have hCK : C * K₁ * C₂ ≤ C' := le_trans (by
            have h1 : C * (K₁ * C₂) ≤ (C + 1) * (K₁ * C₂) :=
              mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hK₁.le hC₂.le)
            linarith) (le_max_left _ _)
          exact mul_le_mul_of_nonneg_right hCK (Real.exp_pos _).le

private lemma torusFourier_term_bound {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ}
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (α : MultiIndex n) (ξ : Fin n → ℤ)
    (cξ : ℂ) (hc : ‖cξ‖ ≤ C * Real.exp (-ε * ω (∑ i : Fin n, |(ξ i : ℝ)|)))
    (x : Fin n → ℝ) :
    ‖cξ * partialDerivVec ℝ α (torusLift (torusFourier ξ)) x‖ ≤
      (C * Real.exp ((ε / 2) * ω 1)) *
        Real.exp ((2 / ε)⁻¹ * youngConjugate ω (α.degree * (2 / ε))) *
        Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := by
  let r : ℝ := max 1 (∑ i : Fin n, |(ξ i : ℝ)|)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hsum_r : ∑ i : Fin n, |(ξ i : ℝ)| ≤ r := le_max_right _ _
  have hlam : (0 : ℝ) < 2 / ε := by positivity
  have hyc := rpow_mul_exp_neg_div_le_exp_youngConjugate hω hr1 hlam α.degree
  have hω_le : Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) ≤
      Real.exp ((ε / 2) * ω 1) * Real.exp (-ω r / (2 / ε)) := by
    have hsum_nn : 0 ≤ ∑ i : Fin n, |(ξ i : ℝ)| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (ξ i : ℝ)
    have h1 : (ε / 2) * ω r - (ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|) ≤ (ε / 2) * ω 1 := by
      rcases le_total (∑ i : Fin n, |(ξ i : ℝ)|) 1 with hle | hge
      · have hr_eq : r = 1 := max_eq_left hle
        rw [hr_eq]
        nlinarith [hω.nonneg hsum_nn, hε]
      · have hr_eq : r = ∑ i : Fin n, |(ξ i : ℝ)| := max_eq_right hge
        rw [hr_eq, sub_self]; exact mul_nonneg (half_pos hε).le (hω.nonneg zero_le_one)
    have hdiv_eq : -ω r / (2 / ε) = -(ε / 2) * ω r := by field_simp [hε.ne']
    rw [hdiv_eq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_split : Real.exp (-ε * ω (∑ i : Fin n, |(ξ i : ℝ)|)) =
      Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) *
        Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow_r : (∑ i : Fin n, |(ξ i : ℝ)|) ^ α.degree ≤ r ^ α.degree :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_r _
  calc ‖cξ * partialDerivVec ℝ α (torusLift (torusFourier ξ)) x‖
      = ‖cξ‖ * ‖partialDerivVec ℝ α (torusLift (torusFourier ξ)) x‖ := norm_mul _ _
    _ ≤ (C * Real.exp (-ε * ω (∑ i : Fin n, |(ξ i : ℝ)|))) *
          ((∑ i : Fin n, |(ξ i : ℝ)|) ^ α.degree) :=
        mul_le_mul hc (norm_partialDerivVec_torusLift_torusFourier_le ξ α x)
          (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
    _ ≤ C * Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) * r ^ α.degree *
          Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := by
        rw [hexp_split]
        calc C * (Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) *
                Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|))) *
              (∑ i : Fin n, |(ξ i : ℝ)|) ^ α.degree
            = C * Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) *
                (∑ i : Fin n, |(ξ i : ℝ)|) ^ α.degree *
                Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := by ring
          _ ≤ C * Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) * r ^ α.degree *
                Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := by gcongr
    _ ≤ C * (Real.exp ((ε / 2) * ω 1) * Real.exp (-ω r / (2 / ε))) * r ^ α.degree *
          Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := by gcongr
    _ = (C * Real.exp ((ε / 2) * ω 1)) * (r ^ α.degree * Real.exp (-ω r / (2 / ε))) *
          Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := by ring
    _ ≤ (C * Real.exp ((ε / 2) * ω 1)) *
          Real.exp ((2 / ε)⁻¹ * youngConjugate ω (α.degree * (2 / ε))) *
          Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := by gcongr

/-- Conversely, sub-exponentially decaying Fourier coefficients define a `HasRoumieuBound`
function whose Fourier coefficients recover the given sequence. -/
theorem hasRoumieuBound_tsum_torusFourier {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ}
    {c : (Fin n → ℤ) → ℂ} {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hc : ∀ ξ : Fin n → ℤ, ‖c ξ‖ ≤ C * Real.exp (-ε * ω (∑ i : Fin n, |(ξ i : ℝ)|))) :
    let f : PeriodicTorus n → ℂ := fun z ↦ ∑' ξ : Fin n → ℤ, c ξ * torusFourier ξ z
    (∃ C' > (0 : ℝ), HasRoumieuBound ω (2 / ε) f C') ∧
      (∀ η : Fin n → ℤ, torusFourierCoeff f η = c η) := by
  intro f
  have hsum_half : Summable fun ξ : Fin n → ℤ ↦
      Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) :=
    summable_exp_neg_mul_bmt_sum_abs hω (half_pos hε)
  have hlam : (0 : ℝ) < 2 / ε := by positivity
  have hC₁ : 0 ≤ C * Real.exp ((ε / 2) * ω 1) := mul_nonneg hC (Real.exp_pos _).le
  let u : (Fin n → ℤ) → (Fin n → ℝ) → ℂ := fun ξ x ↦ c ξ * torusLift (torusFourier ξ) x
  let v : ℕ → (Fin n → ℤ) → ℝ := fun j ξ ↦
    (n : ℝ) ^ j * ((C * Real.exp ((ε / 2) * ω 1)) *
      Real.exp ((2 / ε)⁻¹ * youngConjugate ω (j * (2 / ε)))) *
      Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|))
  have hv_sum (j : ℕ) : Summable (v j) := hsum_half.mul_left _
  have hu_cd (ξ : Fin n → ℤ) : ContDiff ℝ (⊤ : ℕ∞) (u ξ) :=
    contDiff_const.mul (torusFourier_smooth ξ)
  have hu_bd (j : ℕ) (ξ : Fin n → ℤ) (x : Fin n → ℝ) (_ : (j : ℕ∞) ≤ (⊤ : ℕ∞)) :
      ‖iteratedFDeriv ℝ j (u ξ) x‖ ≤ v j ξ := by
    refine (norm_iteratedFDeriv_le_of_partialDerivVec (j := j)
      ((hu_cd ξ).of_le (WithTop.coe_le_coe.2 le_top))
      (B := (C * Real.exp ((ε / 2) * ω 1)) *
        Real.exp ((2 / ε)⁻¹ * youngConjugate ω (j * (2 / ε))) *
        Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)))
      (mul_nonneg (mul_nonneg hC₁ (Real.exp_pos _).le) (Real.exp_pos _).le) fun α hα ↦ ?_).trans_eq
      (by ring)
    have hpd : partialDerivVec ℝ α (u ξ) x =
        c ξ * partialDerivVec ℝ α (torusLift (torusFourier ξ)) x := by
      let L : ℂ →L[ℝ] ℂ := (c ξ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
      exact partialDerivVec_comp_clm L α ((torusFourier_smooth ξ).contDiffAt.of_le (by simp))
    rw [hpd, ← hα]
    exact torusFourier_term_bound hω hC hε α ξ (c ξ) (hc ξ) x
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) (torusLift f) := by
    have htl : torusLift f = fun x ↦ ∑' ξ : Fin n → ℤ, u ξ x := rfl
    rw [htl]
    exact contDiff_tsum hu_cd (fun j _ ↦ hv_sum j) hu_bd
  have hf_pd (α : MultiIndex n) (x : Fin n → ℝ) :
      partialDerivVec ℝ α (torusLift f) x =
        ∑' ξ : Fin n → ℤ, c ξ * partialDerivVec ℝ α (torusLift (torusFourier ξ)) x := by
    have htl : torusLift f = fun y ↦ ∑' ξ : Fin n → ℤ, u ξ y := rfl
    rw [partialDerivVec_def, htl, iteratedFDeriv_tsum_apply hu_cd (fun j _ ↦ hv_sum j) hu_bd
      (by simp) x]
    have hsum_iter : Summable fun ξ : Fin n → ℤ ↦ iteratedFDeriv ℝ α.degree (u ξ) x :=
      Summable.of_norm_bounded (hv_sum α.degree) fun ξ ↦ hu_bd α.degree ξ x (by simp)
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree ↦ Fin n → ℝ) ℂ
      (fun r ↦ Pi.single (α.coordFun r) 1)
    change ev (∑' ξ, iteratedFDeriv ℝ α.degree (u ξ) x) = _
    rw [ev.map_tsum hsum_iter]
    refine tsum_congr fun ξ ↦ ?_
    let L : ℂ →L[ℝ] ℂ := (c ξ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
    exact partialDerivVec_comp_clm L α ((torusFourier_smooth ξ).contDiffAt.of_le (by simp))
  have hS₀ : 0 ≤ ∑' ξ : Fin n → ℤ, Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨⟨(C * Real.exp ((ε / 2) * ω 1)) *
      (∑' ξ : Fin n → ℤ, Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|))) + 1,
      by positivity, hlam, hf_cd, by positivity, fun α x ↦ ?_⟩, fun η ↦ ?_⟩
  · rw [hf_pd α x, bmtMatrixSeq_eq_exp_youngConjugate]
    have hsum_term : Summable fun ξ : Fin n → ℤ ↦
        (C * Real.exp ((ε / 2) * ω 1)) *
          Real.exp ((2 / ε)⁻¹ * youngConjugate ω (α.degree * (2 / ε))) *
          Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := hsum_half.mul_left _
    have hnorm_sum : Summable fun ξ : Fin n → ℤ ↦
        ‖c ξ * partialDerivVec ℝ α (torusLift (torusFourier ξ)) x‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun ξ ↦ torusFourier_term_bound hω hC hε α ξ (c ξ) (hc ξ) x) hsum_term
    have htsum_bd :
        (∑' ξ : Fin n → ℤ, ‖c ξ * partialDerivVec ℝ α (torusLift (torusFourier ξ)) x‖) ≤
          ∑' ξ : Fin n → ℤ, (C * Real.exp ((ε / 2) * ω 1)) *
            Real.exp ((2 / ε)⁻¹ * youngConjugate ω (α.degree * (2 / ε))) *
            Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) :=
      hnorm_sum.tsum_le_tsum (fun ξ ↦ torusFourier_term_bound hω hC hε α ξ (c ξ) (hc ξ) x)
        hsum_term
    have htsum_eq :
        (∑' ξ : Fin n → ℤ, (C * Real.exp ((ε / 2) * ω 1)) *
            Real.exp ((2 / ε)⁻¹ * youngConjugate ω (α.degree * (2 / ε))) *
            Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|))) =
          ((C * Real.exp ((ε / 2) * ω 1)) *
            (∑' ξ : Fin n → ℤ, Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)))) *
            Real.exp ((2 / ε)⁻¹ * youngConjugate ω (α.degree * (2 / ε))) := by
      have hsm := hsum_half.tsum_const_smul
        ((C * Real.exp ((ε / 2) * ω 1)) *
          Real.exp ((2 / ε)⁻¹ * youngConjugate ω (α.degree * (2 / ε))))
      simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hsm
    calc ‖∑' ξ : Fin n → ℤ, c ξ * partialDerivVec ℝ α (torusLift (torusFourier ξ)) x‖
        ≤ ∑' ξ : Fin n → ℤ, ‖c ξ * partialDerivVec ℝ α (torusLift (torusFourier ξ)) x‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' ξ : Fin n → ℤ, (C * Real.exp ((ε / 2) * ω 1)) *
            Real.exp ((2 / ε)⁻¹ * youngConjugate ω (α.degree * (2 / ε))) *
            Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := htsum_bd
      _ = ((C * Real.exp ((ε / 2) * ω 1)) *
            (∑' ξ : Fin n → ℤ, Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)))) *
            Real.exp ((2 / ε)⁻¹ * youngConjugate ω (α.degree * (2 / ε))) := htsum_eq
      _ ≤ ((C * Real.exp ((ε / 2) * ω 1)) *
            (∑' ξ : Fin n → ℤ, Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|))) + 1) *
            Real.exp ((2 / ε)⁻¹ * youngConjugate ω (α.degree * (2 / ε))) := by
          gcongr; linarith
  · rw [torusFourierCoeff_eq_mFourierCoeff]
    have hfeq : (f ∘ (torusToUnitHomeo n).symm) =
        fun w ↦ ∑' ξ : Fin n → ℤ, c ξ • UnitAddTorus.mFourier ξ w := by
      funext w; simp only [Function.comp_apply, f, smul_eq_mul]
      refine tsum_congr fun ξ ↦ ?_
      rw [torusFourier_eq_mFourier, Homeomorph.apply_symm_apply]
    rw [hfeq]
    have hcsum : Summable fun ξ : Fin n → ℤ ↦ ‖c ξ‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ hc ξ)
        ((summable_exp_neg_mul_bmt_sum_abs hω hε).mul_left C)
    exact TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hcsum η

/-- Fourier-decay characterization of `IsPeriodicRoumieu ω f`. -/
theorem isPeriodicRoumieu_iff_fourierDecay {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ}
    {f : PeriodicTorus n → ℂ} :
    IsPeriodicRoumieu ω f ↔
      Continuous f ∧ ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ ξ : Fin n → ℤ,
        ‖torusFourierCoeff f ξ‖ ≤ C * Real.exp (-ε * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := by
  constructor
  · rintro ⟨lam, C, hf⟩
    exact ⟨hf.2.1.continuous, hf.norm_torusFourierCoeff_le hω⟩
  · rintro ⟨hf_cont, C, hC, ε, hε, hdec⟩
    obtain ⟨⟨C', _, hbd⟩, _⟩ := hasRoumieuBound_tsum_torusFourier hω hC.le hε hdec
    have hsumm : Summable (torusFourierCoeff (⟨f, hf_cont⟩ : C(PeriodicTorus n, ℂ))) :=
      Summable.of_norm_bounded ((summable_exp_neg_mul_bmt_sum_abs hω hε).mul_left C)
        fun ξ ↦ hdec ξ
    have heq : f = fun z ↦ ∑' ξ : Fin n → ℤ, torusFourierCoeff f ξ * torusFourier ξ z := by
      ext z; exact (hasSum_torusFourier_apply_of_summable hsumm z).tsum_eq.symm
    rw [heq]; exact ⟨2 / ε, C', hbd⟩

/-- The Fourier mode `torusFourier ξ` as an element of the Banach step `RoumieuBanach ω n k`. -/
noncomputable def torusFourierBanach {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ} (k : ℕ)
    (ξ : Fin n → ℤ) : RoumieuBanach ω n k :=
  ⟨torusFourier ξ, Real.exp ((k + 1 : ℝ)⁻¹ * ω (max 1 (∑ i : Fin n, |(ξ i : ℝ)|))),
    by positivity, torusFourier_smooth ξ, (Real.exp_pos _).le, fun α x ↦ by
      rw [bmtMatrixSeq_eq_exp_youngConjugate]
      let r : ℝ := max 1 (∑ i : Fin n, |(ξ i : ℝ)|)
      have hr1 : 1 ≤ r := le_max_left _ _
      have hlam : (0 : ℝ) < k + 1 := by positivity
      have hyc := rpow_mul_exp_neg_div_le_exp_youngConjugate hω hr1 hlam α.degree
      have hpow : (∑ i : Fin n, |(ξ i : ℝ)|) ^ α.degree ≤ r ^ α.degree :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (le_max_right _ _) _
      have hmul := mul_le_mul_of_nonneg_right hyc (Real.exp_pos ((k + 1 : ℝ)⁻¹ * ω r)).le
      have hcancel : Real.exp (-ω r / (k + 1 : ℝ)) * Real.exp ((k + 1 : ℝ)⁻¹ * ω r) = 1 := by
        rw [← Real.exp_add, show -ω r / (k + 1 : ℝ) + (k + 1 : ℝ)⁻¹ * ω r = 0 by ring,
          Real.exp_zero]
      have hr_le : r ^ α.degree ≤
          Real.exp ((k + 1 : ℝ)⁻¹ * ω r) *
            Real.exp ((k + 1 : ℝ)⁻¹ * youngConjugate ω (α.degree * (k + 1 : ℝ))) := by
        calc r ^ α.degree
            = r ^ α.degree * (Real.exp (-ω r / (k + 1 : ℝ)) * Real.exp ((k + 1 : ℝ)⁻¹ * ω r)) := by
              rw [hcancel, mul_one]
          _ = r ^ α.degree * Real.exp (-ω r / (k + 1 : ℝ)) * Real.exp ((k + 1 : ℝ)⁻¹ * ω r) := by
              ring
          _ ≤ Real.exp ((k + 1 : ℝ)⁻¹ * youngConjugate ω (α.degree * (k + 1 : ℝ))) *
                Real.exp ((k + 1 : ℝ)⁻¹ * ω r) := hmul
          _ = Real.exp ((k + 1 : ℝ)⁻¹ * ω r) *
                Real.exp ((k + 1 : ℝ)⁻¹ * youngConjugate ω (α.degree * (k + 1 : ℝ))) := by ring
      exact (norm_partialDerivVec_torusLift_torusFourier_le ξ α x).trans (hpow.trans hr_le)⟩

@[simp]
theorem torusFourierBanach_apply {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ} (k : ℕ)
    (ξ : Fin n → ℤ) (z : PeriodicTorus n) :
    (torusFourierBanach hω k ξ : PeriodicTorus n → ℂ) z = torusFourier ξ z := rfl

theorem norm_torusFourierBanach_le {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ} (k : ℕ)
    (ξ : Fin n → ℤ) :
    ‖torusFourierBanach hω k ξ‖ ≤
      Real.exp ((k + 1 : ℝ)⁻¹ * ω (max 1 (∑ i : Fin n, |(ξ i : ℝ)|))) := by
  refine roumieuNorm_le_of_bound
    ⟨by positivity, torusFourier_smooth ξ, (Real.exp_pos _).le, fun α x ↦ ?_⟩
  rw [bmtMatrixSeq_eq_exp_youngConjugate]
  let r : ℝ := max 1 (∑ i : Fin n, |(ξ i : ℝ)|)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hyc := rpow_mul_exp_neg_div_le_exp_youngConjugate hω hr1
    (show (0 : ℝ) < k + 1 by positivity) α.degree
  have hpow : (∑ i : Fin n, |(ξ i : ℝ)|) ^ α.degree ≤ r ^ α.degree :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (le_max_right 1 _) _
  have hcancel : Real.exp (-ω r / (k + 1 : ℝ)) * Real.exp ((k + 1 : ℝ)⁻¹ * ω r) = 1 := by
    rw [← Real.exp_add, show -ω r / (k + 1 : ℝ) + (k + 1 : ℝ)⁻¹ * ω r = 0 by ring,
      Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_right hyc (Real.exp_pos ((k + 1 : ℝ)⁻¹ * ω r)).le
  calc ‖partialDerivVec ℝ α (torusLift (torusFourierBanach hω k ξ).1) x‖
      = ‖partialDerivVec ℝ α (torusLift (torusFourier ξ)) x‖ := rfl
    _ ≤ (∑ i : Fin n, |(ξ i : ℝ)|) ^ α.degree :=
        norm_partialDerivVec_torusLift_torusFourier_le ξ α x
    _ ≤ r ^ α.degree := hpow
    _ = r ^ α.degree * Real.exp (-ω r / (k + 1 : ℝ)) * Real.exp ((k + 1 : ℝ)⁻¹ * ω r) := by
        rw [mul_assoc, hcancel, mul_one]
    _ ≤ Real.exp ((k + 1 : ℝ)⁻¹ * ω r) *
          Real.exp ((k + 1 : ℝ)⁻¹ * youngConjugate ω (α.degree * (k + 1 : ℝ))) := by
        calc _ ≤ Real.exp ((k + 1 : ℝ)⁻¹ * youngConjugate ω (α.degree * (k + 1 : ℝ))) *
                Real.exp ((k + 1 : ℝ)⁻¹ * ω r) := hmul
          _ = _ := by ring

theorem norm_torusFourierBanach_le_exp_add {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ} (k : ℕ)
    (ξ : Fin n → ℤ) :
    ‖torusFourierBanach hω k ξ‖ ≤
      Real.exp ((k + 1 : ℝ)⁻¹ * ω 1) *
        Real.exp ((k + 1 : ℝ)⁻¹ * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := by
  refine (norm_torusFourierBanach_le hω k ξ).trans ?_
  rcases le_total (∑ i : Fin n, |(ξ i : ℝ)|) 1 with hle | hge
  · rw [max_eq_left hle]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (mul_nonneg
      (by positivity) (hω.nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))))
  · rw [max_eq_right hge]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (mul_nonneg
      (by positivity) (hω.nonneg zero_le_one)))

/-- The Fourier mode `torusFourier ξ` as an element of `PeriodicRoumieu ω n`. -/
noncomputable def torusFourierElement (ω : ℝ → ℝ) [hω : Fact (IsBMTWeight ω)] {n : ℕ}
    (ξ : Fin n → ℤ) : PeriodicRoumieu ω n :=
  PeriodicRoumieu.inclCLM 0 (torusFourierBanach hω.out 0 ξ)

@[simp]
theorem torusFourierElement_apply (ω : ℝ → ℝ) [hω : Fact (IsBMTWeight ω)] {n : ℕ}
    (ξ : Fin n → ℤ) (z : PeriodicTorus n) :
    (torusFourierElement ω ξ : PeriodicTorus n → ℂ) z = torusFourier ξ z := rfl

theorem torusFourierElement_eq_inclCLM (ω : ℝ → ℝ) [hω : Fact (IsBMTWeight ω)] {n : ℕ}
    (k : ℕ) (ξ : Fin n → ℤ) :
    torusFourierElement ω ξ = PeriodicRoumieu.inclCLM k (torusFourierBanach hω.out k ξ) := by
  ext z; rfl

/-- Norm convergence of the Fourier series of any `PeriodicRoumieu` function in a sufficiently
high Banach step `RoumieuBanach ω n k`. -/
theorem hasSum_torusFourier_roumieuBanach {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ}
    {f : PeriodicTorus n → ℂ} (hf : IsPeriodicRoumieu ω f) :
    ∃ k : ℕ, ∃ hf_mem : HasRoumieuBound ω (k + 1) f (roumieuNorm ω (k + 1) f),
      HasSum (fun ξ : Fin n → ℤ ↦ torusFourierCoeff f ξ • torusFourierBanach hω k ξ)
        ⟨f, roumieuNorm ω (k + 1) f, hf_mem⟩ := by
  have hf_sm : IsSmoothTorus f := hf.choose_spec.choose_spec.2.1
  obtain ⟨_hf_cont, C, hC, ε, hε, hdec⟩ := (isPeriodicRoumieu_iff_fourierDecay hω).1 hf
  let k : ℕ := Nat.ceil (2 / ε)
  have hk_inv : (k + 1 : ℝ)⁻¹ ≤ ε / 2 := by
    have hk_le : 2 / ε ≤ k := Nat.le_ceil _
    have h1 : 2 / ε ≤ (k + 1 : ℝ) := hk_le.trans (by linarith)
    have h2 : (k + 1 : ℝ)⁻¹ ≤ (2 / ε)⁻¹ := inv_anti₀ (by positivity) h1
    simpa [inv_div] using h2
  let a : (Fin n → ℤ) → RoumieuBanach ω n k :=
    fun ξ ↦ torusFourierCoeff f ξ • torusFourierBanach hω k ξ
  have ha_bd (ξ : Fin n → ℤ) :
      ‖a ξ‖ ≤ (C * Real.exp ((ε / 2) * ω 1)) *
        Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := by
    have h1 : ‖a ξ‖ = ‖torusFourierCoeff f ξ‖ * ‖torusFourierBanach hω k ξ‖ := norm_smul _ _
    have h2 := norm_torusFourierBanach_le_exp_add hω k ξ
    have hsum_nn : 0 ≤ ∑ i : Fin n, |(ξ i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h3 : Real.exp ((k + 1 : ℝ)⁻¹ * ω 1) ≤ Real.exp ((ε / 2) * ω 1) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk_inv (hω.nonneg zero_le_one))
    have h4 : Real.exp ((k + 1 : ℝ)⁻¹ * ω (∑ i : Fin n, |(ξ i : ℝ)|)) ≤
        Real.exp ((ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk_inv (hω.nonneg hsum_nn))
    have hexp_mul : Real.exp (-ε * ω (∑ i : Fin n, |(ξ i : ℝ)|)) *
        Real.exp ((ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) =
        Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖a ξ‖
        = ‖torusFourierCoeff f ξ‖ * ‖torusFourierBanach hω k ξ‖ := h1
      _ ≤ (C * Real.exp (-ε * ω (∑ i : Fin n, |(ξ i : ℝ)|))) *
            (Real.exp ((k + 1 : ℝ)⁻¹ * ω 1) *
              Real.exp ((k + 1 : ℝ)⁻¹ * ω (∑ i : Fin n, |(ξ i : ℝ)|))) :=
          mul_le_mul (hdec ξ) h2 (norm_nonneg _) (mul_nonneg hC.le (Real.exp_pos _).le)
      _ ≤ (C * Real.exp (-ε * ω (∑ i : Fin n, |(ξ i : ℝ)|))) *
            (Real.exp ((ε / 2) * ω 1) * Real.exp ((ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|))) := by
          gcongr
      _ = (C * Real.exp ((ε / 2) * ω 1)) *
            (Real.exp (-ε * ω (∑ i : Fin n, |(ξ i : ℝ)|)) *
              Real.exp ((ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|))) := by ring
      _ = (C * Real.exp ((ε / 2) * ω 1)) *
            Real.exp (-(ε / 2) * ω (∑ i : Fin n, |(ξ i : ℝ)|)) := by rw [hexp_mul]
  have hsumm : Summable a :=
    Summable.of_norm_bounded
      ((summable_exp_neg_mul_bmt_sum_abs hω (half_pos hε)).mul_left _) ha_bd
  obtain ⟨L, hL⟩ := hsumm
  have hL_eq : L.1 = f := by
    ext z
    have hev' :
        HasSum (fun ξ : Fin n → ℤ ↦ torusFourierCoeff f ξ * torusFourier ξ z) (L.1 z) := by
      rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
        (tendsto_iff_norm_sub_tendsto_zero.1 hL)
      have hsum_eval : (∑ ξ ∈ s, torusFourierCoeff f ξ * torusFourier ξ z) - L.1 z =
          ((∑ ξ ∈ s, a ξ) - L).1 z := by
        have h1 : ((∑ ξ ∈ s, a ξ : RoumieuBanach ω n k) : PeriodicTorus n → ℂ) z =
            ∑ ξ ∈ s, torusFourierCoeff f ξ * torusFourier ξ z := by
          induction s using Finset.induction_on with
          | empty => simp; rfl
          | @insert ξ s hξ ih =>
            rw [Finset.sum_insert hξ, Finset.sum_insert hξ]
            change (a ξ).1 z + (∑ x ∈ s, a x).1 z =
              torusFourierCoeff f ξ * torusFourier ξ z +
                ∑ x ∈ s, torusFourierCoeff f x * torusFourier x z
            rw [ih]; rfl
        change _ = (∑ ξ ∈ s, a ξ).1 z - L.1 z
        rw [h1]
      rw [hsum_eval]
      exact RoumieuBanach.norm_apply_le hω ((∑ ξ ∈ s, a ξ) - L) z
    have hpt : HasSum (fun ξ : Fin n → ℤ ↦ torusFourierCoeff f ξ * torusFourier ξ z) (f z) :=
      hasSum_torusFourier_apply_of_isSmoothTorus hf_sm z
    exact hev'.unique hpt
  have hf_mem : HasRoumieuBound ω (k + 1) f (roumieuNorm ω (k + 1) f) :=
    hL_eq ▸ hasRoumieuBound_roumieuNorm L.2
  refine ⟨k, hf_mem, ?_⟩
  have hL_sub : L = ⟨f, roumieuNorm ω (k + 1) f, hf_mem⟩ := RoumieuBanach.ext hL_eq
  rwa [← hL_sub]

/-- Silva-topology convergence of the Fourier series of any `f : PeriodicRoumieu ω n`. -/
theorem hasSum_torusFourier_periodicRoumieu (ω : ℝ → ℝ) [hω : Fact (IsBMTWeight ω)] {n : ℕ}
    (f : PeriodicRoumieu ω n) :
    HasSum (fun ξ : Fin n → ℤ ↦ torusFourierCoeff f.1 ξ • torusFourierElement ω ξ) f := by
  obtain ⟨k, _hf_mem, hsum⟩ := hasSum_torusFourier_roumieuBanach hω.out f.2
  have hincl := (PeriodicRoumieu.inclCLM (ω := ω) (n := n) k).hasSum hsum
  have heq : (fun ξ : Fin n → ℤ ↦
      PeriodicRoumieu.inclCLM (ω := ω) k
        (torusFourierCoeff f.1 ξ • torusFourierBanach hω.out k ξ)) =
      fun ξ : Fin n → ℤ ↦ torusFourierCoeff f.1 ξ • torusFourierElement ω ξ := by
    funext ξ
    rw [map_smul, torusFourierElement_eq_inclCLM ω k ξ]
  rw [heq] at hincl
  exact hincl

end FullFourierCharacterization
end
end Ultradifferentiable
