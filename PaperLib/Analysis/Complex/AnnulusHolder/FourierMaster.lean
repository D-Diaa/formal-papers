module

public import PaperLib.Analysis.Complex.AnnulusHolder.LaurentBound

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Shrinking-Annulus Fourier Master Theorem and Radially Shifted Convergence

This module builds on `PaperLib.Analysis.Complex.AnnulusHolder.LaurentBound` to establish
the shrinking-annulus Fourier approximation theory at the logarithmic truncation order
`laurentTruncOrder N = ⌊N / log N⌋`:

1. **Logarithmic truncation order and asymptotic rates**:
   `Complex.laurentTruncOrder`, `Complex.laurentTruncOrder_le_div_log`,
   `Complex.laurentTruncOrder_mul_log_div_le`, `Complex.laurentTruncOrder_le_self`.
2. **Shrinking-annulus Fourier master theorem (`theo:Fourier-Master`)**:
   * `Complex.fourierMaster_annulus_approx`:
     $\|f_N - \mathcal{F}_{L_N}[f]\|_{L^\infty(\mathcal{A}_N)} = O(N^{-\kappa-\beta})$.
   * `Complex.fourierMaster_circleAngularDeriv_approx`:
     $\|D_\tau^j f_N - D_\tau^j f\|_{L^\infty(\mathbb{T})} = O(N^{j-\kappa-\beta})$ for
     $j \le \kappa$.
   * `Complex.fourierMaster_annulusCkHolder_isBigO`:
     uniform $C^{\kappa,\beta}(\mathcal{A}_N)$ boundedness in both polar and Wirtinger norms,
     eventual membership in `IsAnnulusCkHolder` / `IsDomainCkHolder`, uniform holomorphic complex
     derivative bounds $\|f_N^{(j)}\|_{L^\infty(\mathcal{A}_N)} = O(1)$ ($j \le \kappa$), and
     $[f_N^{(\kappa)}]_{\mathcal{A}_N,\beta} = O(1)$.
3. **Uniform convergence of radially shifted Fourier truncations (`coro:uni-conv-Fourier`)**:
   * `Complex.circleSupNorm_sub_laurentFourierTrunc_isBigO`:
     $\|f - f_{N,0}\|_{L^\infty(\mathbb{T})} = O(N^{-\kappa-\beta})$.
   * `Complex.radialShift_laurentFourierTrunc_isBigO_of_one_le`:
     $\sup_{|t| \le A \log N / N} \|f - f_{N,t}\|_{L^\infty(\mathbb{T})} = O(\log N / N)$ for
     $\kappa \ge 1$.
   * `Complex.radialShift_laurentFourierTrunc_isBigO_zero`:
     $\sup_{|t| \le A \log N / N} \|f - f_{N,t}\|_{L^\infty(\mathbb{T})} = O(N^{-\beta})$ for
     $\kappa = 0$.
4. **Sharpness and non-vacuity witnesses**:
   * `Complex.domainSupNorm_symmAnnulus_pow_eq_exp`: exact sharpness of the $e^{\delta M}$
     maximum-modulus factor.
   * `Complex.isDomainCkHolder_zpow`, `Complex.isAnnulusCkHolder_zpow`,
     `Complex.not_isDomainCkHolder_indicator_one`, `Complex.not_isAnnulusCkHolder_indicator_one`.

## Main declarations

* `Complex.laurentTruncOrder`, `Complex.laurentTruncOrder_def`,
  `Complex.laurentTruncOrder_le_div_log`, `Complex.laurentTruncOrder_mul_log_div_le`,
  `Complex.laurentTruncOrder_le_self`.
* `Complex.fourierMaster_annulus_approx`, `Complex.fourierMaster_circleAngularDeriv_approx`,
  `Complex.fourierMaster_annulusCkHolder_isBigO`.
* `Complex.circleSupNorm_sub_laurentFourierTrunc_isBigO`,
  `Complex.radialShift_laurentFourierTrunc_isBigO_of_one_le`,
  `Complex.radialShift_laurentFourierTrunc_isBigO_zero`.
* `Complex.domainSupNorm_symmAnnulus_pow_eq_exp`, `Complex.isDomainCkHolder_zpow`,
  `Complex.isAnnulusCkHolder_zpow`, `Complex.not_isDomainCkHolder_indicator_one`,
  `Complex.not_isAnnulusCkHolder_indicator_one`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Fourier Metric Set Topology
open scoped ComplexConjugate Finset Real

namespace Complex

/-! ### 1. Logarithmic Truncation Order and Asymptotic Rates -/

/-- Logarithmic Fourier truncation order `L_N = ⌊N / log N⌋`. -/
def laurentTruncOrder (N : ℕ) : ℕ :=
  Nat.floor ((N : ℝ) / Real.log N)

/-- Definitional equation for `Complex.laurentTruncOrder`. -/
theorem laurentTruncOrder_def (N : ℕ) :
    laurentTruncOrder N = Nat.floor ((N : ℝ) / Real.log N) := by rfl

theorem laurentTruncOrder_le_div_log {N : ℕ} (hN : 2 ≤ N) :
    (laurentTruncOrder N : ℝ) ≤ (N : ℝ) / Real.log N :=
  Nat.floor_le (div_nonneg (Nat.cast_nonneg N)
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))))

theorem laurentTruncOrder_mul_log_div_le {A : ℝ} (hA : 0 ≤ A) {N : ℕ} (hN : 2 ≤ N) :
    (laurentTruncOrder N : ℝ) * (A * Real.log N / N) ≤ A := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  calc (laurentTruncOrder N : ℝ) * (A * Real.log N / N)
      ≤ ((N : ℝ) / Real.log N) * (A * Real.log N / N) :=
        mul_le_mul_of_nonneg_right (laurentTruncOrder_le_div_log hN) (by positivity)
    _ = A := by field_simp [hN_pos.ne', hlog_pos.ne']

theorem laurentTruncOrder_le_self {N : ℕ} (hN : 3 ≤ N) : laurentTruncOrder N ≤ N := by
  have hlog : (1 : ℝ) < Real.log N := by
    have h1 : Real.exp 1 < (N : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
        (by exact_mod_cast hN)
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h1
  have hdiv : (N : ℝ) / Real.log N ≤ N := div_le_self (Nat.cast_nonneg N) hlog.le
  exact Nat.floor_le_of_le hdiv

private lemma isLittleO_log_rpow_nat_atTop (r : ℝ) {s : ℝ} (hs : 0 < s) :
    (fun N : ℕ ↦ Real.log N ^ r) =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ s) :=
  (isLittleO_log_rpow_rpow_atTop r hs).comp_tendsto tendsto_natCast_atTop_atTop

private lemma tendsto_div_log_atTop :
    Tendsto (fun N : ℕ ↦ (N : ℝ) / Real.log N) atTop atTop := by
  have h := isLittleO_log_rpow_nat_atTop 1 (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Asymptotics.isLittleO_iff] at h
  have hev := h (show (0 : ℝ) < 1 by norm_num)
  refine Filter.tendsto_atTop_mono' atTop ?_
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hev, Filter.eventually_ge_atTop (2 : ℕ)] with N hN hN2
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_pos hlog_pos,
    abs_of_pos (Real.rpow_pos_of_pos hN_pos _), one_mul] at hN
  have hsplit : (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hN_pos]; norm_num
  rw [Function.comp_apply, le_div_iff₀ hlog_pos]
  calc (N : ℝ) ^ (1 / 2 : ℝ) * Real.log N ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg hN_pos.le _)
    _ = N := hsplit.symm

private lemma eventually_laurentTruncOrder_ge_div_two_log :
    ∀ᶠ N : ℕ in atTop, 2 ≤ laurentTruncOrder N ∧
      (N : ℝ) / (2 * Real.log N) ≤ (laurentTruncOrder N : ℝ) := by
  filter_upwards [tendsto_div_log_atTop.eventually_ge_atTop 3,
    Filter.eventually_ge_atTop (3 : ℕ)] with N h3 hN3
  have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  refine ⟨Nat.le_floor (by linarith), ?_⟩
  have hfl : (N : ℝ) / Real.log N - 1 < (laurentTruncOrder N : ℝ) := Nat.sub_one_lt_floor _
  have hdiv : (N : ℝ) / (2 * Real.log N) = ((N : ℝ) / Real.log N) / 2 := by ring
  linarith

private lemma isBigO_log_div_laurentTruncOrder_rpow (κ : ℕ) {α β : ℝ}
    (hα0 : 0 < α) (hβα : β < α) :
    (fun N : ℕ ↦ Real.log (laurentTruncOrder N) /
      (laurentTruncOrder N : ℝ) ^ ((κ : ℝ) + α)) =O[atTop]
    (fun N : ℕ ↦ (N : ℝ) ^ (-((κ : ℝ) + β))) := by
  have hlo := isLittleO_log_rpow_nat_atTop (1 + (κ : ℝ) + α) (sub_pos.mpr hβα)
  rw [Asymptotics.isLittleO_iff] at hlo
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 : ℝ) ^ ((κ : ℝ) + α), ?_⟩
  filter_upwards [hlo (show (0 : ℝ) < 1 by norm_num),
    eventually_laurentTruncOrder_ge_div_two_log, Filter.eventually_ge_atTop (3 : ℕ)]
    with N hN ⟨hL2, hL_lo⟩ hN3
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL_pos : (0 : ℝ) < laurentTruncOrder N := by
    exact_mod_cast (by omega : 0 < laurentTruncOrder N)
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogL_nonneg : 0 ≤ Real.log (laurentTruncOrder N) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ laurentTruncOrder N))
  have hlogL_le : Real.log (laurentTruncOrder N) ≤ Real.log N :=
    Real.log_le_log hL_pos (by exact_mod_cast laurentTruncOrder_le_self hN3)
  simp only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlogL_nonneg
    (Real.rpow_nonneg hL_pos.le _)), abs_of_pos (Real.rpow_pos_of_pos hN_pos _)]
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlogN_pos _),
    abs_of_pos (Real.rpow_pos_of_pos hN_pos _), one_mul] at hN
  have hL_inv : ((laurentTruncOrder N : ℝ) ^ ((κ : ℝ) + α))⁻¹ ≤
      (2 * Real.log N / N) ^ ((κ : ℝ) + α) := by
    rw [← Real.inv_rpow hL_pos.le,
      show 2 * Real.log N / (N : ℝ) = ((N : ℝ) / (2 * Real.log N))⁻¹ by
        field_simp [hN_pos.ne', hlogN_pos.ne']]
    exact Real.rpow_le_rpow (inv_nonneg.mpr hL_pos.le)
      (inv_anti₀ (by positivity) hL_lo) (by positivity)
  calc Real.log (laurentTruncOrder N) / (laurentTruncOrder N : ℝ) ^ ((κ : ℝ) + α)
      ≤ Real.log N * (2 * Real.log N / N) ^ ((κ : ℝ) + α) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hlogL_le hL_inv (inv_nonneg.mpr (Real.rpow_nonneg hL_pos.le _))
          hlogN_pos.le
    _ = (2 : ℝ) ^ ((κ : ℝ) + α) * (Real.log N ^ (1 + (κ : ℝ) + α) *
          (N : ℝ) ^ (-((κ : ℝ) + α))) := by
        rw [Real.div_rpow (by positivity) hN_pos.le, Real.mul_rpow (by positivity) hlogN_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hN_pos.le]
        have hlr : Real.log N * Real.log N ^ ((κ : ℝ) + α) = Real.log N ^ (1 + (κ : ℝ) + α) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (Real.log N)]
          rw [← Real.rpow_add hlogN_pos]; congr 1; ring
        calc Real.log N * ((2 : ℝ) ^ ((κ : ℝ) + α) * Real.log N ^ ((κ : ℝ) + α) *
                (N : ℝ) ^ (-((κ : ℝ) + α)))
            = (2 : ℝ) ^ ((κ : ℝ) + α) * ((Real.log N * Real.log N ^ ((κ : ℝ) + α)) *
                (N : ℝ) ^ (-((κ : ℝ) + α))) := by ring
          _ = _ := by rw [hlr]
    _ ≤ (2 : ℝ) ^ ((κ : ℝ) + α) * ((N : ℝ) ^ (α - β) * (N : ℝ) ^ (-((κ : ℝ) + α))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hN_pos.le _)) (by positivity)
    _ = (2 : ℝ) ^ ((κ : ℝ) + α) * (N : ℝ) ^ (-((κ : ℝ) + β)) := by
        rw [← Real.rpow_add hN_pos]; congr 2; ring

private lemma circleSupNorm_sub_laurentFourierTrunc_laurentTruncOrder_isBigO
    {κ : ℕ} {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβα : β < α)
    {f : ℂ → ℂ} (hf : IsCircleCkHolder κ α f) :
    (fun N : ℕ ↦ circleSupNorm (fun ζ ↦ f ζ - laurentFourierTrunc (laurentTruncOrder N) f ζ))
      =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (-((κ : ℝ) + β))) := by
  obtain ⟨C, _, hC⟩ := exists_circleSupNorm_sub_laurentFourierTrunc_le κ hα0 hα1
  have hrate := isBigO_log_div_laurentTruncOrder_rpow κ hα0 hβα
  refine (Asymptotics.IsBigO.of_bound (C * circleCkHolderNorm κ α f) ?_).trans hrate
  filter_upwards [eventually_laurentTruncOrder_ge_div_two_log] with N ⟨hL2, _⟩
  have hL_pos : (0 : ℝ) < laurentTruncOrder N := by
    exact_mod_cast (by omega : 0 < laurentTruncOrder N)
  have hlogL : 0 ≤ Real.log (laurentTruncOrder N) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ laurentTruncOrder N))
  rw [Real.norm_eq_abs, abs_of_nonneg (circleSupNorm_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hlogL (Real.rpow_nonneg hL_pos.le _))]
  exact hC f hf (laurentTruncOrder N) hL2

private lemma circleSupNorm_add_le_of_continuous {u v : ℂ → ℂ}
    (hu : Continuous (fun θ : ℝ ↦ u (Complex.exp (Complex.I * θ))))
    (hv : Continuous (fun θ : ℝ ↦ v (Complex.exp (Complex.I * θ)))) :
    circleSupNorm (fun ζ ↦ u ζ + v ζ) ≤ circleSupNorm u + circleSupNorm v :=
  circleSupNorm_le fun _ hζ ↦ (norm_add_le _ _).trans
    (add_le_add (norm_le_circleSupNorm_of_continuous hu hζ)
      (norm_le_circleSupNorm_of_continuous hv hζ))

private lemma circleSupNorm_iterate_angularDeriv_le_pow {M : ℕ} (j : ℕ) {g : ℂ → ℂ}
    (hg : IsLaurentPolyOfDegLe M g) :
    circleSupNorm (circleAngularDeriv^[j] g) ≤ (M : ℝ) ^ j * circleSupNorm g := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    exact (circleSupNorm_angularDeriv_le_of_isLaurentPolyOfDegLe
      (isLaurentPolyOfDegLe_circleAngularDeriv_iterate k hg)).trans
      (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg M) |>.trans_eq (by ring))

private lemma isCircleCkHolder_iterate_deriv_angular {κ j : ℕ} {α : ℝ} {f : ℂ → ℂ}
    (hf : IsCircleCkHolder κ α f) (hj : j ≤ κ) :
    IsCircleCkHolder (κ - j) α (circleAngularDeriv^[j] f) := by
  induction j generalizing κ f with
  | zero => simpa using hf
  | succ k ih =>
    cases κ with
    | zero => omega
    | succ κ' =>
      rw [Function.iterate_succ_apply, Nat.succ_sub_succ]
      exact ih hf.deriv_angular (Nat.le_of_succ_le_succ hj)

private lemma circleAngularDeriv_iterate_sub_eq {j : ℕ} {u v : ℂ → ℂ}
    (hu : ContDiff ℝ j (fun θ : ℝ ↦ u (Complex.exp (Complex.I * θ))))
    (hv : ContDiff ℝ j (fun θ : ℝ ↦ v (Complex.exp (Complex.I * θ))))
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    (circleAngularDeriv^[j] (fun w ↦ u w - v w)) ζ =
      (circleAngularDeriv^[j] u) ζ - (circleAngularDeriv^[j] v) ζ := by
  have hζn : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
  have hζ_eq : Complex.exp (Complex.I * Complex.arg ζ) = ζ := by
    rw [mul_comm]; have h := Complex.norm_mul_exp_arg_mul_I ζ
    rwa [hζn, Complex.ofReal_one, one_mul] at h
  rw [← hζ_eq, circleAngularDeriv_iterate_exp_I, circleAngularDeriv_iterate_exp_I,
    circleAngularDeriv_iterate_exp_I]
  exact iteratedDeriv_sub (hu.contDiffAt) (hv.contDiffAt)

/-! ### 2. Shrinking-Annulus Fourier Master Theorem (`theo:Fourier-Master`) -/

private lemma circleSupNorm_sub_laurentFourierTrunc_isBigO_of_approx {κ : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℂ → ℂ} (hf : IsCircleCkHolder κ α f)
    {fseq : ℕ → ℂ → ℂ} {C : ℕ}
    (hC_ev : ∀ᶠ N in atTop, IsLaurentPolyOfDegLe (C * laurentTruncOrder N) (fseq N))
    (happrox : ∀ γ : ℝ, 0 < γ → γ < α →
      (fun N : ℕ ↦ circleSupNorm (fun ζ ↦ fseq N ζ - f ζ)) =O[atTop]
        (fun N : ℕ ↦ (N : ℝ) ^ (-((κ : ℝ) + γ))))
    {γ : ℝ} (hγ0 : 0 < γ) (hγα : γ < α) :
    (fun N : ℕ ↦ circleSupNorm
      (fun ζ ↦ fseq N ζ - laurentFourierTrunc (laurentTruncOrder N) f ζ)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (-((κ : ℝ) + γ))) := by
  have h1 := happrox γ hγ0 hγα
  have h2 := circleSupNorm_sub_laurentFourierTrunc_laurentTruncOrder_isBigO hα0 hα1 hγα hf
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans (h1.add h2)
  filter_upwards [hC_ev] with N hCN
  have hcf := hf.1.continuous
  have hcfN := IsLaurentPolyOfDegLe.continuous_exp_I hCN
  have hcF := IsLaurentPolyOfDegLe.continuous_exp_I
    (isLaurentPolyOfDegLe_laurentFourierTrunc (laurentTruncOrder N) f)
  have hsplit : (fun ζ ↦ fseq N ζ - laurentFourierTrunc (laurentTruncOrder N) f ζ) =
      fun ζ ↦ (fseq N ζ - f ζ) + (f ζ - laurentFourierTrunc (laurentTruncOrder N) f ζ) := by
    ext ζ; ring
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (circleSupNorm_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (circleSupNorm_nonneg _) (circleSupNorm_nonneg _)), hsplit]
  exact circleSupNorm_add_le_of_continuous (hcfN.sub hcf) (hcf.sub hcF)

private lemma isLaurentPolyOfDegLe_sub_laurentFourierTrunc {C N : ℕ} {g f : ℂ → ℂ}
    (hg : IsLaurentPolyOfDegLe (C * N) g) :
    IsLaurentPolyOfDegLe (max C 1 * N) (fun z ↦ g z - laurentFourierTrunc N f z) := by
  have h1 : IsLaurentPolyOfDegLe (max C 1 * N) g :=
    isLaurentPolyOfDegLe_mono (Nat.mul_le_mul_right N (le_max_left C 1)) hg
  have h2 : IsLaurentPolyOfDegLe (max C 1 * N) (laurentFourierTrunc N f) :=
    isLaurentPolyOfDegLe_mono (by
      calc N = 1 * N := (one_mul N).symm
        _ ≤ max C 1 * N := Nat.mul_le_mul_right N (le_max_right C 1))
      (isLaurentPolyOfDegLe_laurentFourierTrunc N f)
  simpa only [max_self] using isLaurentPolyOfDegLe_sub h1 h2

/-- **Shrinking-Annulus Fourier Master Theorem, Part (a)** (`theo:Fourier-Master`):
if `f ∈ C^{κ,α}(𝕋)`, `A > 0`, and `f_N` are Laurent polynomials of degree `≤ C * L_N` satisfying
`‖f_N - f‖_{L^∞(𝕋)} = O(N^{-κ-γ})` for every `γ ∈ (0, α)`, then for every `β ∈ (0, α)`,
`‖f_N - ℱ_{L_N}[f]‖_{L^∞(A_N)} = O(N^{-κ-β})` on `A_N = symmAnnulus (A * log N / N)`. -/
theorem fourierMaster_annulus_approx {κ : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℂ → ℂ} (hf : IsCircleCkHolder κ α f) {A : ℝ} (hA : 0 < A)
    {fseq : ℕ → ℂ → ℂ}
    (hdeg : ∃ C : ℕ, ∀ᶠ N in atTop, IsLaurentPolyOfDegLe (C * laurentTruncOrder N) (fseq N))
    (happrox : ∀ γ : ℝ, 0 < γ → γ < α →
      (fun N : ℕ ↦ circleSupNorm (fun ζ ↦ fseq N ζ - f ζ)) =O[atTop]
        (fun N : ℕ ↦ (N : ℝ) ^ (-((κ : ℝ) + γ))))
    {β : ℝ} (hβ0 : 0 < β) (hβα : β < α) :
    (fun N : ℕ ↦ domainSupNorm (symmAnnulus (A * Real.log N / N))
      (fun z ↦ fseq N z - laurentFourierTrunc (laurentTruncOrder N) f z)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (-((κ : ℝ) + β))) := by
  obtain ⟨C, hC_ev⟩ := hdeg
  set C₁ : ℕ := max C 1
  have hdiff_circ := circleSupNorm_sub_laurentFourierTrunc_isBigO_of_approx hα0 hα1 hf hC_ev
    happrox hβ0 hβα
  refine (Asymptotics.IsBigO.of_bound (Real.exp ((C₁ : ℝ) * A)) ?_).trans hdiff_circ
  filter_upwards [hC_ev, Filter.eventually_ge_atTop (2 : ℕ)] with N hCN hN2
  have hg_deg : IsLaurentPolyOfDegLe (C₁ * laurentTruncOrder N)
      (fun z ↦ fseq N z - laurentFourierTrunc (laurentTruncOrder N) f z) :=
    isLaurentPolyOfDegLe_sub_laurentFourierTrunc hCN
  have hbd := domainSupNorm_symmAnnulus_le_exp_mul_circleSupNorm hg_deg (A * Real.log N / N)
  have hexp : Real.exp (A * Real.log N / N * (C₁ * laurentTruncOrder N : ℕ)) ≤
      Real.exp ((C₁ : ℝ) * A) := by
    refine Real.exp_le_exp.mpr ?_
    push_cast
    have hL := laurentTruncOrder_mul_log_div_le hA.le hN2
    calc A * Real.log N / N * ((C₁ : ℝ) * (laurentTruncOrder N : ℝ))
        = (C₁ : ℝ) * ((laurentTruncOrder N : ℝ) * (A * Real.log N / N)) := by ring
      _ ≤ (C₁ : ℝ) * A := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg C₁)
  rw [Real.norm_eq_abs, abs_of_nonneg (domainSupNorm_nonneg _ _), Real.norm_eq_abs,
    abs_of_nonneg (circleSupNorm_nonneg _)]
  exact hbd.trans (mul_le_mul_of_nonneg_right hexp (circleSupNorm_nonneg _))

/-- **Shrinking-Annulus Fourier Master Theorem, Part (c, angular derivatives)**
(`theo:Fourier-Master`): for every `j ≤ κ` and `β ∈ (0, α)`,
`‖D_τ^j f_N - D_τ^j f‖_{L^∞(𝕋)} = O(N^{j - κ - β})`. -/
theorem fourierMaster_circleAngularDeriv_approx {κ : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℂ → ℂ} (hf : IsCircleCkHolder κ α f)
    {fseq : ℕ → ℂ → ℂ}
    (hdeg : ∃ C : ℕ, ∀ᶠ N in atTop, IsLaurentPolyOfDegLe (C * laurentTruncOrder N) (fseq N))
    (happrox : ∀ γ : ℝ, 0 < γ → γ < α →
      (fun N : ℕ ↦ circleSupNorm (fun ζ ↦ fseq N ζ - f ζ)) =O[atTop]
        (fun N : ℕ ↦ (N : ℝ) ^ (-((κ : ℝ) + γ))))
    {j : ℕ} (hj : j ≤ κ) {β : ℝ} (hβ0 : 0 < β) (hβα : β < α) :
    (fun N : ℕ ↦ circleSupNorm (fun ζ ↦ (circleAngularDeriv^[j] (fseq N)) ζ -
      (circleAngularDeriv^[j] f) ζ)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((j : ℝ) - (κ : ℝ) - β)) := by
  obtain ⟨C, hC_ev⟩ := hdeg
  set C₁ : ℕ := max C 1
  have hdiff_circ := circleSupNorm_sub_laurentFourierTrunc_isBigO_of_approx hα0 hα1 hf hC_ev
    happrox hβ0 hβα
  have hterm1 : (fun N : ℕ ↦ circleSupNorm (fun ζ ↦ (circleAngularDeriv^[j] (fseq N)) ζ -
      (circleAngularDeriv^[j] (laurentFourierTrunc (laurentTruncOrder N) f)) ζ)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((j : ℝ) - (κ : ℝ) - β)) := by
    have hpow : (fun N : ℕ ↦ ((C₁ : ℝ) * (N : ℝ)) ^ j *
        circleSupNorm (fun ζ ↦ fseq N ζ - laurentFourierTrunc (laurentTruncOrder N) f ζ))
        =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ ((j : ℝ) - (κ : ℝ) - β)) := by
      have hmul := (Asymptotics.isBigO_refl (fun N : ℕ ↦ ((C₁ : ℝ) * (N : ℝ)) ^ j) atTop).mul
        hdiff_circ
      refine hmul.trans (Asymptotics.IsBigO.of_bound ((C₁ : ℝ) ^ j) ?_)
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN1
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      rw [mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg C₁) j)
          (pow_nonneg hN_pos.le j)) (Real.rpow_nonneg hN_pos.le _)),
        abs_of_pos (Real.rpow_pos_of_pos hN_pos _), mul_assoc, ← Real.rpow_natCast (N : ℝ) j,
        ← Real.rpow_add hN_pos, show (j : ℝ) + -((κ : ℝ) + β) = (j : ℝ) - (κ : ℝ) - β by ring]
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans hpow
    filter_upwards [hC_ev, Filter.eventually_ge_atTop (3 : ℕ)] with N hCN hN3
    have hg_deg : IsLaurentPolyOfDegLe (C₁ * laurentTruncOrder N)
        (fun z ↦ fseq N z - laurentFourierTrunc (laurentTruncOrder N) f z) :=
      isLaurentPolyOfDegLe_sub_laurentFourierTrunc hCN
    have hcongr : circleSupNorm (fun ζ ↦ (circleAngularDeriv^[j] (fseq N)) ζ -
          (circleAngularDeriv^[j] (laurentFourierTrunc (laurentTruncOrder N) f)) ζ) =
        circleSupNorm (circleAngularDeriv^[j]
          (fun z ↦ fseq N z - laurentFourierTrunc (laurentTruncOrder N) f z)) := by
      refine circleSupNorm_congr fun ζ hζ ↦ ?_
      exact (circleAngularDeriv_iterate_sub_eq
        (isCircleCkHolder_of_isLaurentPolyOfDegLe j hα1.le hCN).1
        (isCircleCkHolder_of_isLaurentPolyOfDegLe j hα1.le
          (isLaurentPolyOfDegLe_laurentFourierTrunc _ _)).1 hζ).symm
    have hL_le : (C₁ * laurentTruncOrder N : ℝ) ≤ (C₁ : ℝ) * N :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast laurentTruncOrder_le_self hN3)
        (Nat.cast_nonneg C₁)
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (circleSupNorm_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (pow_nonneg (by positivity) j) (circleSupNorm_nonneg _)), hcongr]
    exact (circleSupNorm_iterate_angularDeriv_le_pow j hg_deg).trans
      (mul_le_mul_of_nonneg_right (by
        push_cast; exact pow_le_pow_left₀ (by positivity) hL_le j) (circleSupNorm_nonneg _))
  have hterm2 : (fun N : ℕ ↦ circleSupNorm (fun ζ ↦
      (circleAngularDeriv^[j] (laurentFourierTrunc (laurentTruncOrder N) f)) ζ -
      (circleAngularDeriv^[j] f) ζ)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ ((j : ℝ) - (κ : ℝ) - β)) := by
    have hfj : IsCircleCkHolder (κ - j) α (circleAngularDeriv^[j] f) :=
      isCircleCkHolder_iterate_deriv_angular hf hj
    have hbase := circleSupNorm_sub_laurentFourierTrunc_laurentTruncOrder_isBigO hα0 hα1 hβα hfj
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans (hbase.trans (Asymptotics.IsBigO.of_bound 1 ?_))
    · filter_upwards with N
      have hcongr : circleSupNorm (fun ζ ↦
            (circleAngularDeriv^[j] (laurentFourierTrunc (laurentTruncOrder N) f)) ζ -
            (circleAngularDeriv^[j] f) ζ) =
          circleSupNorm (fun ζ ↦ (circleAngularDeriv^[j] f) ζ -
            laurentFourierTrunc (laurentTruncOrder N) (circleAngularDeriv^[j] f) ζ) := by
        rw [circleSupNorm_def, circleSupNorm_def]; congr 1; ext r; simp only [Set.mem_image]
        have hpt : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
            ‖(circleAngularDeriv^[j] (laurentFourierTrunc (laurentTruncOrder N) f)) ζ -
              (circleAngularDeriv^[j] f) ζ‖ =
            ‖(circleAngularDeriv^[j] f) ζ -
              laurentFourierTrunc (laurentTruncOrder N) (circleAngularDeriv^[j] f) ζ‖ := by
          intro ζ hζ
          have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
          rw [circleAngularDeriv_iterate_laurentFourierTrunc _ hf.1 hj hζ0, norm_sub_rev]
        exact ⟨fun ⟨ζ, hζ, hr⟩ ↦ ⟨ζ, hζ, hpt ζ hζ ▸ hr⟩,
          fun ⟨ζ, hζ, hr⟩ ↦ ⟨ζ, hζ, (hpt ζ hζ).symm ▸ hr⟩⟩
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (circleSupNorm_nonneg _), Real.norm_eq_abs,
        abs_of_nonneg (circleSupNorm_nonneg _), hcongr]
    · filter_upwards with N
      have hexp : -(((κ - j : ℕ) : ℝ) + β) = (j : ℝ) - (κ : ℝ) - β := by
        rw [Nat.cast_sub hj]; ring
      rw [one_mul, hexp]
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans (hterm1.add hterm2)
  filter_upwards [hC_ev] with N hCN
  have hcfj : Continuous (fun θ : ℝ ↦ (circleAngularDeriv^[j] f) (Complex.exp (Complex.I * θ))) :=
    IsCircleCkHolder.continuous_iterate hf hj
  have hcfNj : Continuous (fun θ : ℝ ↦
      (circleAngularDeriv^[j] (fseq N)) (Complex.exp (Complex.I * θ))) :=
    IsLaurentPolyOfDegLe.continuous_exp_I (isLaurentPolyOfDegLe_circleAngularDeriv_iterate j hCN)
  have hcFj : Continuous (fun θ : ℝ ↦
      (circleAngularDeriv^[j] (laurentFourierTrunc (laurentTruncOrder N) f))
        (Complex.exp (Complex.I * θ))) :=
    IsLaurentPolyOfDegLe.continuous_exp_I (isLaurentPolyOfDegLe_circleAngularDeriv_iterate j
      (isLaurentPolyOfDegLe_laurentFourierTrunc _ _))
  have hsplit : (fun ζ ↦ (circleAngularDeriv^[j] (fseq N)) ζ - (circleAngularDeriv^[j] f) ζ) =
      fun ζ ↦ ((circleAngularDeriv^[j] (fseq N)) ζ -
          (circleAngularDeriv^[j] (laurentFourierTrunc (laurentTruncOrder N) f)) ζ) +
        ((circleAngularDeriv^[j] (laurentFourierTrunc (laurentTruncOrder N) f)) ζ -
          (circleAngularDeriv^[j] f) ζ) := by ext ζ; ring
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (circleSupNorm_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (circleSupNorm_nonneg _) (circleSupNorm_nonneg _)), hsplit]
  exact circleSupNorm_add_le_of_continuous (hcfNj.sub hcFj) (hcFj.sub hcfj)

/-- **Shrinking-Annulus Fourier Master Theorem, Parts (b) and (c)** (`theo:Fourier-Master`):
under the hypotheses of `fourierMaster_annulus_approx`, on `𝒜_N = symmAnnulus (A * log N / N)`
we obtain:
1. `annulusCkHolderNorm κ β (𝒜_N) (fseq N) = O(1)` and `∀ᶠ N, IsAnnulusCkHolder κ β (𝒜_N) (fseq N)`,
2. `domainCkHolderNorm κ β (𝒜_N) (fseq N) = O(1)` and `∀ᶠ N, IsDomainCkHolder κ β (𝒜_N) (fseq N)`,
3. for every `j ≤ κ`, `domainSupNorm (𝒜_N) (iteratedDeriv j (fseq N)) = O(1)`,
4. `domainHolderSeminorm β (𝒜_N) (iteratedDeriv κ (fseq N)) = O(1)`. -/
theorem fourierMaster_annulusCkHolder_isBigO {κ : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℂ → ℂ} (hf : IsCircleCkHolder κ α f) {A : ℝ} (hA : 0 < A)
    {fseq : ℕ → ℂ → ℂ}
    (hdeg : ∃ C : ℕ, ∀ᶠ N in atTop, IsLaurentPolyOfDegLe (C * laurentTruncOrder N) (fseq N))
    (happrox : ∀ γ : ℝ, 0 < γ → γ < α →
      (fun N : ℕ ↦ circleSupNorm (fun ζ ↦ fseq N ζ - f ζ)) =O[atTop]
        (fun N : ℕ ↦ (N : ℝ) ^ (-((κ : ℝ) + γ))))
    {β : ℝ} (hβ0 : 0 < β) (hβα : β < α) :
    (fun N : ℕ ↦ annulusCkHolderNorm κ β (symmAnnulus (A * Real.log N / N)) (fseq N))
        =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      (fun N : ℕ ↦ domainCkHolderNorm κ β (symmAnnulus (A * Real.log N / N)) (fseq N))
        =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      (∀ᶠ N : ℕ in atTop, IsAnnulusCkHolder κ β (symmAnnulus (A * Real.log N / N)) (fseq N)) ∧
      (∀ᶠ N : ℕ in atTop, IsDomainCkHolder κ β (symmAnnulus (A * Real.log N / N)) (fseq N)) ∧
      (∀ j ≤ κ, (fun N : ℕ ↦ domainSupNorm (symmAnnulus (A * Real.log N / N))
        (iteratedDeriv j (fseq N))) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
      (fun N : ℕ ↦ domainHolderSeminorm β (symmAnnulus (A * Real.log N / N))
        (iteratedDeriv κ (fseq N))) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨C, hC_ev⟩ := hdeg
  set C₁ : ℕ := max C 1
  have hβ1 : β < 1 := lt_trans hβα hα1
  set γ : ℝ := (β + α) / 2
  have hβγ : β < γ := by dsimp only [γ]; linarith
  have hγα : γ < α := by dsimp only [γ]; linarith
  have hγ0 : 0 < γ := lt_trans hβ0 hβγ
  have hcirc_sup : ∀ j ≤ κ,
      (fun N : ℕ ↦ circleSupNorm (circleAngularDeriv^[j] (fseq N))) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
    intro j hj
    have hd := fourierMaster_circleAngularDeriv_approx hα0 hα1 hf ⟨C, hC_ev⟩ happrox hj hβ0 hβα
    have hd1 : (fun N : ℕ ↦ circleSupNorm (fun ζ ↦ (circleAngularDeriv^[j] (fseq N)) ζ -
        (circleAngularDeriv^[j] f) ζ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine hd.trans (Asymptotics.IsBigO.of_bound 1 ?_)
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN1
      have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _),
        Real.norm_eq_abs, abs_of_pos one_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hN_ge
        (by have : (j : ℝ) ≤ κ := Nat.cast_le.mpr hj; linarith)
    have hconst : (fun _ : ℕ ↦ circleSupNorm (circleAngularDeriv^[j] f)) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) :=
      Asymptotics.IsBigO.of_bound (circleSupNorm (circleAngularDeriv^[j] f))
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (circleSupNorm_nonneg _), Real.norm_eq_abs,
            abs_of_pos one_pos, mul_one])
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans (hd1.add hconst)
    filter_upwards [hC_ev] with N hCN
    have hcfj := IsCircleCkHolder.continuous_iterate hf hj
    have hcfNj := IsLaurentPolyOfDegLe.continuous_exp_I
      (isLaurentPolyOfDegLe_circleAngularDeriv_iterate j hCN)
    have hsplit : circleAngularDeriv^[j] (fseq N) = fun ζ ↦
        ((circleAngularDeriv^[j] (fseq N)) ζ - (circleAngularDeriv^[j] f) ζ) +
          (circleAngularDeriv^[j] f) ζ := by ext ζ; ring
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (circleSupNorm_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (circleSupNorm_nonneg _) (circleSupNorm_nonneg _))]
    conv_lhs => rw [hsplit]
    exact circleSupNorm_add_le_of_continuous (hcfNj.sub hcfj) hcfj
  have hcirc_hol : (fun N : ℕ ↦ circleHolderSeminorm β (circleAngularDeriv^[κ] (fseq N))) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
    obtain ⟨CF, _, hCF⟩ := exists_circleCkHolderNorm_laurentFourierTrunc_le κ hβ0 hβα hα1
    have hdiff_γ := circleSupNorm_sub_laurentFourierTrunc_isBigO_of_approx hα0 hα1 hf hC_ev
      happrox hγ0 hγα
    have hrem : (fun N : ℕ ↦ circleHolderSeminorm β (fun ζ ↦
        (circleAngularDeriv^[κ] (fseq N)) ζ -
        (circleAngularDeriv^[κ] (laurentFourierTrunc (laurentTruncOrder N) f)) ζ)) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
      set cβ : ℝ := (2 : ℝ) ^ (1 - 2 * β) * Real.pi ^ β
      have hpow : (fun N : ℕ ↦ cβ * ((C₁ : ℝ) * (N : ℝ)) ^ ((κ : ℝ) + β) *
          circleSupNorm (fun ζ ↦ fseq N ζ - laurentFourierTrunc (laurentTruncOrder N) f ζ))
          =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
        have hmul := (Asymptotics.isBigO_refl
          (fun N : ℕ ↦ cβ * ((C₁ : ℝ) * (N : ℝ)) ^ ((κ : ℝ) + β)) atTop).mul hdiff_γ
        refine hmul.trans (Asymptotics.IsBigO.of_bound (cβ * (C₁ : ℝ) ^ ((κ : ℝ) + β)) ?_)
        filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN1
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos one_pos, mul_one,
          abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
            (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hN_pos.le _)),
          Real.mul_rpow (Nat.cast_nonneg C₁) hN_pos.le]
        have hNpow : (N : ℝ) ^ ((κ : ℝ) + β) * (N : ℝ) ^ (-((κ : ℝ) + γ)) ≤ 1 := by
          rw [← Real.rpow_add hN_pos, show (κ : ℝ) + β + -((κ : ℝ) + γ) = β - γ by ring]
          exact Real.rpow_le_one_of_one_le_of_nonpos hN_ge (by linarith)
        calc cβ * ((C₁ : ℝ) ^ ((κ : ℝ) + β) * (N : ℝ) ^ ((κ : ℝ) + β)) *
              (N : ℝ) ^ (-((κ : ℝ) + γ))
            = cβ * (C₁ : ℝ) ^ ((κ : ℝ) + β) *
                ((N : ℝ) ^ ((κ : ℝ) + β) * (N : ℝ) ^ (-((κ : ℝ) + γ))) := by ring
          _ ≤ cβ * (C₁ : ℝ) ^ ((κ : ℝ) + β) * 1 :=
              mul_le_mul_of_nonneg_left hNpow (by positivity)
          _ = cβ * (C₁ : ℝ) ^ ((κ : ℝ) + β) := mul_one _
      refine (Asymptotics.IsBigO.of_bound 1 ?_).trans hpow
      filter_upwards [hC_ev, Filter.eventually_ge_atTop (3 : ℕ)] with N hCN hN3
      have hg_deg : IsLaurentPolyOfDegLe (C₁ * laurentTruncOrder N)
          (fun z ↦ fseq N z - laurentFourierTrunc (laurentTruncOrder N) f z) :=
        isLaurentPolyOfDegLe_sub_laurentFourierTrunc hCN
      have hcongr : circleHolderSeminorm β (fun ζ ↦ (circleAngularDeriv^[κ] (fseq N)) ζ -
            (circleAngularDeriv^[κ] (laurentFourierTrunc (laurentTruncOrder N) f)) ζ) =
          circleHolderSeminorm β (circleAngularDeriv^[κ]
            (fun z ↦ fseq N z - laurentFourierTrunc (laurentTruncOrder N) f z)) :=
        circleHolderSeminorm_congr fun ζ hζ ↦ (circleAngularDeriv_iterate_sub_eq
          (isCircleCkHolder_of_isLaurentPolyOfDegLe κ hα1.le hCN).1
          (isCircleCkHolder_of_isLaurentPolyOfDegLe κ hα1.le
            (isLaurentPolyOfDegLe_laurentFourierTrunc _ _)).1 hζ).symm
      have h1 := circleHolderSeminorm_le_of_isLaurentPolyOfDegLe
        (isLaurentPolyOfDegLe_circleAngularDeriv_iterate κ hg_deg) hβ0 hβ1
      have h2 := circleSupNorm_iterate_angularDeriv_le_pow κ hg_deg
      have hM_le : ((C₁ * laurentTruncOrder N : ℕ) : ℝ) ≤ (C₁ : ℝ) * N := by
        push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast laurentTruncOrder_le_self hN3)
          (Nat.cast_nonneg C₁)
      have hM_pow : ((C₁ * laurentTruncOrder N : ℕ) : ℝ) ^ β *
          ((C₁ * laurentTruncOrder N : ℕ) : ℝ) ^ κ ≤
          ((C₁ : ℝ) * N) ^ ((κ : ℝ) + β) := by
        rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) (C₁ * laurentTruncOrder N)) with h0 | hp
        · rw [← h0, Real.zero_rpow hβ0.ne', zero_mul]; exact Real.rpow_nonneg (by positivity) _
        · rw [← Real.rpow_natCast _ κ, ← Real.rpow_add hp, add_comm β (κ : ℝ)]
          exact Real.rpow_le_rpow hp.le hM_le (by positivity)
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (circleHolderSeminorm_nonneg _ _),
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg (by positivity) _)) (circleSupNorm_nonneg _)), hcongr]
      calc circleHolderSeminorm β (circleAngularDeriv^[κ]
              (fun z ↦ fseq N z - laurentFourierTrunc (laurentTruncOrder N) f z))
          ≤ cβ * ((C₁ * laurentTruncOrder N : ℕ) : ℝ) ^ β *
              (((C₁ * laurentTruncOrder N : ℕ) : ℝ) ^ κ *
                circleSupNorm (fun z ↦ fseq N z - laurentFourierTrunc (laurentTruncOrder N) f z)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = cβ * (((C₁ * laurentTruncOrder N : ℕ) : ℝ) ^ β *
              ((C₁ * laurentTruncOrder N : ℕ) : ℝ) ^ κ) *
              circleSupNorm (fun z ↦ fseq N z - laurentFourierTrunc (laurentTruncOrder N) f z) := by
            ring
        _ ≤ cβ * ((C₁ : ℝ) * N) ^ ((κ : ℝ) + β) *
              circleSupNorm (fun z ↦ fseq N z - laurentFourierTrunc (laurentTruncOrder N) f z) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_pow (by positivity))
              (circleSupNorm_nonneg _)
    have htrunc : (fun N : ℕ ↦ circleHolderSeminorm β
        (circleAngularDeriv^[κ] (laurentFourierTrunc (laurentTruncOrder N) f))) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) :=
      Asymptotics.IsBigO.of_bound (CF * circleCkHolderNorm κ α f)
        (Filter.Eventually.of_forall fun N ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (circleHolderSeminorm_nonneg _ _), Real.norm_eq_abs,
            abs_of_pos one_pos, mul_one]
          exact (circleHolderSeminorm_iterate_le_circleCkHolderNorm κ β _).trans
            (hCF f hf (laurentTruncOrder N)))
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans (hrem.add htrunc)
    filter_upwards [hC_ev] with N hCN
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (circleHolderSeminorm_nonneg _ _),
      Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (circleHolderSeminorm_nonneg _ _)
        (circleHolderSeminorm_nonneg _ _))]
    have hFT_hol := (isCircleCkHolder_of_isLaurentPolyOfDegLe κ hβ1.le
      (isLaurentPolyOfDegLe_laurentFourierTrunc (laurentTruncOrder N) f)).2
    have hrem_hol : ∃ K : ℝ, 0 ≤ K ∧ ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ∀ η ∈ Metric.sphere (0 : ℂ) 1,
        ‖((circleAngularDeriv^[κ] (fseq N)) ζ -
            (circleAngularDeriv^[κ] (laurentFourierTrunc (laurentTruncOrder N) f)) ζ) -
          ((circleAngularDeriv^[κ] (fseq N)) η -
            (circleAngularDeriv^[κ] (laurentFourierTrunc (laurentTruncOrder N) f)) η)‖ ≤
          K * ‖ζ - η‖ ^ β := by
      obtain ⟨K1, hK1, h1'⟩ := (isCircleCkHolder_of_isLaurentPolyOfDegLe κ hβ1.le hCN).2
      obtain ⟨K2, hK2, h2'⟩ := hFT_hol
      refine ⟨K1 + K2, add_nonneg hK1 hK2, fun ζ hζ η hη ↦ ?_⟩
      rw [show ((circleAngularDeriv^[κ] (fseq N)) ζ -
            (circleAngularDeriv^[κ] (laurentFourierTrunc (laurentTruncOrder N) f)) ζ) -
          ((circleAngularDeriv^[κ] (fseq N)) η -
            (circleAngularDeriv^[κ] (laurentFourierTrunc (laurentTruncOrder N) f)) η) =
          ((circleAngularDeriv^[κ] (fseq N)) ζ - (circleAngularDeriv^[κ] (fseq N)) η) -
          ((circleAngularDeriv^[κ] (laurentFourierTrunc (laurentTruncOrder N) f)) ζ -
            (circleAngularDeriv^[κ] (laurentFourierTrunc (laurentTruncOrder N) f)) η) by ring]
      exact (norm_sub_le _ _).trans
        ((add_le_add (h1' ζ hζ η hη) (h2' ζ hζ η hη)).trans_eq (by ring))
    refine circleHolderSeminorm_le fun ζ hζ η hη ↦ ?_
    rw [show (circleAngularDeriv^[κ] (fseq N)) ζ - (circleAngularDeriv^[κ] (fseq N)) η =
        (((circleAngularDeriv^[κ] (fseq N)) ζ -
            (circleAngularDeriv^[κ] (laurentFourierTrunc (laurentTruncOrder N) f)) ζ) -
          ((circleAngularDeriv^[κ] (fseq N)) η -
            (circleAngularDeriv^[κ] (laurentFourierTrunc (laurentTruncOrder N) f)) η)) +
        ((circleAngularDeriv^[κ] (laurentFourierTrunc (laurentTruncOrder N) f)) ζ -
          (circleAngularDeriv^[κ] (laurentFourierTrunc (laurentTruncOrder N) f)) η) by ring]
    exact (norm_add_le _ _).trans ((add_le_add
      (norm_sub_le_circleHolderSeminorm hrem_hol hζ hη)
      (norm_sub_le_circleHolderSeminorm hFT_hol hζ hη)).trans_eq (by ring))
  have hcirc_norm : (fun N : ℕ ↦ circleCkHolderNorm κ β (fseq N)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hsum : (fun N : ℕ ↦ ∑ j ∈ Finset.range (κ + 1),
        circleSupNorm (circleAngularDeriv^[j] (fseq N))) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      have hfin : ∀ S : Finset ℕ, (∀ j ∈ S, j ≤ κ) →
          (fun N : ℕ ↦ ∑ j ∈ S, circleSupNorm (circleAngularDeriv^[j] (fseq N))) =O[atTop]
            (fun _ : ℕ ↦ (1 : ℝ)) := by
        classical
        intro S
        induction S using Finset.induction with
        | empty =>
          intro _
          exact Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun _ ↦ by simp)
        | @insert j S hj ih =>
          intro hS
          have h1 := hcirc_sup j (hS j (Finset.mem_insert_self j S))
          have h2 := ih fun k hk ↦ hS k (Finset.mem_insert_of_mem hk)
          simpa only [Finset.sum_insert hj] using h1.add h2
      exact hfin (Finset.range (κ + 1)) fun j hj ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simpa only [circleCkHolderNorm_def] using hsum.add hcirc_hol
  have hδ_ev : ∀ᶠ N : ℕ in atTop, 0 < A * Real.log N / N ∧ A * Real.log N / N < 1 := by
    have hlo := isLittleO_log_rpow_nat_atTop 1 one_pos
    rw [Asymptotics.isLittleO_iff] at hlo
    filter_upwards [hlo (show (0 : ℝ) < (2 * A)⁻¹ by positivity),
      Filter.eventually_ge_atTop (2 : ℕ)] with N hN hN2
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_pos hlog_pos, abs_of_pos hN_pos] at hN
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hN_pos]
    calc A * Real.log N ≤ A * ((2 * A)⁻¹ * N) := mul_le_mul_of_nonneg_left hN hA.le
      _ = N / 2 := by field_simp [hA.ne']
      _ < N := by linarith
  obtain ⟨cD, hcD_pos, hD⟩ := exists_domainCkHolderNorm_symmAnnulus_le_exp_mul κ hβ0 hβ1
  obtain ⟨cA, hcA_pos, hA_lem⟩ := exists_annulusCkHolderNorm_symmAnnulus_le_exp_mul κ hβ0 hβ1
  have hdom_mem : ∀ᶠ N : ℕ in atTop,
      IsDomainCkHolder κ β (symmAnnulus (A * Real.log N / N)) (fseq N) := by
    filter_upwards [hC_ev, hδ_ev] with N hCN ⟨hδ0, hδ1⟩
    exact (hD (C * laurentTruncOrder N) (fseq N) hCN hδ0 hδ1).1
  have hann_mem : ∀ᶠ N : ℕ in atTop,
      IsAnnulusCkHolder κ β (symmAnnulus (A * Real.log N / N)) (fseq N) := by
    filter_upwards [hC_ev, hδ_ev] with N hCN ⟨hδ0, hδ1⟩
    exact (hA_lem (C * laurentTruncOrder N) (fseq N) hCN hδ0 hδ1).1
  have hdom_O : (fun N : ℕ ↦ domainCkHolderNorm κ β
      (symmAnnulus (A * Real.log N / N)) (fseq N)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine (Asymptotics.IsBigO.of_bound (cD * Real.exp (2 * (C : ℝ) * A)) ?_).trans hcirc_norm
    filter_upwards [hC_ev, hδ_ev, Filter.eventually_ge_atTop (2 : ℕ)] with N hCN ⟨hδ0, hδ1⟩ hN2
    have hle := (hD (C * laurentTruncOrder N) (fseq N) hCN hδ0 hδ1).2
    have hexp : Real.exp (2 * (A * Real.log N / N) * (C * laurentTruncOrder N : ℕ)) ≤
        Real.exp (2 * (C : ℝ) * A) := by
      refine Real.exp_le_exp.mpr ?_
      push_cast
      have hL := laurentTruncOrder_mul_log_div_le hA.le hN2
      calc 2 * (A * Real.log N / N) * ((C : ℝ) * (laurentTruncOrder N : ℝ))
          = 2 * (C : ℝ) * ((laurentTruncOrder N : ℝ) * (A * Real.log N / N)) := by ring
        _ ≤ 2 * (C : ℝ) * A := mul_le_mul_of_nonneg_left hL (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (domainCkHolderNorm_nonneg _ _ _ _),
      Real.norm_eq_abs, abs_of_nonneg (circleCkHolderNorm_nonneg _ _ _)]
    exact hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hcD_pos.le) (circleCkHolderNorm_nonneg _ _ _))
  have hann_O : (fun N : ℕ ↦ annulusCkHolderNorm κ β
      (symmAnnulus (A * Real.log N / N)) (fseq N)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine (Asymptotics.IsBigO.of_bound (cA * Real.exp (2 * (C : ℝ) * A)) ?_).trans hcirc_norm
    filter_upwards [hC_ev, hδ_ev, Filter.eventually_ge_atTop (2 : ℕ)] with N hCN ⟨hδ0, hδ1⟩ hN2
    have hle := (hA_lem (C * laurentTruncOrder N) (fseq N) hCN hδ0 hδ1).2
    have hexp : Real.exp (2 * (A * Real.log N / N) * (C * laurentTruncOrder N : ℕ)) ≤
        Real.exp (2 * (C : ℝ) * A) := by
      refine Real.exp_le_exp.mpr ?_
      push_cast
      have hL := laurentTruncOrder_mul_log_div_le hA.le hN2
      calc 2 * (A * Real.log N / N) * ((C : ℝ) * (laurentTruncOrder N : ℝ))
          = 2 * (C : ℝ) * ((laurentTruncOrder N : ℝ) * (A * Real.log N / N)) := by ring
        _ ≤ 2 * (C : ℝ) * A := mul_le_mul_of_nonneg_left hL (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (annulusCkHolderNorm_nonneg _ _ _ _),
      Real.norm_eq_abs, abs_of_nonneg (circleCkHolderNorm_nonneg _ _ _)]
    exact hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hcA_pos.le) (circleCkHolderNorm_nonneg _ _ _))
  have hderiv_O : ∀ j ≤ κ, (fun N : ℕ ↦ domainSupNorm (symmAnnulus (A * Real.log N / N))
      (iteratedDeriv j (fseq N))) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    intro j hj
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans hdom_O
    filter_upwards [hC_ev] with N hCN
    have hdiffN : DifferentiableOn ℂ (fseq N) (symmAnnulus (A * Real.log N / N)) :=
      (differentiableOn_of_isLaurentPolyOfDegLe hCN).mono fun _ hz ↦ ne_zero_of_mem_symmAnnulus hz
    have hcongr : domainSupNorm (symmAnnulus (A * Real.log N / N)) (iteratedDeriv j (fseq N)) =
        domainSupNorm (symmAnnulus (A * Real.log N / N)) (iteratedWirtinger j 0 (fseq N)) :=
      domainSupNorm_congr fun z hz ↦
        (iteratedWirtinger_zero_right_eq_iteratedDeriv_of_differentiableOn
          (isOpen_symmAnnulus _) hdiffN j hz).symm
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (domainSupNorm_nonneg _ _), Real.norm_eq_abs,
      abs_of_nonneg (domainCkHolderNorm_nonneg _ _ _ _), hcongr]
    exact domainSupNorm_iteratedWirtinger_le (m := j) (n := 0) (by omega) β _ _
  have hhol_O : (fun N : ℕ ↦ domainHolderSeminorm β (symmAnnulus (A * Real.log N / N))
      (iteratedDeriv κ (fseq N))) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans hdom_O
    filter_upwards [hC_ev] with N hCN
    have hdiffN : DifferentiableOn ℂ (fseq N) (symmAnnulus (A * Real.log N / N)) :=
      (differentiableOn_of_isLaurentPolyOfDegLe hCN).mono fun _ hz ↦ ne_zero_of_mem_symmAnnulus hz
    have hcongr : domainHolderSeminorm β (symmAnnulus (A * Real.log N / N))
          (iteratedDeriv κ (fseq N)) =
        domainHolderSeminorm β (symmAnnulus (A * Real.log N / N))
          (iteratedWirtinger κ 0 (fseq N)) :=
      domainHolderSeminorm_congr fun z hz ↦
        (iteratedWirtinger_zero_right_eq_iteratedDeriv_of_differentiableOn
          (isOpen_symmAnnulus _) hdiffN κ hz).symm
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (domainHolderSeminorm_nonneg _ _ _),
      Real.norm_eq_abs, abs_of_nonneg (domainCkHolderNorm_nonneg _ _ _ _), hcongr]
    exact domainHolderSeminorm_iteratedWirtinger_le (m := κ) (n := 0) (add_zero κ) β _ _
  exact ⟨hann_O, hdom_O, hann_mem, hdom_mem, hderiv_O, hhol_O⟩

/-! ### 3. Uniform Convergence of Radially Shifted Fourier Truncations -/

/-- **Uniform convergence at `t = 0`** (`coro:uni-conv-Fourier`, part (a)): for
`f ∈ C^{κ,α}(𝕋)` and every `β ∈ (0, α)`, `‖f - ℱ_{L_N}[f]‖_{L^∞(𝕋)} = O(N^{-κ-β})`. -/
theorem circleSupNorm_sub_laurentFourierTrunc_isBigO {κ : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℂ → ℂ} (hf : IsCircleCkHolder κ α f)
    {β : ℝ} (hβα : β < α) :
    (fun N : ℕ ↦ circleSupNorm (fun ζ ↦ f ζ - laurentFourierTrunc (laurentTruncOrder N) f ζ))
      =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (-((κ : ℝ) + β))) :=
  circleSupNorm_sub_laurentFourierTrunc_laurentTruncOrder_isBigO hα0 hα1 hβα hf

private lemma abs_one_sub_exp_neg_le {t : ℝ} (ht : |t| ≤ 1) :
    |1 - Real.exp (-t)| ≤ Real.exp 1 * |t| := by
  by_cases ht0 : 0 ≤ t
  · have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  · push Not at ht0
    have h1 : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
    have h2 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h3 : Real.exp (-t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by rw [abs_le] at ht; linarith)
    rw [abs_of_nonpos (by linarith), abs_of_neg ht0]
    calc -(1 - Real.exp (-t)) = Real.exp (-t) * (1 - Real.exp t) := by
            rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
      _ ≤ Real.exp (-t) * (-t) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ Real.exp 1 * (-t) := mul_le_mul_of_nonneg_right h3 (by linarith)

/-- **Uniform convergence of radially shifted Fourier truncations for `κ ≥ 1`**
(`coro:uni-conv-Fourier`, part (b)): for `f ∈ C^{κ,α}(𝕋)` with `1 ≤ κ` and `A > 0`,
`sup_{|t| ≤ A log N / N} ‖f - ℱ_{L_N}[f](e^{-t} ·)‖_{L^∞(𝕋)} = O(log N / N)`. -/
theorem radialShift_laurentFourierTrunc_isBigO_of_one_le {κ : ℕ} (hκ : 1 ≤ κ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℂ → ℂ} (hf : IsCircleCkHolder κ α f)
    {A : ℝ} (hA : 0 < A) :
    (fun N : ℕ ↦ sSup ((fun t : ℝ ↦ circleSupNorm (fun ζ ↦
      f ζ - laurentFourierTrunc (laurentTruncOrder N) f (Real.exp (-t) * ζ))) ''
      Set.Icc (-(A * Real.log N / N)) (A * Real.log N / N))) =O[atTop]
      (fun N : ℕ ↦ Real.log N / N) := by
  have hβ0 : 0 < α / 2 := half_pos hα0
  have hβα : α / 2 < α := half_lt_self hα0
  have hdeg : ∃ C : ℕ, ∀ᶠ N in atTop,
      IsLaurentPolyOfDegLe (C * laurentTruncOrder N)
        (laurentFourierTrunc (laurentTruncOrder N) f) :=
    ⟨1, Filter.Eventually.of_forall fun N ↦ by
      simpa only [one_mul] using isLaurentPolyOfDegLe_laurentFourierTrunc (laurentTruncOrder N) f⟩
  have happrox : ∀ γ : ℝ, 0 < γ → γ < α →
      (fun N : ℕ ↦ circleSupNorm (fun ζ ↦
        laurentFourierTrunc (laurentTruncOrder N) f ζ - f ζ)) =O[atTop]
        (fun N : ℕ ↦ (N : ℝ) ^ (-((κ : ℝ) + γ))) := fun γ _ hγα ↦ by
    have h := circleSupNorm_sub_laurentFourierTrunc_isBigO hα0 hα1 hf hγα
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans h
    filter_upwards with N
    have hrev : circleSupNorm (fun ζ ↦ laurentFourierTrunc (laurentTruncOrder N) f ζ - f ζ) =
        circleSupNorm (fun ζ ↦ f ζ - laurentFourierTrunc (laurentTruncOrder N) f ζ) := by
      rw [circleSupNorm_def, circleSupNorm_def]; congr 1; ext r; simp only [Set.mem_image]
      exact ⟨fun ⟨ζ, hζ, hr⟩ ↦ ⟨ζ, hζ, by rw [norm_sub_rev] at hr; exact hr⟩,
        fun ⟨ζ, hζ, hr⟩ ↦ ⟨ζ, hζ, by rw [norm_sub_rev]; exact hr⟩⟩
    rw [one_mul, hrev]
  have hmaster := fourierMaster_annulusCkHolder_isBigO hα0 hα1 hf (A := 2 * A) (by positivity)
    hdeg happrox hβ0 hβα
  obtain ⟨M₁, hM₁_ev⟩ := (hmaster.2.2.2.2.1 1 hκ).bound
  obtain ⟨M₀, hM₀_ev⟩ := (circleSupNorm_sub_laurentFourierTrunc_isBigO hα0 hα1 hf hβα).bound
  have hlo := isLittleO_log_rpow_nat_atTop 1 one_pos
  rw [Asymptotics.isLittleO_iff] at hlo
  rw [Asymptotics.isBigO_iff]
  refine ⟨max M₀ 0 + max M₁ 0 * Real.exp 1 * A, ?_⟩
  filter_upwards [hM₁_ev, hM₀_ev, hlo (show (0 : ℝ) < (2 * A)⁻¹ by positivity),
    Filter.eventually_ge_atTop (3 : ℕ)] with N hN1 hN0 hlog_sm hN3
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog_ge1 : (1 : ℝ) ≤ Real.log N := by
    have h1 : Real.exp 1 ≤ (N : ℝ) :=
      (le_trans Real.exp_one_lt_d9.le (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans
        (by exact_mod_cast hN3)
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h1
  simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_pos hlog_pos, abs_of_pos hN_pos] at hlog_sm
  set δ : ℝ := A * Real.log N / N
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]; rw [div_le_one hN_pos]
    calc A * Real.log N ≤ A * ((2 * A)⁻¹ * N) := mul_le_mul_of_nonneg_left hlog_sm hA.le
      _ = N / 2 := by field_simp [hA.ne']
      _ ≤ N := by linarith
  have hN0_bd : circleSupNorm (fun ζ ↦ f ζ - laurentFourierTrunc (laurentTruncOrder N) f ζ) ≤
      max M₀ 0 * (Real.log N / N) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (circleSupNorm_nonneg _), Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hN_pos _)] at hN0
    have hrpow : (N : ℝ) ^ (-((κ : ℝ) + α / 2)) ≤ Real.log N / N := by
      have h1 : (N : ℝ) ^ (-((κ : ℝ) + α / 2)) ≤ (N : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
          (by have : (1 : ℝ) ≤ κ := Nat.one_le_cast.mpr hκ; linarith)
      rw [Real.rpow_neg_one] at h1
      calc (N : ℝ) ^ (-((κ : ℝ) + α / 2)) ≤ (N : ℝ)⁻¹ := h1
        _ = 1 / N := inv_eq_one_div _
        _ ≤ Real.log N / N := div_le_div_of_nonneg_right hlog_ge1 hN_pos.le
    calc circleSupNorm (fun ζ ↦ f ζ - laurentFourierTrunc (laurentTruncOrder N) f ζ)
        ≤ M₀ * (N : ℝ) ^ (-((κ : ℝ) + α / 2)) := hN0
      _ ≤ max M₀ 0 * (N : ℝ) ^ (-((κ : ℝ) + α / 2)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le _)
      _ ≤ max M₀ 0 * (Real.log N / N) := mul_le_mul_of_nonneg_left hrpow (le_max_right _ _)
  have hN1_bd : domainSupNorm (symmAnnulus (2 * A * Real.log N / N))
      (deriv (laurentFourierTrunc (laurentTruncOrder N) f)) ≤ max M₁ 0 := by
    rw [iteratedDeriv_one, Real.norm_eq_abs, abs_of_nonneg (domainSupNorm_nonneg _ _),
      Real.norm_eq_abs, abs_of_pos one_pos, mul_one] at hN1
    exact hN1.trans (le_max_left _ _)
  have hdiff_F : DifferentiableOn ℂ (laurentFourierTrunc (laurentTruncOrder N) f)
      {z : ℂ | z ≠ 0} :=
    differentiableOn_of_isLaurentPolyOfDegLe (isLaurentPolyOfDegLe_laurentFourierTrunc _ _)
  have hbdd_d := bddAbove_symmAnnulus_of_isLaurentPolyOfDegLe
    (isLaurentPolyOfDegLe_deriv (isLaurentPolyOfDegLe_laurentFourierTrunc (laurentTruncOrder N) f))
    (2 * A * Real.log N / N)
  have ht_bd : ∀ t ∈ Set.Icc (-δ) δ,
      circleSupNorm (fun ζ ↦
        f ζ - laurentFourierTrunc (laurentTruncOrder N) f (Real.exp (-t) * ζ)) ≤
      (max M₀ 0 + max M₁ 0 * Real.exp 1 * A) * (Real.log N / N) := by
    intro t ht
    have ht_abs : |t| ≤ δ := abs_le.mpr ht
    have hshift : circleSupNorm (fun ζ ↦
        laurentFourierTrunc (laurentTruncOrder N) f ζ -
          laurentFourierTrunc (laurentTruncOrder N) f (Real.exp (-t) * ζ)) ≤
        max M₁ 0 * Real.exp 1 * A * (Real.log N / N) := by
      refine circleSupNorm_le fun ζ hζ ↦ ?_
      have hζn : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      let φ : ℝ → ℂ := fun u ↦ laurentFourierTrunc (laurentTruncOrder N) f ((u : ℂ) * ζ)
      have h2δ : 2 * A * Real.log N / N = 2 * δ := by dsimp only [δ]; ring
      have hmem : ∀ u ∈ Set.Ioo (Real.exp (-(2 * δ))) (Real.exp (2 * δ)),
          (u : ℂ) * ζ ∈ symmAnnulus (2 * A * Real.log N / N) := fun u hu ↦ by
        have hu_pos : 0 < u := lt_trans (Real.exp_pos _) hu.1
        rw [h2δ, mem_symmAnnulus, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos,
          hζn, mul_one]
        exact hu
      have hφ_hd : ∀ u ∈ Set.Ioo (Real.exp (-(2 * δ))) (Real.exp (2 * δ)),
          HasDerivAt φ (deriv (laurentFourierTrunc (laurentTruncOrder N) f) ((u : ℂ) * ζ) * ζ) u :=
        fun u hu ↦ by
          have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * ζ) ζ u := by
            simpa using Complex.ofRealCLM.hasDerivAt.mul_const ζ
          have h2 := (hdiff_F.differentiableAt
            (isOpen_ne.mem_nhds (ne_zero_of_mem_symmAnnulus (hmem u hu)))).hasDerivAt
          exact h2.comp u h1
      have hφ_diff : ∀ u ∈ Set.Ioo (Real.exp (-(2 * δ))) (Real.exp (2 * δ)),
          DifferentiableAt ℝ φ u := fun u hu ↦ (hφ_hd u hu).differentiableAt
      have hφ_bd : ∀ u ∈ Set.Ioo (Real.exp (-(2 * δ))) (Real.exp (2 * δ)),
          ‖deriv φ u‖ ≤ max M₁ 0 := fun u hu ↦ by
        rw [(hφ_hd u hu).deriv, norm_mul, hζn, mul_one]
        exact (norm_le_domainSupNorm hbdd_d (hmem u hu)).trans hN1_bd
      have h1_mem : (1 : ℝ) ∈ Set.Ioo (Real.exp (-(2 * δ))) (Real.exp (2 * δ)) :=
        ⟨Real.exp_lt_one_iff.mpr (by linarith), Real.one_lt_exp_iff.mpr (by linarith)⟩
      have het_mem : Real.exp (-t) ∈ Set.Ioo (Real.exp (-(2 * δ))) (Real.exp (2 * δ)) :=
        ⟨Real.exp_lt_exp.mpr (by linarith [ht.2]), Real.exp_lt_exp.mpr (by linarith [ht.1])⟩
      have hmv := (convex_Ioo (Real.exp (-(2 * δ))) (Real.exp (2 * δ)))
        |>.norm_image_sub_le_of_norm_deriv_le hφ_diff hφ_bd het_mem h1_mem
      rw [Real.norm_eq_abs] at hmv
      have h1e : ‖φ 1 - φ (Real.exp (-t))‖ =
          ‖laurentFourierTrunc (laurentTruncOrder N) f ζ -
            laurentFourierTrunc (laurentTruncOrder N) f (Real.exp (-t) * ζ)‖ := by simp [φ]
      rw [← h1e]
      calc ‖φ 1 - φ (Real.exp (-t))‖ ≤ max M₁ 0 * |1 - Real.exp (-t)| := hmv
        _ ≤ max M₁ 0 * (Real.exp 1 * |t|) :=
            mul_le_mul_of_nonneg_left (abs_one_sub_exp_neg_le (ht_abs.trans hδ_le1))
              (le_max_right _ _)
        _ ≤ max M₁ 0 * (Real.exp 1 * δ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_abs (Real.exp_pos _).le)
              (le_max_right _ _)
        _ = max M₁ 0 * Real.exp 1 * A * (Real.log N / N) := by dsimp only [δ]; ring
    have hsplit : (fun ζ ↦ f ζ - laurentFourierTrunc (laurentTruncOrder N) f (Real.exp (-t) * ζ)) =
        fun ζ ↦ (f ζ - laurentFourierTrunc (laurentTruncOrder N) f ζ) +
          (laurentFourierTrunc (laurentTruncOrder N) f ζ -
            laurentFourierTrunc (laurentTruncOrder N) f (Real.exp (-t) * ζ)) := by ext ζ; ring
    have hc1 : Continuous (fun θ : ℝ ↦
        f (Complex.exp (Complex.I * θ)) -
          laurentFourierTrunc (laurentTruncOrder N) f (Complex.exp (Complex.I * θ))) :=
      hf.1.continuous.sub (IsLaurentPolyOfDegLe.continuous_exp_I
        (isLaurentPolyOfDegLe_laurentFourierTrunc _ _))
    have hc2 : Continuous (fun θ : ℝ ↦
        laurentFourierTrunc (laurentTruncOrder N) f (Complex.exp (Complex.I * θ)) -
          laurentFourierTrunc (laurentTruncOrder N) f
            (Real.exp (-t) * Complex.exp (Complex.I * θ))) := by
      refine (IsLaurentPolyOfDegLe.continuous_exp_I
        (isLaurentPolyOfDegLe_laurentFourierTrunc _ _)).sub ?_
      have hcomp := isLaurentPolyOfDegLe_comp_mul
        (isLaurentPolyOfDegLe_laurentFourierTrunc (laurentTruncOrder N) f)
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-t)).ne')
      exact (IsLaurentPolyOfDegLe.continuous_exp_I hcomp).congr fun θ ↦ by ring_nf
    rw [hsplit]
    exact (circleSupNorm_add_le_of_continuous hc1 hc2).trans
      ((add_le_add hN0_bd hshift).trans_eq (by ring))
  have hsSup_nonneg : 0 ≤ sSup ((fun t : ℝ ↦ circleSupNorm (fun ζ ↦
      f ζ - laurentFourierTrunc (laurentTruncOrder N) f (Real.exp (-t) * ζ))) ''
      Set.Icc (-δ) δ) :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ circleSupNorm_nonneg _
  have hne : ((fun t : ℝ ↦ circleSupNorm (fun ζ ↦
      f ζ - laurentFourierTrunc (laurentTruncOrder N) f (Real.exp (-t) * ζ))) ''
      Set.Icc (-δ) δ).Nonempty := ⟨_, 0, ⟨by linarith, hδ_pos.le⟩, rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hsSup_nonneg, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact csSup_le hne fun _ ⟨t, ht, hr⟩ ↦ hr ▸ ht_bd t ht

/-- **Uniform convergence of radially shifted Fourier truncations for `κ = 0`**
(`coro:uni-conv-Fourier`, part (b)): for `f ∈ C^{0,α}(𝕋)`, `A > 0`, and every `β ∈ (0, α)`,
`sup_{|t| ≤ A log N / N} ‖f - ℱ_{L_N}[f](e^{-t} ·)‖_{L^∞(𝕋)} = O(N^{-β})`. -/
theorem radialShift_laurentFourierTrunc_isBigO_zero {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℂ → ℂ} (hf : IsCircleCkHolder 0 α f)
    {A : ℝ} (hA : 0 < A) {β : ℝ} (hβ0 : 0 < β) (hβα : β < α) :
    (fun N : ℕ ↦ sSup ((fun t : ℝ ↦ circleSupNorm (fun ζ ↦
      f ζ - laurentFourierTrunc (laurentTruncOrder N) f (Real.exp (-t) * ζ))) ''
      Set.Icc (-(A * Real.log N / N)) (A * Real.log N / N))) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (-β)) := by
  set γ : ℝ := (β + α) / 2
  have hβγ : β < γ := by dsimp only [γ]; linarith
  have hγα : γ < α := by dsimp only [γ]; linarith
  have hγ0 : 0 < γ := lt_trans hβ0 hβγ
  have hdeg : ∃ C : ℕ, ∀ᶠ N in atTop,
      IsLaurentPolyOfDegLe (C * laurentTruncOrder N)
        (laurentFourierTrunc (laurentTruncOrder N) f) :=
    ⟨1, Filter.Eventually.of_forall fun N ↦ by
      simpa only [one_mul] using isLaurentPolyOfDegLe_laurentFourierTrunc (laurentTruncOrder N) f⟩
  have happrox : ∀ γ' : ℝ, 0 < γ' → γ' < α →
      (fun N : ℕ ↦ circleSupNorm (fun ζ ↦
        laurentFourierTrunc (laurentTruncOrder N) f ζ - f ζ)) =O[atTop]
        (fun N : ℕ ↦ (N : ℝ) ^ (-((0 : ℕ) + γ' : ℝ))) := fun γ' _ hγ'α ↦ by
    have h := circleSupNorm_sub_laurentFourierTrunc_isBigO hα0 hα1 hf hγ'α
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans h
    filter_upwards with N
    have hrev : circleSupNorm (fun ζ ↦ laurentFourierTrunc (laurentTruncOrder N) f ζ - f ζ) =
        circleSupNorm (fun ζ ↦ f ζ - laurentFourierTrunc (laurentTruncOrder N) f ζ) := by
      rw [circleSupNorm_def, circleSupNorm_def]; congr 1; ext r; simp only [Set.mem_image]
      exact ⟨fun ⟨ζ, hζ, hr⟩ ↦ ⟨ζ, hζ, by rw [norm_sub_rev] at hr; exact hr⟩,
        fun ⟨ζ, hζ, hr⟩ ↦ ⟨ζ, hζ, by rw [norm_sub_rev]; exact hr⟩⟩
    rw [one_mul, hrev]
  have hmaster := fourierMaster_annulusCkHolder_isBigO hα0 hα1 hf (A := 2 * A) (by positivity)
    hdeg happrox hγ0 hγα
  obtain ⟨M₁, hM₁_ev⟩ := hmaster.2.2.2.2.2.bound
  obtain ⟨M₀, hM₀_ev⟩ := (circleSupNorm_sub_laurentFourierTrunc_isBigO hα0 hα1 hf hβα).bound
  have hlo1 := isLittleO_log_rpow_nat_atTop 1 one_pos
  have hlo2 := isLittleO_log_rpow_nat_atTop γ (sub_pos.mpr hβγ)
  rw [Asymptotics.isLittleO_iff] at hlo1 hlo2
  rw [Asymptotics.isBigO_iff]
  refine ⟨max M₀ 0 + max M₁ 0 * (Real.exp 1 * A) ^ γ, ?_⟩
  filter_upwards [hM₁_ev, hM₀_ev, hmaster.2.2.2.1, hlo1 (show (0 : ℝ) < (2 * A)⁻¹ by positivity),
    hlo2 (show (0 : ℝ) < 1 by norm_num), Filter.eventually_ge_atTop (3 : ℕ)]
    with N hN1 hN0 hdomN hlog_sm hlog_γ hN3
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_pos hlog_pos, abs_of_pos hN_pos] at hlog_sm
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog_pos _),
    abs_of_pos (Real.rpow_pos_of_pos hN_pos _), one_mul] at hlog_γ
  set δ : ℝ := A * Real.log N / N
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]; rw [div_le_one hN_pos]
    calc A * Real.log N ≤ A * ((2 * A)⁻¹ * N) := mul_le_mul_of_nonneg_left hlog_sm hA.le
      _ = N / 2 := by field_simp [hA.ne']
      _ ≤ N := by linarith
  have hN0_bd : circleSupNorm (fun ζ ↦ f ζ - laurentFourierTrunc (laurentTruncOrder N) f ζ) ≤
      max M₀ 0 * (N : ℝ) ^ (-β) := by
    simp only [Nat.cast_zero, zero_add, Real.norm_eq_abs,
      abs_of_nonneg (circleSupNorm_nonneg _), abs_of_pos (Real.rpow_pos_of_pos hN_pos _)] at hN0
    exact hN0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le _))
  have hN1_bd : domainHolderSeminorm γ (symmAnnulus (2 * A * Real.log N / N))
      (laurentFourierTrunc (laurentTruncOrder N) f) ≤ max M₁ 0 := by
    rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (domainHolderSeminorm_nonneg _ _ _),
      Real.norm_eq_abs, abs_of_pos one_pos, mul_one] at hN1
    exact hN1.trans (le_max_left _ _)
  have hdom_hol := hdomN.2.2 0 0 rfl
  simp only [iteratedWirtinger_zero_zero] at hdom_hol
  have hlogN_div_rpow : (Real.log N / N) ^ γ ≤ (N : ℝ) ^ (-β) := by
    rw [Real.div_rpow hlog_pos.le hN_pos.le, div_eq_mul_inv, ← Real.rpow_neg hN_pos.le]
    calc Real.log N ^ γ * (N : ℝ) ^ (-γ)
        ≤ (N : ℝ) ^ (γ - β) * (N : ℝ) ^ (-γ) :=
          mul_le_mul_of_nonneg_right hlog_γ (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (-β) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
  have ht_bd : ∀ t ∈ Set.Icc (-δ) δ,
      circleSupNorm (fun ζ ↦
        f ζ - laurentFourierTrunc (laurentTruncOrder N) f (Real.exp (-t) * ζ)) ≤
      (max M₀ 0 + max M₁ 0 * (Real.exp 1 * A) ^ γ) * (N : ℝ) ^ (-β) := by
    intro t ht
    have ht_abs : |t| ≤ δ := abs_le.mpr ht
    have hshift : circleSupNorm (fun ζ ↦
        laurentFourierTrunc (laurentTruncOrder N) f ζ -
          laurentFourierTrunc (laurentTruncOrder N) f (Real.exp (-t) * ζ)) ≤
        max M₁ 0 * (Real.exp 1 * A) ^ γ * (N : ℝ) ^ (-β) := by
      refine circleSupNorm_le fun ζ hζ ↦ ?_
      have hζn : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have h2δ : 2 * A * Real.log N / N = 2 * δ := by dsimp only [δ]; ring
      have hζ_mem : ζ ∈ symmAnnulus (2 * A * Real.log N / N) := by
        rw [h2δ, mem_symmAnnulus, hζn]
        exact ⟨Real.exp_lt_one_iff.mpr (by linarith), Real.one_lt_exp_iff.mpr (by linarith)⟩
      have het_mem : ((Real.exp (-t) : ℂ) * ζ) ∈ symmAnnulus (2 * A * Real.log N / N) := by
        rw [h2δ, mem_symmAnnulus, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), hζn, mul_one]
        exact ⟨Real.exp_lt_exp.mpr (by linarith [ht.2]), Real.exp_lt_exp.mpr (by linarith [ht.1])⟩
      have hdist : ‖ζ - (Real.exp (-t) : ℂ) * ζ‖ = |1 - Real.exp (-t)| := by
        rw [show ζ - (Real.exp (-t) : ℂ) * ζ = ((1 - Real.exp (-t) : ℝ) : ℂ) * ζ by
          push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, hζn, mul_one]
      have h1 := norm_sub_le_domainHolderSeminorm hdom_hol hζ_mem het_mem
      rw [hdist] at h1
      calc ‖laurentFourierTrunc (laurentTruncOrder N) f ζ -
              laurentFourierTrunc (laurentTruncOrder N) f (Real.exp (-t) * ζ)‖
          ≤ max M₁ 0 * |1 - Real.exp (-t)| ^ γ :=
            h1.trans (mul_le_mul_of_nonneg_right hN1_bd (Real.rpow_nonneg (abs_nonneg _) _))
        _ ≤ max M₁ 0 * (Real.exp 1 * A * (Real.log N / N)) ^ γ := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ?_ hγ0.le)
              (le_max_right _ _)
            calc |1 - Real.exp (-t)| ≤ Real.exp 1 * |t| :=
                  abs_one_sub_exp_neg_le (ht_abs.trans hδ_le1)
              _ ≤ Real.exp 1 * δ := mul_le_mul_of_nonneg_left ht_abs (Real.exp_pos _).le
              _ = Real.exp 1 * A * (Real.log N / N) := by dsimp only [δ]; ring
        _ = max M₁ 0 * (Real.exp 1 * A) ^ γ * (Real.log N / N) ^ γ := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; ring
        _ ≤ max M₁ 0 * (Real.exp 1 * A) ^ γ * (N : ℝ) ^ (-β) :=
            mul_le_mul_of_nonneg_left hlogN_div_rpow (by positivity)
    have hsplit : (fun ζ ↦ f ζ - laurentFourierTrunc (laurentTruncOrder N) f (Real.exp (-t) * ζ)) =
        fun ζ ↦ (f ζ - laurentFourierTrunc (laurentTruncOrder N) f ζ) +
          (laurentFourierTrunc (laurentTruncOrder N) f ζ -
            laurentFourierTrunc (laurentTruncOrder N) f (Real.exp (-t) * ζ)) := by ext ζ; ring
    have hc1 : Continuous (fun θ : ℝ ↦
        f (Complex.exp (Complex.I * θ)) -
          laurentFourierTrunc (laurentTruncOrder N) f (Complex.exp (Complex.I * θ))) :=
      hf.1.continuous.sub (IsLaurentPolyOfDegLe.continuous_exp_I
        (isLaurentPolyOfDegLe_laurentFourierTrunc _ _))
    have hc2 : Continuous (fun θ : ℝ ↦
        laurentFourierTrunc (laurentTruncOrder N) f (Complex.exp (Complex.I * θ)) -
          laurentFourierTrunc (laurentTruncOrder N) f
            (Real.exp (-t) * Complex.exp (Complex.I * θ))) := by
      refine (IsLaurentPolyOfDegLe.continuous_exp_I
        (isLaurentPolyOfDegLe_laurentFourierTrunc _ _)).sub ?_
      have hcomp := isLaurentPolyOfDegLe_comp_mul
        (isLaurentPolyOfDegLe_laurentFourierTrunc (laurentTruncOrder N) f)
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-t)).ne')
      exact (IsLaurentPolyOfDegLe.continuous_exp_I hcomp).congr fun θ ↦ by ring_nf
    rw [hsplit]
    exact (circleSupNorm_add_le_of_continuous hc1 hc2).trans
      ((add_le_add hN0_bd hshift).trans_eq (by ring))
  have hsSup_nonneg : 0 ≤ sSup ((fun t : ℝ ↦ circleSupNorm (fun ζ ↦
      f ζ - laurentFourierTrunc (laurentTruncOrder N) f (Real.exp (-t) * ζ))) ''
      Set.Icc (-δ) δ) :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ circleSupNorm_nonneg _
  have hne : ((fun t : ℝ ↦ circleSupNorm (fun ζ ↦
      f ζ - laurentFourierTrunc (laurentTruncOrder N) f (Real.exp (-t) * ζ))) ''
      Set.Icc (-δ) δ).Nonempty := ⟨_, 0, ⟨by linarith, hδ_pos.le⟩, rfl⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hsSup_nonneg, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hN_pos _)]
  exact csSup_le hne fun _ ⟨t, ht, hr⟩ ↦ hr ▸ ht_bd t ht

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

/-- **Exact sharpness of `domainSupNorm_symmAnnulus_le_exp_mul_circleSupNorm`**: for any `M : ℕ`
and `δ > 0`, `domainSupNorm (symmAnnulus δ) (fun z ↦ z ^ M) = Real.exp (δ * M)` while
`circleSupNorm (fun z ↦ z ^ M) = 1`. -/
theorem domainSupNorm_symmAnnulus_pow_eq_exp (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    domainSupNorm (symmAnnulus δ) (fun z : ℂ ↦ z ^ M) = Real.exp (δ * M) := by
  have hdeg : IsLaurentPolyOfDegLe M (fun z : ℂ ↦ z ^ M) := by
    refine ⟨fun k ↦ if k = (M : ℤ) then 1 else 0, fun z _ ↦ ?_⟩
    rw [Finset.sum_eq_single (M : ℤ)]
    · simp
    · intro k _ hne; simp [hne]
    · intro hnot; exfalso; exact hnot (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hcirc : circleSupNorm (fun z : ℂ ↦ z ^ M) = 1 := by
    refine le_antisymm (circleSupNorm_le fun ζ hζ ↦ ?_) ?_
    · rw [norm_pow, show ‖ζ‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using hζ, one_pow]
    · have h1 : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
      have hbd : BddAbove ((fun ζ : ℂ ↦ ‖ζ ^ M‖) '' Metric.sphere (0 : ℂ) 1) :=
        ⟨1, fun _ ⟨ζ, hζ, hr⟩ ↦ by
          rw [← hr]; dsimp only
          rw [norm_pow, show ‖ζ‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using hζ,
            one_pow]⟩
      simpa using norm_le_circleSupNorm hbd h1
  refine le_antisymm ((domainSupNorm_symmAnnulus_le_exp_mul_circleSupNorm hdeg δ).trans_eq
    (by rw [hcirc, mul_one])) ?_
  have hbdd : BddAbove ((fun z : ℂ ↦ ‖z ^ M‖) '' symmAnnulus δ) :=
    ⟨Real.exp (δ * M), fun _ ⟨z, hz, hr⟩ ↦ by
      rw [← hr]; dsimp only; rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg z) (mem_symmAnnulus.mp hz).2.le M).trans_eq
        (by rw [← Real.exp_nat_mul]; ring_nf)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have htend : Tendsto (fun t : ℝ ↦ Real.exp (t * M)) (𝓝[<] δ) (𝓝 (Real.exp (δ * M))) :=
    ((continuous_id.mul continuous_const).rexp.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[<] δ,
      (Real.exp (δ * M) - ε < Real.exp (t * M) ∧ -δ < t) ∧ t < δ :=
    ((htend.eventually (Ioi_mem_nhds (by linarith : Real.exp (δ * M) - ε < Real.exp (δ * M)))).and
      (nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : -δ < δ)))).and self_mem_nhdsWithin
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := hev.exists
  have hmem : (Real.exp t : ℂ) ∈ symmAnnulus δ := by
    rw [mem_symmAnnulus, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
    exact ⟨Real.exp_lt_exp.mpr ht2, Real.exp_lt_exp.mpr ht3⟩
  have hle : Real.exp (t * M) ≤ domainSupNorm (symmAnnulus δ) (fun z : ℂ ↦ z ^ M) := by
    have := norm_le_domainSupNorm hbdd hmem
    rwa [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t),
      ← Real.exp_nat_mul, mul_comm (M : ℝ) t] at this
  linarith

/-- Positive witness: `z ↦ z ^ k` (`k : ℤ`) lies in `IsDomainCkHolder κ β (symmAnnulus δ)` for
every `κ : ℕ`, `β ∈ (0, 1)`, and `δ ∈ (0, 1)`. -/
theorem isDomainCkHolder_zpow (κ : ℕ) {β δ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℤ) :
    IsDomainCkHolder κ β (symmAnnulus δ) (fun z : ℂ ↦ z ^ k) := by
  have hdeg : IsLaurentPolyOfDegLe k.natAbs (fun z : ℂ ↦ z ^ k) := by
    refine ⟨fun j ↦ if j = k then 1 else 0, fun z _ ↦ ?_⟩
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne; simp [hne]
    · intro hnot; exfalso; exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  exact ((exists_domainCkHolderNorm_symmAnnulus_le_exp_mul κ hβ0 hβ1).choose_spec.2
    k.natAbs (fun z : ℂ ↦ z ^ k) hdeg hδ0 hδ1).1

/-- Positive witness: `z ↦ z ^ k` (`k : ℤ`) lies in `IsAnnulusCkHolder κ β (symmAnnulus δ)` for
every `κ : ℕ`, `β ∈ (0, 1)`, and `δ ∈ (0, 1)`. -/
theorem isAnnulusCkHolder_zpow (κ : ℕ) {β δ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℤ) :
    IsAnnulusCkHolder κ β (symmAnnulus δ) (fun z : ℂ ↦ z ^ k) := by
  rw [symmAnnulus_def, isAnnulusCkHolder_iff_isDomainCkHolder κ (Real.exp_pos (-δ)) hβ0.le hβ1.le]
  exact isDomainCkHolder_zpow κ hβ0 hβ1 hδ0 hδ1 k

/-- Negative witness: the indicator of `{1}` is not in `IsDomainCkHolder κ β (symmAnnulus δ)`
for any `κ : ℕ`, `β : ℝ`, and `δ > 0`. -/
theorem not_isDomainCkHolder_indicator_one (κ : ℕ) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ¬ IsDomainCkHolder κ β (symmAnnulus δ) (fun z : ℂ ↦ if z = 1 then (1 : ℂ) else 0) := by
  intro hf
  have h1_mem : (1 : ℂ) ∈ symmAnnulus δ := by
    rw [mem_symmAnnulus, norm_one]
    exact ⟨Real.exp_lt_one_iff.mpr (by linarith), Real.one_lt_exp_iff.mpr hδ⟩
  have hcont : ContinuousAt (fun z : ℂ ↦ if z = 1 then (1 : ℂ) else 0) 1 :=
    hf.1.continuousOn.continuousAt ((isOpen_symmAnnulus δ).mem_nhds h1_mem)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  set z : ℂ := 1 + ((r / 2 : ℝ) : ℂ)
  have hz_ne : z ≠ 1 := by
    dsimp only [z]; intro h
    have : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination h
    exact (by linarith : (r / 2 : ℝ) ≠ 0) (Complex.ofReal_eq_zero.mp this)
  have hdist : dist z 1 < r := by
    rw [dist_eq_norm]; dsimp only [z]
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hlt := hr hdist
  simp [hz_ne] at hlt
  linarith

/-- Negative witness: the indicator of `{1}` is not in `IsAnnulusCkHolder κ β (symmAnnulus δ)`
for any `κ : ℕ`, `β : ℝ`, and `δ > 0`. -/
theorem not_isAnnulusCkHolder_indicator_one (κ : ℕ) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ¬ IsAnnulusCkHolder κ β (symmAnnulus δ) (fun z : ℂ ↦ if z = 1 then (1 : ℂ) else 0) := by
  intro hf
  have h1_mem : (1 : ℂ) ∈ symmAnnulus δ := by
    rw [mem_symmAnnulus, norm_one]
    exact ⟨Real.exp_lt_one_iff.mpr (by linarith), Real.one_lt_exp_iff.mpr hδ⟩
  have hcont : ContinuousAt (fun z : ℂ ↦ if z = 1 then (1 : ℂ) else 0) 1 :=
    hf.1.continuousOn.continuousAt ((isOpen_symmAnnulus δ).mem_nhds h1_mem)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  set z : ℂ := 1 + ((r / 2 : ℝ) : ℂ)
  have hz_ne : z ≠ 1 := by
    dsimp only [z]; intro h
    have : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination h
    exact (by linarith : (r / 2 : ℝ) ≠ 0) (Complex.ofReal_eq_zero.mp this)
  have hdist : dist z 1 < r := by
    rw [dist_eq_norm]; dsimp only [z]
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hlt := hr hdist
  simp [hz_ne] at hlt
  linarith

end Complex
