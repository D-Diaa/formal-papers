module

public import PaperLib.Dynamics.NilfactorGowers.IonescuWainger
public import PaperLib.Dynamics.NilfactorGowers.PrimeGaussSplit
public import PaperLib.Dynamics.NilfactorGowers.ArcParams
public import PaperLib.Dynamics.NilfactorGowers.PeriodicShellModel
public import PaperLib.Dynamics.NilfactorGowers.ShortStepBounds

/-!
# Exponentially Decaying $\ell^p$ Bounds for Ionescu–Wainger Shell Gauss Multipliers

This module establishes the unified $\ell^p(\mathbb{Z}^d)$ ($1 < p < \infty$) operator norm bound
with exponential decay $C \cdot 2^{-c_p s}$ in the shell index $s$ for `shellGaussMult d isPrime ρ
s r` for **both** `isPrime = false` (polynomial averages) and `isPrime = true` (prime-polynomial
averages), uniformly over **all** radii $0 < r \le \frac{1}{4} e^{-C_{\exp} (2^s)^\rho}$ (with no
lower bound on $r$, covering both the intermediate shell radius $2 r_s$ and the periodic-model
radius $r_G(s) = \min(r_s, 1/(8 Q_s))$ in a single theorem).

## Main Results
1. `exists_iwPrimeSystem_blockMod_le_exp`: subexponential bound `blockMod S ≤ exp (C * N^ρ)` for
   arbitrary cardinality cap `S.card ≤ L`.
2. `exists_eLpNorm_shellGaussMult_le`: for $d \ge 1$, $1 < p < \infty$, $\rho > 0$, and
   `isPrime : Bool`,
   $$\|\mathrm{discMult}(\mathrm{shellGaussMult}_{d, \mathrm{isPrime}, \rho, s, r})\, f\|_{\ell^p}
     \le C \cdot 2^{-c_p s} \|f\|_{\ell^p}$$
   whenever $0 < r \le \frac{1}{4} e^{-C_{\exp} (2^s)^\rho}$.
-/

open scoped ENNReal NNReal BigOperators
open MeasureTheory
open MeasureTheory.GaussSampling MeasureTheory.AnisoBump
open MeasureTheory.IonescuWainger MeasureTheory.PolyArcBridge MeasureTheory.PrimeGaussSplit
open MeasureTheory.DiscDensity MeasureTheory.ArcParams MeasureTheory.ShortStepBounds
open MeasureTheory.PeriodicShellModel

namespace MeasureTheory.ShellGaussBound

public section

/-! ### 1. General Cardinality Subexponential Modulus Bound & Basic Helpers -/

/-- Subexponential modulus bound for arbitrary cardinality cap `S.card ≤ L` in
`iwPrimeSystem N ρ`. -/
theorem exists_iwPrimeSystem_blockMod_le_exp {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) :
    ∃ C_mod : ℝ, 0 < C_mod ∧
      ∀ (N : ℕ), 1 ≤ N →
        ∀ S ⊆ largePrimes N ρ, S.card ≤ L →
          ((iwPrimeSystem N ρ).blockMod S : ℝ) ≤ Real.exp (C_mod * (N : ℝ) ^ ρ) := by
  obtain ⟨C₀, hC₀, hbd₀⟩ := exists_iwSet_denom_bound hρ
  refine ⟨(C₀ : ℝ) + (L : ℝ) / ρ, by positivity, fun N hN S hSP hScard ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ₀ : ((iwPrimeSystem N ρ).Q₀ : ℝ) ≤ Real.exp ((C₀ : ℝ) * (N : ℝ) ^ ρ) := by
    have h0 := hbd₀ N hN ∅ (Finset.empty_subset _) (Nat.zero_le _)
    have heq : (iwPrimeSystem N ρ).blockMod ∅ = (iwPrimeSystem N ρ).Q₀ := by
      change (iwPrimeSystem N ρ).Q₀ * ∏ _p ∈ (∅ : Finset ℕ), (iwPrimeSystem N ρ).q _ = _
      simp
    rwa [heq] at h0
  have hterm : ∀ p ∈ S, (iwPrimeSystem N ρ).q p ≤ N := fun p hp ↦ by
    have hpL := hSP hp
    have hp_leN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpL).1).2
    change p ^ max 1 (Nat.log p N) ≤ N
    rcases le_total 1 (Nat.log p N) with h1 | h1
    · rw [max_eq_right h1]; exact Nat.pow_log_le_self p (by omega)
    · rw [max_eq_left h1, pow_one]; exact hp_leN
  have hprod_nat : ∏ p ∈ S, (iwPrimeSystem N ρ).q p ≤ N ^ L :=
    ((Finset.prod_le_prod fun p hp ↦ hterm p hp).trans
      (by rw [Finset.prod_const])).trans (Nat.pow_le_pow_right hN hScard)
  have hprod_real : ((∏ p ∈ S, (iwPrimeSystem N ρ).q p : ℕ) : ℝ) ≤
      Real.exp (((L : ℝ) / ρ) * (N : ℝ) ^ ρ) := by
    have hcast : ((∏ p ∈ S, (iwPrimeSystem N ρ).q p : ℕ) : ℝ) ≤ (N : ℝ) ^ L := by
      exact_mod_cast hprod_nat
    have hlog : Real.log (N : ℝ) ≤ (N : ℝ) ^ ρ / ρ := by
      have h1 : Real.log ((N : ℝ) ^ ρ) ≤ (N : ℝ) ^ ρ - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos ρ)
      rw [Real.log_rpow hNpos] at h1
      rw [le_div_iff₀ hρ]; linarith
    calc ((∏ p ∈ S, (iwPrimeSystem N ρ).q p : ℕ) : ℝ)
        ≤ (N : ℝ) ^ L := hcast
      _ = Real.exp ((L : ℝ) * Real.log (N : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hNpos, mul_comm]
      _ ≤ Real.exp (((L : ℝ) / ρ) * (N : ℝ) ^ ρ) := by
          refine Real.exp_le_exp.mpr ?_
          calc (L : ℝ) * Real.log (N : ℝ)
              ≤ (L : ℝ) * ((N : ℝ) ^ ρ / ρ) :=
                mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
            _ = ((L : ℝ) / ρ) * (N : ℝ) ^ ρ := by ring
  change (((iwPrimeSystem N ρ).Q₀ * ∏ p ∈ S, (iwPrimeSystem N ρ).q p : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul]
  calc ((iwPrimeSystem N ρ).Q₀ : ℝ) * ((∏ p ∈ S, (iwPrimeSystem N ρ).q p : ℕ) : ℝ)
      ≤ Real.exp ((C₀ : ℝ) * (N : ℝ) ^ ρ) * Real.exp (((L : ℝ) / ρ) * (N : ℝ) ^ ρ) :=
        mul_le_mul hQ₀ hprod_real (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (((C₀ : ℝ) + (L : ℝ) / ρ) * (N : ℝ) ^ ρ) := by
        rw [← Real.exp_add]; congr 1; ring

private lemma periodize_smoothBump_unitCube_props {d : ℕ} {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (θ : Fin d → ℚ) :
    AEStronglyMeasurable (fun ξ ↦ periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)))
        (volume.restrict (unitCube d)) ∧
      ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
        ‖periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))‖ ≤ B := by
  have h1 := multiFreqMult_unitCube_props ({θ} : Finset (Fin d → ℚ)) (R := 2 * r) (B := 1)
    (continuous_smoothBump d r).aestronglyMeasurable (norm_smoothBump_le_one d r)
    (fun ξ h ↦ smoothBump_eq_zero hr h)
  have heq : multiFreqMult ({θ} : Finset (Fin d → ℚ)) (smoothBump d r) =
      fun ξ ↦ periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)) := by
    ext ξ; change ∑ θ' ∈ ({θ} : Finset (Fin d → ℚ)),
      periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ' i : ℝ)) = _
    simp
  have _ := hr4
  rw [heq] at h1
  obtain ⟨hmeas, C, hC⟩ := h1
  exact ⟨hmeas, C, (ae_restrict_iff' (measurableSet_unitCube d)).mpr (ae_of_all _ hC)⟩

private lemma weighted_smoothBump_unitCube_props {d : ℕ} (Θ : Finset (Fin d → ℚ))
    (c : (Fin d → ℚ) → ℂ) {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) :
    AEStronglyMeasurable
        (fun ξ ↦ ∑ θ ∈ Θ, c θ * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)))
        (volume.restrict (unitCube d)) ∧
      ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
        ‖∑ θ ∈ Θ, c θ * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))‖ ≤ B := by
  have hterm : ∀ θ ∈ Θ,
      AEStronglyMeasurable
          (fun ξ ↦ c θ * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)))
          (volume.restrict (unitCube d)) ∧
        ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
          ‖c θ * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))‖ ≤ B := fun θ _ ↦ by
    obtain ⟨hm, B, hB⟩ := periodize_smoothBump_unitCube_props hr hr4 θ
    refine ⟨hm.const_mul _, ‖c θ‖ * B, ?_⟩
    filter_upwards [hB] with ξ hξ
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hξ (norm_nonneg _)
  choose hB_val hB_ae using fun θ : Θ ↦ (hterm θ.1 θ.2).2
  refine ⟨Finset.aestronglyMeasurable_fun_sum Θ fun θ hθ ↦ (hterm θ hθ).1,
    ∑ θ ∈ Θ.attach, hB_val θ, ?_⟩
  have hall : ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
      ∀ θ ∈ Θ.attach, ‖c θ.1 * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ.1 i : ℝ))‖ ≤
        hB_val θ := (ae_ball_iff (Finset.countable_toSet _)).mpr fun θ _ ↦ hB_ae θ
  filter_upwards [hall] with ξ hξ
  calc ‖∑ θ ∈ Θ, c θ * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))‖
      = ‖∑ θ ∈ Θ.attach, c θ.1 * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ.1 i : ℝ))‖ := by
        rw [Finset.sum_attach Θ (fun θ ↦ c θ *
          periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)))]
    _ ≤ ∑ θ ∈ Θ.attach, ‖c θ.1 * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ.1 i : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ θ ∈ Θ.attach, hB_val θ := Finset.sum_le_sum fun θ hθ ↦ hξ θ hθ

private lemma eLpNorm_discMult_weighted_roughAvg_le {d : ℕ} {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hqt : q ≠ ⊤) {Q₀ m K : ℕ} (hQ₀ : 1 ≤ Q₀) (hK : 1 ≤ K) {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (Θ : Finset (Fin d → ℚ)) (c : (Fin d → ℚ) → ℂ) {M_iw C_err δ : ℝ}
    (hM_iw_nn : 0 ≤ M_iw) (hC_err_nn : 0 ≤ C_err) (hδ_nn : 0 ≤ δ)
    (hErr : ∀ θ ∈ Θ, ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
      eLpNorm (discMult (fun ξ ↦ (roughAvgMult d Q₀ m K ξ - c θ) *
          periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f) q Measure.count ≤
        ENNReal.ofReal (C_err * (δ + r * (d : ℝ) * ((m * K * Q₀ : ℕ) : ℝ) ^ d)) *
          eLpNorm f q Measure.count)
    (hIw : ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
      eLpNorm (discMult (multiFreqMult Θ (smoothBump d r)) f) q Measure.count ≤
        ENNReal.ofReal M_iw * eLpNorm f q Measure.count)
    {f : (Fin d → ℤ) → ℂ} (hf : f.support.Finite) :
    eLpNorm (discMult (fun ξ ↦ ∑ θ ∈ Θ, c θ *
        periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f) q Measure.count ≤
      ENNReal.ofReal (M_iw + (Θ.card : ℝ) * C_err *
          (δ + r * (d : ℝ) * ((m * K * Q₀ : ℕ) : ℝ) ^ d)) *
        eLpNorm f q Measure.count := by
  let ψ : (Fin d → ℚ) → (Fin d → ℝ) → ℂ := fun θ ξ ↦
    periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))
  let mMain : (Fin d → ℝ) → ℂ := fun ξ ↦
    roughAvgMult d Q₀ m K ξ * multiFreqMult Θ (smoothBump d r) ξ
  let mErr : (Fin d → ℚ) → (Fin d → ℝ) → ℂ := fun θ ξ ↦
    (roughAvgMult d Q₀ m K ξ - c θ) * ψ θ ξ
  have hf_summ : Summable fun k : Fin d → ℤ ↦ ‖f k‖ :=
    summable_of_ne_finset_zero (s := hf.toFinset) fun k hk ↦ by
      rw [Function.notMem_support.mp (mt hf.mem_toFinset.mpr hk), norm_zero]
  have hmf_props := multiFreqMult_unitCube_props Θ (R := 2 * r) (B := 1)
    (continuous_smoothBump d r).aestronglyMeasurable (norm_smoothBump_le_one d r)
    (fun ξ h ↦ smoothBump_eq_zero hr h)
  have hmf_ae_bdd : ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
      ‖multiFreqMult Θ (smoothBump d r) ξ‖ ≤ B := by
    obtain ⟨C, hC⟩ := hmf_props.2
    exact ⟨C, (ae_restrict_iff' (measurableSet_unitCube d)).mpr (ae_of_all _ hC)⟩
  have hMain_props : AEStronglyMeasurable mMain (volume.restrict (unitCube d)) ∧
      ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖mMain ξ‖ ≤ B := by
    obtain ⟨B, hB⟩ := hmf_ae_bdd
    refine ⟨(continuous_roughAvgMult d Q₀ m K).aestronglyMeasurable.mul hmf_props.1, B, ?_⟩
    filter_upwards [hB] with ξ hξ
    dsimp only [mMain]
    rw [norm_mul]
    calc ‖roughAvgMult d Q₀ m K ξ‖ * ‖multiFreqMult Θ (smoothBump d r) ξ‖
        ≤ 1 * B := mul_le_mul (norm_roughAvgMult_le_one d Q₀ m K hQ₀ hK ξ) hξ
          (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have hErr_props : ∀ θ ∈ Θ, AEStronglyMeasurable (mErr θ) (volume.restrict (unitCube d)) ∧
      ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖mErr θ ξ‖ ≤ B := fun θ _ ↦ by
    obtain ⟨hψm, B, hB⟩ := periodize_smoothBump_unitCube_props hr hr4 θ
    refine ⟨((continuous_roughAvgMult d Q₀ m K).sub continuous_const).aestronglyMeasurable.mul hψm,
      (1 + ‖c θ‖) * B, ?_⟩
    filter_upwards [hB] with ξ hξ
    dsimp only [mErr, ψ]
    rw [norm_mul]
    have hdiff : ‖roughAvgMult d Q₀ m K ξ - c θ‖ ≤ 1 + ‖c θ‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_roughAvgMult_le_one d Q₀ m K hQ₀ hK ξ) le_rfl)
    exact mul_le_mul hdiff hξ (norm_nonneg _) (by positivity)
  have hErrSum_props :
      AEStronglyMeasurable (fun ξ ↦ ∑ θ ∈ Θ, mErr θ ξ) (volume.restrict (unitCube d)) ∧
        ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖∑ θ ∈ Θ, mErr θ ξ‖ ≤ B := by
    choose hBv hBae using fun θ : Θ ↦ (hErr_props θ.1 θ.2).2
    refine ⟨Finset.aestronglyMeasurable_fun_sum Θ fun θ hθ ↦ (hErr_props θ hθ).1,
      ∑ θ ∈ Θ.attach, hBv θ, ?_⟩
    have hall : ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ∀ θ ∈ Θ.attach, ‖mErr θ.1 ξ‖ ≤ hBv θ :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun θ _ ↦ hBae θ
    filter_upwards [hall] with ξ hξ
    rw [← Finset.sum_attach Θ (fun θ ↦ mErr θ ξ)]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun θ hθ ↦ hξ θ hθ)
  have hsym_eq : (fun ξ ↦ ∑ θ ∈ Θ, c θ * ψ θ ξ) = fun ξ ↦ mMain ξ - ∑ θ ∈ Θ, mErr θ ξ := by
    ext ξ
    dsimp only [mMain, mErr, ψ]
    change ∑ θ ∈ Θ, c θ * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)) =
      roughAvgMult d Q₀ m K ξ *
        (∑ θ ∈ Θ, periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) -
      ∑ θ ∈ Θ, (roughAvgMult d Q₀ m K ξ - c θ) *
        periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun θ _ ↦ by ring
  have hop_eq : discMult (fun ξ ↦ ∑ θ ∈ Θ, c θ * ψ θ ξ) f =
      discMult mMain f - fun n ↦ ∑ θ ∈ Θ, discMult (mErr θ) f n := by
    ext n
    rw [hsym_eq]
    obtain ⟨B₁, hB₁⟩ := hMain_props.2
    obtain ⟨B₂, hB₂⟩ := hErrSum_props.2
    rw [discMult_sub_mult hMain_props.1 hB₁ hErrSum_props.1 hB₂ hf_summ n, Pi.sub_apply,
      discMult_finset_sum_mult Θ mErr (fun θ hθ ↦ (hErr_props θ hθ).1)
        (fun θ hθ ↦ (hErr_props θ hθ).2) hf_summ n]
  have hMain_bd : eLpNorm (discMult mMain f) q Measure.count ≤
      ENNReal.ofReal M_iw * eLpNorm f q Measure.count := by
    have hg_summ : Summable fun n : Fin d → ℤ ↦
        ‖discMult (multiFreqMult Θ (smoothBump d r)) f n‖ := by
      have h1 := summable_norm_discMult_sum_periodize_smoothBump Θ (fun _ ↦ 1) hr hr4 hf
      have heq : (fun ξ ↦ ∑ θ ∈ Θ, (1 : ℂ) *
          periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) =
          multiFreqMult Θ (smoothBump d r) := by
        ext ξ; change ∑ θ ∈ Θ, (1 : ℂ) * _ = ∑ θ ∈ Θ, _; simp
      rwa [heq] at h1
    have hcomp : discMult mMain f =
        discMult (roughAvgMult d Q₀ m K) (discMult (multiFreqMult Θ (smoothBump d r)) f) := by
      ext n; exact (discMult_comp hmf_props.1 hmf_ae_bdd hf hg_summ n).symm
    rw [hcomp]
    have hrough := eLpNorm_discMult_le_of_finSupport hq1 hqt (B := 1) (C := 1)
      (continuous_roughAvgMult d Q₀ m K).aestronglyMeasurable
      (ae_of_all _ (norm_roughAvgMult_le_one d Q₀ m K hQ₀ hK))
      (fun g hg ↦ by simpa using eLpNorm_discMult_roughAvgMult_le hQ₀ hK hq1 hqt hg) hg_summ
    rw [one_mul] at hrough
    exact hrough.trans (hIw f hf)
  have hErr_bd : eLpNorm (fun n ↦ ∑ θ ∈ Θ, discMult (mErr θ) f n) q Measure.count ≤
      ENNReal.ofReal ((Θ.card : ℝ) * C_err *
          (δ + r * (d : ℝ) * ((m * K * Q₀ : ℕ) : ℝ) ^ d)) *
        eLpNorm f q Measure.count := by
    calc eLpNorm (fun n ↦ ∑ θ ∈ Θ, discMult (mErr θ) f n) q Measure.count
        ≤ ∑ θ ∈ Θ, eLpNorm (discMult (mErr θ) f) q Measure.count :=
          eLpNorm_finset_sum_le_count hq1 Θ _
      _ ≤ ∑ _θ ∈ Θ, ENNReal.ofReal (C_err * (δ + r * (d : ℝ) * ((m * K * Q₀ : ℕ) : ℝ) ^ d)) *
            eLpNorm f q Measure.count :=
          Finset.sum_le_sum fun θ hθ ↦ hErr θ hθ f hf
      _ = ENNReal.ofReal ((Θ.card : ℝ) * C_err *
            (δ + r * (d : ℝ) * ((m * K * Q₀ : ℕ) : ℝ) ^ d)) * eLpNorm f q Measure.count := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
  have hsub : eLpNorm (discMult (fun ξ ↦ ∑ θ ∈ Θ, c θ * ψ θ ξ) f) q Measure.count ≤
      eLpNorm (discMult mMain f) q Measure.count +
        eLpNorm (fun n ↦ ∑ θ ∈ Θ, discMult (mErr θ) f n) q Measure.count := by
    rw [hop_eq]
    have htri := eLpNorm_add_le (f := discMult mMain f)
      (g := -(fun n ↦ ∑ θ ∈ Θ, discMult (mErr θ) f n)) (μ := Measure.count) hq1
    rw [eLpNorm_neg] at htri
    simpa [sub_eq_add_neg] using htri
  calc eLpNorm (discMult (fun ξ ↦ ∑ θ ∈ Θ, c θ * ψ θ ξ) f) q Measure.count
      ≤ ENNReal.ofReal M_iw * eLpNorm f q Measure.count +
          ENNReal.ofReal ((Θ.card : ℝ) * C_err *
            (δ + r * (d : ℝ) * ((m * K * Q₀ : ℕ) : ℝ) ^ d)) * eLpNorm f q Measure.count :=
        hsub.trans (add_le_add hMain_bd hErr_bd)
    _ = ENNReal.ofReal (M_iw + (Θ.card : ℝ) * C_err *
          (δ + r * (d : ℝ) * ((m * K * Q₀ : ℕ) : ℝ) ^ d)) * eLpNorm f q Measure.count := by
        rw [← add_mul, ← ENNReal.ofReal_add hM_iw_nn (by positivity)]

/-! ### 2. The $\ell^2$ Exponential Decay Bound for `shellGaussMult` -/

private lemma exists_eLpNorm_shellGaussMult_two_le (d : ℕ) (hd : 1 ≤ d) (isPrime : Bool)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (C_G C_q σ : ℝ), 0 < C_G ∧ 0 < C_q ∧ 0 < σ ∧
      ∀ (s : ℕ) (r : ℝ), 0 < r → r ≤ (1 / 4) * Real.exp (-C_q * ((2 ^ s : ℕ) : ℝ) ^ ρ) →
        ∀ (f : (Fin d → ℤ) → ℂ), f.support.Finite →
          eLpNorm (discMult (shellGaussMult d isPrime ρ s r) f) 2 Measure.count ≤
            ENNReal.ofReal (C_G * (2 : ℝ) ^ (-σ * (s : ℝ))) * eLpNorm f 2 Measure.count := by
  obtain ⟨C_G, σ, hC_G, hσ, hGdec⟩ := exists_arithGaussAt_iwShell_decay d hd isPrime hρ
  obtain ⟨C_exp, hC_exp, hqbd⟩ := exists_iwSet_qDen_bound d hρ
  refine ⟨C_G, 2 * (C_exp : ℝ), σ, hC_G, by positivity, hσ, fun s r hr hr_le f hf ↦ ?_⟩
  have h2s_pos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  have hexp_le1 : Real.exp (-(2 * (C_exp : ℝ)) * ((2 ^ s : ℕ) : ℝ) ^ ρ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ (2 * (C_exp : ℝ)) * ((2 ^ s : ℕ) : ℝ) ^ ρ := by positivity
      linarith)
  have hr4 : r ≤ 1 / 4 := hr_le.trans (by linarith)
  have hsep : ∀ θ₁ ∈ iwShell d ρ s, ∀ θ₂ ∈ iwShell d ρ s, θ₁ ≠ θ₂ →
      ∀ ℓ : Fin d → ℤ, ∃ i : Fin d, 4 * r ≤ |(θ₁ i : ℝ) - (θ₂ i : ℝ) - (ℓ i : ℝ)| := by
    intro θ₁ hθ₁ θ₂ hθ₂ hne ℓ
    obtain ⟨i, hi⟩ := rat_separated_mod_int
      (mem_iwSet_bounds (iwShell_subset_iwSet d ρ s hθ₁))
      (mem_iwSet_bounds (iwShell_subset_iwSet d ρ s hθ₂)) hne ℓ
    refine ⟨i, le_trans ?_ hi⟩
    have hq1 := hqbd (2 ^ s) h2s_pos θ₁ (iwShell_subset_iwSet d ρ s hθ₁)
    have hq2 := hqbd (2 ^ s) h2s_pos θ₂ (iwShell_subset_iwSet d ρ s hθ₂)
    have hqprod : (qDen θ₁ : ℝ) * (qDen θ₂ : ℝ) ≤
        Real.exp (2 * (C_exp : ℝ) * ((2 ^ s : ℕ) : ℝ) ^ ρ) := by
      calc (qDen θ₁ : ℝ) * (qDen θ₂ : ℝ)
          ≤ Real.exp ((C_exp : ℝ) * ((2 ^ s : ℕ) : ℝ) ^ ρ) *
              Real.exp ((C_exp : ℝ) * ((2 ^ s : ℕ) : ℝ) ^ ρ) :=
            mul_le_mul hq1 hq2 (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2 * (C_exp : ℝ) * ((2 ^ s : ℕ) : ℝ) ^ ρ) := by
            rw [← Real.exp_add]; congr 1; ring
    have hq12pos : (0 : ℝ) < (qDen θ₁ : ℝ) * (qDen θ₂ : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (qDen_pos θ₁)) (Nat.cast_pos.mpr (qDen_pos θ₂))
    calc 4 * r ≤ Real.exp (-(2 * (C_exp : ℝ)) * ((2 ^ s : ℕ) : ℝ) ^ ρ) := by linarith
      _ = (Real.exp (2 * (C_exp : ℝ) * ((2 ^ s : ℕ) : ℝ) ^ ρ))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
      _ ≤ ((qDen θ₁ : ℝ) * (qDen θ₂ : ℝ))⁻¹ :=
          inv_anti₀ hq12pos hqprod
      _ = 1 / ((qDen θ₁ : ℝ) * (qDen θ₂ : ℝ)) := (one_div _).symm
  let B_nn : ℝ≥0 := ⟨C_G * (2 : ℝ) ^ (-σ * (s : ℝ)), by positivity⟩
  have hB_coe : (B_nn : ℝ≥0∞) = ENNReal.ofReal (C_G * (2 : ℝ) ^ (-σ * (s : ℝ))) :=
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  have hprops := weighted_smoothBump_unitCube_props (iwShell d ρ s) (arithGaussAt d isPrime) hr hr4
  have hmeas : AEStronglyMeasurable (shellGaussMult d isPrime ρ s r)
      (volume.restrict (unitCube d)) := by
    have heq : shellGaussMult d isPrime ρ s r =
        fun ξ ↦ ∑ θ ∈ iwShell d ρ s, arithGaussAt d isPrime θ *
          periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)) :=
      funext fun ξ ↦ shellGaussMult_apply d isPrime ρ s r ξ
    rw [heq]; exact hprops.1
  have hbd : ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
      ‖shellGaussMult d isPrime ρ s r ξ‖ ≤ (B_nn : ℝ) :=
    ae_of_all _ fun ξ ↦ by
      rw [shellGaussMult_apply]
      exact norm_sum_periodize_smoothBump_le hr (by linarith) hsep (arithGaussAt d isPrime)
        (by positivity) (hGdec s) ξ
  rw [← hB_coe]
  exact eLpNorm_discMult_two_le hmeas hbd hf

/-! ### 3. Polynomial-in-$s$ $\ell^q$ Bounds for `iwSet` (Both `isPrime = false` and `true`) -/

private lemma exists_eLpNorm_iwSet_gauss_false_le (d : ℕ) {q : ℝ≥0∞} (hq1 : 1 < q) (hqt : q ≠ ⊤)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (C C_exp : ℝ), 0 < C ∧ 0 < C_exp ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (r : ℝ), 0 < r → r ≤ (1 / 4) * Real.exp (-C_exp * (N : ℝ) ^ ρ) →
        ∀ (f : (Fin d → ℤ) → ℂ), f.support.Finite →
          eLpNorm (discMult (fun ξ ↦ ∑ θ ∈ iwSet d N ρ, arithGaussAt d false θ *
              periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f) q Measure.count ≤
            ENNReal.ofReal C * eLpNorm f q Measure.count := by
  obtain ⟨C_iw, Ce_iw, q₀, q₁, hCe_iw, hq₀, hq₀₁, hq₁, hIW⟩ :=
    exists_ionescu_wainger_scalar_le d hq1 hqt hρ
  obtain ⟨C_sb, hC_sb⟩ := exists_eLpNorm_contMult_anisoSmoothBump_le d
  obtain ⟨C_err, hC_err⟩ := exists_eLpNorm_discMult_roughAvgMult_sub_smoothBump_le d
  obtain ⟨C_card, hC_card, hCard⟩ := exists_iwSet_card_bound d hρ
  obtain ⟨C_q, hC_q, hqbd⟩ := exists_iwSet_qDen_bound d hρ
  let A_K : ℝ := (C_card : ℝ) + (C_q : ℝ) + 1
  let C_exp : ℝ := max (Ce_iw : ℝ) ((C_card : ℝ) + (d : ℝ) * A_K + 1)
  let C_tot : ℝ := (C_iw : ℝ) * (C_sb : ℝ) + (C_err : ℝ) * (2 + (d : ℝ) * (2 : ℝ) ^ d) + 1
  refine ⟨C_tot, C_exp, by positivity, by positivity, fun N hN r hr hr_le f hf ↦ ?_⟩
  have hNρ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ρ :=
    Real.one_le_rpow (by exact_mod_cast hN) hρ.le
  have hCexp_ge_iw : (Ce_iw : ℝ) ≤ C_exp := le_max_left _ _
  have hCexp_ge_err : (C_card : ℝ) + (d : ℝ) * A_K + 1 ≤ C_exp := le_max_right _ _
  have hr4 : r ≤ 1 / 4 := hr_le.trans (by
    have h1 : Real.exp (-C_exp * (N : ℝ) ^ ρ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ C_exp * (N : ℝ) ^ ρ := by positivity
        linarith)
    linarith)
  let K : ℕ := max 1 ⌈Real.exp (A_K * (N : ℝ) ^ ρ)⌉₊
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_ge : Real.exp (A_K * (N : ℝ) ^ ρ) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hK_le : (K : ℝ) ≤ 2 * Real.exp (A_K * (N : ℝ) ^ ρ) := by
    have hexp1 : 1 ≤ Real.exp (A_K * (N : ℝ) ^ ρ) := Real.one_le_exp (by positivity)
    have hceil : (⌈Real.exp (A_K * (N : ℝ) ^ ρ)⌉₊ : ℝ) ≤ Real.exp (A_K * (N : ℝ) ^ ρ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hKcast : (K : ℝ) = max (1 : ℝ) (⌈Real.exp (A_K * (N : ℝ) ^ ρ)⌉₊ : ℝ) := by
      dsimp only [K]; push_cast; rfl
    rw [hKcast]
    exact max_le (by linarith) (by linarith)
  have h2r_le : 2 * r ≤ Real.exp (-(Ce_iw : ℝ) * (N : ℝ) ^ ρ) := by
    calc 2 * r ≤ (1 / 2) * Real.exp (-C_exp * (N : ℝ) ^ ρ) := by linarith
      _ ≤ 1 * Real.exp (-C_exp * (N : ℝ) ^ ρ) := by
          gcongr; norm_num
      _ ≤ Real.exp (-(Ce_iw : ℝ) * (N : ℝ) ^ ρ) := by
          rw [one_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hIw_bd : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (discMult (multiFreqMult (iwSet d N ρ) (smoothBump d r)) g) q Measure.count ≤
        ENNReal.ofReal ((C_iw : ℝ) * (C_sb : ℝ)) * eLpNorm g q Measure.count := fun g hg ↦ by
    have h1 := hIW N hN (2 * r) (by positivity) h2r_le
      (m := smoothBump d r) (A := C_sb)
      (continuous_smoothBump d r).aestronglyMeasurable
      ⟨1, norm_smoothBump_le_one d r⟩
      (fun ξ hξ ↦ smoothBump_eq_zero hr (by
        by_contra hall; push Not at hall
        exact hξ fun i _ ↦ abs_le.mp (hall i).le))
      (fun q' hq' F hFc hFi hFh ↦ by
        have hq'1 : 1 ≤ q' := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
          rcases hq' with rfl | rfl
          · exact hq₀.le
          · exact (hq₀.trans_le hq₀₁).le
        have hq't : q' ≠ ⊤ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
          rcases hq' with rfl | rfl
          · exact ne_top_of_le_ne_top hq₁ hq₀₁
          · exact hq₁
        have hsb : smoothBump d r = anisoSmoothBump d (fun _ ↦ r) :=
          funext fun ξ ↦ (anisoSmoothBump_const d r ξ).symm
        rw [hsb]
        exact hC_sb hq'1 hq't (fun _ ↦ hr) F hFc hFi hFh)
      hg
    simpa [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul] using h1
  let δ : ℝ := 2 * Real.exp (-((C_card : ℝ) + 1) * (N : ℝ) ^ ρ)
  have hErr_bd : ∀ θ ∈ iwSet d N ρ, ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (discMult (fun ξ ↦ (roughAvgMult d 1 1 K ξ - arithGaussAt d false θ) *
          periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) g) q Measure.count ≤
        ENNReal.ofReal ((C_err : ℝ) * (δ + r * (d : ℝ) * ((1 * K * 1 : ℕ) : ℝ) ^ d)) *
          eLpNorm g q Measure.count := fun θ hθ g hg ↦ by
    have hdiff_le : ‖roughAvgMult d 1 1 K (fun i ↦ (θ i : ℝ)) - arithGaussAt d false θ‖ ≤ δ := by
      have hgauss_eq : arithGaussAt d false θ =
          roughAvgMult d 1 1 (qDen θ) (fun i ↦ (θ i : ℝ)) := by
        rw [arithGaussAt_eq_polyGaussSum_of_dvd (qDen_pos θ) dvd_rfl, roughAvgMult_apply]
        simp
      rw [hgauss_eq]
      have hper := norm_roughAvgMult_sub_period_le (d := d) (Q₀ := 1) (m := 1)
        (M := qDen θ) (K := K) le_rfl (qDen_pos θ) hK1 (θ := θ) (by simp)
      refine hper.trans ?_
      have hqθ := hqbd N hN θ hθ
      calc 2 * (qDen θ : ℝ) / (K : ℝ)
          ≤ 2 * Real.exp ((C_q : ℝ) * (N : ℝ) ^ ρ) / Real.exp (A_K * (N : ℝ) ^ ρ) :=
            div_le_div₀ (by positivity) (by gcongr) (Real.exp_pos _) hK_ge
        _ = 2 * Real.exp (-((C_card : ℝ) + 1) * (N : ℝ) ^ ρ) := by
            rw [mul_div_assoc, ← Real.exp_sub]; congr 2; dsimp only [A_K]; ring
    refine (hC_err hq1.le hqt hr hr4 le_rfl hK1 (fun i ↦ (θ i : ℝ))
        (arithGaussAt d false θ) g hg).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    gcongr
  have hmain := eLpNorm_discMult_weighted_roughAvg_le hq1.le hqt le_rfl hK1 hr hr4
    (iwSet d N ρ) (arithGaussAt d false) (by positivity) (NNReal.coe_nonneg _) (by positivity)
    hErr_bd hIw_bd hf
  refine hmain.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have hcard := hCard N hN
  have hcard_δ : ((iwSet d N ρ).card : ℝ) * δ ≤ 2 := by
    calc ((iwSet d N ρ).card : ℝ) * δ
        ≤ Real.exp ((C_card : ℝ) * (N : ℝ) ^ ρ) *
            (2 * Real.exp (-((C_card : ℝ) + 1) * (N : ℝ) ^ ρ)) :=
          mul_le_mul hcard le_rfl (by positivity) (Real.exp_pos _).le
      _ = 2 * Real.exp (-(N : ℝ) ^ ρ) := by
          rw [← mul_assoc, mul_comm (Real.exp _) 2, mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (by norm_num)
      _ = 2 := mul_one 2
  have hcard_r : ((iwSet d N ρ).card : ℝ) * (r * (d : ℝ) * ((1 * K * 1 : ℕ) : ℝ) ^ d) ≤
      (d : ℝ) * (2 : ℝ) ^ d := by
    have hKpow : ((1 * K * 1 : ℕ) : ℝ) ^ d ≤
        (2 : ℝ) ^ d * Real.exp ((d : ℝ) * A_K * (N : ℝ) ^ ρ) := by
      have h1 : ((1 * K * 1 : ℕ) : ℝ) = (K : ℝ) := by simp
      rw [h1]
      calc (K : ℝ) ^ d ≤ (2 * Real.exp (A_K * (N : ℝ) ^ ρ)) ^ d :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le d
        _ = (2 : ℝ) ^ d * (Real.exp (A_K * (N : ℝ) ^ ρ)) ^ d := mul_pow _ _ d
        _ = (2 : ℝ) ^ d * Real.exp ((d : ℝ) * A_K * (N : ℝ) ^ ρ) := by
            rw [← Real.exp_nat_mul]; congr 2; ring
    have hexp_prod : Real.exp ((C_card : ℝ) * (N : ℝ) ^ ρ) *
        Real.exp (-C_exp * (N : ℝ) ^ ρ) * Real.exp ((d : ℝ) * A_K * (N : ℝ) ^ ρ) ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc ((iwSet d N ρ).card : ℝ) * (r * (d : ℝ) * ((1 * K * 1 : ℕ) : ℝ) ^ d)
        ≤ Real.exp ((C_card : ℝ) * (N : ℝ) ^ ρ) *
            (((1 / 4) * Real.exp (-C_exp * (N : ℝ) ^ ρ)) * (d : ℝ) *
              ((2 : ℝ) ^ d * Real.exp ((d : ℝ) * A_K * (N : ℝ) ^ ρ))) := by
          gcongr
      _ = ((1 / 4) * (d : ℝ) * (2 : ℝ) ^ d) *
            (Real.exp ((C_card : ℝ) * (N : ℝ) ^ ρ) * Real.exp (-C_exp * (N : ℝ) ^ ρ) *
              Real.exp ((d : ℝ) * A_K * (N : ℝ) ^ ρ)) := by ring
      _ ≤ ((1 / 4) * (d : ℝ) * (2 : ℝ) ^ d) * 1 := by gcongr
      _ ≤ (d : ℝ) * (2 : ℝ) ^ d := by
          have : 0 ≤ (d : ℝ) * (2 : ℝ) ^ d := by positivity
          linarith
  have hmul_le : ((iwSet d N ρ).card : ℝ) * (C_err : ℝ) *
      (δ + r * (d : ℝ) * ((1 * K * 1 : ℕ) : ℝ) ^ d) ≤
      (C_err : ℝ) * (2 + (d : ℝ) * (2 : ℝ) ^ d) := by
    have hrw : ((iwSet d N ρ).card : ℝ) * (C_err : ℝ) *
        (δ + r * (d : ℝ) * ((1 * K * 1 : ℕ) : ℝ) ^ d) =
        (C_err : ℝ) * (((iwSet d N ρ).card : ℝ) * δ +
          ((iwSet d N ρ).card : ℝ) * (r * (d : ℝ) * ((1 * K * 1 : ℕ) : ℝ) ^ d)) := by ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_left (add_le_add hcard_δ hcard_r) (NNReal.coe_nonneg _)
  dsimp only [C_tot]; linarith

private lemma pairwiseDisjoint_iwLayer (d N : ℕ) (ρ : ℝ) :
    ((Finset.range (iwMaxLayer ρ + 1) : Set ℕ)).PairwiseDisjoint (iwLayer d N ρ) := by
  intro l₁ _ l₂ _ hne
  refine Finset.disjoint_left.mpr fun θ hθ₁ hθ₂ ↦ hne ?_
  change θ ∈ ((largePrimes N ρ).powersetCard l₁).biUnion (blockFreqs d (iwPrimeSystem N ρ)) at hθ₁
  change θ ∈ ((largePrimes N ρ).powersetCard l₂).biUnion (blockFreqs d (iwPrimeSystem N ρ)) at hθ₂
  obtain ⟨S₁, hS₁, hθS₁⟩ := Finset.mem_biUnion.mp hθ₁
  obtain ⟨S₂, hS₂, hθS₂⟩ := Finset.mem_biUnion.mp hθ₂
  obtain ⟨hS₁P, hS₁c⟩ := Finset.mem_powersetCard.mp hS₁
  obtain ⟨hS₂P, hS₂c⟩ := Finset.mem_powersetCard.mp hS₂
  have h1 := ((mem_blockFreqs (ps := iwPrimeSystem N ρ) hS₁P).mp hθS₁).2
  have h2 := ((mem_blockFreqs (ps := iwPrimeSystem N ρ) hS₂P).mp hθS₂).2
  rw [← hS₁c, ← hS₂c, ← h1, h2]

private lemma qDen_dvd_blockMod_of_mem_blockFreqs {d : ℕ} (ps : PrimeGrid) {S : Finset ℕ}
    (hSP : S ⊆ ps.P) {θ : Fin d → ℚ} (hθ : θ ∈ blockFreqs d ps S) :
    qDen θ ∣ ps.blockMod S := by
  have hu : θ ∈ unitFracSet d (ps.blockMod S) := by
    rw [unitFracSet_blockMod_eq_biUnion ps hSP]
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_powerset.mpr Finset.Subset.rfl, hθ⟩
  exact qDen_dvd_of_forall_dvd fun i ↦ ((mem_unitFracSet (ps.blockMod_pos hSP)).mp hu i).2.2

private lemma exists_eLpNorm_iwLayer_gauss_true_le (d l : ℕ) {q : ℝ≥0∞} (hq1 : 1 < q) (hqt : q ≠ ⊤)
    {ρ : ℝ} (hρ : 0 < ρ) (hlD : l ≤ iwMaxLayer ρ) :
    ∃ (C C_exp : ℝ), 0 < C ∧ 0 < C_exp ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (r : ℝ), 0 < r → r ≤ (1 / 4) * Real.exp (-C_exp * (N : ℝ) ^ ρ) →
        ∀ (f : (Fin d → ℤ) → ℂ), f.support.Finite →
          eLpNorm (discMult (fun ξ ↦ ∑ θ ∈ iwLayer d N ρ l, arithGaussAt d true θ *
              periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f) q Measure.count ≤
            ENNReal.ofReal (C * (1 + 2 * (1 + Real.log (N : ℝ))) ^ l) *
              eLpNorm f q Measure.count := by
  classical
  -- Collect layerwise Ionescu–Wainger constants for all `k ≤ l`
  have hIW_k : ∀ k ∈ Finset.range (l + 1),
      ∃ (C_iw : ℝ≥0) (c_iw : ℝ) (K_iw : ℕ) (q₀ q₁ : ℝ≥0∞),
        0 < c_iw ∧ 1 < q₀ ∧ q₀ ≤ q₁ ∧ q₁ ≠ ⊤ ∧
        ∀ (ps : PrimeGrid) {R : ℝ}, 0 < R →
          (∀ U ⊆ ps.P, U.card ≤ K_iw * k → c_iw * R * (ps.blockMod U : ℝ) ≤ 1) →
          ∀ {m : (Fin d → ℝ) → ℂ} {A : ℝ≥0},
            AEStronglyMeasurable m volume → (∃ B : ℝ, ∀ ξ, ‖m ξ‖ ≤ B) →
            (∀ ξ, ξ ∉ symmCube d R → m ξ = 0) →
            (∀ q' ∈ ({q₀, q₁} : Finset ℝ≥0∞),
              ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
                Integrable (contFourier F) volume →
                eLpNorm (contMult m F) q' volume ≤ (A : ℝ≥0∞) * eLpNorm F q' volume) →
            ∀ {f : (Fin d → ℤ) → ℂ}, (Function.support f).Finite →
              eLpNorm (discMult (multiFreqMult ((ps.P.powersetCard k).biUnion (blockFreqs d ps)) m)
                f) q Measure.count ≤ ((C_iw * A : ℝ≥0) : ℝ≥0∞) * eLpNorm f q Measure.count :=
    fun k _ ↦ exists_layer_multiFreqMult_scalar_le d k hq1 hqt
  choose C_iw c_iw K_iw q₀ q₁ hc_iw hq₀ hq₀₁ hq₁ hIW_bd using hIW_k
  let C_iw_max : ℝ≥0 := (Finset.range (l + 1)).attach.sup fun k ↦ C_iw k.1 k.2
  let K_iw_max : ℕ := (Finset.range (l + 1)).attach.sup fun k ↦ K_iw k.1 k.2
  let c_iw_max : ℝ := ((Finset.range (l + 1)).attach.sup fun k ↦
    (⟨max 1 (c_iw k.1 k.2), by positivity⟩ : ℝ≥0) : ℝ≥0)
  have hc_iw_max_ge1 : 1 ≤ c_iw_max := by
    have h0 : 0 ∈ Finset.range (l + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ l)
    have hle : (⟨max 1 (c_iw 0 h0), by positivity⟩ : ℝ≥0) ≤
        (Finset.range (l + 1)).attach.sup fun k ↦
          (⟨max 1 (c_iw k.1 k.2), by positivity⟩ : ℝ≥0) :=
      Finset.le_sup (f := fun k : {x // x ∈ Finset.range (l + 1)} ↦
        (⟨max 1 (c_iw k.1 k.2), by positivity⟩ : ℝ≥0))
        (Finset.mem_attach _ ⟨0, h0⟩)
    exact (le_max_left 1 _).trans (by exact_mod_cast hle)
  obtain ⟨C_sb, hC_sb⟩ := exists_eLpNorm_contMult_anisoSmoothBump_le d
  obtain ⟨C_err, hC_err⟩ := exists_eLpNorm_discMult_roughAvgMult_sub_smoothBump_le d
  obtain ⟨C_card, hC_card, hCard⟩ := exists_iwSet_card_bound d hρ
  obtain ⟨C_mod, hC_mod, hMod⟩ := exists_iwPrimeSystem_blockMod_le_exp hρ ((K_iw_max + 1) * l)
  let A_K : ℝ := (C_card : ℝ) + C_mod + 1
  let C_exp_iw : ℝ := C_mod + Real.log c_iw_max + 1
  let C_exp_err : ℝ := (C_card : ℝ) + (d : ℝ) * (A_K + 2 * C_mod) + 1
  let C_exp : ℝ := max C_exp_iw C_exp_err
  let C_unit : ℝ := (2 : ℝ) ^ l * (C_iw_max : ℝ) * (C_sb : ℝ) +
    (C_err : ℝ) * (2 + (d : ℝ) * (2 : ℝ) ^ d) + 1
  let C_tot : ℝ := ((l + 1 : ℕ) : ℝ) * C_unit
  refine ⟨C_tot, C_exp, by positivity, by positivity, fun N hN r hr hr_le f hf ↦ ?_⟩
  let ps : PrimeGrid := iwPrimeSystem N ρ
  have hNρ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ρ := Real.one_le_rpow (by exact_mod_cast hN) hρ.le
  have hr4 : r ≤ 1 / 4 := hr_le.trans (by
    have h1 : Real.exp (-C_exp * (N : ℝ) ^ ρ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ C_exp * (N : ℝ) ^ ρ := by positivity
        linarith)
    linarith)
  have hf_summ : Summable fun n : Fin d → ℤ ↦ ‖f n‖ :=
    summable_of_ne_finset_zero (s := hf.toFinset) fun n hn ↦ by
      rw [Function.notMem_support.mp (mt hf.mem_toFinset.mpr hn), norm_zero]
  let ψ : (Fin d → ℚ) → (Fin d → ℝ) → ℂ := fun θ ξ ↦
    periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))
  let K : ℕ := max 1 ⌈Real.exp (A_K * (N : ℝ) ^ ρ)⌉₊
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_ge : Real.exp (A_K * (N : ℝ) ^ ρ) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hK_le : (K : ℝ) ≤ 2 * Real.exp (A_K * (N : ℝ) ^ ρ) := by
    have hexp1 : 1 ≤ Real.exp (A_K * (N : ℝ) ^ ρ) := Real.one_le_exp (by positivity)
    have hceil : (⌈Real.exp (A_K * (N : ℝ) ^ ρ)⌉₊ : ℝ) ≤ Real.exp (A_K * (N : ℝ) ^ ρ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hKcast : (K : ℝ) = max (1 : ℝ) (⌈Real.exp (A_K * (N : ℝ) ^ ρ)⌉₊ : ℝ) := by
      dsimp only [K]; push_cast; rfl
    rw [hKcast]; exact max_le (by linarith) (by linarith)
  have hpsQ₀_pos : 1 ≤ ps.Q₀ := ps.hQ₀
  have hpsQ₀_le : (ps.Q₀ : ℝ) ≤ Real.exp (C_mod * (N : ℝ) ^ ρ) := by
    have h0 := hMod N hN ∅ (Finset.empty_subset _) (Nat.zero_le _)
    have heq : ps.blockMod ∅ = ps.Q₀ := by
      change ps.Q₀ * ∏ _p ∈ (∅ : Finset ℕ), ps.q _ = _; simp
    rwa [heq] at h0
  -- Bound the inner block sum for each fixed valid `(T, U)`
  have hTU_bd : ∀ T ∈ ps.P.powerset.filter (fun T ↦ T.card ≤ l),
      ∀ U ∈ (ps.P \ T).powerset.filter (fun U ↦ T.card + U.card ≤ l),
      eLpNorm (discMult (fun ξ ↦
          ∑ S₁ ∈ (ps.P \ (T ∪ U)).powersetCard (l - (T ∪ U).card),
            ∑ θ ∈ blockFreqs d ps (S₁ ∪ (T ∪ U)),
              roughAvgMult d ps.Q₀ (∏ p ∈ T, p)
                ((∏ p ∈ S₁ ∪ (T ∪ U), ps.q p) / (∏ p ∈ T, p)) (fun i ↦ (θ i : ℝ)) * ψ θ ξ)
          f) q Measure.count ≤
        ENNReal.ofReal C_unit * eLpNorm f q Measure.count := by
    intro T hT U hU
    set V : Finset ℕ := T ∪ U
    set m : ℕ := ∏ p ∈ T, p
    have hTP : T ⊆ ps.P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hUP_sdiff : U ⊆ ps.P \ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    have hUP : U ⊆ ps.P := hUP_sdiff.trans Finset.sdiff_subset
    have hVP : V ⊆ ps.P := Finset.union_subset hTP hUP
    have hdisjTU : Disjoint T U :=
      Finset.disjoint_left.mpr fun p hpT hpU ↦ (Finset.mem_sdiff.mp (hUP_sdiff hpU)).2 hpT
    have hVl : V.card ≤ l := by
      rw [Finset.card_union_of_disjoint hdisjTU]; exact (Finset.mem_filter.mp hU).2
    have hm_pos : 0 < m := Finset.prod_pos fun p hp ↦ (ps.hprime p (hTP hp)).pos
    have hm_le : (m : ℝ) ≤ Real.exp (C_mod * (N : ℝ) ^ ρ) := by
      have hm_le_mod : m ≤ ps.blockMod T := by
        have hdvd : m ∣ ∏ p ∈ T, ps.q p :=
          Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ps.prime_dvd_q (hTP hp)
        exact Nat.le_of_dvd (ps.blockMod_pos hTP)
          (hdvd.trans (dvd_mul_left _ ps.Q₀))
      have hTc : T.card ≤ (K_iw_max + 1) * l :=
        ((Finset.mem_filter.mp hT).2).trans (Nat.le_mul_of_pos_left l (Nat.succ_pos _))
      exact (Nat.cast_le.mpr hm_le_mod).trans (hMod N hN T hTP hTc)
    -- Step A: Ionescu–Wainger bound on `multiFreqMult (layerUnionWith d ps l V) (smoothBump d r)`
    have hLU_iw : ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
        eLpNorm (discMult (multiFreqMult (layerUnionWith d ps l V) (smoothBump d r)) g)
          q Measure.count ≤
          ENNReal.ofReal ((2 : ℝ) ^ l * (C_iw_max : ℝ) * (C_sb : ℝ)) *
            eLpNorm g q Measure.count := fun g hg ↦ by
      have hg_summ : Summable fun n : Fin d → ℤ ↦ ‖g n‖ :=
        summable_of_ne_finset_zero (s := hg.toFinset) fun n hn ↦ by
          rw [Function.notMem_support.mp (mt hg.mem_toFinset.mpr hn), norm_zero]
      have hsym_mob : multiFreqMult (layerUnionWith d ps l V) (smoothBump d r) =
          fun ξ ↦ ∑ W ∈ V.powerset.attach, (-1 : ℂ) ^ (V.card - W.1.card) *
            multiFreqMult (layerFreqs d (subPrimeSystem ps V W.1 hVP
              (Finset.mem_powerset.mp W.2)) (l - V.card)) (smoothBump d r) ξ := funext fun ξ ↦
        sum_layerUnionWith_eq_mobius ps l hVP hVl (fun θ ↦ ψ θ ξ)
      have hW_props : ∀ W ∈ V.powerset.attach,
          AEStronglyMeasurable (fun ξ ↦ (-1 : ℂ) ^ (V.card - W.1.card) *
            multiFreqMult (layerFreqs d (subPrimeSystem ps V W.1 hVP
              (Finset.mem_powerset.mp W.2)) (l - V.card)) (smoothBump d r) ξ)
              (volume.restrict (unitCube d)) ∧
          ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
            ‖(-1 : ℂ) ^ (V.card - W.1.card) *
              multiFreqMult (layerFreqs d (subPrimeSystem ps V W.1 hVP
                (Finset.mem_powerset.mp W.2)) (l - V.card)) (smoothBump d r) ξ‖ ≤ B :=
        fun W _ ↦ by
          have hp := multiFreqMult_unitCube_props (layerFreqs d (subPrimeSystem ps V W.1 hVP
            (Finset.mem_powerset.mp W.2)) (l - V.card)) (R := 2 * r) (B := 1)
            (continuous_smoothBump d r).aestronglyMeasurable (norm_smoothBump_le_one d r)
            (fun ξ h ↦ smoothBump_eq_zero hr h)
          obtain ⟨B, hB⟩ := hp.2
          refine ⟨hp.1.const_mul _, B, (ae_restrict_iff' (measurableSet_unitCube d)).mpr
            (ae_of_all _ fun ξ hξ ↦ ?_)⟩
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hB ξ hξ
      have hdisc_mob : discMult (multiFreqMult (layerUnionWith d ps l V) (smoothBump d r)) g =
          fun n ↦ ∑ W ∈ V.powerset.attach, (-1 : ℂ) ^ (V.card - W.1.card) *
            discMult (multiFreqMult (layerFreqs d (subPrimeSystem ps V W.1 hVP
              (Finset.mem_powerset.mp W.2)) (l - V.card)) (smoothBump d r)) g n := by
        ext n
        rw [hsym_mob, discMult_finset_sum_mult V.powerset.attach _
          (fun W hW ↦ (hW_props W hW).1) (fun W hW ↦ (hW_props W hW).2) hg_summ n]
        exact Finset.sum_congr rfl fun W _ ↦ discMult_const_mul_mult _ _ g n
      rw [hdisc_mob]
      have hk_mem : l - V.card ∈ Finset.range (l + 1) := Finset.mem_range.mpr (by omega)
      have hW_bd : ∀ W ∈ V.powerset.attach,
          eLpNorm (fun n ↦ (-1 : ℂ) ^ (V.card - W.1.card) *
              discMult (multiFreqMult (layerFreqs d (subPrimeSystem ps V W.1 hVP
                (Finset.mem_powerset.mp W.2)) (l - V.card)) (smoothBump d r)) g n)
              q Measure.count ≤
            ((C_iw_max * C_sb : ℝ≥0) : ℝ≥0∞) * eLpNorm g q Measure.count := fun W _ ↦ by
        let ps' : PrimeGrid := subPrimeSystem ps V W.1 hVP (Finset.mem_powerset.mp W.2)
        have hconst_smul : eLpNorm (fun n ↦ (-1 : ℂ) ^ (V.card - W.1.card) *
              discMult (multiFreqMult (layerFreqs d ps' (l - V.card)) (smoothBump d r)) g n)
              q Measure.count =
            eLpNorm (discMult (multiFreqMult (layerFreqs d ps' (l - V.card))
              (smoothBump d r)) g) q Measure.count := by
          have h1 : (fun n ↦ (-1 : ℂ) ^ (V.card - W.1.card) *
              discMult (multiFreqMult (layerFreqs d ps' (l - V.card)) (smoothBump d r)) g n) =
              ((-1 : ℂ) ^ (V.card - W.1.card)) •
                discMult (multiFreqMult (layerFreqs d ps' (l - V.card)) (smoothBump d r)) g := rfl
          rw [h1, eLpNorm_const_smul]
          have hnorm1 : ‖(-1 : ℂ) ^ (V.card - W.1.card)‖ₑ = 1 := by
            rw [← ofReal_norm, norm_pow, norm_neg, norm_one, one_pow, ENNReal.ofReal_one]
          rw [hnorm1, one_mul]
        rw [hconst_smul]
        have hR_mod : ∀ U' ⊆ ps'.P, U'.card ≤ K_iw (l - V.card) hk_mem * (l - V.card) →
            c_iw (l - V.card) hk_mem * (2 * r) * (ps'.blockMod U' : ℝ) ≤ 1 := by
          intro U' hU' hU'c
          have hU'P : U' ⊆ ps.P \ V := by simpa [ps', subPrimeSystem_P] using hU'
          have hmod_le : (ps'.blockMod U' : ℝ) ≤ (ps.blockMod (U' ∪ V) : ℝ) :=
            Nat.cast_le.mpr (subPrimeSystem_blockMod_le ps hVP (Finset.mem_powerset.mp W.2) hU'P)
          have hUV_sub : U' ∪ V ⊆ largePrimes N ρ :=
            Finset.union_subset (hU'P.trans Finset.sdiff_subset) hVP
          have hK_le_max : K_iw (l - V.card) hk_mem ≤ K_iw_max :=
            Finset.le_sup (f := fun k : {x // x ∈ Finset.range (l + 1)} ↦ K_iw k.1 k.2)
              (Finset.mem_attach _ ⟨l - V.card, hk_mem⟩)
          have hUV_card : (U' ∪ V).card ≤ (K_iw_max + 1) * l := by
            calc (U' ∪ V).card ≤ U'.card + V.card := Finset.card_union_le U' V
              _ ≤ K_iw (l - V.card) hk_mem * (l - V.card) + l := add_le_add hU'c hVl
              _ ≤ K_iw_max * l + l := add_le_add (Nat.mul_le_mul hK_le_max (Nat.sub_le _ _)) le_rfl
              _ = (K_iw_max + 1) * l := by ring
          have hmod_exp : (ps'.blockMod U' : ℝ) ≤ Real.exp (C_mod * (N : ℝ) ^ ρ) :=
            hmod_le.trans (hMod N hN (U' ∪ V) hUV_sub hUV_card)
          have hc_le_max : c_iw (l - V.card) hk_mem ≤ c_iw_max := by
            have hle : (⟨max 1 (c_iw (l - V.card) hk_mem), by positivity⟩ : ℝ≥0) ≤
                (Finset.range (l + 1)).attach.sup fun k ↦
                  (⟨max 1 (c_iw k.1 k.2), by positivity⟩ : ℝ≥0) :=
              Finset.le_sup (f := fun k : {x // x ∈ Finset.range (l + 1)} ↦
                (⟨max 1 (c_iw k.1 k.2), by positivity⟩ : ℝ≥0))
                (Finset.mem_attach _ ⟨l - V.card, hk_mem⟩)
            exact (le_max_right 1 _).trans (by exact_mod_cast hle)
          have hc_exp : c_iw_max ≤ Real.exp (Real.log c_iw_max * (N : ℝ) ^ ρ) := by
            have hlog_nn : 0 ≤ Real.log c_iw_max := Real.log_nonneg hc_iw_max_ge1
            calc c_iw_max = Real.exp (Real.log c_iw_max) :=
                  (Real.exp_log (zero_lt_one.trans_le hc_iw_max_ge1)).symm
              _ ≤ Real.exp (Real.log c_iw_max * (N : ℝ) ^ ρ) :=
                  Real.exp_le_exp.mpr (by nlinarith)
          have hCexp_ge : C_mod + Real.log c_iw_max + 1 ≤ C_exp := le_max_left _ _
          calc c_iw (l - V.card) hk_mem * (2 * r) * (ps'.blockMod U' : ℝ)
              ≤ c_iw_max * ((1 / 2) * Real.exp (-C_exp * (N : ℝ) ^ ρ)) *
                  Real.exp (C_mod * (N : ℝ) ^ ρ) := by
                have h2r : 2 * r ≤ (1 / 2) * Real.exp (-C_exp * (N : ℝ) ^ ρ) := by linarith
                gcongr
            _ ≤ Real.exp (Real.log c_iw_max * (N : ℝ) ^ ρ) *
                  Real.exp (-C_exp * (N : ℝ) ^ ρ) * Real.exp (C_mod * (N : ℝ) ^ ρ) := by
                have h1 : (1 / 2 : ℝ) * Real.exp (-C_exp * (N : ℝ) ^ ρ) ≤
                    Real.exp (-C_exp * (N : ℝ) ^ ρ) := by
                  have := Real.exp_pos (-C_exp * (N : ℝ) ^ ρ); linarith
                gcongr
            _ = Real.exp ((Real.log c_iw_max - C_exp + C_mod) * (N : ℝ) ^ ρ) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hiw1 := hIW_bd (l - V.card) hk_mem ps' (R := 2 * r) (by positivity) hR_mod
          (m := smoothBump d r) (A := C_sb)
          (continuous_smoothBump d r).aestronglyMeasurable
          ⟨1, norm_smoothBump_le_one d r⟩
          (fun ξ hξ ↦ smoothBump_eq_zero hr (by
            by_contra hall; push Not at hall
            exact hξ fun i _ ↦ abs_le.mp (hall i).le))
          (fun q' hq' F hFc hFi hFh ↦ by
            have hq'1 : 1 ≤ q' := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
              rcases hq' with rfl | rfl
              · exact (hq₀ (l - V.card) hk_mem).le
              · exact ((hq₀ (l - V.card) hk_mem).trans_le (hq₀₁ (l - V.card) hk_mem)).le
            have hq't : q' ≠ ⊤ := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
              rcases hq' with rfl | rfl
              · exact ne_top_of_le_ne_top (hq₁ (l - V.card) hk_mem) (hq₀₁ (l - V.card) hk_mem)
              · exact hq₁ (l - V.card) hk_mem
            have hsb : smoothBump d r = anisoSmoothBump d (fun _ ↦ r) :=
              funext fun ξ ↦ (anisoSmoothBump_const d r ξ).symm
            rw [hsb]
            exact hC_sb hq'1 hq't (fun _ ↦ hr) F hFc hFi hFh)
          hg
        have hC_le : C_iw (l - V.card) hk_mem ≤ C_iw_max :=
          Finset.le_sup (f := fun k : {x // x ∈ Finset.range (l + 1)} ↦ C_iw k.1 k.2)
            (Finset.mem_attach _ ⟨l - V.card, hk_mem⟩)
        exact hiw1.trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr (mul_le_mul' hC_le le_rfl)) _)
      calc eLpNorm (fun n ↦ ∑ W ∈ V.powerset.attach, (-1 : ℂ) ^ (V.card - W.1.card) *
              discMult (multiFreqMult (layerFreqs d (subPrimeSystem ps V W.1 hVP
                (Finset.mem_powerset.mp W.2)) (l - V.card)) (smoothBump d r)) g n)
              q Measure.count
          ≤ ∑ W ∈ V.powerset.attach, eLpNorm (fun n ↦ (-1 : ℂ) ^ (V.card - W.1.card) *
              discMult (multiFreqMult (layerFreqs d (subPrimeSystem ps V W.1 hVP
                (Finset.mem_powerset.mp W.2)) (l - V.card)) (smoothBump d r)) g n)
              q Measure.count := eLpNorm_finset_sum_le_count hq1.le _ _
        _ ≤ ∑ _W ∈ V.powerset.attach, ((C_iw_max * C_sb : ℝ≥0) : ℝ≥0∞) *
              eLpNorm g q Measure.count := Finset.sum_le_sum fun W hW ↦ hW_bd W hW
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ l * (C_iw_max : ℝ) * (C_sb : ℝ)) *
              eLpNorm g q Measure.count := by
            rw [Finset.sum_const, Finset.card_attach, Finset.card_powerset, nsmul_eq_mul,
              ← mul_assoc]
            refine mul_le_mul_left ?_ _
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            push_cast
            have hpow : (2 : ℝ) ^ V.card ≤ (2 : ℝ) ^ l :=
              pow_le_pow_right₀ (by norm_num) hVl
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hpow (by positivity)
    -- Step B: Rewrite the double sum over `(S₁, θ)` as a weighted sum over `layerUnionWith`
    have hdisj_S₁ : (((ps.P \ V).powersetCard (l - V.card) : Set (Finset ℕ))).PairwiseDisjoint
        (fun S₁ ↦ blockFreqs d ps (S₁ ∪ V)) := by
      intro S₁ h₁ S₂ h₂ hne
      have h₁P : S₁ ⊆ ps.P \ V := (Finset.mem_powersetCard.mp h₁).1
      have h₂P : S₂ ⊆ ps.P \ V := (Finset.mem_powersetCard.mp h₂).1
      refine disjoint_blockFreqs (Finset.union_subset (h₁P.trans Finset.sdiff_subset) hVP)
        (Finset.union_subset (h₂P.trans Finset.sdiff_subset) hVP) fun heq ↦ hne ?_
      ext p
      have hmem := Finset.ext_iff.mp heq p
      simp only [Finset.mem_union] at hmem
      constructor <;> intro hp
      · have hpV : p ∉ V := (Finset.mem_sdiff.mp (h₁P hp)).2
        exact (hmem.mp (Or.inl hp)).resolve_right hpV
      · have hpV : p ∉ V := (Finset.mem_sdiff.mp (h₂P hp)).2
        exact (hmem.mpr (Or.inl hp)).resolve_right hpV
    let cLU : (Fin d → ℚ) → ℂ := fun θ ↦
      roughAvgMult d ps.Q₀ m ((∏ p ∈ suppPrimes ps.P θ, ps.q p) / m) (fun i ↦ (θ i : ℝ))
    have hsum_eq : ∀ ξ : Fin d → ℝ,
        (∑ S₁ ∈ (ps.P \ V).powersetCard (l - V.card),
          ∑ θ ∈ blockFreqs d ps (S₁ ∪ V),
            roughAvgMult d ps.Q₀ m ((∏ p ∈ S₁ ∪ V, ps.q p) / m) (fun i ↦ (θ i : ℝ)) * ψ θ ξ) =
        ∑ θ ∈ layerUnionWith d ps l V, cLU θ * ψ θ ξ := fun ξ ↦ by
      have hLU_eq : ∑ θ ∈ layerUnionWith d ps l V, cLU θ * ψ θ ξ =
          ∑ S₁ ∈ (ps.P \ V).powersetCard (l - V.card),
            ∑ θ ∈ blockFreqs d ps (S₁ ∪ V), cLU θ * ψ θ ξ := by
        change ∑ θ ∈ ((ps.P \ V).powersetCard (l - V.card)).biUnion
            (fun S₁ ↦ blockFreqs d ps (S₁ ∪ V)), cLU θ * ψ θ ξ = _
        exact Finset.sum_biUnion hdisj_S₁
      rw [hLU_eq]
      refine Finset.sum_congr rfl fun S₁ hS₁ ↦ Finset.sum_congr rfl fun θ hθ ↦ ?_
      have hS₁VP : S₁ ∪ V ⊆ ps.P :=
        Finset.union_subset ((Finset.mem_powersetCard.mp hS₁).1.trans Finset.sdiff_subset) hVP
      have hsupp : suppPrimes ps.P θ = S₁ ∪ V := ((mem_blockFreqs hS₁VP).mp hθ).2
      dsimp only [cLU]; rw [hsupp]
    simp_rw [hsum_eq]
    -- Step C: Apply `eLpNorm_discMult_weighted_roughAvg_le`
    let δ : ℝ := 2 * Real.exp (-((C_card : ℝ) + 1) * (N : ℝ) ^ ρ)
    have hLU_sub_iw : layerUnionWith d ps l V ⊆ iwSet d N ρ := by
      intro θ hθ
      change θ ∈ ((ps.P \ V).powersetCard (l - V.card)).biUnion
        (fun S₁ ↦ blockFreqs d ps (S₁ ∪ V)) at hθ
      obtain ⟨S₁, hS₁, hθS₁⟩ := Finset.mem_biUnion.mp hθ
      have hS₁_sub : S₁ ⊆ ps.P \ V := (Finset.mem_powersetCard.mp hS₁).1
      have hS₁_card : S₁.card = l - V.card := (Finset.mem_powersetCard.mp hS₁).2
      have hdisj : Disjoint S₁ V :=
        Finset.disjoint_left.mpr fun p hpS₁ hpV ↦ (Finset.mem_sdiff.mp (hS₁_sub hpS₁)).2 hpV
      have hcard_eq : (S₁ ∪ V).card = l := by
        rw [Finset.card_union_of_disjoint hdisj, hS₁_card]; omega
      change θ ∈ (Finset.range (iwMaxLayer ρ + 1)).biUnion (iwLayer d N ρ)
      refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr (by omega), ?_⟩
      change θ ∈ ((largePrimes N ρ).powersetCard l).biUnion (blockFreqs d (iwPrimeSystem N ρ))
      exact Finset.mem_biUnion.mpr ⟨S₁ ∪ V, Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset (hS₁_sub.trans Finset.sdiff_subset) hVP, hcard_eq⟩, hθS₁⟩
    have hErr_LU : ∀ θ ∈ layerUnionWith d ps l V, ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
        eLpNorm (discMult (fun ξ ↦ (roughAvgMult d ps.Q₀ m K ξ - cLU θ) *
            periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) g) q Measure.count ≤
          ENNReal.ofReal ((C_err : ℝ) * (δ + r * (d : ℝ) * ((m * K * ps.Q₀ : ℕ) : ℝ) ^ d)) *
            eLpNorm g q Measure.count := fun θ hθ g hg ↦ by
      change θ ∈ ((ps.P \ V).powersetCard (l - V.card)).biUnion
        (fun S₁ ↦ blockFreqs d ps (S₁ ∪ V)) at hθ
      obtain ⟨S₁, hS₁, hθS₁⟩ := Finset.mem_biUnion.mp hθ
      have hS₁_sub : S₁ ⊆ ps.P \ V := (Finset.mem_powersetCard.mp hS₁).1
      have hS₁_card : S₁.card = l - V.card := (Finset.mem_powersetCard.mp hS₁).2
      have hdisj : Disjoint S₁ V :=
        Finset.disjoint_left.mpr fun p hpS₁ hpV ↦ (Finset.mem_sdiff.mp (hS₁_sub hpS₁)).2 hpV
      set S : Finset ℕ := S₁ ∪ V
      have hSP : S ⊆ ps.P := Finset.union_subset (hS₁_sub.trans Finset.sdiff_subset) hVP
      have hScard : S.card = l := by
        dsimp only [S]; rw [Finset.card_union_of_disjoint hdisj, hS₁_card]; omega
      have hsupp : suppPrimes ps.P θ = S := ((mem_blockFreqs hSP).mp hθS₁).2
      have hm_dvd : m ∣ ∏ p ∈ S, ps.q p := by
        have hTS : T ⊆ S := Finset.subset_union_left.trans Finset.subset_union_right
        exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ps.prime_dvd_q (hTP hp)).trans
          (Finset.prod_dvd_prod_of_subset T S ps.q hTS)
      set M_S : ℕ := (∏ p ∈ S, ps.q p) / m
      have hM_mul : m * M_S = ∏ p ∈ S, ps.q p := Nat.mul_div_cancel' hm_dvd
      have hM_pos : 1 ≤ M_S := by
        have hprod_pos : 0 < ∏ p ∈ S, ps.q p := Finset.prod_pos fun p hp ↦ ps.q_pos (hSP hp)
        exact Nat.pos_of_ne_zero fun hM0 ↦ by
          rw [hM0, mul_zero] at hM_mul; exact hprod_pos.ne' hM_mul.symm
      have hdvd : qDen θ ∣ m * M_S * ps.Q₀ := by
        have hbm : m * M_S * ps.Q₀ = ps.blockMod S := by
          rw [hM_mul, mul_comm]; rfl
        rw [hbm]; exact qDen_dvd_blockMod_of_mem_blockFreqs ps hSP hθS₁
      have hM_le : (M_S : ℝ) ≤ Real.exp (C_mod * (N : ℝ) ^ ρ) := by
        have hM_le_bm : M_S ≤ ps.blockMod S := by
          have h1 : M_S ≤ m * M_S := Nat.le_mul_of_pos_left M_S hm_pos
          have h2 : m * M_S ≤ ps.Q₀ * (∏ p ∈ S, ps.q p) := by
            rw [hM_mul]; exact Nat.le_mul_of_pos_left _ ps.hQ₀
          exact h1.trans h2
        have hSc_le : S.card ≤ (K_iw_max + 1) * l := by
          rw [hScard]; exact Nat.le_mul_of_pos_left l (Nat.succ_pos _)
        exact (Nat.cast_le.mpr hM_le_bm).trans (hMod N hN S hSP hSc_le)
      have hdiff_le : ‖roughAvgMult d ps.Q₀ m K (fun i ↦ (θ i : ℝ)) - cLU θ‖ ≤ δ := by
        have hc_eq : cLU θ = roughAvgMult d ps.Q₀ m M_S (fun i ↦ (θ i : ℝ)) := by
          dsimp only [cLU, M_S]; rw [hsupp]
        rw [hc_eq]
        refine (norm_roughAvgMult_sub_period_le hpsQ₀_pos hM_pos hK1 hdvd).trans ?_
        calc 2 * (M_S : ℝ) / (K : ℝ)
            ≤ 2 * Real.exp (C_mod * (N : ℝ) ^ ρ) / Real.exp (A_K * (N : ℝ) ^ ρ) :=
              div_le_div₀ (by positivity) (by gcongr) (Real.exp_pos _) hK_ge
          _ = δ := by
              rw [mul_div_assoc, ← Real.exp_sub]; dsimp only [δ, A_K]; congr 2; ring
      refine (hC_err hq1.le hqt hr hr4 hpsQ₀_pos hK1 (fun i ↦ (θ i : ℝ)) (cLU θ) g hg).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      gcongr
    have hmain := eLpNorm_discMult_weighted_roughAvg_le hq1.le hqt hpsQ₀_pos hK1 hr hr4
      (layerUnionWith d ps l V) cLU (by positivity) (NNReal.coe_nonneg _) (by positivity)
      hErr_LU hLU_iw hf
    refine hmain.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hcard_LU : ((layerUnionWith d ps l V).card : ℝ) ≤
        Real.exp ((C_card : ℝ) * (N : ℝ) ^ ρ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hLU_sub_iw)).trans (hCard N hN)
    have hcard_δ : ((layerUnionWith d ps l V).card : ℝ) * δ ≤ 2 := by
      calc ((layerUnionWith d ps l V).card : ℝ) * δ
          ≤ Real.exp ((C_card : ℝ) * (N : ℝ) ^ ρ) *
              (2 * Real.exp (-((C_card : ℝ) + 1) * (N : ℝ) ^ ρ)) :=
            mul_le_mul hcard_LU le_rfl (by positivity) (Real.exp_pos _).le
        _ = 2 * Real.exp (-(N : ℝ) ^ ρ) := by
            rw [← mul_assoc, mul_comm (Real.exp _) 2, mul_assoc, ← Real.exp_add]
            congr 2; ring
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (by norm_num)
        _ = 2 := mul_one 2
    have hcard_r : ((layerUnionWith d ps l V).card : ℝ) *
        (r * (d : ℝ) * ((m * K * ps.Q₀ : ℕ) : ℝ) ^ d) ≤ (d : ℝ) * (2 : ℝ) ^ d := by
      have hprod_le : ((m * K * ps.Q₀ : ℕ) : ℝ) ≤
          2 * Real.exp ((A_K + 2 * C_mod) * (N : ℝ) ^ ρ) := by
        rw [Nat.cast_mul, Nat.cast_mul]
        calc (m : ℝ) * (K : ℝ) * (ps.Q₀ : ℝ)
            ≤ Real.exp (C_mod * (N : ℝ) ^ ρ) * (2 * Real.exp (A_K * (N : ℝ) ^ ρ)) *
                Real.exp (C_mod * (N : ℝ) ^ ρ) := by gcongr
          _ = 2 * Real.exp ((A_K + 2 * C_mod) * (N : ℝ) ^ ρ) := by
              rw [show Real.exp (C_mod * (N : ℝ) ^ ρ) * (2 * Real.exp (A_K * (N : ℝ) ^ ρ)) *
                  Real.exp (C_mod * (N : ℝ) ^ ρ) =
                2 * (Real.exp (C_mod * (N : ℝ) ^ ρ) * Real.exp (A_K * (N : ℝ) ^ ρ) *
                  Real.exp (C_mod * (N : ℝ) ^ ρ)) by ring, ← Real.exp_add, ← Real.exp_add]
              congr 2; ring
      have hpow_le : ((m * K * ps.Q₀ : ℕ) : ℝ) ^ d ≤
          (2 : ℝ) ^ d * Real.exp ((d : ℝ) * (A_K + 2 * C_mod) * (N : ℝ) ^ ρ) := by
        calc ((m * K * ps.Q₀ : ℕ) : ℝ) ^ d
            ≤ (2 * Real.exp ((A_K + 2 * C_mod) * (N : ℝ) ^ ρ)) ^ d :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hprod_le d
          _ = (2 : ℝ) ^ d * Real.exp ((d : ℝ) * (A_K + 2 * C_mod) * (N : ℝ) ^ ρ) := by
              rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      have hCexp_ge : (C_card : ℝ) + (d : ℝ) * (A_K + 2 * C_mod) + 1 ≤ C_exp := le_max_right _ _
      have hexp_prod : Real.exp ((C_card : ℝ) * (N : ℝ) ^ ρ) *
          Real.exp (-C_exp * (N : ℝ) ^ ρ) *
          Real.exp ((d : ℝ) * (A_K + 2 * C_mod) * (N : ℝ) ^ ρ) ≤ 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      calc ((layerUnionWith d ps l V).card : ℝ) *
              (r * (d : ℝ) * ((m * K * ps.Q₀ : ℕ) : ℝ) ^ d)
          ≤ Real.exp ((C_card : ℝ) * (N : ℝ) ^ ρ) *
              (((1 / 4) * Real.exp (-C_exp * (N : ℝ) ^ ρ)) * (d : ℝ) *
                ((2 : ℝ) ^ d * Real.exp ((d : ℝ) * (A_K + 2 * C_mod) * (N : ℝ) ^ ρ))) := by
            gcongr
        _ = ((1 / 4) * (d : ℝ) * (2 : ℝ) ^ d) *
              (Real.exp ((C_card : ℝ) * (N : ℝ) ^ ρ) * Real.exp (-C_exp * (N : ℝ) ^ ρ) *
                Real.exp ((d : ℝ) * (A_K + 2 * C_mod) * (N : ℝ) ^ ρ)) := by ring
        _ ≤ ((1 / 4) * (d : ℝ) * (2 : ℝ) ^ d) * 1 := by gcongr
        _ ≤ (d : ℝ) * (2 : ℝ) ^ d := by
            have : 0 ≤ (d : ℝ) * (2 : ℝ) ^ d := by positivity
            linarith
    have hmul_le : ((layerUnionWith d ps l V).card : ℝ) * (C_err : ℝ) *
        (δ + r * (d : ℝ) * ((m * K * ps.Q₀ : ℕ) : ℝ) ^ d) ≤
        (C_err : ℝ) * (2 + (d : ℝ) * (2 : ℝ) ^ d) := by
      have hrw : ((layerUnionWith d ps l V).card : ℝ) * (C_err : ℝ) *
          (δ + r * (d : ℝ) * ((m * K * ps.Q₀ : ℕ) : ℝ) ^ d) =
          (C_err : ℝ) * (((layerUnionWith d ps l V).card : ℝ) * δ +
            ((layerUnionWith d ps l V).card : ℝ) *
              (r * (d : ℝ) * ((m * K * ps.Q₀ : ℕ) : ℝ) ^ d)) := by ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_left (add_le_add hcard_δ hcard_r) (NNReal.coe_nonneg _)
    dsimp only [C_unit]; linarith
  -- Sum over `(T, U)` using `sum_layerFreqs_arithGaussAt_true` and `sum_disjoint_prime_inv_le`
  let FT : Finset (Finset ℕ) := ps.P.powerset.filter (fun T ↦ T.card ≤ l)
  let FU : Finset ℕ → Finset (Finset ℕ) := fun T ↦
    (ps.P \ T).powerset.filter (fun U ↦ T.card + U.card ≤ l)
  let wTU : Finset ℕ → Finset ℕ → ℂ := fun T U ↦
    (-1 : ℂ) ^ T.card * ∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℂ)⁻¹)
  let mTU : Finset ℕ → Finset ℕ → (Fin d → ℝ) → ℂ := fun T U ξ ↦
    ∑ S₁ ∈ (ps.P \ (T ∪ U)).powersetCard (l - (T ∪ U).card),
      ∑ θ ∈ blockFreqs d ps (S₁ ∪ (T ∪ U)),
        roughAvgMult d ps.Q₀ (∏ p ∈ T, p)
          ((∏ p ∈ S₁ ∪ (T ∪ U), ps.q p) / (∏ p ∈ T, p)) (fun i ↦ (θ i : ℝ)) * ψ θ ξ
  have hmTU_props : ∀ T U, AEStronglyMeasurable (mTU T U) (volume.restrict (unitCube d)) ∧
      ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖mTU T U ξ‖ ≤ B := fun T U ↦ by
    let idx := (ps.P \ (T ∪ U)).powersetCard (l - (T ∪ U).card)
    have hS : ∀ S₁ ∈ idx,
        AEStronglyMeasurable (fun ξ ↦ ∑ θ ∈ blockFreqs d ps (S₁ ∪ (T ∪ U)),
          roughAvgMult d ps.Q₀ (∏ p ∈ T, p)
            ((∏ p ∈ S₁ ∪ (T ∪ U), ps.q p) / (∏ p ∈ T, p)) (fun i ↦ (θ i : ℝ)) * ψ θ ξ)
          (volume.restrict (unitCube d)) ∧
        ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
          ‖∑ θ ∈ blockFreqs d ps (S₁ ∪ (T ∪ U)),
            roughAvgMult d ps.Q₀ (∏ p ∈ T, p)
              ((∏ p ∈ S₁ ∪ (T ∪ U), ps.q p) / (∏ p ∈ T, p)) (fun i ↦ (θ i : ℝ)) * ψ θ ξ‖ ≤ B :=
      fun S₁ _ ↦ weighted_smoothBump_unitCube_props _ _ hr hr4
    choose hBv hBae using fun S₁ : idx ↦ (hS S₁.1 S₁.2).2
    refine ⟨Finset.aestronglyMeasurable_fun_sum idx fun S₁ hS₁ ↦ (hS S₁ hS₁).1,
      ∑ S₁ ∈ idx.attach, hBv S₁, ?_⟩
    have hall := (ae_ball_iff (Finset.countable_toSet idx.attach)).mpr fun S₁ _ ↦ hBae S₁
    filter_upwards [hall] with ξ hξ
    dsimp only [mTU]
    rw [← Finset.sum_attach idx]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun S₁ hS₁ ↦ hξ S₁ hS₁)
  have hT_props : ∀ T ∈ FT,
      AEStronglyMeasurable (fun ξ ↦ ∑ U ∈ FU T, wTU T U * mTU T U ξ)
        (volume.restrict (unitCube d)) ∧
      ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖∑ U ∈ FU T, wTU T U * mTU T U ξ‖ ≤ B :=
    fun T _ ↦ by
      have hU : ∀ U ∈ FU T,
          AEStronglyMeasurable (fun ξ ↦ wTU T U * mTU T U ξ) (volume.restrict (unitCube d)) ∧
          ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)), ‖wTU T U * mTU T U ξ‖ ≤ B := fun U _ ↦ by
        obtain ⟨hm, B, hB⟩ := hmTU_props T U
        refine ⟨hm.const_mul _, ‖wTU T U‖ * B, ?_⟩
        filter_upwards [hB] with ξ hξ
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left hξ (norm_nonneg _)
      choose hBv hBae using fun U : FU T ↦ (hU U.1 U.2).2
      refine ⟨Finset.aestronglyMeasurable_fun_sum (FU T) fun U hU' ↦ (hU U hU').1,
        ∑ U ∈ (FU T).attach, hBv U, ?_⟩
      have hall := (ae_ball_iff (Finset.countable_toSet (FU T).attach)).mpr fun U _ ↦ hBae U
      filter_upwards [hall] with ξ hξ
      rw [← Finset.sum_attach (FU T)]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun U hU' ↦ hξ U hU')
  have hsplit_sym : (fun ξ ↦ ∑ θ ∈ iwLayer d N ρ l, arithGaussAt d true θ * ψ θ ξ) =
      fun ξ ↦ ∑ T ∈ FT, ∑ U ∈ FU T, wTU T U * mTU T U ξ := funext fun ξ ↦ by
    rw [iwLayer_eq_layerFreqs]
    exact sum_layerFreqs_arithGaussAt_true ps l (fun θ ↦ ψ θ ξ)
  have hdisc_split : discMult (fun ξ ↦ ∑ θ ∈ iwLayer d N ρ l, arithGaussAt d true θ * ψ θ ξ) f =
      fun n ↦ ∑ T ∈ FT, ∑ U ∈ FU T, wTU T U * discMult (mTU T U) f n := by
    ext n
    rw [hsplit_sym, discMult_finset_sum_mult FT _ (fun T hT ↦ (hT_props T hT).1)
      (fun T hT ↦ (hT_props T hT).2) hf_summ n]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [discMult_finset_sum_mult (FU T) (fun U ξ ↦ wTU T U * mTU T U ξ)
      (fun U _ ↦ (hmTU_props T U).1.const_mul _)
      (fun U _ ↦ by
        obtain ⟨B, hB⟩ := (hmTU_props T U).2
        refine ⟨‖wTU T U‖ * B, ?_⟩
        filter_upwards [hB] with ξ hξ
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left hξ (norm_nonneg _))
      hf_summ n]
    exact Finset.sum_congr rfl fun U _ ↦ discMult_const_mul_mult (wTU T U) (mTU T U) f n
  have hnorm_w : ∀ T U, ‖wTU T U‖ = ∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℝ)⁻¹) := fun T U ↦ by
    dsimp only [wTU]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [norm_inv, Complex.norm_natCast]
  have hP_bds : ∀ p ∈ ps.P, 2 ≤ p ∧ p ≤ N := fun p hp ↦ by
    have hpr : Nat.Prime p := ps.hprime p hp
    have hmem : p ∈ largePrimes N ρ := hp
    have hleN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
    exact ⟨hpr.two_le, hleN⟩
  have hsum_inv := sum_disjoint_prime_inv_le (P := ps.P) (N := N) (l := l) hN hP_bds
  rw [hdisc_split]
  calc eLpNorm (fun n ↦ ∑ T ∈ FT, ∑ U ∈ FU T, wTU T U * discMult (mTU T U) f n) q Measure.count
      ≤ ∑ T ∈ FT, eLpNorm (fun n ↦ ∑ U ∈ FU T, wTU T U * discMult (mTU T U) f n)
          q Measure.count := eLpNorm_finset_sum_le_count hq1.le FT _
    _ ≤ ∑ T ∈ FT, ∑ U ∈ FU T, eLpNorm (fun n ↦ wTU T U * discMult (mTU T U) f n)
          q Measure.count := Finset.sum_le_sum fun T _ ↦ eLpNorm_finset_sum_le_count hq1.le (FU T) _
    _ ≤ ∑ T ∈ FT, ∑ U ∈ FU T,
          (ENNReal.ofReal (∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℝ)⁻¹)) * ENNReal.ofReal C_unit) *
            eLpNorm f q Measure.count := by
        refine Finset.sum_le_sum fun T hT ↦ Finset.sum_le_sum fun U hU ↦ ?_
        have hsmul : (fun n ↦ wTU T U * discMult (mTU T U) f n) = wTU T U • discMult (mTU T U) f :=
          rfl
        rw [hsmul, eLpNorm_const_smul, ← ofReal_norm, hnorm_w T U, mul_assoc]
        exact mul_le_mul_right (hTU_bd T hT U hU) _
    _ = (∑ T ∈ FT, ∑ U ∈ FU T,
          ENNReal.ofReal ((∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℝ)⁻¹)) * C_unit)) *
          eLpNorm f q Measure.count := by
        simp_rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦
          inv_nonneg.mpr (Nat.cast_nonneg _)), ← Finset.sum_mul]
    _ ≤ ENNReal.ofReal (C_tot * (1 + 2 * (1 + Real.log (N : ℝ))) ^ l) *
          eLpNorm f q Measure.count := by
        refine mul_le_mul_left ?_ _
        have htoReal : ∑ T ∈ FT, ∑ U ∈ FU T,
              ENNReal.ofReal ((∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℝ)⁻¹)) * C_unit) =
            ENNReal.ofReal ((∑ T ∈ FT, ∑ U ∈ FU T,
              ∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℝ)⁻¹)) * C_unit) := by
          rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun T _ ↦
            mul_nonneg (Finset.sum_nonneg fun U _ ↦
              Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) (by positivity))]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun U _ ↦
            mul_nonneg (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
              (by positivity))]
        rw [htoReal]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (∑ T ∈ FT, ∑ U ∈ FU T, ∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℝ)⁻¹)) * C_unit
            ≤ (((l + 1 : ℕ) : ℝ) * (1 + 2 * (1 + Real.log (N : ℝ))) ^ l) * C_unit :=
              mul_le_mul_of_nonneg_right hsum_inv (by positivity)
          _ = C_tot * (1 + 2 * (1 + Real.log (N : ℝ))) ^ l := by dsimp only [C_tot]; ring

private lemma exists_eLpNorm_iwSet_gauss_true_le (d : ℕ) {q : ℝ≥0∞} (hq1 : 1 < q) (hqt : q ≠ ⊤)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (C C_exp : ℝ), 0 < C ∧ 0 < C_exp ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (r : ℝ), 0 < r → r ≤ (1 / 4) * Real.exp (-C_exp * (N : ℝ) ^ ρ) →
        ∀ (f : (Fin d → ℤ) → ℂ), f.support.Finite →
          eLpNorm (discMult (fun ξ ↦ ∑ θ ∈ iwSet d N ρ, arithGaussAt d true θ *
              periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f) q Measure.count ≤
            ENNReal.ofReal (C * (1 + 2 * (1 + Real.log (N : ℝ))) ^ iwMaxLayer ρ) *
              eLpNorm f q Measure.count := by
  let D : ℕ := iwMaxLayer ρ
  have hL : ∀ l ∈ Finset.range (D + 1),
      ∃ (C C_exp : ℝ), 0 < C ∧ 0 < C_exp ∧
        ∀ (N : ℕ), 1 ≤ N → ∀ (r : ℝ), 0 < r → r ≤ (1 / 4) * Real.exp (-C_exp * (N : ℝ) ^ ρ) →
          ∀ (f : (Fin d → ℤ) → ℂ), f.support.Finite →
            eLpNorm (discMult (fun ξ ↦ ∑ θ ∈ iwLayer d N ρ l, arithGaussAt d true θ *
                periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f) q Measure.count ≤
              ENNReal.ofReal (C * (1 + 2 * (1 + Real.log (N : ℝ))) ^ l) *
                eLpNorm f q Measure.count := fun l hl ↦
    exists_eLpNorm_iwLayer_gauss_true_le d l hq1 hqt hρ
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  choose Cl Cexl hCl hCexl hbdl using hL
  let C_tot : ℝ := (∑ l ∈ (Finset.range (D + 1)).attach, Cl l.1 l.2) + 1
  let C_exp : ℝ := (((Finset.range (D + 1)).attach.sup fun l ↦
    (⟨Cexl l.1 l.2, (hCexl l.1 l.2).le⟩ : ℝ≥0)) : ℝ≥0) + 1
  have hC_tot_pos : 0 < C_tot :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun l _ ↦ (hCl l.1 l.2).le) zero_lt_one
  refine ⟨C_tot, C_exp, hC_tot_pos, by positivity, fun N hN r hr hr_le f hf ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hbase_ge1 : (1 : ℝ) ≤ 1 + 2 * (1 + Real.log (N : ℝ)) := by linarith
  have hr4 : r ≤ 1 / 4 := hr_le.trans (by
    have h1 : Real.exp (-C_exp * (N : ℝ) ^ ρ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ C_exp * (N : ℝ) ^ ρ := by positivity
        linarith)
    linarith)
  have hf_summ : Summable fun n : Fin d → ℤ ↦ ‖f n‖ :=
    summable_of_ne_finset_zero (s := hf.toFinset) fun n hn ↦ by
      rw [Function.notMem_support.mp (mt hf.mem_toFinset.mpr hn), norm_zero]
  let ψ : (Fin d → ℚ) → (Fin d → ℝ) → ℂ := fun θ ξ ↦
    periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))
  have hsym : (fun ξ ↦ ∑ θ ∈ iwSet d N ρ, arithGaussAt d true θ * ψ θ ξ) =
      fun ξ ↦ ∑ l ∈ Finset.range (D + 1), ∑ θ ∈ iwLayer d N ρ l, arithGaussAt d true θ * ψ θ ξ := by
    ext ξ
    change ∑ θ ∈ (Finset.range (D + 1)).biUnion (iwLayer d N ρ), _ = _
    exact Finset.sum_biUnion (pairwiseDisjoint_iwLayer d N ρ)
  have hdisc : discMult (fun ξ ↦ ∑ θ ∈ iwSet d N ρ, arithGaussAt d true θ * ψ θ ξ) f =
      fun n ↦ ∑ l ∈ Finset.range (D + 1),
        discMult (fun ξ ↦ ∑ θ ∈ iwLayer d N ρ l, arithGaussAt d true θ * ψ θ ξ) f n := by
    ext n
    have hlp : ∀ l, AEStronglyMeasurable (fun ξ ↦ ∑ θ ∈ iwLayer d N ρ l,
          arithGaussAt d true θ * ψ θ ξ) (volume.restrict (unitCube d)) ∧
        ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
          ‖∑ θ ∈ iwLayer d N ρ l, arithGaussAt d true θ * ψ θ ξ‖ ≤ B := fun l ↦
      weighted_smoothBump_unitCube_props (iwLayer d N ρ l) (arithGaussAt d true) hr hr4
    rw [hsym, discMult_finset_sum_mult (Finset.range (D + 1)) _
      (fun l _ ↦ (hlp l).1) (fun l _ ↦ (hlp l).2) hf_summ n]
  rw [hdisc]
  calc eLpNorm (fun n ↦ ∑ l ∈ Finset.range (D + 1),
          discMult (fun ξ ↦ ∑ θ ∈ iwLayer d N ρ l, arithGaussAt d true θ * ψ θ ξ) f n)
          q Measure.count
      ≤ ∑ l ∈ Finset.range (D + 1),
          eLpNorm (discMult (fun ξ ↦ ∑ θ ∈ iwLayer d N ρ l, arithGaussAt d true θ * ψ θ ξ) f)
            q Measure.count := eLpNorm_finset_sum_le_count hq1.le _ _
    _ = ∑ l ∈ (Finset.range (D + 1)).attach,
          eLpNorm (discMult (fun ξ ↦ ∑ θ ∈ iwLayer d N ρ l.1, arithGaussAt d true θ * ψ θ ξ) f)
            q Measure.count := (Finset.sum_attach _ _).symm
    _ ≤ ∑ l ∈ (Finset.range (D + 1)).attach,
          ENNReal.ofReal (Cl l.1 l.2 * (1 + 2 * (1 + Real.log (N : ℝ))) ^ D) *
            eLpNorm f q Measure.count := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hCex_le : Cexl l.1 l.2 ≤ C_exp := by
          have hsup : (⟨Cexl l.1 l.2, (hCexl l.1 l.2).le⟩ : ℝ≥0) ≤
              (Finset.range (D + 1)).attach.sup fun j ↦
                (⟨Cexl j.1 j.2, (hCexl j.1 j.2).le⟩ : ℝ≥0) :=
            Finset.le_sup (f := fun j : {x // x ∈ Finset.range (D + 1)} ↦
              (⟨Cexl j.1 j.2, (hCexl j.1 j.2).le⟩ : ℝ≥0)) (Finset.mem_attach _ l)
          have hreal : Cexl l.1 l.2 ≤ (((Finset.range (D + 1)).attach.sup fun j ↦
              (⟨Cexl j.1 j.2, (hCexl j.1 j.2).le⟩ : ℝ≥0)) : ℝ≥0) := by exact_mod_cast hsup
          dsimp only [C_exp]; linarith
        have hrl : r ≤ (1 / 4) * Real.exp (-Cexl l.1 l.2 * (N : ℝ) ^ ρ) :=
          hr_le.trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by
              have : 0 ≤ (N : ℝ) ^ ρ := by positivity
              nlinarith)) (by norm_num))
        refine (hbdl l.1 l.2 N hN r hr hrl f hf).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        have hlD : l.1 ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp l.2)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase_ge1 hlD) (hCl l.1 l.2).le
    _ ≤ ENNReal.ofReal (C_tot * (1 + 2 * (1 + Real.log (N : ℝ))) ^ D) *
          eLpNorm f q Measure.count := by
        rw [← Finset.sum_mul]
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_sum_of_nonneg fun l _ ↦ mul_nonneg (hCl l.1 l.2).le (by positivity),
          ← Finset.sum_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_nn : 0 ≤ (1 + 2 * (1 + Real.log (N : ℝ))) ^ D := by positivity
        dsimp only [C_tot]; nlinarith

/-! ### 4. Unified Shell Gauss Multiplier Theorem via Interpolation -/

/-- **Unified exponentially decaying $\ell^p$ bound for `shellGaussMult`**:
for every $d \ge 1$, `isPrime : Bool`, $1 < p < \infty$, and $\rho > 0$, there exist
constants $C, C_{\exp}, c_p > 0$ such that for every shell $s \in \mathbb{N}$ and **every**
radius $0 < r \le \frac{1}{4} e^{-C_{\exp} (2^s)^\rho}$,
$$\|\mathrm{discMult}(\mathrm{shellGaussMult}_{d, \mathrm{isPrime}, \rho, s, r})\, f\|_{\ell^p}
  \le C \cdot 2^{-c_p s} \|f\|_{\ell^p}.$$ -/
theorem exists_eLpNorm_shellGaussMult_le (d : ℕ) (hd : 1 ≤ d) (isPrime : Bool)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (C C_exp c_p : ℝ), 0 < C ∧ 0 < C_exp ∧ 0 < c_p ∧
      ∀ (s : ℕ) (r : ℝ), 0 < r →
        r ≤ (1 / 4) * Real.exp (-C_exp * ((2 ^ s : ℕ) : ℝ) ^ ρ) →
        ∀ (f : (Fin d → ℤ) → ℂ), f.support.Finite →
          eLpNorm (discMult (shellGaussMult d isPrime ρ s r) f) p Measure.count ≤
            ENNReal.ofReal (C * (2 : ℝ) ^ (-c_p * (s : ℝ))) * eLpNorm f p Measure.count := by
  obtain ⟨q, C_int, θ, hq1, hqt, hC_int, hθ0, hθ1, hinterp⟩ :=
    exists_eLpNorm_interp_two_aux hp hpt
  obtain ⟨C_G, C_q2, σ, hC_G, hC_q2, hσ, hL2⟩ :=
    exists_eLpNorm_shellGaussMult_two_le d hd isPrime hρ
  -- Uniform polynomial-in-`s` `ℓ^q` bound for `shellGaussMult` (valid for both `Bool` cases)
  have hLq_ex : ∃ (C_q C_exp_q : ℝ) (D : ℕ), 0 < C_q ∧ 0 < C_exp_q ∧
      ∀ (s : ℕ) (r : ℝ), 0 < r →
        r ≤ (1 / 4) * Real.exp (-C_exp_q * ((2 ^ s : ℕ) : ℝ) ^ ρ) →
        ∀ (f : (Fin d → ℤ) → ℂ), f.support.Finite →
          eLpNorm (discMult (shellGaussMult d isPrime ρ s r) f) q Measure.count ≤
            ENNReal.ofReal (C_q * ((s : ℝ) + 1) ^ D) * eLpNorm f q Measure.count := by
    cases isPrime with
    | false =>
      obtain ⟨C₀, Ce₀, hC₀, hCe₀, hbd₀⟩ := exists_eLpNorm_iwSet_gauss_false_le d hq1 hqt hρ
      refine ⟨2 * C₀, Ce₀, 0, by positivity, hCe₀, fun s r hr hr_le f hf ↦ ?_⟩
      have h2s_pos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
      have hr4 : r ≤ 1 / 4 := hr_le.trans (by
        have h1 : Real.exp (-Ce₀ * ((2 ^ s : ℕ) : ℝ) ^ ρ) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ Ce₀ * ((2 ^ s : ℕ) : ℝ) ^ ρ := by positivity
            linarith)
        linarith)
      have hf_summ : Summable fun n : Fin d → ℤ ↦ ‖f n‖ :=
        summable_of_ne_finset_zero (s := hf.toFinset) fun n hn ↦ by
          rw [Function.notMem_support.mp (mt hf.mem_toFinset.mpr hn), norm_zero]
      cases s with
      | zero =>
        have hsym : shellGaussMult d false ρ 0 r = fun ξ ↦
            ∑ θ ∈ iwSet d 1 ρ, arithGaussAt d false θ *
              periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)) := by
          ext ξ; rw [shellGaussMult_apply, iwShell_zero]
        rw [hsym]
        refine (hbd₀ 1 le_rfl r hr (by simpa using hr_le) f hf).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        simp; linarith
      | succ s' =>
        have hsub : iwSet d (2 ^ s') ρ ⊆ iwSet d (2 ^ (s' + 1)) ρ :=
          iwSet_mono hρ (Nat.one_le_pow s' 2 (by decide))
            (Nat.pow_le_pow_right (by decide) (Nat.le_succ s'))
        have hsym : shellGaussMult d false ρ (s' + 1) r = fun ξ ↦
            (∑ θ ∈ iwSet d (2 ^ (s' + 1)) ρ, arithGaussAt d false θ *
              periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) -
            (∑ θ ∈ iwSet d (2 ^ s') ρ, arithGaussAt d false θ *
              periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) := by
          ext ξ
          rw [shellGaussMult_apply]
          have hsh : iwShell d ρ (s' + 1) = iwSet d (2 ^ (s' + 1)) ρ \ iwSet d (2 ^ s') ρ := rfl
          rw [hsh, Finset.sum_sdiff_eq_sub hsub]
        have hp1 := weighted_smoothBump_unitCube_props (iwSet d (2 ^ (s' + 1)) ρ)
          (arithGaussAt d false) hr hr4
        have hp2 := weighted_smoothBump_unitCube_props (iwSet d (2 ^ s') ρ)
          (arithGaussAt d false) hr hr4
        obtain ⟨B₁, hB₁⟩ := hp1.2
        obtain ⟨B₂, hB₂⟩ := hp2.2
        have hdisc : discMult (shellGaussMult d false ρ (s' + 1) r) f =
            discMult (fun ξ ↦ ∑ θ ∈ iwSet d (2 ^ (s' + 1)) ρ, arithGaussAt d false θ *
              periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f -
            discMult (fun ξ ↦ ∑ θ ∈ iwSet d (2 ^ s') ρ, arithGaussAt d false θ *
              periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f := by
          ext n; rw [hsym, discMult_sub_mult hp1.1 hB₁ hp2.1 hB₂ hf_summ n, Pi.sub_apply]
        have hr_prev : r ≤ (1 / 4) * Real.exp (-Ce₀ * ((2 ^ s' : ℕ) : ℝ) ^ ρ) :=
          hr_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            have hmono : ((2 ^ s' : ℕ) : ℝ) ^ ρ ≤ ((2 ^ (s' + 1) : ℕ) : ℝ) ^ ρ :=
              Real.rpow_le_rpow (Nat.cast_nonneg _)
                (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (Nat.le_succ s'))) hρ.le
            nlinarith)) (by norm_num))
        rw [hdisc]
        have htri := eLpNorm_add_le
          (f := discMult (fun ξ ↦ ∑ θ ∈ iwSet d (2 ^ (s' + 1)) ρ, arithGaussAt d false θ *
            periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f)
          (g := -discMult (fun ξ ↦ ∑ θ ∈ iwSet d (2 ^ s') ρ, arithGaussAt d false θ *
            periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f)
          (μ := Measure.count) hq1.le
        rw [eLpNorm_neg] at htri
        have htri' : eLpNorm (discMult (fun ξ ↦ ∑ θ ∈ iwSet d (2 ^ (s' + 1)) ρ,
              arithGaussAt d false θ * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f -
            discMult (fun ξ ↦ ∑ θ ∈ iwSet d (2 ^ s') ρ, arithGaussAt d false θ *
              periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f) q Measure.count ≤
            ENNReal.ofReal C₀ * eLpNorm f q Measure.count +
              ENNReal.ofReal C₀ * eLpNorm f q Measure.count := by
          simpa [sub_eq_add_neg] using htri.trans (add_le_add
            (hbd₀ (2 ^ (s' + 1)) h2s_pos r hr hr_le f hf)
            (hbd₀ (2 ^ s') (Nat.one_le_pow s' 2 (by decide)) r hr hr_prev f hf))
        refine htri'.trans_eq ?_
        rw [← add_mul, ← ENNReal.ofReal_add hC₀.le hC₀.le]
        simp [two_mul]
    | true =>
      obtain ⟨C₀, Ce₀, hC₀, hCe₀, hbd₀⟩ := exists_eLpNorm_iwSet_gauss_true_le d hq1 hqt hρ
      let D : ℕ := iwMaxLayer ρ
      refine ⟨2 * C₀ * (3 : ℝ) ^ D, Ce₀, D, by positivity, hCe₀, fun s r hr hr_le f hf ↦ ?_⟩
      have h2s_pos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
      have hr4 : r ≤ 1 / 4 := hr_le.trans (by
        have h1 : Real.exp (-Ce₀ * ((2 ^ s : ℕ) : ℝ) ^ ρ) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ Ce₀ * ((2 ^ s : ℕ) : ℝ) ^ ρ := by positivity
            linarith)
        linarith)
      have hf_summ : Summable fun n : Fin d → ℤ ↦ ‖f n‖ :=
        summable_of_ne_finset_zero (s := hf.toFinset) fun n hn ↦ by
          rw [Function.notMem_support.mp (mt hf.mem_toFinset.mpr hn), norm_zero]
      have hlog_bd : ∀ t : ℕ, t ≤ s →
          (1 + 2 * (1 + Real.log (((2 ^ t : ℕ) : ℝ)))) ^ D ≤ (3 : ℝ) ^ D * ((s : ℝ) + 1) ^ D :=
        fun t hts ↦ by
          have hlog2 : Real.log 2 ≤ 1 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hlogt : Real.log (((2 ^ t : ℕ) : ℝ)) = (t : ℝ) * Real.log 2 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          have hbase : 1 + 2 * (1 + Real.log (((2 ^ t : ℕ) : ℝ))) ≤ 3 * ((s : ℝ) + 1) := by
            rw [hlogt]
            have ht_le_s : (t : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hts
            nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
          calc (1 + 2 * (1 + Real.log (((2 ^ t : ℕ) : ℝ)))) ^ D
              ≤ (3 * ((s : ℝ) + 1)) ^ D :=
                pow_le_pow_left₀ (by
                  have : 0 ≤ Real.log (((2 ^ t : ℕ) : ℝ)) :=
                    Real.log_nonneg (by exact_mod_cast Nat.one_le_pow t 2 (by decide))
                  linarith) hbase D
            _ = (3 : ℝ) ^ D * ((s : ℝ) + 1) ^ D := mul_pow _ _ D
      cases s with
      | zero =>
        have hsym : shellGaussMult d true ρ 0 r = fun ξ ↦
            ∑ θ ∈ iwSet d 1 ρ, arithGaussAt d true θ *
              periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)) := by
          ext ξ; rw [shellGaussMult_apply, iwShell_zero]
        rw [hsym]
        refine (hbd₀ 1 le_rfl r hr (by simpa using hr_le) f hf).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        have h0 := hlog_bd 0 le_rfl
        simp only [Nat.pow_zero, Nat.cast_one, Real.log_one, Nat.cast_zero, zero_add, one_pow,
          mul_one] at h0 ⊢
        have h1 : (3 : ℝ) ^ D ≥ 1 := one_le_pow₀ (by norm_num)
        nlinarith
      | succ s' =>
        have hsub : iwSet d (2 ^ s') ρ ⊆ iwSet d (2 ^ (s' + 1)) ρ :=
          iwSet_mono hρ (Nat.one_le_pow s' 2 (by decide))
            (Nat.pow_le_pow_right (by decide) (Nat.le_succ s'))
        have hsym : shellGaussMult d true ρ (s' + 1) r = fun ξ ↦
            (∑ θ ∈ iwSet d (2 ^ (s' + 1)) ρ, arithGaussAt d true θ *
              periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) -
            (∑ θ ∈ iwSet d (2 ^ s') ρ, arithGaussAt d true θ *
              periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) := by
          ext ξ
          rw [shellGaussMult_apply]
          have hsh : iwShell d ρ (s' + 1) = iwSet d (2 ^ (s' + 1)) ρ \ iwSet d (2 ^ s') ρ := rfl
          rw [hsh, Finset.sum_sdiff_eq_sub hsub]
        have hp1 := weighted_smoothBump_unitCube_props (iwSet d (2 ^ (s' + 1)) ρ)
          (arithGaussAt d true) hr hr4
        have hp2 := weighted_smoothBump_unitCube_props (iwSet d (2 ^ s') ρ)
          (arithGaussAt d true) hr hr4
        obtain ⟨B₁, hB₁⟩ := hp1.2
        obtain ⟨B₂, hB₂⟩ := hp2.2
        have hdisc : discMult (shellGaussMult d true ρ (s' + 1) r) f =
            discMult (fun ξ ↦ ∑ θ ∈ iwSet d (2 ^ (s' + 1)) ρ, arithGaussAt d true θ *
              periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f -
            discMult (fun ξ ↦ ∑ θ ∈ iwSet d (2 ^ s') ρ, arithGaussAt d true θ *
              periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f := by
          ext n; rw [hsym, discMult_sub_mult hp1.1 hB₁ hp2.1 hB₂ hf_summ n, Pi.sub_apply]
        have hr_prev : r ≤ (1 / 4) * Real.exp (-Ce₀ * ((2 ^ s' : ℕ) : ℝ) ^ ρ) :=
          hr_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            have hmono : ((2 ^ s' : ℕ) : ℝ) ^ ρ ≤ ((2 ^ (s' + 1) : ℕ) : ℝ) ^ ρ :=
              Real.rpow_le_rpow (Nat.cast_nonneg _)
                (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (Nat.le_succ s'))) hρ.le
            nlinarith)) (by norm_num))
        rw [hdisc]
        have htri := eLpNorm_add_le
          (f := discMult (fun ξ ↦ ∑ θ ∈ iwSet d (2 ^ (s' + 1)) ρ, arithGaussAt d true θ *
            periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f)
          (g := -discMult (fun ξ ↦ ∑ θ ∈ iwSet d (2 ^ s') ρ, arithGaussAt d true θ *
            periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f)
          (μ := Measure.count) hq1.le
        rw [eLpNorm_neg] at htri
        have hbd1 := (hbd₀ (2 ^ (s' + 1)) h2s_pos r hr hr_le f hf).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (hlog_bd (s' + 1) le_rfl) hC₀.le)) _)
        have hbd2 := (hbd₀ (2 ^ s') (Nat.one_le_pow s' 2 (by decide)) r hr hr_prev f hf).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (hlog_bd s' (Nat.le_succ s')) hC₀.le)) _)
        have htri' : eLpNorm (discMult (fun ξ ↦ ∑ θ ∈ iwSet d (2 ^ (s' + 1)) ρ,
              arithGaussAt d true θ * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f -
            discMult (fun ξ ↦ ∑ θ ∈ iwSet d (2 ^ s') ρ, arithGaussAt d true θ *
              periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ))) f) q Measure.count ≤
            ENNReal.ofReal (C₀ * ((3 : ℝ) ^ D * (((s' + 1 : ℕ) : ℝ) + 1) ^ D)) *
              eLpNorm f q Measure.count +
            ENNReal.ofReal (C₀ * ((3 : ℝ) ^ D * (((s' + 1 : ℕ) : ℝ) + 1) ^ D)) *
              eLpNorm f q Measure.count := by
          simpa [sub_eq_add_neg] using htri.trans (add_le_add hbd1 hbd2)
        refine htri'.trans_eq ?_
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring
  obtain ⟨C_q, C_exp_q, D, hC_q, hC_exp_q, hLq⟩ := hLq_ex
  let c_p : ℝ := (σ * θ) / 2
  have hc_p : 0 < c_p := by positivity
  obtain ⟨C_abs, hC_abs, habs⟩ := exists_poly_mul_two_pow_neg_le hc_p D
  let C_final : ℝ := C_int * C_G ^ θ * C_q ^ (1 - θ) * C_abs
  refine ⟨C_final, max C_q2 C_exp_q, c_p, by positivity, lt_of_lt_of_le hC_q2 (le_max_left _ _),
    hc_p, fun s r hr hr_le f hf ↦ ?_⟩
  have hr2 : r ≤ (1 / 4) * Real.exp (-C_q2 * ((2 ^ s : ℕ) : ℝ) ^ ρ) :=
    hr_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have h1 : C_q2 ≤ max C_q2 C_exp_q := le_max_left _ _
      have hnn : 0 ≤ ((2 ^ s : ℕ) : ℝ) ^ ρ := by positivity
      nlinarith)) (by norm_num))
  have hrq : r ≤ (1 / 4) * Real.exp (-C_exp_q * ((2 ^ s : ℕ) : ℝ) ^ ρ) :=
    hr_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have h1 : C_exp_q ≤ max C_q2 C_exp_q := le_max_right _ _
      have hnn : 0 ≤ ((2 ^ s : ℕ) : ℝ) ^ ρ := by positivity
      nlinarith)) (by norm_num))
  have hr4 : r ≤ 1 / 4 := hr2.trans (by
    have h1 : Real.exp (-C_q2 * ((2 ^ s : ℕ) : ℝ) ^ ρ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ C_q2 * ((2 ^ s : ℕ) : ℝ) ^ ρ := by positivity
        linarith)
    linarith)
  have hprops := weighted_smoothBump_unitCube_props (iwShell d ρ s) (arithGaussAt d isPrime) hr hr4
  have hmeas : AEStronglyMeasurable (shellGaussMult d isPrime ρ s r)
      (volume.restrict (unitCube d)) := by
    have heq : shellGaussMult d isPrime ρ s r = fun ξ ↦ ∑ θ ∈ iwShell d ρ s,
        arithGaussAt d isPrime θ * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)) :=
      funext fun ξ ↦ shellGaussMult_apply d isPrime ρ s r ξ
    rw [heq]; exact hprops.1
  have hbdd : ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
      ‖shellGaussMult d isPrime ρ s r ξ‖ ≤ B := by
    have heq : shellGaussMult d isPrime ρ s r = fun ξ ↦ ∑ θ ∈ iwShell d ρ s,
        arithGaussAt d isPrime θ * periodize 1 (smoothBump d r) (fun i ↦ ξ i - (θ i : ℝ)) :=
      funext fun ξ ↦ shellGaussMult_apply d isPrime ρ s r ξ
    rw [heq]; exact hprops.2
  let T : ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℝ≥0∞) := fun g n ↦
    ‖discMult (shellGaussMult d isPrime ρ s r) g n‖ₑ
  have hT_norm : ∀ (q' : ℝ≥0∞) (g : (Fin d → ℤ) → ℂ),
      eLpNorm (T g) q' Measure.count =
        eLpNorm (discMult (shellGaussMult d isPrime ρ s r) g) q' Measure.count := fun q' g ↦
    le_antisymm
      (eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun n ↦ by
        dsimp only [T]; rw [eNorm_eq_self])
      (eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun n ↦ by
        dsimp only [T]; rw [eNorm_eq_self])
  have hT_sub : ∀ g h : (Fin d → ℤ) → ℂ, g.support.Finite → h.support.Finite →
      ∀ n, T (g + h) n ≤ T g n + T h n := fun g h hg hh n ↦ by
    dsimp only [T]
    rw [discMult_add hmeas hbdd hg hh n]
    exact eNorm_add_le _ _
  have hint := hinterp (T := T) (M₂ := C_G * (2 : ℝ) ^ (-σ * (s : ℝ)))
    (Mq := C_q * ((s : ℝ) + 1) ^ D) (by positivity) (by positivity) hT_sub
    (fun g hg ↦ by rw [hT_norm]; exact hL2 s r hr hr2 g hg)
    (fun g hg ↦ by rw [hT_norm]; exact hLq s r hr hrq g hg) hf
  rw [hT_norm] at hint
  refine hint.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have hpow_le : (((s : ℝ) + 1) ^ D) ^ (1 - θ) ≤ ((s : ℝ) + 1) ^ D := by
    have hge1 : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ D :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) s])
    calc (((s : ℝ) + 1) ^ D) ^ (1 - θ)
        ≤ (((s : ℝ) + 1) ^ D) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      _ = ((s : ℝ) + 1) ^ D := Real.rpow_one _
  calc C_int * (C_G * (2 : ℝ) ^ (-σ * (s : ℝ))) ^ θ * (C_q * ((s : ℝ) + 1) ^ D) ^ (1 - θ)
      = C_int * (C_G ^ θ * ((2 : ℝ) ^ (-σ * (s : ℝ))) ^ θ) *
          (C_q ^ (1 - θ) * (((s : ℝ) + 1) ^ D) ^ (1 - θ)) := by
        rw [Real.mul_rpow hC_G.le (by positivity), Real.mul_rpow hC_q.le (by positivity)]
    _ = C_int * C_G ^ θ * C_q ^ (1 - θ) *
          ((((s : ℝ) + 1) ^ D) ^ (1 - θ) * (2 : ℝ) ^ (-(σ * θ) * (s : ℝ))) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hex : -σ * (s : ℝ) * θ = -(σ * θ) * (s : ℝ) := by ring
        rw [hex]; ring
    _ ≤ C_int * C_G ^ θ * C_q ^ (1 - θ) *
          (((s : ℝ) + 1) ^ D * (2 : ℝ) ^ (-(σ * θ) * (s : ℝ))) := by gcongr
    _ = C_int * C_G ^ θ * C_q ^ (1 - θ) *
          (((s : ℝ) + 1) ^ D * (2 : ℝ) ^ (-c_p * (s : ℝ))) * (2 : ℝ) ^ (-c_p * (s : ℝ)) := by
        have hsplit : (2 : ℝ) ^ (-(σ * θ) * (s : ℝ)) =
            (2 : ℝ) ^ (-c_p * (s : ℝ)) * (2 : ℝ) ^ (-c_p * (s : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; dsimp only [c_p]; ring
        rw [hsplit]; ring
    _ ≤ C_int * C_G ^ θ * C_q ^ (1 - θ) * C_abs * (2 : ℝ) ^ (-c_p * (s : ℝ)) := by
        gcongr; exact habs s
    _ = C_final * (2 : ℝ) ^ (-c_p * (s : ℝ)) := rfl

end

end MeasureTheory.ShellGaussBound
