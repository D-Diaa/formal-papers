module

public import PaperLib.NumberTheory.RiemannHypothesis.Lindelof
public import PaperLib.NumberTheory.RiemannHypothesis.Quasi
public import Mathlib.Analysis.Calculus.LogDeriv

import PaperLib.Analysis.Complex.ThreeCircles
import PaperLib.NumberTheory.LSeries.AnalyticIdentities
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Vertical-Strip Bounds Under the Quasi-Riemann Hypothesis

This module establishes unconditional bounds on $\zeta(s)$, $\zeta(s)^{-1}$, and
$(\zeta' / \zeta)(s)$ in the half-plane $\mathrm{Re}(s) \ge 3 / 2$, together with conditional
vertical-strip growth estimates under `QuasiRiemannHypothesis σ` ($1 / 2 \le \sigma \le 1$) and
the resulting implication to `LindelofHypothesisOn`:

1. **Unconditional bounds on $\mathrm{Re}(s) \ge 3 / 2$**: uniform upper bounds on
   $\lVert \zeta(s) \rVert$, $\lVert \zeta(s) \rVert^{-1}$ (via the Möbius Dirichlet series), and
   $\lVert (\zeta' / \zeta)(s) \rVert$ (via the von Mangoldt Dirichlet series).
2. **Conditional strip bounds under `QuasiRiemannHypothesis σ`**: for $1 / 2 \le \sigma \le 1$,
   $\delta > 0$, and $\varepsilon > 0$, Borel–Carathéodory on a holomorphic logarithm branch
   combined with Hadamard's three-circles theorem and Cauchy's derivative estimate yields
   $\lVert \zeta(s) \rVert \le C\,(|\mathrm{Im}(s)| + 2)^{\varepsilon}$,
   $\lVert \zeta(s) \rVert^{-1} \le C\,(|\mathrm{Im}(s)| + 2)^{\varepsilon}$, and
   $\lVert (\zeta' / \zeta)(s) \rVert \le C\,\log(|\mathrm{Im}(s)| + 2)$ for
   $\mathrm{Re}(s) \ge \sigma + \delta$, $|\mathrm{Im}(s)| \ge 1$.
3. **Lindelöf consequences and unconditional witness**: `QuasiRiemannHypothesis σ` ($\sigma \le 1$)
   implies `LindelofHypothesisOn α` for every $\alpha > \sigma$; `RiemannHypothesis`
   implies `LindelofHypothesisOn α` for every $\alpha > 1 / 2$; and `quasiRiemannHypothesis_one`
   specializes to the unconditional bound $\lVert \zeta(s) \rVert^{-1} \le
   C\,(|\mathrm{Im}(s)| + 2)^{\varepsilon}$ on $\mathrm{Re}(s) \ge 1 + \delta$,
   $|\mathrm{Im}(s)| \ge 1$.

## Main declarations

- `RiemannZeta.norm_riemannZeta_le_three_of_three_halves_le_re`,
  `RiemannZeta.inv_norm_riemannZeta_le_of_three_halves_le_re`,
  `RiemannZeta.norm_logDeriv_riemannZeta_le_of_three_halves_le_re`: unconditional uniform bounds on
  $\mathrm{Re}(s) \ge 3 / 2$.
- `QuasiRiemannHypothesis.exists_norm_riemannZeta_le_rpow_of_le_re`,
  `QuasiRiemannHypothesis.exists_inv_norm_riemannZeta_le_rpow_of_le_re`,
  `QuasiRiemannHypothesis.exists_norm_logDeriv_riemannZeta_le_log_of_le_re`: conditional
  vertical-strip growth bounds under `QuasiRiemannHypothesis σ` for $1 / 2 \le \sigma \le 1$.
- `QuasiRiemannHypothesis.lindelofHypothesisOn_of_lt`,
  `RiemannHypothesis.lindelofHypothesisOn_of_half_lt`,
  `RiemannZeta.exists_inv_norm_riemannZeta_le_rpow_of_one_lt_re`: implication to vertical-line
  Lindelöf growth and the unconditional $\mathrm{Re}(s) \ge 1 + \delta$ reciprocal bound.
-/

public section

open Asymptotics Complex Filter Metric Real Set
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

/-! ### 1. Unconditional Bounds on `Re s ≥ 3 / 2` -/

namespace RiemannZeta

section Unconditional

open scoped LSeries.notation

/-- On the half-plane $\mathrm{Re}(s) \ge 3 / 2$, $\lVert \zeta(s) \rVert \le 3$. -/
theorem norm_riemannZeta_le_three_of_three_halves_le_re {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖riemannZeta s‖ ≤ 3 := by
  have hle := RiemannZeta.norm_riemannZeta_le_one_add_inv (by linarith : 1 < s.re)
  have hinv : 1 / (s.re - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- On the half-plane $\mathrm{Re}(s) \ge 3 / 2$, $\lVert \zeta(s) \rVert^{-1}$ is uniformly
bounded above. -/
theorem inv_norm_riemannZeta_le_of_three_halves_le_re :
    ∃ C > 0, ∀ s : ℂ, 3 / 2 ≤ s.re → ‖riemannZeta s‖⁻¹ ≤ C := by
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hCnn : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨(∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) + 1, by linarith, fun s hs ↦ ?_⟩
  have hs1 : 1 < s.re := by linarith
  rw [← norm_inv, ← PaperLib.ArithmeticFunction.LSeries_moebius hs1, LSeries]
  have hterm : ∀ n : ℕ, ‖LSeries.term ↗μ s n‖ ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, Real.zero_rpow (by norm_num : -(3 / 2 : ℝ) ≠ 0)]
    · rw [LSeries.norm_term_eq]
      simp only [hn, ↓reduceIte, Complex.norm_intCast]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hμ : (|μ n| : ℝ) ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hpow : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le hn1 hs
      calc (|μ n| : ℝ) / (n : ℝ) ^ s.re
          ≤ 1 / (n : ℝ) ^ (3 / 2 : ℝ) :=
            div_le_div₀ zero_le_one hμ (Real.rpow_pos_of_pos hn0 _) hpow
        _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [one_div, Real.rpow_neg hn0.le]
  have hsn : Summable fun n : ℕ ↦ ‖LSeries.term ↗μ s n‖ :=
    hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact ((norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hterm hsum)).trans (by linarith)

/-- On the half-plane $\mathrm{Re}(s) \ge 3 / 2$, $\lVert (\zeta' / \zeta)(s) \rVert$ is uniformly
bounded above. -/
theorem norm_logDeriv_riemannZeta_le_of_three_halves_le_re :
    ∃ C > 0, ∀ s : ℂ, 3 / 2 ≤ s.re → ‖logDeriv riemannZeta s‖ ≤ C := by
  have hsum : Summable (fun n : ℕ ↦ 4 * (n : ℝ) ^ (-(5 / 4 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 4 : ℝ) < -1)).mul_left 4
  have hCnn : 0 ≤ ∑' n : ℕ, 4 * (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
    tsum_nonneg fun _ ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨(∑' n : ℕ, 4 * (n : ℝ) ^ (-(5 / 4 : ℝ))) + 1, by linarith, fun s hs ↦ ?_⟩
  have hs1 : 1 < s.re := by linarith
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1
  have hld : ‖logDeriv riemannZeta s‖ = ‖LSeries ↗Λ s‖ := by
    have heq : LSeries ↗Λ s = -logDeriv riemannZeta s := by
      rw [hL, logDeriv_apply]
      ring
    rw [heq, norm_neg]
  rw [hld, LSeries]
  have hterm : ∀ n : ℕ, ‖LSeries.term ↗Λ s n‖ ≤ 4 * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, Real.zero_rpow (by norm_num : -(5 / 4 : ℝ) ≠ 0)]
    · rw [LSeries.norm_term_eq]
      simp only [hn, ↓reduceIte, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hΛ : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
      have hlog : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 (1 / 4 : ℝ))
        rw [Real.log_rpow hn0] at h1
        linarith
      have hpow : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le hn1 hs
      calc Λ n / (n : ℝ) ^ s.re
          ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) ^ (3 / 2 : ℝ) :=
            div_le_div₀ (by positivity) (hΛ.trans hlog) (Real.rpow_pos_of_pos hn0 _) hpow
        _ = 4 * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
            rw [mul_div_assoc, ← Real.rpow_sub hn0,
              show (1 / 4 : ℝ) - 3 / 2 = -(5 / 4 : ℝ) by norm_num]
  have hsn : Summable fun n : ℕ ↦ ‖LSeries.term ↗Λ s n‖ :=
    hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact ((norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hterm hsum)).trans (by linarith)

end Unconditional

end RiemannZeta

/-! ### 2. Conditional Vertical-Strip Bounds Under `QuasiRiemannHypothesis` -/

private lemma exists_log_branch_bound_on_closedBall {σ : ℝ} (hQRH : QuasiRiemannHypothesis σ)
    (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ 1) {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 4) :
    ∃ K > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, 10 ≤ |t| →
      ∃ L : ℂ → ℂ,
        DifferentiableOn ℂ L (ball ((2 : ℂ) + (t : ℂ) * I) (2 - σ - δ₀ / 4)) ∧
        EqOn (Complex.exp ∘ L) riemannZeta
          (ball ((2 : ℂ) + (t : ℂ) * I) (2 - σ - δ₀ / 4)) ∧
        ∀ z ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) (2 - σ - 3 * δ₀ / 4),
          ‖L z‖ ≤ K * (Real.log (|t| + 2)) ^ θ := by
  let R₀ : ℝ := 2 - σ - δ₀ / 4
  let R₁ : ℝ := 2 - σ - δ₀ / 3
  let R₂ : ℝ := 2 - σ - δ₀ / 2
  let R₃ : ℝ := 2 - σ - 3 * δ₀ / 4
  have hR₃_gt : (1 / 2 : ℝ) < R₃ := by dsimp [R₃]; linarith
  have hR₃_lt_R₂ : R₃ < R₂ := by dsimp [R₃, R₂]; linarith
  have hR₂_lt_R₁ : R₂ < R₁ := by dsimp [R₂, R₁]; linarith
  have hR₁_lt_R₀ : R₁ < R₀ := by dsimp [R₁, R₀]; linarith
  have hR₀_le : R₀ ≤ 3 / 2 := by dsimp [R₀]; linarith
  have hR₂_gt34 : (3 / 4 : ℝ) < R₂ := by dsimp [R₂]; linarith
  have hR₂_le : R₂ ≤ 2 := by dsimp [R₂]; linarith
  have hR₁_le : R₁ ≤ 2 := by dsimp [R₁]; linarith
  let M₁ : ℝ := max (4 * Real.log 5 + 5 * (Real.log 4 + Real.pi)) 1
  let A₁ : ℝ := Real.log 800 + 2
  let A₂ : ℝ := max (24 * A₁ / δ₀ + 24 * (Real.log 4 + Real.pi) / δ₀) 1
  have hM₁_ge : 1 ≤ M₁ := le_max_right _ _
  have hA₁_pos : 0 < A₁ := by
    have : 0 ≤ Real.log 800 := Real.log_nonneg (by norm_num)
    dsimp [A₁]; linarith
  have hA₂_ge : 1 ≤ A₂ := le_max_right _ _
  let θ : ℝ := Complex.annulusExponent (1 / 2) R₂ R₃
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    Complex.annulusExponent_mem_Ioo (by norm_num) ⟨hR₃_gt, hR₃_lt_R₂⟩
  refine ⟨M₁ * A₂, by positivity, θ, hθ_mem, fun t ht ↦ ?_⟩
  let c : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hc_re : c.re = 2 := by simp [c]
  have hc_im : c.im = t := by simp [c]
  have hball_prop : ∀ z ∈ ball c R₀,
      0 < z.re ∧ σ < z.re ∧ z ≠ 1 ∧ riemannZeta z ≠ 0 := by
    intro z hz
    have hdist : ‖z - c‖ < R₀ := by simpa [mem_ball, dist_eq_norm] using hz
    have hre_diff : |z.re - 2| < R₀ := by
      simpa [c, hc_re] using (Complex.abs_re_le_norm (z - c)).trans_lt hdist
    have him_diff : |z.im - t| < R₀ := by
      simpa [c, hc_im] using (Complex.abs_im_le_norm (z - c)).trans_lt hdist
    have hz_gt : σ + δ₀ / 4 < z.re := by
      have := (abs_lt.mp hre_diff).1
      dsimp [R₀] at this
      linarith
    have hz_pos : 0 < z.re := by linarith
    have hσ_lt : σ < z.re := by linarith
    have hzim_gt : 8 < |z.im| := by
      have h1 := abs_sub_abs_le_abs_sub t z.im
      rw [abs_sub_comm t z.im] at h1
      linarith
    have hz1 : z ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h
      rw [Complex.one_im] at this
      rw [this, abs_zero] at hzim_gt
      linarith
    exact ⟨hz_pos, hσ_lt, hz1, hQRH.riemannZeta_ne_zero_of_lt_re hz_pos hσ_lt hz1⟩
  have hsc : IsSimplyConnected (ball c R₀) := by
    have : ContractibleSpace (ball c R₀) := Metric.contractibleSpace_ball (by linarith)
    exact SimplyConnectedSpace.ofContractible _
  have hζ_diff : DifferentiableOn ℂ riemannZeta (ball c R₀) := fun z hz ↦
    (differentiableAt_riemannZeta (hball_prop z hz).2.2.1).differentiableWithinAt
  have hζ_nz : (0 : ℂ) ∉ riemannZeta '' ball c R₀ := by
    rintro ⟨z, hz, hz0⟩
    exact (hball_prop z hz).2.2.2 hz0
  obtain ⟨L₀, hL₀d, hL₀eq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    hζ_diff hζ_nz
  let L : ℂ → ℂ := fun z ↦ L₀ z + (Complex.log (riemannZeta c) - L₀ c)
  have hLd : DifferentiableOn ℂ L (ball c R₀) := hL₀d.add_const _
  have hc_ball : c ∈ ball c R₀ := mem_ball_self (by linarith)
  have hcζ_ne : riemannZeta c ≠ 0 := (hball_prop c hc_ball).2.2.2
  have hLeq : EqOn (Complex.exp ∘ L) riemannZeta (ball c R₀) := by
    intro z hz
    simp only [Function.comp_apply, L, Complex.exp_add, Complex.exp_sub,
      Complex.exp_log hcζ_ne]
    have h1 : Complex.exp (L₀ z) = riemannZeta z := hL₀eq hz
    have h2 : Complex.exp (L₀ c) = riemannZeta c := hL₀eq hc_ball
    rw [h1, h2, div_self hcζ_ne, mul_one]
  have hLc_norm : ‖L c‖ ≤ Real.log 4 + Real.pi := by
    have hLc_eq : L c = Complex.log (riemannZeta c) := by simp [L]
    rw [hLc_eq]
    have hlo : (1 / 4 : ℝ) ≤ ‖riemannZeta c‖ :=
      RiemannZeta.one_fourth_le_norm_riemannZeta_of_two_le_re (by rw [hc_re])
    have hhi : ‖riemannZeta c‖ ≤ 2 :=
      ExplicitPrimeAbundancy.norm_riemannZeta_le_two_of_two_le_re (by rw [hc_re])
    have hre_abs : |Real.log ‖riemannZeta c‖| ≤ Real.log 4 := by
      rw [abs_le]
      have h1 : Real.log (1 / 4 : ℝ) ≤ Real.log ‖riemannZeta c‖ :=
        Real.log_le_log (by norm_num) hlo
      have h2 : Real.log ‖riemannZeta c‖ ≤ Real.log 2 :=
        Real.log_le_log (by linarith) hhi
      have hlog14 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by rw [one_div, Real.log_inv]
      have hlog24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
      constructor <;> linarith
    have him_abs : |(riemannZeta c).arg| ≤ Real.pi := Complex.abs_arg_le_pi _
    have htri := Complex.norm_le_abs_re_add_abs_im (Complex.log (riemannZeta c))
    rw [Complex.log_re, Complex.log_im] at htri
    linarith
  -- Step 1: Borel-Carathéodory on `ball c (3 / 4)` gives `‖L z‖ ≤ M₁` on `closedBall c (1 / 2)`.
  have hM₁_ball : ∀ z ∈ closedBall c (1 / 2), ‖L z‖ ≤ M₁ := by
    intro z hz
    let g : ℂ → ℂ := fun w ↦ L (c + w)
    have hball34_sub : ∀ w ∈ ball (0 : ℂ) (3 / 4), c + w ∈ ball c R₀ := fun w hw ↦ by
      have hw' : ‖w‖ < 3 / 4 := by simpa [mem_ball, dist_zero_right] using hw
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      linarith
    have hg_diff : DifferentiableOn ℂ g (ball 0 (3 / 4)) := fun w hw ↦ by
      have hcw := hball34_sub w hw
      exact (((hLd (c + w) hcw).differentiableAt (isOpen_ball.mem_nhds hcw)).comp w
        (differentiableAt_id.const_add c)).differentiableWithinAt
    have hg_re : MapsTo g (ball 0 (3 / 4)) {z | z.re ≤ Real.log 5} := by
      intro w hw
      have hw' : ‖w‖ < 3 / 4 := by simpa [mem_ball, dist_zero_right] using hw
      have hcw_re : 5 / 4 < (c + w).re := by
        have h1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
        have := (abs_le.mp h1).1
        simp only [add_re, hc_re]
        linarith
      have hζ_le : ‖riemannZeta (c + w)‖ ≤ 5 := by
        have h1 := RiemannZeta.norm_riemannZeta_le_one_add_inv (by linarith : 1 < (c + w).re)
        have h2 : 1 / ((c + w).re - 1) ≤ 4 := by
          rw [div_le_iff₀ (by linarith)]
          linarith
        linarith
      have hexp : Real.exp (g w).re = ‖riemannZeta (c + w)‖ := by
        rw [← Complex.norm_exp]
        exact congrArg norm (hLeq (hball34_sub w hw))
      rw [Set.mem_ofPred_eq, ← Real.log_exp (g w).re, hexp]
      exact Real.log_le_log (by rw [← hexp]; exact Real.exp_pos _) hζ_le
    have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hwc : z - c ∈ ball (0 : ℂ) (3 / 4) := by
      have hzc : ‖z - c‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
      rw [mem_ball, dist_zero_right]
      linarith
    have hbc := Complex.borelCaratheodory hlog5_pos hg_diff hg_re (by norm_num) hwc
    have hzc_norm : ‖z - c‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hden : (1 / 4 : ℝ) ≤ 3 / 4 - ‖z - c‖ := by linarith
    have hnum1 : 2 * Real.log 5 * ‖z - c‖ / (3 / 4 - ‖z - c‖) ≤ 4 * Real.log 5 := by
      calc 2 * Real.log 5 * ‖z - c‖ / (3 / 4 - ‖z - c‖)
          ≤ 2 * Real.log 5 * (1 / 2) / (1 / 4) :=
            div_le_div₀ (by positivity) (by gcongr) (by norm_num) hden
        _ = 4 * Real.log 5 := by ring
    have hnum2 : ‖g 0‖ * (3 / 4 + ‖z - c‖) / (3 / 4 - ‖z - c‖) ≤ 5 * (Real.log 4 + Real.pi) := by
      have hg0 : ‖g 0‖ ≤ Real.log 4 + Real.pi := by simpa [g] using hLc_norm
      have hnum_le : ‖g 0‖ * (3 / 4 + ‖z - c‖) ≤ (Real.log 4 + Real.pi) * (3 / 4 + 1 / 2) :=
        mul_le_mul hg0 (by linarith) (by positivity) (by positivity)
      calc ‖g 0‖ * (3 / 4 + ‖z - c‖) / (3 / 4 - ‖z - c‖)
          ≤ (Real.log 4 + Real.pi) * (3 / 4 + 1 / 2) / (1 / 4) :=
            div_le_div₀ (by positivity) hnum_le (by norm_num) hden
        _ = 5 * (Real.log 4 + Real.pi) := by ring
    have hLz : g (z - c) = L z := by simp [g]
    rw [← hLz]
    exact hbc.trans ((add_le_add hnum1 hnum2).trans (le_max_left _ _))
  -- Step 2: Borel-Carathéodory on `ball c R₁` gives `‖L z‖ ≤ A₂ * log (|t| + 2)` on `sphere c R₂`.
  have hlogt_ge1 : 1 ≤ Real.log (|t| + 2) := by
    have hexp1 : Real.exp 1 ≤ |t| + 2 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (|t| + 2) := Real.log_le_log (Real.exp_pos 1) hexp1
  have hA₂_sphere : ∀ z ∈ sphere c R₂, ‖L z‖ ≤ A₂ * Real.log (|t| + 2) := by
    intro z hz
    let g : ℂ → ℂ := fun w ↦ L (c + w)
    have hballR₁_sub : ∀ w ∈ ball (0 : ℂ) R₁, c + w ∈ ball c R₀ := fun w hw ↦ by
      have hw' : ‖w‖ < R₁ := by simpa [mem_ball, dist_zero_right] using hw
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hw'.trans hR₁_lt_R₀
    have hg_diff : DifferentiableOn ℂ g (ball 0 R₁) := fun w hw ↦ by
      have hcw := hballR₁_sub w hw
      exact (((hLd (c + w) hcw).differentiableAt (isOpen_ball.mem_nhds hcw)).comp w
        (differentiableAt_id.const_add c)).differentiableWithinAt
    have hg_re : MapsTo g (ball 0 R₁) {z | z.re ≤ A₁ * Real.log (|t| + 2)} := by
      intro w hw
      have hw' : ‖w‖ < R₁ := by simpa [mem_ball, dist_zero_right] using hw
      have hcw_re : -(1 / 2 : ℝ) ≤ (c + w).re := by
        have h1 := (abs_le.mp ((Complex.abs_re_le_norm w).trans hw'.le)).1
        simp only [add_re, hc_re]
        linarith
      have hcw_im_lo : 2 ≤ |(c + w).im| := by
        have h1 : |w.im| ≤ R₁ := (Complex.abs_im_le_norm w).trans hw'.le
        have h2 := abs_sub_abs_le_abs_sub t (c + w).im
        have him_sub : t - (c + w).im = -w.im := by simp [c]
        rw [him_sub, abs_neg] at h2
        linarith
      have hcw_im_hi : |(c + w).im| + 2 ≤ 2 * (|t| + 2) := by
        have h1 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
        have h2 : |(c + w).im| ≤ |t| + |w.im| := by
          simp only [add_im, hc_im]
          exact abs_add_le t w.im
        linarith
      have hζ_le : ‖riemannZeta (c + w)‖ ≤ 800 * (|t| + 2) ^ 2 := by
        calc ‖riemannZeta (c + w)‖
            ≤ 200 * (|(c + w).im| + 2) ^ 2 :=
              ExplicitPrimeAbundancy.norm_riemannZeta_le_of_neg_half_le_re hcw_re hcw_im_lo
          _ ≤ 200 * (2 * (|t| + 2)) ^ 2 := by gcongr
          _ = 800 * (|t| + 2) ^ 2 := by ring
      have hexp : Real.exp (g w).re = ‖riemannZeta (c + w)‖ := by
        rw [← Complex.norm_exp]
        exact congrArg norm (hLeq (hballR₁_sub w hw))
      have hlog_le : (g w).re ≤ Real.log 800 + 2 * Real.log (|t| + 2) := by
        rw [← Real.log_exp (g w).re, hexp]
        have h1 := Real.log_le_log (by rw [← hexp]; exact Real.exp_pos _) hζ_le
        rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat] at h1
      have h800 : Real.log 800 ≤ Real.log 800 * Real.log (|t| + 2) :=
        le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hlogt_ge1
      rw [Set.mem_ofPred_eq]
      calc (g w).re ≤ Real.log 800 + 2 * Real.log (|t| + 2) := hlog_le
        _ ≤ Real.log 800 * Real.log (|t| + 2) + 2 * Real.log (|t| + 2) := by linarith
        _ = A₁ * Real.log (|t| + 2) := by dsimp [A₁]; ring
    have hwc : z - c ∈ ball (0 : ℂ) R₁ := by
      have hzc : ‖z - c‖ = R₂ := by simpa [mem_sphere, dist_eq_norm] using hz
      rw [mem_ball, dist_zero_right, hzc]
      exact hR₂_lt_R₁
    have hlog_ge2 : 0 < A₁ * Real.log (|t| + 2) := mul_pos hA₁_pos (by linarith)
    have hbc := Complex.borelCaratheodory hlog_ge2 hg_diff hg_re (by linarith) hwc
    have hzc : ‖z - c‖ = R₂ := by simpa [mem_sphere, dist_eq_norm] using hz
    have hden_eq : R₁ - ‖z - c‖ = δ₀ / 6 := by rw [hzc]; dsimp [R₁, R₂]; ring
    have hnum1 : 2 * (A₁ * Real.log (|t| + 2)) * ‖z - c‖ / (R₁ - ‖z - c‖) ≤
        (24 * A₁ / δ₀) * Real.log (|t| + 2) := by
      rw [hden_eq, hzc]
      calc 2 * (A₁ * Real.log (|t| + 2)) * R₂ / (δ₀ / 6)
          ≤ 2 * (A₁ * Real.log (|t| + 2)) * 2 / (δ₀ / 6) := by
            gcongr
        _ = (24 * A₁ / δ₀) * Real.log (|t| + 2) := by ring
    have hnum2 : ‖g 0‖ * (R₁ + ‖z - c‖) / (R₁ - ‖z - c‖) ≤
        (24 * (Real.log 4 + Real.pi) / δ₀) * Real.log (|t| + 2) := by
      have hg0 : ‖g 0‖ ≤ Real.log 4 + Real.pi := by simpa [g] using hLc_norm
      have hsum_le : R₁ + ‖z - c‖ ≤ 4 := by rw [hzc]; linarith
      have hlog_pi_nn : 0 ≤ Real.log 4 + Real.pi :=
        add_nonneg (Real.log_nonneg (by norm_num)) Real.pi_pos.le
      rw [hden_eq]
      calc ‖g 0‖ * (R₁ + ‖z - c‖) / (δ₀ / 6)
          ≤ (Real.log 4 + Real.pi) * 4 / (δ₀ / 6) :=
            div_le_div₀ (mul_nonneg hlog_pi_nn (by norm_num))
              (mul_le_mul hg0 hsum_le (add_nonneg (by linarith) (norm_nonneg _)) hlog_pi_nn)
              (div_pos hδ₀_pos (by norm_num)) le_rfl
        _ = (24 * (Real.log 4 + Real.pi) / δ₀) * 1 := by ring
        _ ≤ (24 * (Real.log 4 + Real.pi) / δ₀) * Real.log (|t| + 2) :=
            mul_le_mul_of_nonneg_left hlogt_ge1
              (div_nonneg (mul_nonneg (by norm_num) hlog_pi_nn) hδ₀_pos.le)
    have hLz : g (z - c) = L z := by simp [g]
    rw [← hLz]
    calc ‖g (z - c)‖
        ≤ (24 * A₁ / δ₀) * Real.log (|t| + 2) +
            (24 * (Real.log 4 + Real.pi) / δ₀) * Real.log (|t| + 2) :=
          hbc.trans (add_le_add hnum1 hnum2)
      _ = (24 * A₁ / δ₀ + 24 * (Real.log 4 + Real.pi) / δ₀) * Real.log (|t| + 2) := by ring
      _ ≤ A₂ * Real.log (|t| + 2) := by gcongr; exact le_max_left _ _
  -- Step 3: Hadamard Three-Circles on `closedAnnulusAt c (1 / 2) R₂` + inner disc.
  refine ⟨L, hLd, hLeq, fun z hz ↦ ?_⟩
  by_cases hz_in : ‖z - c‖ ≤ 1 / 2
  · have hM₁z : ‖L z‖ ≤ M₁ := hM₁_ball z (by simpa [mem_closedBall, dist_eq_norm] using hz_in)
    have hθ_nonneg : 0 ≤ θ := hθ_mem.1.le
    have h1_le_pow : 1 ≤ (Real.log (|t| + 2)) ^ θ := Real.one_le_rpow hlogt_ge1 hθ_nonneg
    calc ‖L z‖ ≤ M₁ := hM₁z
      _ = M₁ * 1 * 1 := by ring
      _ ≤ M₁ * A₂ * (Real.log (|t| + 2)) ^ θ := by gcongr
  · push Not at hz_in
    have hz_norm : ‖z - c‖ ≤ R₃ := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hz_ann : z ∈ Complex.closedAnnulusAt c (1 / 2) R₂ :=
      Complex.mem_closedAnnulusAt.mpr ⟨hz_in.le, hz_norm.trans hR₃_lt_R₂.le⟩
    have hsub_ball : Complex.closedAnnulusAt c (1 / 2) R₂ ⊆ ball c R₀ := fun w hw ↦ by
      rw [Complex.mem_closedAnnulusAt] at hw
      rw [mem_ball, dist_eq_norm]
      exact hw.2.trans_lt (hR₂_lt_R₁.trans hR₁_lt_R₀)
    have hL_cont : ContinuousOn L (Complex.closedAnnulusAt c (1 / 2) R₂) :=
      hLd.continuousOn.mono hsub_ball
    have hL_diff : DifferentiableOn ℂ L (Complex.openAnnulusAt c (1 / 2) R₂) :=
      hLd.mono ((Complex.openAnnulusAt_subset_closedAnnulusAt c (1 / 2) R₂).trans hsub_ball)
    have h3c := Complex.norm_le_rpow_annulusExponent (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : (1 / 2 : ℝ) < R₂) hL_cont hL_diff
      (fun w hw ↦ hM₁_ball w (sphere_subset_closedBall hw)) hA₂_sphere hz_ann
    set θz : ℝ := Complex.annulusExponent (1 / 2) R₂ ‖z - c‖
    have hθz_mem : θz ∈ Set.Icc (0 : ℝ) 1 :=
      Complex.annulusExponent_mem_Icc (by norm_num) (by linarith)
        ⟨hz_in.le, hz_norm.trans hR₃_lt_R₂.le⟩
    have hθz_le : θz ≤ θ := by
      rw [show θz = Complex.annulusExponent (1 / 2) R₂ ‖z - c‖ from rfl,
        Complex.annulusExponent_eq_sub_div_sub (by norm_num) (by linarith) (by linarith),
        show θ = Complex.annulusExponent (1 / 2) R₂ R₃ from rfl,
        Complex.annulusExponent_eq_sub_div_sub (by norm_num) (by linarith) (by linarith)]
      have hden : 0 < Real.log R₂ - Real.log (1 / 2) :=
        sub_pos.mpr (Real.log_lt_log (by norm_num) (by linarith))
      gcongr
    have hM₁_pow : M₁ ^ (1 - θz) ≤ M₁ := by
      calc M₁ ^ (1 - θz) ≤ M₁ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hM₁_ge (by linarith [hθz_mem.1])
        _ = M₁ := Real.rpow_one M₁
    have hA₂log_ge : 1 ≤ A₂ * Real.log (|t| + 2) := by nlinarith
    have hA₂_pow : (A₂ * Real.log (|t| + 2)) ^ θz ≤ A₂ * (Real.log (|t| + 2)) ^ θ := by
      rw [Real.mul_rpow (by linarith) (by linarith)]
      have h1 : A₂ ^ θz ≤ A₂ := by
        calc A₂ ^ θz ≤ A₂ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA₂_ge hθz_mem.2
          _ = A₂ := Real.rpow_one A₂
      have h2 : (Real.log (|t| + 2)) ^ θz ≤ (Real.log (|t| + 2)) ^ θ :=
        Real.rpow_le_rpow_of_exponent_le hlogt_ge1 hθz_le
      exact mul_le_mul h1 h2 (by positivity) (by linarith)
    calc ‖L z‖ ≤ M₁ ^ (1 - θz) * (A₂ * Real.log (|t| + 2)) ^ θz := h3c
      _ ≤ M₁ * (A₂ * (Real.log (|t| + 2)) ^ θ) :=
            mul_le_mul hM₁_pow hA₂_pow (by positivity) (by linarith)
      _ = M₁ * A₂ * (Real.log (|t| + 2)) ^ θ := by ring

private lemma exists_exp_mul_rpow_log_le {K θ ε : ℝ} (hK : 0 < K) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → Real.exp (K * (Real.log x) ^ θ) ≤ C * x ^ ε := by
  let Y₀ : ℝ := max 1 ((K / ε) ^ (1 / (1 - θ)))
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let B : ℝ := K * Y₀ ^ θ
  refine ⟨Real.exp B, Real.exp_pos B, fun x hx ↦ ?_⟩
  have hy_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlin : K * (Real.log x) ^ θ ≤ ε * Real.log x + B := by
    rcases le_or_gt (Real.log x) Y₀ with hle | hlt
    · have hpow : (Real.log x) ^ θ ≤ Y₀ ^ θ := Real.rpow_le_rpow hy_nn hle hθ0.le
      have hKB : K * (Real.log x) ^ θ ≤ B := mul_le_mul_of_nonneg_left hpow hK.le
      linarith [mul_nonneg hε.le hy_nn]
    · have hy_pos : 0 < Real.log x := hY₀_pos.trans hlt
      have hcut : (K / ε) ^ (1 / (1 - θ)) < Real.log x := (le_max_right _ _).trans_lt hlt
      have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
      have hrpow_lt : K / ε < (Real.log x) ^ (1 - θ) := by
        have hpow := Real.rpow_lt_rpow (by positivity) hcut h1θ
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1θ.ne', Real.rpow_one] at hpow
      have hmul : K < ε * (Real.log x) ^ (1 - θ) := by
        simpa [mul_comm] using (div_lt_iff₀ hε).mp hrpow_lt
      have hyθ_pos : 0 < (Real.log x) ^ θ := Real.rpow_pos_of_pos hy_pos θ
      have hmul2 : K * (Real.log x) ^ θ < ε * (Real.log x) ^ (1 - θ) * (Real.log x) ^ θ :=
        mul_lt_mul_of_pos_right hmul hyθ_pos
      have hadd : (Real.log x) ^ (1 - θ) * (Real.log x) ^ θ = Real.log x := by
        rw [← Real.rpow_add hy_pos, sub_add_cancel, Real.rpow_one]
      rw [mul_assoc, hadd] at hmul2
      have hB_nn : 0 ≤ B := mul_nonneg hK.le (Real.rpow_nonneg hY₀_pos.le θ)
      linarith
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  calc Real.exp (K * (Real.log x) ^ θ)
      ≤ Real.exp (ε * Real.log x + B) := Real.exp_le_exp.mpr hlin
    _ = Real.exp B * Real.exp (ε * Real.log x) := by rw [Real.exp_add, mul_comm]
    _ = Real.exp B * x ^ ε := by rw [Real.rpow_def_of_pos hxpos, mul_comm ε]

private lemma exists_bound_of_three_halves_and_tail {f : ℂ → ℂ} {g : ℝ → ℝ} {α : ℝ}
    (hf_cont : ContinuousOn f {s : ℂ | α ≤ s.re ∧ 1 ≤ |s.im|})
    (hg_ge : ∀ u : ℝ, 1 ≤ u → 1 ≤ g u)
    (hhi : ∃ C₁ > 0, ∀ s : ℂ, 3 / 2 ≤ s.re → 1 ≤ |s.im| → ‖f s‖ ≤ C₁ * g |s.im|)
    (htail : ∃ C₃ > 0, ∀ s : ℂ, α ≤ s.re → s.re ≤ 3 / 2 → 10 ≤ |s.im| → ‖f s‖ ≤ C₃ * g |s.im|) :
    ∃ C > 0, ∀ s : ℂ, α ≤ s.re → 1 ≤ |s.im| → ‖f s‖ ≤ C * g |s.im| := by
  obtain ⟨C₁, hC₁, hhi'⟩ := hhi
  obtain ⟨C₃, hC₃, htail'⟩ := htail
  let K_box : Set ℂ := Set.Icc α (3 / 2) ×ℂ (Set.Icc (-10 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 10)
  have hK_comp : IsCompact K_box :=
    isCompact_Icc.reProdIm (isCompact_Icc.union isCompact_Icc)
  have hK_sub : K_box ⊆ {s : ℂ | α ≤ s.re ∧ 1 ≤ |s.im|} := by
    intro s hs
    rw [Complex.mem_reProdIm] at hs
    refine ⟨hs.1.1, ?_⟩
    rcases hs.2 with hneg | hpos
    · rw [abs_of_nonpos (by linarith [hneg.2])]; linarith [hneg.2]
    · rw [abs_of_nonneg (by linarith [hpos.1])]; linarith [hpos.1]
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hf_cont.mono hK_sub)
  refine ⟨max C₁ (max C₃ (max M 1)), lt_of_lt_of_le hC₁ (le_max_left _ _), fun s hs him ↦ ?_⟩
  have hg_nn : 0 ≤ g |s.im| := zero_le_one.trans (hg_ge |s.im| him)
  by_cases hre : 3 / 2 ≤ s.re
  · exact (hhi' s hre him).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg_nn)
  · push Not at hre
    by_cases him10 : 10 ≤ |s.im|
    · have hC₃_le : C₃ ≤ max C₁ (max C₃ (max M 1)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      exact (htail' s hs hre.le him10).trans (mul_le_mul_of_nonneg_right hC₃_le hg_nn)
    · push Not at him10
      have hs_box : s ∈ K_box := by
        rw [Complex.mem_reProdIm]
        refine ⟨⟨hs, hre.le⟩, ?_⟩
        rcases le_total 0 s.im with him_nn | him_np
        · right
          rw [abs_of_nonneg him_nn] at him him10
          exact ⟨him, him10.le⟩
        · left
          rw [abs_of_nonpos him_np] at him him10
          exact ⟨by linarith, by linarith⟩
      have hleM : ‖f s‖ ≤ M := hM s hs_box
      have hM_le : M ≤ max C₁ (max C₃ (max M 1)) :=
        le_trans (le_max_left M 1) (le_trans (le_max_right C₃ _) (le_max_right C₁ _))
      have hC_pos : 0 ≤ max C₁ (max C₃ (max M 1)) :=
        le_trans hC₁.le (le_max_left _ _)
      calc ‖f s‖ ≤ M := hleM
        _ ≤ max C₁ (max C₃ (max M 1)) := hM_le
        _ = max C₁ (max C₃ (max M 1)) * 1 := (mul_one _).symm
        _ ≤ max C₁ (max C₃ (max M 1)) * g |s.im| :=
            mul_le_mul_of_nonneg_left (hg_ge |s.im| him) hC_pos

private lemma continuousOn_riemannZeta_of_one_le_abs_im (α : ℝ) :
    ContinuousOn riemannZeta {s : ℂ | α ≤ s.re ∧ 1 ≤ |s.im|} := by
  intro s hs
  have hs1 : s ≠ 1 := fun h ↦ by
    have := hs.2
    rw [h, Complex.one_im, abs_zero] at this
    linarith
  exact (differentiableAt_riemannZeta hs1).continuousAt.continuousWithinAt

private lemma rpow_add_two_ge_one {ε u : ℝ} (hε : 0 < ε) (hu : 1 ≤ u) : 1 ≤ (u + 2) ^ ε :=
  Real.one_le_rpow (by linarith) hε.le

private lemma log_add_two_ge_one {u : ℝ} (hu : 1 ≤ u) : 1 ≤ Real.log (u + 2) := by
  have hexp1 : Real.exp 1 ≤ u + 2 := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (u + 2) := Real.log_le_log (Real.exp_pos 1) hexp1

private lemma exists_log_branch_bound_of_pos {σ : ℝ} (hQRH : QuasiRiemannHypothesis σ)
    (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    let δ₀ := min δ (1 / 4)
    ∃ K > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, 10 ≤ |t| →
      ∃ L : ℂ → ℂ,
        DifferentiableOn ℂ L (ball ((2 : ℂ) + (t : ℂ) * I) (2 - σ - δ₀ / 4)) ∧
        EqOn (Complex.exp ∘ L) riemannZeta
          (ball ((2 : ℂ) + (t : ℂ) * I) (2 - σ - δ₀ / 4)) ∧
        ∀ z ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) (2 - σ - 3 * δ₀ / 4),
          ‖L z‖ ≤ K * (Real.log (|t| + 2)) ^ θ :=
  exists_log_branch_bound_on_closedBall hQRH hσ_lo hσ_hi (lt_min hδ (by norm_num))
    (min_le_right _ _)

private lemma norm_sub_two_add_im_mul_I {s : ℂ} (hs : s.re ≤ 3 / 2) :
    ‖s - ((2 : ℂ) + (s.im : ℂ) * I)‖ = 2 - s.re := by
  have hsc : s - ((2 : ℂ) + (s.im : ℂ) * I) = ((s.re - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hsc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  ring

/-- Under `QuasiRiemannHypothesis σ` with $1 / 2 \le \sigma \le 1$, for every $\delta > 0$ and
$\varepsilon > 0$ there exists $C > 0$ such that
$\lVert \zeta(s) \rVert \le C\,(|\mathrm{Im}(s)| + 2)^{\varepsilon}$ whenever
$\mathrm{Re}(s) \ge \sigma + \delta$ and $|\mathrm{Im}(s)| \ge 1$. -/
theorem QuasiRiemannHypothesis.exists_norm_riemannZeta_le_rpow_of_le_re {σ : ℝ}
    (hQRH : QuasiRiemannHypothesis σ) (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ 1)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℂ, σ + δ ≤ s.re → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * (|s.im| + 2) ^ ε := by
  obtain ⟨K, hK, θ, hθ, hbranch⟩ :=
    exists_log_branch_bound_of_pos hQRH hσ_lo hσ_hi hδ
  obtain ⟨C₃, hC₃, hexp_bd⟩ := exists_exp_mul_rpow_log_le hK hθ.1 hθ.2 hε
  obtain ⟨C, hC, hbound⟩ := exists_bound_of_three_halves_and_tail (α := σ + min δ (1 / 4))
    (continuousOn_riemannZeta_of_one_le_abs_im (σ + min δ (1 / 4)))
    (fun u hu ↦ rpow_add_two_ge_one hε hu)
    ⟨3, by norm_num, fun s hs him ↦ by
      calc ‖riemannZeta s‖ ≤ 3 := RiemannZeta.norm_riemannZeta_le_three_of_three_halves_le_re hs
        _ = 3 * 1 := (mul_one _).symm
        _ ≤ 3 * (|s.im| + 2) ^ ε :=
            mul_le_mul_of_nonneg_left (rpow_add_two_ge_one hε him) (by norm_num)⟩
    ⟨C₃, hC₃, fun s hs_lo hs_hi him ↦ by
      obtain ⟨L, _, hLeq, hLbd⟩ := hbranch s.im him
      have hsc_norm := norm_sub_two_add_im_mul_I hs_hi
      have hmin_pos : 0 < min δ (1 / 4) := lt_min hδ (by norm_num)
      have hs_ballR₀ : s ∈ ball ((2 : ℂ) + (s.im : ℂ) * I) (2 - σ - min δ (1 / 4) / 4) := by
        rw [mem_ball, dist_eq_norm, hsc_norm]; linarith
      have hs_cballR₃ :
          s ∈ closedBall ((2 : ℂ) + (s.im : ℂ) * I) (2 - σ - 3 * min δ (1 / 4) / 4) := by
        rw [mem_closedBall, dist_eq_norm, hsc_norm]; linarith
      have hre_le : (L s).re ≤ K * (Real.log (|s.im| + 2)) ^ θ :=
        (Complex.re_le_norm (L s)).trans (hLbd s hs_cballR₃)
      have hexp_eq : ‖riemannZeta s‖ = Real.exp (L s).re := by
        rw [← Complex.norm_exp]; exact congrArg norm (hLeq hs_ballR₀).symm
      rw [hexp_eq]
      exact (Real.exp_le_exp.mpr hre_le).trans (hexp_bd (|s.im| + 2) (by linarith))⟩
  exact ⟨C, hC, fun s hs him ↦ hbound s (by linarith [min_le_left δ (1 / 4)]) him⟩

/-- Under `QuasiRiemannHypothesis σ` with $1 / 2 \le \sigma \le 1$, for every $\delta > 0$ and
$\varepsilon > 0$ there exists $C > 0$ such that
$\lVert \zeta(s) \rVert^{-1} \le C\,(|\mathrm{Im}(s)| + 2)^{\varepsilon}$ whenever
$\mathrm{Re}(s) \ge \sigma + \delta$ and $|\mathrm{Im}(s)| \ge 1$. -/
theorem QuasiRiemannHypothesis.exists_inv_norm_riemannZeta_le_rpow_of_le_re {σ : ℝ}
    (hQRH : QuasiRiemannHypothesis σ) (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ 1)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℂ, σ + δ ≤ s.re → 1 ≤ |s.im| →
      ‖riemannZeta s‖⁻¹ ≤ C * (|s.im| + 2) ^ ε := by
  obtain ⟨K, hK, θ, hθ, hbranch⟩ :=
    exists_log_branch_bound_of_pos hQRH hσ_lo hσ_hi hδ
  obtain ⟨C₃, hC₃, hexp_bd⟩ := exists_exp_mul_rpow_log_le hK hθ.1 hθ.2 hε
  obtain ⟨C₁, hC₁, hinv_bd⟩ := RiemannZeta.inv_norm_riemannZeta_le_of_three_halves_le_re
  have hmin_pos : 0 < min δ (1 / 4) := lt_min hδ (by norm_num)
  have hcont : ContinuousOn (fun s : ℂ ↦ (riemannZeta s)⁻¹)
      {s : ℂ | σ + min δ (1 / 4) ≤ s.re ∧ 1 ≤ |s.im|} := by
    refine (continuousOn_riemannZeta_of_one_le_abs_im (σ + min δ (1 / 4))).inv₀ fun s hs ↦ ?_
    have hs1 : s ≠ 1 := fun h ↦ by
      have := hs.2
      rw [h, Complex.one_im, abs_zero] at this
      linarith
    exact hQRH.riemannZeta_ne_zero_of_lt_re (by linarith [hs.1]) (by linarith [hs.1]) hs1
  obtain ⟨C, hC, hbound⟩ := exists_bound_of_three_halves_and_tail (α := σ + min δ (1 / 4))
    hcont (fun u hu ↦ rpow_add_two_ge_one hε hu)
    ⟨C₁, hC₁, fun s hs him ↦ by
      rw [norm_inv]
      calc ‖riemannZeta s‖⁻¹ ≤ C₁ := hinv_bd s hs
        _ = C₁ * 1 := (mul_one _).symm
        _ ≤ C₁ * (|s.im| + 2) ^ ε :=
            mul_le_mul_of_nonneg_left (rpow_add_two_ge_one hε him) hC₁.le⟩
    ⟨C₃, hC₃, fun s hs_lo hs_hi him ↦ by
      obtain ⟨L, _, hLeq, hLbd⟩ := hbranch s.im him
      have hsc_norm := norm_sub_two_add_im_mul_I hs_hi
      have hs_ballR₀ : s ∈ ball ((2 : ℂ) + (s.im : ℂ) * I) (2 - σ - min δ (1 / 4) / 4) := by
        rw [mem_ball, dist_eq_norm, hsc_norm]; linarith
      have hs_cballR₃ :
          s ∈ closedBall ((2 : ℂ) + (s.im : ℂ) * I) (2 - σ - 3 * min δ (1 / 4) / 4) := by
        rw [mem_closedBall, dist_eq_norm, hsc_norm]; linarith
      have hneg_re_le : -(L s).re ≤ K * (Real.log (|s.im| + 2)) ^ θ :=
        (neg_le_abs (L s).re).trans ((Complex.abs_re_le_norm (L s)).trans (hLbd s hs_cballR₃))
      have hexp_eq : ‖riemannZeta s‖⁻¹ = Real.exp (-(L s).re) := by
        have hζs : ‖riemannZeta s‖ = Real.exp (L s).re := by
          rw [← Complex.norm_exp]; exact congrArg norm (hLeq hs_ballR₀).symm
        rw [hζs, Real.exp_neg]
      rw [norm_inv, hexp_eq]
      exact (Real.exp_le_exp.mpr hneg_re_le).trans (hexp_bd (|s.im| + 2) (by linarith))⟩
  refine ⟨C, hC, fun s hs him ↦ ?_⟩
  simpa [norm_inv] using hbound s (by linarith [min_le_left δ (1 / 4)]) him

/-- Under `QuasiRiemannHypothesis σ` with $1 / 2 \le \sigma \le 1$, for every $\delta > 0$ there
exists $C > 0$ such that
$\lVert (\zeta' / \zeta)(s) \rVert \le C\,\log(|\mathrm{Im}(s)| + 2)$ whenever
$\mathrm{Re}(s) \ge \sigma + \delta$ and $|\mathrm{Im}(s)| \ge 1$. -/
theorem QuasiRiemannHypothesis.exists_norm_logDeriv_riemannZeta_le_log_of_le_re {σ : ℝ}
    (hQRH : QuasiRiemannHypothesis σ) (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ s : ℂ, σ + δ ≤ s.re → 1 ≤ |s.im| →
      ‖logDeriv riemannZeta s‖ ≤ C * Real.log (|s.im| + 2) := by
  obtain ⟨K, hK, θ, hθ, hbranch⟩ :=
    exists_log_branch_bound_of_pos hQRH hσ_lo hσ_hi hδ
  obtain ⟨C₁, hC₁, hld_bd⟩ := RiemannZeta.norm_logDeriv_riemannZeta_le_of_three_halves_le_re
  have hmin_pos : 0 < min δ (1 / 4) := lt_min hδ (by norm_num)
  have hcont : ContinuousOn (logDeriv riemannZeta)
      {s : ℂ | σ + min δ (1 / 4) ≤ s.re ∧ 1 ≤ |s.im|} := by
    intro s hs
    have hs1 : s ≠ 1 := fun h ↦ by
      have := hs.2
      rw [h, Complex.one_im, abs_zero] at this
      linarith
    have hdiff_on : DifferentiableOn ℂ riemannZeta ({1}ᶜ) := fun z hz ↦
      (differentiableAt_riemannZeta hz).differentiableWithinAt
    have hderiv_diff : DifferentiableAt ℂ (deriv riemannZeta) s :=
      (hdiff_on.deriv isOpen_compl_singleton s hs1).differentiableAt
        (isOpen_compl_singleton.mem_nhds hs1)
    have hζ_ne : riemannZeta s ≠ 0 :=
      hQRH.riemannZeta_ne_zero_of_lt_re (by linarith [hs.1]) (by linarith [hs.1]) hs1
    have hcont_ld : ContinuousAt (fun z ↦ deriv riemannZeta z / riemannZeta z) s :=
      hderiv_diff.continuousAt.div (differentiableAt_riemannZeta hs1).continuousAt hζ_ne
    change ContinuousWithinAt (fun z ↦ deriv riemannZeta z / riemannZeta z)
      {s : ℂ | σ + min δ (1 / 4) ≤ s.re ∧ 1 ≤ |s.im|} s
    exact hcont_ld.continuousWithinAt
  obtain ⟨C, hC, hbound⟩ := exists_bound_of_three_halves_and_tail (α := σ + min δ (1 / 4))
    hcont (fun u hu ↦ log_add_two_ge_one hu)
    ⟨C₁, hC₁, fun s hs him ↦ by
      calc ‖logDeriv riemannZeta s‖ ≤ C₁ := hld_bd s hs
        _ = C₁ * 1 := (mul_one _).symm
        _ ≤ C₁ * Real.log (|s.im| + 2) :=
            mul_le_mul_of_nonneg_left (log_add_two_ge_one him) hC₁.le⟩
    ⟨4 * K / min δ (1 / 4), by positivity, fun s hs_lo hs_hi him ↦ by
      obtain ⟨L, hLd, hLeq, hLbd⟩ := hbranch s.im him
      let c : ℂ := (2 : ℂ) + (s.im : ℂ) * I
      have hsc_norm := norm_sub_two_add_im_mul_I hs_hi
      have hs_ballR₀ : s ∈ ball c (2 - σ - min δ (1 / 4) / 4) := by
        rw [mem_ball, dist_eq_norm, hsc_norm]; linarith
      have hsub_R₃ : closedBall s (min δ (1 / 4) / 4) ⊆
          closedBall c (2 - σ - 3 * min δ (1 / 4) / 4) := by
        intro w hw
        have hws : ‖w - s‖ ≤ min δ (1 / 4) / 4 := by
          simpa [mem_closedBall, dist_eq_norm] using hw
        have htri : ‖w - c‖ ≤ ‖w - s‖ + ‖s - c‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (w - s) (s - c)
        rw [mem_closedBall, dist_eq_norm]
        linarith
      have hsub_R₀ : closedBall s (min δ (1 / 4) / 4) ⊆
          ball c (2 - σ - min δ (1 / 4) / 4) := fun w hw ↦ by
        have hw3 : ‖w - c‖ ≤ 2 - σ - 3 * min δ (1 / 4) / 4 := by
          simpa [mem_closedBall, dist_eq_norm] using hsub_R₃ hw
        rw [mem_ball, dist_eq_norm]
        linarith
      have hdiffcl : DiffContOnCl ℂ L (ball s (min δ (1 / 4) / 4)) := by
        have hcl : closure (ball s (min δ (1 / 4) / 4)) ⊆
            ball c (2 - σ - min δ (1 / 4) / 4) := by
          rw [closure_ball s (by positivity)]
          exact hsub_R₀
        exact ⟨hLd.mono (ball_subset_closedBall.trans hsub_R₀), hLd.continuousOn.mono hcl⟩
      have hlog_ge : 1 ≤ Real.log (|s.im| + 2) := log_add_two_ge_one (by linarith)
      have hsphere : ∀ w ∈ sphere s (min δ (1 / 4) / 4), ‖L w‖ ≤ K * Real.log (|s.im| + 2) := by
        intro w hw
        have hw3 : w ∈ closedBall c (2 - σ - 3 * min δ (1 / 4) / 4) :=
          hsub_R₃ (sphere_subset_closedBall hw)
        have h1 := hLbd w hw3
        have hpow : (Real.log (|s.im| + 2)) ^ θ ≤ Real.log (|s.im| + 2) := by
          calc (Real.log (|s.im| + 2)) ^ θ ≤ (Real.log (|s.im| + 2)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hlog_ge hθ.2.le
            _ = Real.log (|s.im| + 2) := Real.rpow_one _
        exact h1.trans (mul_le_mul_of_nonneg_left hpow hK.le)
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        (by positivity : 0 < min δ (1 / 4) / 4) hdiffcl hsphere
      have hderiv_eq : deriv L s = logDeriv riemannZeta s :=
        TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp isOpen_ball hLd hLeq hs_ballR₀
      rw [← hderiv_eq]
      calc ‖deriv L s‖ ≤ (K * Real.log (|s.im| + 2)) / (min δ (1 / 4) / 4) := hcauchy
        _ = (4 * K / min δ (1 / 4)) * Real.log (|s.im| + 2) := by ring⟩
  exact ⟨C, hC, fun s hs him ↦ hbound s (by linarith [min_le_left δ (1 / 4)]) him⟩

/-! ### 3. Lindelöf Consequences and Unconditional Base-Case Witness -/

/-- Under `QuasiRiemannHypothesis σ` ($\sigma \le 1$), vertical-line Lindelöf growth
`LindelofHypothesisOn α` holds on every vertical line $\alpha > \sigma$. -/
theorem QuasiRiemannHypothesis.lindelofHypothesisOn_of_lt {σ : ℝ}
    (hQRH : QuasiRiemannHypothesis σ) (hσ₁ : σ ≤ 1) {α : ℝ} (hα : σ < α) :
    LindelofHypothesisOn α := by
  by_cases hhalf : 1 / 2 ≤ σ
  · rw [lindelofHypothesisOn_iff]
    intro ε hε
    obtain ⟨C, hC, hbd⟩ :=
      hQRH.exists_norm_riemannZeta_le_rpow_of_le_re hhalf hσ₁ (sub_pos.mpr hα) hε
    rw [isBigO_iff]
    refine ⟨C * 3 ^ ε, eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
    have ht_nonneg : 0 ≤ t := by linarith
    have hre : σ + (α - σ) ≤ ((α : ℂ) + (t : ℂ) * I).re := by simp
    have him : 1 ≤ |((α : ℂ) + (t : ℂ) * I).im| := by simpa [abs_of_nonneg ht_nonneg] using ht
    have hzeta := hbd ((α : ℂ) + (t : ℂ) * I) hre him
    have him_eq : |((α : ℂ) + (t : ℂ) * I).im| = t := by simp [abs_of_nonneg ht_nonneg]
    rw [him_eq] at hzeta
    have h3t : (t + 2) ^ ε ≤ 3 ^ ε * t ^ ε := by
      rw [← Real.mul_rpow (by norm_num) ht_nonneg]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hε.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_nonneg ε)]
    calc ‖riemannZeta (α + t * I)‖ ≤ C * (t + 2) ^ ε := hzeta
      _ ≤ C * (3 ^ ε * t ^ ε) := mul_le_mul_of_nonneg_left h3t hC.le
      _ = C * 3 ^ ε * t ^ ε := by ring
  · exact absurd hQRH (not_quasiRiemannHypothesis_of_lt_half (not_le.mp hhalf))

/-- Under `RiemannHypothesis`, vertical-line Lindelöf growth `LindelofHypothesisOn α` holds on
every vertical line $\alpha > 1 / 2$. -/
theorem RiemannHypothesis.lindelofHypothesisOn_of_half_lt (hRH : RiemannHypothesis) {α : ℝ}
    (hα : 1 / 2 < α) : LindelofHypothesisOn α :=
  (quasiRiemannHypothesis_half_iff.mpr hRH).lindelofHypothesisOn_of_lt (by norm_num) hα

/-- Unconditional concrete base-case witness from `quasiRiemannHypothesis_one`: for every
$\delta > 0$ and $\varepsilon > 0$ there exists $C > 0$ such that
$\lVert \zeta(s) \rVert^{-1} \le C\,(|\mathrm{Im}(s)| + 2)^{\varepsilon}$ whenever
$\mathrm{Re}(s) \ge 1 + \delta$ and $|\mathrm{Im}(s)| \ge 1$. -/
theorem RiemannZeta.exists_inv_norm_riemannZeta_le_rpow_of_one_lt_re {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C > 0, ∀ s : ℂ, 1 + δ ≤ s.re → 1 ≤ |s.im| →
      ‖riemannZeta s‖⁻¹ ≤ C * (|s.im| + 2) ^ ε :=
  quasiRiemannHypothesis_one.exists_inv_norm_riemannZeta_le_rpow_of_le_re
    (by norm_num) le_rfl hδ hε
