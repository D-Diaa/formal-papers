module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.SiegelTheorem
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds

/-!
# Reciprocal Bounds for Dirichlet `L`-Functions and `riemannZeta₁` on Zero-Free Regions

This module proves uniform reciprocal bounds for Dirichlet `L`-functions on Siegel's zero-free
region and for `riemannZeta₁` on the classical de la Vallée Poussin zero-free region, together with
the Euler-product lower bound for `∏_{p ∣ q} (1 - p⁻ˢ)` on `Re s ≥ 3 / 4`:

- `ArithmeticFunction.exists_norm_inv_LFunction_le_siegel`: for every `ε > 0`, there exist
  `c, C > 0` such that every nonprincipal Dirichlet character `χ` modulo `q` is nonzero on
  `1 - min (c / (log (q * (|Im s| + 4)) + 2)) (c * q ^ (-ε)) ≤ Re s ≤ 2` and satisfies
  `‖(χ.LFunction s)⁻¹‖ ≤ C * (log (q * (|Im s| + 4)) + q ^ ε + 2)`.
- `ArithmeticFunction.exists_norm_inv_riemannZeta_le_zeroFree`: uniform zero-freeness of
  `riemannZeta₁` and bound `‖(s - 1) / riemannZeta₁ s‖ ≤ C * (log (|Im s| + 4) + 2)` on
  `1 - c / (log (|Im s| + 4) + 2) ≤ Re s`.
- `ArithmeticFunction.norm_inv_eulerProd_le_sq`: on `3 / 4 ≤ Re s`, the finite Euler factor
  `∏_{p ∣ q} (1 - p⁻ˢ)` is nonzero with reciprocal norm at most `q ^ 2`.

## Main declarations

- `ArithmeticFunction.exists_norm_inv_LFunction_le_siegel`
- `ArithmeticFunction.exists_norm_inv_riemannZeta_le_zeroFree`
- `ArithmeticFunction.norm_inv_eulerProd_le_sq`
-/

@[expose] public section

open Complex Finset Metric Real Set Topology

namespace ArithmeticFunction

private lemma re_inv_le_two_mul_of_re_le {x x₀ y : ℝ}
    (hx : 0 < x) (hxx₀ : x ≤ x₀) (hx₀2 : x₀ ≤ 2 * x) :
    x / (x ^ 2 + y ^ 2) ≤ 2 * (x₀ / (x₀ ^ 2 + y ^ 2)) := by
  have hd1 : 0 < x ^ 2 + y ^ 2 := by nlinarith [sq_pos_of_pos hx, sq_nonneg y]
  have hx₀_pos : 0 < x₀ := hx.trans_le hxx₀
  have hd2 : 0 < x₀ ^ 2 + y ^ 2 := by nlinarith [sq_pos_of_pos hx₀_pos, sq_nonneg y]
  rw [mul_div_assoc', div_le_div_iff₀ hd1 hd2]
  have h1 : x * x₀ * (x₀ - 2 * x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have h2 : (x - 2 * x₀) * y ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg y)
  nlinarith

private lemma hasDerivAt_log_normSq_add_mul_I {f : ℂ → ℂ} {u t : ℝ}
    (hf : DifferentiableAt ℂ f ((u : ℂ) + t * I)) (hf0 : f ((u : ℂ) + t * I) ≠ 0) :
    HasDerivAt (fun v : ℝ ↦ Real.log (Complex.normSq (f ((v : ℂ) + t * I))))
      (2 * (logDeriv f ((u : ℂ) + t * I)).re) u := by
  let g : ℝ → ℂ := fun v ↦ f ((v : ℂ) + t * I)
  have hg : HasDerivAt g (deriv f ((u : ℂ) + t * I)) u := by
    have h1 : HasDerivAt (fun z : ℂ ↦ z + (t : ℂ) * I) 1 (u : ℂ) :=
      (hasDerivAt_id (u : ℂ)).add_const ((t : ℂ) * I)
    have h2 : HasDerivAt (fun z : ℂ ↦ f (z + (t : ℂ) * I)) (deriv f ((u : ℂ) + t * I) * 1)
        (u : ℂ) :=
      hf.hasDerivAt.comp (u : ℂ) h1
    simpa [g] using h2.comp_ofReal
  have hre : HasDerivAt (fun v : ℝ ↦ (g v).re) (deriv f ((u : ℂ) + t * I)).re u := by
    simpa [Function.comp_def, Complex.reCLM_apply] using
      (Complex.reCLM.hasFDerivAt.comp u hg.hasFDerivAt).hasDerivAt
  have him : HasDerivAt (fun v : ℝ ↦ (g v).im) (deriv f ((u : ℂ) + t * I)).im u := by
    simpa [Function.comp_def, Complex.imCLM_apply] using
      (Complex.imCLM.hasFDerivAt.comp u hg.hasFDerivAt).hasDerivAt
  have hns : HasDerivAt (fun v : ℝ ↦ Complex.normSq (g v))
      (2 * (g u).re * (deriv f ((u : ℂ) + t * I)).re +
        2 * (g u).im * (deriv f ((u : ℂ) + t * I)).im) u := by
    have hsq : HasDerivAt (fun v : ℝ ↦ (g v).re * (g v).re + (g v).im * (g v).im)
        (2 * (g u).re * (deriv f ((u : ℂ) + t * I)).re +
          2 * (g u).im * (deriv f ((u : ℂ) + t * I)).im) u :=
      ((hre.mul hre).add (him.mul him)).congr_deriv (by ring)
    have heq : (fun v : ℝ ↦ Complex.normSq (g v)) =
        (fun v : ℝ ↦ (g v).re * (g v).re + (g v).im * (g v).im) := by
      ext v; rw [Complex.normSq_apply]
    rwa [heq]
  have hns_pos : 0 < Complex.normSq (g u) := Complex.normSq_pos.mpr hf0
  refine (hns.log hns_pos.ne').congr_deriv ?_
  rw [logDeriv_apply, Complex.div_re, Complex.normSq_apply]
  change (2 * (g u).re * (deriv f ((u : ℂ) + t * I)).re +
      2 * (g u).im * (deriv f ((u : ℂ) + t * I)).im) /
      ((g u).re * (g u).re + (g u).im * (g u).im) =
    2 * ((deriv f ((u : ℂ) + t * I)).re * (g u).re / ((g u).re * (g u).re + (g u).im * (g u).im) +
      (deriv f ((u : ℂ) + t * I)).im * (g u).im / ((g u).re * (g u).re + (g u).im * (g u).im))
  ring

private lemma norm_inv_le_of_zeroFree_landau {f : ℂ → ℂ} {η t M B_ld σ : ℝ}
    (hf_diff : Differentiable ℂ f)
    (hη0 : 0 < η) (hη32 : η ≤ 1 / 32) (hM : 0 < M) (hB : 0 ≤ B_ld)
    (hs₀_ne : f ((1 + η : ℝ) + t * I) ≠ 0)
    (hbound : ∀ z ∈ closedBall ((1 + η : ℝ) + t * I) (1 / 2),
      ‖f z‖ ≤ Real.exp M * ‖f ((1 + η : ℝ) + t * I)‖)
    (hzf : ∀ ρ ∈ closedBall ((1 + η : ℝ) + t * I) (1 / 4), f ρ = 0 → ρ.re ≤ 1 - 3 * η)
    (hld_s₀ : (logDeriv f ((1 + η : ℝ) + t * I)).re ≤ B_ld)
    (hσ_lo : 1 - η ≤ σ) (hσ_hi : σ ≤ 1 + η) :
    f ((σ : ℂ) + t * I) ≠ 0 ∧
      ‖(f ((σ : ℂ) + t * I))⁻¹‖ ≤
        Real.exp (2 * η * (2 * B_ld + 300 * M)) * ‖(f ((1 + η : ℝ) + t * I))⁻¹‖ := by
  classical
  let s₀ : ℂ := (1 + η : ℝ) + t * I
  let D := MeromorphicOn.divisor f (closedBall s₀ (1 / 4))
  have hD_fin : Function.HasFiniteSupport D := D.finiteSupport (isCompact_closedBall s₀ (1 / 4))
  let S : Finset ℂ := hD_fin.toFinset
  have hf_an : AnalyticOnNhd ℂ f (closedBall s₀ (1 / 2)) :=
    (hf_diff.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  have hf_half : AnalyticOnNhd ℂ f (closedBall s₀ (1 / 4)) :=
    hf_an.mono (closedBall_subset_closedBall (by norm_num))
  have hD_nonneg : ∀ ρ, 0 ≤ D ρ := fun ρ ↦ MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_half ρ
  have hS_info : ∀ ρ ∈ S, ρ ∈ closedBall s₀ (1 / 4) ∧ f ρ = 0 := by
    intro ρ hρ
    have hDne : D ρ ≠ 0 := (Set.Finite.mem_toFinset hD_fin).mp hρ
    have hρB : ρ ∈ closedBall s₀ (1 / 4) := D.supportWithinDomain hDne
    have hρ0 : f ρ = 0 := by
      by_contra hne
      have h0 : D ρ = 0 := by
        rw [hf_half.meromorphicOn.divisor_apply hρB,
          (hf_half ρ hρB).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne]
        rfl
      exact hDne h0
    exact ⟨hρB, hρ0⟩
  have hz_mem_ball : ∀ u ∈ Icc σ (1 + η), (u : ℂ) + t * I ∈ closedBall s₀ (1 / 8) := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm]
    have heq : ((u : ℂ) + t * I) - s₀ = (((u - (1 + η) : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp [s₀]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hu.2])]
    linarith [hu.1, hσ_lo]
  have hz_ne_zero : ∀ u ∈ Icc σ (1 + η), f ((u : ℂ) + t * I) ≠ 0 := by
    intro u hu h0
    have hball : (u : ℂ) + t * I ∈ closedBall s₀ (1 / 4) :=
      closedBall_subset_closedBall (by norm_num) (hz_mem_ball u hu)
    have hre := hzf _ hball h0
    have hure : ((u : ℂ) + t * I).re = u := by simp
    rw [hure] at hre
    linarith [hu.1, hσ_lo]
  have hf_sum : ∀ z : ℂ,
      ∑ᶠ ρ, (D ρ : ℂ) / (z - ρ) = ∑ ρ ∈ S, (D ρ : ℂ) / (z - ρ) := by
    intro z
    refine finsum_eq_sum_of_support_subset _ fun ρ hρ ↦ ?_
    rw [Function.mem_support] at hρ
    exact (Set.Finite.mem_toFinset hD_fin).mpr fun h0 ↦ hρ (by simp [h0])
  have hlandau_s₀ :
      ∑ ρ ∈ S, (D ρ : ℝ) * ((s₀ - ρ)⁻¹).re ≤ B_ld + 100 * M := by
    have h1 := MeasureTheory.PolynomialSiegelWalfisz.landau_logDeriv_bound (R := 1 / 2)
      (by norm_num) hM hf_an hs₀_ne hbound s₀ (mem_closedBall_self (by norm_num)) hs₀_ne
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, hf_sum s₀] at h1
    have hre := (Complex.abs_re_le_norm _).trans h1
    rw [Complex.sub_re, Complex.re_sum] at hre
    have hsum_eq : (∑ ρ ∈ S, ((D ρ : ℂ) / (s₀ - ρ)).re) =
        ∑ ρ ∈ S, (D ρ : ℝ) * ((s₀ - ρ)⁻¹).re := by
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [div_eq_mul_inv, show (D ρ : ℂ) = ((D ρ : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul]
    rw [hsum_eq] at hre
    have h50 : 50 * M / (1 / 2 : ℝ) = 100 * M := by ring
    linarith [(abs_le.mp hre).1]
  have hld_u : ∀ u ∈ Icc σ (1 + η),
      (logDeriv f ((u : ℂ) + t * I)).re ≤ 2 * B_ld + 300 * M := by
    intro u hu
    let z : ℂ := (u : ℂ) + t * I
    have hz_ball : z ∈ closedBall s₀ (1 / 8) := hz_mem_ball u hu
    have hz_ne : f z ≠ 0 := hz_ne_zero u hu
    have h1 := MeasureTheory.PolynomialSiegelWalfisz.landau_logDeriv_bound (R := 1 / 2)
      (by norm_num) hM hf_an hs₀_ne hbound z (by
        rw [show (1 / 2 : ℝ) / 4 = 1 / 8 by norm_num]; exact hz_ball) hz_ne
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num, hf_sum z] at h1
    have hre := (Complex.abs_re_le_norm _).trans h1
    rw [Complex.sub_re, Complex.re_sum] at hre
    have hsum_eq : (∑ ρ ∈ S, ((D ρ : ℂ) / (z - ρ)).re) =
        ∑ ρ ∈ S, (D ρ : ℝ) * ((z - ρ)⁻¹).re := by
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [div_eq_mul_inv, show (D ρ : ℂ) = ((D ρ : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul]
    rw [hsum_eq] at hre
    have hcomp : ∑ ρ ∈ S, (D ρ : ℝ) * ((z - ρ)⁻¹).re ≤
        2 * ∑ ρ ∈ S, (D ρ : ℝ) * ((s₀ - ρ)⁻¹).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ hρ ↦ ?_
      obtain ⟨hρB, hρ0⟩ := hS_info ρ hρ
      have hρ_re : ρ.re ≤ 1 - 3 * η := hzf ρ hρB hρ0
      have hx_pos : 0 < z.re - ρ.re := by
        have hzu : z.re = u := by simp [z]
        linarith [hu.1]
      have hxx₀ : z.re - ρ.re ≤ s₀.re - ρ.re := by
        have hzu : z.re = u := by simp [z]
        have hsre : s₀.re = 1 + η := by simp [s₀]
        linarith [hu.2]
      have hx₀2 : s₀.re - ρ.re ≤ 2 * (z.re - ρ.re) := by
        have hzu : z.re = u := by simp [z]
        have hsre : s₀.re = 1 + η := by simp [s₀]
        linarith [hu.1]
      have hy_eq : (z - ρ).im = (s₀ - ρ).im := by simp [z, s₀]
      have hre_z : ((z - ρ)⁻¹).re = (z.re - ρ.re) / ((z.re - ρ.re) ^ 2 + (z - ρ).im ^ 2) := by
        rw [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, sq, sq]
      have hre_s₀ : ((s₀ - ρ)⁻¹).re =
          (s₀.re - ρ.re) / ((s₀.re - ρ.re) ^ 2 + (s₀ - ρ).im ^ 2) := by
        rw [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, sq, sq]
      rw [hre_z, hre_s₀, ← hy_eq]
      have hDnn : (0 : ℝ) ≤ (D ρ : ℝ) := by exact_mod_cast hD_nonneg ρ
      have hinv := re_inv_le_two_mul_of_re_le (y := (z - ρ).im) hx_pos hxx₀ hx₀2
      calc
        (D ρ : ℝ) * ((z.re - ρ.re) / ((z.re - ρ.re) ^ 2 + (z - ρ).im ^ 2))
          ≤ (D ρ : ℝ) * (2 * ((s₀.re - ρ.re) / ((s₀.re - ρ.re) ^ 2 + (z - ρ).im ^ 2))) :=
            mul_le_mul_of_nonneg_left hinv hDnn
        _ = 2 * ((D ρ : ℝ) * ((s₀.re - ρ.re) / ((s₀.re - ρ.re) ^ 2 + (z - ρ).im ^ 2))) := by
            ring
    have h50 : 50 * M / (1 / 2 : ℝ) = 100 * M := by ring
    linarith [(abs_le.mp hre).2]
  let φ : ℝ → ℝ := fun u ↦ Real.log (Complex.normSq (f ((u : ℂ) + t * I)))
  have hφ_deriv : ∀ u ∈ Icc σ (1 + η),
      HasDerivAt φ (2 * (logDeriv f ((u : ℂ) + t * I)).re) u := fun u hu ↦
    hasDerivAt_log_normSq_add_mul_I (hf_diff _) (hz_ne_zero u hu)
  let K : ℝ := 2 * (2 * B_ld + 300 * M)
  let Bfn : ℝ → ℝ := fun u ↦ φ σ + K * (u - σ)
  have hmvt := image_le_of_deriv_right_le_deriv_boundary
    (fun u hu ↦ (hφ_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hφ_deriv u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (le_of_eq (by simp))
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    (fun u _ ↦ ((hasDerivAt_const u (φ σ)).add
      (((hasDerivAt_id u).sub_const σ).const_mul K)).hasDerivWithinAt)
    (fun u hu ↦ by
      have := hld_u u (Ico_subset_Icc_self hu)
      dsimp only [K]; linarith)
    (Set.right_mem_Icc.mpr hσ_hi)
  have hmvt_le : φ (1 + η) ≤ φ σ + K * (1 + η - σ) := by
    simpa [Bfn] using hmvt
  have hK_nn : 0 ≤ K := by positivity
  have hlen : 1 + η - σ ≤ 2 * η := by linarith
  have hφ_diff : φ (1 + η) - φ σ ≤ 4 * η * (2 * B_ld + 300 * M) := by
    have h1 : K * (1 + η - σ) ≤ K * (2 * η) := mul_le_mul_of_nonneg_left hlen hK_nn
    dsimp only [K] at hmvt_le h1
    linarith only [hmvt_le, h1]
  have hσ_ne : f ((σ : ℂ) + t * I) ≠ 0 := hz_ne_zero σ (left_mem_Icc.mpr hσ_hi)
  have hns1 : 0 < Complex.normSq (f ((σ : ℂ) + t * I)) := Complex.normSq_pos.mpr hσ_ne
  have hns2 : 0 < Complex.normSq (f s₀) := Complex.normSq_pos.mpr hs₀_ne
  have hratio_log : Real.log (Complex.normSq (f s₀) / Complex.normSq (f ((σ : ℂ) + t * I))) ≤
      4 * η * (2 * B_ld + 300 * M) := by
    rw [Real.log_div hns2.ne' hns1.ne']
    exact hφ_diff
  have hratio : Complex.normSq (f s₀) / Complex.normSq (f ((σ : ℂ) + t * I)) ≤
      Real.exp (4 * η * (2 * B_ld + 300 * M)) := by
    rwa [← Real.log_le_iff_le_exp (div_pos hns2 hns1)]
  have hsq : ‖(f ((σ : ℂ) + t * I))⁻¹‖ ^ 2 ≤
      (Real.exp (2 * η * (2 * B_ld + 300 * M)) * ‖(f s₀)⁻¹‖) ^ 2 := by
    rw [norm_inv, norm_inv, mul_pow, inv_pow, inv_pow, ← Real.exp_nat_mul,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hmul : (Complex.normSq (f ((σ : ℂ) + t * I)))⁻¹ ≤
        Real.exp (2 * (2 * η * (2 * B_ld + 300 * M))) * (Complex.normSq (f s₀))⁻¹ := by
      calc
        (Complex.normSq (f ((σ : ℂ) + t * I)))⁻¹
          = (Complex.normSq (f s₀) / Complex.normSq (f ((σ : ℂ) + t * I))) *
              (Complex.normSq (f s₀))⁻¹ := by field_simp [hns2.ne']
        _ ≤ Real.exp (4 * η * (2 * B_ld + 300 * M)) * (Complex.normSq (f s₀))⁻¹ :=
            mul_le_mul_of_nonneg_right hratio (inv_nonneg.mpr hns2.le)
        _ = Real.exp (2 * (2 * η * (2 * B_ld + 300 * M))) * (Complex.normSq (f s₀))⁻¹ := by
            ring_nf
    simpa [Nat.cast_ofNat] using hmul
  exact ⟨hσ_ne, le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq⟩

/-- **Uniform reciprocal bound for nonprincipal Dirichlet `L`-functions on Siegel's zero-free
region.** For every `ε > 0`, there exist `c, C > 0` such that every nonprincipal `χ` modulo `q`
is nonzero on `1 - min (c / (log (q * (|Im s| + 4)) + 2)) (c * q ^ (-ε)) ≤ Re s ≤ 2` and satisfies
`‖(χ.LFunction s)⁻¹‖ ≤ C * (log (q * (|Im s| + 4)) + q ^ ε + 2)`. -/
theorem exists_norm_inv_LFunction_le_siegel (ε : ℝ) (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → ∀ s : ℂ,
        1 - min (c / (Real.log ((q : ℝ) * (|s.im| + 4)) + 2)) (c * (q : ℝ) ^ (-ε)) ≤ s.re →
        s.re ≤ 2 →
        χ.LFunction s ≠ 0 ∧
          ‖(χ.LFunction s)⁻¹‖ ≤ C * (Real.log ((q : ℝ) * (|s.im| + 4)) + (q : ℝ) ^ ε + 2) := by
  obtain ⟨c_zf, hc_zf_pos, hzf⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_LFunction_zeroFree_region_siegel (ε := ε) hε
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_norm_logDeriv_LFunction_le_inv_add
  let c : ℝ := min (1 / 32) (c_zf / 10)
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_le32 : c ≤ 1 / 32 := min_le_left _ _
  have hc_le_zf : 10 * c ≤ c_zf := by have : c ≤ c_zf / 10 := min_le_right _ _; linarith
  let K_M : ℝ := 4 + 2 / ε + |Real.log (1 / c)|
  have hK_M_pos : 0 < K_M := by positivity
  let K_exp : ℝ := Real.exp (2 * (2 + 2 * C₁ / 32 + 300 * K_M))
  let C : ℝ := K_exp * max 64 (3 / c)
  refine ⟨c, C, hc_pos, by positivity, fun q _ χ hχ s hs_lo hs_hi ↦ ?_⟩
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq_pos : (0 : ℝ) < q := by positivity
  let lg : ℝ := Real.log ((q : ℝ) * (|s.im| + 4)) + 2
  have hlg_ge2 : 2 ≤ lg := by
    have : 1 ≤ (q : ℝ) * (|s.im| + 4) := by nlinarith [abs_nonneg s.im]
    linarith [Real.log_nonneg this]
  let qeps : ℝ := (q : ℝ) ^ ε
  have hqeps_ge1 : 1 ≤ qeps := Real.one_le_rpow h1q hε.le
  let D_q : ℝ := max lg qeps
  have hD_ge2 : 2 ≤ D_q := le_trans hlg_ge2 (le_max_left _ _)
  let η : ℝ := c / D_q
  have hη_pos : 0 < η := div_pos hc_pos (by positivity)
  have hη_le32 : η ≤ 1 / 32 := (div_le_self hc_pos.le (by linarith)).trans hc_le32
  have hη_eq_min : η = min (c / lg) (c * (q : ℝ) ^ (-ε)) := by
    rw [Real.rpow_neg hq_pos.le, ← div_eq_mul_inv]
    dsimp only [η, D_q]
    by_cases h : lg ≤ qeps
    · have h' : lg ≤ (q : ℝ) ^ ε := h
      rw [max_eq_right h, min_eq_right (div_le_div_of_nonneg_left hc_pos.le (by positivity) h')]
    · push Not at h
      have h' : (q : ℝ) ^ ε ≤ lg := h.le
      rw [max_eq_left h.le, min_eq_left (div_le_div_of_nonneg_left hc_pos.le (by positivity) h')]
  have hs_ge_η : 1 - η ≤ s.re := by linarith [hη_eq_min]
  have h_rhs : lg + qeps = Real.log ((q : ℝ) * (|s.im| + 4)) + (q : ℝ) ^ ε + 2 := by
    dsimp only [lg, qeps]; ring
  by_cases hright : 1 + η ≤ s.re
  · have hne : χ.LFunction s ≠ 0 :=
      χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by linarith)
    have hbd := MeasureTheory.PolynomialSiegelWalfisz.norm_inv_LFunction_le χ (by linarith)
    have hinv_le : (s.re - 1)⁻¹ + 2 ≤ 3 / η := by
      have h1 : (s.re - 1)⁻¹ ≤ η⁻¹ := inv_anti₀ hη_pos (by linarith)
      have h2 : (2 : ℝ) ≤ 2 * η⁻¹ := le_mul_of_one_le_right zero_le_two (by
        rw [one_le_inv₀ hη_pos]; linarith)
      rw [div_eq_mul_inv]; linarith
    have h3η : 3 / η ≤ C * (lg + qeps) := by
      have hK1 : 1 ≤ K_exp := Real.one_le_exp (by positivity)
      have hmax : 3 / c ≤ max 64 (3 / c) := le_max_right (64 : ℝ) (3 / c)
      have h1 : 3 / η = (3 / c) * D_q := by dsimp only [η]; field_simp
      have hD_le : D_q ≤ lg + qeps := max_le (by linarith) (by linarith)
      calc
        3 / η = (3 / c) * D_q := h1
        _ ≤ max 64 (3 / c) * (lg + qeps) := mul_le_mul hmax hD_le (by positivity) (by positivity)
        _ = 1 * (max 64 (3 / c) * (lg + qeps)) := (one_mul _).symm
        _ ≤ K_exp * (max 64 (3 / c) * (lg + qeps)) :=
            mul_le_mul_of_nonneg_right hK1 (by positivity)
        _ = K_exp * max 64 (3 / c) * (lg + qeps) := by ring
    rw [← h_rhs]
    exact ⟨hne, hbd.trans (hinv_le.trans h3η)⟩
  · push Not at hright
    let s₀ : ℂ := (1 + η : ℝ) + s.im * I
    have hs₀_re : s₀.re = 1 + η := by simp [s₀]
    have hs₀_gt1 : 1 < s₀.re := by linarith
    have hs₀_ne : χ.LFunction s₀ ≠ 0 :=
      χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs₀_gt1.le
    have hinv_s₀_le : ‖(χ.LFunction s₀)⁻¹‖ ≤ 2 / η := by
      have h1 := MeasureTheory.PolynomialSiegelWalfisz.norm_inv_LFunction_le χ hs₀_gt1
      rw [hs₀_re, add_sub_cancel_left] at h1
      have h2le : (2 : ℝ) ≤ η⁻¹ := by rw [le_inv_comm₀ zero_lt_two hη_pos]; linarith
      rw [div_eq_mul_inv]; linarith
    let M : ℝ := Real.log (4 * (q : ℝ) * (|s.im| + 4) / η)
    have hM_pos : 0 < M := Real.log_pos (by
      rw [one_lt_div hη_pos]; nlinarith [abs_nonneg s.im])
    have hbound : ∀ z ∈ closedBall s₀ (1 / 2),
        ‖χ.LFunction z‖ ≤ Real.exp M * ‖χ.LFunction s₀‖ := by
      intro z hz
      have hdz : ‖z - s₀‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
      have hz_re : 1 / 2 ≤ z.re := by
        have := (Complex.abs_re_le_norm (z - s₀)).trans hdz
        rw [Complex.sub_re, hs₀_re] at this; linarith [(abs_le.mp this).1]
      have hz_re_hi : z.re ≤ 2 := by
        have := (Complex.abs_re_le_norm (z - s₀)).trans hdz
        rw [Complex.sub_re, hs₀_re] at this; linarith [(abs_le.mp this).2]
      have hz_im : |z.im| ≤ |s.im| + 1 / 2 := by
        have := (Complex.abs_im_le_norm (z - s₀)).trans hdz
        rw [Complex.sub_im] at this
        have hs₀im : s₀.im = s.im := by simp [s₀]
        rw [hs₀im] at this
        linarith [abs_sub_abs_le_abs_sub z.im s.im]
      have hzn : ‖z‖ ≤ |s.im| + 4 := by
        calc
          ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
          _ ≤ 2 + (|s.im| + 1 / 2) := by rw [abs_of_nonneg (by linarith)]; linarith
          _ ≤ |s.im| + 4 := by linarith
      have hLz : ‖χ.LFunction z‖ ≤ 2 * (q : ℝ) * (|s.im| + 4) := by
        have h1 := χ.norm_LFunction_le_level_mul_norm_div_re hχ (by linarith : 0 < z.re)
        refine h1.trans ?_
        rw [div_le_iff₀ (by linarith : 0 < z.re)]
        have hqzn : (q : ℝ) * ‖z‖ ≤ (q : ℝ) * (|s.im| + 4) :=
          mul_le_mul_of_nonneg_left hzn hq_pos.le
        have hnn : 0 ≤ (q : ℝ) * (|s.im| + 4) := by positivity
        nlinarith
      rw [Real.exp_log (by positivity)]
      have hpos_s₀ : 0 < ‖χ.LFunction s₀‖ := norm_pos_iff.mpr hs₀_ne
      rw [← div_le_iff₀ hpos_s₀, div_eq_mul_inv, ← norm_inv]
      calc
        ‖χ.LFunction z‖ * ‖(χ.LFunction s₀)⁻¹‖
          ≤ (2 * (q : ℝ) * (|s.im| + 4)) * (2 / η) :=
            mul_le_mul hLz hinv_s₀_le (norm_nonneg _) (by positivity)
        _ = 4 * (q : ℝ) * (|s.im| + 4) / η := by ring
    have hzf_ball : ∀ ρ ∈ closedBall s₀ (1 / 4), χ.LFunction ρ = 0 → ρ.re ≤ 1 - 3 * η := by
      intro ρ hρ hρ0
      by_contra hgt
      push Not at hgt
      apply hzf q χ hχ ρ _ hρ0
      have hdρ : ‖ρ - s₀‖ ≤ 1 / 4 := by simpa [mem_closedBall, dist_eq_norm] using hρ
      have hρ_im : |ρ.im| ≤ |s.im| + 1 := by
        have := (Complex.abs_im_le_norm (ρ - s₀)).trans hdρ
        have hs₀im : s₀.im = s.im := by simp [s₀]
        rw [Complex.sub_im, hs₀im] at this
        linarith [abs_sub_abs_le_abs_sub ρ.im s.im]
      have hlg_ρ : Real.log ((q : ℝ) * (|ρ.im| + 3)) + 2 ≤ lg := by
        have hle : (q : ℝ) * (|ρ.im| + 3) ≤ (q : ℝ) * (|s.im| + 4) :=
          mul_le_mul_of_nonneg_left (by linarith) hq_pos.le
        linarith [Real.log_le_log (by positivity) hle]
      have hlg_ρ_pos : 0 < Real.log ((q : ℝ) * (|ρ.im| + 3)) + 2 := by
        have : 1 ≤ (q : ℝ) * (|ρ.im| + 3) := by nlinarith [abs_nonneg ρ.im]
        linarith [Real.log_nonneg this]
      have h1 : 3 * η ≤ c_zf / (Real.log ((q : ℝ) * (|ρ.im| + 3)) + 2) := by
        have hstep1 : 3 * η ≤ 3 * (c / lg) := by
          have : η ≤ c / lg := by rw [hη_eq_min]; exact min_le_left _ _
          linarith
        have hstep2 : 3 * (c / lg) ≤ c_zf / lg := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact hstep1.trans (hstep2.trans (div_le_div_of_nonneg_left hc_zf_pos.le hlg_ρ_pos hlg_ρ))
      have h2 : 3 * η ≤ c_zf * (q : ℝ) ^ (-ε) := by
        have : η ≤ c * (q : ℝ) ^ (-ε) := by rw [hη_eq_min]; exact min_le_right _ _
        have hqnn : 0 ≤ (q : ℝ) ^ (-ε) := by positivity
        nlinarith [hc_le_zf]
      linarith [le_min h1 h2]
    have hld_s₀ : (logDeriv χ.LFunction s₀).re ≤ η⁻¹ + C₁ := by
      have hbd := hC₁ q χ s₀ hs₀_gt1
      rw [hs₀_re, add_sub_cancel_left] at hbd
      exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hbd
    have hM_le : M ≤ K_M * D_q := by
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          have hpow : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ zero_le_two h2 2
          have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          linarith only [hpow, hexp2, show (4 : ℝ) ≤ (2 : ℝ) ^ 2 by norm_num]
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) h4
      have hlog_Dq : Real.log D_q ≤ D_q :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have h1 : Real.log (1 / η) = Real.log (1 / c) + Real.log D_q := by
        rw [show (1 / η : ℝ) = (1 / c) * D_q by dsimp only [η]; field_simp,
          Real.log_mul (by positivity) (by positivity)]
      have h2 : M = Real.log 4 + (lg - 2) + Real.log (1 / η) := by
        dsimp only [M, lg]
        rw [show 4 * (q : ℝ) * (|s.im| + 4) / η = 4 * ((q : ℝ) * (|s.im| + 4)) * (1 / η) by ring,
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity)]
        ring
      have h3 : Real.log (1 / c) ≤ |Real.log (1 / c)| * D_q :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
      rw [h2, h1]
      have hD2 : (2 : ℝ) ≤ D_q := hD_ge2
      have hlgD : lg ≤ D_q := le_max_left _ _
      have h4_le : Real.log 4 + (lg - 2) ≤ 2 * D_q := by linarith only [hlog4, hlgD, hD2]
      have heps_nn : 0 ≤ (2 / ε) * D_q := by positivity
      dsimp only [K_M]
      linarith only [h4_le, hlog_Dq, h3, hD2, heps_nn]
    have hηM : η * M ≤ c * K_M := by
      calc
        η * M ≤ η * (K_M * D_q) := mul_le_mul_of_nonneg_left hM_le hη_pos.le
        _ = c * K_M := by dsimp only [η]; field_simp
    have hmain := norm_inv_le_of_zeroFree_landau
      (DirichletCharacter.differentiable_LFunction hχ) hη_pos hη_le32 hM_pos (by positivity)
      hs₀_ne hbound hzf_ball hld_s₀ hs_ge_η hright.le
    have hs_eq : (s.re : ℂ) + s.im * I = s := Complex.re_add_im s
    rw [hs_eq] at hmain
    have hexp_le : Real.exp (2 * η * (2 * (η⁻¹ + C₁) + 300 * M)) ≤ K_exp := by
      dsimp only [K_exp]
      refine Real.exp_le_exp.mpr ?_
      have h1 : η * (η⁻¹ + C₁) ≤ 1 + C₁ / 32 := by
        rw [mul_add, mul_inv_cancel₀ hη_pos.ne']
        have hmul : η * C₁ ≤ (1 / 32) * C₁ := mul_le_mul_of_nonneg_right hη_le32 hC₁_nn
        linarith only [hmul]
      have hc1 : c * K_M ≤ K_M := mul_le_of_le_one_left hK_M_pos.le (by linarith only [hc_le32])
      have hcomb : 2 * η * (2 * (η⁻¹ + C₁) + 300 * M) =
          4 * (η * (η⁻¹ + C₁)) + 600 * (η * M) := by ring
      rw [hcomb]
      linarith only [h1, hηM, hc1]
    refine ⟨hmain.1, hmain.2.trans ?_⟩
    have h3 : K_exp * (2 / η) ≤ C * (lg + qeps) := by
      have h1 : 2 / η = (2 / c) * D_q := by dsimp only [η]; field_simp
      have hmax : 2 / c ≤ max 64 (3 / c) :=
        (div_le_div_of_nonneg_right (by norm_num) hc_pos.le).trans (le_max_right 64 (3 / c))
      have hD_le : D_q ≤ lg + qeps := max_le (by linarith) (by linarith)
      dsimp only [C]
      rw [h1]
      calc
        K_exp * ((2 / c) * D_q) ≤ K_exp * (max 64 (3 / c) * (lg + qeps)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hmax hD_le (by positivity) (by positivity))
            (Real.exp_pos _).le
        _ = K_exp * max 64 (3 / c) * (lg + qeps) := by ring
    rw [← h_rhs]
    exact (mul_le_mul hexp_le hinv_s₀_le (norm_nonneg _) (Real.exp_pos _).le).trans h3

private lemma norm_riemannZeta₁_closedBall_bound {r₁ η t : ℝ}
    (hr₁_pos : 0 < r₁) (hη_pos : 0 < η) (hη_le32 : η ≤ 1 / 32) (hη_r1 : η ≤ r₁ / 8)
    {s₀ : ℂ} (hs₀_re : s₀.re = 1 + η) (hs₀_im : s₀.im = t)
    (hs₀_ne : riemannZeta₁ s₀ ≠ 0)
    (hinv_s₀_le : ‖(riemannZeta₁ s₀)⁻¹‖ ≤ (2 / r₁) * (2 / η)) :
    ∀ z ∈ closedBall s₀ (1 / 2),
      ‖riemannZeta₁ z‖ ≤ Real.exp (2 * Real.log (6 * (|t| + 4) / η)) * ‖riemannZeta₁ s₀‖ := by
  intro z hz
  have hdz : ‖z - s₀‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hz_re : 1 / 2 ≤ z.re := by
    have := (Complex.abs_re_le_norm (z - s₀)).trans hdz
    rw [Complex.sub_re, hs₀_re] at this; linarith [(abs_le.mp this).1]
  have hz_re_hi : z.re ≤ 2 := by
    have := (Complex.abs_re_le_norm (z - s₀)).trans hdz
    rw [Complex.sub_re, hs₀_re] at this; linarith [(abs_le.mp this).2]
  have hz_im : |z.im| ≤ |t| + 1 / 2 := by
    have := (Complex.abs_im_le_norm (z - s₀)).trans hdz
    rw [Complex.sub_im, hs₀_im] at this
    linarith [abs_sub_abs_le_abs_sub z.im t]
  have hzn : ‖z‖ ≤ |t| + 3 := by
    calc
      ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ 2 + (|t| + 1 / 2) := by rw [abs_of_nonneg (by linarith)]; linarith
      _ ≤ |t| + 3 := by linarith
  have hz1n : ‖z - 1‖ ≤ |t| + 2 := by
    calc
      ‖z - 1‖ ≤ |z.re - 1| + |z.im| := by
        simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (z - 1)
      _ ≤ 1 + (|t| + 1 / 2) := by
        have : |z.re - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩; linarith
      _ ≤ |t| + 2 := by linarith
  have hζ1z : ‖riemannZeta₁ z‖ ≤ 18 * (|t| + 4) ^ 2 := by
    have h0 := MeasureTheory.PolynomialSiegelWalfisz.norm_riemannZeta₁_le
      (by linarith : 0 < z.re)
    have hdiv : ‖z‖ / z.re ≤ 2 * (|t| + 3) := by
      rw [div_le_iff₀ (by linarith : 0 < z.re)]; nlinarith [abs_nonneg t]
    have h1 : 1 + ‖z‖ / z.re ≤ 2 * |t| + 7 := by linarith
    have h2 : ‖z - 1‖ * (1 + ‖z‖ / z.re) ≤ (|t| + 2) * (2 * |t| + 7) :=
      mul_le_mul hz1n h1 (by positivity) (by positivity)
    nlinarith [abs_nonneg t]
  have hM_exp : Real.exp (2 * Real.log (6 * (|t| + 4) / η)) = (6 * (|t| + 4) / η) ^ 2 := by
    rw [show (2 : ℝ) * Real.log (6 * (|t| + 4) / η) =
        ((2 : ℕ) : ℝ) * Real.log (6 * (|t| + 4) / η) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by positivity)]
  have h1η : (2 / r₁) * (2 / η) ≤ 2 / η ^ 2 := by
    have h1 : 2 / r₁ ≤ 1 / η := by
      rw [div_le_div_iff₀ hr₁_pos hη_pos]; nlinarith [hη_r1]
    calc
      (2 / r₁) * (2 / η) ≤ (1 / η) * (2 / η) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 / η ^ 2 := by ring
  have hpos_s₀ : 0 < ‖riemannZeta₁ s₀‖ := norm_pos_iff.mpr hs₀_ne
  rw [hM_exp, ← div_le_iff₀ hpos_s₀, div_eq_mul_inv, ← norm_inv]
  calc
    ‖riemannZeta₁ z‖ * ‖(riemannZeta₁ s₀)⁻¹‖
      ≤ (18 * (|t| + 4) ^ 2) * (2 / η ^ 2) :=
        mul_le_mul hζ1z (hinv_s₀_le.trans h1η) (norm_nonneg _) (by positivity)
    _ = (6 * (|t| + 4) / η) ^ 2 := by ring

private lemma re_logDeriv_riemannZeta₁_le {r₁ η C₁ : ℝ}
    (hr₁_pos : 0 < r₁) (hη_pos : 0 < η)
    (hC₁ : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      1 < z.re → ‖logDeriv χ.LFunction z‖ ≤ (z.re - 1)⁻¹ + C₁)
    {s₀ : ℂ} (hs₀_re : s₀.re = 1 + η) (hs₀_sub1 : r₁ / 2 ≤ ‖s₀ - 1‖) :
    (logDeriv riemannZeta₁ s₀).re ≤ η⁻¹ + C₁ + 2 / r₁ := by
  have hs₀_gt1 : 1 < s₀.re := by linarith
  have hs₀_ne1 : s₀ ≠ 1 := fun h ↦ by simp [h] at hs₀_gt1
  have hs₀_ζne : riemannZeta s₀ ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs₀_gt1
  have hev : riemannZeta₁ =ᶠ[𝓝 s₀] ((fun w : ℂ ↦ w - 1) * riemannZeta) := by
    filter_upwards [isOpen_ne.mem_nhds hs₀_ne1] with w hw
    rw [Pi.mul_apply, riemannZeta_eq_inv_sub_mul hw, ← mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr hw), one_mul]
  have hld1 : logDeriv riemannZeta₁ s₀ = (s₀ - 1)⁻¹ + logDeriv riemannZeta s₀ := by
    have h1 : logDeriv riemannZeta₁ s₀ = logDeriv ((fun w : ℂ ↦ w - 1) * riemannZeta) s₀ := by
      simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    have h2 := logDeriv_mul (f := fun w : ℂ ↦ w - 1) (g := riemannZeta) s₀
      (sub_ne_zero.mpr hs₀_ne1) hs₀_ζne (differentiableAt_id.sub (differentiableAt_const 1))
      (differentiableAt_riemannZeta hs₀_ne1)
    have h3 : logDeriv (fun w : ℂ ↦ w - 1) s₀ = (s₀ - 1)⁻¹ := by
      rw [logDeriv_apply, show deriv (fun w : ℂ ↦ w - 1) s₀ = 1 from
        ((hasDerivAt_id s₀).sub_const 1).deriv, one_div]
    rw [h1, h2, h3]
  have hbd1 : ‖logDeriv riemannZeta s₀‖ ≤ η⁻¹ + C₁ := by
    have h0 := hC₁ 1 (1 : DirichletCharacter ℂ 1) s₀ hs₀_gt1
    rw [DirichletCharacter.LFunction_modOne_eq, hs₀_re, add_sub_cancel_left] at h0
    exact h0
  have hbd2 : ‖(s₀ - 1)⁻¹‖ ≤ 2 / r₁ := by
    rw [norm_inv]; exact (inv_anti₀ (by positivity) hs₀_sub1).trans_eq (by ring)
  have hnorm : ‖logDeriv riemannZeta₁ s₀‖ ≤ η⁻¹ + C₁ + 2 / r₁ := by
    rw [hld1]
    exact (norm_add_le _ _).trans (by linarith)
  exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hnorm

private lemma norm_inv_riemannZeta_away_one
    {r₁ c c_zf C₁ K_M K_exp : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ 1 / 16)
    (hc_pos : 0 < c) (hc_le_r1 : c ≤ r₁ / 4) (hc_le_zf : 10 * c ≤ c_zf)
    (hc_zf_pos : 0 < c_zf) (hC₁_nn : 0 ≤ C₁)
    (hK_M_def : K_M = 8 + 2 * |Real.log (1 / c)|)
    (hK_exp_def : K_exp = Real.exp (2 * (2 + 2 * (C₁ + 2 / r₁) / 32 + 300 * K_M)))
    (hzf : ∀ z : ℂ, 1 - c_zf / (Real.log (|z.im| + 3) + 2) ≤ z.re → riemannZeta z ≠ 0)
    (hC₁ : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      1 < z.re → ‖logDeriv χ.LFunction z‖ ≤ (z.re - 1)⁻¹ + C₁)
    {s : ℂ} (hs_lo : 1 - c / (Real.log (|s.im| + 4) + 2) ≤ s.re)
    (houtside : r₁ < ‖s - 1‖) :
    riemannZeta₁ s ≠ 0 ∧
      ‖(s - 1) / riemannZeta₁ s‖ ≤
        (K_exp * (4 / r₁ + 2) * max 64 (3 / c)) * (Real.log (|s.im| + 4) + 2) := by
  have hc_le32 : c ≤ 1 / 32 := hc_le_r1.trans (by linarith)
  let lg : ℝ := Real.log (|s.im| + 4) + 2
  have hlg_ge2 : 2 ≤ lg := by
    linarith [Real.log_nonneg (by linarith [abs_nonneg s.im] : 1 ≤ |s.im| + 4)]
  let η : ℝ := c / lg
  have hη_pos : 0 < η := div_pos hc_pos (by positivity)
  have hη_le32 : η ≤ 1 / 32 := (div_le_self hc_pos.le (by linarith)).trans hc_le32
  have hη_r1 : η ≤ r₁ / 8 :=
    (div_le_div₀ (by positivity) hc_le_r1 (by norm_num) hlg_ge2).trans_eq (by ring)
  have hη_zf : 10 * η ≤ c_zf / lg := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hc_le_zf (by positivity)
  have hs_ge_η : 1 - η ≤ s.re := hs_lo
  have hζ₁_ne_of : ∀ z : ℂ, 1 - 3 * η ≤ z.re → |z.im| ≤ |s.im| + 1 → riemannZeta₁ z ≠ 0 := by
    intro z hz_re hz_im h0
    by_cases hz1 : z = 1
    · rw [hz1, riemannZeta₁_one] at h0; exact one_ne_zero h0
    · have hζ0 : riemannZeta z = 0 := by rw [riemannZeta_eq_inv_sub_mul hz1, h0, mul_zero]
      apply hzf z _ hζ0
      have hle : Real.log (|z.im| + 3) + 2 ≤ lg := by
        dsimp only [lg]
        have hle' := Real.log_le_log (by linarith [abs_nonneg z.im] : 0 < |z.im| + 3)
          (by linarith only [hz_im] : |z.im| + 3 ≤ |s.im| + 4)
        linarith only [hle']
      have hpos : 0 < Real.log (|z.im| + 3) + 2 := by
        linarith [Real.log_nonneg (by linarith [abs_nonneg z.im] : 1 ≤ |z.im| + 3)]
      have hstep := (by linarith : 3 * η ≤ c_zf / lg).trans
        (div_le_div_of_nonneg_left hc_zf_pos.le hpos hle)
      linarith
  have hζ₁_s : riemannZeta₁ s ≠ 0 := hζ₁_ne_of s (by linarith) (by linarith)
  refine ⟨hζ₁_s, ?_⟩
  have hs_ne1 : s ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at houtside; linarith
  by_cases hright : 1 + η ≤ s.re
  · have hs_gt1 : 1 < s.re := by linarith
    have heq : (s - 1) / riemannZeta₁ s = (riemannZeta s)⁻¹ := by
      have h := riemannZeta_eq_inv_sub_mul hs_ne1
      rw [h, inv_mul_eq_div, inv_div]
    rw [heq]
    have hbd := MeasureTheory.PolynomialSiegelWalfisz.norm_inv_riemannZeta_le hs_gt1
    have h3η : (s.re - 1)⁻¹ + 2 ≤ 3 / η := by
      have h1 : (s.re - 1)⁻¹ ≤ η⁻¹ := inv_anti₀ hη_pos (by linarith)
      have h2 : (2 : ℝ) ≤ 2 * η⁻¹ :=
        le_mul_of_one_le_right zero_le_two ((one_le_inv₀ hη_pos).mpr (by linarith))
      rw [div_eq_mul_inv]; linarith
    have h3C : 3 / η ≤ (K_exp * (4 / r₁ + 2) * max 64 (3 / c)) * lg := by
      have hK1 : 1 ≤ K_exp := by
        rw [hK_exp_def]
        have hkm : 0 ≤ K_M := by rw [hK_M_def]; positivity
        exact Real.one_le_exp (by positivity)
      have h4r : 1 ≤ 4 / r₁ + 2 := by
        have hr_div : 0 < 4 / r₁ := div_pos (by norm_num) hr₁_pos
        linarith only [hr_div]
      have h1 : 3 / η = (3 / c) * lg := by dsimp only [η]; field_simp
      rw [h1]
      have hle1 : 3 / c ≤ K_exp * (4 / r₁ + 2) * max 64 (3 / c) := by
        have hmax : 3 / c ≤ max 64 (3 / c) := le_max_right 64 (3 / c)
        have hmul : 1 ≤ K_exp * (4 / r₁ + 2) := by
          calc
            (1 : ℝ) = 1 * 1 := (one_mul 1).symm
            _ ≤ K_exp * (4 / r₁ + 2) := mul_le_mul hK1 h4r zero_le_one (by positivity)
        exact hmax.trans (le_mul_of_one_le_left (by positivity) hmul)
      exact mul_le_mul_of_nonneg_right hle1 (by positivity)
    exact hbd.trans (h3η.trans h3C)
  · push Not at hright
    have him_ge : r₁ / 2 ≤ |s.im| := by
      by_contra hlt
      push Not at hlt
      have h1 : |s.re - 1| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : ‖s - 1‖ ≤ |s.re - 1| + |s.im| := by
        simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (s - 1)
      linarith
    let s₀ : ℂ := (1 + η : ℝ) + s.im * I
    have hs₀_re : s₀.re = 1 + η := by simp [s₀]
    have hs₀_im : s₀.im = s.im := by simp [s₀]
    have hs₀_gt1 : 1 < s₀.re := by linarith
    have hs₀_ne1 : s₀ ≠ 1 := fun h ↦ by simp [h] at hs₀_gt1
    have hs₀_ne : riemannZeta₁ s₀ ≠ 0 := hζ₁_ne_of s₀ (by linarith) (by simp [s₀])
    have hs₀_sub1 : r₁ / 2 ≤ ‖s₀ - 1‖ := by
      have := Complex.abs_im_le_norm (s₀ - 1)
      have him : (s₀ - 1).im = s.im := by simp [s₀]
      rw [him] at this
      linarith
    have hinv_s₀_ζ : ‖(riemannZeta s₀)⁻¹‖ ≤ 2 / η := by
      have h1 := MeasureTheory.PolynomialSiegelWalfisz.norm_inv_riemannZeta_le hs₀_gt1
      rw [hs₀_re, add_sub_cancel_left] at h1
      have h2le : (2 : ℝ) ≤ η⁻¹ := by rw [le_inv_comm₀ zero_lt_two hη_pos]; linarith
      rw [div_eq_mul_inv]; linarith
    have hinv_s₀_le : ‖(riemannZeta₁ s₀)⁻¹‖ ≤ (2 / r₁) * (2 / η) := by
      have heq : (riemannZeta₁ s₀)⁻¹ = (s₀ - 1)⁻¹ * (riemannZeta s₀)⁻¹ := by
        have h := riemannZeta_eq_inv_sub_mul hs₀_ne1
        have h1 : riemannZeta₁ s₀ = (s₀ - 1) * riemannZeta s₀ := by
          rw [h, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs₀_ne1), one_mul]
        rw [h1, mul_inv]
      rw [heq, norm_mul, norm_inv]
      exact mul_le_mul ((inv_anti₀ (by positivity) hs₀_sub1).trans_eq (by ring)) hinv_s₀_ζ
        (norm_nonneg _) (by positivity)
    let M : ℝ := 2 * Real.log (6 * (|s.im| + 4) / η)
    have hM_pos : 0 < M := mul_pos two_pos (Real.log_pos (by
      rw [one_lt_div hη_pos]; linarith [abs_nonneg s.im]))
    have hbound := norm_riemannZeta₁_closedBall_bound hr₁_pos hη_pos hη_le32 hη_r1 hs₀_re
      hs₀_im hs₀_ne hinv_s₀_le
    have hzf_ball : ∀ ρ ∈ closedBall s₀ (1 / 4), riemannZeta₁ ρ = 0 → ρ.re ≤ 1 - 3 * η := by
      intro ρ hρ hρ0
      by_contra hgt
      push Not at hgt
      have hdρ : ‖ρ - s₀‖ ≤ 1 / 4 := by simpa [mem_closedBall, dist_eq_norm] using hρ
      have hρ_im : |ρ.im| ≤ |s.im| + 1 := by
        have := (Complex.abs_im_le_norm (ρ - s₀)).trans hdρ
        rw [Complex.sub_im, hs₀_im] at this
        linarith [abs_sub_abs_le_abs_sub ρ.im s.im]
      exact hζ₁_ne_of ρ (by linarith) hρ_im hρ0
    have hld_s₀ := re_logDeriv_riemannZeta₁_le hr₁_pos hη_pos hC₁ hs₀_re hs₀_sub1
    have hM_le : M ≤ K_M * lg := by
      have hlog6 : Real.log 6 ≤ 2 := by
        have h6 : (6 : ℝ) ≤ Real.exp 2 := by
          have he := Real.exp_one_gt_d9
          have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [he]
          have hpow : (2.7 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h27 2
          have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          linarith only [hpow, hexp2, show (6 : ℝ) ≤ (2.7 : ℝ) ^ 2 by norm_num]
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) h6
      have hlog_lg : Real.log lg ≤ lg :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h1 : Real.log (1 / η) = Real.log (1 / c) + Real.log lg := by
        rw [show (1 / η : ℝ) = (1 / c) * lg by dsimp only [η]; field_simp,
          Real.log_mul (by positivity) (by positivity)]
      have h2 : M = 2 * (Real.log 6 + (lg - 2) + Real.log (1 / η)) := by
        dsimp only [M, lg]
        rw [show 6 * (|s.im| + 4) / η = 6 * (|s.im| + 4) * (1 / η) by ring,
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity)]
        ring
      have h3 : Real.log (1 / c) ≤ |Real.log (1 / c)| * lg :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hlg_ge2]))
      rw [h2, h1, hK_M_def]
      have hsub1 : Real.log 6 + (lg - 2) ≤ lg := by linarith only [hlog6]
      have hsub2 : Real.log (1 / c) + Real.log lg ≤ |Real.log (1 / c)| * lg + lg :=
        add_le_add h3 hlog_lg
      have hsub3 : 2 * (Real.log 6 + (lg - 2) + (Real.log (1 / c) + Real.log lg)) ≤
          2 * (lg + (|Real.log (1 / c)| * lg + lg)) :=
        mul_le_mul_of_nonneg_left (add_le_add hsub1 hsub2) zero_le_two
      have h4 : 2 * (lg + (|Real.log (1 / c)| * lg + lg)) =
          4 * lg + 2 * (|Real.log (1 / c)| * lg) := by ring
      have h5 : (8 + 2 * |Real.log (1 / c)|) * lg = 8 * lg + 2 * (|Real.log (1 / c)| * lg) := by
        ring
      linarith only [hsub3, h4, h5, hlg_ge2]
    have hηM : η * M ≤ c * K_M := by
      calc
        η * M ≤ η * (K_M * lg) := mul_le_mul_of_nonneg_left hM_le hη_pos.le
        _ = c * K_M := by dsimp only [η]; field_simp
    have hB_nn : 0 ≤ η⁻¹ + C₁ + 2 / r₁ := by positivity
    have hmain := norm_inv_le_of_zeroFree_landau differentiable_riemannZeta₁
      hη_pos hη_le32 hM_pos hB_nn hs₀_ne hbound hzf_ball hld_s₀ hs_ge_η hright.le
    have hs_eq : (s.re : ℂ) + s.im * I = s := Complex.re_add_im s
    rw [hs_eq] at hmain
    have hexp_le : Real.exp (2 * η * (2 * (η⁻¹ + C₁ + 2 / r₁) + 300 * M)) ≤ K_exp := by
      rw [hK_exp_def]
      refine Real.exp_le_exp.mpr ?_
      have h1 : η * (η⁻¹ + C₁ + 2 / r₁) ≤ 1 + (C₁ + 2 / r₁) / 32 := by
        rw [mul_add, mul_add, mul_inv_cancel₀ hη_pos.ne']
        have hnn : 0 ≤ C₁ + 2 / r₁ := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hη_le32 hnn]
      have hK_M_nn : 0 ≤ K_M := by rw [hK_M_def]; positivity
      have hc1 : c * K_M ≤ K_M := mul_le_of_le_one_left hK_M_nn (by linarith only [hc_le32])
      have hcomb : 2 * η * (2 * (η⁻¹ + C₁ + 2 / r₁) + 300 * M) =
          4 * (η * (η⁻¹ + C₁ + 2 / r₁)) + 600 * (η * M) := by ring
      rw [hcomb]
      linarith only [h1, hηM, hc1]
    have hs1_le : ‖s - 1‖ ≤ (4 / r₁ + 2) * ‖s₀ - 1‖ := by
      have h1 : ‖s - 1‖ ≤ |s.re - 1| + |s.im| := by
        simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (s - 1)
      have h2 : |s.re - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h3 : (1 : ℝ) ≤ (2 / r₁) * |s.im| := by
        have := mul_le_mul_of_nonneg_left him_ge (by positivity : 0 ≤ 2 / r₁)
        rwa [show (2 / r₁) * (r₁ / 2) = 1 by field_simp] at this
      have him0 : |s.im| ≤ ‖s₀ - 1‖ := by
        have := Complex.abs_im_le_norm (s₀ - 1)
        have him : (s₀ - 1).im = s.im := by simp [s₀]
        rwa [him] at this
      have h4 : (2 / r₁) * |s.im| + |s.im| = (2 / r₁ + 1) * |s.im| := by ring
      have h5 : (2 / r₁ + 1) * |s.im| ≤ (4 / r₁ + 2) * ‖s₀ - 1‖ :=
        mul_le_mul (by
          have hr2 : 0 ≤ 2 / r₁ := by positivity
          rw [show 4 / r₁ = 2 * (2 / r₁) by ring]
          linarith only [hr2]) him0 (abs_nonneg _) (by positivity)
      linarith only [h1, h2, h3, h4, h5]
    have hKexp_pos : 0 ≤ K_exp := by rw [hK_exp_def]; positivity
    rw [div_eq_mul_inv, norm_mul]
    calc
      ‖s - 1‖ * ‖(riemannZeta₁ s)⁻¹‖
        ≤ ((4 / r₁ + 2) * ‖s₀ - 1‖) * (K_exp * ‖(riemannZeta₁ s₀)⁻¹‖) := by
          gcongr
          exact hmain.2.trans (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))
      _ = K_exp * (4 / r₁ + 2) * (‖s₀ - 1‖ * ‖(riemannZeta₁ s₀)⁻¹‖) := by ring
      _ = K_exp * (4 / r₁ + 2) * ‖(riemannZeta s₀)⁻¹‖ := by
          have heq : (riemannZeta s₀)⁻¹ = (s₀ - 1) * (riemannZeta₁ s₀)⁻¹ := by
            rw [riemannZeta_eq_inv_sub_mul hs₀_ne1, mul_inv, inv_inv, mul_comm]
          rw [heq, norm_mul]
      _ ≤ K_exp * (4 / r₁ + 2) * (2 / η) := by gcongr
      _ ≤ (K_exp * (4 / r₁ + 2) * max 64 (3 / c)) * lg := by
          have h1 : 2 / η = (2 / c) * lg := by dsimp only [η]; field_simp
          have hmax : 2 / c ≤ max 64 (3 / c) :=
            (div_le_div_of_nonneg_right (by norm_num) hc_pos.le).trans (le_max_right 64 (3 / c))
          rw [h1, ← mul_assoc]
          gcongr

/-- **Uniform reciprocal bound for `riemannZeta₁` on the classical zero-free region.**
There exist `c, C > 0` such that on `1 - c / (log (|Im s| + 4) + 2) ≤ Re s`, `riemannZeta₁ s`
does not vanish and `‖(s - 1) / riemannZeta₁ s‖ ≤ C * (log (|Im s| + 4) + 2)`. -/
theorem exists_norm_inv_riemannZeta_le_zeroFree :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℂ,
      1 - c / (Real.log (|s.im| + 4) + 2) ≤ s.re →
      riemannZeta₁ s ≠ 0 ∧ ‖(s - 1) / riemannZeta₁ s‖ ≤ C * (Real.log (|s.im| + 4) + 2) := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp riemannZeta₁_ne_zero_of_near_one
  obtain ⟨c_zf, hc_zf_pos, hzf⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_riemannZeta_zeroFree_region
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_norm_logDeriv_LFunction_le_inv_add
  let r₁ : ℝ := min (r₀ / 2) (1 / 16)
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by norm_num)
  have hr₁_le : r₁ ≤ 1 / 16 := min_le_right _ _
  have hcomp_ne : ∀ z ∈ closedBall (1 : ℂ) r₁, riemannZeta₁ z ≠ 0 := fun z hz ↦
    hr₀ (lt_of_le_of_lt (mem_closedBall.mp hz) (by
      have : r₁ ≤ r₀ / 2 := min_le_left _ _; linarith))
  have hcomp_cont : ContinuousOn (fun z : ℂ ↦ ‖(riemannZeta₁ z)⁻¹‖) (closedBall (1 : ℂ) r₁) :=
    ((differentiable_riemannZeta₁.continuous.continuousOn).inv₀ hcomp_ne).norm
  obtain ⟨zₘ, _, hzₘ⟩ :=
    (isCompact_closedBall (1 : ℂ) r₁).exists_isMaxOn (nonempty_closedBall.mpr hr₁_pos.le)
      hcomp_cont
  let B₀ : ℝ := max ‖(riemannZeta₁ zₘ)⁻¹‖ 1
  have hB₀_ge1 : 1 ≤ B₀ := le_max_right _ _
  let c : ℝ := min (r₁ / 4) (c_zf / 10)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hc_le_r1 : c ≤ r₁ / 4 := min_le_left _ _
  have hc_le_zf : 10 * c ≤ c_zf := by have : c ≤ c_zf / 10 := min_le_right _ _; linarith
  let K_M : ℝ := 8 + 2 * |Real.log (1 / c)|
  let K_exp : ℝ := Real.exp (2 * (2 + 2 * (C₁ + 2 / r₁) / 32 + 300 * K_M))
  let C : ℝ := max B₀ (K_exp * (4 / r₁ + 2) * max 64 (3 / c))
  refine ⟨c, C, hc_pos, by positivity, fun s hs_lo ↦ ?_⟩
  let lg : ℝ := Real.log (|s.im| + 4) + 2
  have hlg_ge2 : 2 ≤ lg := by
    linarith [Real.log_nonneg (by linarith [abs_nonneg s.im] : 1 ≤ |s.im| + 4)]
  by_cases hball : s ∈ closedBall (1 : ℂ) r₁
  · have hnorm_s1 : ‖s - 1‖ ≤ r₁ := by simpa [mem_closedBall, dist_eq_norm] using hball
    have hinv_le : ‖(riemannZeta₁ s)⁻¹‖ ≤ B₀ := (hzₘ hball).trans (le_max_left _ _)
    refine ⟨hcomp_ne s hball, ?_⟩
    rw [div_eq_mul_inv, norm_mul]
    calc
      ‖s - 1‖ * ‖(riemannZeta₁ s)⁻¹‖ ≤ r₁ * B₀ :=
        mul_le_mul hnorm_s1 hinv_le (norm_nonneg _) hr₁_pos.le
      _ ≤ 1 * B₀ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ C * lg := by nlinarith [le_max_left B₀ (K_exp * (4 / r₁ + 2) * max 64 (3 / c))]
  · have houtside : r₁ < ‖s - 1‖ := by simpa [mem_closedBall, dist_eq_norm] using hball
    obtain ⟨hne, hbd⟩ := norm_inv_riemannZeta_away_one hr₁_pos hr₁_le hc_pos hc_le_r1 hc_le_zf
      hc_zf_pos hC₁_nn rfl rfl hzf hC₁ hs_lo houtside
    refine ⟨hne, hbd.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_right B₀ _) (by positivity)

/-- On `3 / 4 ≤ Re s`, the finite Euler factor `∏_{p ∣ q} (1 - p⁻ˢ)` is nonzero and its
reciprocal has norm at most `q ^ 2`. -/
theorem norm_inv_eulerProd_le_sq {q : ℕ} [NeZero q] {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    (∏ p ∈ q.primeFactors, ((1 : ℂ) - (p : ℂ) ^ (-s))) ≠ 0 ∧
      ‖(∏ p ∈ q.primeFactors, ((1 : ℂ) - (p : ℂ) ^ (-s)))⁻¹‖ ≤ (q : ℝ) ^ 2 := by
  have hfac : ∀ p ∈ q.primeFactors,
      (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 ∧ ‖((1 : ℂ) - (p : ℂ) ^ (-s))⁻¹‖ ≤ 4 := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
    have hnorm_p : ‖(p : ℂ) ^ (-s)‖ ≤ 3 / 4 := by
      rw [Complex.norm_natCast_cpow_of_pos hp_pr.pos, neg_re]
      have h1 : (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        calc
          (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (by norm_num)
      have h2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      have h3 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
        rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
      have h4 : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := (inv_anti₀ (by norm_num) h2).trans_eq (by norm_num)
      linarith
    have hlow : 1 / 4 ≤ ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
      rw [norm_one] at this
      linarith
    have hne : (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hlow; linarith
    refine ⟨hne, ?_⟩
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num) hlow).trans_eq (by norm_num)
  refine ⟨Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hfac p hp).1, ?_⟩
  rw [← Finset.prod_inv_distrib, norm_prod]
  calc
    ∏ p ∈ q.primeFactors, ‖((1 : ℂ) - (p : ℂ) ^ (-s))⁻¹‖
      ≤ ∏ _p ∈ q.primeFactors, (4 : ℝ) := by
          gcongr with p hp
          exact (hfac p hp).2
    _ = (4 : ℝ) ^ q.primeFactors.card := by simp
    _ = ((2 : ℝ) ^ q.primeFactors.card) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ (q : ℝ) ^ 2 := by
        have h2pow : 2 ^ q.primeFactors.card ≤ q := by
          calc
            2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
            _ ≤ ∏ p ∈ q.primeFactors, p :=
                Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
            _ ≤ q := Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2pow) 2

end ArithmeticFunction
