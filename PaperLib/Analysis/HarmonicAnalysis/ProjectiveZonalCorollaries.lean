module

public import PaperLib.Analysis.HarmonicAnalysis.ProjectiveZonalHarmonics
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiKernelIntegrals
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiWeightAsymptotics
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.List.TFAE

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Projective Zonal Harmonic Corollaries

This module develops spectral and geometric corollaries of the Jacobi addition theorem and
harmonic decomposition on a compact projective harmonic space
`CompactProjectiveHarmonicSpace X`:

1. **Positive definiteness and supremum bound**: real and complex positive definiteness of the
   Jacobi zonal kernels `P_n(cos (2 * dist x y))`, nonnegativity of finite double sums, and the
   uniform supremum bound `|P_n(cos (2 * dist x y))| ≤ P_n(1)`.
2. **Ball-covariance kernel, ball number variance, and Parseval series**: the ball-covariance
   kernel `ballCovKernel r x y`, ball-counting number variance `ballNumberVariance P r`, their
   integral and symmetric-difference identities, and their Parseval Jacobi expansions.
3. **Weyl equidistribution equivalence**: equivalence (`List.TFAE`) of spherical-cap
   equidistribution, real and complex continuous-function equidistribution, and vanishing of
   normalized Jacobi zonal double sums.
4. **Uniform Jacobi expansion of `sin (dist x y)`**: uniformly convergent Jacobi series for
   `(∫ z, sin (dist y z) ∂σ) - sin (dist x y)` and its finite double-sum identity.
-/

public section

open Filter Finset MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal Polynomial InnerProductSpace Topology ProjectiveZonal

namespace ProjectiveZonal

namespace CompactProjectiveHarmonicSpace

noncomputable section

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (S : CompactProjectiveHarmonicSpace X)

/-! ### 1. Positive Definiteness and Supremum Bound of Jacobi Zonal Kernels -/

/-- Positive definiteness of the Jacobi zonal kernel `(x, y) ↦ P_n(cos (2 * dist x y))`
for real coefficients. -/
theorem jacobiP_cos_two_dist_posDef {ι : Type*} (s : Finset ι) (x : ι → X) (c : ι → ℝ) (n : ℕ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
      (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist (x i) (x j))) := by
  let κ := Polynomial.projJacobiMult S.α S.β n / (Polynomial.jacobiPoly ℝ S.α S.β n).eval 1
  have hκ : 0 < κ := div_pos (Polynomial.projJacobiMult_pos S.neg_one_lt_α S.neg_one_lt_β n)
    (Polynomial.eval_one_jacobiPoly_pos S.neg_one_lt_α S.β n)
  have hmul : κ * (∑ i ∈ s, ∑ j ∈ s, c i * c j *
        (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist (x i) (x j)))) =
      ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
        (∑ i ∈ s, c i * S.harmonicBasis n k (x i)) ^ 2 := by
    rw [Finset.mul_sum]
    have h1 : ∀ i ∈ s, κ * (∑ j ∈ s, c i * c j *
          (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist (x i) (x j)))) =
        ∑ j ∈ s, ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
          (c i * S.harmonicBasis n k (x i)) * (c j * S.harmonicBasis n k (x j)) := fun i _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show κ * (c i * c j * (Polynomial.jacobiPoly ℝ S.α S.β n).eval
          (Real.cos (2 * dist (x i) (x j)))) = c i * c j * (κ *
          (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist (x i) (x j)))) by ring,
        ← S.additionTheorem n (x i) (x j), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_congr rfl h1]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  exact nonneg_of_mul_nonneg_right (hmul ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hκ

/-- Positive definiteness of the Jacobi zonal kernel `(x, y) ↦ P_n(cos (2 * dist x y))`
for complex coefficients. -/
theorem jacobiP_cos_two_dist_posDef_complex {ι : Type*} (s : Finset ι) (x : ι → X)
    (c : ι → ℂ) (n : ℕ) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, c i * star (c j) *
      (((Polynomial.jacobiPoly ℝ S.α S.β n).eval
        (Real.cos (2 * dist (x i) (x j))) : ℝ) : ℂ)).re := by
  have hre : (∑ i ∈ s, ∑ j ∈ s, c i * star (c j) *
        (((Polynomial.jacobiPoly ℝ S.α S.β n).eval
          (Real.cos (2 * dist (x i) (x j))) : ℝ) : ℂ)).re =
      (∑ i ∈ s, ∑ j ∈ s, (c i).re * (c j).re *
        (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist (x i) (x j)))) +
      (∑ i ∈ s, ∑ j ∈ s, (c i).im * (c j).im *
        (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist (x i) (x j)))) := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
      add_mul, Finset.sum_add_distrib]
  exact hre ▸ add_nonneg (S.jacobiP_cos_two_dist_posDef s x (fun i ↦ (c i).re) n)
    (S.jacobiP_cos_two_dist_posDef s x (fun i ↦ (c i).im) n)

/-- Nonnegativity of the unweighted double sum of the Jacobi zonal kernel over any finite point
set. -/
theorem jacobiP_doubleSum_nonneg (P : Finset X) (n : ℕ) :
    0 ≤ ∑ x ∈ P, ∑ y ∈ P,
      (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y)) := by
  simpa using S.jacobiP_cos_two_dist_posDef P id (fun _ ↦ 1) n

/-- Uniform supremum bound `|P_n(cos (2 * dist x y))| ≤ P_n(1)` on a projective harmonic space,
derived from the Jacobi addition theorem and Cauchy--Schwarz. -/
theorem abs_jacobiP_cos_two_dist_le_eval_one (n : ℕ) (x y : X) :
    |(Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y))| ≤
      (Polynomial.jacobiPoly ℝ S.α S.β n).eval 1 := by
  let κ := Polynomial.projJacobiMult S.α S.β n / (Polynomial.jacobiPoly ℝ S.α S.β n).eval 1
  have hP1 := Polynomial.eval_one_jacobiPoly_pos S.neg_one_lt_α (β := S.β) n
  have hκ : 0 < κ := div_pos (Polynomial.projJacobiMult_pos S.neg_one_lt_α S.neg_one_lt_β n) hP1
  have hdiag : ∀ z : X, ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
      S.harmonicBasis n k z ^ 2 = κ * (Polynomial.jacobiPoly ℝ S.α S.β n).eval 1 := fun z ↦ by
    have h := S.additionTheorem n z z
    simp only [dist_self, mul_zero, Real.cos_zero] at h
    simpa only [sq] using h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k : Fin (Module.finrank ℝ (S.harmonicSpace n)) ↦ S.harmonicBasis n k x)
    (fun k : Fin (Module.finrank ℝ (S.harmonicSpace n)) ↦ S.harmonicBasis n k y)
  rw [S.additionTheorem n x y, hdiag x, hdiag y, ← sq] at hcs
  have habs : |κ * (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y))| ≤
      κ * (Polynomial.jacobiPoly ℝ S.α S.β n).eval 1 := by
    nlinarith [sq_abs (κ * (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y))),
      abs_nonneg (κ * (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y))),
      mul_pos hκ hP1]
  rw [abs_mul, abs_of_pos hκ] at habs
  exact le_of_mul_le_mul_left habs hκ

/-! ### 2. Internal Harmonic & Funk--Hecke Infrastructure -/

private lemma integrable_cont {f : X → ℝ} (hf : Continuous f) : Integrable f S.σ := by
  exact integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

private lemma measureReal_ball_eq_of_centers (x y : X) (r : ℝ) :
    S.σ.real (Metric.ball x r) = S.σ.real (Metric.ball y r) := by
  obtain ⟨Φ, _, hxy, _, hΦd, hΦm, _⟩ := S.twoPointHomogeneous x x y y (by simp)
  have hpre : Φ ⁻¹' Metric.ball y r = Metric.ball x r := by ext z; simp [← hxy, hΦd]
  rw [Measure.real, Measure.real, ← hpre, hΦm.measure_preimage (by measurability)]

private lemma integral_harmonicSpace_mul_eq_zero {m n : ℕ} (hmn : m ≠ n)
    {f g : C(X, ℝ)} (hf : f ∈ S.harmonicSpace m) (hg : g ∈ S.harmonicSpace n) :
    ∫ x, f x * g x ∂S.σ = 0 := by
  wlog hlt : m < n generalizing m n f g
  · rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)]
    exact this hmn.symm hg hf (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact ((S.mem_harmonicSpace_succ_iff d).mp hg).2 f
    (S.monotone_polySubmodule (by omega) (S.harmonicSpace_le_polySubmodule m hf))

private lemma integral_harmonicSpace_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {f : C(X, ℝ)} (hf : f ∈ S.harmonicSpace n) : ∫ x, f x ∂S.σ = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa using ((S.mem_harmonicSpace_succ_iff d).mp hf).2 (1 : C(X, ℝ)) (S.one_mem_polySubmodule d)

private lemma continuous_geodesic : Continuous S.geodesic := by
  rw [(S.continuous_embed.isClosedEmbedding S.injective_embed).isInducing.continuous_iff]
  rw [show S.embed ∘ S.geodesic = fun θ : ℝ ↦ Real.cos θ ^ 2 • S.e₀ +
      Real.sin θ ^ 2 • S.e₁ + (Real.sin θ * Real.cos θ) • S.e₂ from funext S.embed_geodesic]
  exact (((Real.continuous_cos.pow 2).smul continuous_const).add
    ((Real.continuous_sin.pow 2).smul continuous_const)).add
    ((Real.continuous_sin.mul Real.continuous_cos).smul continuous_const)

private lemma jacobiP_span_poly : ∀ (k : ℕ) (p : ℝ[X]), p.natDegree ≤ k →
    ∃ c : Fin (k + 1) → ℝ,
      p = ∑ i : Fin (k + 1), Polynomial.C (c i) * Polynomial.jacobiPoly ℝ S.α S.β i := by
  intro k; induction k with
  | zero =>
    intro p hp; refine ⟨fun _ ↦ p.coeff 0, ?_⟩
    rw [Fin.sum_univ_one, Fin.val_zero, Polynomial.jacobiPoly_zero, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
  | succ m ih =>
    intro p hp
    let J := Polynomial.jacobiPoly ℝ S.α S.β (m + 1)
    let a := p.coeff (m + 1) / J.leadingCoeff
    let q := p - Polynomial.C a * J
    have hdegJ : J.natDegree = m + 1 :=
      Polynomial.natDegree_jacobiPoly_of_gt_neg_one S.neg_one_lt_α S.neg_one_lt_β (m + 1)
    have hlc : 0 < J.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdegJ, Polynomial.coeff_jacobiPoly_self]
      have hp : ∀ k : ℕ, 0 < (ascPochhammer ℝ k).eval (S.α + S.β + (m : ℝ) + 2) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [ascPochhammer_succ_eval]
          exact mul_pos ih (by linarith [S.neg_one_lt_α, S.neg_one_lt_β])
      have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (S.α + S.β + m + 2) (m + 1)
      rw [nsmul_eq_mul, Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval, show
        S.α + S.β + (m : ℝ) + 2 + ↑(m + 1) - 1 = S.α + S.β + 2 * ↑(m + 1) by push_cast; ring] at hm
      exact div_pos (pos_of_mul_pos_right (hm.symm ▸ hp _) (by positivity)) (by positivity)
    have hq_deg : q.natDegree ≤ m := by
      have hle : q.natDegree ≤ m + 1 := (Polynomial.natDegree_sub_le _ _).trans
        (max_le hp ((Polynomial.natDegree_C_mul_le a J).trans hdegJ.le))
      refine Nat.le_of_lt_succ (lt_of_le_of_ne hle fun heq ↦ ?_)
      have hcm : J.coeff (m + 1) = J.leadingCoeff := by
        simpa only [← hdegJ] using Polynomial.coeff_natDegree
      have hcoeff : q.coeff (m + 1) = 0 := by
        simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul, a, hcm,
          div_mul_cancel₀ _ hlc.ne', sub_self]
      have hne : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
        fun h0 ↦ by simp [h0] at heq
      exact hne (by simpa only [heq] using hcoeff)
    obtain ⟨c₀, hc₀⟩ := ih q hq_deg
    refine ⟨Fin.snoc c₀ a, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, ← hc₀, q, J]; ring

private lemma zonal_mem_harmonicSpace_eq (n : ℕ) {g : C(X, ℝ)} (hg : g ∈ S.harmonicSpace n)
    (x : X) (hzonal : ∀ z₁ z₂ : X, dist x z₁ = dist x z₂ → g z₁ = g z₂) :
    ∃ c : ℝ, ∀ z : X,
      g z = c * (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x z)) := by
  let P_n : C(X, ℝ) := zonalPolyMap x (Polynomial.jacobiPoly ℝ S.α S.β n)
  have hP_pos : 0 < ∫ z, P_n z ^ 2 ∂S.σ := by
    have heq : ∫ z, P_n z ^ 2 ∂S.σ = ((Polynomial.jacobiPoly ℝ S.α S.β n).eval 1) ^ 2 /
        Polynomial.projJacobiMult S.α S.β n := by
      simp only [P_n, zonalPolyMap_apply]; exact S.integral_zonal_jacobiPoly_sq x n
    rw [heq]
    exact div_pos (sq_pos_of_pos (Polynomial.eval_one_jacobiPoly_pos S.neg_one_lt_α S.β n))
      (Polynomial.projJacobiMult_pos S.neg_one_lt_α S.neg_one_lt_β n)
  let c := (∫ z, P_n z * g z ∂S.σ) / ∫ z, P_n z ^ 2 ∂S.σ
  let r : C(X, ℝ) := g - c • P_n
  have hr_mem : r ∈ S.harmonicSpace n :=
    sub_mem hg (Submodule.smul_mem _ _ (S.zonalPolyMap_jacobiPoly_mem_harmonicSpace n x))
  have hr_ortho_J : ∀ m : ℕ,
      ∫ z, zonalPolyMap x (Polynomial.jacobiPoly ℝ S.α S.β m) z * r z ∂S.σ = 0 := fun m ↦ by
    by_cases hmn : m = n
    · subst hmn
      rw [show zonalPolyMap x (Polynomial.jacobiPoly ℝ S.α S.β m) = P_n from rfl,
        show (fun z ↦ P_n z * r z) = fun z ↦ P_n z * g z - c * P_n z ^ 2 from by
          ext z; simp [r, sq]; ring,
        integral_sub (S.integrable_cont (show Continuous fun z ↦ P_n z * g z from
          P_n.continuous.mul g.continuous))
          (S.integrable_cont (show Continuous fun z ↦ c * P_n z ^ 2 from
            continuous_const.mul (P_n.continuous.pow 2))),
        integral_const_mul]
      dsimp only [c]; rw [div_mul_cancel₀ _ hP_pos.ne', sub_self]
    · exact S.integral_harmonicSpace_mul_eq_zero hmn
        (S.zonalPolyMap_jacobiPoly_mem_harmonicSpace m x) hr_mem
  have hr_ortho_poly : ∀ q : ℝ[X], ∫ z, zonalPolyMap x q z * r z ∂S.σ = 0 := fun q ↦ by
    obtain ⟨cs, hcs⟩ := S.jacobiP_span_poly q.natDegree q le_rfl
    have hfun : (fun z ↦ zonalPolyMap x q z * r z) = fun z ↦ ∑ i : Fin (q.natDegree + 1),
        cs i * (zonalPolyMap x (Polynomial.jacobiPoly ℝ S.α S.β i) z * r z) := by
      ext z; simp only [zonalPolyMap_apply, hcs]
      rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]
    rw [hfun, MeasureTheory.integral_finsetSum _ fun i _ ↦ S.integrable_cont
      (show Continuous fun z ↦ cs i * (zonalPolyMap x (Polynomial.jacobiPoly ℝ S.α S.β i) z * r z)
        from continuous_const.mul ((zonalPolyMap x _).continuous.mul r.continuous))]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hr_ortho_J i, mul_zero]
  obtain ⟨Φ, _, hΦ0, _, hΦd, _, _⟩ :=
    S.twoPointHomogeneous (S.geodesic 0) (S.geodesic 0) x x (by simp)
  let h : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun t ↦ r (Φ (S.geodesic (Real.arccos t.1 / 2))),
    r.continuous.comp ((Isometry.of_dist_eq hΦd).continuous.comp (S.continuous_geodesic.comp
      ((Real.continuous_arccos.comp continuous_subtype_val).div_const 2)))⟩
  have hr_eq_h : ∀ z : X, r z = h ⟨Real.cos (2 * dist x z), Real.cos_mem_Icc _⟩ := fun z ↦ by
    have hdI : dist x z ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨dist_nonneg, S.dist_le_pi_div_two x z⟩
    have harc : Real.arccos (Real.cos (2 * dist x z)) / 2 = dist x z := by
      rw [Real.arccos_cos (by linarith [hdI.1]) (by linarith [hdI.2])]; ring
    have hdz : dist x (Φ (S.geodesic (dist x z))) = dist x z := by
      rw [show dist x (Φ (S.geodesic (dist x z))) =
          dist (Φ (S.geodesic 0)) (Φ (S.geodesic (dist x z))) by rw [hΦ0],
        hΦd, S.dist_geodesic _ hdI]
    simp only [h, ContinuousMap.coe_mk, harc, r, P_n, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul, zonalPolyMap_apply, hzonal _ _ hdz, hdz]
  have hr_sq_zero : ∫ z, r z ^ 2 ∂S.σ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [zero_add]
    let M := ∫ z, |r z| ∂S.σ
    have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
    let δ := ε / (M + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    obtain ⟨q, hq⟩ := exists_polynomial_near_continuousMap (-1) 1 h δ hδ
    have hsub : ∫ z, r z ^ 2 ∂S.σ = ∫ z, (r z - zonalPolyMap x q z) * r z ∂S.σ := by
      rw [show (fun z ↦ (r z - zonalPolyMap x q z) * r z) =
          fun z ↦ r z ^ 2 - zonalPolyMap x q z * r z from by ext z; ring,
        integral_sub (S.integrable_cont (show Continuous fun z ↦ r z ^ 2 from r.continuous.pow 2))
          (S.integrable_cont (show Continuous fun z ↦ zonalPolyMap x q z * r z from
            (zonalPolyMap x q).continuous.mul r.continuous)),
        hr_ortho_poly q, sub_zero]
    rw [hsub]
    calc ∫ z, (r z - zonalPolyMap x q z) * r z ∂S.σ ≤ ∫ z, δ * |r z| ∂S.σ := by
          refine integral_mono
            (S.integrable_cont ((r.continuous.sub (zonalPolyMap x q).continuous).mul r.continuous))
            (S.integrable_cont (continuous_const.mul r.continuous.abs)) fun z ↦ ?_
          have hpt : |r z - zonalPolyMap x q z| ≤ δ := by
            have hlt := (ContinuousMap.norm_lt_iff _ hδ).mp hq
              ⟨Real.cos (2 * dist x z), Real.cos_mem_Icc _⟩
            rw [hr_eq_h z, abs_sub_comm]
            simpa [zonalPolyMap_apply, Real.norm_eq_abs] using hlt.le
          exact (le_abs_self _).trans ((abs_mul _ _).le.trans
            (mul_le_mul_of_nonneg_right hpt (abs_nonneg _)))
      _ = δ * M := integral_const_mul δ _
      _ ≤ ε := by
          rw [show δ * M = ε * (M / (M + 1)) from by dsimp [δ]; ring]
          have hdiv : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          exact (mul_le_mul_of_nonneg_left hdiv hε.le).trans (by rw [mul_one])
  have hr0 := S.eq_zero_of_integral_sq_eq_zero hr_sq_zero
  exact ⟨c, fun z ↦ by
    have hrz : r z = 0 := congrArg (fun f : C(X, ℝ) ↦ f z) hr0
    simp only [r, P_n, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      zonalPolyMap_apply] at hrz
    linarith⟩

private lemma funk_hecke_harmonicBasis (n : ℕ) (k : Fin (Module.finrank ℝ (S.harmonicSpace n)))
    (x : X) {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφb : ∃ C : ℝ, ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |φ θ| ≤ C) :
    ∫ z, φ (dist x z) * S.harmonicBasis n k z ∂S.σ =
      ((S.zonalConst / (Polynomial.jacobiPoly ℝ S.α S.β n).eval 1) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          φ θ * (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * θ)) *
            Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1)) *
        S.harmonicBasis n k x := by
  let g : C(X, ℝ) := ∑ j : Fin (Module.finrank ℝ (S.harmonicSpace n)),
    (∫ z, φ (dist x z) * S.harmonicBasis n j z ∂S.σ) • S.harmonicBasis n j
  have hg_mem : g ∈ S.harmonicSpace n :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (S.harmonicBasis_mem n j)
  rcases hφb with ⟨C, hC⟩
  have hφ_int : ∀ f : C(X, ℝ), Integrable (fun z ↦ φ (dist x z) * f z) S.σ := fun f ↦
    Integrable.of_bound (((hφm.comp (continuous_dist.comp
      (continuous_const.prodMk continuous_id)).measurable).mul
      f.continuous.measurable).aestronglyMeasurable) (max C 0 * ‖f‖)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hC _ ⟨dist_nonneg, S.dist_le_pi_div_two x z⟩).trans (le_max_left _ _))
          (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f z)
          (abs_nonneg _) (le_max_right _ _))
  let κ := Polynomial.projJacobiMult S.α S.β n / (Polynomial.jacobiPoly ℝ S.α S.β n).eval 1
  have hg_eq : ∀ y : X, g y = ∫ z, φ (dist x z) *
      (κ * (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist z y))) ∂S.σ := fun y ↦ by
    simp only [g, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    have hmul : ∀ j, (∫ z, φ (dist x z) * S.harmonicBasis n j z ∂S.σ) * S.harmonicBasis n j y =
        ∫ z, φ (dist x z) * (S.harmonicBasis n j z * S.harmonicBasis n j y) ∂S.σ := fun j ↦ by
      rw [← integral_mul_const]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        ring)
    simp_rw [hmul]
    rw [← MeasureTheory.integral_finsetSum _ fun j _ ↦ by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        hφ_int (S.harmonicBasis n j y • S.harmonicBasis n j)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [← Finset.mul_sum, S.additionTheorem n z y])
  have hg_zonal : ∀ y₁ y₂ : X, dist x y₁ = dist x y₂ → g y₁ = g y₂ := fun y₁ y₂ hd ↦ by
    obtain ⟨Φ, _, h1, h2, hΦd, hΦm, _⟩ := S.twoPointHomogeneous x y₁ x y₂ hd
    have hΦc := (Isometry.of_dist_eq hΦd).continuous
    have hΦsd : ∀ a b : X, dist (Φ.symm a) (Φ.symm b) = dist a b := fun a b ↦ by
      rw [← hΦd (Φ.symm a) (Φ.symm b), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hΦsc := (Isometry.of_dist_eq hΦsd).continuous
    have hmp : MeasurePreserving (⟨Φ, hΦc.measurable, hΦsc.measurable⟩ : X ≃ᵐ X) S.σ S.σ :=
      ⟨hΦc.measurable, hΦm.map_eq⟩
    rw [hg_eq y₁, hg_eq y₂, ← hmp.integral_comp' (fun z ↦ φ (dist x z) *
      (κ * (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist z y₂))))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      change φ (dist x z) *
          (κ * (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist z y₁))) =
        φ (dist x (Φ z)) *
          (κ * (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist (Φ z) y₂)))
      rw [show dist x (Φ z) = dist (Φ x) (Φ z) by rw [h1], hΦd x z,
        show dist (Φ z) y₂ = dist (Φ z) (Φ y₁) by rw [h2], hΦd z y₁])
  obtain ⟨c, hc⟩ := S.zonal_mem_harmonicSpace_eq n hg_mem x hg_zonal
  let I := ∫ θ in (0 : ℝ)..(Real.pi / 2),
    φ θ * (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * θ)) *
      Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1)
  have hgx : g x = κ * (S.zonalConst * I) := by
    let ψ : ℝ → ℝ := fun θ ↦ φ θ * (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * θ))
    rw [hg_eq x, show (fun z ↦ φ (dist x z) *
        (κ * (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist z x)))) =
        fun z ↦ κ * ψ (dist x z) by ext z; rw [dist_comm z x]; dsimp [ψ]; ring, integral_const_mul]
    have hJcont : Continuous fun θ : ℝ ↦
        (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * θ)) :=
      (Polynomial.continuous _).comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi / 2)).exists_bound_of_continuousOn
        hJcont.continuousOn
    have hψm : Measurable ψ := hφm.mul hJcont.measurable
    have hψb : ∃ B : ℝ, ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |ψ θ| ≤ B :=
      ⟨max C 0 * max M 0, fun θ hθ ↦ by
        have hMθ : |(Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * θ))| ≤ M := by
          simpa [Real.norm_eq_abs] using hM θ hθ
        dsimp only [ψ]; rw [abs_mul]
        exact mul_le_mul ((hC θ hθ).trans (le_max_left _ _)) (hMθ.trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _)⟩
    rw [S.zonalIntegral x hψm hψb, zonalConst_def]
  have hP1 := (Polynomial.eval_one_jacobiPoly_pos S.neg_one_lt_α (β := S.β) n).ne'
  let lam := (S.zonalConst / (Polynomial.jacobiPoly ℝ S.α S.β n).eval 1) * I
  have hc_val : c = κ * lam := by
    have hcx := hc x; simp only [dist_self, mul_zero, Real.cos_zero] at hcx
    have heq : c * (Polynomial.jacobiPoly ℝ S.α S.β n).eval 1 = κ * (S.zonalConst * I) :=
      hcx.symm.trans hgx
    dsimp only [lam]; field_simp [hP1] at heq ⊢; linarith
  have h1 : ∫ y, g y * S.harmonicBasis n k y ∂S.σ =
      ∫ z, φ (dist x z) * S.harmonicBasis n k z ∂S.σ := by
    rw [show (fun y ↦ g y * S.harmonicBasis n k y) = fun y ↦ ∑ j,
        (∫ z, φ (dist x z) * S.harmonicBasis n j z ∂S.σ) *
          (S.harmonicBasis n j y * S.harmonicBasis n k y) from by
        ext y; simp only [g, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
          smul_eq_mul, Finset.sum_mul, mul_assoc],
      MeasureTheory.integral_finsetSum _ fun j _ ↦ S.integrable_cont
        (show Continuous fun y ↦ (∫ z, φ (dist x z) * S.harmonicBasis n j z ∂S.σ) *
          (S.harmonicBasis n j y * S.harmonicBasis n k y) from
          continuous_const.mul ((S.harmonicBasis n j).continuous.mul
            (S.harmonicBasis n k).continuous))]
    simp_rw [integral_const_mul, S.integral_harmonicBasis_mul n, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : ∫ y, g y * S.harmonicBasis n k y ∂S.σ = lam * S.harmonicBasis n k x := by
    rw [show (fun y ↦ g y * S.harmonicBasis n k y) = fun y ↦ ∑ j,
        (lam * S.harmonicBasis n j x) * (S.harmonicBasis n j y * S.harmonicBasis n k y) from by
        ext y; rw [hc y, hc_val]
        rw [show κ * lam * (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y)) *
            S.harmonicBasis n k y = lam * (κ * (Polynomial.jacobiPoly ℝ S.α S.β n).eval
            (Real.cos (2 * dist x y))) * S.harmonicBasis n k y by ring,
          ← S.additionTheorem n x y, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring,
      MeasureTheory.integral_finsetSum _ fun j _ ↦ S.integrable_cont
        (show Continuous fun y ↦ (lam * S.harmonicBasis n j x) *
          (S.harmonicBasis n j y * S.harmonicBasis n k y) from
          continuous_const.mul ((S.harmonicBasis n j).continuous.mul
            (S.harmonicBasis n k).continuous))]
    simp_rw [integral_const_mul, S.integral_harmonicBasis_mul n, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact h1.symm.trans h2

/-! ### 3. Ball-Covariance Kernel, Ball Number Variance, and Parseval Jacobi Series -/

/-- The ball-covariance kernel `σ(B(x, r) ∩ B(y, r)) - σ(B(x, r)) ^ 2`. -/
def ballCovKernel (r : ℝ) (x y : X) : ℝ :=
  S.σ.real (Metric.ball x r ∩ Metric.ball y r) - S.σ.real (Metric.ball x r) ^ 2

/-- Definitional unfolding of `CompactProjectiveHarmonicSpace.ballCovKernel`. -/
theorem ballCovKernel_def (r : ℝ) (x y : X) : S.ballCovKernel r x y =
    S.σ.real (Metric.ball x r ∩ Metric.ball y r) - S.σ.real (Metric.ball x r) ^ 2 := by
      rw [ballCovKernel]

/-- The `L^2` ball-counting number variance of a finite point configuration `P` at radius `r`. -/
def ballNumberVariance (P : Finset X) (r : ℝ) : ℝ :=
  ∫ z, ((∑ y ∈ P, (Metric.ball z r).indicator (fun _ : X ↦ (1 : ℝ)) y) -
    (P.card : ℝ) * S.σ.real (Metric.ball z r)) ^ 2 ∂S.σ

/-- Definitional unfolding of `CompactProjectiveHarmonicSpace.ballNumberVariance`. -/
theorem ballNumberVariance_def (P : Finset X) (r : ℝ) : S.ballNumberVariance P r =
    ∫ z, ((∑ y ∈ P, (Metric.ball z r).indicator (fun _ : X ↦ (1 : ℝ)) y) -
      (P.card : ℝ) * S.σ.real (Metric.ball z r)) ^ 2 ∂S.σ := by rw [ballNumberVariance]

/-- Nonnegativity of `ballNumberVariance`. -/
theorem ballNumberVariance_nonneg (P : Finset X) (r : ℝ) : 0 ≤ S.ballNumberVariance P r := by
  rw [ballNumberVariance_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma integrable_ball_indicator (x : X) (r : ℝ) :
    Integrable ((Metric.ball x r).indicator (fun _ : X ↦ (1 : ℝ))) S.σ :=
  (integrable_const (1 : ℝ)).indicator Metric.isOpen_ball.measurableSet

private lemma memLp_centered_ball (x : X) (r : ℝ) :
    MemLp (fun z ↦ (Metric.ball x r).indicator (fun _ : X ↦ (1 : ℝ)) z -
      S.σ.real (Metric.ball x r)) 2 S.σ :=
  MemLp.of_bound (((S.integrable_ball_indicator x r).sub (integrable_const _)).aestronglyMeasurable)
    2 (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]
      have h1 : 0 ≤ (Metric.ball x r).indicator (fun _ : X ↦ (1 : ℝ)) z :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
      have h2 : (Metric.ball x r).indicator (fun _ : X ↦ (1 : ℝ)) z ≤ 1 := by
        by_cases hz : z ∈ Metric.ball x r <;> simp [hz]
      have h3 : 0 ≤ S.σ.real (Metric.ball x r) := measureReal_nonneg
      have h4 : S.σ.real (Metric.ball x r) ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq
        MeasureTheory.probReal_univ
      exact abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Representation of `ballCovKernel r x y` as the `L^2` inner product of centered ball
indicators. -/
theorem ballCovKernel_eq_integral (r : ℝ) (x y : X) :
    S.ballCovKernel r x y =
      ∫ z, ((Metric.ball x r).indicator (fun _ : X ↦ (1 : ℝ)) z - S.σ.real (Metric.ball x r)) *
        ((Metric.ball y r).indicator (fun _ : X ↦ (1 : ℝ)) z -
          S.σ.real (Metric.ball y r)) ∂S.σ := by
  let μ := S.σ.real (Metric.ball x r)
  have hμy : S.σ.real (Metric.ball y r) = μ := (S.measureReal_ball_eq_of_centers x y r).symm
  let f1 : X → ℝ := (Metric.ball x r ∩ Metric.ball y r).indicator (fun _ : X ↦ (1 : ℝ))
  let f2 : X → ℝ := fun z ↦ μ * (Metric.ball x r).indicator (fun _ : X ↦ (1 : ℝ)) z
  let f3 : X → ℝ := fun z ↦ μ * (Metric.ball y r).indicator (fun _ : X ↦ (1 : ℝ)) z
  let f4 : X → ℝ := fun _ ↦ μ ^ 2
  have h1 : Integrable f1 S.σ := (integrable_const (1 : ℝ)).indicator
    (Metric.isOpen_ball.measurableSet.inter Metric.isOpen_ball.measurableSet)
  have h2 : Integrable f2 S.σ := (S.integrable_ball_indicator x r).const_mul μ
  have h3 : Integrable f3 S.σ := (S.integrable_ball_indicator y r).const_mul μ
  have h4 : Integrable f4 S.σ := integrable_const (μ ^ 2)
  have hexp : (fun z ↦ ((Metric.ball x r).indicator (fun _ : X ↦ (1 : ℝ)) z - μ) *
        ((Metric.ball y r).indicator (fun _ : X ↦ (1 : ℝ)) z - μ)) =
      fun z ↦ (f1 z - f2 z) - (f3 z - f4 z) := by
    ext z; dsimp only [f1, f2, f3, f4]
    by_cases hx : z ∈ Metric.ball x r <;> by_cases hy : z ∈ Metric.ball y r <;>
      simp [hx, hy] <;> ring
  have h12 : Integrable (fun z ↦ f1 z - f2 z) S.σ := h1.sub h2
  have h34 : Integrable (fun z ↦ f3 z - f4 z) S.σ := h3.sub h4
  rw [hμy, hexp, integral_sub h12 h34, integral_sub h1 h2, integral_sub h3 h4]
  dsimp only [f1, f2, f3, f4]
  rw [integral_const_mul, integral_const_mul,
    integral_indicator_const _
      (Metric.isOpen_ball.measurableSet.inter Metric.isOpen_ball.measurableSet),
    integral_indicator_const _ Metric.isOpen_ball.measurableSet,
    integral_indicator_const _ Metric.isOpen_ball.measurableSet, integral_const]
  simp only [smul_eq_mul, mul_one, MeasureTheory.probReal_univ, one_mul, ballCovKernel_def, hμy, μ]
  ring

/-- Difference between the diagonal and off-diagonal ball-covariance kernel in terms of the
symmetric difference of balls. -/
theorem ballCovKernel_diag_sub (x y : X) (r : ℝ) :
    S.ballCovKernel r x x - S.ballCovKernel r x y =
      (1 / 2) * S.σ.real (symmDiff (Metric.ball x r) (Metric.ball y r)) := by
  have hmA : MeasurableSet (Metric.ball x r) := Metric.isOpen_ball.measurableSet
  have hmB : MeasurableSet (Metric.ball y r) := Metric.isOpen_ball.measurableSet
  have hsd : S.σ.real (symmDiff (Metric.ball x r) (Metric.ball y r)) =
      S.σ.real (Metric.ball x r \ Metric.ball y r) +
        S.σ.real (Metric.ball y r \ Metric.ball x r) := by
    rw [symmDiff_def, measureReal_union disjoint_sdiff_sdiff (hmB.diff hmA)]
  have hAB : S.σ.real (Metric.ball x r \ Metric.ball y r) =
      S.σ.real (Metric.ball x r) - S.σ.real (Metric.ball x r ∩ Metric.ball y r) := by
    rw [← Set.sdiff_inter_self_eq_sdiff, Set.inter_comm (Metric.ball y r),
      MeasureTheory.measureReal_sdiff Set.inter_subset_left (hmA.inter hmB)]
  have hBA : S.σ.real (Metric.ball y r \ Metric.ball x r) =
      S.σ.real (Metric.ball y r) - S.σ.real (Metric.ball x r ∩ Metric.ball y r) := by
    rw [← Set.sdiff_inter_self_eq_sdiff,
      MeasureTheory.measureReal_sdiff Set.inter_subset_right (hmA.inter hmB)]
  rw [hsd, hAB, hBA, ← S.measureReal_ball_eq_of_centers x y r, ballCovKernel_def,
    ballCovKernel_def, Set.inter_self]
  ring

/-- Zero mean of the ball-covariance kernel in its second argument. -/
theorem integral_ballCovKernel_eq_zero (r : ℝ) (x : X) :
    ∫ y, S.ballCovKernel r x y ∂S.σ = 0 := by
  let U : Set (X × X) := { p : X × X | p.2 ∈ Metric.ball x r ∧ dist p.1 p.2 < r }
  let F : X → X → ℝ := fun y z ↦ U.indicator (fun _ : X × X ↦ (1 : ℝ)) (y, z)
  have hU_open : IsOpen U := (Metric.isOpen_ball.preimage continuous_snd).inter
    (isOpen_lt continuous_dist continuous_const)
  have hF_int : Integrable (Function.uncurry F) (S.σ.prod S.σ) :=
    (integrable_const (1 : ℝ)).indicator hU_open.measurableSet
  have hsec_left : ∀ y : X, ∫ z, F y z ∂S.σ = S.σ.real (Metric.ball x r ∩ Metric.ball y r) :=
    fun y ↦ by
      have heq : (fun z ↦ F y z) =
          (Metric.ball x r ∩ Metric.ball y r).indicator (fun _ : X ↦ (1 : ℝ)) := by
        ext z; by_cases h : z ∈ Metric.ball x r ∧ dist z y < r
        · have h1 : (y, z) ∈ U := ⟨h.1, by simpa [dist_comm] using h.2⟩
          have h2 : z ∈ Metric.ball x r ∩ Metric.ball y r := ⟨h.1, h.2⟩
          simp [F, h1, h2]
        · have h1 : (y, z) ∉ U := fun h' ↦ h ⟨h'.1, by simpa [dist_comm] using h'.2⟩
          have h2 : z ∉ Metric.ball x r ∩ Metric.ball y r := fun h' ↦ h ⟨h'.1, h'.2⟩
          simp [F, h1, h2]
      rw [heq, integral_indicator_const _
        (Metric.isOpen_ball.measurableSet.inter Metric.isOpen_ball.measurableSet)]
      simp
  have hsec_right : ∀ z : X, ∫ y, F y z ∂S.σ =
      (Metric.ball x r).indicator (fun _ : X ↦ S.σ.real (Metric.ball x r)) z := fun z ↦ by
    by_cases hz : z ∈ Metric.ball x r
    · have heq : (fun y ↦ F y z) = (Metric.ball z r).indicator (fun _ : X ↦ (1 : ℝ)) := by
        ext y; by_cases hy : dist y z < r
        · have h1 : (y, z) ∈ U := ⟨hz, hy⟩; simp [F, h1, Metric.mem_ball, hy]
        · have h1 : (y, z) ∉ U := fun h' ↦ hy h'.2; simp [F, h1, Metric.mem_ball, hy]
      rw [heq, integral_indicator_const _ Metric.isOpen_ball.measurableSet,
        Set.indicator_of_mem hz, S.measureReal_ball_eq_of_centers z x r]; simp
    · have heq : (fun y ↦ F y z) = fun _ ↦ 0 := by
        ext y; have h1 : (y, z) ∉ U := fun h' ↦ hz h'.1; simp [F, h1]
      rw [heq, Set.indicator_of_notMem hz, integral_zero]
  have hint_prod : Integrable (fun y ↦ S.σ.real (Metric.ball x r ∩ Metric.ball y r)) S.σ := by
    simpa [hsec_left] using hF_int.integral_prod_left
  have hswap := MeasureTheory.integral_integral_swap hF_int
  simp only [hsec_left, hsec_right] at hswap
  rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet] at hswap
  simp only [smul_eq_mul, ← sq] at hswap
  simp_rw [ballCovKernel_def]
  rw [integral_sub hint_prod (integrable_const _), hswap, integral_const]
  simp

/-- Expansion of `ballNumberVariance P r` as the double sum of `ballCovKernel r x y`. -/
theorem ballNumberVariance_eq_sum_ballCovKernel (P : Finset X) (r : ℝ) :
    S.ballNumberVariance P r = ∑ x ∈ P, ∑ y ∈ P, S.ballCovKernel r x y := by
  rw [ballNumberVariance_def]
  have hrew : ∀ z : X, ((∑ y ∈ P, (Metric.ball z r).indicator (fun _ : X ↦ (1 : ℝ)) y) -
        (P.card : ℝ) * S.σ.real (Metric.ball z r)) ^ 2 =
      ∑ x ∈ P, ∑ y ∈ P,
        ((Metric.ball x r).indicator (fun _ : X ↦ (1 : ℝ)) z - S.σ.real (Metric.ball x r)) *
          ((Metric.ball y r).indicator (fun _ : X ↦ (1 : ℝ)) z - S.σ.real (Metric.ball y r)) :=
    fun z ↦ by
      have hinner : (∑ y ∈ P, (Metric.ball z r).indicator (fun _ : X ↦ (1 : ℝ)) y) -
            (P.card : ℝ) * S.σ.real (Metric.ball z r) =
          ∑ y ∈ P, ((Metric.ball y r).indicator (fun _ : X ↦ (1 : ℝ)) z -
            S.σ.real (Metric.ball y r)) := by
        rw [Finset.sum_sub_distrib]; congr 1
        · refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases h : dist y z < r
          · simp [Metric.mem_ball, h, dist_comm z y]
          · simp [Metric.mem_ball, h, dist_comm z y]
        · rw [Finset.sum_congr rfl fun y _ ↦ (S.measureReal_ball_eq_of_centers z y r).symm,
            Finset.sum_const, nsmul_eq_mul]
      rw [hinner, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  simp_rw [hrew]
  have hint_pair : ∀ x y : X,
    Integrable (fun z ↦ ((Metric.ball x r).indicator (fun _ : X ↦ (1 : ℝ)) z
      - S.σ.real (Metric.ball x r)) * ((Metric.ball y r).indicator (fun _ : X ↦ (1 : ℝ)) z -
      S.σ.real (Metric.ball y r))) S.σ := fun x y ↦
    (S.memLp_centered_ball x r).integrable_mul (S.memLp_centered_ball y r)
  rw [MeasureTheory.integral_finsetSum _ fun x _ ↦
    MeasureTheory.integrable_finsetSum _ fun y _ ↦ hint_pair x y]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun y _ ↦ hint_pair x y]
  exact Finset.sum_congr rfl fun y _ ↦ (S.ballCovKernel_eq_integral r x y).symm

/-- Parseval Jacobi series expansion of the ball-covariance kernel for `r ∈ [0, π / 2]`. -/
theorem ballCovKernel_hasSum_jacobi {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) (x y : X) :
    HasSum (fun n : ℕ ↦
      (S.zonalConst ^ 2 * Polynomial.projJacobiMult S.α S.β (n + 1) /
        (Polynomial.jacobiPoly ℝ S.α S.β (n + 1)).eval 1) *
      Polynomial.ballJacobiCoeff S.α S.β (n + 1) r ^ 2 *
      (Polynomial.jacobiPoly ℝ S.α S.β (n + 1)).eval (Real.cos (2 * dist x y)))
      (S.ballCovKernel r x y) := by
  let fc : X → X → ℝ := fun w z ↦
    (Metric.ball w r).indicator (fun _ : X ↦ (1 : ℝ)) z - S.σ.real (Metric.ball w r)
  let u : X → Lp ℝ 2 S.σ := fun w ↦ (S.memLp_centered_ball w r).toLp (fc w)
  have hinner_xy : ⟪u x, u y⟫_ℝ = S.ballCovKernel r x y := by
    rw [L2.inner_def, S.ballCovKernel_eq_integral r x y]
    refine integral_congr_ae ?_
    filter_upwards [(S.memLp_centered_ball x r).coeFn_toLp,
      (S.memLp_centered_ball y r).coeFn_toLp] with z hzx hzy
    dsimp only [u]; rw [hzx, hzy]; simp [mul_comm]
  have hinner_basis : ∀ (w : X) (m : ℕ) (k : Fin (Module.finrank ℝ (S.harmonicSpace m))),
      ⟪u w, S.toL2 (S.harmonicBasis m k)⟫_ℝ = ∫ z, fc w z * S.harmonicBasis m k z ∂S.σ :=
    fun w m k ↦ by
      rw [L2.inner_def, S.toL2_def]
      refine integral_congr_ae ?_
      filter_upwards [(S.memLp_centered_ball w r).coeFn_toLp,
        ContinuousMap.coeFn_toLp (p := 2) (μ := S.σ) (𝕜 := ℝ) (S.harmonicBasis m k)] with z h1 h2
      dsimp only [u, fc]; rw [h1, h2]; simp [mul_comm]
  have h0_zero : ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace 0)),
      ⟪u x, S.toL2 (S.harmonicBasis 0 k)⟫_ℝ * ⟪S.toL2 (S.harmonicBasis 0 k), u y⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk0 : S.harmonicBasis 0 k ∈ S.polySubmodule 0 :=
      S.harmonicSpace_zero ▸ S.harmonicBasis_mem 0 k
    rw [S.polySubmodule_zero, Submodule.mem_span_singleton] at hk0
    rcases hk0 with ⟨c, hc⟩
    have hzero : ⟪u x, S.toL2 (S.harmonicBasis 0 k)⟫_ℝ = 0 := by
      rw [hinner_basis x 0 k, show (fun z ↦ fc x z * S.harmonicBasis 0 k z) = fun z ↦ c * fc x z by
          ext z; rw [← hc]; simp [mul_comm], integral_const_mul]
      have hfx0 : ∫ z, fc x z ∂S.σ = 0 := by
        simp only [fc]
        rw [integral_sub (S.integrable_ball_indicator x r) (integrable_const _),
          integral_indicator_const _ Metric.isOpen_ball.measurableSet, integral_const]; simp
      rw [hfx0, mul_zero]
    rw [hzero, zero_mul]
  have hcoeff_succ : ∀ (w : X) (n : ℕ) (k : Fin (Module.finrank ℝ (S.harmonicSpace (n + 1)))),
      ∫ z, fc w z * S.harmonicBasis (n + 1) k z ∂S.σ =
      S.zonalConst * Polynomial.ballJacobiCoeff S.α S.β (n + 1) r *
        S.harmonicBasis (n + 1) k w := fun w n k ↦ by
    have hmem_h : MemLp (S.harmonicBasis (n + 1) k) 2 S.σ :=
      MemLp.of_bound (S.harmonicBasis (n + 1) k).continuous.aestronglyMeasurable
        ‖S.harmonicBasis (n + 1) k‖
        (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm _ z)
    have hmem_ind : MemLp ((Metric.ball w r).indicator (fun _ : X ↦ (1 : ℝ))) 2 S.σ :=
      MemLp.of_bound (S.integrable_ball_indicator w r).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z ↦ by by_cases hz : z ∈ Metric.ball w r <;> simp [hz])
    have hint1 : Integrable (fun z ↦ (Metric.ball w r).indicator (fun _ : X ↦ (1 : ℝ)) z *
        S.harmonicBasis (n + 1) k z) S.σ := hmem_ind.integrable_mul hmem_h
    rw [show (fun z ↦ fc w z * S.harmonicBasis (n + 1) k z) = fun z ↦
        (Metric.ball w r).indicator (fun _ : X ↦ (1 : ℝ)) z * S.harmonicBasis (n + 1) k z -
        S.σ.real (Metric.ball w r) * S.harmonicBasis (n + 1) k z by ext z; simp [fc]; ring,
      integral_sub hint1 (S.integrable_cont (show Continuous fun z ↦
        S.σ.real (Metric.ball w r) * S.harmonicBasis (n + 1) k z from
        continuous_const.mul (S.harmonicBasis (n + 1) k).continuous)), integral_const_mul,
      S.integral_harmonicSpace_eq_zero (Nat.succ_pos n) (S.harmonicBasis_mem (n + 1) k),
      mul_zero, sub_zero, show (fun z ↦ (Metric.ball w r).indicator (fun _ : X ↦ (1 : ℝ)) z *
        S.harmonicBasis (n + 1) k z) = fun z ↦ (Set.Iio r).indicator (fun _ : ℝ ↦ (1 : ℝ))
        (dist w z) * S.harmonicBasis (n + 1) k z by
          ext z; by_cases hz : dist w z < r <;> simp [Metric.mem_ball, dist_comm z w, hz],
      S.funk_hecke_harmonicBasis (n + 1) k w (measurable_const.indicator measurableSet_Iio)
        ⟨1, fun θ _ ↦ by by_cases h : θ < r <;> simp [h]⟩]
    have hI : ∫ θ in (0 : ℝ)..(Real.pi / 2), (Set.Iio r).indicator (fun _ : ℝ ↦ (1 : ℝ)) θ *
          (Polynomial.jacobiPoly ℝ S.α S.β (n + 1)).eval (Real.cos (2 * θ)) *
          Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1) =
        ∫ θ in (0 : ℝ)..r, (Polynomial.jacobiPoly ℝ S.α S.β (n + 1)).eval (Real.cos (2 * θ)) *
            Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1) := by
      have h1 : Set.Ioo (0 : ℝ) r ⊆ Set.Ioc 0 (Real.pi / 2) ∩ Set.Iio r :=
        fun θ hθ ↦ ⟨⟨hθ.1, (hθ.2.trans_le hr.2).le⟩, hθ.2⟩
      have h2 : Set.Ioc (0 : ℝ) (Real.pi / 2) ∩ Set.Iio r ⊆ Set.Icc 0 r :=
        fun θ hθ ↦ ⟨hθ.1.1.le, hθ.2.le⟩
      have hae : (Set.Ioc (0 : ℝ) (Real.pi / 2) ∩ Set.Iio r : Set ℝ) =ᵐ[volume] Set.Ioo 0 r :=
        MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null (Set.sdiff_subset_sdiff_left h2)
          (by rw [Set.Icc_sdiff_Ioo_same hr.1]; exact Set.Finite.measure_zero (by simp) _),
          measure_mono_null (Set.sdiff_eq_empty.mpr h1 |>.subset) (by simp)⟩
      rw [show (fun θ : ℝ ↦ (Set.Iio r).indicator (fun _ : ℝ ↦ (1 : ℝ)) θ *
          (Polynomial.jacobiPoly ℝ S.α S.β (n + 1)).eval (Real.cos (2 * θ)) *
          Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1)) = (Set.Iio r).indicator
          (fun θ ↦ (Polynomial.jacobiPoly ℝ S.α S.β (n + 1)).eval (Real.cos (2 * θ)) *
            Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1)) by
          ext θ; by_cases h : θ < r <;> simp [h],
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
        setIntegral_indicator measurableSet_Iio, intervalIntegral.integral_of_le hr.1,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, Measure.restrict_congr_set hae]
    rw [hI, Polynomial.integral_jacobiPoly_cos_two_mul S.neg_one_lt_α S.neg_one_lt_β
      (Nat.succ_pos n) hr.1 hr.2, Polynomial.ballJacobiCoeff_succ]
    have hP1 := (Polynomial.eval_one_jacobiPoly_pos S.neg_one_lt_α (β := S.β) (n + 1)).ne'
    have hn1 : (2 : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hP1, hn1]
  have hshift := (hasSum_nat_add_iff' 1).mpr
    (hinner_xy ▸ S.hasSum_harmonicL2_inner_mul_inner (u x) (u y))
  simp only [Finset.range_one, Finset.sum_singleton, h0_zero, sub_zero] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  have hterm : ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace (n + 1))),
      ⟪u x, S.toL2 (S.harmonicBasis (n + 1) k)⟫_ℝ * ⟪S.toL2 (S.harmonicBasis (n + 1) k), u y⟫_ℝ =
      (S.zonalConst * Polynomial.ballJacobiCoeff S.α S.β (n + 1) r) ^ 2 *
        ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace (n + 1))),
          S.harmonicBasis (n + 1) k x * S.harmonicBasis (n + 1) k y := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm (u y) (S.toL2 (S.harmonicBasis (n + 1) k)),
      hinner_basis x (n + 1) k, hinner_basis y (n + 1) k,
      hcoeff_succ x n k, hcoeff_succ y n k]; ring
  rw [hterm, S.additionTheorem (n + 1) x y]; ring

/-- Parseval Jacobi series expansion of `ballNumberVariance P r` for `r ∈ [0, π / 2]`. -/
theorem ballNumberVariance_hasSum_jacobi (P : Finset X)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    HasSum (fun n : ℕ ↦
      (S.zonalConst ^ 2 * Polynomial.projJacobiMult S.α S.β (n + 1) /
        (Polynomial.jacobiPoly ℝ S.α S.β (n + 1)).eval 1) *
      Polynomial.ballJacobiCoeff S.α S.β (n + 1) r ^ 2 *
      ∑ x ∈ P, ∑ y ∈ P,
        (Polynomial.jacobiPoly ℝ S.α S.β (n + 1)).eval (Real.cos (2 * dist x y)))
      (S.ballNumberVariance P r) := by
  rw [S.ballNumberVariance_eq_sum_ballCovKernel P r]
  exact (hasSum_sum fun x (_ : x ∈ P) ↦ hasSum_sum fun y (_ : y ∈ P) ↦
    S.ballCovKernel_hasSum_jacobi hr x y).congr_fun fun _ ↦ by simp_rw [← Finset.mul_sum]

/-- Lower bound of `ballNumberVariance P r` by any single `n ≥ 1` spectral Jacobi mode. -/
theorem ballJacobiTerm_le_ballNumberVariance (P : Finset X)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) (n : ℕ) (hn : 1 ≤ n) :
    (S.zonalConst ^ 2 * Polynomial.projJacobiMult S.α S.β n /
        (Polynomial.jacobiPoly ℝ S.α S.β n).eval 1) *
      Polynomial.ballJacobiCoeff S.α S.β n r ^ 2 *
      ∑ x ∈ P, ∑ y ∈ P,
        (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y)) ≤
      S.ballNumberVariance P r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact le_hasSum (S.ballNumberVariance_hasSum_jacobi P hr) m fun k _ ↦
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _)
      (Polynomial.projJacobiMult_pos S.neg_one_lt_α S.neg_one_lt_β (k + 1)).le)
      (Polynomial.eval_one_jacobiPoly_pos S.neg_one_lt_α S.β (k + 1)).le) (sq_nonneg _))
      (S.jacobiP_doubleSum_nonneg P (k + 1))

/-! ### 4. Weyl Equidistribution Equivalence -/

private def polySubalgebra : Subalgebra ℝ C(X, ℝ) where
  carrier := (⨆ n : ℕ, S.polySubmodule n : Submodule ℝ C(X, ℝ))
  one_mem' := Submodule.mem_iSup_of_mem 0 (S.one_mem_polySubmodule 0)
  mul_mem' {f g} hf hg := by
    obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed S.polySubmodule
      S.monotone_polySubmodule.directed_le).mp hf
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed S.polySubmodule
      S.monotone_polySubmodule.directed_le).mp hg
    exact Submodule.mem_iSup_of_mem (m + n) (S.mul_mem_polySubmodule hm hn)
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.mem_iSup_of_mem 0 (S.one_mem_polySubmodule 0))

private lemma polySubmodule_dense : (⨆ n : ℕ, S.polySubmodule n).topologicalClosure = ⊤ := by
  have hsep : S.polySubalgebra.SeparatesPoints := fun x y hxy ↦ by
    let v : S.E := S.embed x - S.embed y
    refine ⟨S.coordFun v, ⟨S.coordFun v, Submodule.mem_iSup_of_mem 1
      (S.coordFun_mem_polySubmodule_one v), rfl⟩, fun heq ↦ ?_⟩
    have h0 : ‖v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right, ← S.coordFun_apply v x,
        ← S.coordFun_apply v y, heq, sub_self]
    exact hxy (S.injective_embed (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))))
  have hcl := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    S.polySubalgebra hsep
  ext f; simp only [Submodule.mem_top, iff_true]
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  simpa [polySubalgebra, Subalgebra.topologicalClosure_coe] using
    (show (f : C(X, ℝ)) ∈ (S.polySubalgebra.topologicalClosure : Set C(X, ℝ)) by rw [hcl]; trivial)

private lemma mem_polySubmodule_eq_sum_harmonicBasis (N : ℕ) {p : C(X, ℝ)}
    (hp : p ∈ S.polySubmodule N) :
    p = ∑ n ∈ Finset.range (N + 1), ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
      (∫ y, p y * S.harmonicBasis n k y ∂S.σ) • S.harmonicBasis n k := by
  let q : C(X, ℝ) := p - ∑ n ∈ Finset.range (N + 1),
    ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
      (∫ y, p y * S.harmonicBasis n k y ∂S.σ) • S.harmonicBasis n k
  have hq_mem : q ∈ S.polySubmodule N := sub_mem hp (Submodule.sum_mem _ fun n hn ↦
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (S.monotone_polySubmodule
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) (S.harmonicSpace_le_polySubmodule n
        (S.harmonicBasis_mem n k))))
  have hq_ortho : ∀ m (j : Fin (Module.finrank ℝ (S.harmonicSpace m))),
      ⟪S.toL2 q, S.toL2 (S.harmonicBasis m j)⟫_ℝ = 0 := by
    intro m j; by_cases hm : m ≤ N
    · simp only [q, map_sub, map_sum, map_smul, inner_sub_left, sum_inner, real_inner_smul_left]
      have hterm : ∀ n ∈ Finset.range (N + 1),
          ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
            (∫ y, p y * S.harmonicBasis n k y ∂S.σ) *
              ⟪S.toL2 (S.harmonicBasis n k), S.toL2 (S.harmonicBasis m j)⟫_ℝ =
            if n = m then ⟪S.toL2 p, S.toL2 (S.harmonicBasis m j)⟫_ℝ else 0 := fun n _ ↦ by
        split_ifs with hnm
        · subst hnm; simp_rw [S.inner_toL2, S.integral_harmonicBasis_mul, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        · exact Finset.sum_eq_zero fun k _ ↦ by
            rw [S.inner_toL2, S.integral_harmonicSpace_mul_eq_zero hnm
              (S.harmonicBasis_mem n k) (S.harmonicBasis_mem m j), mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) h),
        sub_self]
    · push Not at hm; obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      subst hd; rw [S.inner_toL2]
      exact ((S.mem_harmonicSpace_succ_iff d).mp (S.harmonicBasis_mem _ j)).2 q
        (S.monotone_polySubmodule (by omega) hq_mem)
  have h0 : ⟪S.toL2 q, S.toL2 q⟫_ℝ = 0 :=
    (S.hasSum_harmonicL2_inner_mul_inner (S.toL2 q) (S.toL2 q)).unique (hasSum_zero.congr_fun
      fun m ↦ by simp only [hq_ortho m, zero_mul, Finset.sum_const_zero])
  rw [S.inner_toL2, show (fun x ↦ q x * q x) = fun x ↦ q x ^ 2 from by ext x; ring] at h0
  exact sub_eq_zero.mp (S.eq_zero_of_integral_sq_eq_zero h0)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun N ↦ ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_radius_ballJacobiCoeff_pos (n : ℕ) (hn : 1 ≤ n) :
    ∃ r ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 < Polynomial.ballJacobiCoeff S.α S.β n r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let φ : ℝ → ℝ := fun t ↦
    (Polynomial.jacobiPoly ℝ (S.α + 1) (S.β + 1) m).eval (Real.cos (2 * t))
  have hφ_cont : Continuous φ :=
    (Polynomial.continuous _).comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hφ0 : 0 < φ 0 := by
    simpa [φ] using Polynomial.eval_one_jacobiPoly_pos (by linarith [S.neg_one_lt_α])
      (β := S.β + 1) m
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ_cont.continuousAt (φ 0 / 2)
    (half_pos hφ0)
  let r := min (δ / 2) (Real.pi / 4)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by positivity)
  have hr_lt : r < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hφr : 0 < φ r := by
    have hdr : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact (min_le_left (δ / 2) (Real.pi / 4)).trans_lt (half_lt_self hδ_pos)
    have := hδ hdr
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
  refine ⟨r, ⟨hr_pos.le, hr_lt.le⟩, ?_⟩
  rw [Polynomial.ballJacobiCoeff_succ]
  have hP1 := Polynomial.eval_one_jacobiPoly_pos S.neg_one_lt_α (β := S.β) (m + 1)
  exact mul_pos (mul_pos (mul_pos (inv_pos.mpr (by positivity))
    (Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hr_pos (by linarith [Real.pi_pos])) _))
    (Real.rpow_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr_lt⟩) _)) hφr

private lemma weyl_cap_to_jacobi {P : ℕ → Finset X}
    (hP : Filter.Tendsto (fun N ↦ ((P N).card : ℝ)) Filter.atTop Filter.atTop)
    (hcap : ∀ (x : X), ∀ r ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      Filter.Tendsto (fun N ↦ ((P N).card : ℝ)⁻¹ *
        ∑ y ∈ P N, (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) y)
        Filter.atTop (nhds (S.σ.real (Metric.ball x r))))
    (n : ℕ) (hn : 1 ≤ n) :
    Filter.Tendsto (fun N ↦ (((P N).card : ℝ) ^ 2)⁻¹ *
      ∑ x ∈ P N, ∑ y ∈ P N,
        (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y)))
      Filter.atTop (nhds 0) := by
  obtain ⟨r, hr, hbr⟩ := S.exists_radius_ballJacobiCoeff_pos n hn
  let c := (S.zonalConst ^ 2 * Polynomial.projJacobiMult S.α S.β n /
    (Polynomial.jacobiPoly ℝ S.α S.β n).eval 1) * Polynomial.ballJacobiCoeff S.α S.β n r ^ 2
  have hc_pos : 0 < c := mul_pos (div_pos (mul_pos (sq_pos_of_pos S.zonalConst_pos)
    (Polynomial.projJacobiMult_pos S.neg_one_lt_α S.neg_one_lt_β n))
    (Polynomial.eval_one_jacobiPoly_pos S.neg_one_lt_α S.β n)) (sq_pos_of_pos hbr)
  let F : ℕ → X → ℝ := fun N z ↦
    (((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, (Metric.ball z r).indicator (fun _ : X ↦ (1 : ℝ)) y -
      S.σ.real (Metric.ball z r)) ^ 2
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) S.σ := fun N ↦ by
    have hsum : Measurable (fun z : X ↦ ∑ y ∈ P N,
        (Metric.ball z r).indicator (fun _ : X ↦ (1 : ℝ)) y) :=
      Finset.measurable_sum (P N) fun y _ ↦ by
        rw [show (fun z : X ↦ (Metric.ball z r).indicator (fun _ : X ↦ (1 : ℝ)) y) =
          (Metric.ball y r).indicator (fun _ : X ↦ (1 : ℝ)) by
            ext z; by_cases h : dist y z < r <;> simp [Metric.mem_ball, dist_comm z y, h]]
        exact measurable_const.indicator Metric.isOpen_ball.measurableSet
    obtain ⟨x₀⟩ := S.nonempty_space
    have hconst : Measurable (fun z : X ↦ S.σ.real (Metric.ball z r)) := by
      rw [show (fun z : X ↦ S.σ.real (Metric.ball z r)) = fun _ ↦ S.σ.real (Metric.ball x₀ r) from
        funext fun z ↦ S.measureReal_ball_eq_of_centers z x₀ r]; exact measurable_const
    exact (((measurable_const.mul hsum).sub hconst).pow_const 2).aestronglyMeasurable
  have hF_bound : ∀ N, ∀ᵐ z ∂S.σ, ‖F N z‖ ≤ (1 : ℝ) := fun N ↦
    Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsum_nn : 0 ≤ ∑ y ∈ P N, (Metric.ball z r).indicator (fun _ : X ↦ (1 : ℝ)) y :=
        Finset.sum_nonneg fun y _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
      have hsum_le : ∑ y ∈ P N, (Metric.ball z r).indicator (fun _ : X ↦ (1 : ℝ)) y ≤
          ((P N).card : ℝ) :=
        (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun y _ ↦ by
          by_cases hy : y ∈ Metric.ball z r <;> simp [hy]).trans (by simp)
      have havg_nn : 0 ≤ ((P N).card : ℝ)⁻¹ *
          ∑ y ∈ P N, (Metric.ball z r).indicator (fun _ : X ↦ (1 : ℝ)) y :=
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hsum_nn
      have havg_le : ((P N).card : ℝ)⁻¹ *
          ∑ y ∈ P N, (Metric.ball z r).indicator (fun _ : X ↦ (1 : ℝ)) y ≤ 1 := by
        by_cases h0 : (P N).card = 0
        · simp [h0]
        · rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)), mul_one]; exact hsum_le
      have hμ_nn : 0 ≤ S.σ.real (Metric.ball z r) := measureReal_nonneg
      have hμ_le : S.σ.real (Metric.ball z r) ≤ 1 := by
        have := measureReal_mono (Set.subset_univ (Metric.ball z r)) (μ := S.σ)
        rwa [MeasureTheory.probReal_univ] at this
      nlinarith
  have hF_lim : ∀ᵐ z ∂S.σ, Filter.Tendsto (fun N ↦ F N z) Filter.atTop (nhds 0) :=
    Filter.Eventually.of_forall fun z ↦ by
      have h := ((hcap z r hr).sub (tendsto_const_nhds (x := S.σ.real (Metric.ball z r)))).pow 2
      rw [sub_self, zero_pow two_ne_zero] at h; exact h
  have hint_lim : Filter.Tendsto (fun N ↦ ∫ z, F N z ∂S.σ) Filter.atTop (nhds 0) := by
    simpa using MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hF_meas (integrable_const (1 : ℝ)) hF_bound hF_lim
  have hle_ev : ∀ᶠ N in Filter.atTop, (((P N).card : ℝ) ^ 2)⁻¹ * ∑ x ∈ P N, ∑ y ∈ P N,
        (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y)) ≤
      c⁻¹ * ∫ z, F N z ∂S.σ := ((Filter.tendsto_atTop.mp hP 1).mono fun N hN ↦ by
    have hpos : (0 : ℝ) < (P N).card := by linarith
    have hvar : (((P N).card : ℝ) ^ 2)⁻¹ * S.ballNumberVariance (P N) r = ∫ z, F N z ∂S.σ := by
      rw [ballNumberVariance_def, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        simp only [F]; field_simp [hpos.ne'])
    have hbd' : c * ((((P N).card : ℝ) ^ 2)⁻¹ * ∑ x ∈ P N, ∑ y ∈ P N,
          (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y))) ≤
        ∫ z, F N z ∂S.σ := by
      rw [← hvar, show c * ((((P N).card : ℝ) ^ 2)⁻¹ * ∑ x ∈ P N, ∑ y ∈ P N,
          (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y))) =
        (((P N).card : ℝ) ^ 2)⁻¹ * (c * ∑ x ∈ P N, ∑ y ∈ P N,
          (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y))) by ring]
      exact mul_le_mul_of_nonneg_left (S.ballJacobiTerm_le_ballNumberVariance (P N) hr n hn)
        (inv_nonneg.mpr (sq_nonneg _))
    calc (((P N).card : ℝ) ^ 2)⁻¹ * ∑ x ∈ P N, ∑ y ∈ P N,
          (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y))
        = c⁻¹ * (c * ((((P N).card : ℝ) ^ 2)⁻¹ * ∑ x ∈ P N, ∑ y ∈ P N,
            (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y)))) := by
          field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * ∫ z, F N z ∂S.σ := mul_le_mul_of_nonneg_left hbd' (inv_nonneg.mpr hc_pos.le))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hint_lim.const_mul c⁻¹)
    (Filter.Eventually.of_forall fun N ↦
      mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (S.jacobiP_doubleSum_nonneg (P N) n)) hle_ev

private lemma weyl_jacobi_to_real {P : ℕ → Finset X}
    (hP : Filter.Tendsto (fun N ↦ ((P N).card : ℝ)) Filter.atTop Filter.atTop)
    (hjac : ∀ n : ℕ, 1 ≤ n → Filter.Tendsto (fun N ↦ (((P N).card : ℝ) ^ 2)⁻¹ *
      ∑ x ∈ P N, ∑ y ∈ P N,
        (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y)))
      Filter.atTop (nhds 0))
    (f : C(X, ℝ)) :
    Filter.Tendsto (fun N ↦ ((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, f y)
      Filter.atTop (nhds (∫ x, f x ∂S.σ)) := by
  have hev_pos : ∀ᶠ N in Filter.atTop, (0 : ℝ) < ((P N).card : ℝ) :=
    (Filter.tendsto_atTop.mp hP 1).mono fun N hN ↦ by linarith
  have hbasis : ∀ (n : ℕ) (k : Fin (Module.finrank ℝ (S.harmonicSpace n))),
      Filter.Tendsto (fun N ↦ ((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, S.harmonicBasis n k y)
        Filter.atTop (nhds (∫ x, S.harmonicBasis n k x ∂S.σ)) := by
    intro n k; cases n with
    | zero =>
      have hk0 : S.harmonicBasis 0 k ∈ S.polySubmodule 0 :=
        S.harmonicSpace_zero ▸ S.harmonicBasis_mem 0 k
      rw [S.polySubmodule_zero, Submodule.mem_span_singleton] at hk0
      rcases hk0 with ⟨c, hc⟩
      have hval : ∀ y : X, S.harmonicBasis 0 k y = c := fun y ↦ by rw [← hc]; simp
      rw [show ∫ x, S.harmonicBasis 0 k x ∂S.σ = c from by
        rw [integral_congr_ae (Filter.Eventually.of_forall hval), integral_const]; simp]
      refine tendsto_const_nhds.congr' (hev_pos.mono fun N hN ↦ ?_)
      dsimp only
      rw [Finset.sum_congr rfl fun y _ ↦ hval y, Finset.sum_const, nsmul_eq_mul]
      field_simp [hN.ne']
    | succ m =>
      rw [S.integral_harmonicSpace_eq_zero (Nat.succ_pos m) (S.harmonicBasis_mem (m + 1) k)]
      let κ := Polynomial.projJacobiMult S.α S.β (m + 1) /
        (Polynomial.jacobiPoly ℝ S.α S.β (m + 1)).eval 1
      have hsq_le : ∀ N : ℕ, (((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, S.harmonicBasis (m + 1) k y) ^ 2 ≤
          κ * ((((P N).card : ℝ) ^ 2)⁻¹ * ∑ x ∈ P N, ∑ y ∈ P N,
            (Polynomial.jacobiPoly ℝ S.α S.β (m + 1)).eval (Real.cos (2 * dist x y))) := fun N ↦ by
        have hsum_add : ∑ j : Fin (Module.finrank ℝ (S.harmonicSpace (m + 1))),
              (∑ x ∈ P N, S.harmonicBasis (m + 1) j x) ^ 2 =
            κ * ∑ x ∈ P N, ∑ y ∈ P N,
              (Polynomial.jacobiPoly ℝ S.α S.β (m + 1)).eval (Real.cos (2 * dist x y)) := by
          rw [Finset.mul_sum]
          have h1 : ∀ x ∈ P N, κ * ∑ y ∈ P N,
                (Polynomial.jacobiPoly ℝ S.α S.β (m + 1)).eval (Real.cos (2 * dist x y)) =
              ∑ y ∈ P N, ∑ j : Fin (Module.finrank ℝ (S.harmonicSpace (m + 1))),
                S.harmonicBasis (m + 1) j x * S.harmonicBasis (m + 1) j y := fun x _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦
              (S.additionTheorem (m + 1) x y).symm
          rw [Finset.sum_congr rfl h1]
          conv_rhs => arg 2; ext x; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
        have hle_j : (∑ y ∈ P N, S.harmonicBasis (m + 1) k y) ^ 2 ≤
            κ * ∑ x ∈ P N, ∑ y ∈ P N,
              (Polynomial.jacobiPoly ℝ S.α S.β (m + 1)).eval (Real.cos (2 * dist x y)) :=
          hsum_add ▸ Finset.single_le_sum
            (f := fun j ↦ (∑ x ∈ P N, S.harmonicBasis (m + 1) j x) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
        rw [mul_pow, inv_pow, show κ * ((((P N).card : ℝ) ^ 2)⁻¹ * ∑ x ∈ P N, ∑ y ∈ P N,
            (Polynomial.jacobiPoly ℝ S.α S.β (m + 1)).eval (Real.cos (2 * dist x y))) =
          (((P N).card : ℝ) ^ 2)⁻¹ * (κ * ∑ x ∈ P N, ∑ y ∈ P N,
            (Polynomial.jacobiPoly ℝ S.α S.β (m + 1)).eval (Real.cos (2 * dist x y))) by ring]
        exact mul_le_mul_of_nonneg_left hle_j (inv_nonneg.mpr (sq_nonneg _))
      have hsq_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (hjac (m + 1) (Nat.succ_pos m)).const_mul κ) (fun _ ↦ sq_nonneg _) hsq_le
      rw [Metric.tendsto_atTop] at hsq_lim ⊢
      intro ε hε; obtain ⟨N₀, hN₀⟩ := hsq_lim (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hlt := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
      rw [Real.dist_eq, sub_zero]
      nlinarith [sq_abs (((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, S.harmonicBasis (m + 1) k y),
        abs_nonneg (((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, S.harmonicBasis (m + 1) k y)]
  have hpoly : ∀ (M : ℕ) {p : C(X, ℝ)}, p ∈ S.polySubmodule M →
      Filter.Tendsto (fun N ↦ ((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, p y)
        Filter.atTop (nhds (∫ x, p x ∂S.σ)) := fun M p hp ↦ by
    rw [S.mem_polySubmodule_eq_sum_harmonicBasis M hp]
    have hsum_avg : (fun N ↦ ((P N).card : ℝ)⁻¹ * ∑ y ∈ P N,
          (∑ n ∈ Finset.range (M + 1), ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
            (∫ z, p z * S.harmonicBasis n k z ∂S.σ) • S.harmonicBasis n k) y) =
        fun N ↦ ∑ n ∈ Finset.range (M + 1), ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
          (∫ z, p z * S.harmonicBasis n k z ∂S.σ) *
            (((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, S.harmonicBasis n k y) := by
      ext N; simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum]; ring
    have hsum_int : ∫ x, (∑ n ∈ Finset.range (M + 1),
          ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
            (∫ z, p z * S.harmonicBasis n k z ∂S.σ) • S.harmonicBasis n k) x ∂S.σ =
        ∑ n ∈ Finset.range (M + 1), ∑ k : Fin (Module.finrank ℝ (S.harmonicSpace n)),
          (∫ z, p z * S.harmonicBasis n k z ∂S.σ) * ∫ x, S.harmonicBasis n k x ∂S.σ := by
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rw [MeasureTheory.integral_finsetSum _ fun n _ ↦
        MeasureTheory.integrable_finsetSum _ fun k _ ↦ S.integrable_cont
          (show Continuous fun x ↦ (∫ z, p z * S.harmonicBasis n k z ∂S.σ) *
            S.harmonicBasis n k x from
            continuous_const.mul (S.harmonicBasis n k).continuous)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ S.integrable_cont
        (show Continuous fun x ↦ (∫ z, p z * S.harmonicBasis n k z ∂S.σ) *
          S.harmonicBasis n k x from
          continuous_const.mul (S.harmonicBasis n k).continuous)]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    rw [hsum_avg, hsum_int]
    exact tendsto_finset_sum_real _ fun n _ ↦ tendsto_finset_sum_real _ fun k _ ↦
      (hbasis n k).const_mul _
  rw [Metric.tendsto_atTop]; intro ε hε
  have hf_cl : f ∈ (⨆ M : ℕ, S.polySubmodule M).topologicalClosure := by
    rw [S.polySubmodule_dense]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hf_cl
  obtain ⟨p, hp, hfp⟩ := hf_cl (ε / 3) (by positivity)
  obtain ⟨M, hMp⟩ := (Submodule.mem_iSup_of_directed S.polySubmodule
    S.monotone_polySubmodule.directed_le).mp hp
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hpoly M hMp) (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev_pos
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have hN1 := hN₁ N (le_trans (le_max_left _ _) hN)
  have hN2 := hN₂ N (le_trans (le_max_right _ _) hN)
  have hpt : ∀ x : X, |f x - p x| ≤ ε / 3 := fun x ↦ by
    have hnorm : ‖f - p‖ < ε / 3 := by rwa [← dist_eq_norm]
    simpa [Real.norm_eq_abs] using (ContinuousMap.norm_coe_le_norm (f - p) x).trans hnorm.le
  have havg_diff : |((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, f y -
      ((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, p y| ≤ ε / 3 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hN2)]
    calc ((P N).card : ℝ)⁻¹ * |∑ y ∈ P N, (f y - p y)|
        ≤ ((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, |f y - p y| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN2.le)
      _ ≤ ((P N).card : ℝ)⁻¹ * ∑ _y ∈ P N, (ε / 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ hpt y) (inv_nonneg.mpr hN2.le)
      _ = ε / 3 := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hN2.ne']
  have hint_diff : |∫ x, p x ∂S.σ - ∫ x, f x ∂S.σ| ≤ ε / 3 := by
    rw [← integral_sub (S.integrable_cont p.continuous) (S.integrable_cont f.continuous)]
    calc |∫ x, (p x - f x) ∂S.σ| ≤ ∫ x, |p x - f x| ∂S.σ := abs_integral_le_integral_abs
      _ ≤ ∫ _x, (ε / 3) ∂S.σ := integral_mono
          (S.integrable_cont (p.continuous.sub f.continuous).abs) (integrable_const _)
          fun x ↦ by rw [abs_sub_comm]; exact hpt x
      _ = ε / 3 := by rw [integral_const]; simp
  rw [Real.dist_eq] at hN1 ⊢
  have htri : |((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, f y - ∫ x, f x ∂S.σ| ≤
      |((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, f y - ((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, p y| +
      |((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, p y - ∫ x, p x ∂S.σ| +
      |∫ x, p x ∂S.σ - ∫ x, f x ∂S.σ| := by
    have h1 := abs_add_le
      (((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, f y - ((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, p y)
      (((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, p y - ∫ x, p x ∂S.σ)
    have h2 := abs_add_le
      ((((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, f y - ((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, p y) +
        (((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, p y - ∫ x, p x ∂S.σ))
      (∫ x, p x ∂S.σ - ∫ x, f x ∂S.σ)
    have heq : ((((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, f y - ((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, p y) +
        (((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, p y - ∫ x, p x ∂S.σ)) +
        (∫ x, p x ∂S.σ - ∫ x, f x ∂S.σ) =
      ((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, f y - ∫ x, f x ∂S.σ := by ring
    rw [heq] at h2; linarith
  linarith

private lemma continuous_ballMeasure_Icc (x : X) :
    ContinuousOn (fun t : ℝ ↦ S.σ.real (Metric.ball x t)) (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
  have hw : Continuous fun θ : ℝ ↦ Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1) :=
    (Real.continuous_sin.rpow_const fun _ ↦ Or.inr S.two_mul_α_add_one_nonneg).mul
      (Real.continuous_cos.rpow_const fun _ ↦ Or.inr S.two_mul_β_add_one_nonneg)
  exact (continuous_const.mul (intervalIntegral.continuous_primitive
    (fun a b ↦ hw.intervalIntegrable a b) 0)).continuousOn.congr
      fun t ht ↦ S.measureReal_ball_eq x ht

private lemma weyl_real_to_cap {P : ℕ → Finset X}
    (hreal : ∀ f : C(X, ℝ), Filter.Tendsto (fun N ↦ ((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, f y)
      Filter.atTop (nhds (∫ x, f x ∂S.σ)))
    (x : X) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    Filter.Tendsto (fun N ↦ ((P N).card : ℝ)⁻¹ *
      ∑ y ∈ P N, (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) y)
      Filter.atTop (nhds (S.σ.real (Metric.ball x r))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hex_hi : ∃ f_hi : C(X, ℝ),
      (∀ y : X, (Metric.ball x r).indicator (fun _ : X ↦ (1 : ℝ)) y ≤ f_hi y) ∧
      ∫ y, f_hi y ∂S.σ < S.σ.real (Metric.ball x r) + ε / 2 := by
    by_cases htop : r = Real.pi / 2
    · refine ⟨1, fun y ↦ by by_cases hy : y ∈ Metric.ball x r <;> simp [hy], ?_⟩
      have hcb : Metric.closedBall x (Real.pi / 2) = Set.univ := by
        ext y; simp [S.dist_le_pi_div_two y x]
      rw [htop, ← S.measureReal_closedBall_eq_ball x (Real.pi / 2), hcb,
        MeasureTheory.probReal_univ]; simp [integral_const]; linarith
    · have hlt : r < Real.pi / 2 := lt_of_le_of_ne hr.2 htop
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
        ((S.continuous_ballMeasure_Icc x).continuousWithinAt hr) (ε / 2) (half_pos hε)
      let η := min (δ / 2) ((Real.pi / 2 - r) / 2)
      have hη : 0 < η := lt_min (half_pos hδ_pos) (by linarith)
      have hμ_hi : S.σ.real (Metric.ball x (r + η)) < S.σ.real (Metric.ball x r) + ε / 2 := by
        have hrη : r + η ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
          ⟨by linarith [hr.1], by linarith [min_le_right (δ / 2) ((Real.pi / 2 - r) / 2)]⟩
        have hdist : dist (r + η) r < δ := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη]
          exact (min_le_left (δ / 2) ((Real.pi / 2 - r) / 2)).trans_lt (half_lt_self hδ_pos)
        have := hδ hrη hdist
        rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
      let f_hi : C(X, ℝ) := ⟨fun y ↦ max 0 (min 1 (1 - (dist x y - r) / η)),
        continuous_const.max (continuous_const.min (continuous_const.sub
          (((continuous_dist.comp (continuous_const.prodMk continuous_id)).sub
            continuous_const).div_const η)))⟩
      refine ⟨f_hi, fun y ↦ ?_, ?_⟩
      · by_cases hy : y ∈ Metric.ball x r
        · have hlt' : dist x y < r := by simpa [dist_comm] using hy
          have h1 : 1 ≤ 1 - (dist x y - r) / η := by
            linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : dist x y - r ≤ 0) hη.le]
          simp [f_hi, hy, min_eq_left h1]
        · simp [f_hi, hy]
      · refine (integral_mono (S.integrable_cont f_hi.continuous)
          (S.integrable_ball_indicator x (r + η)) fun y ↦ ?_).trans_lt ?_
        · by_cases hy : y ∈ Metric.ball x (r + η)
          · simp [f_hi, hy]
          · have hge : r + η ≤ dist x y := by rw [Metric.mem_ball, dist_comm] at hy; linarith
            have hle0 : 1 - (dist x y - r) / η ≤ 0 := by
              linarith [(one_le_div hη).mpr (by linarith : η ≤ dist x y - r)]
            simp [f_hi, hy, min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
        · rwa [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_one]
  have hex_lo : ∃ f_lo : C(X, ℝ),
      (∀ y : X, f_lo y ≤ (Metric.ball x r).indicator (fun _ : X ↦ (1 : ℝ)) y) ∧
      S.σ.real (Metric.ball x r) - ε / 2 < ∫ y, f_lo y ∂S.σ := by
    by_cases hbot : r = 0
    · refine ⟨0, fun y ↦ by simp [hbot], ?_⟩; simp [hbot]; linarith
    · have hpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hbot)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
        ((S.continuous_ballMeasure_Icc x).continuousWithinAt hr) (ε / 2) (half_pos hε)
      let η := min (δ / 2) (r / 2)
      have hη : 0 < η := lt_min (half_pos hδ_pos) (half_pos hpos)
      have hμ_lo : S.σ.real (Metric.ball x r) - ε / 2 < S.σ.real (Metric.ball x (r - η)) := by
        have hrη : r - η ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
          ⟨by linarith [min_le_right (δ / 2) (r / 2)], by linarith [hr.2]⟩
        have hdist : dist (r - η) r < δ := by
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hη]
          exact (min_le_left (δ / 2) (r / 2)).trans_lt (half_lt_self hδ_pos)
        have := hδ hrη hdist
        rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
      let f_lo : C(X, ℝ) := ⟨fun y ↦ max 0 (min 1 ((r - dist x y) / η)),
        continuous_const.max (continuous_const.min ((continuous_const.sub
          (continuous_dist.comp (continuous_const.prodMk continuous_id))).div_const η))⟩
      refine ⟨f_lo, fun y ↦ ?_, hμ_lo.trans_le ?_⟩
      · by_cases hy : y ∈ Metric.ball x r
        · simp [f_lo, hy]
        · have hge : r ≤ dist x y := by rw [Metric.mem_ball, dist_comm] at hy; linarith
          have hle0 : (r - dist x y) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
          simp [f_lo, hy, min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
      · calc S.σ.real (Metric.ball x (r - η))
            = ∫ y, (Metric.ball x (r - η)).indicator (fun _ : X ↦ (1 : ℝ)) y ∂S.σ := by
              rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet]; simp
          _ ≤ ∫ y, f_lo y ∂S.σ := integral_mono (S.integrable_ball_indicator x (r - η))
              (S.integrable_cont f_lo.continuous) fun y ↦ by
                by_cases hy : y ∈ Metric.ball x (r - η)
                · have hlt' : dist x y < r - η := by simpa [dist_comm] using hy
                  have h1 : 1 ≤ (r - dist x y) / η := (one_le_div hη).mpr (by linarith)
                  simp [f_lo, hy, min_eq_left h1]
                · simp [f_lo, hy]
  obtain ⟨f_hi, hhi_le, hhi_int⟩ := hex_hi
  obtain ⟨f_lo, hlo_le, hlo_int⟩ := hex_lo
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hreal f_hi) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hreal f_lo) (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
  have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
  rw [Real.dist_eq] at h1 h2 ⊢
  have havg_hi := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y (_ : y ∈ P N) ↦ hhi_le y)
    (inv_nonneg.mpr (Nat.cast_nonneg (P N).card))
  have havg_lo := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y (_ : y ∈ P N) ↦ hlo_le y)
    (inv_nonneg.mpr (Nat.cast_nonneg (P N).card))
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h1).2]⟩

private lemma weyl_real_iff_complex {P : ℕ → Finset X} :
    (∀ f : C(X, ℝ), Filter.Tendsto (fun N ↦ ((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, f y)
        Filter.atTop (nhds (∫ x, f x ∂S.σ))) ↔
    (∀ f : C(X, ℂ), Filter.Tendsto (fun N ↦ (((P N).card : ℝ) : ℂ)⁻¹ * ∑ y ∈ P N, f y)
        Filter.atTop (nhds (∫ x, f x ∂S.σ))) := by
  constructor
  · intro hreal f
    let fre : C(X, ℝ) := ⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩
    let fim : C(X, ℝ) := ⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩
    have hf_int : Integrable f S.σ :=
      integrableOn_univ.mp (f.continuous.continuousOn.integrableOn_compact isCompact_univ)
    have hre : (∫ x, f x ∂S.σ).re = ∫ x, fre x ∂S.σ := by
      simpa [fre] using (Complex.reCLM.integral_comp_comm hf_int).symm
    have him : (∫ x, f x ∂S.σ).im = ∫ x, fim x ∂S.σ := by
      simpa [fim] using (Complex.imCLM.integral_comp_comm hf_int).symm
    have hlim := ((Complex.continuous_ofReal.tendsto _).comp (hreal fre)).add
      (((Complex.continuous_ofReal.tendsto _).comp (hreal fim)).mul_const Complex.I)
    have hrhs : ((∫ x, fre x ∂S.σ : ℝ) : ℂ) + ((∫ x, fim x ∂S.σ : ℝ) : ℂ) * Complex.I =
        ∫ x, f x ∂S.σ := by rw [← hre, ← him, Complex.re_add_im]
    rw [hrhs] at hlim
    refine hlim.congr fun N ↦ ?_
    simp only [Function.comp_apply, fre, fim, ContinuousMap.coe_mk]
    push_cast
    rw [mul_assoc, ← mul_add, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun y _ ↦ Complex.re_add_im (f y)
  · intro hcomp f
    let fc : C(X, ℂ) := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    have hf_int : Integrable fc S.σ :=
      integrableOn_univ.mp (fc.continuous.continuousOn.integrableOn_compact isCompact_univ)
    have hlim := (Complex.continuous_re.tendsto _).comp (hcomp fc)
    rw [show (∫ x, fc x ∂S.σ).re = ∫ x, f x ∂S.σ by
      simpa [fc] using (Complex.reCLM.integral_comp_comm hf_int).symm] at hlim
    refine hlim.congr fun N ↦ ?_
    simp only [Function.comp_apply, fc, ContinuousMap.coe_mk]
    rw [show (((P N).card : ℝ) : ℂ)⁻¹ * ∑ y ∈ P N, (f y : ℂ) =
      ((((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, f y : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]

/-- Weyl equidistribution equivalence (`List.TFAE`) for a sequence of finite point configurations
`P : ℕ → Finset X` with `|P N| → ∞`, connecting spherical-cap equidistribution, real and complex
continuous-function equidistribution, and vanishing of normalized Jacobi zonal double sums. -/
theorem weyl_equidistribution_tfae (P : ℕ → Finset X)
    (hP : Filter.Tendsto (fun N ↦ ((P N).card : ℝ)) Filter.atTop Filter.atTop) :
    List.TFAE [
      ∀ (x : X), ∀ r ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        Filter.Tendsto
          (fun N ↦ ((P N).card : ℝ)⁻¹ *
            ∑ y ∈ P N, (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) y)
          Filter.atTop (nhds (S.σ.real (Metric.ball x r))),
      ∀ f : C(X, ℝ),
        Filter.Tendsto
          (fun N ↦ ((P N).card : ℝ)⁻¹ * ∑ y ∈ P N, f y)
          Filter.atTop (nhds (∫ x, f x ∂S.σ)),
      ∀ f : C(X, ℂ),
        Filter.Tendsto
          (fun N ↦ (((P N).card : ℝ) : ℂ)⁻¹ * ∑ y ∈ P N, f y)
          Filter.atTop (nhds (∫ x, f x ∂S.σ)),
      ∀ n : ℕ, 1 ≤ n →
        Filter.Tendsto
          (fun N ↦ (((P N).card : ℝ) ^ 2)⁻¹ *
            ∑ x ∈ P N, ∑ y ∈ P N,
              (Polynomial.jacobiPoly ℝ S.α S.β n).eval (Real.cos (2 * dist x y)))
          Filter.atTop (nhds 0)
    ] := by
  tfae_have 1 → 4 := fun hcap n hn ↦ S.weyl_cap_to_jacobi hP hcap n hn
  tfae_have 4 → 2 := fun hjac f ↦ S.weyl_jacobi_to_real hP hjac f
  tfae_have 2 → 1 := fun hreal x r hr ↦ S.weyl_real_to_cap hreal x hr
  tfae_have 2 ↔ 3 := S.weyl_real_iff_complex
  tfae_finish

/-! ### 5. Uniform Jacobi Expansion of `sin (dist x y)` -/

/-- Uniformly convergent Jacobi zonal series expansion of
`(∫ z, sin (dist y z) ∂σ) - sin (dist x y)`. The coefficient
`2 * Polynomial.negSinJacobiCoeff S.α S.β (n + 1)` accounts for the factor of `2` in
`S.zonalConst`. -/
theorem hasSum_sin_dist_jacobi (x y : X) :
    HasSum (fun n : ℕ ↦
      (2 * Polynomial.negSinJacobiCoeff S.α S.β (n + 1)) *
        (Polynomial.jacobiPoly ℝ S.α S.β (n + 1)).eval (Real.cos (2 * dist x y)))
      ((∫ z, Real.sin (dist y z) ∂S.σ) - Real.sin (dist x y)) := by
  let a : ℕ → ℝ := fun n ↦ 2 * Polynomial.negSinJacobiCoeff S.α S.β (n + 1)
  let F : ℕ → C(X, ℝ) := fun n ↦ a n • zonalPolyMap y (Polynomial.jacobiPoly ℝ S.α S.β (n + 1))
  obtain ⟨_, C₁, _, hC₁, hneg_bd⟩ :=
    Polynomial.neg_sin_jacobiCoeff_asymp S.neg_one_lt_α S.neg_one_lt_β
  obtain ⟨_, C₂, _, hC₂, hP1_bd⟩ := Polynomial.eval_one_jacobiPoly_asymp S.neg_one_lt_α S.β
  have hF_norm : ∀ n : ℕ, ‖F n‖ ≤ (2 * C₁ * C₂) * (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := fun n ↦ by
    have ha_pos : 0 < a n := mul_pos zero_lt_two
      (Polynomial.negSinJacobiCoeff_pos S.neg_one_lt_α S.neg_one_lt_β (Nat.succ_pos n))
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z ↦ ?_
    simp only [F, ContinuousMap.smul_apply, smul_eq_mul, zonalPolyMap_apply, Real.norm_eq_abs,
      abs_mul, abs_of_pos ha_pos]
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    calc a n * |(Polynomial.jacobiPoly ℝ S.α S.β (n + 1)).eval (Real.cos (2 * dist y z))|
        ≤ a n * (Polynomial.jacobiPoly ℝ S.α S.β (n + 1)).eval 1 :=
          mul_le_mul_of_nonneg_left (S.abs_jacobiP_cos_two_dist_le_eval_one (n + 1) y z) ha_pos.le
      _ ≤ (2 * (C₁ * ((n + 1 : ℕ) : ℝ) ^ (-(S.α + 2)))) * (C₂ * ((n + 1 : ℕ) : ℝ) ^ S.α) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hneg_bd (n + 1) (Nat.succ_pos n)).2 zero_le_two)
            (hP1_bd (n + 1) (Nat.succ_pos n)).2
            (Polynomial.eval_one_jacobiPoly_pos S.neg_one_lt_α S.β (n + 1)).le (by positivity)
      _ = (2 * C₁ * C₂) * (((n + 1 : ℕ) : ℝ) ^ (-(S.α + 2)) * ((n + 1 : ℕ) : ℝ) ^ S.α) := by ring
      _ = (2 * C₁ * C₂) * (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by
          rw [← Real.rpow_add hn_pos, show -(S.α + 2) + S.α = -(2 : ℝ) by ring,
            Real.rpow_neg hn_pos.le]
  have hF_sum : Summable F := Summable.of_norm_bounded (((Real.summable_nat_rpow_inv.mpr
    (by norm_num : (1 : ℝ) < 2)).comp_injective Nat.succ_injective).mul_left _) hF_norm
  let g : C(X, ℝ) := ∑' n : ℕ, F n
  have hg_hs : HasSum F g := hF_sum.hasSum
  let fy : C(X, ℝ) := ⟨fun z ↦ (∫ w, Real.sin (dist y w) ∂S.σ) - Real.sin (dist z y),
    continuous_const.sub (Real.continuous_sin.comp
      (continuous_dist.comp (continuous_id.prodMk continuous_const)))⟩
  have hinner_eq : ∀ (m : ℕ) (k : Fin (Module.finrank ℝ (S.harmonicSpace m))),
      ⟪S.toL2 g, S.toL2 (S.harmonicBasis m k)⟫_ℝ = ⟪S.toL2 fy, S.toL2 (S.harmonicBasis m k)⟫_ℝ := by
    intro m k
    have hL2_hs : HasSum (fun n ↦ ⟪S.toL2 (F n), S.toL2 (S.harmonicBasis m k)⟫_ℝ)
        ⟪S.toL2 g, S.toL2 (S.harmonicBasis m k)⟫_ℝ := by
      let L : Lp ℝ 2 S.σ →L[ℝ] ℝ := innerSL ℝ (S.toL2 (S.harmonicBasis m k))
      have h2 := (hg_hs.map S.toL2.toLinearMap.toAddMonoidHom S.toL2.continuous).map
        L.toLinearMap.toAddMonoidHom L.continuous
      rw [real_inner_comm]
      exact h2.congr_fun fun n ↦ by simp [L, real_inner_comm]
    cases m with
    | zero =>
      have hLHS0 : ⟪S.toL2 g, S.toL2 (S.harmonicBasis 0 k)⟫_ℝ = 0 :=
        hL2_hs.unique (hasSum_zero.congr_fun fun n ↦ by
          rw [S.inner_toL2, S.integral_harmonicSpace_mul_eq_zero (Nat.succ_ne_zero n)
            (Submodule.smul_mem _ _ (S.zonalPolyMap_jacobiPoly_mem_harmonicSpace (n + 1) y))
            (S.harmonicBasis_mem 0 k)])
      have hk0 : S.harmonicBasis 0 k ∈ S.polySubmodule 0 :=
        S.harmonicSpace_zero ▸ S.harmonicBasis_mem 0 k
      rw [S.polySubmodule_zero, Submodule.mem_span_singleton] at hk0
      rcases hk0 with ⟨c, hc⟩
      have hRHS0 : ⟪S.toL2 fy, S.toL2 (S.harmonicBasis 0 k)⟫_ℝ = 0 := by
        rw [S.inner_toL2, show (fun z ↦ fy z * S.harmonicBasis 0 k z) = fun z ↦ c * fy z by
            ext z; rw [← hc]; simp [mul_comm], integral_const_mul]
        have hfy0 : ∫ z, fy z ∂S.σ = 0 := by
          simp only [fy, ContinuousMap.coe_mk]
          have hsin_int : Integrable (fun z : X ↦ Real.sin (dist z y)) S.σ :=
            S.integrable_cont (Real.continuous_sin.comp
              (continuous_dist.comp (continuous_id.prodMk continuous_const)))
          rw [integral_sub (integrable_const _) hsin_int, integral_const]
          simp only [smul_eq_mul, MeasureTheory.probReal_univ, one_mul]
          rw [show (fun z ↦ Real.sin (dist z y)) = fun z ↦ Real.sin (dist y z) by
            ext z; rw [dist_comm], sub_self]
        rw [hfy0, mul_zero]
      rw [hLHS0, hRHS0]
    | succ d =>
      have hLHSd : ⟪S.toL2 g, S.toL2 (S.harmonicBasis (d + 1) k)⟫_ℝ =
          ⟪S.toL2 (F d), S.toL2 (S.harmonicBasis (d + 1) k)⟫_ℝ := by
        refine hL2_hs.unique ((hasSum_ite_eq d _).congr_fun fun n ↦ ?_)
        split_ifs with hnd
        · subst hnd; rfl
        · rw [S.inner_toL2, S.integral_harmonicSpace_mul_eq_zero (by omega : n + 1 ≠ d + 1)
            (Submodule.smul_mem _ _ (S.zonalPolyMap_jacobiPoly_mem_harmonicSpace (n + 1) y))
            (S.harmonicBasis_mem (d + 1) k)]
      have hFd : ⟪S.toL2 (F d), S.toL2 (S.harmonicBasis (d + 1) k)⟫_ℝ =
          a d * ((Polynomial.jacobiPoly ℝ S.α S.β (d + 1)).eval 1 /
            Polynomial.projJacobiMult S.α S.β (d + 1)) * S.harmonicBasis (d + 1) k y := by
        rw [S.inner_toL2]
        have hm_ne := (Polynomial.projJacobiMult_pos S.neg_one_lt_α S.neg_one_lt_β (d + 1)).ne'
        have hP1_ne := (Polynomial.eval_one_jacobiPoly_pos S.neg_one_lt_α (β := S.β) (d + 1)).ne'
        rw [show (fun z ↦ F d z * S.harmonicBasis (d + 1) k z) = fun z ↦
            ∑ j : Fin (Module.finrank ℝ (S.harmonicSpace (d + 1))),
              (a d * ((Polynomial.jacobiPoly ℝ S.α S.β (d + 1)).eval 1 /
                Polynomial.projJacobiMult S.α S.β (d + 1)) * S.harmonicBasis (d + 1) j y) *
                (S.harmonicBasis (d + 1) j z * S.harmonicBasis (d + 1) k z) by
            ext z; simp only [F, ContinuousMap.smul_apply, smul_eq_mul, zonalPolyMap_apply]
            have heval : (Polynomial.jacobiPoly ℝ S.α S.β (d + 1)).eval (Real.cos (2 * dist y z)) =
                ((Polynomial.jacobiPoly ℝ S.α S.β (d + 1)).eval 1 /
                  Polynomial.projJacobiMult S.α S.β (d + 1)) *
                  ∑ j, S.harmonicBasis (d + 1) j y * S.harmonicBasis (d + 1) j z := by
              rw [S.additionTheorem (d + 1) y z]; field_simp [hm_ne, hP1_ne]
            rw [heval, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring,
          MeasureTheory.integral_finsetSum _ fun j _ ↦ S.integrable_cont
            (show Continuous fun z ↦ (a d * ((Polynomial.jacobiPoly ℝ S.α S.β (d + 1)).eval 1 /
              Polynomial.projJacobiMult S.α S.β (d + 1)) * S.harmonicBasis (d + 1) j y) *
              (S.harmonicBasis (d + 1) j z * S.harmonicBasis (d + 1) k z) from
              continuous_const.mul ((S.harmonicBasis (d + 1) j).continuous.mul
                (S.harmonicBasis (d + 1) k).continuous))]
        simp_rw [integral_const_mul, S.integral_harmonicBasis_mul (d + 1), mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hRHSd : ⟪S.toL2 fy, S.toL2 (S.harmonicBasis (d + 1) k)⟫_ℝ =
          a d * ((Polynomial.jacobiPoly ℝ S.α S.β (d + 1)).eval 1 /
            Polynomial.projJacobiMult S.α S.β (d + 1)) * S.harmonicBasis (d + 1) k y := by
        rw [S.inner_toL2]
        have hi1 : Integrable (fun z ↦ (∫ w, Real.sin (dist y w) ∂S.σ) *
            S.harmonicBasis (d + 1) k z) S.σ :=
          S.integrable_cont (continuous_const.mul (S.harmonicBasis (d + 1) k).continuous)
        have hi2 : Integrable (fun z ↦ (-Real.sin (dist y z)) * S.harmonicBasis (d + 1) k z) S.σ :=
          S.integrable_cont ((Real.continuous_sin.comp (continuous_dist.comp
            (continuous_const.prodMk continuous_id))).neg.mul (S.harmonicBasis (d +
              1) k).continuous)
        rw [show (fun z ↦ fy z * S.harmonicBasis (d + 1) k z) = fun z ↦
            (∫ w, Real.sin (dist y w) ∂S.σ) * S.harmonicBasis (d + 1) k z +
            (-Real.sin (dist y z)) * S.harmonicBasis (d + 1) k z by
              ext z; simp [fy, dist_comm z y]; ring,
          integral_add hi1 hi2, integral_const_mul,
          S.integral_harmonicSpace_eq_zero (Nat.succ_pos d) (S.harmonicBasis_mem (d + 1) k),
          mul_zero, zero_add,
          S.funk_hecke_harmonicBasis (d + 1) k y (φ := fun θ ↦ -Real.sin θ)
            Real.continuous_sin.neg.measurable
            ⟨1, fun θ _ ↦ by simpa using Real.abs_sin_le_one θ⟩]
        rw [show ∫ θ in (0 : ℝ)..(Real.pi / 2), (-Real.sin θ) *
            (Polynomial.jacobiPoly ℝ S.α S.β (d + 1)).eval (Real.cos (2 * θ)) *
              Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1) =
            -(∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ *
              (Polynomial.jacobiPoly ℝ S.α S.β (d + 1)).eval (Real.cos (2 * θ)) *
                Real.sin θ ^ (2 * S.α + 1) * Real.cos θ ^ (2 * S.β + 1)) by
            rw [← intervalIntegral.integral_neg]
            exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
        simp only [a, Polynomial.negSinJacobiCoeff_def, zonalConst_def]
        have hm_ne := (Polynomial.projJacobiMult_pos S.neg_one_lt_α S.neg_one_lt_β (d + 1)).ne'
        have hP1_ne := (Polynomial.eval_one_jacobiPoly_pos S.neg_one_lt_α (β := S.β) (d + 1)).ne'
        field_simp [hm_ne, hP1_ne]
      rw [hLHSd, hFd, hRHSd]
  have h0 : ⟪S.toL2 (g - fy), S.toL2 (g - fy)⟫_ℝ = 0 :=
    (S.hasSum_harmonicL2_inner_mul_inner (S.toL2 (g - fy)) (S.toL2 (g - fy))).unique
      (hasSum_zero.congr_fun fun m ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [map_sub, inner_sub_left, hinner_eq m k, sub_self, zero_mul])
  rw [S.inner_toL2, show (fun z ↦ (g - fy) z * (g - fy) z) = fun z ↦ (g - fy) z ^ 2 by
    ext z; ring] at h0
  have hgf : g = fy := sub_eq_zero.mp (S.eq_zero_of_integral_sq_eq_zero h0)
  have heval_hs := hg_hs.map (ContinuousMap.evalCLM ℝ x).toLinearMap.toAddMonoidHom
    (ContinuousMap.evalCLM ℝ x).continuous
  rw [hgf] at heval_hs
  refine heval_hs.congr_fun fun n ↦ ?_
  change (2 * Polynomial.negSinJacobiCoeff S.α S.β (n + 1)) *
      (Polynomial.jacobiPoly ℝ S.α S.β (n + 1)).eval (Real.cos (2 * dist x y)) =
    (ContinuousMap.evalCLM ℝ x) (F n)
  simp only [F, a, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
    zonalPolyMap_apply, dist_comm y x]

/-- Double-sum Jacobi series expansion of the `sin (dist x y)` energy defect for any finite point
set `P : Finset X`. -/
theorem hasSum_sin_dist_doubleSum (P : Finset X) :
    HasSum (fun n : ℕ ↦
      (2 * Polynomial.negSinJacobiCoeff S.α S.β (n + 1)) *
        ∑ x ∈ P, ∑ y ∈ P,
          (Polynomial.jacobiPoly ℝ S.α S.β (n + 1)).eval (Real.cos (2 * dist x y)))
      (((P.card : ℝ) ^ 2) * (∫ x, ∫ y, Real.sin (dist x y) ∂S.σ ∂S.σ) -
        ∑ x ∈ P, ∑ y ∈ P, Real.sin (dist x y)) := by
  let I₀ := ∫ a, ∫ b, Real.sin (dist a b) ∂S.σ ∂S.σ
  have hsin_const : ∀ y : X, ∫ z, Real.sin (dist y z) ∂S.σ = I₀ := fun y ↦ by
    have hval : ∀ a : X, ∫ b, Real.sin (dist a b) ∂S.σ = ∫ z, Real.sin (dist y z) ∂S.σ := fun a ↦ by
      rw [S.zonalIntegral a Real.continuous_sin.measurable ⟨1, fun θ _ ↦ Real.abs_sin_le_one θ⟩,
        S.zonalIntegral y Real.continuous_sin.measurable ⟨1, fun θ _ ↦ Real.abs_sin_le_one θ⟩]
    dsimp only [I₀]; rw [integral_congr_ae (Filter.Eventually.of_forall hval), integral_const]; simp
  have hsum := hasSum_sum fun x (_ : x ∈ P) ↦
    hasSum_sum fun y (_ : y ∈ P) ↦ S.hasSum_sin_dist_jacobi x y
  have hrhs : ∑ x ∈ P, ∑ y ∈ P, ((∫ z, Real.sin (dist y z) ∂S.σ) - Real.sin (dist x y)) =
      ((P.card : ℝ) ^ 2) * I₀ - ∑ x ∈ P, ∑ y ∈ P, Real.sin (dist x y) := by
    rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hsin_const y]]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hrhs] at hsum
  exact hsum.congr_fun fun _ ↦ by simp_rw [← Finset.mul_sum]

end
end CompactProjectiveHarmonicSpace

end ProjectiveZonal
