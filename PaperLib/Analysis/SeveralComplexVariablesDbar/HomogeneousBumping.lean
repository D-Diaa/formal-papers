module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BivariatePolynomial
public import PaperLib.Analysis.SeveralComplexVariablesDbar.FiniteTypeDomain

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellCalculus
import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellPerturb
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Global Pseudoconvex Intermediate Support Bumping for Homogeneous PSH Models

Implements Part II of Noell's homogeneous plurisubharmonic bumping theorem: given a smooth
real-homogeneous plurisubharmonic function `P : ℂ^{m+1} → ℝ` of even degree `2 * k` (`1 ≤ k`)
without harmonic complex lines, combines the strictly PSH homogeneous perturbation `G` from
`Complex.exists_strictly_psh_homogeneous_perturbation` with an anisotropic radial perturbation
`bumpRad k z = √(‖z₀‖² + ‖z'‖^(4k))` to construct nested global pseudoconvex bumped domains
`Ω_half ⊆ Ω_star` with comparable boundary distances and support function
`Φ_A(z) = z₀ - A * ‖z'‖^(2k)` for all sufficiently large `A`.

## Main declarations

* `Complex.noell_homogeneousBumping_proof`: Complete proof under standard Lean axioms of both
  clauses of
  `Complex.noell_homogeneousBumping` for the normal model domain
  `{w | (w.ofLp 0).re + P (tail w) < 0}`.
-/

open Set Metric Filter Topology
open scoped BigOperators ContDiff NNReal ENNReal

namespace Complex

/-! ### Anisotropic Radius and Elementary Estimates -/

private noncomputable def proj0 (m : ℕ) : EuclideanSpace ℂ (Fin (m + 2)) →L[ℂ] ℂ :=
  EuclideanSpace.proj (𝕜 := ℂ) 0

private noncomputable def projTail (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 2)) →L[ℂ] EuclideanSpace ℂ (Fin (m + 1)) :=
  (ContinuousLinearMap.snd ℂ ℂ (EuclideanSpace ℂ (Fin (m + 1)))).comp
    (normalSplitCLE (m + 1)).toContinuousLinearMap

private noncomputable def bumpRadSq {m : ℕ} (k : ℕ) (z : EuclideanSpace ℂ (Fin (m + 2))) : ℝ :=
  ‖z.ofLp 0‖ ^ 2 + ‖euclideanTail z‖ ^ (4 * k)

private noncomputable def bumpRad {m : ℕ} (k : ℕ) (z : EuclideanSpace ℂ (Fin (m + 2))) : ℝ :=
  Real.sqrt (bumpRadSq k z)

private noncomputable def bumpDef {m : ℕ} (k : ℕ) (H : EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (δ : ℝ) (z : EuclideanSpace ℂ (Fin (m + 2))) : ℝ :=
  (z.ofLp 0).re + H (euclideanTail z) - δ * bumpRad k z

private def bumpDom {m : ℕ} (k : ℕ) (H : EuclideanSpace ℂ (Fin (m + 1)) → ℝ) (δ : ℝ) :
    Set (EuclideanSpace ℂ (Fin (m + 2))) :=
  {z | bumpDef k H δ z < 0}

private lemma proj0_apply {m : ℕ} (z : EuclideanSpace ℂ (Fin (m + 2))) :
    proj0 m z = z.ofLp 0 := rfl

private lemma projTail_apply {m : ℕ} (z : EuclideanSpace ℂ (Fin (m + 2))) :
    projTail m z = euclideanTail z := by
  simp [projTail]

private lemma norm_zero_le_norm {m : ℕ} (z : EuclideanSpace ℂ (Fin (m + 2))) :
    ‖z.ofLp 0‖ ≤ ‖z‖ := by
  have h := norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq z
  nlinarith [norm_nonneg z, norm_nonneg (z.ofLp 0), sq_nonneg ‖euclideanTail z‖]

private lemma norm_tail_le_norm {m : ℕ} (z : EuclideanSpace ℂ (Fin (m + 2))) :
    ‖euclideanTail z‖ ≤ ‖z‖ := by
  have h := norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq z
  nlinarith [norm_nonneg z, norm_nonneg (euclideanTail z), sq_nonneg ‖z.ofLp 0‖]

private lemma bumpRadSq_nonneg {m : ℕ} (k : ℕ) (z : EuclideanSpace ℂ (Fin (m + 2))) :
    0 ≤ bumpRadSq k z := by
  dsimp only [bumpRadSq]; positivity

private lemma bumpRad_nonneg {m : ℕ} (k : ℕ) (z : EuclideanSpace ℂ (Fin (m + 2))) :
    0 ≤ bumpRad k z := Real.sqrt_nonneg _

private lemma bumpRadSq_eq_zero_iff {m k : ℕ} (hk : 1 ≤ k)
    (z : EuclideanSpace ℂ (Fin (m + 2))) : bumpRadSq k z = 0 ↔ z = 0 := by
  constructor
  · intro h
    dsimp only [bumpRadSq] at h
    have h1 : ‖z.ofLp 0‖ ^ 2 = 0 := by
      nlinarith [pow_nonneg (norm_nonneg (euclideanTail z)) (4 * k)]
    have h2 : ‖euclideanTail z‖ ^ (4 * k) = 0 := by linarith
    have h1' : ‖z.ofLp 0‖ = 0 := pow_eq_zero_iff two_ne_zero |>.mp h1
    have h2' : ‖euclideanTail z‖ = 0 := pow_eq_zero_iff (by omega : 4 * k ≠ 0) |>.mp h2
    have hsq : ‖z‖ ^ 2 = 0 := by
      rw [norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq, h1', h2']; norm_num
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq)
  · rintro rfl
    dsimp only [bumpRadSq]
    simp [zero_pow (by omega : 4 * k ≠ 0)]

private lemma bumpRad_eq_zero_iff {m k : ℕ} (hk : 1 ≤ k)
    (z : EuclideanSpace ℂ (Fin (m + 2))) : bumpRad k z = 0 ↔ z = 0 := by
  rw [bumpRad, Real.sqrt_eq_zero (bumpRadSq_nonneg k z), bumpRadSq_eq_zero_iff hk]

private lemma bumpRad_pos {m k : ℕ} (hk : 1 ≤ k) {z : EuclideanSpace ℂ (Fin (m + 2))}
    (hz : z ≠ 0) : 0 < bumpRad k z :=
  lt_of_le_of_ne (bumpRad_nonneg k z) (Ne.symm fun h ↦ hz ((bumpRad_eq_zero_iff hk z).mp h))

private lemma bumpRadSq_pos {m k : ℕ} (hk : 1 ≤ k) {z : EuclideanSpace ℂ (Fin (m + 2))}
    (hz : z ≠ 0) : 0 < bumpRadSq k z :=
  lt_of_le_of_ne (bumpRadSq_nonneg k z) (Ne.symm fun h ↦ hz ((bumpRadSq_eq_zero_iff hk z).mp h))

private lemma norm_zero_le_bumpRad {m : ℕ} (k : ℕ) (z : EuclideanSpace ℂ (Fin (m + 2))) :
    ‖z.ofLp 0‖ ≤ bumpRad k z := by
  rw [bumpRad, ← Real.sqrt_sq (norm_nonneg (z.ofLp 0))]
  refine Real.sqrt_le_sqrt ?_
  dsimp only [bumpRadSq]
  linarith [pow_nonneg (norm_nonneg (euclideanTail z)) (4 * k)]

private lemma norm_tail_pow_le_bumpRad {m : ℕ} (k : ℕ) (z : EuclideanSpace ℂ (Fin (m + 2))) :
    ‖euclideanTail z‖ ^ (2 * k) ≤ bumpRad k z := by
  rw [bumpRad, ← Real.sqrt_sq (pow_nonneg (norm_nonneg (euclideanTail z)) (2 * k))]
  refine Real.sqrt_le_sqrt ?_
  dsimp only [bumpRadSq]
  rw [← pow_mul, show 2 * k * 2 = 4 * k by ring]
  linarith [sq_nonneg ‖z.ofLp 0‖]

private lemma bumpRad_le_add {m : ℕ} (k : ℕ) (z : EuclideanSpace ℂ (Fin (m + 2))) :
    bumpRad k z ≤ ‖z.ofLp 0‖ + ‖euclideanTail z‖ ^ (2 * k) := by
  rw [bumpRad, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  dsimp only [bumpRadSq]
  have hpow : ‖euclideanTail z‖ ^ (4 * k) = (‖euclideanTail z‖ ^ (2 * k)) ^ 2 := by
    rw [← pow_mul, show 2 * k * 2 = 4 * k by ring]
  rw [hpow]
  nlinarith [norm_nonneg (z.ofLp 0), pow_nonneg (norm_nonneg (euclideanTail z)) (2 * k)]

private lemma norm_tail_pow_4k_sub_2_le {m k : ℕ} (hk : 1 ≤ k)
    (z : EuclideanSpace ℂ (Fin (m + 2))) :
    ‖euclideanTail z‖ ^ (4 * k - 2) ≤ ‖euclideanTail z‖ ^ (2 * k - 2) * bumpRad k z := by
  have hexp : 4 * k - 2 = (2 * k - 2) + 2 * k := by omega
  rw [hexp, pow_add]
  exact mul_le_mul_of_nonneg_left (norm_tail_pow_le_bumpRad k z) (by positivity)

private lemma norm_tail_pow_4k_sub_1_le {m k : ℕ} (hk : 1 ≤ k)
    (z : EuclideanSpace ℂ (Fin (m + 2))) :
    ‖euclideanTail z‖ ^ (4 * k - 1) ≤ ‖euclideanTail z‖ ^ (2 * k - 1) * bumpRad k z := by
  have hexp : 4 * k - 1 = (2 * k - 1) + 2 * k := by omega
  rw [hexp, pow_add]
  exact mul_le_mul_of_nonneg_left (norm_tail_pow_le_bumpRad k z) (by positivity)

private lemma sqrt_sq_add_le_sqrt_add {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (c ^ 2 + d ^ 2) + |a - c| + |b - d| := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : Real.sqrt (c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  have hc_le : c ≤ Real.sqrt (c ^ 2 + d ^ 2) :=
    (Real.sqrt_sq hc).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg d]))
  have hd_le : d ≤ Real.sqrt (c ^ 2 + d ^ 2) :=
    (Real.sqrt_sq hd).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg c]))
  have ha_le : a ≤ c + |a - c| := by linarith [le_abs_self (a - c)]
  have hb_le : b ≤ d + |b - d| := by linarith [le_abs_self (b - d)]
  have ha2 : a ^ 2 ≤ (c + |a - c|) ^ 2 := by nlinarith [abs_nonneg (a - c)]
  have hb2 : b ^ 2 ≤ (d + |b - d|) ^ 2 := by nlinarith [abs_nonneg (b - d)]
  nlinarith [abs_nonneg (a - c), abs_nonneg (b - d)]

private lemma abs_sqrt_sq_add_sub_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    |Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (c ^ 2 + d ^ 2)| ≤ |a - c| + |b - d| := by
  rw [abs_le]
  constructor
  · have h := sqrt_sq_add_le_sqrt_add hc hd ha hb
    rw [abs_sub_comm c a, abs_sub_comm d b] at h
    linarith
  · linarith [sqrt_sq_add_le_sqrt_add ha hb hc hd]

private lemma abs_bumpRad_sub_le {m : ℕ} (k : ℕ) (z w : EuclideanSpace ℂ (Fin (m + 2))) :
    |bumpRad k z - bumpRad k w| ≤
      ‖z.ofLp 0 - w.ofLp 0‖ + |‖euclideanTail z‖ ^ (2 * k) - ‖euclideanTail w‖ ^ (2 * k)| := by
  have h1 : bumpRadSq k z = ‖z.ofLp 0‖ ^ 2 + (‖euclideanTail z‖ ^ (2 * k)) ^ 2 := by
    dsimp only [bumpRadSq]; rw [← pow_mul, show 2 * k * 2 = 4 * k by ring]
  have h2 : bumpRadSq k w = ‖w.ofLp 0‖ ^ 2 + (‖euclideanTail w‖ ^ (2 * k)) ^ 2 := by
    dsimp only [bumpRadSq]; rw [← pow_mul, show 2 * k * 2 = 4 * k by ring]
  rw [bumpRad, bumpRad, h1, h2]
  have hsq := abs_sqrt_sq_add_sub_le (norm_nonneg (z.ofLp 0))
    (pow_nonneg (norm_nonneg (euclideanTail z)) (2 * k))
    (norm_nonneg (w.ofLp 0)) (pow_nonneg (norm_nonneg (euclideanTail w)) (2 * k))
  linarith [abs_norm_sub_norm_le (z.ofLp 0) (w.ofLp 0)]

private lemma abs_pow_sub_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hb0 : 0 ≤ b) (hb2 : b ≤ 2)
    {N : ℕ} (hN : 1 ≤ N) :
    |a ^ N - b ^ N| ≤ (N : ℝ) * 2 ^ (N - 1) * |a - b| := by
  rw [← geom_sum₂_mul, abs_mul]
  have hsum : |∑ i ∈ Finset.range N, a ^ i * b ^ (N - 1 - i)| ≤ (N : ℝ) * 2 ^ (N - 1) := by
    calc |∑ i ∈ Finset.range N, a ^ i * b ^ (N - 1 - i)|
        ≤ ∑ i ∈ Finset.range N, |a ^ i * b ^ (N - 1 - i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range N, (2 : ℝ) ^ (N - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [abs_of_nonneg (by positivity)]
          calc a ^ i * b ^ (N - 1 - i)
              ≤ 2 ^ i * 2 ^ (N - 1 - i) :=
                mul_le_mul (pow_le_pow_left₀ ha0 ha2 i) (pow_le_pow_left₀ hb0 hb2 _)
                  (by positivity) (by positivity)
            _ = 2 ^ (i + (N - 1 - i)) := (pow_add 2 i (N - 1 - i)).symm
            _ = 2 ^ (N - 1) := by rw [show i + (N - 1 - i) = N - 1 by omega]
      _ = (N : ℝ) * 2 ^ (N - 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

/-! ### Vertical-Shift Monotonicity, Closure, and Frontier -/

private lemma continuous_bumpRad {m : ℕ} (k : ℕ) :
    Continuous (bumpRad (m := m) k) := by
  have hsq : Continuous (bumpRadSq (m := m) k) :=
    ((proj0 m).continuous.norm.pow 2).add ((projTail m).continuous.norm.pow (4 * k))
  exact hsq.sqrt

private lemma continuous_bumpDef {m : ℕ} (k : ℕ) {H : EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hH : Continuous H) (δ : ℝ) : Continuous (bumpDef k H δ) :=
  ((Complex.reCLM.continuous.comp (proj0 m).continuous).add
    (hH.comp (projTail m).continuous)).sub (continuous_const.mul (continuous_bumpRad k))

private lemma isOpen_bumpDom {m : ℕ} (k : ℕ) {H : EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hH : Continuous H) (δ : ℝ) : IsOpen (bumpDom k H δ) :=
  isOpen_Iio.preimage (continuous_bumpDef k hH δ)

private lemma bumpDef_vertical_shift {m : ℕ} (k : ℕ) (H : EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (w : EuclideanSpace ℂ (Fin (m + 2))) (t : ℝ) :
    let e₀ : EuclideanSpace ℂ (Fin (m + 2)) := EuclideanSpace.single 0 (1 : ℂ)
    bumpDef k H δ w + t - δ * |t| ≤ bumpDef k H δ (w + t • e₀) ∧
      bumpDef k H δ (w + t • e₀) ≤ bumpDef k H δ w + t + δ * |t| := by
  intro e₀
  have h0 : (w + t • e₀).ofLp 0 = w.ofLp 0 + (t : ℂ) := by
    simp [e₀, Complex.real_smul]
  have htail : euclideanTail (w + t • e₀) = euclideanTail w := by
    ext i
    simp [e₀, euclideanTail_apply]
  have hrad : |bumpRad k (w + t • e₀) - bumpRad k w| ≤ |t| := by
    have h := abs_bumpRad_sub_le k (w + t • e₀) w
    rw [h0, htail, sub_self, abs_zero, add_zero, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs] at h
    exact h
  have hre : ((w + t • e₀).ofLp 0).re = (w.ofLp 0).re + t := by
    rw [h0, Complex.add_re, Complex.ofReal_re]
  have hrad_lo : -|t| ≤ bumpRad k (w + t • e₀) - bumpRad k w := (abs_le.mp hrad).1
  have hrad_hi : bumpRad k (w + t • e₀) - bumpRad k w ≤ |t| := (abs_le.mp hrad).2
  have hdef : bumpDef k H δ (w + t • e₀) =
      bumpDef k H δ w + t - δ * (bumpRad k (w + t • e₀) - bumpRad k w) := by
    dsimp only [bumpDef]; rw [hre, htail]; ring
  rw [hdef]
  constructor <;> nlinarith

private lemma closure_and_frontier_bumpDom {m : ℕ} (k : ℕ)
    {H : EuclideanSpace ℂ (Fin (m + 1)) → ℝ} (hH : Continuous H) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ14 : δ ≤ 1 / 4) :
    closure (bumpDom k H δ) = {z | bumpDef k H δ z ≤ 0} ∧
      frontier (bumpDom k H δ) = {z | bumpDef k H δ z = 0} := by
  have hcont := continuous_bumpDef k hH δ
  have hopen := isOpen_bumpDom k hH δ
  have hcl : closure (bumpDom k H δ) = {z | bumpDef k H δ z ≤ 0} := by
    apply Subset.antisymm
    · exact closure_minimal (fun z hz ↦ le_of_lt (show bumpDef k H δ z < 0 from hz))
        (isClosed_le hcont continuous_const)
    · intro z hz
      let e₀ : EuclideanSpace ℂ (Fin (m + 2)) := EuclideanSpace.single 0 (1 : ℂ)
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := ε / 2
      have ht : 0 < t := half_pos hε
      refine ⟨z + (-t) • e₀, ?_, ?_⟩
      · have hsh := (bumpDef_vertical_shift k H hδ0 z (-t)).2
        rw [abs_neg, abs_of_pos ht] at hsh
        change bumpDef k H δ (z + (-t) • e₀) < 0
        nlinarith [show bumpDef k H δ z ≤ 0 from hz]
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_neg,
          Real.norm_of_nonneg ht.le]
        have he₀ : ‖e₀‖ = 1 := by simp [e₀]
        rw [he₀, mul_one]; dsimp only [t]; linarith
  have hfr : frontier (bumpDom k H δ) = {z | bumpDef k H δ z = 0} := by
    rw [frontier, hopen.interior_eq, hcl]
    ext z
    simp only [Set.mem_sdiff, mem_ofPred_eq, bumpDom, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
  exact ⟨hcl, hfr⟩

/-! ### Calculus, Levi Form, and Pseudoconvexity of `bumpDom` -/

private lemma sqrt_derivs {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 2 Real.sqrt s ∧ deriv Real.sqrt s = (2 * Real.sqrt s)⁻¹ ∧
      iteratedDeriv 2 Real.sqrt s ≤ 0 := by
  have hsq_eq : Real.sqrt = fun x : ℝ ↦ x ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
  have hc2 : ContDiffAt ℝ 2 Real.sqrt s := by
    rw [hsq_eq]; exact Real.contDiffAt_rpow_const_of_ne (p := (1 / 2 : ℝ)) hs.ne'
  have hd_all : ∀ u : ℝ, 0 < u → HasDerivAt Real.sqrt ((1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ)) u := by
    intro u hu
    rw [hsq_eq]
    have h1 := Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hu.ne')
    have hexp : (1 / 2 : ℝ) - 1 = -1 / 2 := by norm_num
    rwa [hexp] at h1
  have hd1 : deriv Real.sqrt s = (2 * Real.sqrt s)⁻¹ := by
    rw [(hd_all s hs).deriv, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hs.le,
      ← Real.sqrt_eq_rpow]
    ring
  have hd2 : iteratedDeriv 2 Real.sqrt s ≤ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv Real.sqrt =ᶠ[𝓝 s] fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      exact (hd_all u hu).deriv
    rw [hev.deriv_eq]
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ))
        ((1 / 2 : ℝ) * ((-1 / 2 : ℝ) * s ^ ((-1 / 2 : ℝ) - 1))) s :=
      (Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hs.ne')).const_mul (1 / 2 : ℝ)
    rw [h2.deriv]
    have hpow_nn : 0 ≤ s ^ ((-1 / 2 : ℝ) - 1) := Real.rpow_nonneg hs.le _
    nlinarith
  exact ⟨hc2, hd1, hd2⟩

private lemma neg_log_neg_derivs {t : ℝ} (ht : t < 0) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ -Real.log (-s)) t ∧
      deriv (fun s : ℝ ↦ -Real.log (-s)) t = (-t)⁻¹ ∧
      iteratedDeriv 2 (fun s : ℝ ↦ -Real.log (-s)) t = (-t)⁻¹ ^ 2 := by
  have hpos : 0 < -t := by linarith
  have hc2 : ContDiffAt ℝ 2 (fun s : ℝ ↦ -Real.log (-s)) t :=
    ((Real.contDiffAt_log.mpr hpos.ne').comp t contDiffAt_id.neg).neg
  have hd_all : ∀ s : ℝ, s < 0 → HasDerivAt (fun u : ℝ ↦ -Real.log (-u)) ((-s)⁻¹) s := by
    intro s hs
    have hne : -s ≠ 0 := by linarith
    have h1 : HasDerivAt (fun u : ℝ ↦ -Real.log (-u)) (-(-1 / -s)) s :=
      ((hasDerivAt_id s).neg.log hne).neg
    convert h1 using 1
    field_simp
  have hd1 : deriv (fun s : ℝ ↦ -Real.log (-s)) t = (-t)⁻¹ := (hd_all t ht).deriv
  have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ -Real.log (-s)) t = (-t)⁻¹ ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (fun u : ℝ ↦ -Real.log (-u)) =ᶠ[𝓝 t] fun s : ℝ ↦ (-s)⁻¹ := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact (hd_all s hs).deriv
    rw [hev.deriv_eq]
    have h2 : HasDerivAt (fun s : ℝ ↦ (-s)⁻¹) (-(-1 : ℝ) / (-t) ^ 2) t :=
      ((hasDerivAt_id t).neg).inv hpos.ne'
    rw [h2.deriv]
    field_simp
  exact ⟨hc2, hd1, hd2⟩

private lemma contDiff_norm_sq_complex : ContDiff ℝ ∞ (fun w : ℂ ↦ ‖w‖ ^ 2) := by
  have heq : (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2 := by
    ext w; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [heq]
  exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

private lemma contDiff_bumpRadSq {m : ℕ} (k : ℕ) : ContDiff ℝ ∞ (bumpRadSq (m := m) k) := by
  have h1 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin (m + 2)) ↦ ‖z.ofLp 0‖ ^ 2) :=
    contDiff_norm_sq_complex.comp ((proj0 m).restrictScalars ℝ).contDiff
  have h2 :
      ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin (m + 2)) ↦ ‖euclideanTail z‖ ^ (4 * k)) := by
    have hcomp : (fun z : EuclideanSpace ℂ (Fin (m + 2)) ↦ ‖euclideanTail z‖ ^ (4 * k)) =
        (fun t : ℝ ↦ t ^ (2 * k)) ∘ (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ 2) ∘
          projTail m := by
      ext z
      simp only [Function.comp_apply, projTail_apply, ← pow_mul, show 2 * (2 * k) = 4 * k by ring]
    rw [hcomp]
    exact (contDiff_id.pow (2 * k)).comp
      ((contDiff_norm_sq_euclidean (m + 1)).comp ((projTail m).restrictScalars ℝ).contDiff)
  exact h1.add h2

private lemma contDiffAt_bumpRad {m k : ℕ} (hk : 1 ≤ k) {z : EuclideanSpace ℂ (Fin (m + 2))}
    (hz : z ≠ 0) : ContDiffAt ℝ 2 (bumpRad k) z :=
  (sqrt_derivs (bumpRadSq_pos hk hz)).1.comp z
    ((contDiff_bumpRadSq k).of_le (by simp)).contDiffAt

private lemma re_leviForm_bumpRad_le {m k : ℕ} (hk : 1 ≤ k)
    {z : EuclideanSpace ℂ (Fin (m + 2))} (hz : z ≠ 0) (v : EuclideanSpace ℂ (Fin (m + 2))) :
    (TauCeti.leviForm (bumpRad k) z v v).re ≤
      (2 * bumpRad k z)⁻¹ * ‖v.ofLp 0‖ ^ 2 +
        2 * (k : ℝ) ^ 2 * ‖euclideanTail z‖ ^ (2 * k - 2) * ‖euclideanTail v‖ ^ 2 := by
  have hr2_pos : 0 < bumpRadSq k z := bumpRadSq_pos hk hz
  have hr_pos : 0 < bumpRad k z := bumpRad_pos hk hz
  obtain ⟨hsq_c2, hsq_d1, hsq_d2⟩ := sqrt_derivs hr2_pos
  have hr2_c2 : ContDiffAt ℝ 2 (bumpRadSq k) z :=
    ((contDiff_bumpRadSq k).of_le (by simp)).contDiffAt
  have hcomp : bumpRad (m := m) k = Real.sqrt ∘ bumpRadSq (m := m) k := rfl
  rw [hcomp, re_leviForm_scalar_comp_apply (φ := Real.sqrt) (f := bumpRadSq k) hsq_c2 hr2_c2 v,
    hsq_d1]
  have hneg_term : (1 / 4 : ℝ) * iteratedDeriv 2 Real.sqrt (bumpRadSq k z) *
      ((fderiv ℝ (bumpRadSq k) z v) ^ 2 + (fderiv ℝ (bumpRadSq k) z (Complex.I • v)) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hsq_d2)
      (by positivity)
  have hL_r2 : (TauCeti.leviForm (bumpRadSq k) z v v).re ≤
      ‖v.ofLp 0‖ ^ 2 + (2 * (k : ℝ)) ^ 2 * ‖euclideanTail z‖ ^ (4 * k - 2) *
        ‖euclideanTail v‖ ^ 2 := by
    let f₁ : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := fun w ↦ ‖w.ofLp 0‖ ^ 2
    let f₂ : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := fun w ↦ ‖euclideanTail w‖ ^ (4 * k)
    have hf₁_c2 : ContDiffAt ℝ 2 f₁ z :=
      ((contDiff_norm_sq_complex.comp ((proj0 m).restrictScalars ℝ).contDiff).of_le
        (by simp)).contDiffAt
    have hf₂_eq : f₂ = (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ (2 * (2 * k))) ∘
        projTail m := by
      ext w; simp only [f₂, Function.comp_apply, projTail_apply, show 2 * (2 * k) = 4 * k by ring]
    have hpow_c2 : ContDiff ℝ 2 (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ (2 * (2 * k))) := by
      have h1 : (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u‖ ^ (2 * (2 * k))) =
          (fun t : ℝ ↦ t ^ (2 * k)) ∘ (fun u ↦ ‖u‖ ^ 2) := by ext u; simp [← pow_mul]
      rw [h1]
      exact (contDiff_id.pow (2 * k)).comp ((contDiff_norm_sq_euclidean (m + 1)).of_le (by simp))
    have hf₂_c2 : ContDiffAt ℝ 2 f₂ z := by
      rw [hf₂_eq]
      exact hpow_c2.contDiffAt.comp z ((projTail m).restrictScalars ℝ).contDiff.contDiffAt
    have hr2_add : bumpRadSq k = f₁ + f₂ := rfl
    rw [hr2_add, TauCeti.leviForm_add hf₁_c2 hf₂_c2, LinearMap.add_apply, LinearMap.add_apply,
      Complex.add_re]
    have hL₁ : (TauCeti.leviForm f₁ z v v).re = ‖v.ofLp 0‖ ^ 2 := by
      have h1 : f₁ = (fun w : ℂ ↦ ‖w‖ ^ 2) ∘ proj0 m := rfl
      rw [h1, TauCeti.leviForm_comp_apply (g := proj0 m)
          (contDiff_norm_sq_complex.of_le (by simp)).contDiffAt (proj0 m).contDiff.contDiffAt,
        (proj0 m).fderiv, proj0_apply, proj0_apply, TauCeti.leviForm_norm_sq, innerₛₗ_apply_apply,
        inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    have hL₂ : (TauCeti.leviForm f₂ z v v).re ≤
        (2 * (k : ℝ)) ^ 2 * ‖euclideanTail z‖ ^ (4 * k - 2) * ‖euclideanTail v‖ ^ 2 := by
      rw [hf₂_eq, TauCeti.leviForm_comp_apply (g := projTail m) hpow_c2.contDiffAt
          (projTail m).contDiff.contDiffAt, (projTail m).fderiv, projTail_apply, projTail_apply]
      have hbd := (re_leviForm_norm_even_pow_bounds
        ((contDiff_norm_sq_euclidean (m + 1)).of_le (by simp)) (N := 2 * k) (by omega)
        (euclideanTail z) (euclideanTail v)).2
      simpa [show 2 * (2 * k) = 4 * k by ring] using hbd
    linarith
  have h1 : (2 * bumpRad k z)⁻¹ * (TauCeti.leviForm (bumpRadSq k) z v v).re ≤
      (2 * bumpRad k z)⁻¹ * (‖v.ofLp 0‖ ^ 2 +
        (2 * (k : ℝ)) ^ 2 * ‖euclideanTail z‖ ^ (4 * k - 2) * ‖euclideanTail v‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hL_r2 (by positivity)
  have htail_bd : (2 * bumpRad k z)⁻¹ *
      ((2 * (k : ℝ)) ^ 2 * ‖euclideanTail z‖ ^ (4 * k - 2) * ‖euclideanTail v‖ ^ 2) ≤
      2 * (k : ℝ) ^ 2 * ‖euclideanTail z‖ ^ (2 * k - 2) * ‖euclideanTail v‖ ^ 2 := by
    have hpow := norm_tail_pow_4k_sub_2_le hk z
    calc (2 * bumpRad k z)⁻¹ *
            ((2 * (k : ℝ)) ^ 2 * ‖euclideanTail z‖ ^ (4 * k - 2) * ‖euclideanTail v‖ ^ 2)
        ≤ (2 * bumpRad k z)⁻¹ *
            ((2 * (k : ℝ)) ^ 2 * (‖euclideanTail z‖ ^ (2 * k - 2) * bumpRad k z) *
              ‖euclideanTail v‖ ^ 2) := by gcongr
      _ = 2 * (k : ℝ) ^ 2 * ‖euclideanTail z‖ ^ (2 * k - 2) * ‖euclideanTail v‖ ^ 2 := by
          field_simp [hr_pos.ne']
  have hr_eq : Real.sqrt (bumpRadSq k z) = bumpRad k z := rfl
  rw [hr_eq, ← hcomp]
  rw [mul_add] at h1
  linarith

private lemma norm_zero_sq_le_grad_bumpDef {m k : ℕ} (hk : 1 ≤ k)
    {H : EuclideanSpace ℂ (Fin (m + 1)) → ℝ} {D_H : ℝ} (hDH_nn : 0 ≤ D_H)
    (hH_c2 : ContDiff ℝ 2 H)
    (hDH : ∀ z', ‖fderiv ℝ H z'‖ ≤ D_H * ‖z'‖ ^ (2 * k - 1))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ14 : δ ≤ 1 / 4)
    {z : EuclideanSpace ℂ (Fin (m + 2))} (hz : z ≠ 0) (v : EuclideanSpace ℂ (Fin (m + 2))) :
    (2 * bumpRad k z)⁻¹ * ‖v.ofLp 0‖ ^ 2 ≤
      3 * (bumpRad k z)⁻¹ *
          ((fderiv ℝ (bumpDef k H δ) z v) ^ 2 +
            (fderiv ℝ (bumpDef k H δ) z (Complex.I • v)) ^ 2) +
        6 * (D_H + 2 * (k : ℝ)) ^ 2 * ‖euclideanTail z‖ ^ (2 * k - 2) * ‖euclideanTail v‖ ^ 2 := by
  have hr_pos : 0 < bumpRad k z := bumpRad_pos hk hz
  have hr2_pos : 0 < bumpRadSq k z := bumpRadSq_pos hk hz
  have hfd_r2 : ∀ w : EuclideanSpace ℂ (Fin (m + 2)),
      fderiv ℝ (bumpRadSq k) z w =
        2 * (inner ℂ (z.ofLp 0) (w.ofLp 0)).re +
          4 * (k : ℝ) * ‖euclideanTail z‖ ^ (4 * k - 2) *
            (inner ℂ (euclideanTail z) (euclideanTail w)).re := fun w ↦ by
    have h1_raw :=
      (hasFDerivAt_norm_sq_complex (z.ofLp 0)).comp z ((proj0 m).restrictScalars ℝ).hasFDerivAt
    have h2_raw := (hasFDerivAt_norm_even_pow_complex (N := 2 * k) (by omega)
      (euclideanTail z)).comp z ((projTail m).restrictScalars ℝ).hasFDerivAt
    have hsum : HasFDerivAt (bumpRadSq k) _ z :=
      (h1_raw.add h2_raw).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
        simp only [bumpRadSq, Pi.add_apply, Function.comp_apply,
          ContinuousLinearMap.coe_restrictScalars', proj0_apply, show 2 * (2 * k) = 4 * k by ring])
    rw [hsum.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.coe_restrictScalars', proj0_apply, projTail_apply, Complex.reCLM_apply,
      innerSL_apply_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
      show 2 * (2 * k) = 4 * k by ring]
    ring
  have hfd_r : ∀ w : EuclideanSpace ℂ (Fin (m + 2)),
      fderiv ℝ (bumpRad k) z w = (2 * bumpRad k z)⁻¹ * fderiv ℝ (bumpRadSq k) z w := fun w ↦ by
    obtain ⟨hsq_c2, hsq_d1, _⟩ := sqrt_derivs hr2_pos
    have hd_sq : HasDerivAt Real.sqrt ((2 * bumpRad k z)⁻¹) (bumpRadSq k z) := by
      dsimp only [bumpRad]; rw [← hsq_d1]
      exact (hsq_c2.differentiableAt (by simp)).hasDerivAt
    have hd_r2 : HasFDerivAt (bumpRadSq k) (fderiv ℝ (bumpRadSq k) z) z :=
      ((contDiff_bumpRadSq k).differentiable (by simp) z).hasFDerivAt
    have hcomp_r : bumpRad (m := m) k = Real.sqrt ∘ bumpRadSq (m := m) k := rfl
    rw [hcomp_r, (hd_sq.comp_hasFDerivAt z hd_r2).fderiv]
    simp only [smul_apply, smul_eq_mul]
    rfl
  have hfd_def : ∀ w : EuclideanSpace ℂ (Fin (m + 2)),
      fderiv ℝ (bumpDef k H δ) z w =
        (w.ofLp 0).re + fderiv ℝ H (euclideanTail z) (euclideanTail w) -
          δ * fderiv ℝ (bumpRad k) z w := fun w ↦ by
    have h1 : HasFDerivAt (fun u : EuclideanSpace ℂ (Fin (m + 2)) ↦ (u.ofLp 0).re)
        (Complex.reCLM.comp ((proj0 m).restrictScalars ℝ)) z :=
      (Complex.reCLM.comp ((proj0 m).restrictScalars ℝ)).hasFDerivAt
    have h2 : HasFDerivAt (fun u : EuclideanSpace ℂ (Fin (m + 2)) ↦ H (euclideanTail u))
        ((fderiv ℝ H (euclideanTail z)).comp ((projTail m).restrictScalars ℝ)) z :=
      (hH_c2.differentiable (by simp) (euclideanTail z)).hasFDerivAt.comp z
        ((projTail m).restrictScalars ℝ).hasFDerivAt
    have h3 : HasFDerivAt (fun u : EuclideanSpace ℂ (Fin (m + 2)) ↦ δ * bumpRad k u)
        (δ • fderiv ℝ (bumpRad k) z) z :=
      ((contDiffAt_bumpRad hk hz).differentiableAt (by simp)).hasFDerivAt.const_mul δ
    have hdef_eq : bumpDef k H δ =
        ((fun u ↦ (u.ofLp 0).re) + fun u ↦ H (euclideanTail u)) - fun u ↦ δ * bumpRad k u := rfl
    rw [hdef_eq, ((h1.add h2).sub h3).fderiv]
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.coe_restrictScalars', proj0_apply, projTail_apply, Complex.reCLM_apply,
      smul_eq_mul]
  let a : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := fun w ↦
    (bumpRad k z)⁻¹ * (inner ℂ (z.ofLp 0) (w.ofLp 0)).re
  let b : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := fun w ↦
    (2 * bumpRad k z)⁻¹ * (4 * (k : ℝ) * ‖euclideanTail z‖ ^ (4 * k - 2) *
      (inner ℂ (euclideanTail z) (euclideanTail w)).re)
  have hsplit : ∀ w, fderiv ℝ (bumpDef k H δ) z w =
      ((w.ofLp 0).re - δ * a w) + (fderiv ℝ H (euclideanTail z) (euclideanTail w) - δ * b w) := by
    intro w
    rw [hfd_def w, hfd_r w, hfd_r2 w]
    dsimp only [a, b]
    field_simp [hr_pos.ne']
    ring
  have ha_bd : ∀ w, |a w| ≤ ‖w.ofLp 0‖ := fun w ↦ by
    dsimp only [a]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
    calc (bumpRad k z)⁻¹ * |(inner ℂ (z.ofLp 0) (w.ofLp 0)).re|
        ≤ (bumpRad k z)⁻¹ * ‖inner ℂ (z.ofLp 0) (w.ofLp 0)‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
      _ ≤ (bumpRad k z)⁻¹ * (‖z.ofLp 0‖ * ‖w.ofLp 0‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) _ _) (by positivity)
      _ ≤ (bumpRad k z)⁻¹ * (bumpRad k z * ‖w.ofLp 0‖) := by
          gcongr; exact norm_zero_le_bumpRad k z
      _ = ‖w.ofLp 0‖ := by field_simp [hr_pos.ne']
  have hb_bd : ∀ w, |b w| ≤ 2 * (k : ℝ) * ‖euclideanTail z‖ ^ (2 * k - 1) * ‖euclideanTail w‖ :=
    fun w ↦ by
      dsimp only [b]
      rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * bumpRad k z)⁻¹), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 4 * (k : ℝ) * ‖euclideanTail z‖ ^ (4 * k - 2))]
      calc (2 * bumpRad k z)⁻¹ *
              (4 * (k : ℝ) * ‖euclideanTail z‖ ^ (4 * k - 2) *
                |(inner ℂ (euclideanTail z) (euclideanTail w)).re|)
          ≤ (2 * bumpRad k z)⁻¹ *
              (4 * (k : ℝ) * ‖euclideanTail z‖ ^ (4 * k - 2) *
                (‖euclideanTail z‖ * ‖euclideanTail w‖)) := by
            gcongr
            exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
        _ = (2 * bumpRad k z)⁻¹ *
              (4 * (k : ℝ) * ‖euclideanTail z‖ ^ (4 * k - 1) * ‖euclideanTail w‖) := by
            have hpow : ‖euclideanTail z‖ ^ (4 * k - 2) * ‖euclideanTail z‖ =
                ‖euclideanTail z‖ ^ (4 * k - 1) := by
              rw [← pow_succ, show 4 * k - 2 + 1 = 4 * k - 1 by omega]
            rw [← mul_assoc (4 * (k : ℝ) * ‖euclideanTail z‖ ^ (4 * k - 2)),
              mul_assoc (4 * (k : ℝ)), hpow]
        _ ≤ (2 * bumpRad k z)⁻¹ *
              (4 * (k : ℝ) * (‖euclideanTail z‖ ^ (2 * k - 1) * bumpRad k z) *
                ‖euclideanTail w‖) := by
            gcongr; exact norm_tail_pow_4k_sub_1_le hk z
        _ = 2 * (k : ℝ) * ‖euclideanTail z‖ ^ (2 * k - 1) * ‖euclideanTail w‖ := by
            field_simp [hr_pos.ne']; ring
  have hu2_bd : ∀ w,
      |fderiv ℝ H (euclideanTail z) (euclideanTail w) - δ * b w| ≤
        (D_H + 2 * (k : ℝ)) * ‖euclideanTail z‖ ^ (2 * k - 1) * ‖euclideanTail w‖ := fun w ↦ by
    have hH1 : |fderiv ℝ H (euclideanTail z) (euclideanTail w)| ≤
        D_H * ‖euclideanTail z‖ ^ (2 * k - 1) * ‖euclideanTail w‖ := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ H (euclideanTail z)).le_opNorm (euclideanTail w)).trans
        (mul_le_mul_of_nonneg_right (hDH (euclideanTail z)) (norm_nonneg _))
    have hδb : |δ * b w| ≤ 2 * (k : ℝ) * ‖euclideanTail z‖ ^ (2 * k - 1) * ‖euclideanTail w‖ := by
      rw [abs_mul, abs_of_nonneg hδ0]
      calc δ * |b w| ≤ 1 * (2 * (k : ℝ) * ‖euclideanTail z‖ ^ (2 * k - 1) * ‖euclideanTail w‖) :=
            mul_le_mul (by linarith) (hb_bd w) (abs_nonneg _) zero_le_one
        _ = 2 * (k : ℝ) * ‖euclideanTail z‖ ^ (2 * k - 1) * ‖euclideanTail w‖ := one_mul _
    calc |fderiv ℝ H (euclideanTail z) (euclideanTail w) - δ * b w|
        ≤ |fderiv ℝ H (euclideanTail z) (euclideanTail w)| + |δ * b w| := abs_sub _ _
      _ ≤ (D_H + 2 * (k : ℝ)) * ‖euclideanTail z‖ ^ (2 * k - 1) * ‖euclideanTail w‖ := by linarith
  have hIv0_re : ((Complex.I • v).ofLp 0).re = -(v.ofLp 0).im := by simp
  have hIv0_norm : ‖(Complex.I • v).ofLp 0‖ = ‖v.ofLp 0‖ := by simp
  have hIvt_norm : ‖euclideanTail (Complex.I • v)‖ = ‖euclideanTail v‖ := by
    have h : euclideanTail (Complex.I • v) = Complex.I • euclideanTail v := by
      ext i; simp [euclideanTail_apply]
    rw [h, norm_smul, Complex.norm_I, one_mul]
  have hp_sq : (δ * a v) ^ 2 ≤ (1 / 16 : ℝ) * ‖v.ofLp 0‖ ^ 2 := by
    have h1 : |δ * a v| ≤ (1 / 4 : ℝ) * ‖v.ofLp 0‖ := by
      rw [abs_mul, abs_of_nonneg hδ0]
      exact mul_le_mul hδ14 (ha_bd v) (abs_nonneg _) (by norm_num)
    have h2 : |δ * a v| ^ 2 ≤ ((1 / 4 : ℝ) * ‖v.ofLp 0‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2; linarith
  have hq_sq : (δ * a (Complex.I • v)) ^ 2 ≤ (1 / 16 : ℝ) * ‖v.ofLp 0‖ ^ 2 := by
    have h1 : |δ * a (Complex.I • v)| ≤ (1 / 4 : ℝ) * ‖v.ofLp 0‖ := by
      rw [abs_mul, abs_of_nonneg hδ0, ← hIv0_norm]
      exact mul_le_mul hδ14 (ha_bd (Complex.I • v)) (abs_nonneg _) (by norm_num)
    have h2 : |δ * a (Complex.I • v)| ^ 2 ≤ ((1 / 4 : ℝ) * ‖v.ofLp 0‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2; linarith
  have hxy_sq : (v.ofLp 0).re ^ 2 + (-(v.ofLp 0).im) ^ 2 = ‖v.ofLp 0‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hu1_lb : ‖v.ofLp 0‖ ^ 2 ≤
      3 * (((v.ofLp 0).re - δ * a v) ^ 2 +
        (((Complex.I • v).ofLp 0).re - δ * a (Complex.I • v)) ^ 2) := by
    rw [hIv0_re]
    nlinarith [sq_nonneg ((v.ofLp 0).re - 2 * (δ * a v)),
      sq_nonneg (-(v.ofLp 0).im - 2 * (δ * a (Complex.I • v)))]
  have hu2_v_sq : (fderiv ℝ H (euclideanTail z) (euclideanTail v) - δ * b v) ^ 2 ≤
      (D_H + 2 * (k : ℝ)) ^ 2 * ‖euclideanTail z‖ ^ (4 * k - 2) * ‖euclideanTail v‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hu2_bd v) 2
    rw [sq_abs, mul_pow, mul_pow, ← pow_mul, show (2 * k - 1) * 2 = 4 * k - 2 by omega] at h1
    exact h1
  have hu2_Iv_sq : (fderiv ℝ H (euclideanTail z) (euclideanTail (Complex.I • v)) -
        δ * b (Complex.I • v)) ^ 2 ≤
      (D_H + 2 * (k : ℝ)) ^ 2 * ‖euclideanTail z‖ ^ (4 * k - 2) * ‖euclideanTail v‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hu2_bd (Complex.I • v)) 2
    rw [sq_abs, hIvt_norm, mul_pow, mul_pow, ← pow_mul,
      show (2 * k - 1) * 2 = 4 * k - 2 by omega] at h1
    exact h1
  have hv0_bd : ‖v.ofLp 0‖ ^ 2 ≤
      6 * ((fderiv ℝ (bumpDef k H δ) z v) ^ 2 +
            (fderiv ℝ (bumpDef k H δ) z (Complex.I • v)) ^ 2) +
        12 * (D_H + 2 * (k : ℝ)) ^ 2 * ‖euclideanTail z‖ ^ (4 * k - 2) * ‖euclideanTail v‖ ^ 2 := by
    have h1v : ((v.ofLp 0).re - δ * a v) ^ 2 ≤
        2 * (fderiv ℝ (bumpDef k H δ) z v) ^ 2 +
          2 * (fderiv ℝ H (euclideanTail z) (euclideanTail v) - δ * b v) ^ 2 := by
      rw [hsplit v]
      nlinarith [sq_nonneg (((v.ofLp 0).re - δ * a v) +
        2 * (fderiv ℝ H (euclideanTail z) (euclideanTail v) - δ * b v))]
    have h1Iv : (((Complex.I • v).ofLp 0).re - δ * a (Complex.I • v)) ^ 2 ≤
        2 * (fderiv ℝ (bumpDef k H δ) z (Complex.I • v)) ^ 2 +
          2 * (fderiv ℝ H (euclideanTail z) (euclideanTail (Complex.I • v)) -
            δ * b (Complex.I • v)) ^ 2 := by
      rw [hsplit (Complex.I • v)]
      nlinarith [sq_nonneg ((((Complex.I • v).ofLp 0).re - δ * a (Complex.I • v)) +
        2 * (fderiv ℝ H (euclideanTail z) (euclideanTail (Complex.I • v)) -
          δ * b (Complex.I • v)))]
    linarith [hu1_lb, hu2_v_sq, hu2_Iv_sq]
  calc (2 * bumpRad k z)⁻¹ * ‖v.ofLp 0‖ ^ 2
      ≤ (2 * bumpRad k z)⁻¹ *
          (6 * ((fderiv ℝ (bumpDef k H δ) z v) ^ 2 +
                (fderiv ℝ (bumpDef k H δ) z (Complex.I • v)) ^ 2) +
            12 * (D_H + 2 * (k : ℝ)) ^ 2 * ‖euclideanTail z‖ ^ (4 * k - 2) *
              ‖euclideanTail v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hv0_bd (by positivity)
    _ ≤ (2 * bumpRad k z)⁻¹ *
          (6 * ((fderiv ℝ (bumpDef k H δ) z v) ^ 2 +
                (fderiv ℝ (bumpDef k H δ) z (Complex.I • v)) ^ 2) +
            12 * (D_H + 2 * (k : ℝ)) ^ 2 * (‖euclideanTail z‖ ^ (2 * k - 2) * bumpRad k z) *
              ‖euclideanTail v‖ ^ 2) := by
        gcongr; exact norm_tail_pow_4k_sub_2_le hk z
    _ = 3 * (bumpRad k z)⁻¹ *
            ((fderiv ℝ (bumpDef k H δ) z v) ^ 2 +
              (fderiv ℝ (bumpDef k H δ) z (Complex.I • v)) ^ 2) +
          6 * (D_H + 2 * (k : ℝ)) ^ 2 * ‖euclideanTail z‖ ^ (2 * k - 2) *
            ‖euclideanTail v‖ ^ 2 := by
        field_simp [hr_pos.ne']; ring

private theorem isPseudoconvex_bumpDom {m k : ℕ} (hk : 1 ≤ k)
    {H : EuclideanSpace ℂ (Fin (m + 1)) → ℝ} {c_H M_H D_H δ : ℝ}
    (hMH_nn : 0 ≤ M_H) (hDH_nn : 0 ≤ D_H)
    (hH_c2 : ContDiff ℝ 2 H) (hH0 : H 0 = 0)
    (hMH : ∀ z', |H z'| ≤ M_H * ‖z'‖ ^ (2 * k))
    (hDH : ∀ z', ‖fderiv ℝ H z'‖ ≤ D_H * ‖z'‖ ^ (2 * k - 1))
    (hH_levi : ∀ z' v', c_H * ‖z'‖ ^ (2 * k - 2) * ‖v'‖ ^ 2 ≤ (TauCeti.leviForm H z' v' v').re)
    (hδ0 : 0 < δ) (hδ14 : δ ≤ 1 / 4)
    (hδ_grad : δ ≤ 1 / (12 * (M_H + 2)))
    (hδ_levi : δ ≤ c_H / (2 * (k : ℝ) ^ 2 + 6 * (D_H + 2 * (k : ℝ)) ^ 2 + 1)) :
    IsPseudoconvex (bumpDom k H δ) := by
  let Ω := bumpDom k H δ
  let ρ := bumpDef k H δ
  let ψ : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := fun z ↦ -Real.log (-ρ z) + ‖z‖ ^ 2
  have hopen : IsOpen Ω := isOpen_bumpDom k hH_c2.continuous δ
  have hρ0 : ρ 0 = 0 := by
    dsimp only [ρ, bumpDef]
    have ht0 : euclideanTail (0 : EuclideanSpace ℂ (Fin (m + 2))) = 0 := by ext i; simp
    rw [ht0, hH0, (bumpRad_eq_zero_iff hk 0).mpr rfl]
    simp
  have hmem_ne : ∀ z ∈ Ω, z ≠ 0 := fun z hz h0 ↦ by
    subst h0
    have hlt : ρ 0 < 0 := hz
    rw [hρ0] at hlt
    exact lt_irrefl _ hlt
  have hρ_c2 : ContDiffOn ℝ 2 ρ Ω := fun z hz ↦ by
    have h1 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℂ (Fin (m + 2)) ↦ (w.ofLp 0).re) z :=
      (Complex.reCLM.comp ((proj0 m).restrictScalars ℝ)).contDiff.contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℂ (Fin (m + 2)) ↦ H (euclideanTail w)) z :=
      hH_c2.contDiffAt.comp z ((projTail m).restrictScalars ℝ).contDiff.contDiffAt
    have h3 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℂ (Fin (m + 2)) ↦ δ * bumpRad k w) z :=
      contDiffAt_const.mul (contDiffAt_bumpRad hk (hmem_ne z hz))
    exact ((h1.add h2).sub h3).contDiffWithinAt
  have hψ_c2 : ContDiffOn ℝ 2 ψ Ω := fun z hz ↦ by
    have hneg_log : ContDiffAt ℝ 2 (fun w ↦ -Real.log (-ρ w)) z :=
      (neg_log_neg_derivs hz).1.comp z (hρ_c2.contDiffAt (hopen.mem_nhds hz))
    have hnorm : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℂ (Fin (m + 2)) ↦ ‖w‖ ^ 2) z :=
      ((contDiff_norm_sq_euclidean (m + 2)).of_le (by simp)).contDiffAt
    exact (hneg_log.add hnorm).contDiffWithinAt
  have hneg_ρ_le : ∀ z ∈ Ω, -ρ z ≤ (M_H + 2) * bumpRad k z := fun z _ ↦ by
    have hre : -(z.ofLp 0).re ≤ bumpRad k z :=
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_zero_le_bumpRad k z))
    have hHbd : -H (euclideanTail z) ≤ M_H * bumpRad k z :=
      (neg_le_abs _).trans ((hMH (euclideanTail z)).trans
        (mul_le_mul_of_nonneg_left (norm_tail_pow_le_bumpRad k z) hMH_nn))
    dsimp only [ρ, bumpDef]
    nlinarith [bumpRad_nonneg k z]
  have hψ_psh : IsPlurisubharmonicOn (fun z ↦ (ψ z : EReal)) Ω := by
    rw [isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hopen hψ_c2]
    intro z hz v
    have hz_ne : z ≠ 0 := hmem_ne z hz
    have hneg_pos : 0 < -ρ z := by linarith [show ρ z < 0 from hz]
    have hr_pos : 0 < bumpRad k z := bumpRad_pos hk hz_ne
    have hρ_at : ContDiffAt ℝ 2 ρ z := hρ_c2.contDiffAt (hopen.mem_nhds hz)
    have hlog_at : ContDiffAt ℝ 2 (fun w ↦ -Real.log (-ρ w)) z :=
      (neg_log_neg_derivs hz).1.comp z hρ_at
    have hnorm_at : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℂ (Fin (m + 2)) ↦ ‖w‖ ^ 2) z :=
      ((contDiff_norm_sq_euclidean (m + 2)).of_le (by simp)).contDiffAt
    have hψ_add : ψ = (fun w ↦ -Real.log (-ρ w)) + (fun w ↦ ‖w‖ ^ 2) := rfl
    rw [hψ_add, TauCeti.leviForm_add hlog_at hnorm_at, LinearMap.add_apply, LinearMap.add_apply,
      Complex.add_re]
    have hLnorm :
        0 ≤ (TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin (m + 2)) ↦ ‖w‖ ^ 2) z v v).re := by
      have hLsq : (TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin (m + 2)) ↦ ‖w‖ ^ 2) z v v).re =
          ‖v‖ ^ 2 := by
        rw [TauCeti.leviForm_norm_sq, innerₛₗ_apply_apply, inner_self_eq_norm_sq_to_K]
        simp [← Complex.ofReal_pow]
      rw [hLsq]; positivity
    obtain ⟨hφ_c2, hφ_d1, hφ_d2⟩ := neg_log_neg_derivs hz
    have hcomp_log : (fun w ↦ -Real.log (-ρ w)) = (fun s : ℝ ↦ -Real.log (-s)) ∘ ρ := rfl
    rw [hcomp_log, re_leviForm_scalar_comp_apply (φ := fun s : ℝ ↦ -Real.log (-s)) (f := ρ)
      hφ_c2 hρ_at v, hφ_d1, hφ_d2]
    have hLρ : (TauCeti.leviForm ρ z v v).re =
        (TauCeti.leviForm H (euclideanTail z) (euclideanTail v) (euclideanTail v)).re -
          δ * (TauCeti.leviForm (bumpRad k) z v v).re := by
      let f₁ : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := fun w ↦ (proj0 m w).re
      let f₂ : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := H ∘ projTail m
      have hf₁_c2 : ContDiffAt ℝ 2 f₁ z :=
        (Complex.reCLM.comp ((proj0 m).restrictScalars ℝ)).contDiff.contDiffAt
      have hf₂_c2 : ContDiffAt ℝ 2 f₂ z :=
        hH_c2.contDiffAt.comp z ((projTail m).restrictScalars ℝ).contDiff.contDiffAt
      have hf₁₂_c2 : ContDiffAt ℝ 2 (f₁ + f₂) z := hf₁_c2.add hf₂_c2
      have hsc_r : ContDiffAt ℝ 2 ((-δ) • bumpRad k) z :=
        (contDiffAt_bumpRad hk hz_ne).const_smul (-δ)
      have hρ_eq : ρ = (f₁ + f₂) + (-δ) • bumpRad k := by
        ext w; simp only [ρ, bumpDef, f₁, f₂, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
          proj0_apply, projTail_apply, smul_eq_mul]; ring
      rw [hρ_eq, TauCeti.leviForm_add hf₁₂_c2 hsc_r,
        TauCeti.leviForm_add hf₁_c2 hf₂_c2, TauCeti.leviForm_smul,
        TauCeti.leviForm_re_eq_zero (proj0 m).contDiff.contDiffAt]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, zero_add,
        Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
      rw [TauCeti.leviForm_comp_apply (g := projTail m) hH_c2.contDiffAt
        (projTail m).contDiff.contDiffAt, (projTail m).fderiv, projTail_apply, projTail_apply]
      ring
    have hLr_ub := re_leviForm_bumpRad_le hk hz_ne v
    have hv0_ub := norm_zero_sq_le_grad_bumpDef hk hDH_nn hH_c2 hDH hδ0.le hδ14 hz_ne v
    have hLH_lb := hH_levi (euclideanTail z) (euclideanTail v)
    have hLρ_lb :
        (c_H - δ * (2 * (k : ℝ) ^ 2 + 6 * (D_H + 2 * (k : ℝ)) ^ 2)) *
            ‖euclideanTail z‖ ^ (2 * k - 2) * ‖euclideanTail v‖ ^ 2 -
          3 * δ * (bumpRad k z)⁻¹ *
            ((fderiv ℝ ρ z v) ^ 2 + (fderiv ℝ ρ z (Complex.I • v)) ^ 2) ≤
        (TauCeti.leviForm ρ z v v).re := by
      rw [hLρ]
      have hcomb : (TauCeti.leviForm (bumpRad k) z v v).re ≤
          3 * (bumpRad k z)⁻¹ *
              ((fderiv ℝ ρ z v) ^ 2 + (fderiv ℝ ρ z (Complex.I • v)) ^ 2) +
            (2 * (k : ℝ) ^ 2 + 6 * (D_H + 2 * (k : ℝ)) ^ 2) *
              ‖euclideanTail z‖ ^ (2 * k - 2) * ‖euclideanTail v‖ ^ 2 := by
        dsimp only [ρ]; linarith
      nlinarith
    have hinv_r : (bumpRad k z)⁻¹ ≤ (M_H + 2) * (-ρ z)⁻¹ := by
      have hle := hneg_ρ_le z hz
      have hmul : (-ρ z) * (bumpRad k z)⁻¹ ≤ (M_H + 2) := by
        rw [mul_inv_le_iff₀ hr_pos]; exact hle
      have h2 := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hneg_pos.le)
      have hρ_ne : ρ z ≠ 0 := by linarith
      calc (bumpRad k z)⁻¹ = (-ρ z) * (bumpRad k z)⁻¹ * (-ρ z)⁻¹ := by
            field_simp [hρ_ne, hr_pos.ne']
        _ ≤ (M_H + 2) * (-ρ z)⁻¹ := h2
    have hc_coeff : 0 ≤ c_H - δ * (2 * (k : ℝ) ^ 2 + 6 * (D_H + 2 * (k : ℝ)) ^ 2) := by
      have hden : (0 : ℝ) < 2 * (k : ℝ) ^ 2 + 6 * (D_H + 2 * (k : ℝ)) ^ 2 + 1 := by positivity
      have h1 : δ * (2 * (k : ℝ) ^ 2 + 6 * (D_H + 2 * (k : ℝ)) ^ 2 + 1) ≤ c_H :=
        (le_div_iff₀ hden).mp hδ_levi
      nlinarith
    have hgrad_coeff : 3 * δ * (M_H + 2) ≤ 1 / 4 := by
      have h1 : δ * (12 * (M_H + 2)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hδ_grad
      linarith
    let S : ℝ := (fderiv ℝ ρ z v) ^ 2 + (fderiv ℝ ρ z (Complex.I • v)) ^ 2
    have hS_nn : 0 ≤ S := by positivity
    have hT1 : 0 ≤ (-ρ z)⁻¹ *
        ((c_H - δ * (2 * (k : ℝ) ^ 2 + 6 * (D_H + 2 * (k : ℝ)) ^ 2)) *
          ‖euclideanTail z‖ ^ (2 * k - 2) * ‖euclideanTail v‖ ^ 2) := by positivity
    have hT2 : 3 * δ * (bumpRad k z)⁻¹ * (-ρ z)⁻¹ * S ≤ (1 / 4 : ℝ) * (-ρ z)⁻¹ ^ 2 * S := by
      have h1 : 3 * δ * (bumpRad k z)⁻¹ ≤ (1 / 4 : ℝ) * (-ρ z)⁻¹ := by
        calc 3 * δ * (bumpRad k z)⁻¹
            ≤ 3 * δ * ((M_H + 2) * (-ρ z)⁻¹) := by gcongr
          _ = (3 * δ * (M_H + 2)) * (-ρ z)⁻¹ := by ring
          _ ≤ (1 / 4 : ℝ) * (-ρ z)⁻¹ := by gcongr
      calc 3 * δ * (bumpRad k z)⁻¹ * (-ρ z)⁻¹ * S
          ≤ ((1 / 4 : ℝ) * (-ρ z)⁻¹) * (-ρ z)⁻¹ * S := by gcongr
        _ = (1 / 4 : ℝ) * (-ρ z)⁻¹ ^ 2 * S := by ring
    have hmul_L := mul_le_mul_of_nonneg_left hLρ_lb (inv_nonneg.mpr hneg_pos.le)
    rw [mul_sub] at hmul_L
    have hrearr : (-ρ z)⁻¹ * (3 * δ * (bumpRad k z)⁻¹ * S) =
        3 * δ * (bumpRad k z)⁻¹ * (-ρ z)⁻¹ * S := by ring
    change 0 ≤ ((-ρ z)⁻¹ * (TauCeti.leviForm ρ z v v).re + (1 / 4 : ℝ) * (-ρ z)⁻¹ ^ 2 * S) +
      (TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin (m + 2)) ↦ ‖w‖ ^ 2) z v v).re
    change (-ρ z)⁻¹ * ((c_H - δ * (2 * (k : ℝ) ^ 2 + 6 * (D_H + 2 * (k : ℝ)) ^ 2)) *
        ‖euclideanTail z‖ ^ (2 * k - 2) * ‖euclideanTail v‖ ^ 2) -
        (-ρ z)⁻¹ * (3 * δ * (bumpRad k z)⁻¹ * S) ≤
      (-ρ z)⁻¹ * (TauCeti.leviForm ρ z v v).re at hmul_L
    rw [hrearr] at hmul_L
    linarith [hLnorm, hT1, hT2, hmul_L]
  refine ⟨hopen, ψ, hψ_c2.continuousOn, hψ_psh, fun c ↦ ?_⟩
  let K := {z ∈ Ω | ψ z ≤ c}
  have hK_sub : K ⊆ {z | ρ z ≤ -Real.exp (-c)} := fun z hz ↦ by
    have hlog : -Real.log (-ρ z) ≤ c := by
      have hψ := hz.2; dsimp only [ψ] at hψ; linarith [sq_nonneg ‖z‖]
    have hpos : 0 < -ρ z := by linarith [show ρ z < 0 from hz.1]
    have hexp := Real.exp_le_exp.mpr (show -c ≤ Real.log (-ρ z) by linarith)
    rw [Real.exp_log hpos] at hexp
    change ρ z ≤ -Real.exp (-c); linarith
  have hK_cl : IsClosed K := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    have hS_cl : IsClosed {w | ρ w ≤ -Real.exp (-c)} :=
      isClosed_le (continuous_bumpDef k hH_c2.continuous δ) continuous_const
    have hzS : ρ z ≤ -Real.exp (-c) := (closure_minimal hK_sub hS_cl) hz
    have hzΩ : z ∈ Ω := lt_of_le_of_lt hzS (neg_lt_zero.mpr (Real.exp_pos (-c)))
    have hψ_at : ContinuousAt ψ z := hψ_c2.continuousOn.continuousAt (hopen.mem_nhds hzΩ)
    have hψ_le : ψ z ≤ c := by
      have hcl_sub : closure K ⊆ {w ∈ Ω | ψ w ≤ c} ∪ Ωᶜ := fun w hw ↦ by
        by_cases hwΩ : w ∈ Ω
        · left
          refine ⟨hwΩ, ?_⟩
          have hw_at := hψ_c2.continuousOn.continuousAt (hopen.mem_nhds hwΩ)
          by_contra hgt
          have hmem := hw_at.preimage_mem_nhds (Ioi_mem_nhds (not_le.mp hgt))
          obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.mp hw _ hmem
          exact (not_lt.mpr hy2.2) hy1
        · exact Or.inr hwΩ
      rcases hcl_sub hz with h | h
      · exact h.2
      · exact (h hzΩ).elim
    exact ⟨hzΩ, hψ_le⟩
  have hK_bdd : Bornology.IsBounded K := by
    refine (isBounded_closedBall (x := (0 : EuclideanSpace ℂ (Fin (m + 2))))
      (r := max (2 * (k : ℝ) + 1) (c + Real.log (2 * (M_H + 2)) + 1))).subset fun z hz ↦ ?_
    rw [mem_closedBall_zero_iff]
    have hneg_pos : 0 < -ρ z := by linarith [show ρ z < 0 from hz.1]
    have h1z : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hrad_bd : bumpRad k z ≤ 2 * (1 + ‖z‖) ^ (2 * k) := by
      have h0 : ‖z.ofLp 0‖ ≤ (1 + ‖z‖) ^ (2 * k) :=
        (norm_zero_le_norm z).trans ((by linarith : ‖z‖ ≤ 1 + ‖z‖).trans
          (le_self_pow₀ h1z (by omega)))
      have ht : ‖euclideanTail z‖ ^ (2 * k) ≤ (1 + ‖z‖) ^ (2 * k) :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_tail_le_norm z).trans (by linarith)) (2 * k)
      linarith [bumpRad_le_add k z]
    have hneg_bd : -ρ z ≤ (2 * (M_H + 2)) * (1 + ‖z‖) ^ (2 * k) :=
      (hneg_ρ_le z hz.1).trans (by nlinarith)
    have hlog_bd : Real.log (-ρ z) ≤ Real.log (2 * (M_H + 2)) + (2 * (k : ℝ)) * ‖z‖ := by
      calc Real.log (-ρ z)
          ≤ Real.log ((2 * (M_H + 2)) * (1 + ‖z‖) ^ (2 * k)) :=
            Real.log_le_log hneg_pos hneg_bd
        _ = Real.log (2 * (M_H + 2)) + Real.log ((1 + ‖z‖) ^ (2 * k)) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log (2 * (M_H + 2)) + ((2 * k : ℕ) : ℝ) * Real.log (1 + ‖z‖) := by
            rw [Real.log_pow]
        _ ≤ Real.log (2 * (M_H + 2)) + (2 * (k : ℝ)) * ‖z‖ := by
            have hl : Real.log (1 + ‖z‖) ≤ ‖z‖ := by
              linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + ‖z‖)]
            push_cast
            nlinarith
    have hsq_bd : ‖z‖ ^ 2 ≤ c + Real.log (2 * (M_H + 2)) + (2 * (k : ℝ)) * ‖z‖ := by
      have hψ := hz.2; dsimp only [ψ] at hψ; linarith
    by_cases hbig : ‖z‖ ≤ 2 * (k : ℝ) + 1
    · exact hbig.trans (le_max_left _ _)
    · have hgt : 2 * (k : ℝ) + 1 < ‖z‖ := not_le.mp hbig
      have hle : ‖z‖ ≤ c + Real.log (2 * (M_H + 2)) + 1 := by nlinarith
      exact hle.trans (le_max_right _ _)
  exact Metric.isCompact_of_isClosed_isBounded hK_cl hK_bdd

/-! ### Boundary-Distance Comparability and Intermediate Support Bumping -/

private lemma infDist_frontier_bumpDom_comparable {m k : ℕ} (hk : 1 ≤ k)
    {P H : EuclideanSpace ℂ (Fin (m + 1)) → ℝ} {M_P M_H D_H δ : ℝ}
    (hMP_nn : 0 ≤ M_P) (hMH_nn : 0 ≤ M_H) (hDH_nn : 0 ≤ D_H)
    (hP_cont : Continuous P) (hH_c2 : ContDiff ℝ 2 H) (hH0 : H 0 = 0)
    (hMP : ∀ z', |P z'| ≤ M_P * ‖z'‖ ^ (2 * k))
    (hMH : ∀ z', |H z'| ≤ M_H * ‖z'‖ ^ (2 * k))
    (hDH : ∀ z', ‖fderiv ℝ H z'‖ ≤ D_H * ‖z'‖ ^ (2 * k - 1))
    (hHP : ∀ z', H z' ≤ P z')
    (hδ0 : 0 < δ) (hδ14 : δ ≤ 1 / 4) :
    IsComparableOn
      (frontier (bumpDom k P 0) ∩ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) 1)
      (fun q ↦ infDist q (frontier (bumpDom k H δ))) (bumpRad k) := by
  have hfrP : frontier (bumpDom k P 0) = {z | bumpDef k P 0 z = 0} :=
    (closure_and_frontier_bumpDom k hP_cont le_rfl (by norm_num)).2
  have hfrH : frontier (bumpDom k H δ) = {z | bumpDef k H δ z = 0} :=
    (closure_and_frontier_bumpDom k hH_c2.continuous hδ0.le hδ14).2
  have h0_frH : (0 : EuclideanSpace ℂ (Fin (m + 2))) ∈ frontier (bumpDom k H δ) := by
    rw [hfrH, mem_ofPred_eq]
    dsimp only [bumpDef]
    have ht0 : euclideanTail (0 : EuclideanSpace ℂ (Fin (m + 2))) = 0 := by ext i; simp
    rw [ht0, hH0, (bumpRad_eq_zero_iff hk 0).mpr rfl]; simp
  let L_H : ℝ := 2 + (D_H + 2 * (k : ℝ)) * 2 ^ (2 * k - 1)
  have hLH_pos : 0 < L_H := by positivity
  have hLip : ∀ x ∈ closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) 2,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) 2,
      |bumpDef k H δ x - bumpDef k H δ y| ≤ L_H * dist x y := by
    intro x hx y hy
    rw [mem_closedBall_zero_iff] at hx hy
    have hx' : euclideanTail x ∈ closedBall (0 : EuclideanSpace ℂ (Fin (m + 1))) 2 := by
      rw [mem_closedBall_zero_iff]; exact (norm_tail_le_norm x).trans hx
    have hy' : euclideanTail y ∈ closedBall (0 : EuclideanSpace ℂ (Fin (m + 1))) 2 := by
      rw [mem_closedBall_zero_iff]; exact (norm_tail_le_norm y).trans hy
    have hre : |(x.ofLp 0).re - (y.ofLp 0).re| ≤ ‖x - y‖ := by
      rw [← Complex.sub_re]
      calc |((x - y).ofLp 0).re| ≤ ‖(x - y).ofLp 0‖ := Complex.abs_re_le_norm _
        _ ≤ ‖x - y‖ := norm_zero_le_norm (x - y)
    have hH_lip : |H (euclideanTail x) - H (euclideanTail y)| ≤
        (D_H * 2 ^ (2 * k - 1)) * ‖x - y‖ := by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (s := closedBall (0 : EuclideanSpace ℂ (Fin (m + 1))) 2)
        (fun u _ ↦ hH_c2.differentiable (by norm_num) u)
        (fun u hu ↦ (hDH u).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg u) (mem_closedBall_zero_iff.mp hu) _) hDH_nn))
        (convex_closedBall _ _) hy' hx'
      rw [Real.norm_eq_abs] at hmvt
      have htdiff : euclideanTail x - euclideanTail y = euclideanTail (x - y) := by
        ext i; simp [euclideanTail_apply]
      rw [htdiff] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left (norm_tail_le_norm (x - y)) (by positivity))
    have hrad_lip : |bumpRad k x - bumpRad k y| ≤
        (1 + 2 * (k : ℝ) * 2 ^ (2 * k - 1)) * ‖x - y‖ := by
      have h1 := abs_bumpRad_sub_le k x y
      have h0 : ‖x.ofLp 0 - y.ofLp 0‖ ≤ ‖x - y‖ := norm_zero_le_norm (x - y)
      have hp := abs_pow_sub_pow_le (norm_nonneg (euclideanTail x))
        ((norm_tail_le_norm x).trans hx) (norm_nonneg (euclideanTail y))
        ((norm_tail_le_norm y).trans hy) (N := 2 * k) (by omega)
      have htn : |‖euclideanTail x‖ - ‖euclideanTail y‖| ≤ ‖x - y‖ := by
        have htdiff : euclideanTail x - euclideanTail y = euclideanTail (x - y) := by
          ext i; simp [euclideanTail_apply]
        exact (abs_norm_sub_norm_le _ _).trans (by rw [htdiff]; exact norm_tail_le_norm (x - y))
      push_cast at hp
      have hp' : |‖euclideanTail x‖ ^ (2 * k) - ‖euclideanTail y‖ ^ (2 * k)| ≤
          2 * (k : ℝ) * 2 ^ (2 * k - 1) * ‖x - y‖ :=
        hp.trans (mul_le_mul_of_nonneg_left htn (by positivity))
      linarith
    have hsub_eq : bumpDef k H δ x - bumpDef k H δ y =
        ((x.ofLp 0).re - (y.ofLp 0).re) + (H (euclideanTail x) - H (euclideanTail y)) -
          δ * (bumpRad k x - bumpRad k y) := by dsimp only [bumpDef]; ring
    rw [hsub_eq, dist_eq_norm]
    have htri : |((x.ofLp 0).re - (y.ofLp 0).re) + (H (euclideanTail x) - H (euclideanTail y)) -
          δ * (bumpRad k x - bumpRad k y)| ≤
        |(x.ofLp 0).re - (y.ofLp 0).re| + |H (euclideanTail x) - H (euclideanTail y)| +
          δ * |bumpRad k x - bumpRad k y| := by
      calc _ ≤ |((x.ofLp 0).re - (y.ofLp 0).re) + (H (euclideanTail x) - H (euclideanTail y))| +
              |δ * (bumpRad k x - bumpRad k y)| := abs_sub _ _
        _ ≤ |(x.ofLp 0).re - (y.ofLp 0).re| + |H (euclideanTail x) - H (euclideanTail y)| +
              δ * |bumpRad k x - bumpRad k y| := by
            rw [abs_mul, abs_of_pos hδ0]; linarith [abs_add_le ((x.ofLp 0).re - (y.ofLp 0).re)
              (H (euclideanTail x) - H (euclideanTail y))]
    have hδ_rad : δ * |bumpRad k x - bumpRad k y| ≤
        (1 + 2 * (k : ℝ) * 2 ^ (2 * k - 1)) * ‖x - y‖ := by
      calc δ * |bumpRad k x - bumpRad k y|
          ≤ 1 * |bumpRad k x - bumpRad k y| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ (1 + 2 * (k : ℝ) * 2 ^ (2 * k - 1)) * ‖x - y‖ := by linarith
    dsimp only [L_H]
    linarith
  refine ⟨min (1 / 2) (δ / L_H), (4 / 3) * (M_P + M_H + 1),
    lt_min (by norm_num) (div_pos hδ0 hLH_pos), by positivity, fun q hq ↦ ?_⟩
  have hqP : (q.ofLp 0).re + P (euclideanTail q) = 0 := by
    have h := hq.1; rw [hfrP, mem_ofPred_eq] at h
    dsimp only [bumpDef] at h; linarith
  have hq_neg : bumpDef k H δ q ≤ -δ * bumpRad k q := by
    dsimp only [bumpDef]; linarith [hHP (euclideanTail q)]
  have hq_lb : -bumpDef k H δ q ≤ (M_P + M_H + 1) * bumpRad k q := by
    have hdiff : P (euclideanTail q) - H (euclideanTail q) ≤ (M_P + M_H) * bumpRad k q := by
      have h1 : P (euclideanTail q) ≤ M_P * ‖euclideanTail q‖ ^ (2 * k) :=
        (le_abs_self _).trans (hMP (euclideanTail q))
      have h2 : -H (euclideanTail q) ≤ M_H * ‖euclideanTail q‖ ^ (2 * k) :=
        (neg_le_abs _).trans (hMH (euclideanTail q))
      have h3 := norm_tail_pow_le_bumpRad k q
      nlinarith
    dsimp only [bumpDef]
    nlinarith [bumpRad_nonneg k q]
  constructor
  · rw [Metric.le_infDist ⟨0, h0_frH⟩]
    intro w hw
    by_cases hfar : 1 ≤ dist q w
    · have hq1 : ‖q‖ < 1 := mem_ball_zero_iff.mp hq.2
      have hr2 : bumpRad k q ≤ 2 := by
        have h1 : ‖q.ofLp 0‖ ≤ 1 := (norm_zero_le_norm q).trans hq1.le
        have h2 : ‖euclideanTail q‖ ^ (2 * k) ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) ((norm_tail_le_norm q).trans hq1.le)
        linarith [bumpRad_le_add k q]
      have hmin : min (1 / 2 : ℝ) (δ / L_H) ≤ 1 / 2 := min_le_left _ _
      nlinarith [bumpRad_nonneg k q]
    · have hnear : dist q w < 1 := not_le.mp hfar
      have hq_cb : q ∈ closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) 2 := by
        rw [mem_closedBall_zero_iff]; linarith [mem_ball_zero_iff.mp hq.2]
      have hw_cb : w ∈ closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) 2 := by
        rw [mem_closedBall_zero_iff]
        have htri : dist w 0 ≤ dist w q + dist q 0 := dist_triangle w q 0
        rw [dist_zero_right, dist_comm w q, dist_zero_right] at htri
        linarith [mem_ball_zero_iff.mp hq.2]
      have hw0 : bumpDef k H δ w = 0 := by rw [hfrH, mem_ofPred_eq] at hw; exact hw
      have hgap : δ * bumpRad k q ≤ L_H * dist q w := by
        have h1 := hLip q hq_cb w hw_cb
        rw [hw0, sub_zero] at h1
        have h2 : δ * bumpRad k q ≤ |bumpDef k H δ q| :=
          (by linarith : δ * bumpRad k q ≤ -bumpDef k H δ q).trans (neg_le_abs _)
        linarith
      have hmin : min (1 / 2 : ℝ) (δ / L_H) ≤ δ / L_H := min_le_right _ _
      have hdiv : (δ / L_H) * bumpRad k q ≤ dist q w := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hLH_pos]; linarith
      nlinarith [bumpRad_nonneg k q]
  · let e₀ : EuclideanSpace ℂ (Fin (m + 2)) := EuclideanSpace.single 0 (1 : ℂ)
    let t₀ : ℝ := (4 / 3) * (M_P + M_H + 1) * bumpRad k q
    have ht₀_nn : 0 ≤ t₀ := mul_nonneg (by positivity) (bumpRad_nonneg k q)
    let g : ℝ → ℝ := fun t ↦ bumpDef k H δ (q + t • e₀)
    have hg_cont : Continuous g :=
      (continuous_bumpDef k hH_c2.continuous δ).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hg0 : g 0 ≤ 0 := by
      dsimp only [g]; rw [zero_smul, add_zero]
      nlinarith [bumpRad_nonneg k q]
    have hgt₀ : 0 ≤ g t₀ := by
      have hsh := (bumpDef_vertical_shift k H hδ0.le q t₀).1
      rw [abs_of_nonneg ht₀_nn] at hsh
      dsimp only [g, t₀] at *
      nlinarith
    have h0_mem : (0 : ℝ) ∈ Icc (g 0) (g t₀) := ⟨hg0, hgt₀⟩
    obtain ⟨t, ht_mem, hgt⟩ := intermediate_value_Icc ht₀_nn hg_cont.continuousOn h0_mem
    have hw_fr : q + t • e₀ ∈ frontier (bumpDom k H δ) := by
      rw [hfrH, mem_ofPred_eq]; exact hgt
    have hdist : dist q (q + t • e₀) = t := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_mem.1]
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      rw [he₀, mul_one]
    exact (Metric.infDist_le_dist_of_mem hw_fr).trans (by rw [hdist]; exact ht_mem.2)

private lemma isComparableOn_support_bumpRad {m k : ℕ}
    {P : EuclideanSpace ℂ (Fin (m + 1)) → ℝ} {M_P A : ℝ}
    (hMP_nn : 0 ≤ M_P) (hP_cont : Continuous P)
    (hMP : ∀ z', |P z'| ≤ M_P * ‖z'‖ ^ (2 * k)) (hA_MP : 2 * (M_P + 1) ≤ A) :
    IsComparableOn
      (frontier (bumpDom k P 0) ∩ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) 1)
      (fun q ↦ ‖q.ofLp 0 - ((A * ‖euclideanTail q‖ ^ (2 * k) : ℝ) : ℂ)‖) (bumpRad k) := by
  have hfrP := (closure_and_frontier_bumpDom k hP_cont le_rfl (by norm_num)).2
  have hA_pos : 0 < A := by linarith
  refine ⟨1 / 3, A + 1, by norm_num, by linarith, fun q hq ↦ ?_⟩
  have hqP : (q.ofLp 0).re + P (euclideanTail q) = 0 := by
    have h := hq.1; rw [hfrP, mem_ofPred_eq] at h
    dsimp only [bumpDef] at h; linarith
  let Φq : ℂ := q.ofLp 0 - ((A * ‖euclideanTail q‖ ^ (2 * k) : ℝ) : ℂ)
  have hre_Φ : Φq.re = -P (euclideanTail q) - A * ‖euclideanTail q‖ ^ (2 * k) := by
    dsimp only [Φq]; rw [Complex.sub_re, Complex.ofReal_re]; linarith
  have him_Φ : Φq.im = (q.ofLp 0).im := by
    dsimp only [Φq]; rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hr_nn : 0 ≤ ‖euclideanTail q‖ ^ (2 * k) := pow_nonneg (norm_nonneg _) _
  have htail_le : (M_P + 2) * ‖euclideanTail q‖ ^ (2 * k) ≤ ‖Φq‖ := by
    have h1 : -M_P * ‖euclideanTail q‖ ^ (2 * k) ≤ P (euclideanTail q) := by
      linarith [(abs_le.mp (hMP (euclideanTail q))).1]
    have h2 : (M_P + 2) * ‖euclideanTail q‖ ^ (2 * k) ≤ -Φq.re := by
      rw [hre_Φ]; nlinarith
    exact h2.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm Φq))
  have hre0_le : |(q.ofLp 0).re| ≤ ‖Φq‖ := by
    have h1 : |(q.ofLp 0).re| = |P (euclideanTail q)| := by
      rw [show (q.ofLp 0).re = -P (euclideanTail q) by linarith, abs_neg]
    rw [h1]
    exact (hMP (euclideanTail q)).trans (by nlinarith)
  have him0_le : |(q.ofLp 0).im| ≤ ‖Φq‖ := by
    rw [← him_Φ]; exact Complex.abs_im_le_norm Φq
  have hnorm0_le : ‖q.ofLp 0‖ ≤ |(q.ofLp 0).re| + |(q.ofLp 0).im| := by
    have hsq : ‖q.ofLp 0‖ ^ 2 ≤ (|(q.ofLp 0).re| + |(q.ofLp 0).im|) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_abs (q.ofLp 0).re, sq_abs (q.ofLp 0).im,
        abs_nonneg (q.ofLp 0).re, abs_nonneg (q.ofLp 0).im]
    nlinarith [norm_nonneg (q.ofLp 0), abs_nonneg (q.ofLp 0).re, abs_nonneg (q.ofLp 0).im]
  constructor
  · have htail1 : ‖euclideanTail q‖ ^ (2 * k) ≤ ‖Φq‖ := by nlinarith
    linarith [bumpRad_le_add k q]
  · calc ‖Φq‖ ≤ ‖q.ofLp 0‖ + ‖((A * ‖euclideanTail q‖ ^ (2 * k) : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = ‖q.ofLp 0‖ + A * ‖euclideanTail q‖ ^ (2 * k) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ (A + 1) * bumpRad k q := by
          nlinarith [norm_zero_le_bumpRad k q, norm_tail_pow_le_bumpRad k q]

private lemma support_zero_set_eq_singleton {m k : ℕ} (hk : 1 ≤ k)
    {G : EuclideanSpace ℂ (Fin (m + 1)) → ℝ} {M_G δ A : ℝ}
    (hMG_nn : 0 ≤ M_G) (hG_cont : Continuous G) (hG0 : G 0 = 0)
    (hMG : ∀ z', |G z'| ≤ M_G * ‖z'‖ ^ (2 * k))
    (hδ0 : 0 ≤ δ) (hδ14 : δ ≤ 1 / 4) (hA_MG : 2 * (M_G + 1) + 1 ≤ A) :
    {z ∈ closure (bumpDom k G δ) ∩ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) 1 |
      z.ofLp 0 - ((A * ‖euclideanTail z‖ ^ (2 * k) : ℝ) : ℂ) = 0} = {0} := by
  have hcl_fr := closure_and_frontier_bumpDom k hG_cont hδ0 hδ14
  have hA_pos : 0 < A := by linarith
  have h0_fr : (0 : EuclideanSpace ℂ (Fin (m + 2))) ∈ frontier (bumpDom k G δ) := by
    rw [hcl_fr.2, mem_ofPred_eq]; dsimp only [bumpDef]
    have ht0 : euclideanTail (0 : EuclideanSpace ℂ (Fin (m + 2))) = 0 := by ext i; simp
    rw [ht0, hG0, (bumpRad_eq_zero_iff hk 0).mpr rfl]; simp
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hz_cl, _⟩, hΦ0⟩
    rw [hcl_fr.1, mem_ofPred_eq] at hz_cl
    have hz0_eq : z.ofLp 0 = ((A * ‖euclideanTail z‖ ^ (2 * k) : ℝ) : ℂ) := sub_eq_zero.mp hΦ0
    have hz0_re : (z.ofLp 0).re = A * ‖euclideanTail z‖ ^ (2 * k) := by
      rw [hz0_eq, Complex.ofReal_re]
    have hz0_norm : ‖z.ofLp 0‖ = A * ‖euclideanTail z‖ ^ (2 * k) := by
      rw [hz0_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hrad_le : bumpRad k z ≤ (A + 1) * ‖euclideanTail z‖ ^ (2 * k) := by
      linarith [bumpRad_le_add k z]
    have hG_lb : -M_G * ‖euclideanTail z‖ ^ (2 * k) ≤ G (euclideanTail z) := by
      linarith [(abs_le.mp (hMG (euclideanTail z))).1]
    have hδr_le : δ * bumpRad k z ≤ (1 / 4 : ℝ) * ((A + 1) * ‖euclideanTail z‖ ^ (2 * k)) :=
      mul_le_mul hδ14 hrad_le (bumpRad_nonneg k z) (by norm_num)
    have hr_nn : 0 ≤ ‖euclideanTail z‖ ^ (2 * k) := pow_nonneg (norm_nonneg _) _
    have htail0_pow : ‖euclideanTail z‖ ^ (2 * k) = 0 := by
      have hpos_coeff : (0 : ℝ) < (3 / 4 : ℝ) * A - M_G - 1 / 4 := by linarith
      dsimp only [bumpDef] at hz_cl
      have hle0 : ((3 / 4 : ℝ) * A - M_G - 1 / 4) * ‖euclideanTail z‖ ^ (2 * k) ≤ 0 := by
        linarith
      nlinarith
    have htail0 : ‖euclideanTail z‖ = 0 := pow_eq_zero_iff (by omega : 2 * k ≠ 0) |>.mp htail0_pow
    have hz0_0 : ‖z.ofLp 0‖ = 0 := by rw [hz0_norm, htail0_pow, mul_zero]
    have hrad0 : bumpRadSq k z = 0 := by
      dsimp only [bumpRadSq]; rw [hz0_0, htail0]; simp [zero_pow (by omega : 4 * k ≠ 0)]
    exact (bumpRadSq_eq_zero_iff hk z).mp hrad0
  · rintro rfl
    refine ⟨⟨frontier_subset_closure h0_fr, mem_ball_self zero_lt_one⟩, ?_⟩
    have ht0 : euclideanTail (0 : EuclideanSpace ℂ (Fin (m + 2))) = 0 := by ext i; simp
    rw [ht0, norm_zero, zero_pow (by omega : 2 * k ≠ 0)]
    simp

public section

/-- Complete proof under standard Lean axioms of both clauses of
`Complex.noell_homogeneousBumping` on the
normal model domain `{w | (w.ofLp 0).re + P (euclideanTail w) + (0 : _ → ℝ) w < 0}`. -/
theorem noell_homogeneousBumping_proof {m k : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z' ↦ (P z' : EReal)) univ) (hP_sm : ContDiff ℝ ∞ P)
    (hP_hom : IsRealHomogeneous (m + 1) (2 * k : ℝ) P) (_hP_nz : ∃ z', P z' ≠ 0)
    (hno_harm : ∀ v, ¬ IsHarmonicOnComplexLine (m + 1) P v) :
    IsBumpableHomogeneousPSH (m + 1) k P ∧
      ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
        ∃ U Ω_half Ω_star : Set (EuclideanSpace ℂ (Fin (m + 2))),
          HasIntermediateSupportBumpingAt
            {w : EuclideanSpace ℂ (Fin (m + 2)) |
              (w.ofLp 0).re + P (euclideanTail w) +
                (0 : EuclideanSpace ℂ (Fin (m + 2)) → ℝ) w < 0}
            0 U Ω_half Ω_star
            (fun z ↦ z.ofLp 0 - ((A * ‖euclideanTail z‖ ^ (2 * k) : ℝ) : ℂ)) := by
  obtain ⟨G, η_G, c_G, hηG, hcG, hG_c2, _, hG_hom, _, hgap, hG_levi, hBump⟩ :=
    exists_strictly_psh_homogeneous_perturbation hk hP_psh hP_sm hP_hom hno_harm
  refine ⟨hBump, ?_⟩
  have hP_c2 : ContDiff ℝ 2 P := hP_sm.of_le (by simp)
  have hP_levi_nn : ∀ z' v', 0 ≤ (TauCeti.leviForm P z' v' v').re := fun z' v' ↦
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hP_c2.contDiffOn).1 hP_psh z'
      (mem_univ z') v'
  obtain ⟨M_P, D_P, hMP_nn, _, hMP, _⟩ := bounds_of_contDiff_two_hom hk hP_c2 hP_hom
  obtain ⟨M_G, D_G, hMG_nn, hDG_nn, hMG, hDG⟩ := bounds_of_contDiff_two_hom hk hG_c2 hG_hom
  let G_half : EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun z' ↦ (P z' + G z') / 2
  have hP0 : P 0 = 0 := hP_hom.map_zero (by positivity)
  have hG0 : G 0 = 0 := hG_hom.map_zero (by positivity)
  have hGh0 : G_half 0 = 0 := by dsimp only [G_half]; rw [hP0, hG0]; norm_num
  have hGh_c2 : ContDiff ℝ 2 G_half := (hP_c2.add hG_c2).div_const 2
  have hGh_hom : IsRealHomogeneous (m + 1) (2 * k : ℝ) G_half := fun t ht z' ↦ by
    dsimp only [G_half]; rw [hP_hom t ht z', hG_hom t ht z']; ring
  obtain ⟨M_h, D_h, hMh_nn, hDh_nn, hMh, hDh⟩ := bounds_of_contDiff_two_hom hk hGh_c2 hGh_hom
  have hGP : ∀ z', G z' ≤ P z' := fun z' ↦ by
    linarith [hgap z', mul_nonneg hηG.le (pow_nonneg (norm_nonneg z') (2 * k))]
  have hGhP : ∀ z', G_half z' ≤ P z' := fun z' ↦ by dsimp only [G_half]; linarith [hGP z']
  have hGGh : ∀ z', G z' ≤ G_half z' := fun z' ↦ by dsimp only [G_half]; linarith [hGP z']
  have hGh_levi : ∀ z' v',
      (c_G / 2) * ‖z'‖ ^ (2 * k - 2) * ‖v'‖ ^ 2 ≤ (TauCeti.leviForm G_half z' v' v').re := by
    intro z' v'
    have heq : G_half = (1 / 2 : ℝ) • (P + G) := by
      ext w; simp only [G_half, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [heq, TauCeti.leviForm_smul, TauCeti.leviForm_add hP_c2.contDiffAt hG_c2.contDiffAt,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.add_apply,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re]
    linarith [hP_levi_nn z' v', hG_levi z' v']
  let δ_star : ℝ := min (1 / 4) (min (1 / (12 * (M_G + 2)))
    (c_G / (2 * (k : ℝ) ^ 2 + 6 * (D_G + 2 * (k : ℝ)) ^ 2 + 1)))
  have hδs_pos : 0 < δ_star :=
    lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  let δ_half : ℝ := min (δ_star / 2) (min (1 / (12 * (M_h + 2)))
    ((c_G / 2) / (2 * (k : ℝ) ^ 2 + 6 * (D_h + 2 * (k : ℝ)) ^ 2 + 1)))
  have hδh_pos : 0 < δ_half :=
    lt_min (half_pos hδs_pos) (lt_min (by positivity) (by positivity))
  have hδs_14 : δ_star ≤ 1 / 4 := min_le_left _ _
  have hδh_lt_s : δ_half < δ_star := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδs_pos)
  have hδh_14 : δ_half ≤ 1 / 4 := hδh_lt_s.le.trans hδs_14
  have hpsc_star : IsPseudoconvex (bumpDom k G δ_star) :=
    isPseudoconvex_bumpDom hk hMG_nn hDG_nn hG_c2 hG0 hMG hDG hG_levi hδs_pos hδs_14
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
  have hpsc_half : IsPseudoconvex (bumpDom k G_half δ_half) :=
    isPseudoconvex_bumpDom hk hMh_nn hDh_nn hGh_c2 hGh0 hMh hDh hGh_levi
      hδh_pos hδh_14
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
  have hΩ₀_eq :
      {w : EuclideanSpace ℂ (Fin (m + 2)) |
        (w.ofLp 0).re + P (euclideanTail w) +
          (0 : EuclideanSpace ℂ (Fin (m + 2)) → ℝ) w < 0} =
      bumpDom k P 0 := by ext w; simp [bumpDom, bumpDef]
  rw [hΩ₀_eq]
  have hcl_fr_P := closure_and_frontier_bumpDom k hP_c2.continuous le_rfl (by norm_num)
  have hcl_fr_Gh := closure_and_frontier_bumpDom k hGh_c2.continuous hδh_pos.le hδh_14
  have hcl_fr_G := closure_and_frontier_bumpDom k hG_c2.continuous hδs_pos.le hδs_14
  have h0_frP : (0 : EuclideanSpace ℂ (Fin (m + 2))) ∈ frontier (bumpDom k P 0) := by
    rw [hcl_fr_P.2, mem_ofPred_eq]; dsimp only [bumpDef]
    have ht0 : euclideanTail (0 : EuclideanSpace ℂ (Fin (m + 2))) = 0 := by ext i; simp
    rw [ht0, hP0]; simp
  have h0_frGh : (0 : EuclideanSpace ℂ (Fin (m + 2))) ∈ frontier (bumpDom k G_half δ_half) := by
    rw [hcl_fr_Gh.2, mem_ofPred_eq]; dsimp only [bumpDef]
    have ht0 : euclideanTail (0 : EuclideanSpace ℂ (Fin (m + 2))) = 0 := by ext i; simp
    rw [ht0, hGh0, (bumpRad_eq_zero_iff hk 0).mpr rfl]; simp
  have h0_frG : (0 : EuclideanSpace ℂ (Fin (m + 2))) ∈ frontier (bumpDom k G δ_star) := by
    rw [hcl_fr_G.2, mem_ofPred_eq]; dsimp only [bumpDef]
    have ht0 : euclideanTail (0 : EuclideanSpace ℂ (Fin (m + 2))) = 0 := by ext i; simp
    rw [ht0, hG0, (bumpRad_eq_zero_iff hk 0).mpr rfl]; simp
  have hcomp_half := infDist_frontier_bumpDom_comparable hk hMP_nn hMh_nn hDh_nn
    hP_c2.continuous hGh_c2 hGh0 hMP hMh hDh hGhP hδh_pos hδh_14
  have hcomp_star := infDist_frontier_bumpDom_comparable hk hMP_nn hMG_nn hDG_nn
    hP_c2.continuous hG_c2 hG0 hMP hMG hDG hGP hδs_pos hδs_14
  have hbb_star : IsBoundaryBumpingAt (bumpDom k P 0) 0 (ball 0 1) (bumpDom k G δ_star) := by
    refine ⟨h0_frP, isOpen_ball, mem_ball_self zero_lt_one, hpsc_star, h0_frG, fun z hz ↦ ?_⟩
    have hz_ne : z ≠ 0 := hz.1.2
    have hz_cl : bumpDef k P 0 z ≤ 0 := by rw [hcl_fr_P.1] at hz; exact hz.1.1
    change bumpDef k G δ_star z < 0
    dsimp only [bumpDef] at hz_cl ⊢
    nlinarith [hGP (euclideanTail z), bumpRad_pos hk hz_ne]
  have hbb_half : IsBoundaryBumpingAt (bumpDom k P 0) 0 (ball 0 1) (bumpDom k G_half δ_half) := by
    refine ⟨h0_frP, isOpen_ball, mem_ball_self zero_lt_one, hpsc_half, h0_frGh, fun z hz ↦ ?_⟩
    have hz_ne : z ≠ 0 := hz.1.2
    have hz_cl : bumpDef k P 0 z ≤ 0 := by rw [hcl_fr_P.1] at hz; exact hz.1.1
    change bumpDef k G_half δ_half z < 0
    dsimp only [bumpDef] at hz_cl ⊢
    nlinarith [hGhP (euclideanTail z), bumpRad_pos hk hz_ne]
  have hsub_hs : bumpDom k G_half δ_half ⊆ bumpDom k G δ_star := fun z hz ↦ by
    have hz' : bumpDef k G_half δ_half z < 0 := hz
    change bumpDef k G δ_star z < 0
    dsimp only [bumpDef] at hz' ⊢
    nlinarith [hGGh (euclideanTail z), bumpRad_nonneg k z]
  let A₀ : ℝ := max (2 * (M_G + 1) + 1) (2 * (M_P + 1))
  refine ⟨A₀, by positivity, fun A hA ↦ ?_⟩
  have hA_MG : 2 * (M_G + 1) + 1 ≤ A := (le_max_left _ _).trans hA
  have hA_MP : 2 * (M_P + 1) ≤ A := (le_max_right _ _).trans hA
  refine ⟨ball 0 1, bumpDom k G_half δ_half, bumpDom k G δ_star, ?_⟩
  rw [hasIntermediateSupportBumpingAt_iff, hasLocalSupportBumpingAt_iff]
  have hcomp_Phi_rad := isComparableOn_support_bumpRad hMP_nn hP_c2.continuous hMP hA_MP
  have hzero_set := support_zero_set_eq_singleton hk hMG_nn hG_c2.continuous hG0 hMG hδs_pos.le
    hδs_14 hA_MG
  exact ⟨⟨hbb_star, hcomp_Phi_rad.trans hcomp_star.symm, hzero_set⟩, hbb_half, hsub_hs,
    hcomp_half.trans hcomp_star.symm⟩

end

end Complex
