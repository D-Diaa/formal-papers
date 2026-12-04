module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceDomainClosure
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Rademacher Sub-Gaussian Tail and `1/4`-Net Spectral Norm Bound

Under standard Lean axioms, concentration estimates for independent symmetric Rademacher matrices
masked on a
top-left `p × n` block:
* Elementary hyperbolic-cosine bound `cosh t ≤ exp (t² / 2)` and moment/MGF bounds for
  `rademacherMeasure N = (1 / 2) • δ_{(√N)⁻¹} + (1 / 2) • δ_{-(√N)⁻¹}`.
* Volume-packing `1/4`-net on the complex unit ball of `EuclideanSpace ℂ (Fin m)` of cardinality
  at most `9 ^ (2 * m)` and `1/4`-net operator-norm bound `‖Aᴴ u‖ ≤ 2 * B`.
* High-probability operator-norm bound `Q.real {Z | ‖(maskTopLeft Z)ᴴ‖_op ≤ 16 √(γMax + 1)} ≥ 1/2`
  under any product measure whose entries outside the top-left `p × n` block are
  `rademacherMeasure N`.

## Main declarations

* `ProbabilityTheory.rademacherMeasure`, `ProbabilityTheory.rademacherMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_rademacherMeasure`,
  `ProbabilityTheory.rademacherMeasure_moments`, `ProbabilityTheory.rademacherMeasure_mgf_le`.
* `ProbabilityTheory.maskTopLeft`, `ProbabilityTheory.maskTopLeft_def`,
  `ProbabilityTheory.prob_maskTopLeft_opNorm_le_ge_half`.
-/

public section
noncomputable section

open Complex Filter Finset Function Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix NNReal

namespace ProbabilityTheory

section RademacherNet

private lemma inner_toEuclideanLin_eq_dot {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin p)) (v : EuclideanSpace ℂ (Fin n)) :
    ⟪u, Matrix.toEuclideanLin M v⟫_ℂ = star u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl

private lemma cosh_le_exp_half_sq (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  have hdc (y : ℝ) : HasDerivAt Real.cosh (Real.sinh y) y := by
    have h1 := ((Real.hasDerivAt_exp y).add ((hasDerivAt_neg y).exp)).div_const 2
    convert h1 using 1
    · ext z; exact Real.cosh_eq z
    · rw [Real.sinh_eq]; ring
  have hds (y : ℝ) : HasDerivAt Real.sinh (Real.cosh y) y := by
    have h1 := ((Real.hasDerivAt_exp y).sub ((hasDerivAt_neg y).exp)).div_const 2
    convert h1 using 1
    · ext z; exact Real.sinh_eq z
    · rw [Real.cosh_eq]; ring
  have hnn (u : ℝ) (hu : 0 ≤ u) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
    have hsinh (x : ℝ) (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
      have hd (y : ℝ) :
          HasDerivAt (fun z ↦ z * Real.cosh z - Real.sinh z) (y * Real.sinh y) y := by
        have h1 := ((hasDerivAt_id y).mul (hdc y)).sub (hds y)
        convert h1 using 1
        · ext z; rfl
        · simp [id]
      have h0 := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ by
          rw [interior_Ici] at hy; rw [(hd y).deriv]
          have hy0 : 0 ≤ y := (Set.mem_Ioi.mp hy).le
          have hs0 : 0 ≤ Real.sinh y := by
            rw [Real.sinh_eq]
            linarith [Real.exp_le_exp.mpr (show -y ≤ y by linarith)]
          exact mul_nonneg hy0 hs0)
        (Set.mem_Ici.mpr le_rfl) hx hx
      simp only [zero_mul, Real.sinh_zero, sub_self] at h0; linarith
    have hgd (y : ℝ) : HasDerivAt (fun z ↦ Real.exp (-(z ^ 2 / 2)) * Real.cosh z)
        (Real.exp (-(y ^ 2 / 2)) * (Real.sinh y - y * Real.cosh y)) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ -(z ^ 2 / 2)) (-y) y := by
        convert ((hasDerivAt_pow 2 y).div_const 2).neg using 1; ring
      convert h1.exp.mul (hdc y) using 1; ring
    have hg := antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun y _ ↦ (hgd y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hgd y).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        rw [interior_Ici] at hy; rw [(hgd y).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr (hsinh y (Set.mem_Ioi.mp hy).le)))
      (Set.mem_Ici.mpr le_rfl) hu hu
    simp only [zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, Real.cosh_zero,
      mul_one] at hg
    have hm := mul_le_mul_of_nonneg_left hg (Real.exp_pos (u ^ 2 / 2)).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hm
  rcases le_total 0 t with ht | ht
  · exact hnn t ht
  · simpa [Real.cosh_neg] using hnn (-t) (neg_nonneg.mpr ht)

/-- Symmetric Rademacher entry distribution at scale `N⁻¹/²`:
`(1 / 2) • δ_{(√N)⁻¹} + (1 / 2) • δ_{-(√N)⁻¹}` on `ℂ`. -/
def rademacherMeasure (N : ℕ) : Measure ℂ :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac (((Real.sqrt N : ℝ) : ℂ)⁻¹)) +
  ((1 / 2 : ℝ≥0∞) • Measure.dirac (-(((Real.sqrt N : ℝ) : ℂ)⁻¹)))

/-- Definitional expansion of `ProbabilityTheory.rademacherMeasure`. -/
theorem rademacherMeasure_def (N : ℕ) :
    rademacherMeasure N =
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (((Real.sqrt N : ℝ) : ℂ)⁻¹)) +
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (-(((Real.sqrt N : ℝ) : ℂ)⁻¹))) := (rfl)

/-- `rademacherMeasure N` is a probability measure on `ℂ`. -/
theorem isProbabilityMeasure_rademacherMeasure (N : ℕ) :
    IsProbabilityMeasure (rademacherMeasure N) := by
  refine ⟨?_⟩
  rw [rademacherMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

private lemma integral_rademacherMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (f : ℂ → E) :
    ∫ z, f z ∂(rademacherMeasure N) =
      (1 / 2 : ℝ) • f (((Real.sqrt N : ℝ) : ℂ)⁻¹) +
      (1 / 2 : ℝ) • f (-(((Real.sqrt N : ℝ) : ℂ)⁻¹)) := by
  have hd (a : ℂ) : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [rademacherMeasure_def, integral_add_measure (hd _) (hd _),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num]

/-- Mean `0`, variance `N⁻¹`, and unit rescaled `r`-th moments for `rademacherMeasure N`. -/
theorem rademacherMeasure_moments {N : ℕ} (hN : 1 ≤ N) :
    (∫ z, z ∂(rademacherMeasure N) = 0) ∧
    (∫ z, ‖z‖ ^ 2 ∂(rademacherMeasure N) = (N : ℝ)⁻¹) ∧
    (∀ r : ℕ, 1 ≤ r →
      Integrable (fun z : ℂ ↦ ‖((Real.sqrt N : ℝ) : ℂ) * z‖ ^ r) (rademacherMeasure N) ∧
      ∫ z : ℂ, ‖((Real.sqrt N : ℝ) : ℂ) * z‖ ^ r ∂(rademacherMeasure N) = 1) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqC : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_rademacherMeasure]; simp [smul_neg]
  · rw [integral_rademacherMeasure]
    simp only [smul_eq_mul, norm_neg, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hsq_pos.le, inv_pow, Real.sq_sqrt hN_pos.le]; ring
  · intro r _
    have hd (a : ℂ) : Integrable (fun z : ℂ ↦ ‖((Real.sqrt N : ℝ) : ℂ) * z‖ ^ r)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
      (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
    refine ⟨(hd _).add_measure (hd _), ?_⟩
    rw [integral_rademacherMeasure]
    simp only [smul_eq_mul, mul_neg, norm_neg, mul_inv_cancel₀ hsqC, norm_one, one_pow]; ring

/-- Sub-Gaussian moment generating function bound for `rademacherMeasure N`. -/
theorem rademacherMeasure_mgf_le {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    ∫ z, Real.exp (a * z.re) ∂(rademacherMeasure N) ≤ Real.exp (a ^ 2 / (2 * N)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [integral_rademacherMeasure]
  have hre : ((((Real.sqrt N : ℝ) : ℂ)⁻¹)).re = (Real.sqrt N)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [Complex.neg_re, hre, smul_eq_mul, smul_eq_mul,
    show (1 / 2 : ℝ) * Real.exp (a * (Real.sqrt N)⁻¹) +
      (1 / 2 : ℝ) * Real.exp (a * -(Real.sqrt N)⁻¹) = Real.cosh (a * (Real.sqrt N)⁻¹) by
      rw [Real.cosh_eq]; ring_nf]
  refine (cosh_le_exp_half_sq _).trans_eq ?_
  congr 1; rw [mul_pow, inv_pow, Real.sq_sqrt hN_pos.le]; ring

private lemma exists_quarter_net_real (d : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      S.card ≤ 9 ^ d ∧ (∀ x ∈ S, ‖x‖ ≤ 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 → ∃ y ∈ S, ‖x - y‖ < 1 / 4) := by
  classical
  have hpack (S : Finset (EuclideanSpace ℝ (Fin d)))
      (hball : ∀ x ∈ S, ‖x‖ ≤ 1)
      (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 4 : ℝ) ≤ ‖x - y‖) : S.card ≤ 9 ^ d := by
    have hdisj : Set.PairwiseDisjoint (S : Set (EuclideanSpace ℝ (Fin d)))
        (fun x ↦ Metric.ball x (1 / 8)) := fun x hx y hy hxy ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro z hzx hzy
      rw [Metric.mem_ball, dist_eq_norm] at hzx hzy
      have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (x - z) (z - y)
      rw [norm_sub_rev x z] at htri; linarith [hsep x hx y hy hxy]
    have hsub : (⋃ x ∈ S, Metric.ball x (1 / 8)) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (9 / 8) := by
      intro z hz; simp only [Set.mem_iUnion] at hz; obtain ⟨x, hx, hzx⟩ := hz
      rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_ball, dist_eq_norm] at hzx
      have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z - x) x
      linarith [hball x hx]
    have hvol : ∑ x ∈ S, volume (Metric.ball x (1 / 8)) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (9 / 8)) :=
      (measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet).symm.trans_le
        (measure_mono hsub)
    have hbeq (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
        volume (Metric.ball x r) =
          ENNReal.ofReal (r ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin]
    simp_rw [hbeq _ (by norm_num : (0 : ℝ) < 1 / 8), Finset.sum_const, nsmul_eq_mul] at hvol
    rw [hbeq 0 (by norm_num : (0 : ℝ) < 9 / 8), ← mul_assoc] at hvol
    have hpos : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
      (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
    have htop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ∞ := measure_ball_lt_top.ne
    have hle_enn : (S.card : ℝ≥0∞) * ENNReal.ofReal ((1 / 8 : ℝ) ^ d) ≤
        ENNReal.ofReal ((9 / 8 : ℝ) ^ d) :=
      (ENNReal.mul_le_mul_iff_left hpos htop).mp hvol
    have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity),
      show (9 / 8 : ℝ) ^ d = (9 : ℝ) ^ d * (1 / 8 : ℝ) ^ d by rw [← mul_pow]; norm_num] at hle_real
    exact_mod_cast le_of_mul_le_mul_right hle_real (by positivity : (0 : ℝ) < (1 / 8 : ℝ) ^ d)
  let P : ℕ → Prop := fun k ↦ ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
    S.card = k ∧ (∀ x ∈ S, ‖x‖ ≤ 1) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 / 4 : ℝ) ≤ ‖x - y‖)
  obtain ⟨S, hScard, hSball, hSsep⟩ := Nat.findGreatest_spec (P := P) (m := 0) (n := 9 ^ d)
    (Nat.zero_le _) ⟨∅, rfl, by simp, by simp⟩
  refine ⟨S, hScard.le.trans (Nat.findGreatest_le _), hSball, fun x hx ↦ ?_⟩
  by_contra hfar; push Not at hfar
  have hx_nm : x ∉ S := fun hxS ↦ by have := hfar x hxS; simp at this; linarith
  have hb' : ∀ y ∈ insert x S, ‖y‖ ≤ 1 := fun y hy ↦
    (Finset.mem_insert.mp hy).elim (· ▸ hx) (hSball y)
  have hs' : ∀ y ∈ insert x S, ∀ z ∈ insert x S, y ≠ z → (1 / 4 : ℝ) ≤ ‖y - z‖ := by
    intro y hy z hz hyz
    rcases Finset.mem_insert.mp hy with rfl | hyS <;> rcases Finset.mem_insert.mp hz with rfl | hzS
    · exact (hyz rfl).elim
    · exact hfar z hzS
    · rw [norm_sub_rev]; exact hfar y hyS
    · exact hSsep y hyS z hzS hyz
  have hcard' : (insert x S).card = Nat.findGreatest P (9 ^ d) + 1 := by
    rw [Finset.card_insert_of_notMem hx_nm, hScard]
  have hP1 : P (Nat.findGreatest P (9 ^ d) + 1) := ⟨insert x S, hcard', hb', hs'⟩
  have := Nat.le_findGreatest (hcard' ▸ hpack (insert x S) hb' hs') hP1
  omega

private lemma exists_quarter_net_complex (m : ℕ) :
    ∃ S : Finset (EuclideanSpace ℂ (Fin m)),
      S.card ≤ 9 ^ (2 * m) ∧ (∀ x ∈ S, ‖x‖ ≤ 1) ∧
      (∀ x : EuclideanSpace ℂ (Fin m), ‖x‖ ≤ 1 → ∃ y ∈ S, ‖x - y‖ < 1 / 4) := by
  classical
  let eFin : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    (finSumFinEquiv (m := m) (n := m)).trans (finCongr (by ring))
  let toR (x : EuclideanSpace ℂ (Fin m)) : EuclideanSpace ℝ (Fin (2 * m)) :=
    WithLp.toLp 2 (fun idx ↦ Sum.elim (fun i ↦ (x i).re) (fun i ↦ (x i).im) (eFin.symm idx))
  let ofR (y : EuclideanSpace ℝ (Fin (2 * m))) : EuclideanSpace ℂ (Fin m) :=
    WithLp.toLp 2 (fun i ↦ ⟨y (eFin (Sum.inl i)), y (eFin (Sum.inr i))⟩)
  have hnorm_toR (x : EuclideanSpace ℂ (Fin m)) : ‖toR x‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    have hsum := Equiv.sum_comp eFin (fun idx : Fin (2 * m) ↦
      ‖Sum.elim (fun i ↦ (x i).re) (fun i ↦ (x i).im) (eFin.symm idx)‖ ^ 2)
    change ∑ idx, ‖Sum.elim (fun i ↦ (x i).re) (fun i ↦ (x i).im) (eFin.symm idx)‖ ^ 2 = _
    rw [← hsum, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hto_of (y : EuclideanSpace ℝ (Fin (2 * m))) : toR (ofR y) = y := by
    ext idx
    change Sum.elim (fun i ↦ (ofR y i).re) (fun i ↦ (ofR y i).im) (eFin.symm idx) = y idx
    have hidx : eFin (eFin.symm idx) = idx := eFin.apply_symm_apply idx
    rcases h : eFin.symm idx with i | i
    · change (⟨y (eFin (Sum.inl i)), y (eFin (Sum.inr i))⟩ : ℂ).re = y idx; rw [← h, hidx]
    · change (⟨y (eFin (Sum.inl i)), y (eFin (Sum.inr i))⟩ : ℂ).im = y idx; rw [← h, hidx]
  have hsub_toR (x z : EuclideanSpace ℂ (Fin m)) : toR (x - z) = toR x - toR z := by
    ext idx
    change Sum.elim (fun i ↦ (x i - z i).re) (fun i ↦ (x i - z i).im) (eFin.symm idx) =
      Sum.elim (fun i ↦ (x i).re) (fun i ↦ (x i).im) (eFin.symm idx) -
      Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im) (eFin.symm idx)
    rcases eFin.symm idx with i | i <;> simp
  obtain ⟨S_R, hcard, hball, hcov⟩ := exists_quarter_net_real (2 * m)
  refine ⟨S_R.image ofR, Finset.card_image_le.trans hcard, ?_, ?_⟩
  · intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [← hnorm_toR, hto_of]; exact hball y hy
  · intro x hx
    obtain ⟨y, hy, hdist⟩ := hcov (toR x) (by rwa [hnorm_toR])
    refine ⟨ofR y, Finset.mem_image_of_mem ofR hy, ?_⟩
    rw [← hnorm_toR, hsub_toR, hto_of]; exact hdist

private lemma norm_conjTranspose_toEuclideanLin_le_of_quarter_net {P' N : ℕ}
    (A : Matrix (Fin P') (Fin N) ℂ)
    {N₁ : Finset (EuclideanSpace ℂ (Fin P'))} {N₂ : Finset (EuclideanSpace ℂ (Fin N))}
    (hN₁_ball : ∀ u ∈ N₁, ‖u‖ ≤ 1)
    (hN₁_cov : ∀ u : EuclideanSpace ℂ (Fin P'), ‖u‖ ≤ 1 → ∃ u' ∈ N₁, ‖u - u'‖ < 1 / 4)
    (hN₂_cov : ∀ v : EuclideanSpace ℂ (Fin N), ‖v‖ ≤ 1 → ∃ v' ∈ N₂, ‖v - v'‖ < 1 / 4)
    {B : ℝ} (hB : 0 ≤ B)
    (hnet : ∀ u ∈ N₁, ∀ v ∈ N₂, ‖⟪u, A.toEuclideanLin v⟫_ℂ‖ ≤ B) :
    ∀ u : EuclideanSpace ℂ (Fin P'), ‖u‖ ≤ 1 → ‖Aᴴ.toEuclideanLin u‖ ≤ 2 * B := by
  let L : EuclideanSpace ℂ (Fin P') →L[ℂ] EuclideanSpace ℂ (Fin N) :=
    Aᴴ.toEuclideanLin.toContinuousLinearMap
  have hinner_adj (u : EuclideanSpace ℂ (Fin P')) (v : EuclideanSpace ℂ (Fin N)) :
      ⟪u, A.toEuclideanLin v⟫_ℂ = ⟪L u, v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change (A *ᵥ v.ofLp) ⬝ᵥ star u.ofLp = v.ofLp ⬝ᵥ star (Aᴴ *ᵥ u.ofLp)
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
      Finset.sum_mul, star_sum, star_mul, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hhalf : ‖L‖ ≤ B + (1 / 2 : ℝ) * ‖L‖ := by
    refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun u ↦ ?_
    by_cases hu0 : u = 0
    · simp only [hu0, map_zero, norm_zero, mul_zero]; positivity
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      set u₁ : EuclideanSpace ℂ (Fin P') := (‖u‖⁻¹ : ℂ) • u
      have hu₁_norm : ‖u₁‖ = 1 := by simp [u₁, norm_smul, inv_mul_cancel₀ hu_pos.ne']
      suffices hunit : ‖L u₁‖ ≤ B + (1 / 2 : ℝ) * ‖L‖ by
        have hscale : L u = (‖u‖ : ℂ) • L u₁ := by
          simp only [u₁, map_smul, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hu_pos.ne', Complex.ofReal_one, one_smul]
        rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hu_pos.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hunit hu_pos.le
      by_cases hLu0 : L u₁ = 0
      · rw [hLu0, norm_zero]; positivity
      · have hLu_pos : 0 < ‖L u₁‖ := norm_pos_iff.mpr hLu0
        set v₁ : EuclideanSpace ℂ (Fin N) := (‖L u₁‖⁻¹ : ℂ) • L u₁
        have hv₁_norm : ‖v₁‖ = 1 := by simp [v₁, norm_smul, inv_mul_cancel₀ hLu_pos.ne']
        have hinner_eq : ‖⟪L u₁, v₁⟫_ℂ‖ = ‖L u₁‖ := by
          rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, norm_inv,
            Complex.norm_real, Real.norm_of_nonneg hLu_pos.le, RCLike.ofReal_eq_complex_ofReal,
            ← Complex.ofReal_pow, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg _), sq, ← mul_assoc,
            inv_mul_cancel₀ hLu_pos.ne', one_mul]
        obtain ⟨u', hu', hdu⟩ := hN₁_cov u₁ hu₁_norm.le
        obtain ⟨v', hv', hdv⟩ := hN₂_cov v₁ hv₁_norm.le
        have hdecomp : ⟪L u₁, v₁⟫_ℂ =
            ⟪L u', v'⟫_ℂ + ⟪L (u₁ - u'), v₁⟫_ℂ + ⟪L u', v₁ - v'⟫_ℂ := by
          simp only [map_sub, inner_sub_left, inner_sub_right]; ring
        have ht1 : ‖⟪L u', v'⟫_ℂ‖ ≤ B := by rw [← hinner_adj]; exact hnet u' hu' v' hv'
        have ht2 : ‖⟪L (u₁ - u'), v₁⟫_ℂ‖ ≤ (1 / 4 : ℝ) * ‖L‖ := by
          calc ‖⟪L (u₁ - u'), v₁⟫_ℂ‖ ≤ ‖L (u₁ - u')‖ * ‖v₁‖ := norm_inner_le_norm _ _
            _ ≤ (‖L‖ * ‖u₁ - u'‖) * 1 := by
                rw [hv₁_norm]; exact mul_le_mul_of_nonneg_right (L.le_opNorm _) zero_le_one
            _ ≤ (1 / 4 : ℝ) * ‖L‖ := by rw [mul_one, mul_comm]; gcongr
        have ht3 : ‖⟪L u', v₁ - v'⟫_ℂ‖ ≤ (1 / 4 : ℝ) * ‖L‖ := by
          calc ‖⟪L u', v₁ - v'⟫_ℂ‖ ≤ ‖L u'‖ * ‖v₁ - v'‖ := norm_inner_le_norm _ _
            _ ≤ (‖L‖ * 1) * (1 / 4 : ℝ) :=
                mul_le_mul ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hN₁_ball u' hu')
                  (norm_nonneg _))) hdv.le (norm_nonneg _) (by positivity)
            _ = (1 / 4 : ℝ) * ‖L‖ := by ring
        rw [← hinner_eq, hdecomp]
        calc ‖⟪L u', v'⟫_ℂ + ⟪L (u₁ - u'), v₁⟫_ℂ + ⟪L u', v₁ - v'⟫_ℂ‖
            ≤ ‖⟪L u', v'⟫_ℂ + ⟪L (u₁ - u'), v₁⟫_ℂ‖ + ‖⟪L u', v₁ - v'⟫_ℂ‖ := norm_add_le _ _
          _ ≤ ‖⟪L u', v'⟫_ℂ‖ + ‖⟪L (u₁ - u'), v₁⟫_ℂ‖ + ‖⟪L u', v₁ - v'⟫_ℂ‖ :=
              add_le_add_left (norm_add_le _ _) _
          _ ≤ B + (1 / 2 : ℝ) * ‖L‖ := by linarith
  intro u hu
  calc ‖Aᴴ.toEuclideanLin u‖ = ‖L u‖ := rfl
    _ ≤ ‖L‖ * ‖u‖ := L.le_opNorm u
    _ ≤ (2 * B) * 1 := mul_le_mul (by linarith) hu (norm_nonneg _) (by positivity)
    _ = 2 * B := mul_one _

/-- Zero out the top-left `p × n` block of a `P' × N` entry table. -/
def maskTopLeft (p n P' N : ℕ) (Z : Fin P' → Fin N → ℂ) : Fin P' → Fin N → ℂ :=
  fun i j ↦ if i.val < p ∧ j.val < n then 0 else Z i j

/-- Definitional expansion of `ProbabilityTheory.maskTopLeft`. -/
theorem maskTopLeft_def (p n P' N : ℕ) (Z : Fin P' → Fin N → ℂ) :
    maskTopLeft p n P' N Z = fun i j ↦ if i.val < p ∧ j.val < n then 0 else Z i j := (rfl)

private lemma ae_rademacher_real_bound {N : ℕ} :
    ∀ᵐ z : ℂ ∂(rademacherMeasure N), z.im = 0 ∧ |z.re| ≤ (Real.sqrt N)⁻¹ := by
  have hsq_nn : 0 ≤ (Real.sqrt N)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let S : Set ℂ := {z : ℂ | z.im = 0 ∧ |z.re| ≤ (Real.sqrt N)⁻¹}
  have hSm : MeasurableSet S :=
    (isClosed_eq Complex.continuous_im continuous_const).measurableSet.inter
      (isClosed_le Complex.continuous_re.abs continuous_const).measurableSet
  rw [ae_iff, rademacherMeasure_def]
  have h1 (a : ℂ) (ha : a ∈ S) : Measure.dirac a Sᶜ = 0 := by
    rw [Measure.dirac_apply' _ hSm.compl]; simp [ha]
  have hp : (((Real.sqrt N : ℝ) : ℂ)⁻¹) ∈ S := by
    refine ⟨by rw [← Complex.ofReal_inv, Complex.ofReal_im], ?_⟩
    rw [← Complex.ofReal_inv, Complex.ofReal_re, abs_of_nonneg hsq_nn]
  have hm : (-(((Real.sqrt N : ℝ) : ℂ)⁻¹)) ∈ S := by
    refine ⟨by rw [Complex.neg_im, ← Complex.ofReal_inv, Complex.ofReal_im, neg_zero], ?_⟩
    rw [Complex.neg_re, abs_neg, ← Complex.ofReal_inv, Complex.ofReal_re, abs_of_nonneg hsq_nn]
  have hS : {z : ℂ | ¬(z.im = 0 ∧ |z.re| ≤ (Real.sqrt N)⁻¹)} = Sᶜ := rfl
  rw [hS]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    h1 _ hp, h1 _ hm, mul_zero, add_zero]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma prob_re_inner_maskTopLeft_gt_le {p n P' N : ℕ} (hN : 1 ≤ N)
    (ν_full : Fin P' → Fin N → Measure ℂ) [∀ i j, IsProbabilityMeasure (ν_full i j)]
    (hRad : ∀ (i : Fin P') (j : Fin N), ¬(i.val < p ∧ j.val < n) →
      ν_full i j = rademacherMeasure N)
    (u : EuclideanSpace ℂ (Fin P')) (v : EuclideanSpace ℂ (Fin N))
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) {s : ℝ} (hs : 0 < s) :
    let Q := Measure.pi (fun idx : Fin P' × Fin N ↦ ν_full idx.1 idx.2)
    Q.real {Z : Fin P' × Fin N → ℂ |
      s < (⟪u, (Matrix.of (maskTopLeft p n P' N (fun i j ↦ Z (i, j)))).toEuclideanLin v⟫_ℂ).re} ≤
      Real.exp (-(N : ℝ) * s ^ 2 / 2) := by
  intro Q
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c : Fin P' × Fin N → ℝ := fun idx ↦
    if idx.1.val < p ∧ idx.2.val < n then 0 else (star (u idx.1) * v idx.2).re
  let t : ℝ := (N : ℝ) * s
  have ht_pos : 0 < t := mul_pos hN_pos hs
  have hre_eq (Z : Fin P' × Fin N → ℂ)
      (hreal : ∀ idx : Fin P' × Fin N, ¬(idx.1.val < p ∧ idx.2.val < n) → (Z idx).im = 0) :
      (⟪u, (Matrix.of (maskTopLeft p n P' N (fun i j ↦ Z (i, j)))).toEuclideanLin v⟫_ℂ).re =
        ∑ idx : Fin P' × Fin N, c idx * (Z idx).re := by
    rw [inner_toEuclideanLin_eq_dot]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum,
      Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [maskTopLeft, c]
    by_cases htl : i.val < p ∧ j.val < n
    · simp [htl]
    · simp only [htl, ↓reduceIte]
      have hZ : Z (i, j) = ((Z (i, j)).re : ℂ) := Complex.ext rfl (by simp [hreal (i, j) htl])
      conv_lhs => rw [hZ]
      rw [show star (u i) * (((Z (i, j)).re : ℂ) * v j) =
        (((Z (i, j)).re : ℂ) * (star (u i) * v j)) by ring, Complex.re_ofReal_mul, mul_comm]
  have hae_coord : ∀ᵐ Z ∂Q, ∀ idx : Fin P' × Fin N,
      ¬(idx.1.val < p ∧ idx.2.val < n) → (Z idx).im = 0 ∧ |(Z idx).re| ≤ (Real.sqrt N)⁻¹ := by
    rw [ae_all_iff]; intro idx
    by_cases htl : idx.1.val < p ∧ idx.2.val < n
    · exact ae_of_all _ fun _ h ↦ (h htl).elim
    · have hmp := MeasureTheory.measurePreserving_eval
        (fun j : Fin P' × Fin N ↦ ν_full j.1 j.2) idx
      have h1 : ∀ᵐ z : ℂ ∂(ν_full idx.1 idx.2), z.im = 0 ∧ |z.re| ≤ (Real.sqrt N)⁻¹ := by
        rw [hRad idx.1 idx.2 htl]; exact ae_rademacher_real_bound
      filter_upwards [hmp.quasiMeasurePreserving.ae h1] with Z hZ _; exact hZ
  let g : Fin P' × Fin N → ℂ → ℝ := fun idx z ↦ Real.exp (t * c idx * z.re)
  have hg_cont (idx : Fin P' × Fin N) : Continuous (g idx) :=
    Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)
  have hprod_int : Integrable (fun Z : Fin P' × Fin N → ℂ ↦ ∏ idx, g idx (Z idx)) Q := by
    let B : ℝ := ∏ idx : Fin P' × Fin N, Real.exp (t * |c idx| * (Real.sqrt N)⁻¹)
    have hcont_prod : Continuous (fun Z : Fin P' × Fin N → ℂ ↦ ∏ idx, g idx (Z idx)) := by
      fun_prop
    refine (integrable_const B).mono' hcont_prod.aestronglyMeasurable ?_
    filter_upwards [hae_coord] with Z hZ
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)]
    refine prod_le_prod_nonneg Finset.univ (fun _ _ ↦ (Real.exp_pos _).le) fun idx _ ↦
      Real.exp_le_exp.mpr ?_
    by_cases htl : idx.1.val < p ∧ idx.2.val < n
    · have hc0 : c idx = 0 := ite_eq_left_iff.mpr fun h ↦ (h htl).elim
      simp [hc0]
    · have hab := (hZ idx htl).2
      calc t * c idx * (Z idx).re ≤ |t * c idx * (Z idx).re| := le_abs_self _
        _ = t * |c idx| * |(Z idx).re| := by rw [abs_mul, abs_mul, abs_of_pos ht_pos]
        _ ≤ t * |c idx| * (Real.sqrt N)⁻¹ := by gcongr
  have hprod_eq : ∫ Z, (∏ idx : Fin P' × Fin N, g idx (Z idx)) ∂Q =
      ∏ idx : Fin P' × Fin N, ∫ z, g idx z ∂(ν_full idx.1 idx.2) :=
    MeasureTheory.integral_fintype_prod_eq_prod _
  have hc_sum_sq : ∑ idx : Fin P' × Fin N, (c idx) ^ 2 ≤ 1 := by
    have hterm (idx : Fin P' × Fin N) : (c idx) ^ 2 ≤ ‖u idx.1‖ ^ 2 * ‖v idx.2‖ ^ 2 := by
      dsimp only [c]; split_ifs
      · rw [zero_pow two_ne_zero]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      · have h1 := Complex.abs_re_le_norm (star (u idx.1) * v idx.2)
        rw [norm_mul, norm_star] at h1
        simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc ∑ idx : Fin P' × Fin N, (c idx) ^ 2
        ≤ ∑ idx : Fin P' × Fin N, ‖u idx.1‖ ^ 2 * ‖v idx.2‖ ^ 2 :=
          Finset.sum_le_sum fun idx _ ↦ hterm idx
      _ = (∑ i : Fin P', ‖u i‖ ^ 2) * (∑ j : Fin N, ‖v j‖ ^ 2) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only; rw [Finset.mul_sum]
      _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      _ ≤ 1 := by
          have h1 : ‖u‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hu 2
          have h2 : ‖v‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hv 2
          nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]
  have hmgf_bound : ∫ Z, (∏ idx : Fin P' × Fin N, g idx (Z idx)) ∂Q ≤
      Real.exp (t ^ 2 / (2 * N)) := by
    rw [hprod_eq]
    have hfac (idx : Fin P' × Fin N) :
        ∫ z, g idx z ∂(ν_full idx.1 idx.2) ≤ Real.exp ((t * c idx) ^ 2 / (2 * N)) := by
      by_cases htl : idx.1.val < p ∧ idx.2.val < n
      · have hc0 : c idx = 0 := ite_eq_left_iff.mpr fun h ↦ (h htl).elim
        simp [g, hc0]
      · rw [hRad idx.1 idx.2 htl]; exact rademacherMeasure_mgf_le hN (t * c idx)
    calc ∏ idx : Fin P' × Fin N, ∫ z, g idx z ∂(ν_full idx.1 idx.2)
        ≤ ∏ idx : Fin P' × Fin N, Real.exp ((t * c idx) ^ 2 / (2 * N)) :=
          prod_le_prod_nonneg Finset.univ
            (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le) (fun idx _ ↦ hfac idx)
      _ = Real.exp ((t ^ 2 / (2 * N)) * ∑ idx : Fin P' × Fin N, (c idx) ^ 2) := by
          rw [← Real.exp_sum, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun idx _ ↦ by ring
      _ ≤ Real.exp (t ^ 2 / (2 * N)) := by
          simpa using Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc_sum_sq (by positivity))
  have hmarkov : Q.real {Z | Real.exp (t * s) ≤ ∏ idx, g idx (Z idx)} ≤
      Real.exp (-(N : ℝ) * s ^ 2 / 2) := by
    have h1 := (mul_meas_ge_le_integral_of_nonneg (μ := Q)
      (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      hprod_int (Real.exp (t * s))).trans hmgf_bound
    refine ((le_div_iff₀' (Real.exp_pos _)).mpr h1).trans_eq ?_
    rw [← Real.exp_sub]; congr 1; dsimp only [t]; field_simp [hN_pos.ne']; ring
  have hmeas_le : Q.real {Z : Fin P' × Fin N → ℂ |
      s < (⟪u, (Matrix.of (maskTopLeft p n P' N (fun i j ↦ Z (i, j)))).toEuclideanLin v⟫_ℂ).re} ≤
      Q.real {Z | Real.exp (t * s) ≤ ∏ idx, g idx (Z idx)} := by
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hae_coord] with Z hZ hlt
    rw [hre_eq Z (fun idx h ↦ (hZ idx h).1)] at hlt
    have hpe : ∏ idx, g idx (Z idx) = Real.exp (t * ∑ idx, c idx * (Z idx).re) := by
      dsimp only [g]; rw [← Real.exp_sum, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun idx _ ↦ by ring
    rw [hpe]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le ht_pos.le)
  exact hmeas_le.trans hmarkov

/-- High-probability operator-norm bound for a `P' × N` matrix whose entries outside the top-left
`p × n` block are independent `rademacherMeasure N`: with probability at least `1 / 2`,
`‖(maskTopLeft Z)ᴴ u‖ ≤ 16 √(γMax + 1)` for all unit vectors `u`. -/
theorem prob_maskTopLeft_opNorm_le_ge_half {p n P' N : ℕ} {γMax : ℝ}
    (hγMax : 0 < γMax) (hN : 2 ≤ N) (hγ_hi : (P' : ℝ) / N ≤ γMax)
    (ν_full : Fin P' → Fin N → Measure ℂ) [∀ i j, IsProbabilityMeasure (ν_full i j)]
    (hRad : ∀ (i : Fin P') (j : Fin N), ¬(i.val < p ∧ j.val < n) →
      ν_full i j = rademacherMeasure N) :
    let Q := Measure.pi (fun idx : Fin P' × Fin N ↦ ν_full idx.1 idx.2)
    (1 / 2 : ℝ) ≤ Q.real {Z : Fin P' × Fin N → ℂ |
      ∀ u : EuclideanSpace ℂ (Fin P'), ‖u‖ ≤ 1 →
        ‖(Matrix.of (maskTopLeft p n P' N (fun i j ↦ Z (i, j))))ᴴ.toEuclideanLin u‖ ≤
          16 * Real.sqrt (γMax + 1)} := by
  intro Q
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hP'_le : (P' : ℝ) ≤ γMax * N := (div_le_iff₀ hN_pos).mp hγ_hi
  obtain ⟨N₁, hN₁_card, hN₁_ball, hN₁_cov⟩ := exists_quarter_net_complex P'
  obtain ⟨N₂, hN₂_card, hN₂_ball, hN₂_cov⟩ := exists_quarter_net_complex N
  let s : ℝ := 4 * Real.sqrt (γMax + 1)
  have hs_pos : 0 < s := by positivity
  let ev (pair : EuclideanSpace ℂ (Fin P') × EuclideanSpace ℂ (Fin N)) :
      Set (Fin P' × Fin N → ℂ) :=
    {Z : Fin P' × Fin N → ℂ | 2 * s < ‖⟪pair.1,
      (Matrix.of (maskTopLeft p n P' N (fun i j ↦ Z (i, j)))).toEuclideanLin pair.2⟫_ℂ‖}
  let Bad : Set (Fin P' × Fin N → ℂ) := ⋃ pair ∈ N₁ ×ˢ N₂, ev pair
  have hgood_sub : Badᶜ ⊆ {Z : Fin P' × Fin N → ℂ |
      ∀ u : EuclideanSpace ℂ (Fin P'), ‖u‖ ≤ 1 →
        ‖(Matrix.of (maskTopLeft p n P' N (fun i j ↦ Z (i, j))))ᴴ.toEuclideanLin u‖ ≤
          16 * Real.sqrt (γMax + 1)} := by
    intro Z hZ u hu
    have hnet : ∀ u' ∈ N₁, ∀ v' ∈ N₂,
        ‖⟪u', (Matrix.of (maskTopLeft p n P' N (fun i j ↦ Z (i, j)))).toEuclideanLin v'⟫_ℂ‖ ≤
          2 * s := fun u' hu' v' hv' ↦ by
      by_contra hgt; push Not at hgt
      exact hZ (Set.mem_iUnion₂.mpr ⟨(u', v'), Finset.mem_product.mpr ⟨hu', hv'⟩, hgt⟩)
    have hbd := norm_conjTranspose_toEuclideanLin_le_of_quarter_net
      (Matrix.of (maskTopLeft p n P' N (fun i j ↦ Z (i, j))))
      hN₁_ball hN₁_cov hN₂_cov (by positivity) hnet u hu
    simpa only [show 2 * (2 * s) = 16 * Real.sqrt (γMax + 1) by dsimp only [s]; ring] using hbd
  have hBad_meas : MeasurableSet Bad := by
    refine Finset.measurableSet_biUnion _ fun pair _ ↦ ?_
    have hcont : Continuous (fun Z : Fin P' × Fin N → ℂ ↦
        ⟪pair.1, (Matrix.of (maskTopLeft p n P' N (fun i j ↦ Z (i, j)))).toEuclideanLin
          pair.2⟫_ℂ) := by
      have hrew : (fun Z : Fin P' × Fin N → ℂ ↦
          ⟪pair.1, (Matrix.of (maskTopLeft p n P' N (fun i j ↦ Z (i, j)))).toEuclideanLin
            pair.2⟫_ℂ) =
          fun Z ↦ ∑ i : Fin P', ∑ j : Fin N,
            star (pair.1 i) * (if i.val < p ∧ j.val < n then 0 else Z (i, j)) * pair.2 j := by
        ext Z; rw [inner_toEuclideanLin_eq_dot]
        simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.of_apply, maskTopLeft,
          Finset.mul_sum, mul_assoc]
      rw [hrew]
      have hterm (i : Fin P') (j : Fin N) : Continuous (fun Z : Fin P' × Fin N → ℂ ↦
          star (pair.1 i) * (if i.val < p ∧ j.val < n then 0 else Z (i, j)) * pair.2 j) := by
        split_ifs
        · exact continuous_const
        · exact (continuous_const.mul (continuous_apply (i, j))).mul continuous_const
      fun_prop
    exact (isOpen_lt continuous_const hcont.norm).measurableSet
  have hpair_le (pair : EuclideanSpace ℂ (Fin P') × EuclideanSpace ℂ (Fin N))
      (hpair : pair ∈ N₁ ×ˢ N₂) :
      Q.real (ev pair) ≤ 4 * Real.exp (-(N : ℝ) * s ^ 2 / 2) := by
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hpair
    let uVec : Fin 4 → EuclideanSpace ℂ (Fin P') :=
      ![pair.1, -pair.1, Complex.I • pair.1, (-Complex.I) • pair.1]
    have huVec_norm (k : Fin 4) : ‖uVec k‖ ≤ 1 := by
      fin_cases k <;> simp [uVec, norm_smul, hN₁_ball pair.1 hu]
    have hsub4 : ev pair ⊆
        ⋃ k ∈ (Finset.univ : Finset (Fin 4)), {Z : Fin P' × Fin N → ℂ |
          s < (⟪uVec k, (Matrix.of (maskTopLeft p n P' N (fun i j ↦ Z (i, j)))).toEuclideanLin
            pair.2⟫_ℂ).re} := by
      intro Z hZ
      set z : ℂ := ⟪pair.1,
        (Matrix.of (maskTopLeft p n P' N (fun i j ↦ Z (i, j)))).toEuclideanLin pair.2⟫_ℂ
      have hgt : 2 * s < |z.re| + |z.im| := lt_of_lt_of_le hZ (Complex.norm_le_abs_re_add_abs_im z)
      by_cases hre : s < |z.re|
      · rcases lt_or_ge z.re 0 with hneg | hpos
        · rw [abs_of_neg hneg] at hre
          exact Set.mem_iUnion₂.mpr ⟨1, Finset.mem_univ _,
            by simpa [uVec, inner_neg_left, z] using hre⟩
        · rw [abs_of_nonneg hpos] at hre
          exact Set.mem_iUnion₂.mpr ⟨0, Finset.mem_univ _, by simpa [uVec, z] using hre⟩
      · have him : s < |z.im| := by linarith
        rcases lt_or_ge z.im 0 with hneg | hpos
        · rw [abs_of_neg hneg] at him
          exact Set.mem_iUnion₂.mpr ⟨3, Finset.mem_univ _,
            by simpa [uVec, inner_smul_left, z] using him⟩
        · rw [abs_of_nonneg hpos] at him
          exact Set.mem_iUnion₂.mpr ⟨2, Finset.mem_univ _,
            by simpa [uVec, inner_smul_left, z] using him⟩
    refine (measureReal_le_sum_of_subset_biUnion hsub4).trans ?_
    calc ∑ k ∈ (Finset.univ : Finset (Fin 4)),
          Q.real {Z : Fin P' × Fin N → ℂ | s < (⟪uVec k, (Matrix.of (maskTopLeft p n P' N
            (fun i j ↦ Z (i, j)))).toEuclideanLin pair.2⟫_ℂ).re}
        ≤ ∑ _k ∈ (Finset.univ : Finset (Fin 4)), Real.exp (-(N : ℝ) * s ^ 2 / 2) :=
          Finset.sum_le_sum fun k _ ↦ prob_re_inner_maskTopLeft_gt_le hN1 ν_full hRad
            (uVec k) pair.2 (huVec_norm k) (hN₂_ball pair.2 hv) hs_pos
      _ = 4 * Real.exp (-(N : ℝ) * s ^ 2 / 2) := by simp
  have hBad_le : Q.real Bad ≤ 1 / 2 := by
    have hunion : Q.real Bad ≤ ∑ pair ∈ N₁ ×ˢ N₂, Q.real (ev pair) :=
      measureReal_le_sum_of_subset_biUnion (Set.Subset.refl _)
    have he1 : (64 / 27 : ℝ) ≤ Real.exp 1 := by
      have h1 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3) := by linarith [Real.add_one_le_exp (1 / 3 : ℝ)]
      have h3 := pow_le_pow_left₀ (by norm_num) h1 3
      rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num] at h3
      exact (by norm_num : (64 / 27 : ℝ) = (4 / 3) ^ 3).le.trans h3
    have hlog9 : Real.log 9 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 9)]
      have h3 : (64 / 27 : ℝ) ^ 3 ≤ Real.exp 3 := by
        rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) he1 3
      linarith [show (9 : ℝ) ≤ (64 / 27 : ℝ) ^ 3 by norm_num]
    have hcard_exp : ((N₁ ×ˢ N₂).card : ℝ) ≤ Real.exp (6 * (γMax + 1) * N) := by
      have hc1 : ((N₁ ×ˢ N₂).card : ℝ) ≤ (9 : ℝ) ^ (2 * P' + 2 * N) := by
        rw [Finset.card_product, Nat.cast_mul, pow_add]
        exact mul_le_mul (by exact_mod_cast hN₁_card) (by exact_mod_cast hN₂_card)
          (Nat.cast_nonneg _) (by positivity)
      refine hc1.trans ?_
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (9 : ℝ) ^ (2 * P' + 2 * N)), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have hsum : ((2 * P' + 2 * N : ℕ) : ℝ) ≤ 2 * (γMax + 1) * N := by push_cast; linarith
      exact (mul_le_mul hsum hlog9 (Real.log_nonneg (by norm_num)) (by positivity)).trans_eq
        (by ring)
    have hs_sq : -(N : ℝ) * s ^ 2 / 2 = -(8 * (γMax + 1) * N) := by
      dsimp only [s]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    have hexp4 : 4 * Real.exp (-4) ≤ 1 / 2 := by
      have h4 : (64 / 27 : ℝ) ^ 4 ≤ Real.exp 4 := by
        rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) he1 4
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 4)]
      linarith [show (8 : ℝ) ≤ (64 / 27 : ℝ) ^ 4 by norm_num]
    calc Q.real Bad
        ≤ ∑ pair ∈ N₁ ×ˢ N₂, 4 * Real.exp (-(N : ℝ) * s ^ 2 / 2) :=
          hunion.trans (Finset.sum_le_sum hpair_le)
      _ = ((N₁ ×ˢ N₂).card : ℝ) * (4 * Real.exp (-(N : ℝ) * s ^ 2 / 2)) := by simp
      _ ≤ Real.exp (6 * (γMax + 1) * N) * (4 * Real.exp (-(8 * (γMax + 1) * N))) := by
          rw [hs_sq]; exact mul_le_mul_of_nonneg_right hcard_exp (by positivity)
      _ = 4 * Real.exp (-(2 * (γMax + 1) * N)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ 4 * Real.exp (-4) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_four
          have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
          nlinarith
      _ ≤ 1 / 2 := hexp4
  have hcompl : Q.real Badᶜ = 1 - Q.real Bad := by rw [measureReal_compl hBad_meas, probReal_univ]
  exact (by linarith : (1 / 2 : ℝ) ≤ 1 - Q.real Bad).trans (hcompl ▸ measureReal_mono hgood_sub)

end RademacherNet

end ProbabilityTheory
