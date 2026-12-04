module

public import PaperLib.Analysis.HomogeneousHardy.HardySpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Order.Zorn
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Whitney Coverings and Smooth Partitions of Unity on $\mathbb{H}^n$

This module constructs smooth Korányi bump functions, a compactly supported radial mollifier
`PaperLib.CRHeisenberg.koranyiMollifier`, affine Euclidean representations of left/right
Heisenberg translations and Carnot dilations, a Zorn-based Whitney covering
`PaperLib.CRHeisenberg.WhitneyCover` for every open proper subset $\Omega \subsetneq \mathbb{H}^n$,
and a subordinate smooth partition of unity `PaperLib.CRHeisenberg.WhitneyCover.pou` whose rescaled
pullbacks have uniform Euclidean derivative bounds independent of $\Omega$ and the ball index.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.CRHeisenberg.koranyiBump`, `PaperLib.CRHeisenberg.koranyiMollifier`: smooth Korányi
  bump functions and normalized compactly supported radial mollifier in `SchwartzSpace n`.
- `PaperLib.CRHeisenberg.leftMulCLM`, `PaperLib.CRHeisenberg.rightMulCLM`,
  `PaperLib.CRHeisenberg.dilationCLM`: linear parts of left/right Heisenberg multiplication and
  anisotropic Carnot dilation in Euclidean coordinates.
- `PaperLib.CRHeisenberg.WhitneyCover`, `PaperLib.CRHeisenberg.WhitneyCover.pou`,
  `PaperLib.CRHeisenberg.WhitneyCover.rescaledPou`: Whitney covering structure and smooth
  subordinate partition of unity.

## Main results

- `PaperLib.CRHeisenberg.koranyiBump_contDiff`, `PaperLib.CRHeisenberg.koranyiBump_eq_one`,
  `PaperLib.CRHeisenberg.koranyiBump_eq_zero`, `PaperLib.CRHeisenberg.integral_koranyiMollifier`:
  smoothness, support, and unit-mass normalization of Korányi bumps and the mollifier.
- `PaperLib.CRHeisenberg.exists_whitneyCover`: existence of a countable Whitney covering with
  explicit overlap bounds `whitneyOverlapBound n` and `whitneyFiveOverlapBound n`.
- `PaperLib.CRHeisenberg.WhitneyCover.tsum_pou_eq_one`,
  `PaperLib.CRHeisenberg.WhitneyCover.pou_ge_on_ball`,
  `PaperLib.CRHeisenberg.WhitneyCover.exists_rescaledPou_deriv_bound`: partition-of-unity
  identities and uniform derivative bounds for rescaled pullbacks.

## References

- G. B. Folland and E. M. Stein, *Hardy Spaces on Homogeneous Groups*, Mathematical Notes **28**,
  Princeton University Press, Princeton, NJ, 1982, Chapter 1 & Chapter 3,
  `doi:10.1515/9780691222455`.
- E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Mathematical Series **43**, Princeton University Press, Princeton, NJ,
  1993, Chapter I §3.2 & Chapter III §2, `doi:10.1515/9781400883929`.
- R. R. Coifman and G. Weiss, *Analyse Harmonique Non-Commutative sur Certains Espaces
  Homogènes*, Lecture Notes in Mathematics **242**, Springer, Berlin, 1971,
  `doi:10.1007/bfb0058946`.

## Tags

Heisenberg group, Whitney covering, smooth partition of unity, Korányi bump, mollifier
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise SchwartzMap

namespace PaperLib.CRHeisenberg

/-! ### 1. Affine Representations of Heisenberg Operations in Euclidean Coordinates -/

section AffineHeisenberg

private def horizShearCLM {n : ℕ} (x₀ : CRHeisenberg n) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ 2 * ∑ j : Fin n,
        ((x₀.horiz j).im * v (coordIdxEquiv n (Sum.inl (Sum.inl j))) -
          (x₀.horiz j).re * v (coordIdxEquiv n (Sum.inl (Sum.inr j))))
      map_add' := fun u v ↦ by
        simp only [PiLp.add_apply, mul_add, mul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib]; ring
      map_smul' := fun c u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    (2 * koranyiNorm x₀) fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      let p : CRHeisenberg n := (euclidCoords n).symm v
      have hp_sum : 2 * ∑ j : Fin n,
          ((x₀.horiz j).im * v (coordIdxEquiv n (Sum.inl (Sum.inl j))) -
            (x₀.horiz j).re * v (coordIdxEquiv n (Sum.inl (Sum.inr j)))) =
          2 * (inner ℂ p.horiz x₀.horiz).im := by
        have hre : ∀ j : Fin n, (p.horiz j).re = v (coordIdxEquiv n (Sum.inl (Sum.inl j))) := by
          intro j
          rw [← coords_re, ← euclidCoords_apply, (euclidCoords n).apply_symm_apply]
        have him : ∀ j : Fin n, (p.horiz j).im = v (coordIdxEquiv n (Sum.inl (Sum.inr j))) := by
          intro j
          rw [← coords_im, ← euclidCoords_apply, (euclidCoords n).apply_symm_apply]
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [Complex.im_sum, Complex.mul_im, Pi.star_apply, Complex.star_def,
          Complex.conj_re, Complex.conj_im, hre, him]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [Real.norm_eq_abs, hp_sum, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
      have hp_norm : ‖p.horiz‖ ≤ ‖v‖ := le_of_sq_le_sq (by
        have hsq := norm_euclidCoords_sq p
        rw [(euclidCoords n).apply_symm_apply v] at hsq; nlinarith [sq_nonneg p.vert])
        (norm_nonneg _)
      have him : |(inner ℂ p.horiz x₀.horiz).im| ≤ koranyiNorm x₀ * ‖v‖ :=
        (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans
          ((mul_le_mul hp_norm (norm_horiz_le_koranyiNorm x₀) (norm_nonneg _)
            (norm_nonneg _)).trans_eq (mul_comm _ _)))
      linarith

/-- Linear part of left multiplication `u ↦ x₀ * u` in Euclidean coordinates. -/
def leftMulCLM {n : ℕ} (x₀ : CRHeisenberg n) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  ContinuousLinearMap.id ℝ _ +
    (horizShearCLM x₀).smulRight (EuclideanSpace.single (Fin.last (2 * n)) (1 : ℝ))

/-- Linear part of right multiplication `u ↦ u * x₀` in Euclidean coordinates. -/
def rightMulCLM {n : ℕ} (x₀ : CRHeisenberg n) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  ContinuousLinearMap.id ℝ _ -
    (horizShearCLM x₀).smulRight (EuclideanSpace.single (Fin.last (2 * n)) (1 : ℝ))

theorem euclidCoords_mul_left {n : ℕ} (x₀ u : CRHeisenberg n) :
    euclidCoords n (x₀ * u) = leftMulCLM x₀ (euclidCoords n u) + euclidCoords n x₀ := by
  ext i
  simp only [leftMulCLM, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply, euclidCoords_apply]
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | ⟨⟩
  · have hne : coordIdxEquiv n (Sum.inl (Sum.inl j)) ≠ Fin.last (2 * n) := by
      rw [← coordIdxEquiv_inr n]; intro he; cases (coordIdxEquiv n).injective he
    simp [hne, coords_re, add_comm]
  · have hne : coordIdxEquiv n (Sum.inl (Sum.inr j)) ≠ Fin.last (2 * n) := by
      rw [← coordIdxEquiv_inr n]; intro he; cases (coordIdxEquiv n).injective he
    simp [hne, coords_im, add_comm]
  · simp only [coordIdxEquiv_inr n, ite_true, mul_one]
    rw [← coordIdxEquiv_inr n, coords_vert, coords_vert, coords_vert, mul_vert]
    have hsh : horizShearCLM x₀ (euclidCoords n u) = 2 * (inner ℂ u.horiz x₀.horiz).im := by
      dsimp [horizShearCLM]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [Complex.im_sum, coords_re, coords_im, Pi.star_apply, Complex.star_def,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsh]; ring

theorem euclidCoords_mul_right {n : ℕ} (u x₀ : CRHeisenberg n) :
    euclidCoords n (u * x₀) = rightMulCLM x₀ (euclidCoords n u) + euclidCoords n x₀ := by
  ext i
  simp only [rightMulCLM, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, euclidCoords_apply]
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | ⟨⟩
  · have hne : coordIdxEquiv n (Sum.inl (Sum.inl j)) ≠ Fin.last (2 * n) := by
      rw [← coordIdxEquiv_inr n]; intro he; cases (coordIdxEquiv n).injective he
    simp [hne, coords_re]
  · have hne : coordIdxEquiv n (Sum.inl (Sum.inr j)) ≠ Fin.last (2 * n) := by
      rw [← coordIdxEquiv_inr n]; intro he; cases (coordIdxEquiv n).injective he
    simp [hne, coords_im]
  · simp only [coordIdxEquiv_inr n, ite_true, mul_one]
    rw [← coordIdxEquiv_inr n, coords_vert, coords_vert, coords_vert, mul_vert]
    have hsh : horizShearCLM x₀ (euclidCoords n u) = 2 * (inner ℂ u.horiz x₀.horiz).im := by
      dsimp [horizShearCLM]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [Complex.im_sum, coords_re, coords_im, Pi.star_apply, Complex.star_def,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hskew : (inner ℂ x₀.horiz u.horiz).im = -(inner ℂ u.horiz x₀.horiz).im := by
      rw [← inner_conj_symm, Complex.conj_im]
    rw [hsh, hskew]; ring

theorem norm_leftMulCLM_le {n : ℕ} (x₀ : CRHeisenberg n) :
    ‖leftMulCLM x₀‖ ≤ 2 * (1 + koranyiNorm x₀) := by
  have hshear : ‖horizShearCLM x₀‖ ≤ 2 * koranyiNorm x₀ :=
    LinearMap.mkContinuous_norm_le _ (mul_nonneg zero_le_two (koranyiNorm_nonneg x₀)) _
  have hsm : ‖(horizShearCLM x₀).smulRight (EuclideanSpace.single (Fin.last (2 * n)) (1 : ℝ))‖ ≤
      2 * koranyiNorm x₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg zero_le_two (koranyiNorm_nonneg x₀)) fun v ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, EuclideanSpace.single, PiLp.norm_single,
      norm_one, mul_one, Real.norm_eq_abs]
    exact ((horizShearCLM x₀).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hshear (norm_nonneg v))
  have h := (norm_add_le (ContinuousLinearMap.id ℝ _) _).trans
    (add_le_add ContinuousLinearMap.norm_id_le hsm)
  dsimp [leftMulCLM]; linarith

theorem norm_rightMulCLM_le {n : ℕ} (x₀ : CRHeisenberg n) :
    ‖rightMulCLM x₀‖ ≤ 2 * (1 + koranyiNorm x₀) := by
  have hshear : ‖horizShearCLM x₀‖ ≤ 2 * koranyiNorm x₀ :=
    LinearMap.mkContinuous_norm_le _ (mul_nonneg zero_le_two (koranyiNorm_nonneg x₀)) _
  have hsm : ‖(horizShearCLM x₀).smulRight (EuclideanSpace.single (Fin.last (2 * n)) (1 : ℝ))‖ ≤
      2 * koranyiNorm x₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg zero_le_two (koranyiNorm_nonneg x₀)) fun v ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, EuclideanSpace.single, PiLp.norm_single,
      norm_one, mul_one, Real.norm_eq_abs]
    exact ((horizShearCLM x₀).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hshear (norm_nonneg v))
  have h := (norm_sub_le (ContinuousLinearMap.id ℝ _) _).trans
    (add_le_add ContinuousLinearMap.norm_id_le hsm)
  dsimp [rightMulCLM]; linarith

/-- Diagonal linear map implementing Carnot dilation `dilation r` in Euclidean coordinates. -/
def dilationCLM (n : ℕ) (r : ℝ) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin (2 * n + 1) ↦
        r ^ coordHomogWeight n i * v i)
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c u ↦ by ext i; simp; ring }
    (max |r| (r ^ 2)) fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hM : 0 ≤ max |r| (r ^ 2) := le_trans (abs_nonneg r) (le_max_left _ _)
      refine le_of_sq_le_sq ?_ (mul_nonneg hM (norm_nonneg v))
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hwt : coordHomogWeight n i = 1 ∨ coordHomogWeight n i = 2 := by
        rw [show coordHomogWeight n i = if i = Fin.last (2 * n) then 2 else 1 from rfl]
        by_cases hi : i = Fin.last (2 * n)
        · right; simp [hi]
        · left; simp [hi]
      rcases hwt with h1 | h2
      · rw [h1, pow_one, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg r) (le_max_left _ _) 2
      · rw [h2]
        exact pow_le_pow_left₀ (sq_nonneg r) (le_max_right _ _) 2

theorem dilationCLM_apply {n : ℕ} (r : ℝ) (v : EuclideanSpace ℝ (Fin (2 * n + 1)))
    (i : Fin (2 * n + 1)) :
    dilationCLM n r v i = r ^ coordHomogWeight n i * v i := by
  unfold dilationCLM
  rfl

theorem euclidCoords_dilation {n : ℕ} (r : ℝ) (u : CRHeisenberg n) :
    euclidCoords n (dilation r u) = dilationCLM n r (euclidCoords n u) := by
  ext i
  rw [euclidCoords_apply, dilationCLM_apply, euclidCoords_apply]
  rw [show coordHomogWeight n i = if i = Fin.last (2 * n) then 2 else 1 from rfl]
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | u'
  · have hne : coordIdxEquiv n (Sum.inl (Sum.inl j)) ≠ Fin.last (2 * n) := by
      rw [← coordIdxEquiv_inr n]; intro he; cases (coordIdxEquiv n).injective he
    simp [hne, coords_re, dilation_horiz, Complex.real_smul]
  · have hne : coordIdxEquiv n (Sum.inl (Sum.inr j)) ≠ Fin.last (2 * n) := by
      rw [← coordIdxEquiv_inr n]; intro he; cases (coordIdxEquiv n).injective he
    simp [hne, coords_im, dilation_horiz, Complex.real_smul]
  · cases u'
    simp only [coordIdxEquiv_inr, ↓reduceIte]
    rw [← coordIdxEquiv_inr, coords_vert, coords_vert, dilation_vert]

theorem norm_dilationCLM_le (n : ℕ) (r : ℝ) :
    ‖dilationCLM n r‖ ≤ max |r| (r ^ 2) :=
  LinearMap.mkContinuous_norm_le _ (le_trans (abs_nonneg r) (le_max_left _ _)) _

end AffineHeisenberg

/-! ### 2. Smooth Korányi Bumps and Compactly Supported Radial Mollifier -/

section KoranyiBump

private def koranyiFourthEuclid (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  (∑ j : Fin n,
    (v (coordIdxEquiv n (Sum.inl (Sum.inl j))) ^ 2 +
      v (coordIdxEquiv n (Sum.inl (Sum.inr j))) ^ 2)) ^ 2 +
    v (coordIdxEquiv n (Sum.inr ())) ^ 2

private lemma koranyiFourthEuclid_eq (n : ℕ) (u : CRHeisenberg n) :
    koranyiFourthEuclid n (euclidCoords n u) = koranyiNorm u ^ 4 := by
  rw [show koranyiNorm u ^ 4 = (koranyiNorm u ^ 2) ^ 2 by ring,
    koranyiNorm_def, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    show ‖u.horiz‖ ^ 4 = (‖u.horiz‖ ^ 2) ^ 2 by ring, EuclideanSpace.norm_sq_eq]
  unfold koranyiFourthEuclid
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [euclidCoords_apply, euclidCoords_apply, coords_re, coords_im,
      Complex.sq_norm, Complex.normSq_apply, sq, sq]
  · rw [euclidCoords_apply, coords_vert]

private lemma contDiff_koranyiFourthEuclid (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (koranyiFourthEuclid n) := by
  unfold koranyiFourthEuclid
  have hcoord : ∀ i : Fin (2 * n + 1),
      ContDiff ℝ (⊤ : ℕ∞) (fun v : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ v i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine ContDiff.add (ContDiff.pow (ContDiff.sum fun j _ ↦ ?_) 2)
    ((hcoord _).pow 2)
  exact ((hcoord _).pow 2).add ((hcoord _).pow 2)

/-- Smooth Korányi bump function on `CRHeisenberg n` equal to `1` for `koranyiNorm u ≤ rIn` and
`0` for `rOut ≤ koranyiNorm u`. -/
def koranyiBump (n : ℕ) {rIn rOut : ℝ} (hrIn : 0 < rIn) (hOut : rIn < rOut)
    (u : CRHeisenberg n) : ℝ :=
  let b : ContDiffBump (0 : ℝ) :=
    ⟨rIn ^ 4, rOut ^ 4, pow_pos hrIn 4, pow_lt_pow_left₀ hOut hrIn.le (by norm_num)⟩
  b (koranyiFourthEuclid n (euclidCoords n u))

theorem koranyiBump_nonneg (n : ℕ) {rIn rOut : ℝ} (hrIn : 0 < rIn) (hOut : rIn < rOut)
    (u : CRHeisenberg n) : 0 ≤ koranyiBump n hrIn hOut u :=
  ContDiffBump.nonneg _

theorem koranyiBump_le_one (n : ℕ) {rIn rOut : ℝ} (hrIn : 0 < rIn) (hOut : rIn < rOut)
    (u : CRHeisenberg n) : koranyiBump n hrIn hOut u ≤ 1 :=
  ContDiffBump.le_one _

theorem koranyiBump_eq_one (n : ℕ) {rIn rOut : ℝ} (hrIn : 0 < rIn) (hOut : rIn < rOut)
    {u : CRHeisenberg n} (hu : koranyiNorm u ≤ rIn) :
    koranyiBump n hrIn hOut u = 1 := by
  unfold koranyiBump
  dsimp only
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, koranyiFourthEuclid_eq,
    Real.norm_of_nonneg (pow_nonneg (koranyiNorm_nonneg u) 4)]
  exact pow_le_pow_left₀ (koranyiNorm_nonneg u) hu 4

theorem koranyiBump_eq_zero (n : ℕ) {rIn rOut : ℝ} (hrIn : 0 < rIn) (hOut : rIn < rOut)
    {u : CRHeisenberg n} (hu : rOut ≤ koranyiNorm u) :
    koranyiBump n hrIn hOut u = 0 := by
  unfold koranyiBump
  dsimp only
  apply ContDiffBump.zero_of_le_dist
  rw [dist_zero_right, koranyiFourthEuclid_eq,
    Real.norm_of_nonneg (pow_nonneg (koranyiNorm_nonneg u) 4)]
  exact pow_le_pow_left₀ (by linarith) hu 4

theorem koranyiBump_contDiff (n : ℕ) {rIn rOut : ℝ} (hrIn : 0 < rIn) (hOut : rIn < rOut) :
    ContDiff ℝ (⊤ : ℕ∞) (koranyiBump n hrIn hOut ∘ (euclidCoords n).symm) := by
  let b : ContDiffBump (0 : ℝ) :=
    ⟨rIn ^ 4, rOut ^ 4, pow_pos hrIn 4, pow_lt_pow_left₀ hOut hrIn.le (by norm_num)⟩
  have heq : koranyiBump n hrIn hOut ∘ (euclidCoords n).symm =
      (b : ℝ → ℝ) ∘ koranyiFourthEuclid n := by
    funext v
    change b (koranyiFourthEuclid n (euclidCoords n ((euclidCoords n).symm v))) = _
    rw [(euclidCoords n).apply_symm_apply]
    rfl
  rw [heq]
  exact b.contDiff.comp (contDiff_koranyiFourthEuclid n)

theorem koranyiBump_hasCompactSupport (n : ℕ) {rIn rOut : ℝ} (hrIn : 0 < rIn)
    (hOut : rIn < rOut) :
    HasCompactSupport (koranyiBump n hrIn hOut ∘ (euclidCoords n).symm) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) ((1 + rOut) ^ 2)) ?_
  intro v hv
  rw [Function.mem_support, Function.comp_apply] at hv
  rw [Metric.mem_closedBall, dist_zero_right]
  let u := (euclidCoords n).symm v
  have hK : koranyiNorm u < rOut := by
    by_contra hge
    exact hv (koranyiBump_eq_zero n hrIn hOut (not_lt.mp hge))
  have hv_eq : v = euclidCoords n u := ((euclidCoords n).apply_symm_apply v).symm
  rw [hv_eq]
  exact (norm_euclidCoords_le_sq_one_add_koranyiNorm u).trans
    (pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg u]) (by linarith) 2)

/-- Build a `SchwartzSpace n` element from a smooth compactly supported function in Euclidean
coordinates. -/
def schwartzOfContDiffCompact {n : ℕ} (f : CRHeisenberg n → ℂ)
    (hcd : ContDiff ℝ (⊤ : ℕ∞) (f ∘ (euclidCoords n).symm))
    (hsupp : HasCompactSupport (f ∘ (euclidCoords n).symm)) : SchwartzSpace n :=
  { toFun := f ∘ (euclidCoords n).symm
    smooth' := hcd
    decay' := fun k m ↦ by
      have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
          ‖v‖ ^ k * ‖iteratedFDeriv ℝ m (f ∘ (euclidCoords n).symm) v‖) :=
        (continuous_norm.pow k).mul
          ((hcd.continuous_iteratedFDeriv (m := m) (by simp)).norm)
      have htsupp : HasCompactSupport (fun v ↦
          ‖v‖ ^ k * ‖iteratedFDeriv ℝ m (f ∘ (euclidCoords n).symm) v‖) := by
        refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
        intro v hv
        rw [Function.mem_support] at hv
        have hne : iteratedFDeriv ℝ m (f ∘ (euclidCoords n).symm) v ≠ 0 := by
          intro h0; exact hv (by simp [h0])
        exact support_iteratedFDeriv_subset m hne
      obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support htsupp
      refine ⟨C, fun v ↦ ?_⟩
      have hnn : 0 ≤ ‖v‖ ^ k * ‖iteratedFDeriv ℝ m (f ∘ (euclidCoords n).symm) v‖ := by positivity
      simpa [Real.norm_of_nonneg hnn] using hC v }

@[simp]
theorem schwartzEval_schwartzOfContDiffCompact {n : ℕ} (f : CRHeisenberg n → ℂ)
    (hcd : ContDiff ℝ (⊤ : ℕ∞) (f ∘ (euclidCoords n).symm))
    (hsupp : HasCompactSupport (f ∘ (euclidCoords n).symm)) (u : CRHeisenberg n) :
    schwartzEval (schwartzOfContDiffCompact f hcd hsupp) u = f u := by
  rw [schwartzEval_def]
  change (f ∘ (euclidCoords n).symm) (euclidCoords n u) = f u
  rw [Function.comp_apply, (euclidCoords n).symm_apply_apply]

private def rawMollifier (n : ℕ) (u : CRHeisenberg n) : ℝ :=
  koranyiBump n (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) u

private lemma rawMollifier_integrable (n : ℕ) :
    Integrable (rawMollifier n) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  have hcomp : rawMollifier n =
      (rawMollifier n ∘ (euclidCoords n).symm) ∘ euclidCoords n := by
    funext u
    exact congrArg (rawMollifier n) ((euclidCoords n).symm_apply_apply u).symm
  rw [hcomp]
  have hcont : Continuous ((rawMollifier n ∘ (euclidCoords n).symm) ∘ euclidCoords n) :=
    ((koranyiBump_contDiff n (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).continuous).comp (euclidCoords n).continuous
  have hsupp : HasCompactSupport ((rawMollifier n ∘ (euclidCoords n).symm) ∘ euclidCoords n) :=
    (koranyiBump_hasCompactSupport n (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp_homeomorph (euclidCoords n)
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma integral_rawMollifier_pos (n : ℕ) :
    0 < ∫ u : CRHeisenberg n, rawMollifier n u ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let B : Set (CRHeisenberg n) := Metric.ball (1 : CRHeisenberg n) (1 / 2)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_pos : 0 < μ B := Metric.isOpen_ball.measure_pos _ ⟨1, Metric.mem_ball_self (by norm_num)⟩
  have hB_lt : μ B < ⊤ :=
    (measure_mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num)))).trans_lt
      (haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top
  have hlo : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrableOn_const hB_lt.ne).integrable_indicator hB_meas
  have hle : ∀ u, B.indicator (fun _ ↦ (1 : ℝ)) u ≤ rawMollifier n u := fun u ↦ by
    by_cases hu : u ∈ B
    · rw [Set.indicator_of_mem hu]
      have hK : koranyiNorm u ≤ 1 / 2 := by
        have hlt : koranyiNorm u < 1 / 2 := by simpa [B, Metric.mem_ball, dist_one_right] using hu
        exact hlt.le
      rw [rawMollifier, koranyiBump_eq_one n (by norm_num) (by norm_num) hK]
    · rw [Set.indicator_of_notMem hu]
      exact koranyiBump_nonneg n (by norm_num) (by norm_num) u
  have hint := integral_mono hlo (rawMollifier_integrable n) hle
  rw [integral_indicator_const (1 : ℝ) hB_meas, smul_eq_mul, mul_one, measureReal_def] at hint
  exact (ENNReal.toReal_pos hB_pos.ne' hB_lt.ne).trans_le hint

private def mollifierNormConst (n : ℕ) : ℝ :=
  (∫ u : CRHeisenberg n, rawMollifier n u ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))⁻¹

/-- Normalized nonnegative radial mollifier $\Phi \in \mathcal{S}(\mathbb{H}^n)$ supported in
`Metric.ball 1 1` with unit Haar integral. -/
def koranyiMollifier (n : ℕ) : SchwartzSpace n :=
  schwartzOfContDiffCompact
    (fun u ↦ Complex.ofRealCLM (mollifierNormConst n * rawMollifier n u))
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (koranyiBump_contDiff n (by norm_num) (by norm_num))))
    (by
      refine (koranyiBump_hasCompactSupport n (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mono ?_
      intro v hv
      rw [Function.mem_support, Function.comp_apply] at hv ⊢
      intro h0
      apply hv
      have h0' : rawMollifier n ((euclidCoords n).symm v) = 0 := h0
      rw [h0', mul_zero, map_zero])

theorem koranyiMollifier_real_nonneg (n : ℕ) (u : CRHeisenberg n) :
    0 ≤ (schwartzEval (koranyiMollifier n) u).re ∧
      (schwartzEval (koranyiMollifier n) u).im = 0 := by
  unfold koranyiMollifier
  rw [schwartzEval_schwartzOfContDiffCompact]
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact mul_nonneg (inv_nonneg.mpr (integral_rawMollifier_pos n).le)
    (koranyiBump_nonneg n (by norm_num) (by norm_num) u)

theorem koranyiMollifier_eq_zero_of_one_le (n : ℕ) {u : CRHeisenberg n} (hu : 1 ≤ koranyiNorm u) :
    schwartzEval (koranyiMollifier n) u = 0 := by
  unfold koranyiMollifier
  rw [schwartzEval_schwartzOfContDiffCompact]
  have h0 : rawMollifier n u = 0 :=
    koranyiBump_eq_zero n (by norm_num) (by norm_num) hu
  simp [h0]

theorem integral_koranyiMollifier (n : ℕ) :
    ∫ u : CRHeisenberg n, schwartzEval (koranyiMollifier n) u
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = 1 := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hfun : (fun u ↦ schwartzEval (koranyiMollifier n) u) =
      fun u ↦ Complex.ofRealCLM (mollifierNormConst n * rawMollifier n u) :=
    funext fun u ↦ by
      unfold koranyiMollifier
      rw [schwartzEval_schwartzOfContDiffCompact]
  change ∫ u : CRHeisenberg n, schwartzEval (koranyiMollifier n) u ∂μ = 1
  rw [hfun, Complex.ofRealCLM.integral_comp_comm
    ((rawMollifier_integrable n).const_mul (mollifierNormConst n)),
    integral_const_mul, mollifierNormConst,
    inv_mul_cancel₀ (integral_rawMollifier_pos n).ne']
  rfl

end KoranyiBump

/-! ### 3. Whitney Covering of Open Proper Subsets of $\mathbb{H}^n$ -/

section WhitneyCovering

/-- Explicit overlap bound $M_0(n) = 75^Q$ for $3r$-dilated Whitney balls on `CRHeisenberg n`. -/
def whitneyOverlapBound (n : ℕ) : ℕ := 75 ^ homogDim n

/-- Explicit overlap bound $M_1(n) = 80^Q$ for $5r$-dilated Whitney balls containing a point. -/
def whitneyFiveOverlapBound (n : ℕ) : ℕ := 80 ^ homogDim n

theorem whitneyOverlapBound_pos (n : ℕ) : 0 < whitneyOverlapBound n :=
  pow_pos (by norm_num) _

theorem whitneyFiveOverlapBound_pos (n : ℕ) : 0 < whitneyFiveOverlapBound n :=
  pow_pos (by norm_num) _

/-- A Whitney covering of an open proper subset $\Omega \subsetneq \mathbb{H}^n$ with
$r_i = \frac{1}{10}\,\mathrm{dist}(x_i, \Omega^c)$, pairwise disjoint $r_i / 4$-cores, and
explicit bounded overlap constants. -/
structure WhitneyCover (n : ℕ) (Ω : Set (CRHeisenberg n)) where
  /-- Countable index type of the Whitney balls. -/
  idx : Type
  /-- Countability of `idx`. -/
  countable_idx : Countable idx
  /-- Centers of the Whitney balls. -/
  center : idx → CRHeisenberg n
  /-- Radii of the Whitney balls. -/
  radius : idx → ℝ
  /-- Every center lies in $\Omega$. -/
  center_mem : ∀ i, center i ∈ Ω
  /-- Every radius equals $\frac{1}{10}\,\mathrm{dist}(x_i, \Omega^c)$. -/
  radius_eq : ∀ i, radius i = Metric.infDist (center i) Ωᶜ / 10
  /-- Every radius is strictly positive. -/
  radius_pos : ∀ i, 0 < radius i
  /-- The balls $B(x_i, r_i)$ cover $\Omega$. -/
  cover : Ω ⊆ ⋃ i, Metric.ball (center i) (radius i)
  /-- The enlarged balls $B(x_i, 4 r_i)$ lie inside $\Omega$. -/
  ball_four_subset : ∀ i, Metric.ball (center i) (4 * radius i) ⊆ Ω
  /-- Each ball has a complement witness within distance $11 r_i$. -/
  exists_compl_near : ∀ i, ∃ x_star ∉ Ω, dist (center i) x_star < 11 * radius i
  /-- Shrunken balls $B(x_i, r_i / 4)$ are pairwise disjoint. -/
  disjoint_cores : Pairwise (Disjoint on fun i ↦ Metric.ball (center i) (radius i / 4))
  /-- Intersecting $3r$-balls have comparable radii. -/
  radius_comparable : ∀ i j,
    (Metric.ball (center i) (3 * radius i) ∩ Metric.ball (center j) (3 * radius j)).Nonempty →
      (7 / 13 : ℝ) * radius i < radius j ∧ radius j < (13 / 7 : ℝ) * radius i
  /-- Bounded overlap of $3r$-balls with explicit constant `whitneyOverlapBound n`. -/
  overlap_three_finite : ∀ i,
    {j : idx | (Metric.ball (center i) (3 * radius i) ∩
      Metric.ball (center j) (3 * radius j)).Nonempty}.Finite
  /-- Cardinality bound on $3r$-overlaps. -/
  overlap_three_card_le : ∀ i,
    (overlap_three_finite i).toFinset.card ≤ whitneyOverlapBound n
  /-- Bounded overlap of $5r$-balls at any point of $\Omega$. -/
  overlap_five_finite : ∀ x ∈ Ω,
    {j : idx | x ∈ Metric.ball (center j) (5 * radius j)}.Finite
  /-- Cardinality bound on $5r$-overlaps. -/
  overlap_five_card_le : ∀ x (hx : x ∈ Ω),
    (overlap_five_finite x hx).toFinset.card ≤ whitneyFiveOverlapBound n

attribute [instance] WhitneyCover.countable_idx

private lemma ball_subset_open_of_infDist {n : ℕ} {Ω : Set (CRHeisenberg n)}
    {x : CRHeisenberg n} {c : ℝ} (hc : c < 1) :
    Metric.ball x (c * Metric.infDist x Ωᶜ) ⊆ Ω := by
  intro y hy
  by_contra hyc
  have hle : Metric.infDist x Ωᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hyc
  have hlt : dist y x < c * Metric.infDist x Ωᶜ := hy
  rw [dist_comm] at hlt
  have hnn : 0 ≤ Metric.infDist x Ωᶜ := Metric.infDist_nonneg
  nlinarith

private lemma exists_compl_dist_lt {n : ℕ} {Ω : Set (CRHeisenberg n)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ωᶜ.Nonempty) {x : CRHeisenberg n} (hx : x ∈ Ω) :
    ∃ x_star ∉ Ω, dist x x_star < 11 * (Metric.infDist x Ωᶜ / 10) := by
  have hpos : 0 < Metric.infDist x Ωᶜ := by
    rw [← Metric.infDist_pos_iff_notMem_closure hΩ_ne, hΩ_open.isClosed_compl.closure_eq]
    exact not_not.mpr hx
  have hlt : Metric.infDist x Ωᶜ < 11 * (Metric.infDist x Ωᶜ / 10) := by linarith
  have hne : (Metric.ball x (11 * (Metric.infDist x Ωᶜ / 10)) ∩ Ωᶜ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hge : 11 * (Metric.infDist x Ωᶜ / 10) ≤ Metric.infDist x Ωᶜ := by
      rw [Metric.le_infDist hΩ_ne]
      intro y hy
      by_contra hlt'
      have hyb : y ∈ Metric.ball x (11 * (Metric.infDist x Ωᶜ / 10)) := by
        rw [Metric.mem_ball, dist_comm]; exact not_le.mp hlt'
      exact Set.eq_empty_iff_forall_notMem.mp hemp y ⟨hyb, hy⟩
    linarith
  rcases hne with ⟨x_star, hxb, hxnc⟩
  exact ⟨x_star, hxnc, by rwa [Metric.mem_ball, dist_comm] at hxb⟩

private lemma card_disjoint_balls_le {n : ℕ} {ι : Type*} (S : Finset ι)
    (c : ι → CRHeisenberg n) (r : ι → ℝ) {x₀ : CRHeisenberg n} {R r_min : ℝ}
    (hR : 0 < R) (hr_min : 0 < r_min)
    (hr_ge : ∀ i ∈ S, r_min ≤ r i)
    (hsub : ∀ i ∈ S, Metric.ball (c i) (r i) ⊆ Metric.ball x₀ R)
    (hdisj : (S : Set ι).PairwiseDisjoint (fun i ↦ Metric.ball (c i) (r i))) :
    (S.card : ℝ) ≤ (R / r_min) ^ homogDim n := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let V₁ : ℝ≥0∞ := μ (Metric.ball (1 : CRHeisenberg n) 1)
  have hV₁_pos : 0 < V₁ := Metric.isOpen_ball.measure_pos _ ⟨1, Metric.mem_ball_self zero_lt_one⟩
  have hV₁_ne : V₁ ≠ ⊤ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top).ne
  have hV₁_real_pos : 0 < V₁.toReal := ENNReal.toReal_pos hV₁_pos.ne' hV₁_ne
  have hsum_le : ∑ i ∈ S, μ (Metric.ball (c i) (r i)) ≤ μ (Metric.ball x₀ R) := by
    rw [← measure_biUnion_finset hdisj (fun i _ ↦ Metric.isOpen_ball.measurableSet)]
    exact measure_mono (Set.iUnion₂_subset hsub)
  have hterm_ge : ∀ i ∈ S, ENNReal.ofReal (r_min ^ homogDim n) * V₁ ≤
      μ (Metric.ball (c i) (r i)) := fun i hi ↦ by
    have hri : 0 < r i := hr_min.trans_le (hr_ge i hi)
    rw [haarMeasure_ball (c i) hri]
    gcongr
    exact hr_ge i hi
  have hcard_enn : (S.card : ℝ≥0∞) * (ENNReal.ofReal (r_min ^ homogDim n) * V₁) ≤
      ENNReal.ofReal (R ^ homogDim n) * V₁ := by
    calc (S.card : ℝ≥0∞) * (ENNReal.ofReal (r_min ^ homogDim n) * V₁)
        = ∑ _i ∈ S, ENNReal.ofReal (r_min ^ homogDim n) * V₁ := by simp
      _ ≤ ∑ i ∈ S, μ (Metric.ball (c i) (r i)) := Finset.sum_le_sum hterm_ge
      _ ≤ μ (Metric.ball x₀ R) := hsum_le
      _ = ENNReal.ofReal (R ^ homogDim n) * V₁ := haarMeasure_ball x₀ hR
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV₁_ne) hcard_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hr_min.le _),
    ENNReal.toReal_ofReal (pow_nonneg hR.le _)] at hreal
  have hdiv : (S.card : ℝ) * r_min ^ homogDim n ≤ R ^ homogDim n := by
    nlinarith [hV₁_real_pos]
  rw [div_pow, le_div_iff₀ (pow_pos hr_min _)]
  exact hdiv

/-- Existence of a Whitney covering for every open proper subset
$\Omega \subsetneq \mathbb{H}^n$. -/
theorem exists_whitneyCover (n : ℕ) {Ω : Set (CRHeisenberg n)}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ωᶜ.Nonempty) :
    Nonempty (WhitneyCover n Ω) := by
  let ρ : CRHeisenberg n → ℝ := fun x ↦ Metric.infDist x Ωᶜ / 10
  have hρ_pos : ∀ x ∈ Ω, 0 < ρ x := fun x hx ↦ by
    dsimp [ρ]
    have hpos : 0 < Metric.infDist x Ωᶜ := by
      rw [← Metric.infDist_pos_iff_notMem_closure hΩ_ne, hΩ_open.isClosed_compl.closure_eq]
      exact not_not.mpr hx
    linarith
  have hρ_lip : ∀ x y : CRHeisenberg n, |ρ x - ρ y| ≤ dist x y / 10 := fun x y ↦ by
    dsimp [ρ]
    rw [abs_le]
    have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Ωᶜ)
    have h2 := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := Ωᶜ)
    rw [dist_comm] at h2
    constructor <;> linarith
  -- Apply Zorn's lemma to sets `S ⊆ Ω` with pairwise disjoint `ρ(x)/4`-balls.
  let P : Set (Set (CRHeisenberg n)) :=
    {S | S ⊆ Ω ∧ S.PairwiseDisjoint (fun x ↦ Metric.ball x (ρ x / 4))}
  have hzorn : ∃ S, Maximal (· ∈ P) S := by
    refine zorn_subset P fun c hc hchain ↦ ?_
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun S hS ↦ (hc hS).1, ?_⟩,
      fun S hS ↦ Set.subset_sUnion_of_mem hS⟩
    intro x hx y hy hxy
    rcases Set.mem_sUnion.mp hx with ⟨Sx, hSx, hxS⟩
    rcases Set.mem_sUnion.mp hy with ⟨Sy, hSy, hyS⟩
    rcases hchain.total hSx hSy with hle | hle
    · exact (hc hSy).2 (hle hxS) hyS hxy
    · exact (hc hSx).2 hxS (hle hyS) hxy
  rcases hzorn with ⟨S, hS_mem, hS_max⟩
  have hS_sub : S ⊆ Ω := hS_mem.1
  have hS_disj : S.PairwiseDisjoint (fun x ↦ Metric.ball x (ρ x / 4)) := hS_mem.2
  have hsep : TopologicalSpace.SeparableSpace (CRHeisenberg n) :=
    (euclidCoords n).symm.surjective.denseRange.separableSpace (euclidCoords n).symm.continuous
  have hS_count : S.Countable :=
    @Set.PairwiseDisjoint.countable_of_isOpen (CRHeisenberg n) _ hsep _ _ _ hS_disj
      (fun _ _ ↦ Metric.isOpen_ball) fun x hx ↦
        ⟨x, Metric.mem_ball_self (by linarith [hρ_pos x (hS_sub hx)])⟩
  have hcover : Ω ⊆ ⋃ i : S, Metric.ball i.1 (ρ i.1) := by
    intro y hy
    by_cases hyS : y ∈ S
    · exact Set.mem_iUnion.mpr ⟨⟨y, hyS⟩, Metric.mem_ball_self (hρ_pos y hy)⟩
    · have hnot : ¬ (insert y S ∈ P) := fun hins ↦
        hyS (hS_max hins (Set.subset_insert y S) (Set.mem_insert y S))
      have hsub_ins : insert y S ⊆ Ω := Set.insert_subset hy hS_sub
      have hex : ∃ x ∈ S, ¬ Disjoint (Metric.ball y (ρ y / 4)) (Metric.ball x (ρ x / 4)) := by
        by_contra hall
        push Not at hall
        refine hnot ⟨hsub_ins, ?_⟩
        intro a ha b hb hab
        rcases Set.mem_insert_iff.mp ha with rfl | haS <;>
          rcases Set.mem_insert_iff.mp hb with rfl | hbS
        · exact (hab rfl).elim
        · exact hall b hbS
        · exact (hall a haS).symm
        · exact hS_disj haS hbS hab
      rcases hex with ⟨x, hxS, hnd⟩
      rw [Set.not_disjoint_iff] at hnd
      rcases hnd with ⟨z, hzy, hzx⟩
      have hdist : dist y x < ρ y / 4 + ρ x / 4 :=
        (dist_triangle y z x).trans_lt (add_lt_add (by rwa [dist_comm]) hzx)
      have hlip := (abs_le.mp (hρ_lip y x)).2
      have hρy : ρ y < (41 / 39 : ℝ) * ρ x := by linarith
      have hy_ball : y ∈ Metric.ball x (ρ x) := by
        rw [Metric.mem_ball]
        linarith [hρ_pos x (hS_sub hxS)]
      exact Set.mem_iUnion.mpr ⟨⟨x, hxS⟩, hy_ball⟩
  have hcomp : ∀ i j : S,
      (Metric.ball i.1 (3 * ρ i.1) ∩ Metric.ball j.1 (3 * ρ j.1)).Nonempty →
        (7 / 13 : ℝ) * ρ i.1 < ρ j.1 ∧ ρ j.1 < (13 / 7 : ℝ) * ρ i.1 := by
    intro i j ⟨z, hzi, hzj⟩
    have hd : dist i.1 j.1 < 3 * ρ i.1 + 3 * ρ j.1 :=
      (dist_triangle i.1 z j.1).trans_lt (add_lt_add (by rwa [dist_comm]) hzj)
    have hlip := abs_le.mp (hρ_lip i.1 j.1)
    constructor <;> linarith
  have hover3 : ∀ i : S,
      {j : S | (Metric.ball i.1 (3 * ρ i.1) ∩ Metric.ball j.1 (3 * ρ j.1)).Nonempty}.Finite ∧
        ∀ F : Finset S, (∀ j ∈ F,
          (Metric.ball i.1 (3 * ρ i.1) ∩ Metric.ball j.1 (3 * ρ j.1)).Nonempty) →
            F.card ≤ whitneyOverlapBound n := by
    intro i
    have hbound : ∀ F : Finset S, (∀ j ∈ F,
        (Metric.ball i.1 (3 * ρ i.1) ∩ Metric.ball j.1 (3 * ρ j.1)).Nonempty) →
          F.card ≤ whitneyOverlapBound n := by
      intro F hF
      have hri_pos : 0 < ρ i.1 := hρ_pos i.1 (hS_sub i.2)
      have hcard := card_disjoint_balls_le F (fun j ↦ j.1) (fun j ↦ ρ j.1 / 4)
        (x₀ := i.1) (R := 10 * ρ i.1) (r_min := (7 / 52 : ℝ) * ρ i.1)
        (by positivity) (by positivity)
        (fun j hj ↦ by linarith [(hcomp i j (hF j hj)).1])
        (fun j hj y hy ↦ by
          rcases hF j hj with ⟨z, hzi, hzj⟩
          have hcomp_ij := hcomp i j ⟨z, hzi, hzj⟩
          have hyj : dist y j.1 < ρ j.1 / 4 := hy
          have hdi : dist y i.1 ≤ dist y j.1 + dist j.1 z + dist z i.1 := by
            linarith [dist_triangle y j.1 i.1, dist_triangle j.1 z i.1]
          have hzj' : dist j.1 z < 3 * ρ j.1 := by rwa [dist_comm]
          have hzi' : dist z i.1 < 3 * ρ i.1 := hzi
          rw [Metric.mem_ball]
          linarith)
        (fun a _ b _ hab ↦ hS_disj a.2 b.2 (Subtype.coe_ne_coe.mpr hab))
      have hratio : (10 * ρ i.1) / ((7 / 52 : ℝ) * ρ i.1) ≤ 75 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hle_real : (F.card : ℝ) ≤ (whitneyOverlapBound n : ℝ) := by
        unfold whitneyOverlapBound
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact hcard.trans (pow_le_pow_left₀ (by positivity) hratio _)
      exact_mod_cast hle_real
    refine ⟨?_, hbound⟩
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ :=
      Set.Infinite.exists_subset_card_eq hinf (whitneyOverlapBound n + 1)
    have hle := hbound F (fun j hj ↦ hFsub hj)
    omega
  have hover5 : ∀ x ∈ Ω,
      {j : S | x ∈ Metric.ball j.1 (5 * ρ j.1)}.Finite ∧
        ∀ F : Finset S, (∀ j ∈ F, x ∈ Metric.ball j.1 (5 * ρ j.1)) →
          F.card ≤ whitneyFiveOverlapBound n := by
    intro x hx
    have hbound : ∀ F : Finset S, (∀ j ∈ F, x ∈ Metric.ball j.1 (5 * ρ j.1)) →
        F.card ≤ whitneyFiveOverlapBound n := by
      intro F hF
      have hρx_pos : 0 < ρ x := hρ_pos x hx
      have hcard := card_disjoint_balls_le F (fun j ↦ j.1) (fun j ↦ ρ j.1 / 4)
        (x₀ := x) (R := 11 * ρ x) (r_min := (1 / 6 : ℝ) * ρ x)
        (by positivity) (by positivity)
        (fun j hj ↦ by
          have hd : dist x j.1 < 5 * ρ j.1 := hF j hj
          have hlip := (abs_le.mp (hρ_lip x j.1)).2
          linarith)
        (fun j hj y hy ↦ by
          have hd : dist x j.1 < 5 * ρ j.1 := hF j hj
          have hlip := abs_le.mp (hρ_lip x j.1)
          have hρj_hi : ρ j.1 < 2 * ρ x := by linarith
          have hyj : dist y j.1 < ρ j.1 / 4 := hy
          rw [Metric.mem_ball]
          calc dist y x ≤ dist y j.1 + dist j.1 x := dist_triangle y j.1 x
            _ = dist y j.1 + dist x j.1 := by rw [dist_comm j.1 x]
            _ < 11 * ρ x := by linarith)
        (fun a _ b _ hab ↦ hS_disj a.2 b.2 (Subtype.coe_ne_coe.mpr hab))
      have hratio : (11 * ρ x) / ((1 / 6 : ℝ) * ρ x) ≤ 80 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hle_real : (F.card : ℝ) ≤ (whitneyFiveOverlapBound n : ℝ) := by
        unfold whitneyFiveOverlapBound
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact hcard.trans (pow_le_pow_left₀ (by positivity) hratio _)
      exact_mod_cast hle_real
    refine ⟨?_, hbound⟩
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ :=
      Set.Infinite.exists_subset_card_eq hinf (whitneyFiveOverlapBound n + 1)
    have hle := hbound F (fun j hj ↦ hFsub hj)
    omega
  refine ⟨{
    idx := S
    countable_idx := Set.countable_coe_iff.mpr hS_count
    center := fun i ↦ i.1
    radius := fun i ↦ ρ i.1
    center_mem := fun i ↦ hS_sub i.2
    radius_eq := fun _ ↦ rfl
    radius_pos := fun i ↦ hρ_pos i.1 (hS_sub i.2)
    cover := hcover
    ball_four_subset := fun i ↦ by
      have hsub := ball_subset_open_of_infDist (Ω := Ω) (x := i.1) (c := 4 / 10)
        (by norm_num)
      convert hsub using 2
      dsimp [ρ]; ring
    exists_compl_near := fun i ↦ exists_compl_dist_lt hΩ_open hΩ_ne (hS_sub i.2)
    disjoint_cores := fun i j hij ↦ hS_disj i.2 j.2 (Subtype.coe_ne_coe.mpr hij)
    radius_comparable := hcomp
    overlap_three_finite := fun i ↦ (hover3 i).1
    overlap_three_card_le := fun i ↦
      (hover3 i).2 _ fun j hj ↦ ((hover3 i).1.mem_toFinset).mp hj
    overlap_five_finite := fun x hx ↦ (hover5 x hx).1
    overlap_five_card_le := fun x hx ↦
      (hover5 x hx).2 _ fun j hj ↦ ((hover5 x hx).1.mem_toFinset).mp hj
  }⟩

namespace WhitneyCover

variable {n : ℕ} {Ω : Set (CRHeisenberg n)}

/-- Total Haar volume of Whitney balls is bounded by `4 ^ Q * μ Ω`. -/
theorem tsum_measure_ball_le (W : WhitneyCover n Ω) :
    ∑' i : W.idx, HomogeneousGroup.haarMeasure (CRHeisenberg n)
        (Metric.ball (W.center i) (W.radius i)) ≤
      ENNReal.ofReal ((4 : ℝ) ^ homogDim n) *
        HomogeneousGroup.haarMeasure (CRHeisenberg n) Ω := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hscale : ∀ i : W.idx,
      μ (Metric.ball (W.center i) (W.radius i)) =
        ENNReal.ofReal ((4 : ℝ) ^ homogDim n) *
          μ (Metric.ball (W.center i) (W.radius i / 4)) := fun i ↦ by
    have hr := W.radius_pos i
    rw [haarMeasure_ball (W.center i) hr, haarMeasure_ball (W.center i) (by linarith),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 2; ring
  change ∑' i : W.idx, μ (Metric.ball (W.center i) (W.radius i)) ≤
    ENNReal.ofReal ((4 : ℝ) ^ homogDim n) * μ Ω
  simp_rw [hscale]
  rw [ENNReal.tsum_mul_left]
  gcongr
  rw [← measure_iUnion W.disjoint_cores (fun i ↦ Metric.isOpen_ball.measurableSet)]
  refine measure_mono (Set.iUnion_subset fun i ↦ ?_)
  exact (Metric.ball_subset_ball (by linarith [W.radius_pos i])).trans (W.ball_four_subset i)

/-- Every ball $B(x_i, 3 r_i)$ lies inside $\Omega$. -/
theorem ball_three_subset (W : WhitneyCover n Ω) (i : W.idx) :
    Metric.ball (W.center i) (3 * W.radius i) ⊆ Ω :=
  (Metric.ball_subset_ball (by linarith [W.radius_pos i])).trans (W.ball_four_subset i)

/-- Every ball $B(x_i, 2 r_i)$ lies inside $\Omega$. -/
theorem ball_two_subset (W : WhitneyCover n Ω) (i : W.idx) :
    Metric.ball (W.center i) (2 * W.radius i) ⊆ Ω :=
  (Metric.ball_subset_ball (by linarith [W.radius_pos i])).trans (W.ball_four_subset i)

end WhitneyCover

end WhitneyCovering

/-! ### 4. Smooth Whitney Partition of Unity and Uniform Derivative Bounds -/

section WhitneyPOU

private def pouBump (n : ℕ) : CRHeisenberg n → ℝ :=
  koranyiBump n (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)

private def pouGuardBump (n : ℕ) : CRHeisenberg n → ℝ :=
  koranyiBump n (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)

private def smoothInvBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def smoothInv (s : ℝ) : ℝ :=
  if 0 < s then (1 - smoothInvBump s) * s⁻¹ else 0

private lemma smoothInv_eq_inv {s : ℝ} (hs : 1 / 2 ≤ s) : smoothInv s = s⁻¹ := by
  unfold smoothInv
  have hpos : 0 < s := by linarith
  have hite : (if 0 < s then (1 - smoothInvBump s) * s⁻¹ else 0) =
      (1 - smoothInvBump s) * s⁻¹ := ite_eq_left_iff.mpr fun h ↦ (h hpos).elim
  rw [hite]
  have hb0 : smoothInvBump s = 0 := by
    apply ContDiffBump.zero_of_le_dist
    rw [dist_zero_right, Real.norm_of_nonneg hpos.le]
    exact hs
  rw [hb0, sub_zero, one_mul]

private lemma contDiff_smoothInv : ContDiff ℝ (⊤ : ℕ∞) smoothInv := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s < 1 / 4
  · have hmem : Set.Iio (1 / 4 : ℝ) ∈ 𝓝 s := isOpen_Iio.mem_nhds hs
    have heq : smoothInv =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hmem] with t ht
      rw [Set.mem_Iio] at ht
      unfold smoothInv
      split_ifs with hpos
      · have hb1 : smoothInvBump t = 1 := by
          apply ContDiffBump.one_of_mem_closedBall
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg hpos.le]
          exact ht.le
        rw [hb1, sub_self, zero_mul]
      · rfl
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · have hpos : (1 / 8 : ℝ) < s := by linarith
    have hmem : Set.Ioi (1 / 8 : ℝ) ∈ 𝓝 s := isOpen_Ioi.mem_nhds hpos
    have heq : smoothInv =ᶠ[𝓝 s] fun t ↦ (1 - smoothInvBump t) * t⁻¹ := by
      filter_upwards [hmem] with t ht
      rw [Set.mem_Ioi] at ht
      unfold smoothInv
      exact ite_eq_left_iff.mpr fun h ↦ (h (by linarith)).elim
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun t ↦ (1 - smoothInvBump t) * t⁻¹) s :=
      (contDiffAt_const.sub smoothInvBump.contDiff.contDiffAt).mul
        (contDiffAt_id.inv (show s ≠ 0 by linarith))
    exact hcd.congr_of_eventuallyEq heq

private lemma iteratedDeriv_inv_eq (m : ℕ) :
    ∀ t : ℝ, 0 < t →
      iteratedDeriv m (fun s : ℝ ↦ s⁻¹) t =
        (-1 : ℝ) ^ m * (m.factorial : ℝ) * t ^ (-((m + 1 : ℕ) : ℤ)) := by
  induction m with
  | zero =>
      intro t ht
      simp
  | succ m ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv m (fun s : ℝ ↦ s⁻¹) =ᶠ[𝓝 t]
          fun s ↦ (-1 : ℝ) ^ m * (m.factorial : ℝ) * s ^ (-((m + 1 : ℕ) : ℤ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
        exact ih s hs
      rw [heq.deriv_eq, deriv_const_mul _ (differentiableAt_zpow.mpr (Or.inl ht.ne')),
        deriv_zpow]
      have hcast : ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) = -((m + 1 : ℕ) : ℝ) := by push_cast; rfl
      have hexp : (-((m + 1 : ℕ) : ℤ)) - 1 = -((m + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, hexp, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring

private lemma norm_iteratedFDeriv_smoothInv_le (m : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ‖iteratedFDeriv ℝ m smoothInv t‖ ≤ (m.factorial : ℝ) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have heq : smoothInv =ᶠ[𝓝 t] fun s : ℝ ↦ s⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (1 / 2 : ℝ) < t)] with s hs
    exact smoothInv_eq_inv hs.le
  rw [heq.iteratedDeriv_eq m, iteratedDeriv_inv_eq m t (by linarith),
    Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (zpow_pos (by linarith) _)]
  have hle : t ^ (-((m + 1 : ℕ) : ℤ)) ≤ 1 := by
    rw [zpow_neg, inv_le_one₀ (zpow_pos (by linarith) _)]
    exact one_le_zpow₀ ht (by omega)
  calc (m.factorial : ℝ) * t ^ (-((m + 1 : ℕ) : ℤ))
      ≤ (m.factorial : ℝ) * 1 := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    _ = (m.factorial : ℝ) := mul_one _

private lemma exists_koranyiBump_deriv_bound (n : ℕ) {rIn rOut : ℝ} (hrIn : 0 < rIn)
    (hOut : rIn < rOut) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m ≤ k, ∀ v : EuclideanSpace ℝ (Fin (2 * n + 1)),
      ‖iteratedFDeriv ℝ m (koranyiBump n hrIn hOut ∘ (euclidCoords n).symm) v‖ ≤ M := by
  have hcd := koranyiBump_contDiff n hrIn hOut
  have hsupp := koranyiBump_hasCompactSupport n hrIn hOut
  have hbd : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ v,
      ‖iteratedFDeriv ℝ m (koranyiBump n hrIn hOut ∘ (euclidCoords n).symm) v‖ ≤ C := fun m ↦ by
    have hcont : Continuous (fun v ↦
        ‖iteratedFDeriv ℝ m (koranyiBump n hrIn hOut ∘ (euclidCoords n).symm) v‖) :=
      (hcd.continuous_iteratedFDeriv (m := m) (by simp)).norm
    have hts : HasCompactSupport (fun v ↦
        ‖iteratedFDeriv ℝ m (koranyiBump n hrIn hOut ∘ (euclidCoords n).symm) v‖) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
      intro v hv
      rw [Function.mem_support] at hv
      have hne : iteratedFDeriv ℝ m (koranyiBump n hrIn hOut ∘ (euclidCoords n).symm) v ≠ 0 := by
        intro h0; exact hv (by simp [h0])
      exact support_iteratedFDeriv_subset m hne
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hts
    refine ⟨max C 0, le_max_right _ _, fun v ↦ ?_⟩
    have hCv : ‖iteratedFDeriv ℝ m (koranyiBump n hrIn hOut ∘ (euclidCoords n).symm) v‖ ≤ C := by
      simpa [Real.norm_of_nonneg (norm_nonneg _)] using hC v
    exact hCv.trans (le_max_left _ _)
  choose C hC_nn hC using hbd
  refine ⟨∑ m ∈ Finset.range (k + 1), C m, Finset.sum_nonneg fun m _ ↦ hC_nn m, fun m hm v ↦ ?_⟩
  exact (hC m v).trans (Finset.single_le_sum (fun j _ ↦ hC_nn j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

namespace WhitneyCover

variable {n : ℕ} {Ω : Set (CRHeisenberg n)}

/-- Raw unnormalized Whitney bump $\tilde{\eta}_i(x) = \theta(\delta_{r_i^{-1}}(x_i^{-1} x))$. -/
def rawPou (W : WhitneyCover n Ω) (i : W.idx) (x : CRHeisenberg n) : ℝ :=
  pouBump n (dilation (W.radius i)⁻¹ ((W.center i)⁻¹ * x))

/-- Smooth Whitney partition of unity $\eta_i(x)$ subordinate to $\{B(x_i, 2 r_i)\}_{i \in I}$. -/
def pou (W : WhitneyCover n Ω) (i : W.idx) (x : CRHeisenberg n) : ℝ :=
  W.rawPou i x / ∑' j : W.idx, W.rawPou j x

/-- Rescaled unit-ball pullback $w_i(u) = \eta_i(x_i \cdot \delta_{r_i}(u))$. -/
def rescaledPou (W : WhitneyCover n Ω) (i : W.idx) (u : CRHeisenberg n) : ℝ :=
  W.pou i (W.center i * dilation (W.radius i) u)

theorem rescaledPou_def (W : WhitneyCover n Ω) (i : W.idx) (u : CRHeisenberg n) :
    W.rescaledPou i u = W.pou i (W.center i * dilation (W.radius i) u) := by rfl

theorem rawPou_nonneg (W : WhitneyCover n Ω) (i : W.idx) (x : CRHeisenberg n) :
    0 ≤ W.rawPou i x :=
  koranyiBump_nonneg n (by norm_num) (by norm_num) _

theorem rawPou_le_one (W : WhitneyCover n Ω) (i : W.idx) (x : CRHeisenberg n) :
    W.rawPou i x ≤ 1 :=
  koranyiBump_le_one n (by norm_num) (by norm_num) _

theorem rawPou_eq_one (W : WhitneyCover n Ω) (i : W.idx) {x : CRHeisenberg n}
    (hx : x ∈ Metric.ball (W.center i) (W.radius i)) :
    W.rawPou i x = 1 := by
  unfold rawPou pouBump
  apply koranyiBump_eq_one
  have hr := W.radius_pos i
  rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hr)]
  have hlt : koranyiNorm ((W.center i)⁻¹ * x) < W.radius i := by
    rw [Metric.mem_ball, dist_comm, dist_def] at hx
    exact hx
  calc (W.radius i)⁻¹ * koranyiNorm ((W.center i)⁻¹ * x)
      ≤ (W.radius i)⁻¹ * W.radius i := mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hr.le)
    _ = 1 := inv_mul_cancel₀ hr.ne'

theorem rawPou_eq_zero_of_notMem (W : WhitneyCover n Ω) (i : W.idx) {x : CRHeisenberg n}
    (hx : x ∉ Metric.ball (W.center i) (2 * W.radius i)) :
    W.rawPou i x = 0 := by
  unfold rawPou pouBump
  apply koranyiBump_eq_zero
  have hr := W.radius_pos i
  rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hr)]
  have hge : 2 * W.radius i ≤ koranyiNorm ((W.center i)⁻¹ * x) := by
    have hnot : ¬ dist x (W.center i) < 2 * W.radius i := hx
    rw [dist_comm, dist_def] at hnot
    exact not_lt.mp hnot
  calc (2 : ℝ) = (W.radius i)⁻¹ * (2 * W.radius i) := by field_simp [hr.ne']
    _ ≤ (W.radius i)⁻¹ * koranyiNorm ((W.center i)⁻¹ * x) :=
        mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hr.le)

theorem tsum_rawPou_eq_sum_overlap (W : WhitneyCover n Ω) (i : W.idx) {x : CRHeisenberg n}
    (hx : x ∈ Metric.ball (W.center i) (3 * W.radius i)) :
    ∑' j : W.idx, W.rawPou j x =
      ∑ j ∈ (W.overlap_three_finite i).toFinset, W.rawPou j x := by
  refine tsum_eq_sum fun j hj ↦ ?_
  apply W.rawPou_eq_zero_of_notMem
  intro hxj
  apply hj
  rw [Set.Finite.mem_toFinset]
  exact ⟨x, hx, Metric.ball_subset_ball (by linarith [W.radius_pos j]) hxj⟩

theorem one_le_tsum_rawPou (W : WhitneyCover n Ω) {x : CRHeisenberg n} (hx : x ∈ Ω) :
    1 ≤ ∑' j : W.idx, W.rawPou j x := by
  rcases Set.mem_iUnion.mp (W.cover hx) with ⟨i, hxi⟩
  have hxi3 : x ∈ Metric.ball (W.center i) (3 * W.radius i) :=
    Metric.ball_subset_ball (by linarith [W.radius_pos i]) hxi
  rw [W.tsum_rawPou_eq_sum_overlap i hxi3]
  have hi_mem : i ∈ (W.overlap_three_finite i).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨x, hxi3, hxi3⟩
  calc (1 : ℝ) = W.rawPou i x := (W.rawPou_eq_one i hxi).symm
    _ ≤ ∑ j ∈ (W.overlap_three_finite i).toFinset, W.rawPou j x :=
        Finset.single_le_sum (fun j _ ↦ W.rawPou_nonneg j x) hi_mem

theorem tsum_rawPou_le_overlap (W : WhitneyCover n Ω) {x : CRHeisenberg n} (hx : x ∈ Ω) :
    ∑' j : W.idx, W.rawPou j x ≤ (whitneyOverlapBound n : ℝ) := by
  rcases Set.mem_iUnion.mp (W.cover hx) with ⟨i, hxi⟩
  have hxi3 : x ∈ Metric.ball (W.center i) (3 * W.radius i) :=
    Metric.ball_subset_ball (by linarith [W.radius_pos i]) hxi
  rw [W.tsum_rawPou_eq_sum_overlap i hxi3]
  calc ∑ j ∈ (W.overlap_three_finite i).toFinset, W.rawPou j x
      ≤ ∑ _j ∈ (W.overlap_three_finite i).toFinset, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ W.rawPou_le_one j x
    _ = ((W.overlap_three_finite i).toFinset.card : ℝ) := by simp
    _ ≤ (whitneyOverlapBound n : ℝ) := Nat.cast_le.mpr (W.overlap_three_card_le i)

theorem pou_nonneg (W : WhitneyCover n Ω) (i : W.idx) (x : CRHeisenberg n) :
    0 ≤ W.pou i x :=
  div_nonneg (W.rawPou_nonneg i x) (tsum_nonneg fun j ↦ W.rawPou_nonneg j x)

theorem pou_eq_zero_of_notMem (W : WhitneyCover n Ω) (i : W.idx) {x : CRHeisenberg n}
    (hx : x ∉ Metric.ball (W.center i) (2 * W.radius i)) :
    W.pou i x = 0 := by
  unfold pou
  rw [W.rawPou_eq_zero_of_notMem i hx, zero_div]

theorem pou_le_one (W : WhitneyCover n Ω) (i : W.idx) (x : CRHeisenberg n) :
    W.pou i x ≤ 1 := by
  by_cases hx : x ∈ Metric.ball (W.center i) (2 * W.radius i)
  · have hxΩ : x ∈ Ω := W.ball_two_subset i hx
    have hden_pos : 0 < ∑' j : W.idx, W.rawPou j x :=
      lt_of_lt_of_le zero_lt_one (W.one_le_tsum_rawPou hxΩ)
    unfold pou
    rw [div_le_one hden_pos]
    have hx3 : x ∈ Metric.ball (W.center i) (3 * W.radius i) :=
      Metric.ball_subset_ball (by linarith [W.radius_pos i]) hx
    rw [W.tsum_rawPou_eq_sum_overlap i hx3]
    exact Finset.single_le_sum (fun j _ ↦ W.rawPou_nonneg j x)
      (((W.overlap_three_finite i).mem_toFinset).mpr ⟨x, hx3, hx3⟩)
  · rw [W.pou_eq_zero_of_notMem i hx]; exact zero_le_one

theorem pou_ge_on_ball (W : WhitneyCover n Ω) (i : W.idx) {x : CRHeisenberg n}
    (hx : x ∈ Metric.ball (W.center i) (W.radius i)) :
    (whitneyOverlapBound n : ℝ)⁻¹ ≤ W.pou i x := by
  have hxΩ : x ∈ Ω :=
    W.ball_two_subset i (Metric.ball_subset_ball (by linarith [W.radius_pos i]) hx)
  have hden_pos : 0 < ∑' j : W.idx, W.rawPou j x :=
    lt_of_lt_of_le zero_lt_one (W.one_le_tsum_rawPou hxΩ)
  unfold pou
  rw [W.rawPou_eq_one i hx, one_div]
  exact inv_anti₀ hden_pos (W.tsum_rawPou_le_overlap hxΩ)

theorem tsum_pou_eq_one (W : WhitneyCover n Ω) {x : CRHeisenberg n} (hx : x ∈ Ω) :
    ∑' i : W.idx, W.pou i x = 1 := by
  rcases Set.mem_iUnion.mp (W.cover hx) with ⟨i₀, hxi₀⟩
  have hx3 : x ∈ Metric.ball (W.center i₀) (3 * W.radius i₀) :=
    Metric.ball_subset_ball (by linarith [W.radius_pos i₀]) hxi₀
  have hfin : ∑' i : W.idx, W.pou i x =
      ∑ i ∈ (W.overlap_three_finite i₀).toFinset, W.pou i x := by
    refine tsum_eq_sum fun j hj ↦ W.pou_eq_zero_of_notMem j fun hxj ↦ hj ?_
    rw [Set.Finite.mem_toFinset]
    exact ⟨x, hx3, Metric.ball_subset_ball (by linarith [W.radius_pos j]) hxj⟩
  rw [hfin]
  simp only [pou, ← Finset.sum_div, ← W.tsum_rawPou_eq_sum_overlap i₀ hx3]
  have hden_pos : 0 < ∑' j : W.idx, W.rawPou j x :=
    lt_of_lt_of_le zero_lt_one (W.one_le_tsum_rawPou hx)
  exact div_self hden_pos.ne'

theorem tsum_pou_eq_zero_of_notMem (W : WhitneyCover n Ω) {x : CRHeisenberg n} (hx : x ∉ Ω) :
    ∑' i : W.idx, W.pou i x = 0 := by
  have hzero : ∀ i : W.idx, W.pou i x = 0 := fun i ↦
    W.pou_eq_zero_of_notMem i fun hxi ↦ hx (W.ball_two_subset i hxi)
  simp [hzero]

theorem rescaledPou_bounds (W : WhitneyCover n Ω) (i : W.idx) (u : CRHeisenberg n) :
    0 ≤ W.rescaledPou i u ∧ W.rescaledPou i u ≤ 1 :=
  ⟨W.pou_nonneg i _, W.pou_le_one i _⟩

theorem rescaledPou_eq_zero_of_two_lt (W : WhitneyCover n Ω) (i : W.idx) {u : CRHeisenberg n}
    (hu : 2 < koranyiNorm u) : W.rescaledPou i u = 0 := by
  apply W.pou_eq_zero_of_notMem
  rw [Metric.mem_ball, dist_comm, dist_def, inv_mul_cancel_left, koranyiNorm_dilation,
    abs_of_pos (W.radius_pos i)]
  have h1 : 2 * W.radius i < W.radius i * koranyiNorm u := by nlinarith [W.radius_pos i]
  exact not_lt.mpr h1.le

theorem rescaledPou_ge_of_lt_one (W : WhitneyCover n Ω) (i : W.idx) {u : CRHeisenberg n}
    (hu : koranyiNorm u < 1) :
    (whitneyOverlapBound n : ℝ)⁻¹ ≤ W.rescaledPou i u := by
  apply W.pou_ge_on_ball
  rw [Metric.mem_ball, dist_comm, dist_def, inv_mul_cancel_left, koranyiNorm_dilation,
    abs_of_pos (W.radius_pos i)]
  nlinarith [W.radius_pos i]

private def rescaledDenom (W : WhitneyCover n Ω) (i : W.idx) (u : CRHeisenberg n) : ℝ :=
  (∑ j ∈ (W.overlap_three_finite i).toFinset,
    W.rawPou j (W.center i * dilation (W.radius i) u)) + (1 - pouGuardBump n u)

private lemma one_le_rescaledDenom (W : WhitneyCover n Ω) (i : W.idx) (u : CRHeisenberg n) :
    1 ≤ W.rescaledDenom i u := by
  unfold rescaledDenom
  by_cases hu : koranyiNorm u < 3
  · have hx3 :
        W.center i * dilation (W.radius i) u ∈ Metric.ball (W.center i) (3 * W.radius i) := by
      rw [Metric.mem_ball, dist_comm, dist_def, inv_mul_cancel_left, koranyiNorm_dilation,
        abs_of_pos (W.radius_pos i)]
      nlinarith [W.radius_pos i]
    have hxΩ : W.center i * dilation (W.radius i) u ∈ Ω := W.ball_three_subset i hx3
    have hsum1 : 1 ≤ ∑ j ∈ (W.overlap_three_finite i).toFinset,
        W.rawPou j (W.center i * dilation (W.radius i) u) := by
      rw [← W.tsum_rawPou_eq_sum_overlap i hx3]
      exact W.one_le_tsum_rawPou hxΩ
    have hguard : 0 ≤ 1 - pouGuardBump n u := by
      unfold pouGuardBump
      linarith [koranyiBump_le_one n (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3) u]
    linarith
  · have hguard0 : pouGuardBump n u = 0 :=
      koranyiBump_eq_zero n (by norm_num) (by norm_num) (not_lt.mp hu)
    have hsum_nn : 0 ≤ ∑ j ∈ (W.overlap_three_finite i).toFinset,
        W.rawPou j (W.center i * dilation (W.radius i) u) :=
      Finset.sum_nonneg fun j _ ↦ W.rawPou_nonneg j _
    linarith

private lemma rescaledPou_eq_mul_smoothInv (W : WhitneyCover n Ω) (i : W.idx)
    (u : CRHeisenberg n) :
    W.rescaledPou i u = pouBump n u * smoothInv (W.rescaledDenom i u) := by
  have hden_ge1 : 1 ≤ W.rescaledDenom i u := W.one_le_rescaledDenom i u
  rw [smoothInv_eq_inv (by linarith)]
  by_cases hu : koranyiNorm u < 2
  · have hx2 :
        W.center i * dilation (W.radius i) u ∈ Metric.ball (W.center i) (2 * W.radius i) := by
      rw [Metric.mem_ball, dist_comm, dist_def, inv_mul_cancel_left, koranyiNorm_dilation,
        abs_of_pos (W.radius_pos i)]
      nlinarith [W.radius_pos i]
    have hx3 :
        W.center i * dilation (W.radius i) u ∈ Metric.ball (W.center i) (3 * W.radius i) :=
      Metric.ball_subset_ball (by linarith [W.radius_pos i]) hx2
    have hguard1 : pouGuardBump n u = 1 :=
      koranyiBump_eq_one n (by norm_num) (by norm_num) hu.le
    have hraw_eq : W.rawPou i (W.center i * dilation (W.radius i) u) = pouBump n u := by
      unfold rawPou
      rw [inv_mul_cancel_left, dilation_dilation, inv_mul_cancel₀ (W.radius_pos i).ne',
        dilation_one, MonoidHom.id_apply]
    unfold rescaledPou pou rescaledDenom
    rw [W.tsum_rawPou_eq_sum_overlap i hx3, hraw_eq, hguard1, sub_self, add_zero, div_eq_mul_inv]
  · have hge : 2 ≤ koranyiNorm u := not_lt.mp hu
    have hbump0 : pouBump n u = 0 := koranyiBump_eq_zero n (by norm_num) (by norm_num) hge
    have hres0 : W.rescaledPou i u = 0 := by
      apply W.pou_eq_zero_of_notMem
      rw [Metric.mem_ball, dist_comm, dist_def, inv_mul_cancel_left, koranyiNorm_dilation,
        abs_of_pos (W.radius_pos i)]
      exact not_lt.mpr (by nlinarith [W.radius_pos i])
    rw [hres0, hbump0, zero_mul]

private lemma affine_transition_eq (W : WhitneyCover n Ω) (i j : W.idx)
    (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    euclidCoords n (dilation (W.radius j)⁻¹
      ((W.center j)⁻¹ * (W.center i * dilation (W.radius i) ((euclidCoords n).symm v)))) =
    (leftMulCLM (dilation (W.radius j)⁻¹ ((W.center j)⁻¹ * W.center i))).comp
      (dilationCLM n (W.radius i / W.radius j)) v +
      euclidCoords n (dilation (W.radius j)⁻¹ ((W.center j)⁻¹ * W.center i)) := by
  have harg : dilation (W.radius j)⁻¹
      ((W.center j)⁻¹ * (W.center i * dilation (W.radius i) ((euclidCoords n).symm v))) =
      dilation (W.radius j)⁻¹ ((W.center j)⁻¹ * W.center i) *
        dilation (W.radius i / W.radius j) ((euclidCoords n).symm v) := by
    rw [← mul_assoc, map_mul, dilation_dilation, div_eq_inv_mul]
  rw [harg, euclidCoords_mul_left, euclidCoords_dilation, (euclidCoords n).apply_symm_apply]
  rfl

/-- Smoothness of `W.rescaledPou i` in Euclidean coordinates. -/
theorem contDiff_rescaledPou (W : WhitneyCover n Ω) (i : W.idx) :
    ContDiff ℝ (⊤ : ℕ∞) (W.rescaledPou i ∘ (euclidCoords n).symm) := by
  have hfun : W.rescaledPou i ∘ (euclidCoords n).symm =
      fun v ↦ (pouBump n ∘ (euclidCoords n).symm) v *
        smoothInv ((W.rescaledDenom i ∘ (euclidCoords n).symm) v) :=
    funext fun v ↦ W.rescaledPou_eq_mul_smoothInv i ((euclidCoords n).symm v)
  rw [hfun]
  have hbump : ContDiff ℝ (⊤ : ℕ∞) (pouBump n ∘ (euclidCoords n).symm) :=
    koranyiBump_contDiff n (by norm_num) (by norm_num)
  have hguard : ContDiff ℝ (⊤ : ℕ∞) (pouGuardBump n ∘ (euclidCoords n).symm) :=
    koranyiBump_contDiff n (by norm_num) (by norm_num)
  have hdenom : ContDiff ℝ (⊤ : ℕ∞) (W.rescaledDenom i ∘ (euclidCoords n).symm) := by
    have hdeq : W.rescaledDenom i ∘ (euclidCoords n).symm = fun v ↦
        (∑ j ∈ (W.overlap_three_finite i).toFinset,
          (pouBump n ∘ (euclidCoords n).symm)
            ((leftMulCLM (dilation (W.radius j)⁻¹ ((W.center j)⁻¹ * W.center i))).comp
              (dilationCLM n (W.radius i / W.radius j)) v +
              euclidCoords n (dilation (W.radius j)⁻¹ ((W.center j)⁻¹ * W.center i)))) +
          (1 - (pouGuardBump n ∘ (euclidCoords n).symm) v) := by
      ext v
      simp only [Function.comp_apply, rescaledDenom, rawPou]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← W.affine_transition_eq i j v, (euclidCoords n).symm_apply_apply]
    rw [hdeq]
    refine (ContDiff.sum fun j _ ↦ ?_).add (contDiff_const.sub hguard)
    exact hbump.comp ((ContinuousLinearMap.contDiff _).add contDiff_const)
  exact hbump.mul (contDiff_smoothInv.comp hdenom)

/-- Smoothness of `W.pou i` in Euclidean coordinates. -/
theorem contDiff_pou (W : WhitneyCover n Ω) (i : W.idx) :
    ContDiff ℝ (⊤ : ℕ∞) (W.pou i ∘ (euclidCoords n).symm) := by
  let A := (dilationCLM n (W.radius i)⁻¹).comp (leftMulCLM (W.center i)⁻¹)
  let b := dilationCLM n (W.radius i)⁻¹ (euclidCoords n (W.center i)⁻¹)
  have hfun : W.pou i ∘ (euclidCoords n).symm =
      fun v ↦ (W.rescaledPou i ∘ (euclidCoords n).symm) (A v + b) := by
    funext v
    change W.pou i ((euclidCoords n).symm v) =
      W.pou i (W.center i * dilation (W.radius i) ((euclidCoords n).symm (A v + b)))
    congr 1
    have harg : (euclidCoords n).symm (A v + b) =
        dilation (W.radius i)⁻¹ ((W.center i)⁻¹ * (euclidCoords n).symm v) := by
      apply (euclidCoords n).injective
      rw [(euclidCoords n).apply_symm_apply, euclidCoords_dilation, euclidCoords_mul_left,
        (euclidCoords n).apply_symm_apply, map_add]
      rfl
    rw [harg, dilation_dilation, mul_inv_cancel₀ (W.radius_pos i).ne', dilation_one,
      MonoidHom.id_apply, mul_inv_cancel_left]
  rw [hfun]
  exact (W.contDiff_rescaledPou i).comp (A.contDiff.add contDiff_const)

/-- Compact support of `W.rescaledPou i` in Euclidean coordinates. -/
theorem hasCompactSupport_rescaledPou (W : WhitneyCover n Ω) (i : W.idx) :
    HasCompactSupport (W.rescaledPou i ∘ (euclidCoords n).symm) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n + 1))) 9) ?_
  intro v hv
  rw [Function.mem_support, Function.comp_apply] at hv
  rw [Metric.mem_closedBall, dist_zero_right]
  let u := (euclidCoords n).symm v
  have hK : koranyiNorm u ≤ 2 := by
    by_contra hgt
    exact hv (W.rescaledPou_eq_zero_of_two_lt i (not_le.mp hgt))
  have hv_eq : v = euclidCoords n u := ((euclidCoords n).apply_symm_apply v).symm
  rw [hv_eq]
  exact (norm_euclidCoords_le_sq_one_add_koranyiNorm u).trans
    (by nlinarith [koranyiNorm_nonneg u])

/-- Measurability of `W.rescaledPou i`. -/
theorem measurable_rescaledPou (W : WhitneyCover n Ω) (i : W.idx) :
    Measurable (W.rescaledPou i) := by
  have hcomp : W.rescaledPou i = (W.rescaledPou i ∘ (euclidCoords n).symm) ∘ euclidCoords n := by
    funext u
    exact congrArg (W.rescaledPou i) ((euclidCoords n).symm_apply_apply u).symm
  rw [hcomp]
  exact (((W.contDiff_rescaledPou i).continuous).comp (euclidCoords n).continuous).measurable

/-- Uniform Euclidean derivative bounds for the rescaled partition of unity `W.rescaledPou i`,
independent of $\Omega$, the covering `W`, and the index `i`. -/
theorem exists_rescaledPou_deriv_bound (n k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (CRHeisenberg n)) (W : WhitneyCover n Ω) (i : W.idx) (m : ℕ), m ≤ k →
        ∀ v : EuclideanSpace ℝ (Fin (2 * n + 1)),
          ‖iteratedFDeriv ℝ m (W.rescaledPou i ∘ (euclidCoords n).symm) v‖ ≤ C := by
  obtain ⟨M₁, hM₁_nn, hM₁⟩ :=
    exists_koranyiBump_deriv_bound n (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) k
  obtain ⟨M₂, hM₂_nn, hM₂⟩ :=
    exists_koranyiBump_deriv_bound n (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3) k
  -- For any `j ∈ overlap_three_finite i`, the affine transition CLM has norm ≤ 72.
  let L_max : ℝ := 72
  let D_den : ℝ := max 1 ((whitneyOverlapBound n : ℝ) * (M₁ * L_max ^ k) + (1 + M₂))
  let B_inv : ℝ := (k.factorial : ℝ) * (k.factorial : ℝ) * D_den ^ k
  let C : ℝ := ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * M₁ * B_inv + 1
  have hD_ge1 : 1 ≤ D_den := le_max_left _ _
  have hB_nn : 0 ≤ B_inv := by positivity
  refine ⟨C, by dsimp [C]; positivity, fun Ω W i m hm v ↦ ?_⟩
  have hfun : W.rescaledPou i ∘ (euclidCoords n).symm =
      fun w ↦ (pouBump n ∘ (euclidCoords n).symm) w *
        smoothInv ((W.rescaledDenom i ∘ (euclidCoords n).symm) w) :=
    funext fun w ↦ W.rescaledPou_eq_mul_smoothInv i ((euclidCoords n).symm w)
  have hbump_cd : ContDiff ℝ (⊤ : ℕ∞) (pouBump n ∘ (euclidCoords n).symm) :=
    koranyiBump_contDiff n (by norm_num) (by norm_num)
  have hguard_cd : ContDiff ℝ (⊤ : ℕ∞) (pouGuardBump n ∘ (euclidCoords n).symm) :=
    koranyiBump_contDiff n (by norm_num) (by norm_num)
  let fTerm : W.idx → EuclideanSpace ℝ (Fin (2 * n + 1)) → ℝ := fun j w ↦
    (pouBump n ∘ (euclidCoords n).symm)
      ((leftMulCLM (dilation (W.radius j)⁻¹ ((W.center j)⁻¹ * W.center i))).comp
        (dilationCLM n (W.radius i / W.radius j)) w +
        euclidCoords n (dilation (W.radius j)⁻¹ ((W.center j)⁻¹ * W.center i)))
  let fSum : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℝ :=
    ∑ j ∈ (W.overlap_three_finite i).toFinset, fTerm j
  let fGuard : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℝ :=
    (fun _ ↦ (1 : ℝ)) - (pouGuardBump n ∘ (euclidCoords n).symm)
  have hfTerm_cd : ∀ j : W.idx, ContDiff ℝ (⊤ : ℕ∞) (fTerm j) := fun j ↦
    hbump_cd.comp ((ContinuousLinearMap.contDiff _).add contDiff_const)
  have hdenom_eq : W.rescaledDenom i ∘ (euclidCoords n).symm = fSum + fGuard := by
    funext w
    simp only [Function.comp_apply, rescaledDenom, rawPou, fSum, fGuard, fTerm,
      Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← W.affine_transition_eq i j w, (euclidCoords n).symm_apply_apply]
  have hfSum_cd : ContDiff ℝ (⊤ : ℕ∞) fSum := by
    have hfun' : fSum = fun w ↦ ∑ j ∈ (W.overlap_three_finite i).toFinset, fTerm j w := by
      funext w; simp [fSum]
    rw [hfun']
    exact ContDiff.sum fun j _ ↦ hfTerm_cd j
  have hfGuard_cd : ContDiff ℝ (⊤ : ℕ∞) fGuard := contDiff_const.sub hguard_cd
  have hdenom_cd : ContDiff ℝ (⊤ : ℕ∞) (W.rescaledDenom i ∘ (euclidCoords n).symm) := by
    rw [hdenom_eq]
    exact hfSum_cd.add hfGuard_cd
  have hdenom_bd : ∀ l : ℕ, 1 ≤ l → l ≤ k →
      ‖iteratedFDeriv ℝ l (W.rescaledDenom i ∘ (euclidCoords n).symm) v‖ ≤ D_den ^ l := by
    intro l hl1 hlk
    rw [hdenom_eq]
    rw [iteratedFDeriv_add_apply (hfSum_cd.contDiffAt.of_le (by simp))
      (hfGuard_cd.contDiffAt.of_le (by simp))]
    have hsum_deriv : iteratedFDeriv ℝ l fSum v =
        ∑ j ∈ (W.overlap_three_finite i).toFinset, iteratedFDeriv ℝ l (fTerm j) v :=
      iteratedFDeriv_sum_apply fun j _ ↦ (hfTerm_cd j).contDiffAt.of_le (by simp)
    have hguard_deriv : iteratedFDeriv ℝ l fGuard v =
        -iteratedFDeriv ℝ l (pouGuardBump n ∘ (euclidCoords n).symm) v := by
      rw [iteratedFDeriv_sub_apply contDiffAt_const (hguard_cd.contDiffAt.of_le (by simp)),
        iteratedFDeriv_const_of_ne (by omega : l ≠ 0), Pi.zero_apply, zero_sub]
    rw [hsum_deriv, hguard_deriv]
    refine (norm_add_le _ _).trans ?_
    have hterm_bd : ∀ j ∈ (W.overlap_three_finite i).toFinset,
        ‖iteratedFDeriv ℝ l (fTerm j) v‖ ≤ M₁ * L_max ^ k := by
      intro j hj
      let a := dilation (W.radius j)⁻¹ ((W.center j)⁻¹ * W.center i)
      let T := (leftMulCLM a).comp (dilationCLM n (W.radius i / W.radius j))
      let shift : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℝ :=
        fun w ↦ (pouBump n ∘ (euclidCoords n).symm) (w + euclidCoords n a)
      have hshift_cd : ContDiff ℝ (⊤ : ℕ∞) shift :=
        hbump_cd.comp (contDiff_id.add contDiff_const)
      have hc := T.iteratedFDeriv_comp_right hshift_cd v (i := l) (by simp)
      change ‖iteratedFDeriv ℝ l (shift ∘ T) v‖ ≤ M₁ * L_max ^ k
      rw [hc, iteratedFDeriv_comp_add_right]
      have hcomp_norm : ‖(iteratedFDeriv ℝ l (pouBump n ∘ (euclidCoords n).symm)
          (T v + euclidCoords n a)).compContinuousLinearMap (fun _ ↦ T)‖ ≤
          ‖iteratedFDeriv ℝ l (pouBump n ∘ (euclidCoords n).symm)
            (T v + euclidCoords n a)‖ * ‖T‖ ^ l := by
        simpa [Finset.prod_const, Finset.card_fin] using
          (iteratedFDeriv ℝ l (pouBump n ∘ (euclidCoords n).symm)
            (T v + euclidCoords n a)).norm_compContinuousLinearMap_le (fun _ ↦ T)
      have hT_le' : ‖T‖ ≤ L_max := by
        have hover : (Metric.ball (W.center i) (3 * W.radius i) ∩
            Metric.ball (W.center j) (3 * W.radius j)).Nonempty :=
          ((W.overlap_three_finite i).mem_toFinset).mp hj
        rcases hover with ⟨z, hzi, hzj⟩
        have hcomp_ij := W.radius_comparable i j ⟨z, hzi, hzj⟩
        have hri := W.radius_pos i
        have hrj := W.radius_pos j
        have hratio_le : W.radius i / W.radius j ≤ 13 / 7 := by
          rw [div_le_iff₀ hrj]; linarith
        have ha_le : koranyiNorm a ≤ 60 / 7 := by
          dsimp [a]
          rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hrj)]
          have hd :
              koranyiNorm ((W.center j)⁻¹ * W.center i) ≤ 3 * W.radius i + 3 * W.radius j := by
            rw [← dist_def]
            have h1 : dist (W.center j) z < 3 * W.radius j := by rwa [dist_comm]
            have h2 : dist z (W.center i) < 3 * W.radius i := hzi
            linarith [dist_triangle (W.center j) z (W.center i)]
          rw [inv_mul_le_iff₀ hrj]
          linarith
        have hleft_le : ‖leftMulCLM a‖ ≤ 20 := by linarith [norm_leftMulCLM_le a]
        have hdil_le : ‖dilationCLM n (W.radius i / W.radius j)‖ ≤ 18 / 5 := by
          have hr_nn : 0 ≤ W.radius i / W.radius j := div_nonneg hri.le hrj.le
          have h1 := norm_dilationCLM_le n (W.radius i / W.radius j)
          rw [abs_of_nonneg hr_nn] at h1
          exact h1.trans (max_le (by linarith) (by nlinarith))
        calc ‖T‖ ≤ ‖leftMulCLM a‖ * ‖dilationCLM n (W.radius i / W.radius j)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 20 * (18 / 5) := mul_le_mul hleft_le hdil_le (norm_nonneg _) (by norm_num)
          _ = L_max := by norm_num [L_max]
      have hTl : ‖T‖ ^ l ≤ L_max ^ k :=
        (pow_le_pow_left₀ (norm_nonneg _) hT_le' l).trans
          (pow_le_pow_right₀ (by norm_num [L_max]) hlk)
      exact hcomp_norm.trans
        (mul_le_mul (hM₁ l hlk _) hTl (pow_nonneg (norm_nonneg _) _) hM₁_nn)
    have hsum_le : ‖∑ j ∈ (W.overlap_three_finite i).toFinset, iteratedFDeriv ℝ l (fTerm j) v‖ ≤
        (whitneyOverlapBound n : ℝ) * (M₁ * L_max ^ k) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ (W.overlap_three_finite i).toFinset, ‖iteratedFDeriv ℝ l (fTerm j) v‖
          ≤ ∑ _j ∈ (W.overlap_three_finite i).toFinset, (M₁ * L_max ^ k) :=
            Finset.sum_le_sum hterm_bd
        _ = ((W.overlap_three_finite i).toFinset.card : ℝ) * (M₁ * L_max ^ k) := by simp
        _ ≤ (whitneyOverlapBound n : ℝ) * (M₁ * L_max ^ k) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (W.overlap_three_card_le i)) (by positivity)
    have hguard_le :
        ‖-iteratedFDeriv ℝ l (pouGuardBump n ∘ (euclidCoords n).symm) v‖ ≤ 1 + M₂ := by
      unfold pouGuardBump
      rw [norm_neg]
      linarith [hM₂ l hlk v]
    have hD_le : (whitneyOverlapBound n : ℝ) * (M₁ * L_max ^ k) + (1 + M₂) ≤ D_den :=
      le_max_right _ _
    have hD_pow : D_den ≤ D_den ^ l := by
      simpa using pow_le_pow_right₀ hD_ge1 hl1
    linarith
  have hinv_bd : ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (smoothInv ∘ (W.rescaledDenom i ∘ (euclidCoords n).symm)) v‖ ≤ B_inv := by
    intro j hj
    have hcomp := norm_iteratedFDeriv_comp_le contDiff_smoothInv hdenom_cd (n := j) (by simp) v
      (C := (k.factorial : ℝ)) (D := D_den)
      (fun l hl ↦ (norm_iteratedFDeriv_smoothInv_le l
        (W.one_le_rescaledDenom i ((euclidCoords n).symm v))).trans
        (Nat.cast_le.mpr (Nat.factorial_le (hl.trans hj))))
      (fun l hl1 hlj ↦ hdenom_bd l hl1 (hlj.trans hj))
    refine hcomp.trans ?_
    dsimp [B_inv]
    have hfac : (j.factorial : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_le.mpr (Nat.factorial_le hj)
    have hpow : D_den ^ j ≤ D_den ^ k := pow_le_pow_right₀ hD_ge1 hj
    gcongr
  rw [hfun]
  have hleib := norm_iteratedFDeriv_mul_le hbump_cd (contDiff_smoothInv.comp hdenom_cd) v
    (n := m) (by simp)
  refine hleib.trans ?_
  calc ∑ l ∈ Finset.range (m + 1),
        (m.choose l : ℝ) * ‖iteratedFDeriv ℝ l (pouBump n ∘ (euclidCoords n).symm) v‖ *
          ‖iteratedFDeriv ℝ (m - l)
            (smoothInv ∘ (W.rescaledDenom i ∘ (euclidCoords n).symm)) v‖
      ≤ ∑ l ∈ Finset.range (m + 1), (k.choose l : ℝ) * M₁ * B_inv := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hlm : l ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
        have hchoose : (m.choose l : ℝ) ≤ (k.choose l : ℝ) :=
          Nat.cast_le.mpr (Nat.choose_le_choose l hm)
        exact mul_le_mul (mul_le_mul hchoose (hM₁ l (hlm.trans hm) v) (norm_nonneg _)
          (Nat.cast_nonneg _)) (hinv_bd (m - l) (by omega)) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) hM₁_nn)
    _ ≤ ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * M₁ * B_inv :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm))
          (fun _ _ _ ↦ by positivity)
    _ ≤ C := by dsimp [C]; linarith

end WhitneyCover

end WhitneyPOU

end PaperLib.CRHeisenberg
