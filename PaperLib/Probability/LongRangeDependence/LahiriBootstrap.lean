module

public import PaperLib.Probability.LongRangeDependence.StationaryGaussian
public import PaperLib.Probability.SkorokhodSpace.CompactifiedReal
public import PaperLib.Statistics.Resampling.MovingBlockBootstrap

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Lahiri's Moving-Block Bootstrap Sample-Mean CLT under Long-Range Dependence

This module formalizes Lahiri's (1993) moving-block bootstrap (MBB) sample-mean central limit
theorem for subordinated long-range dependent (LRD) stationary Gaussian sequences:

* **MBB block-mean bounds** for degree-$m$ probabilists' Hermite polynomials
  $H_m(X_j)$, including the rescaled $L^2$ polynomial decay and convergence in measure to $0$.
* **Conditional variance consistency and fourth-moment Lyapunov bounds** for centered MBB Hermite
  block sums, combining four-variable Hermite connected-diagram bounds (`HermiteChaos`) with
  cross-block Karamata–Toeplitz decay (`KaramataToeplitz`).
* **Lahiri's (1993) MBB sample-mean CLT** in conditional weak convergence in
  probability (`ProbabilityTheory.TendstoInProbDist`) for both $H_m(X_j)$ (via subsequence
  extraction and the triangular-array Lyapunov/Lindeberg–Feller CLT) and general $L^2(\gamma)$
  transforms $G(X_j)$ of function Hermite rank $m$ (via Hermite decomposition and non-separable
  Slutsky perturbation).

## Main declarations

* `ProbabilityTheory.exists_integral_mbbMean_hermite_sq_le`,
  `ProbabilityTheory.exists_integral_rescaled_mbbMean_hermite_sq_le`,
  `ProbabilityTheory.tendstoInMeasure_rescaled_mbbMean_hermite`: MBB block-mean $L^2$ and
  in-probability bounds for degree-$m$ Hermite polynomials.
* `ProbabilityTheory.integral_mbbCenteredSum_hermite_sq_le`,
  `ProbabilityTheory.exists_integral_mbbCenteredSum_hermite_sq_le`,
  `ProbabilityTheory.tendstoInMeasure_mbbBlockVar_hermite_div_one`,
  `ProbabilityTheory.tendstoInMeasure_mbbBlockFourthMoment_hermite_div_zero`: conditional variance
  consistency and fourth-moment Lyapunov negligibility for MBB Hermite block sums.
* `ProbabilityTheory.tendstoInProbDist_mbbCenteredSum_hermite`,
  `ProbabilityTheory.tendstoInProbDist_mbbCenteredSum_of_functionHermiteRank`: Lahiri's (1993) MBB
  sample-mean conditional CLT for $H_m(X_j)$ and for any $G$ with `HasFunctionHermiteRank G m`.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial
open scoped Asymptotics ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### 1. Private Helpers: Convergence in Measure, `L²`/`L⁴` Hermite Bounds, and MBB Algebra -/

section PrivateHelpers

private lemma tendstoInMeasure_zero_of_tendsto_integral_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf : ∀ᶠ n in atTop, (∀ ω, 0 ≤ f n ω) ∧ Integrable (f n) P)
    (hint : Tendsto (fun n ↦ ∫ ω, f n ω ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using hint.const_mul ε⁻¹ : Tendsto (fun n ↦ ε⁻¹ * ∫ ω, f n ω ∂P) atTop (𝓝 0))
  filter_upwards [hf] with n ⟨hnn, hf_int⟩
  have hset : {ω | ε ≤ ‖f n ω - 0‖} = {ω | ε ≤ f n ω} := by
    ext ω; simp [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
  rw [hset]
  exact (le_inv_mul_iff₀ hε).mpr
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hnn) hf_int ε)

private lemma tendstoInMeasure_of_tendsto_integral_sq_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ᶠ n in atTop, Integrable (fun ω ↦ (f n ω - g ω) ^ 2) P)
    (hint : Tendsto (fun n ↦ ∫ ω, (f n ω - g ω) ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop g := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using hint.const_mul (ε ^ 2)⁻¹ :
      Tendsto (fun n ↦ (ε ^ 2)⁻¹ * ∫ ω, (f n ω - g ω) ^ 2 ∂P) atTop (𝓝 0))
  filter_upwards [hf] with n hf_int
  have hset : {ω | ε ≤ ‖f n ω - g ω‖} = {ω | ε ^ 2 ≤ (f n ω - g ω) ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, ← sq_abs (f n ω - g ω)]
    exact (sq_le_sq₀ hε.le (abs_nonneg _)).symm
  rw [hset]
  exact (le_inv_mul_iff₀ hε2).mpr
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hf_int (ε ^ 2))

private lemma tendstoInMeasure_zero_of_nonneg_of_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : ℕ → Ω → ℝ}
    (hle : ∀ᶠ n in atTop, ∀ ω, 0 ≤ f n ω ∧ f n ω ≤ g n ω)
    (hg : TendstoInMeasure P g atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P f atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hg ⊢
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hg ε hε)
  filter_upwards [hle] with n hn
  refine measureReal_mono fun ω hω ↦ ?_
  have ⟨h0, hfg⟩ := hn ω
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
  rw [abs_of_nonneg h0] at hω; rw [abs_of_nonneg (h0.trans hfg)]
  exact hω.trans hfg

private lemma tendstoInMeasure_add_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f₁ f₂ : ℕ → Ω → ℝ} {g₁ g₂ : Ω → ℝ}
    (h₁ : TendstoInMeasure P f₁ atTop g₁) (h₂ : TendstoInMeasure P f₂ atTop g₂) :
    TendstoInMeasure P (fun n ω ↦ f₁ n ω + f₂ n ω) atTop (fun ω ↦ g₁ ω + g₂ ω) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at h₁ h₂ ⊢
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using (h₁ (ε / 2) (half_pos hε)).add (h₂ (ε / 2) (half_pos hε)))
  have hsub : {ω | ε ≤ ‖f₁ n ω + f₂ n ω - (g₁ ω + g₂ ω)‖} ⊆
      {ω | ε / 2 ≤ ‖f₁ n ω - g₁ ω‖} ∪ {ω | ε / 2 ≤ ‖f₂ n ω - g₂ ω‖} := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hω hnot
    have htri : |f₁ n ω + f₂ n ω - (g₁ ω + g₂ ω)| ≤ |f₁ n ω - g₁ ω| + |f₂ n ω - g₂ ω| := by
      simpa only [show f₁ n ω + f₂ n ω - (g₁ ω + g₂ ω) = (f₁ n ω - g₁ ω) + (f₂ n ω - g₂ ω) by ring]
        using abs_add_le (f₁ n ω - g₁ ω) (f₂ n ω - g₂ ω)
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma tendstoInMeasure_sub_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f₁ f₂ : ℕ → Ω → ℝ} {g₁ g₂ : Ω → ℝ}
    (h₁ : TendstoInMeasure P f₁ atTop g₁) (h₂ : TendstoInMeasure P f₂ atTop g₂) :
    TendstoInMeasure P (fun n ω ↦ f₁ n ω - f₂ n ω) atTop (fun ω ↦ g₁ ω - g₂ ω) := by
  have hneg : TendstoInMeasure P (fun n ω ↦ -f₂ n ω) atTop (fun ω ↦ -g₂ ω) := by
    rw [tendstoInMeasure_iff_measureReal_norm] at h₂ ⊢
    intro ε hε
    refine (h₂ ε hε).congr fun n ↦ congrArg P.real (Set.ext fun ω ↦ ?_)
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, show -f₂ n ω - -g₂ ω = -(f₂ n ω - g₂ ω) by ring,
      abs_neg]
  simpa only [sub_eq_add_neg] using tendstoInMeasure_add_real h₁ hneg

private lemma memLp_two_mbbBlockSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, MemLp (Y j) 2 P) (l i : ℕ) :
    MemLp (fun ω ↦ mbbBlockSum (fun j ↦ Y j ω) l i) 2 P :=
  memLp_finsetSum (Finset.range l) fun s _ ↦ hY (i + s)

private lemma memLp_two_mbbMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, MemLp (Y j) 2 P) (n l : ℕ) :
    MemLp (fun ω ↦ mbbMean (fun j ↦ Y j ω) n l) 2 P :=
  (memLp_finsetSum (Finset.range (n - l + 1)) fun i _ ↦ memLp_two_mbbBlockSum hY l i).const_mul _

private lemma memLp_two_mbbCenteredBlockSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, MemLp (Y j) 2 P) (n l i : ℕ) :
    MemLp (fun ω ↦ mbbCenteredBlockSum (fun j ↦ Y j ω) n l i) 2 P :=
  (memLp_two_mbbBlockSum hY l i).sub ((memLp_two_mbbMean hY n l).const_mul _)

private lemma memLp_two_aeval_poly_seq {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryCenteredGaussianSeq X P r)
    (q : Polynomial ℤ) (i : ℕ) :
    MemLp (fun ω ↦ Polynomial.aeval (X i ω) q) 2 P := by
  have hmem : MemLp (fun z : ℝ ↦ Polynomial.aeval z q) 2 (gaussianReal 0 1) :=
    (TauCeti.memLp_two_eval_gaussianReal 0 1 (q.map (algebraMap ℤ ℝ))).ae_eq
      (Eventually.of_forall fun _ ↦ by simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map])
  exact hX.memLp_two_comp hmem i

private lemma memLp_two_hermite_seq {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryCenteredGaussianSeq X P r) (m i : ℕ) :
    MemLp (fun ω ↦ Polynomial.aeval (X i ω) (Polynomial.hermite m)) 2 P :=
  memLp_two_aeval_poly_seq hX (Polynomial.hermite m) i

private lemma memLp_two_hermite_sq_seq {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryCenteredGaussianSeq X P r) (m i : ℕ) :
    MemLp (fun ω ↦ (Polynomial.aeval (X i ω) (Polynomial.hermite m)) ^ 2) 2 P :=
  (memLp_two_aeval_poly_seq hX (Polynomial.hermite m ^ 2) i).ae_eq
    (Eventually.of_forall fun _ ↦ map_pow ..)

private lemma memLp_two_hermite_mul_seq {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryCenteredGaussianSeq X P r) (m i j : ℕ) :
    MemLp (fun ω ↦ Polynomial.aeval (X i ω) (Polynomial.hermite m) *
      Polynomial.aeval (X j ω) (Polynomial.hermite m)) 2 P := by
  refine (memLp_two_iff_integrable_sq
    ((memLp_two_hermite_seq hX m i).aestronglyMeasurable.mul
      (memLp_two_hermite_seq hX m j).aestronglyMeasurable)).mpr ?_
  exact ((memLp_two_hermite_sq_seq hX m i).integrable_mul
    (memLp_two_hermite_sq_seq hX m j)).congr
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)

private lemma integrable_hermite_mul_four_seq {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryCenteredGaussianSeq X P r)
    (m a b c d : ℕ) :
    Integrable (fun ω ↦ Polynomial.aeval (X a ω) (Polynomial.hermite m) *
      Polynomial.aeval (X b ω) (Polynomial.hermite m) *
      Polynomial.aeval (X c ω) (Polynomial.hermite m) *
      Polynomial.aeval (X d ω) (Polynomial.hermite m)) P :=
  ((memLp_two_hermite_mul_seq hX m a b).integrable_mul
    (memLp_two_hermite_mul_seq hX m c d)).congr
    (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)

private lemma memLp_two_mbbBlockSum_hermite_sq {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} {r : ℕ → ℝ} (hX : IsStationaryCenteredGaussianSeq X P r) (m l u : ℕ) :
    MemLp (fun ω ↦ (mbbBlockSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) l u) ^ 2)
      2 P := by
  have heq : (fun ω ↦ (mbbBlockSum (fun j ↦ Polynomial.aeval (X j ω)
        (Polynomial.hermite m)) l u) ^ 2) =
      fun ω ↦ ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l,
        Polynomial.aeval (X (u + i) ω) (Polynomial.hermite m) *
          Polynomial.aeval (X (u + j) ω) (Polynomial.hermite m) := funext fun ω ↦ by
    rw [mbbBlockSum_def, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
  rw [heq]
  exact memLp_finsetSum (Finset.range l) fun i _ ↦
    memLp_finsetSum (Finset.range l) fun j _ ↦ memLp_two_hermite_mul_seq hX m (u + i) (u + j)

private lemma sum_mbbCenteredBlockSum_sq_eq (Y : ℕ → ℝ) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ∑ i ∈ Finset.range (n - l + 1), (mbbCenteredBlockSum Y n l i) ^ 2 =
      (∑ i ∈ Finset.range (n - l + 1), (mbbBlockSum Y l i) ^ 2) -
        ((n - l + 1 : ℕ) : ℝ) * ((l : ℝ) * mbbMean Y n l) ^ 2 := by
  have hlne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNne : ((n - l + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hsumB : ∑ i ∈ Finset.range (n - l + 1), mbbBlockSum Y l i =
      ((n - l + 1 : ℕ) : ℝ) * ((l : ℝ) * mbbMean Y n l) := by
    rw [mbbMean_def]; field_simp [hlne, hNne]
  have hexp : ∀ i, (mbbCenteredBlockSum Y n l i) ^ 2 =
      (mbbBlockSum Y l i) ^ 2 - 2 * ((l : ℝ) * mbbMean Y n l) * mbbBlockSum Y l i +
        ((l : ℝ) * mbbMean Y n l) ^ 2 := fun i ↦ by rw [mbbCenteredBlockSum_def]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsumB]
  ring

private lemma sum_mbbCenteredBlockSum_sq_le (Y : ℕ → ℝ) (n l : ℕ) :
    ∑ i ∈ Finset.range (n - l + 1), (mbbCenteredBlockSum Y n l i) ^ 2 ≤
      ∑ i ∈ Finset.range (n - l + 1), (mbbBlockSum Y l i) ^ 2 := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp [mbbCenteredBlockSum_def]
  · rw [sum_mbbCenteredBlockSum_sq_eq Y n (Nat.pos_of_ne_zero hl)]
    linarith [show 0 ≤ ((n - l + 1 : ℕ) : ℝ) * ((l : ℝ) * mbbMean Y n l) ^ 2 by positivity]

private lemma sum_integral_mbbCenteredBlockSum_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : ∀ j, MemLp (Y j) 2 P) (n l : ℕ) :
    ∑ i ∈ Finset.range (n - l + 1),
        ∫ ω, (mbbCenteredBlockSum (fun j ↦ Y j ω) n l i) ^ 2 ∂P ≤
      ∑ i ∈ Finset.range (n - l + 1), ∫ ω, (mbbBlockSum (fun j ↦ Y j ω) l i) ^ 2 ∂P := by
  have hc : ∀ i, Integrable (fun ω ↦ (mbbCenteredBlockSum (fun j ↦ Y j ω) n l i) ^ 2) P :=
    fun i ↦ (memLp_two_mbbCenteredBlockSum hY n l i).integrable_sq
  have hb : ∀ i, Integrable (fun ω ↦ (mbbBlockSum (fun j ↦ Y j ω) l i) ^ 2) P :=
    fun i ↦ (memLp_two_mbbBlockSum hY l i).integrable_sq
  rw [← integral_finsetSum _ fun i _ ↦ hc i, ← integral_finsetSum _ fun i _ ↦ hb i]
  exact integral_mono (integrable_finsetSum _ fun i _ ↦ hc i)
    (integrable_finsetSum _ fun i _ ↦ hb i) fun ω ↦ sum_mbbCenteredBlockSum_sq_le _ n l

private lemma mbbCenteredBlockSum_const (c : ℝ) (n l i : ℕ) :
    mbbCenteredBlockSum (fun _ ↦ c) n l i = 0 := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp [mbbCenteredBlockSum_def]
  · rw [mbbCenteredBlockSum_def, mbbBlockSum_const, mbbMean_const c n (Nat.pos_of_ne_zero hl),
      sub_self]

private lemma mbbCenteredSum_const (c : ℝ) (n l p : ℕ) (b : MBBDraw n l p) :
    mbbCenteredSum (fun _ ↦ c) n l p b = 0 := by
  simp [mbbCenteredSum_def, mbbCenteredBlockSum_const]

private lemma mbbCenteredSum_add (Y Z : ℕ → ℝ) (n l p : ℕ) (b : MBBDraw n l p) :
    mbbCenteredSum (fun j ↦ Y j + Z j) n l p b =
      mbbCenteredSum Y n l p b + mbbCenteredSum Z n l p b := by
  simp_rw [mbbCenteredSum_def, mbbCenteredBlockSum_def, mbbBlockSum_add, mbbMean_add]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mbbCenteredSum_smul (c : ℝ) (Y : ℕ → ℝ) (n l p : ℕ) (b : MBBDraw n l p) :
    mbbCenteredSum (fun j ↦ c * Y j) n l p b = c * mbbCenteredSum Y n l p b := by
  simp_rw [mbbCenteredSum_def, mbbCenteredBlockSum_def, mbbBlockSum_smul, mbbMean_smul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_mbbDraw_eval' (n l p : ℕ) (r : Fin p) (g : ℕ → ℝ) :
    ∫ b : MBBDraw n l p, g (b r).val ∂(mbbUnifProb n l p : Measure (MBBDraw n l p)) =
      ((n - l + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n - l + 1), g i := by
  have hmp := measurePreserving_eval
    (fun _ : Fin p ↦ uniformOn (Set.univ : Set (Fin (n - l + 1)))) r
  have hint := integral_map
    (μ := Measure.pi (fun _ : Fin p ↦ uniformOn (Set.univ : Set (Fin (n - l + 1)))))
    (f := fun i : Fin (n - l + 1) ↦ g i.val)
    hmp.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable
  rw [hmp.map_eq, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range] at hint
  simpa only [coe_mbbUnifProb_eq_pi] using hint.symm

private lemma tendsto_toeplitz_abs_pow_div_hermitePartialSumVar {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}
    (h : IsLRDCovarianceSeq r D L) {m : ℕ} (hmD : (m : ℝ) * D < 1) :
    Tendsto (fun k : ℕ ↦
      (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, |r (Int.natAbs ((i : ℤ) - j))| ^ m) /
        hermitePartialSumVar r m k)
      atTop (𝓝 (m.factorial : ℝ)⁻¹) := by
  have hc_pos : 0 < 2 * (m.factorial : ℝ) / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D)) :=
    div_pos (mul_pos two_pos (Nat.cast_pos.mpr m.factorial_pos))
      (mul_pos (sub_pos.mpr hmD) (by linarith))
  have hdiv := (h.tendsto_sum_toeplitz_abs_pow_div hmD).div
    (h.tendsto_hermitePartialSumVar_div hmD) hc_pos.ne'
  have hlim_eq : (2 / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D))) /
      (2 * (m.factorial : ℝ) / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D))) =
      (m.factorial : ℝ)⁻¹ := by
    field_simp [(sub_pos.mpr hmD).ne', (by linarith : (0 : ℝ) < 2 - (m : ℝ) * D).ne',
      (Nat.cast_pos.mpr m.factorial_pos).ne']
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (h.isSlowlyVarying_pow m).eventually_pos]
    with k hk hLk
  have hd_pos : 0 < (k : ℝ) ^ (2 - (m : ℝ) * D) * L k ^ m :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _) hLk
  dsimp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ hd_pos.ne' _ _

private lemma pow_four_sub_le (a b : ℝ) : (a - b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
  linarith [show 0 ≤ (a + b) ^ 4 by positivity, sq_nonneg (a ^ 2 - b ^ 2),
    show 8 * a ^ 4 + 8 * b ^ 4 - (a - b) ^ 4 = (a + b) ^ 4 + 6 * (a ^ 2 - b ^ 2) ^ 2 by ring]

end PrivateHelpers

/-! ### 2. Lahiri's Lemma 3.1: MBB Block-Mean Bounds for `H_m` -/

section MBBMeanBounds

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
  {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}

/-- **MBB block-mean second-moment bound**: for an LRD stationary Gaussian
sequence with `m * D < 1` and block lengths `l n → ∞` with `l n = O(n^(1 - ε))` (`ε > 0`), the
second moment of the MBB conditional mean of `H_m(X_j)` is eventually bounded by a constant multiple
of `hermitePartialSumVar r m n / n ^ 2`. -/
theorem exists_integral_mbbMean_hermite_sq_le
    (hX : IsLRDStationaryGaussianSeq X P r D L) {m : ℕ} (hmD : (m : ℝ) * D < 1)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε)
    (hl_bigO : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε))) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      ∫ ω, (mbbMean (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) n (l n)) ^ 2 ∂P ≤
        C * (hermitePartialSumVar r m n / (n : ℝ) ^ 2) := by
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  have hrat_lim : Tendsto (fun n : ℕ ↦
      ((m.factorial : ℝ) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        |r (Int.natAbs ((i : ℤ) - j))| ^ m) / hermitePartialSumVar r m n) atTop (𝓝 1) := by
    have h1 := (tendsto_toeplitz_abs_pow_div_hermitePartialSumVar hX.lrd hmD).const_mul
      (m.factorial : ℝ)
    rw [mul_inv_cancel₀ hfac_pos.ne'] at h1
    exact h1.congr fun n ↦ by rw [mul_div_assoc]
  refine ⟨8, by norm_num, ?_⟩
  filter_upwards [eventually_one_le_and_two_mul_le_of_isBigO_rpow hl_top hε0 hl_bigO,
    hX.lrd.eventually_hermitePartialSumVar_pos hmD,
    hrat_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n ⟨hl1, h2l⟩ hvn hrat
  have hln : l n ≤ n := by omega
  have hl_pos : (0 : ℝ) < l n := Nat.cast_pos.mpr hl1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN_ge : (n : ℝ) / 2 ≤ ((n - l n + 1 : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 2 * ((n - l n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n - l n + 1))
    linarith
  have hN_pos : (0 : ℝ) < ((n - l n + 1 : ℕ) : ℝ) := by linarith
  have hexp : ∀ ω, (mbbMean (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) n (l n)) ^ 2 =
      (((l n : ℝ) * ((n - l n + 1 : ℕ) : ℝ))⁻¹ ^ 2) *
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          ((mbbEdgeWeight n (l n) i : ℝ) * (mbbEdgeWeight n (l n) j : ℝ)) *
            (Polynomial.aeval (X i ω) (Polynomial.hermite m) *
              Polynomial.aeval (X j ω) (Polynomial.hermite m)) := fun ω ↦ by
    rw [mbbMean_eq_edgeWeight_sum hln, mul_pow, sq (∑ j ∈ Finset.range n, _), Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_ij : ∀ i j : ℕ, Integrable (fun ω ↦
      ((mbbEdgeWeight n (l n) i : ℝ) * (mbbEdgeWeight n (l n) j : ℝ)) *
        (Polynomial.aeval (X i ω) (Polynomial.hermite m) *
          Polynomial.aeval (X j ω) (Polynomial.hermite m))) P := fun i j ↦
    ((memLp_two_hermite_seq hX.stationary m i).integrable_mul
      (memLp_two_hermite_seq hX.stationary m j)).const_mul _
  simp_rw [hexp]
  rw [integral_const_mul, integral_finsetSum (Finset.range n) fun i _ ↦
    integrable_finsetSum (Finset.range n) fun j _ ↦ hint_ij i j]
  simp_rw [integral_finsetSum (Finset.range n) fun j _ ↦ hint_ij _ j, integral_const_mul,
    hX.stationary.integral_hermite_mul_hermite m m]
  simp only [↓reduceIte]
  have hsum_le : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      ((mbbEdgeWeight n (l n) i : ℝ) * (mbbEdgeWeight n (l n) j : ℝ)) *
        ((m.factorial : ℝ) * r (Int.natAbs ((i : ℤ) - j)) ^ m) ≤
      (l n : ℝ) ^ 2 * ((m.factorial : ℝ) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        |r (Int.natAbs ((i : ℤ) - j))| ^ m) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hr_le : r (Int.natAbs ((i : ℤ) - j)) ^ m ≤ |r (Int.natAbs ((i : ℤ) - j))| ^ m := by
      rw [← abs_pow]; exact le_abs_self _
    have hprod_le : (mbbEdgeWeight n (l n) i : ℝ) * (mbbEdgeWeight n (l n) j : ℝ) ≤
        (l n : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul (Nat.cast_le.mpr (mbbEdgeWeight_le n (l n) i))
        (Nat.cast_le.mpr (mbbEdgeWeight_le n (l n) j)) (Nat.cast_nonneg _) hl_pos.le
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_le hfac_pos.le)
      (by positivity)).trans (mul_le_mul_of_nonneg_right hprod_le (by positivity))
  have hinv_le : (((n - l n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 4 / (n : ℝ) ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hN_pos 2) (pow_pos hn_pos 2)]; nlinarith
  calc (((l n : ℝ) * ((n - l n + 1 : ℕ) : ℝ))⁻¹ ^ 2) * _
      ≤ (((l n : ℝ) * ((n - l n + 1 : ℕ) : ℝ))⁻¹ ^ 2) *
          ((l n : ℝ) ^ 2 * ((m.factorial : ℝ) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            |r (Int.natAbs ((i : ℤ) - j))| ^ m)) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = (((n - l n + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
          ((m.factorial : ℝ) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            |r (Int.natAbs ((i : ℤ) - j))| ^ m) := by field_simp [hl_pos.ne', hN_pos.ne']
    _ ≤ (4 / (n : ℝ) ^ 2) * (2 * hermitePartialSumVar r m n) :=
        mul_le_mul hinv_le ((div_le_iff₀ hvn).mp hrat.le) (by positivity) (by positivity)
    _ = 8 * (hermitePartialSumVar r m n / (n : ℝ) ^ 2) := by ring

/-- **Rescaled MBB block-mean $L^2$ polynomial decay**: under `1 ≤ m`, `m * D < 1`, `l n → ∞`,
`0 < ε < 1`, and `l n = O(n^(1 - ε))`, there exist `C > 0` and `η > 0` such that eventually
`((l n)^2 / hermitePartialSumVar r m (l n)) * E[(mbbMean H_m)^2] ≤ C * (l n)^(-η)`. -/
theorem exists_integral_rescaled_mbbMean_hermite_sq_le
    (hX : IsLRDStationaryGaussianSeq X P r D L) {m : ℕ} (hm : 1 ≤ m) (hmD : (m : ℝ) * D < 1)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hl_bigO : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε))) :
    ∃ C > (0 : ℝ), ∃ η > (0 : ℝ), ∀ᶠ n in atTop,
      ((l n : ℝ) ^ 2 / hermitePartialSumVar r m (l n)) *
        ∫ ω, (mbbMean (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) n (l n)) ^ 2 ∂P ≤
        C * (l n : ℝ) ^ (-η) := by
  obtain ⟨C₁, hC₁, hmean⟩ := exists_integral_mbbMean_hermite_sq_le hX hmD hl_top hε0 hl_bigO
  obtain ⟨η, hη, C₂, hC₂, hratio⟩ :=
    hX.exists_hermitePartialSumVar_block_ratio_le_rpow hm hmD hl_top hε0 hε1 hl_bigO
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, η, hη, ?_⟩
  filter_upwards [hmean, hratio,
    hl_top.eventually (hX.lrd.eventually_hermitePartialSumVar_pos hmD)] with n hmn hrat hvl
  calc ((l n : ℝ) ^ 2 / hermitePartialSumVar r m (l n)) *
        ∫ ω, (mbbMean (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) n (l n)) ^ 2 ∂P
      ≤ ((l n : ℝ) ^ 2 / hermitePartialSumVar r m (l n)) *
        (C₁ * (hermitePartialSumVar r m n / (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hmn (div_nonneg (sq_nonneg _) hvl.le)
    _ = C₁ * (((l n : ℝ) / n) ^ 2 * (hermitePartialSumVar r m n / hermitePartialSumVar r m (l n)))
        := by rw [div_pow]; ring
    _ ≤ C₁ * (C₂ * (l n : ℝ) ^ (-η)) := mul_le_mul_of_nonneg_left hrat hC₁.le
    _ = (C₁ * C₂) * (l n : ℝ) ^ (-η) := by ring

/-- The rescaled MBB conditional mean `(l n / hermitePartialSumScale r m (l n)) * mbbMean H_m`
converges in `P`-probability to `0`. -/
theorem tendstoInMeasure_rescaled_mbbMean_hermite
    (hX : IsLRDStationaryGaussianSeq X P r D L) {m : ℕ} (hm : 1 ≤ m) (hmD : (m : ℝ) * D < 1)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hl_bigO : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε))) :
    TendstoInMeasure P
      (fun n ω ↦ (l n : ℝ) / hermitePartialSumScale r m (l n) *
        mbbMean (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) n (l n))
      atTop (fun _ ↦ (0 : ℝ)) := by
  have := hX.stationary.isProbabilityMeasure
  obtain ⟨C, _, η, hη, hbound⟩ :=
    exists_integral_rescaled_mbbMean_hermite_sq_le hX hm hmD hl_top hε0 hε1 hl_bigO
  have hsq_eq : ∀ n ω, ((l n : ℝ) / hermitePartialSumScale r m (l n) *
      mbbMean (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) n (l n) - 0) ^ 2 =
      ((l n : ℝ) ^ 2 / hermitePartialSumVar r m (l n)) *
        (mbbMean (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) n (l n)) ^ 2 :=
    fun n ω ↦ by rw [sub_zero, mul_pow, div_pow, hermitePartialSumScale_sq
      (hX.stationary.hermitePartialSumVar_nonneg m (l n))]
  refine tendstoInMeasure_of_tendsto_integral_sq_sub (Eventually.of_forall fun n ↦ by
    simpa only [hsq_eq] using
      (memLp_two_mbbMean (memLp_two_hermite_seq hX.stationary m) n (l n)).integrable_sq.const_mul _)
    ?_
  have hlim0 : Tendsto (fun n : ℕ ↦ C * (l n : ℝ) ^ (-η)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (((tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop).comp hl_top).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hlim0
  filter_upwards [hbound] with n hn
  simpa only [hsq_eq, integral_const_mul] using hn

end MBBMeanBounds

/-! ### 3. Conditional Variance Consistency and Fourth-Moment Lyapunov Bounds -/

section VarianceAndLyapunov

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
  {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}

/-- Exact non-asymptotic `P`-expectation upper bound for the conditional MBB second moment of
degree-`m` Hermite polynomials of any stationary centered unit-variance Gaussian sequence. -/
theorem integral_mbbCenteredSum_hermite_sq_le
    (hX : IsStationaryCenteredGaussianSeq X P r) (m n l p : ℕ) :
    ∫ ω, (∫ b, (mbbCenteredSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m))
        n l p b) ^ 2 ∂mbbUnifProb n l p) ∂P ≤
      (p : ℝ) * hermitePartialSumVar r m l := by
  have hY := memLp_two_hermite_seq hX m
  simp_rw [integral_mbbCenteredSum_sq]
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum (Finset.range (n - l + 1)) fun i _ ↦
      (memLp_two_mbbCenteredBlockSum hY n l i).integrable_sq]
  have hsum : ∑ i ∈ Finset.range (n - l + 1),
      ∫ ω, (mbbCenteredBlockSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m))
        n l i) ^ 2 ∂P ≤ ((n - l + 1 : ℕ) : ℝ) * hermitePartialSumVar r m l := by
    refine (sum_integral_mbbCenteredBlockSum_sq_le hY n l).trans_eq ?_
    have hterm : ∀ i ∈ Finset.range (n - l + 1),
        ∫ ω, (mbbBlockSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) l i) ^ 2 ∂P =
          hermitePartialSumVar r m l := fun i _ ↦ hX.integral_sum_hermite_shift_sq m i l
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum
    (inv_nonneg.mpr (Nat.cast_nonneg _))) (Nat.cast_nonneg p)).trans_eq ?_
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]

/-- Asymptotic `P`-expectation upper bound for the conditional MBB second moment of degree-`m`
Hermite polynomials of a stationary centered Gaussian sequence. -/
theorem exists_integral_mbbCenteredSum_hermite_sq_le
    (hX : IsStationaryCenteredGaussianSeq X P r) (m : ℕ) (l p : ℕ → ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      ∫ ω, (∫ b, (mbbCenteredSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m))
          n (l n) (p n) b) ^ 2 ∂mbbUnifProb n (l n) (p n)) ∂P ≤
        C * (p n : ℝ) * hermitePartialSumVar r m (l n) :=
  ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ by
    simpa only [one_mul] using integral_mbbCenteredSum_hermite_sq_le hX m n (l n) (p n)⟩

private lemma integral_avg_blockSum_sq_sub_one_sq_le
    (hX : IsStationaryCenteredGaussianSeq X P r) (m n l : ℕ)
    (hv : 0 < hermitePartialSumVar r m l) :
    let N := n - l + 1
    let v := hermitePartialSumVar r m l
    ∫ ω, ((((N : ℝ) * v)⁻¹) *
        ∑ u ∈ Finset.range N,
          (mbbBlockSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) l u) ^ 2 - 1) ^ 2
        ∂P ≤
      ∑ t ∈ (hermiteDiagramTriples m).filter (fun t ↦ 1 ≤ t.2.1 + t.2.2),
        hermiteDiagramWeight m t.1 t.2.1 t.2.2 *
          ((((N : ℝ) ^ 2 * v ^ 2)⁻¹) *
            ∑ u ∈ Finset.range N, ∑ w ∈ Finset.range N,
              ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l,
                ∑ i' ∈ Finset.range l, ∑ j' ∈ Finset.range l,
                  (|r (Int.natAbs ((i : ℤ) - j))| * |r (Int.natAbs ((i' : ℤ) - j'))|) ^ t.1 *
                  (|r (Int.natAbs (((u + i : ℕ) : ℤ) - (w + i' : ℕ)))| *
                    |r (Int.natAbs (((u + j : ℕ) : ℤ) - (w + j' : ℕ)))|) ^ t.2.1 *
                  (|r (Int.natAbs (((u + i : ℕ) : ℤ) - (w + j' : ℕ)))| *
                    |r (Int.natAbs (((u + j : ℕ) : ℤ) - (w + i' : ℕ)))|) ^ t.2.2) := by
  have := hX.isProbabilityMeasure
  intro N v
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  set B : ℕ → Ω → ℝ := fun u ω ↦
    (mbbBlockSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) l u) ^ 2
  have hB_mem : ∀ u, MemLp (B u) 2 P := fun u ↦ memLp_two_mbbBlockSum_hermite_sq hX m l u
  have hB_mean : ∀ u, ∫ ω, B u ω ∂P = v := fun u ↦ hX.integral_sum_hermite_shift_sq m u l
  have hrew : ∀ ω, ((((N : ℝ) * v)⁻¹) * ∑ u ∈ Finset.range N, B u ω - 1) ^ 2 =
      (((N : ℝ) ^ 2 * v ^ 2)⁻¹) *
        ∑ u ∈ Finset.range N, ∑ w ∈ Finset.range N, (B u ω - v) * (B w ω - v) := fun ω ↦ by
    have hdiff : (((N : ℝ) * v)⁻¹) * ∑ u ∈ Finset.range N, B u ω - 1 =
        (((N : ℝ) * v)⁻¹) * ∑ u ∈ Finset.range N, (B u ω - v) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
        inv_mul_cancel₀ (mul_pos hN_pos hv).ne']
    rw [hdiff, mul_pow, inv_pow, mul_pow, sq (∑ u ∈ Finset.range N, (B u ω - v)), Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
  have hint_uw : ∀ u w, Integrable (fun ω ↦ (B u ω - v) * (B w ω - v)) P := fun u w ↦
    ((hB_mem u).sub (memLp_const v)).integrable_mul ((hB_mem w).sub (memLp_const v))
  have hcov_uw : ∀ u w, ∫ ω, (B u ω - v) * (B w ω - v) ∂P =
      ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l,
        ∑ i' ∈ Finset.range l, ∑ j' ∈ Finset.range l,
          ((∫ ω, Polynomial.aeval (X (u + i) ω) (Polynomial.hermite m) *
              Polynomial.aeval (X (u + j) ω) (Polynomial.hermite m) *
              Polynomial.aeval (X (w + i') ω) (Polynomial.hermite m) *
              Polynomial.aeval (X (w + j') ω) (Polynomial.hermite m) ∂P) -
            (∫ ω, Polynomial.aeval (X (u + i) ω) (Polynomial.hermite m) *
              Polynomial.aeval (X (u + j) ω) (Polynomial.hermite m) ∂P) *
            (∫ ω, Polynomial.aeval (X (w + i') ω) (Polynomial.hermite m) *
              Polynomial.aeval (X (w + j') ω) (Polynomial.hermite m) ∂P)) := fun u w ↦ by
    have hmul_int : Integrable (fun ω ↦ B u ω * B w ω) P := (hB_mem u).integrable_mul (hB_mem w)
    have hu_int : Integrable (fun ω ↦ v * B u ω) P := ((hB_mem u).integrable one_le_two).const_mul v
    have hw_int : Integrable (fun ω ↦ v * B w ω) P := ((hB_mem w).integrable one_le_two).const_mul v
    have h12_int : Integrable (fun ω ↦ B u ω * B w ω - v * B u ω) P := hmul_int.sub hu_int
    have h34_int : Integrable (fun ω ↦ v * B w ω - v * v) P := hw_int.sub (integrable_const _)
    have hprod_eq : ∫ ω, (B u ω - v) * (B w ω - v) ∂P = (∫ ω, B u ω * B w ω ∂P) - v * v := by
      have h1 : (fun ω ↦ (B u ω - v) * (B w ω - v)) =
          fun ω ↦ (B u ω * B w ω - v * B u ω) - (v * B w ω - v * v) := funext fun _ ↦ by ring
      rw [h1, integral_sub h12_int h34_int, integral_sub hmul_int hu_int,
        integral_sub hw_int (integrable_const _), integral_const_mul, integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul, hB_mean u, hB_mean w]; ring
    have hBB : ∫ ω, B u ω * B w ω ∂P =
        ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l,
          ∑ i' ∈ Finset.range l, ∑ j' ∈ Finset.range l,
            ∫ ω, Polynomial.aeval (X (u + i) ω) (Polynomial.hermite m) *
              Polynomial.aeval (X (u + j) ω) (Polynomial.hermite m) *
              Polynomial.aeval (X (w + i') ω) (Polynomial.hermite m) *
              Polynomial.aeval (X (w + j') ω) (Polynomial.hermite m) ∂P := by
      have hexp4 : ∀ ω, B u ω * B w ω =
          ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l,
            ∑ i' ∈ Finset.range l, ∑ j' ∈ Finset.range l,
              Polynomial.aeval (X (u + i) ω) (Polynomial.hermite m) *
                Polynomial.aeval (X (u + j) ω) (Polynomial.hermite m) *
                Polynomial.aeval (X (w + i') ω) (Polynomial.hermite m) *
                Polynomial.aeval (X (w + j') ω) (Polynomial.hermite m) := fun ω ↦ by
        have hsq : ∀ s, B s ω = ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l,
            Polynomial.aeval (X (s + i) ω) (Polynomial.hermite m) *
              Polynomial.aeval (X (s + j) ω) (Polynomial.hermite m) := fun s ↦ by
          rw [show B s ω = (∑ i ∈ Finset.range l,
            Polynomial.aeval (X (s + i) ω) (Polynomial.hermite m)) ^ 2 from rfl, sq,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
        rw [hsq u, hsq w]; simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hexp4]
      rw [integral_finsetSum (Finset.range l) fun i _ ↦ integrable_finsetSum (Finset.range l)
        fun j _ ↦ integrable_finsetSum (Finset.range l) fun i' _ ↦
          integrable_finsetSum (Finset.range l) fun j' _ ↦
            integrable_hermite_mul_four_seq hX m (u + i) (u + j) (w + i') (w + j')]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum (Finset.range l) fun j _ ↦ integrable_finsetSum (Finset.range l)
        fun i' _ ↦ integrable_finsetSum (Finset.range l) fun j' _ ↦
          integrable_hermite_mul_four_seq hX m (u + i) (u + j) (w + i') (w + j')]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum (Finset.range l) fun i' _ ↦ integrable_finsetSum (Finset.range l)
        fun j' _ ↦ integrable_hermite_mul_four_seq hX m (u + i) (u + j) (w + i') (w + j')]
      exact Finset.sum_congr rfl fun i' _ ↦ integral_finsetSum (Finset.range l) fun j' _ ↦
        integrable_hermite_mul_four_seq hX m (u + i) (u + j) (w + i') (w + j')
    have hvv : v * v =
        ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l,
          ∑ i' ∈ Finset.range l, ∑ j' ∈ Finset.range l,
            (∫ ω, Polynomial.aeval (X (u + i) ω) (Polynomial.hermite m) *
              Polynomial.aeval (X (u + j) ω) (Polynomial.hermite m) ∂P) *
            (∫ ω, Polynomial.aeval (X (w + i') ω) (Polynomial.hermite m) *
              Polynomial.aeval (X (w + j') ω) (Polynomial.hermite m) ∂P) := by
      have hv_eq : ∀ s : ℕ, v = ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l,
          ∫ ω, Polynomial.aeval (X (s + i) ω) (Polynomial.hermite m) *
            Polynomial.aeval (X (s + j) ω) (Polynomial.hermite m) ∂P := fun s ↦ by
        simp_rw [hX.integral_hermite_mul_hermite m m]; simp only [↓reduceIte, ← Finset.mul_sum]
        dsimp only [v]; rw [hermitePartialSumVar_apply]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          congr 3; push_cast; ring
      rw [congrArg₂ (· * ·) (hv_eq u) (hv_eq w)]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [Finset.mul_sum]
    rw [hprod_eq, hBB, hvv]; simp only [Finset.sum_sub_distrib]
  rw [show (fun ω ↦ ((((N : ℝ) * v)⁻¹) *
    ∑ u ∈ Finset.range N,
      (mbbBlockSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) l u) ^ 2 - 1) ^ 2) =
    fun ω ↦ (((N : ℝ) ^ 2 * v ^ 2)⁻¹) *
      ∑ u ∈ Finset.range N, ∑ w ∈ Finset.range N, (B u ω - v) * (B w ω - v) from funext hrew]
  rw [integral_const_mul, integral_finsetSum (Finset.range N) fun u _ ↦
    integrable_finsetSum (Finset.range N) fun w _ ↦ hint_uw u w]
  simp_rw [integral_finsetSum (Finset.range N) fun w _ ↦ hint_uw _ w, hcov_uw]
  have hterm_le : ∀ u w i j i' j',
      (∫ ω, Polynomial.aeval (X (u + i) ω) (Polynomial.hermite m) *
          Polynomial.aeval (X (u + j) ω) (Polynomial.hermite m) *
          Polynomial.aeval (X (w + i') ω) (Polynomial.hermite m) *
          Polynomial.aeval (X (w + j') ω) (Polynomial.hermite m) ∂P) -
        (∫ ω, Polynomial.aeval (X (u + i) ω) (Polynomial.hermite m) *
          Polynomial.aeval (X (u + j) ω) (Polynomial.hermite m) ∂P) *
        (∫ ω, Polynomial.aeval (X (w + i') ω) (Polynomial.hermite m) *
          Polynomial.aeval (X (w + j') ω) (Polynomial.hermite m) ∂P) ≤
      ∑ t ∈ (hermiteDiagramTriples m).filter (fun t ↦ 1 ≤ t.2.1 + t.2.2),
        hermiteDiagramWeight m t.1 t.2.1 t.2.2 *
          (|r (Int.natAbs ((i : ℤ) - j))| * |r (Int.natAbs ((i' : ℤ) - j'))|) ^ t.1 *
          (|r (Int.natAbs (((u + i : ℕ) : ℤ) - (w + i' : ℕ)))| *
            |r (Int.natAbs (((u + j : ℕ) : ℤ) - (w + j' : ℕ)))|) ^ t.2.1 *
          (|r (Int.natAbs (((u + i : ℕ) : ℤ) - (w + j' : ℕ)))| *
            |r (Int.natAbs (((u + j : ℕ) : ℤ) - (w + i' : ℕ)))|) ^ t.2.2 := by
    intro u w i j i' j'
    have h4 := (le_abs_self _).trans <| abs_cov_hermite_mul_le
      (hX.hasGaussianLaw_quad (u + i) (u + j) (w + i') (w + j'))
      (fun k ↦ by fin_cases k <;> exact hX.integral_eq_zero _)
      (fun k ↦ by fin_cases k <;> exact hX.integral_sq_eq_one _) m
    have hshift : ∀ s a b : ℕ, Int.natAbs (((s + a : ℕ) : ℤ) - (s + b : ℕ)) =
        Int.natAbs ((a : ℤ) - b) := fun s a b ↦ by congr 1; push_cast; ring
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hX.integral_mul_eq, hshift]
      using h4
  have hsum_bound := Finset.sum_le_sum fun u (_ : u ∈ Finset.range N) ↦
    Finset.sum_le_sum fun w (_ : w ∈ Finset.range N) ↦
      Finset.sum_le_sum fun i (_ : i ∈ Finset.range l) ↦
        Finset.sum_le_sum fun j (_ : j ∈ Finset.range l) ↦
          Finset.sum_le_sum fun i' (_ : i' ∈ Finset.range l) ↦
            Finset.sum_le_sum fun j' (_ : j' ∈ Finset.range l) ↦ hterm_le u w i j i' j'
  refine (mul_le_mul_of_nonneg_left hsum_bound (by positivity)).trans_eq ?_
  have hswap : ∀ (s : Finset ℕ) (T : Finset (ℕ × ℕ × ℕ)) (g : ℕ → ℕ × ℕ × ℕ → ℝ),
      (∑ a ∈ s, ∑ t ∈ T, g a t) = ∑ t ∈ T, ∑ a ∈ s, g a t := fun _ _ _ ↦ Finset.sum_comm
  simp_rw [hswap (Finset.range l), hswap (Finset.range N), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]; ring

/-- **Conditional variance consistency for MBB Hermite block sums**: under `1 ≤ m`, `m * D < 1`,
`l n → ∞`, `0 < ε < 1`, and `l n = O(n^(1 - ε))`, the normalized empirical variance of centered
length-`l n` block sums of `H_m(X_j)` converges in `P`-probability to `1`. -/
theorem tendstoInMeasure_mbbBlockVar_hermite_div_one
    (hX : IsLRDStationaryGaussianSeq X P r D L) {m : ℕ} (hm : 1 ≤ m) (hmD : (m : ℝ) * D < 1)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hl_bigO : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε))) :
    TendstoInMeasure P
      (fun n ω ↦ ((((n - l n + 1 : ℕ) : ℝ) * hermitePartialSumVar r m (l n))⁻¹) *
        ∑ i ∈ Finset.range (n - l n + 1),
          (mbbCenteredBlockSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m))
            n (l n) i) ^ 2)
      atTop (fun _ ↦ (1 : ℝ)) := by
  have := hX.stationary.isProbabilityMeasure
  let A : ℕ → Ω → ℝ := fun n ω ↦
    ((((n - l n + 1 : ℕ) : ℝ) * hermitePartialSumVar r m (l n))⁻¹) *
      ∑ u ∈ Finset.range (n - l n + 1),
        (mbbBlockSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) (l n) u) ^ 2
  let B : ℕ → Ω → ℝ := fun n ω ↦
    ((l n : ℝ) ^ 2 / hermitePartialSumVar r m (l n)) *
      (mbbMean (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) n (l n)) ^ 2
  have hA_tend : TendstoInMeasure P A atTop (fun _ ↦ (1 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_integral_sq_sub (Eventually.of_forall fun n ↦
      (((memLp_finsetSum (Finset.range (n - l n + 1)) fun u _ ↦
        memLp_two_mbbBlockSum_hermite_sq hX.stationary m (l n) u).const_mul _).sub
          (memLp_const 1)).integrable_sq) ?_
    have hc_v : 0 < 2 * (m.factorial : ℝ) / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D)) :=
      div_pos (mul_pos two_pos (Nat.cast_pos.mpr m.factorial_pos))
        (mul_pos (sub_pos.mpr hmD) (by linarith))
    let T := (hermiteDiagramTriples m).filter (fun t ↦ 1 ≤ t.2.1 + t.2.2)
    have hdiag_lim : Tendsto (fun n : ℕ ↦ ∑ t ∈ T, hermiteDiagramWeight m t.1 t.2.1 t.2.2 *
        ((((n : ℝ) - l n + 1) ^ 2 * (hermitePartialSumVar r m (l n)) ^ 2)⁻¹ *
          ∑ u ∈ Finset.range (n - l n + 1), ∑ w ∈ Finset.range (n - l n + 1),
            ∑ i ∈ Finset.range (l n), ∑ j ∈ Finset.range (l n),
              ∑ i' ∈ Finset.range (l n), ∑ j' ∈ Finset.range (l n),
                (|r (Int.natAbs ((i : ℤ) - j))| * |r (Int.natAbs ((i' : ℤ) - j'))|) ^ t.1 *
                (|r (Int.natAbs (((u + i : ℕ) : ℤ) - (w + i' : ℕ)))| *
                  |r (Int.natAbs (((u + j : ℕ) : ℤ) - (w + j' : ℕ)))|) ^ t.2.1 *
                (|r (Int.natAbs (((u + i : ℕ) : ℤ) - (w + j' : ℕ)))| *
                  |r (Int.natAbs (((u + j : ℕ) : ℤ) - (w + i' : ℕ)))|) ^ t.2.2))
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ ∈ T, (0 : ℝ) by simp]
      refine tendsto_finsetSum T fun t ht ↦ ?_
      obtain ⟨ht_tri, ht_bc⟩ := Finset.mem_filter.mp ht
      simpa only [mul_zero] using (hX.lrd.tendsto_avg_crossBlock_diagram_zero hmD
        (mem_hermiteDiagramTriples.mp ht_tri) ht_bc hl_top hε0 hl_bigO hc_v
        (hX.lrd.tendsto_hermitePartialSumVar_div hmD)).const_mul
        (hermiteDiagramWeight m t.1 t.2.1 t.2.2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
      hdiag_lim
    filter_upwards [eventually_one_le_and_two_mul_le_of_isBigO_rpow hl_top hε0 hl_bigO,
      hl_top.eventually (hX.lrd.eventually_hermitePartialSumVar_pos hmD)] with n ⟨_, h2l⟩ hvl
    have hcast : ((n - l n + 1 : ℕ) : ℝ) = (n : ℝ) - l n + 1 := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : l n ≤ n), Nat.cast_one]
    simpa only [A, T, hcast] using
      integral_avg_blockSum_sq_sub_one_sq_le hX.stationary m n (l n) hvl
  have hB_tend : TendstoInMeasure P B atTop (fun _ ↦ (0 : ℝ)) := by
    obtain ⟨C, _, η, hη, hbound⟩ :=
      exists_integral_rescaled_mbbMean_hermite_sq_le hX hm hmD hl_top hε0 hε1 hl_bigO
    refine tendstoInMeasure_zero_of_tendsto_integral_nonneg ?_ ?_
    · filter_upwards [hl_top.eventually (hX.lrd.eventually_hermitePartialSumVar_pos hmD)] with n hvl
      exact ⟨fun ω ↦ mul_nonneg (div_nonneg (sq_nonneg _) hvl.le) (sq_nonneg _),
        (memLp_two_mbbMean (memLp_two_hermite_seq hX.stationary m) n (l n)).integrable_sq.const_mul
          _⟩
    · have hlim0 : Tendsto (fun n : ℕ ↦ C * (l n : ℝ) ^ (-η)) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_apply] using
          (((tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop).comp hl_top).const_mul C
      refine squeeze_zero' ?_ ?_ hlim0
      · filter_upwards [hl_top.eventually (hX.lrd.eventually_hermitePartialSumVar_pos hmD)]
          with n hvl
        exact integral_nonneg fun _ ↦ mul_nonneg (div_nonneg (sq_nonneg _) hvl.le) (sq_nonneg _)
      · filter_upwards [hbound] with n hn
        simpa only [B, integral_const_mul] using hn
  have hsub := tendstoInMeasure_sub_real hA_tend hB_tend
  simp only [sub_zero] at hsub
  refine hsub.congr' ?_ EventuallyEq.rfl
  filter_upwards [hl_top.eventually_ge_atTop 1] with n hl1
  refine Eventually.of_forall fun ω ↦ ?_
  have hNne : ((n - l n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  dsimp only [A, B]; rw [sum_mbbCenteredBlockSum_sq_eq _ n hl1, mul_sub]; congr 1
  rw [mul_inv, mul_pow]; field_simp [hNne]

/-- **Fourth-moment Lyapunov negligibility for MBB Hermite block sums**: under `1 ≤ m`,
`m * D < 1`, `l n → ∞`, `l n = O(n^(1 - ε))` (`0 < ε < 1`), and `p n → ∞`, the normalized
fourth-moment Lyapunov ratio of centered length-`l n` block sums of `H_m(X_j)` converges in
`P`-probability to `0`. -/
theorem tendstoInMeasure_mbbBlockFourthMoment_hermite_div_zero
    (hX : IsLRDStationaryGaussianSeq X P r D L) {m : ℕ} (hm : 1 ≤ m) (hmD : (m : ℝ) * D < 1)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hl_bigO : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε)))
    {p : ℕ → ℕ} (hp_top : Tendsto p atTop atTop) :
    TendstoInMeasure P
      (fun n ω ↦ (((p n : ℝ) * ((n - l n + 1 : ℕ) : ℝ) *
          (hermitePartialSumVar r m (l n)) ^ 2)⁻¹) *
        ∑ i ∈ Finset.range (n - l n + 1),
          (mbbCenteredBlockSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m))
            n (l n) i) ^ 4)
      atTop (fun _ ↦ (0 : ℝ)) := by
  have := hX.stationary.isProbabilityMeasure
  let U : ℕ → Ω → ℝ := fun n ω ↦
    8 * (((p n : ℝ) * ((n - l n + 1 : ℕ) : ℝ) * (hermitePartialSumVar r m (l n)) ^ 2)⁻¹) *
      ∑ i ∈ Finset.range (n - l n + 1),
        (mbbBlockSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) (l n) i) ^ 4
  let W : ℕ → Ω → ℝ := fun n ω ↦
    (l n : ℝ) / hermitePartialSumScale r m (l n) *
      mbbMean (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) n (l n)
  let V : ℕ → Ω → ℝ := fun n ω ↦ 8 * (p n : ℝ)⁻¹ * (W n ω) ^ 4
  have hU_tend : TendstoInMeasure P U atTop (fun _ ↦ (0 : ℝ)) := by
    have hint_blk4 : ∀ n i, Integrable (fun ω ↦
        (mbbBlockSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) (l n) i) ^ 4) P :=
      fun n i ↦ by
        simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] using
          (memLp_two_mbbBlockSum_hermite_sq hX.stationary m (l n) i).integrable_sq
    refine tendstoInMeasure_zero_of_tendsto_integral_nonneg
      (Eventually.of_forall fun n ↦ ⟨fun ω ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ by positivity),
        (integrable_finsetSum (Finset.range (n - l n + 1)) fun i _ ↦
          hint_blk4 n i).const_mul _⟩) ?_
    have hupper_lim : Tendsto (fun n : ℕ ↦
        8 * hermiteFourMomentConst m * (p n : ℝ)⁻¹ *
          ((∑ a ∈ Finset.range (l n), ∑ b ∈ Finset.range (l n),
            |r (Int.natAbs ((a : ℤ) - b))| ^ m) / hermitePartialSumVar r m (l n)) ^ 2)
        atTop (𝓝 0) := by
      have hp_inv : Tendsto (fun n : ℕ ↦ (p n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp_top)
      have hrat := (tendsto_toeplitz_abs_pow_div_hermitePartialSumVar hX.lrd hmD).comp hl_top
      simpa only [mul_zero, zero_mul, Function.comp_apply] using
        (hp_inv.const_mul (8 * hermiteFourMomentConst m)).mul (hrat.pow 2)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)) ?_ hupper_lim
    filter_upwards [hp_top.eventually_ge_atTop 1,
      hl_top.eventually (hX.lrd.eventually_hermitePartialSumVar_pos hmD)] with n hp1 hvl
    have hp_pos : (0 : ℝ) < p n := Nat.cast_pos.mpr hp1
    have hN_pos : (0 : ℝ) < ((n - l n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    dsimp only [U]
    rw [integral_const_mul, integral_finsetSum (Finset.range (n - l n + 1)) fun i _ ↦ hint_blk4 n i]
    have hsum4 : ∑ i ∈ Finset.range (n - l n + 1),
        ∫ ω, (mbbBlockSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) (l n) i) ^ 4
          ∂P ≤
        ((n - l n + 1 : ℕ) : ℝ) * (hermiteFourMomentConst m *
          (∑ a ∈ Finset.range (l n), ∑ b ∈ Finset.range (l n),
            |r (Int.natAbs ((a : ℤ) - b))| ^ m) ^ 2) :=
      (Finset.sum_le_sum fun i _ ↦ hX.stationary.integral_sum_hermite_shift_pow_four_le m i
        (l n)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    refine (mul_le_mul_of_nonneg_left hsum4 (by positivity)).trans_eq ?_
    rw [div_pow]; field_simp [hp_pos.ne', hN_pos.ne', hvl.ne']
  have hV_tend : TendstoInMeasure P V atTop (fun _ ↦ (0 : ℝ)) := by
    have hW := tendstoInMeasure_rescaled_mbbMean_hermite hX hm hmD hl_top hε0 hε1 hl_bigO
    rw [tendstoInMeasure_iff_measureReal_norm] at hW ⊢
    intro δ hδ
    have hδ' : 0 < (δ / 8) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hW _ hδ')
    filter_upwards [hp_top.eventually_ge_atTop 1] with n hp1
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, V] at hω ⊢
    have hinv_le : (p n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp1)
    have h4eq : (W n ω) ^ 4 = |W n ω| ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [abs_of_nonneg (by positivity), h4eq] at hω
    have h4 : δ / 8 ≤ |W n ω| ^ 4 := by nlinarith [pow_nonneg (abs_nonneg (W n ω)) 4]
    have hr := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast |W n ω| 4, ← Real.rpow_mul (abs_nonneg _),
      show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
  have hUV := tendstoInMeasure_add_real hU_tend hV_tend
  simp only [add_zero] at hUV
  refine tendstoInMeasure_zero_of_nonneg_of_le ?_ hUV
  filter_upwards [hp_top.eventually_ge_atTop 1,
    hl_top.eventually (hX.lrd.eventually_hermitePartialSumVar_pos hmD)] with n hp1 hvl ω
  have hp_pos : (0 : ℝ) < p n := Nat.cast_pos.mpr hp1
  have hN_pos : (0 : ℝ) < ((n - l n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity), ?_⟩
  have h4sum : ∑ i ∈ Finset.range (n - l n + 1),
      (mbbCenteredBlockSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m))
        n (l n) i) ^ 4 ≤
      8 * (∑ i ∈ Finset.range (n - l n + 1),
        (mbbBlockSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)) (l n) i) ^ 4) +
      8 * ((n - l n + 1 : ℕ) : ℝ) *
        ((l n : ℝ) * mbbMean (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m))
          n (l n)) ^ 4 :=
    (Finset.sum_le_sum fun i _ ↦ pow_four_sub_le _ _).trans_eq (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]; ring)
  refine (mul_le_mul_of_nonneg_left h4sum (by positivity)).trans_eq ?_
  dsimp only [U, V, W]
  have hd4 : (hermitePartialSumScale r m (l n)) ^ 4 = (hermitePartialSumVar r m (l n)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hermitePartialSumScale_sq hvl.le]
  rw [mul_add]; congr 1
  · ring
  · rw [mul_pow, mul_pow, div_pow, hd4]; field_simp [hp_pos.ne', hN_pos.ne', hvl.ne']

end VarianceAndLyapunov

/-! ### 4. Lahiri's (1993) Moving-Block Bootstrap Sample-Mean CLT (Theorem B) -/

section LahiriCLT

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
  {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}

/-- **Lahiri's (1993) MBB sample-mean CLT for `H_m(X_j)`**: for an LRD stationary Gaussian
sequence with `1 ≤ m`, `m * D < 1`, block lengths `l n → ∞` satisfying `l n = O(n^(1 - ε))`
(`0 < ε < 1`), and block counts `p n → ∞`, the standardized conditional MBB distribution of
`mbbCenteredSum (H_m ∘ X)` converges weakly in `P`-probability to `gaussianReal 0 1`. -/
theorem tendstoInProbDist_mbbCenteredSum_hermite
    (hX : IsLRDStationaryGaussianSeq X P r D L) {m : ℕ} (hm : 1 ≤ m) (hmD : (m : ℝ) * D < 1)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hl_bigO : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε)))
    {p : ℕ → ℕ} (hp_top : Tendsto p atTop atTop) :
    TendstoInProbDist
      (fun n ω ↦ mbbCondLaw n (l n) (p n)
        (fun b ↦ (Real.sqrt (p n : ℝ) * hermitePartialSumScale r m (l n))⁻¹ *
          mbbCenteredSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m))
            n (l n) (p n) b))
      ⟨gaussianReal 0 1, inferInstance⟩ P := by
  intro φ hφ
  obtain ⟨ψ₁, hψ₁, hae_var⟩ := exists_subseq_ae_tendsto_of_tendstoInMeasure <|
    (tendstoInMeasure_mbbBlockVar_hermite_div_one hX hm hmD hl_top hε0 hε1
      hl_bigO).comp hφ.tendsto_atTop
  obtain ⟨ψ₂, hψ₂, hae_lyap⟩ := exists_subseq_ae_tendsto_of_tendstoInMeasure <|
    (tendstoInMeasure_mbbBlockFourthMoment_hermite_div_zero hX hm hmD hl_top
      hε0 hε1 hl_bigO hp_top).comp (hφ.comp hψ₁).tendsto_atTop
  refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, ?_⟩
  let τ : ℕ → ℕ := fun k ↦ φ (ψ₁ (ψ₂ k))
  have hτ_top : Tendsto τ atTop atTop := (hφ.comp (hψ₁.comp hψ₂)).tendsto_atTop
  filter_upwards [hae_var, hae_lyap] with ω hω_var hω_lyap
  let Y : ℕ → ℝ := fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m)
  let s : ℕ → ℝ := fun k ↦ (Real.sqrt (p (τ k) : ℝ) * hermitePartialSumScale r m (l (τ k)))⁻¹
  let Z : (k : ℕ) → ℕ → MBBDraw (τ k) (l (τ k)) (p (τ k)) → ℝ := fun k j b ↦
    if hj : j < p (τ k) then s k * mbbCenteredBlockSum Y (τ k) (l (τ k)) (b ⟨j, hj⟩).val else 0
  let μ : (k : ℕ) → Measure (MBBDraw (τ k) (l (τ k)) (p (τ k))) :=
    fun k ↦ (mbbUnifProb (τ k) (l (τ k)) (p (τ k)) : Measure _)
  have hlyap : Tendsto (fun k ↦ ∑ j ∈ Finset.range (p (τ k)),
      ∫ b, |Z k j b| ^ (2 + (2 : ℝ)) ∂μ k) atTop (𝓝 0) := by
    refine hω_lyap.congr' ?_
    filter_upwards [(hp_top.comp hτ_top).eventually_ge_atTop 1,
      (hl_top.comp hτ_top).eventually (hX.lrd.eventually_hermitePartialSumVar_pos hmD)]
      with k hp1 hvl
    dsimp only [Function.comp_apply] at hp1 hvl ⊢
    have hp_pos : (0 : ℝ) < p (τ k) := Nat.cast_pos.mpr hp1
    have hN_pos : (0 : ℝ) < ((τ k - l (τ k) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hterm : ∀ j ∈ Finset.range (p (τ k)), ∫ b, |Z k j b| ^ (2 + (2 : ℝ)) ∂μ k =
        (s k) ^ 4 * (((τ k - l (τ k) + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i ∈ Finset.range (τ k - l (τ k) + 1),
            (mbbCenteredBlockSum Y (τ k) (l (τ k)) i) ^ 4) := fun j hj ↦ by
      have hjp : j < p (τ k) := Finset.mem_range.mp hj
      have hpow : (fun b ↦ |Z k j b| ^ (2 + (2 : ℝ))) =
          fun b ↦ (s k) ^ 4 * (mbbCenteredBlockSum Y (τ k) (l (τ k)) (b ⟨j, hjp⟩).val) ^ 4 :=
        funext fun b ↦ by
          simp only [Z, dite_eq_left hjp, show (2 : ℝ) + 2 = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
          rw [show |s k * mbbCenteredBlockSum Y (τ k) (l (τ k)) (b ⟨j, hjp⟩).val| ^ 4 =
            (s k * mbbCenteredBlockSum Y (τ k) (l (τ k)) (b ⟨j, hjp⟩).val) ^ 4 by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs], mul_pow]
      rw [hpow, integral_const_mul, integral_mbbDraw_eval' (τ k) (l (τ k)) (p (τ k)) ⟨j, hjp⟩
        (fun i ↦ (mbbCenteredBlockSum Y (τ k) (l (τ k)) i) ^ 4)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hs4 : (s k) ^ 4 = ((p (τ k) : ℝ) ^ 2 * (hermitePartialSumVar r m (l (τ k))) ^ 2)⁻¹ := by
      dsimp only [s]
      rw [inv_pow, mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul,
        Real.sq_sqrt hp_pos.le, hermitePartialSumScale_sq hvl.le]
    rw [hs4]; dsimp only [τ, Y]; field_simp [hp_pos.ne', hN_pos.ne', hvl.ne']
  have hlind : IsLindebergArray Z (fun k ↦ p (τ k)) μ :=
    isLindebergArray_of_lyapunov (by norm_num : (0 : ℝ) < 2)
      (fun _ _ _ ↦ Measurable.of_discrete.aestronglyMeasurable)
      (fun _ _ _ ↦ Integrable.of_finite) hlyap
  have hindep : ∀ k, iIndepFun ((Finset.range (p (τ k))).restrict (Z k)) (μ k) := fun k ↦ by
    let e : (Finset.range (p (τ k))) → Fin (p (τ k)) := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have he_inj : Function.Injective e := fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
    have hcomp : (Finset.range (p (τ k))).restrict (Z k) =
        (fun (r : Fin (p (τ k))) (b : MBBDraw (τ k) (l (τ k)) (p (τ k))) ↦
          s k * mbbCenteredBlockSum Y (τ k) (l (τ k)) (b r).val) ∘ e := by
      ext j b; simp [Z, e, Finset.mem_range.mp j.2]
    rw [hcomp]
    exact (iIndepFun_mbbDraw_eval (τ k) (l (τ k)) (p (τ k))
      (fun i : Fin (τ k - l (τ k) + 1) ↦ s k * mbbCenteredBlockSum Y (τ k) (l (τ k)) i.val)).precomp
      (g := e) he_inj
  have hmean : ∀ k, ∀ j < p (τ k), ∫ b, Z k j b ∂μ k = 0 := fun k j hj ↦ by
    have heq : Z k j = fun b ↦ s k * mbbCenteredBlockSum Y (τ k) (l (τ k)) (b ⟨j, hj⟩).val :=
      funext fun b ↦ by simp [Z, hj]
    rw [heq, integral_const_mul, integral_mbbDraw_eval' (τ k) (l (τ k)) (p (τ k)) ⟨j, hj⟩
      (mbbCenteredBlockSum Y (τ k) (l (τ k))), sum_mbbCenteredBlockSum_eq_zero, mul_zero, mul_zero]
  have hvar : Tendsto (fun k ↦ ∑ j ∈ Finset.range (p (τ k)), ∫ b, (Z k j b) ^ 2 ∂μ k)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    have hω_v : Tendsto (fun k ↦
        ((((τ k - l (τ k) + 1 : ℕ) : ℝ) * hermitePartialSumVar r m (l (τ k)))⁻¹) *
          ∑ i ∈ Finset.range (τ k - l (τ k) + 1),
            (mbbCenteredBlockSum Y (τ k) (l (τ k)) i) ^ 2) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
      rw [NNReal.coe_one]; exact hω_var.comp hψ₂.tendsto_atTop
    refine hω_v.congr' ?_
    filter_upwards [(hp_top.comp hτ_top).eventually_ge_atTop 1,
      (hl_top.comp hτ_top).eventually (hX.lrd.eventually_hermitePartialSumVar_pos hmD)]
      with k hp1 hvl
    dsimp only [Function.comp_apply] at hp1 hvl
    have hp_pos : (0 : ℝ) < p (τ k) := Nat.cast_pos.mpr hp1
    have hN_pos : (0 : ℝ) < ((τ k - l (τ k) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hterm : ∀ j ∈ Finset.range (p (τ k)), ∫ b, (Z k j b) ^ 2 ∂μ k =
        (s k) ^ 2 * (((τ k - l (τ k) + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i ∈ Finset.range (τ k - l (τ k) + 1),
            (mbbCenteredBlockSum Y (τ k) (l (τ k)) i) ^ 2) := fun j hj ↦ by
      have hjp : j < p (τ k) := Finset.mem_range.mp hj
      have hsq : (fun b ↦ (Z k j b) ^ 2) =
          fun b ↦ (s k) ^ 2 * (mbbCenteredBlockSum Y (τ k) (l (τ k)) (b ⟨j, hjp⟩).val) ^ 2 :=
        funext fun b ↦ by simp [Z, dite_eq_left hjp, mul_pow]
      rw [hsq, integral_const_mul, integral_mbbDraw_eval' (τ k) (l (τ k)) (p (τ k)) ⟨j, hjp⟩
        (fun i ↦ (mbbCenteredBlockSum Y (τ k) (l (τ k)) i) ^ 2)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hs2 : (s k) ^ 2 = ((p (τ k) : ℝ) * hermitePartialSumVar r m (l (τ k)))⁻¹ := by
      dsimp only [s]
      rw [inv_pow, mul_pow, Real.sq_sqrt hp_pos.le, hermitePartialSumScale_sq hvl.le]
    rw [hs2]; field_simp [hp_pos.ne', hN_pos.ne', hvl.ne']
  refine (hlind.tendsto_probabilityMeasure_map_sum hindep hmean hvar).congr fun k ↦
    ProbabilityMeasure.toMeasure_injective ?_
  change (μ k).map (fun b ↦ ∑ j ∈ Finset.range (p (τ k)), Z k j b) =
    (μ k).map (fun b ↦ s k * mbbCenteredSum Y (τ k) (l (τ k)) (p (τ k)) b)
  congr 1; ext b
  rw [mbbCenteredSum_def, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j ↦ Z k j b)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Z, i.isLt]

private lemma tendstoInMeasure_mbbRemainder_prob_gt
    (hX : IsLRDStationaryGaussianSeq X P r D L) {R_G : ℝ → ℝ} {m : ℕ}
    (hR_mem : MemLp R_G 2 (gaussianReal 0 1)) (hR_vanish : ∀ q < m + 1, hermiteCoeff R_G q = 0)
    (hmD : (m : ℝ) * D < 1) {l p : ℕ → ℕ} (hl_top : Tendsto l atTop atTop)
    (hp_top : Tendsto p atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    TendstoInMeasure P
      (fun n ω ↦ (mbbUnifProb n (l n) (p n) : Measure _).real
        {b | δ < ‖(Real.sqrt (p n : ℝ) * hermitePartialSumScale r m (l n))⁻¹ *
          mbbCenteredSum (fun j ↦ R_G (X j ω)) n (l n) (p n) b‖})
      atTop 0 := by
  have := hX.stationary.isProbabilityMeasure
  let s : ℕ → ℝ := fun n ↦ (Real.sqrt (p n : ℝ) * hermitePartialSumScale r m (l n))⁻¹
  let R_rem : (n : ℕ) → Ω → MBBDraw n (l n) (p n) → ℝ := fun n ω b ↦
    s n * mbbCenteredSum (fun j ↦ R_G (X j ω)) n (l n) (p n) b
  let T : ℝ := ∑' q : ℕ, hermiteCoeff R_G (q + (m + 1)) ^ 2 / ((q + (m + 1)).factorial : ℝ)
  have hT_nn : 0 ≤ T := tsum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hRX : ∀ j, MemLp (fun ω ↦ R_G (X j ω)) 2 P := fun j ↦ hX.stationary.memLp_two_comp hR_mem j
  have hblk_R : ∀ (k i : ℕ),
      ∫ ω, (mbbBlockSum (fun j ↦ R_G (X j ω)) k i) ^ 2 ∂P ≤
        T * ∑ a ∈ Finset.range k, ∑ b ∈ Finset.range k,
          |r (Int.natAbs ((a : ℤ) - b))| ^ (m + 1) := fun k i ↦ by
    have hint_ab : ∀ a b : ℕ, Integrable (fun ω ↦ R_G (X (i + a) ω) * R_G (X (i + b) ω)) P :=
      fun a b ↦ (hRX (i + a)).integrable_mul (hRX (i + b))
    have hexp : ∀ ω, (mbbBlockSum (fun j ↦ R_G (X j ω)) k i) ^ 2 =
        ∑ a ∈ Finset.range k, ∑ b ∈ Finset.range k, R_G (X (i + a) ω) * R_G (X (i + b) ω) :=
      fun ω ↦ by rw [mbbBlockSum_def, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.mul_sum ..
    simp_rw [hexp]
    rw [integral_finsetSum (Finset.range k) fun a _ ↦
      integrable_finsetSum (Finset.range k) fun b _ ↦ hint_ab a b]
    simp_rw [integral_finsetSum (Finset.range k) fun b _ ↦ hint_ab _ b, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    have hcov := (le_abs_self _).trans <| abs_integral_mul_le_pow_mul_tail_of_bivariateGaussian
      (hX.stationary.hasGaussianLaw_pair (i + a) (i + b))
      (hX.stationary.integral_eq_zero _) (hX.stationary.integral_eq_zero _)
      (hX.stationary.integral_sq_eq_one _) (hX.stationary.integral_sq_eq_one _) hR_mem hR_vanish
    rw [hX.stationary.integral_mul_eq (i + a) (i + b),
      show Int.natAbs (((i + a : ℕ) : ℤ) - (i + b : ℕ)) = Int.natAbs ((a : ℤ) - b) by
        congr 1; push_cast; ring] at hcov
    exact hcov.trans_eq (mul_comm _ T)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hX.lrd.eventually_hermitePartialSumVar_pos hmD)
  let v' : ℕ → ℝ := fun k ↦ if k < K₀ then 1 else hermitePartialSumVar r m k
  have hc_v : 0 < 2 * (m.factorial : ℝ) / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D)) :=
    div_pos (mul_pos two_pos (Nat.cast_pos.mpr m.factorial_pos))
      (mul_pos (sub_pos.mpr hmD) (by linarith))
  obtain ⟨γ, hγ, C_rem, _, htoepl_succ⟩ := hX.lrd.exists_sum_toeplitz_abs_pow_succ_div_le hmD
    (v := v') (fun k _ ↦ if hk : k < K₀ then by simp [v', hk]
      else by simpa [v', hk] using hK₀ k (not_lt.mp hk))
    hc_v ((hX.lrd.tendsto_hermitePartialSumVar_div hmD).congr'
      (eventually_atTop.mpr ⟨K₀, fun k hk ↦ by dsimp only [v']; rw [ite_eq_right (not_lt.mpr hk)]⟩))
  let g : ℕ → Ω → ℝ := fun n ω ↦
    (δ ^ 2)⁻¹ * ∫ b, (R_rem n ω b) ^ 2 ∂(mbbUnifProb n (l n) (p n) : Measure _)
  have hg_eq : ∀ n ω, g n ω = (δ ^ 2)⁻¹ * ((s n) ^ 2 * ((p n : ℝ) *
      (((n - l n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (n - l n + 1),
          (mbbCenteredBlockSum (fun j ↦ R_G (X j ω)) n (l n) i) ^ 2))) := fun n ω ↦ by
    dsimp only [g, R_rem]
    simp only [mul_pow, integral_const_mul, integral_mbbCenteredSum_sq]
  have hg_tend : TendstoInMeasure P g atTop (fun _ ↦ (0 : ℝ)) := by
    refine tendstoInMeasure_zero_of_tendsto_integral_nonneg
      (Eventually.of_forall fun n ↦ ⟨fun ω ↦ mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ sq_nonneg _), by
        rw [show g n = _ from funext (hg_eq n)]
        exact (((((integrable_finsetSum (Finset.range (n - l n + 1)) fun i _ ↦
          (memLp_two_mbbCenteredBlockSum hRX n (l n) i).integrable_sq).const_mul _).const_mul
            _).const_mul _).const_mul _)⟩) ?_
    have hlim0 : Tendsto (fun n : ℕ ↦ (δ ^ 2)⁻¹ * (T * (C_rem * (l n : ℝ) ^ (-γ))))
        atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        ((((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).comp hl_top).const_mul
          C_rem).const_mul T |>.const_mul (δ ^ 2)⁻¹
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)) ?_ hlim0
    filter_upwards [hp_top.eventually_ge_atTop 1, hl_top.eventually_ge_atTop (max 1 K₀)]
      with n hp1 hlK
    have hl1 : 1 ≤ l n := (le_max_left 1 K₀).trans hlK
    have hlK₀ : K₀ ≤ l n := (le_max_right 1 K₀).trans hlK
    have hvl : 0 < hermitePartialSumVar r m (l n) := hK₀ (l n) hlK₀
    have hp_pos : (0 : ℝ) < p n := Nat.cast_pos.mpr hp1
    have hN_pos : (0 : ℝ) < ((n - l n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hs2p : (s n) ^ 2 * (p n : ℝ) = (hermitePartialSumVar r m (l n))⁻¹ := by
      dsimp only [s]
      rw [inv_pow, mul_pow, Real.sq_sqrt hp_pos.le, hermitePartialSumScale_sq hvl.le]
      field_simp [hp_pos.ne', hvl.ne']
    simp_rw [hg_eq]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum (Finset.range (n - l n + 1)) fun i _ ↦
        (memLp_two_mbbCenteredBlockSum hRX n (l n) i).integrable_sq]
    have hle_blk : ∑ i ∈ Finset.range (n - l n + 1),
        ∫ ω, (mbbCenteredBlockSum (fun j ↦ R_G (X j ω)) n (l n) i) ^ 2 ∂P ≤
        ((n - l n + 1 : ℕ) : ℝ) * (T * ∑ a ∈ Finset.range (l n), ∑ b ∈ Finset.range (l n),
          |r (Int.natAbs ((a : ℤ) - b))| ^ (m + 1)) :=
      (sum_integral_mbbCenteredBlockSum_sq_le hRX n (l n)).trans <|
        (Finset.sum_le_sum fun i _ ↦ hblk_R (l n) i).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hsucc := htoepl_succ (l n) hl1
    simp only [v', ite_eq_right (not_lt.mpr hlK₀)] at hsucc
    calc (δ ^ 2)⁻¹ * ((s n) ^ 2 * ((p n : ℝ) * (((n - l n + 1 : ℕ) : ℝ)⁻¹ * _)))
        ≤ (δ ^ 2)⁻¹ * ((s n) ^ 2 * ((p n : ℝ) * (((n - l n + 1 : ℕ) : ℝ)⁻¹ *
            (((n - l n + 1 : ℕ) : ℝ) * (T * ∑ a ∈ Finset.range (l n), ∑ b ∈ Finset.range (l n),
              |r (Int.natAbs ((a : ℤ) - b))| ^ (m + 1)))))) := by gcongr
      _ = (δ ^ 2)⁻¹ * (T * ((∑ a ∈ Finset.range (l n), ∑ b ∈ Finset.range (l n),
            |r (Int.natAbs ((a : ℤ) - b))| ^ (m + 1)) / hermitePartialSumVar r m (l n))) := by
          rw [inv_mul_cancel_left₀ hN_pos.ne', ← mul_assoc ((s n) ^ 2), hs2p, div_eq_inv_mul]; ring
      _ ≤ (δ ^ 2)⁻¹ * (T * (C_rem * (l n : ℝ) ^ (-γ))) := by gcongr
  refine tendstoInMeasure_zero_of_nonneg_of_le (Eventually.of_forall fun n ω ↦ ?_) hg_tend
  refine ⟨measureReal_nonneg, ?_⟩
  have hsub : {b : MBBDraw n (l n) (p n) | δ < ‖R_rem n ω b‖} ⊆
      {b | δ ^ 2 ≤ (R_rem n ω b) ^ 2} := fun b hb ↦ by
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hb ⊢
    rw [← sq_abs (R_rem n ω b)]; exact pow_le_pow_left₀ hδ.le hb.le 2
  exact (measureReal_mono hsub).trans <| (le_inv_mul_iff₀ (sq_pos_of_pos hδ)).mpr
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      Integrable.of_finite (δ ^ 2))

/-- **Lahiri's MBB sample-mean conditional CLT**: for an LRD stationary Gaussian sequence
with `m * D < 1`, any `G : ℝ → ℝ` with function Hermite rank `m`, block lengths `l n → ∞` with
`l n = O(n^(1 - ε))` (`0 < ε < 1`), and block counts `p n → ∞`, the standardized conditional MBB
distribution of `mbbCenteredSum (G ∘ X)` converges weakly in `P`-probability to
`gaussianReal 0 (((hermiteCoeff G m / m!) ^ 2).toNNReal)`. -/
theorem tendstoInProbDist_mbbCenteredSum_of_functionHermiteRank
    (hX : IsLRDStationaryGaussianSeq X P r D L) {G : ℝ → ℝ} {m : ℕ}
    (hG : HasFunctionHermiteRank G m) (hmD : (m : ℝ) * D < 1)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hl_bigO : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε)))
    {p : ℕ → ℕ} (hp_top : Tendsto p atTop atTop) :
    TendstoInProbDist
      (fun n ω ↦ mbbCondLaw n (l n) (p n)
        (fun b ↦ (Real.sqrt (p n : ℝ) * hermitePartialSumScale r m (l n))⁻¹ *
          mbbCenteredSum (fun j ↦ G (X j ω)) n (l n) (p n) b))
      ⟨gaussianReal 0 (((hermiteCoeff G m / (m.factorial : ℝ)) ^ 2).toNNReal), inferInstance⟩ P :=
  by
  let c : ℝ := hermiteCoeff G m / (m.factorial : ℝ)
  let μ_G : ℝ := ∫ z, G z ∂gaussianReal 0 1
  let R_G : ℝ → ℝ := fun z ↦ G z - μ_G - c * Polynomial.aeval z (Polynomial.hermite m)
  let s : ℕ → ℝ := fun n ↦ (Real.sqrt (p n : ℝ) * hermitePartialSumScale r m (l n))⁻¹
  let Y_main : (n : ℕ) → Ω → MBBDraw n (l n) (p n) → ℝ := fun n ω b ↦
    c * (s n * mbbCenteredSum (fun j ↦ Polynomial.aeval (X j ω) (Polynomial.hermite m))
      n (l n) (p n) b)
  let R_rem : (n : ℕ) → Ω → MBBDraw n (l n) (p n) → ℝ := fun n ω b ↦
    s n * mbbCenteredSum (fun j ↦ R_G (X j ω)) n (l n) (p n) b
  have hdecomp : ∀ n ω b,
      s n * mbbCenteredSum (fun j ↦ G (X j ω)) n (l n) (p n) b =
        Y_main n ω b + R_rem n ω b := fun n ω b ↦ by
    have hpt : (fun j ↦ G (X j ω)) =
        fun j ↦ (c * Polynomial.aeval (X j ω) (Polynomial.hermite m) + R_G (X j ω)) + μ_G :=
      funext fun j ↦ by dsimp only [R_G]; ring
    rw [hpt, mbbCenteredSum_add, mbbCenteredSum_const, add_zero, mbbCenteredSum_add,
      mbbCenteredSum_smul]
    dsimp only [Y_main, R_rem]; ring
  have hmain : TendstoInProbDist (fun n ω ↦ (mbbUnifProb n (l n) (p n)).map (Y_main n ω))
      ⟨gaussianReal 0 ((c ^ 2).toNNReal), inferInstance⟩ P := by
    let ν₁ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
    have h1 := (tendstoInProbDist_mbbCenteredSum_hermite hX hG.one_le hmD hl_top hε0 hε1
      hl_bigO hp_top).map_continuous (continuous_const_mul c)
    have hlaw_eq : ν₁.map (c * ·) = ⟨gaussianReal 0 ((c ^ 2).toNNReal), inferInstance⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change (gaussianReal 0 1).map (c * ·) = gaussianReal 0 ((c ^ 2).toNNReal)
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1; exact Subtype.ext (Real.coe_toNNReal _ (sq_nonneg c)).symm
    change TendstoInProbDist _ (ν₁.map (c * ·)) P at h1
    rw [hlaw_eq] at h1
    refine (TendstoInProbDist.congr fun n ↦ Eventually.of_forall fun ω ↦ ?_).mp h1
    rw [mbbCondLaw_comp n (l n) (p n) _ (continuous_const_mul c).measurable, mbbCondLaw_def]; rfl
  have h1_mem : MemLp (fun z ↦ G z - μ_G) 2 (gaussianReal 0 1) := hG.memLp.sub (memLp_const μ_G)
  have h2_mem : MemLp (fun z ↦ c * Polynomial.aeval z (Polynomial.hermite m)) 2
      (gaussianReal 0 1) := (hasFunctionHermiteRank_hermite hG.one_le).memLp.const_mul c
  have hR_vanish : ∀ q < m + 1, hermiteCoeff R_G q = 0 := fun q hq ↦ by
    have hcoeff : hermiteCoeff R_G q = hermiteCoeff G q - (if q = 0 then μ_G else 0) -
        c * (if q = m then (m.factorial : ℝ) else 0) := by
      dsimp only [R_G]
      rw [hermiteCoeff_sub h1_mem h2_mem, hermiteCoeff_sub hG.memLp (memLp_const μ_G),
        hermiteCoeff_const, hermiteCoeff_const_mul, hermiteCoeff_hermite]
    rw [hcoeff]
    have hm0 : m ≠ 0 := by have := hG.one_le; omega
    rcases eq_or_ne q 0 with rfl | hq0
    · simp only [↓reduceIte, ite_eq_right hm0.symm, mul_zero, hermiteCoeff_zero, μ_G, sub_self]
    · rcases eq_or_ne q m with rfl | hqm
      · simp only [ite_eq_right hm0, sub_zero, ↓reduceIte, c]
        rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.factorial_ne_zero), sub_self]
      · simp only [ite_eq_right hq0, ite_eq_right hqm, mul_zero, sub_zero]
        exact hG.hermiteCoeff_eq_zero (Nat.one_le_iff_ne_zero.mpr hq0) (by omega)
  have hslut := tendstoInProbDist_add_of_tendstoInMeasure_prob_norm_gt
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable) hmain
    (fun δ hδ ↦ tendstoInMeasure_mbbRemainder_prob_gt hX (h1_mem.sub h2_mem) hR_vanish hmD hl_top
      hp_top hδ)
  refine (TendstoInProbDist.congr fun n ↦ Eventually.of_forall fun ω ↦ ?_).mp hslut
  rw [mbbCondLaw_def]; congr 1; exact funext fun b ↦ (hdecomp n ω b).symm

end LahiriCLT

end ProbabilityTheory
