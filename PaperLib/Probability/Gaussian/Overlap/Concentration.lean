module

public import PaperLib.Probability.Gaussian.Overlap.Basic

import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Sharp Sub-Gaussian Concentration of Correlated Gaussian Inner Products and Parameter Optimality

This module establishes the sharp joint Euclidean Lipschitz bound and two-sided sub-Gaussian
concentration inequality for normalized correlated inner products
`N⁻¹ * ⟪A g, A (gaussianCorrInterp τ g g')⟫` under `stdGaussian × stdGaussian`, together with
linear equality witnesses attaining the $L^2$ slope bound and a counterexample demonstrating that
the radial scale factor $B$ in the concentration exponent denominator $8 B L^2$ is necessary.

## Main definitions

- `PaperLib.ProbabilityTheory.splitSumEuclidean`: canonical Euclidean splitting
  `EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`.

## Main results

- `PaperLib.ProbabilityTheory.lipschitzWith_normalizedInnerComp_gaussianCorrInterp`: sharp joint
  Euclidean Lipschitz constant $2 L \sqrt{B} / \sqrt{N}$ on `EuclideanSpace ℝ (ι ⊕ ι)`.
- `PaperLib.ProbabilityTheory.measureReal_abs_normalizedInner_sub_corr_ge_le`: sharp two-sided
  sub-Gaussian concentration bound `≤ 2 * exp (-N * t ^ 2 / (8 * B * L ^ 2))` for all
  $\tau \in [0, 1]$ and $t \ge 0$.
- `PaperLib.ProbabilityTheory.measureReal_abs_normalizedInner_sub_corr_ge_le_of_unitScale`:
  unit-scale specialization ($B = 1$) with exponent `-N * t ^ 2 / (8 * L ^ 2)`.
- `PaperLib.ProbabilityTheory.gaussianOverlapCorr_coord`: exact witness
  $\Gamma_{g \mapsto g_{i_0}}(\tau) = 1 - \tau$.
- `PaperLib.ProbabilityTheory.normalizedGaussianOverlapCorr_id`: exact identity witness
  $\chi_{\mathrm{id}}(\tau) = 1 - \tau$.
- `PaperLib.ProbabilityTheory.exists_oneLipschitz_violating_unitScale_concentration`: explicit
  $1$-Lipschitz witness with $\|A(g)\| \le \sqrt{100 N}$ violating the $B = 1$ tail bound for
  every nonempty finite $\iota$ and $N \ge 1$.

## References

* F. Guerra and F. L. Toninelli, *The Thermodynamic Limit in Mean Field Spin Glass Models*,
  Comm. Math. Phys. 230 (2002), 71–79, DOI: 10.1007/s00220-002-0699-y.
* M. Talagrand, *Construction of pure states in mean field models for spin glasses*,
  Probab. Theory Related Fields 148 (2009), 601–643, DOI: 10.1007/s00440-009-0242-6.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), DOI: 10.1093/acprof:oso/9780199535255.001.0001.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Joint Euclidean splitting and sharp Lipschitz constant -/

section SharpConcentration

/-- Canonical Euclidean splitting from `EuclideanSpace ℝ (ι ⊕ ι)` to
`EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`. -/
def splitSumEuclidean {ι : Type*} (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (WithLp.toLp 2 fun i ↦ z (Sum.inl i), WithLp.toLp 2 fun i ↦ z (Sum.inr i))

lemma splitSumEuclidean_def {ι : Type*} (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    splitSumEuclidean z =
      (WithLp.toLp 2 fun i ↦ z (Sum.inl i), WithLp.toLp 2 fun i ↦ z (Sum.inr i)) := by rfl

@[simp, grind =] lemma splitSumEuclidean_fst_apply {ι : Type*}
    (z : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    (splitSumEuclidean z).1 i = z (Sum.inl i) := by rfl

@[simp, grind =] lemma splitSumEuclidean_snd_apply {ι : Type*}
    (z : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    (splitSumEuclidean z).2 i = z (Sum.inr i) := by rfl

private lemma continuous_splitSumEuclidean {ι : Type*} [Finite ι] :
    Continuous (splitSumEuclidean (ι := ι)) := by
  cases nonempty_fintype ι
  refine Continuous.prodMk ?_ ?_
  · exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (Sum.inl i))
  · exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
      (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (Sum.inr i))

private lemma splitSumEuclideanCLM_def {ι : Type*} [Finite ι] :
    ∃ L : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (L : EuclideanSpace ℝ (ι ⊕ ι) → _) = splitSumEuclidean := by
  cases nonempty_fintype ι
  let L₁ : EuclideanSpace ℝ (ι ⊕ ι) →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ z (Sum.inl i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L₂ : EuclideanSpace ℝ (ι ⊕ ι) →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ z (Sum.inr i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨(L₁.prod L₂).toContinuousLinearMap, ?_⟩
  funext z; rfl

variable {ι : Type*} [Fintype ι]

private lemma splitSumEuclidean_norm_sq (z w : EuclideanSpace ℝ (ι ⊕ ι)) :
    ‖(splitSumEuclidean z).1 - (splitSumEuclidean w).1‖ ^ 2 +
      ‖(splitSumEuclidean z).2 - (splitSumEuclidean w).2‖ ^ 2 = ‖z - w‖ ^ 2 := by
  simp only [splitSumEuclidean, EuclideanSpace.norm_sq_eq, PiLp.sub_apply,
    Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type]

private lemma map_splitSumEuclidean_stdGaussian :
    (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))).map (splitSumEuclidean (ι := ι)) =
      (stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  obtain ⟨S, hS⟩ := splitSumEuclideanCLM_def (ι := ι)
  rw [← hS]
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, charFunDual_prod, charFunDual_stdGaussian, charFunDual_stdGaussian,
    charFunDual_stdGaussian, ← Complex.exp_add]
  set v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (ι ⊕ ι))).symm (L.comp S)
  set v₁ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
    (L.comp (ContinuousLinearMap.inl ℝ _ _))
  set v₂ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
    (L.comp (ContinuousLinearMap.inr ℝ _ _))
  have hv_norm : ‖L.comp S‖ = ‖v‖ :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (ι ⊕ ι))).symm.norm_map (L.comp S)).symm
  have hv₁_norm : ‖L.comp (ContinuousLinearMap.inl ℝ _ _)‖ = ‖v₁‖ :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.norm_map _).symm
  have hv₂_norm : ‖L.comp (ContinuousLinearMap.inr ℝ _ _)‖ = ‖v₂‖ :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.norm_map _).symm
  have hv_inl (i : ι) : v (Sum.inl i) = v₁ i := by
    have h1 : ⟪v, EuclideanSpace.single (Sum.inl i) 1⟫ =
        (L.comp S) (EuclideanSpace.single (Sum.inl i) 1) :=
      InnerProductSpace.toDual_symm_apply.trans rfl
    have h2 : ⟪v₁, EuclideanSpace.single i 1⟫ =
        (L.comp (ContinuousLinearMap.inl ℝ _ _)) (EuclideanSpace.single i 1) :=
      InnerProductSpace.toDual_symm_apply.trans rfl
    have hS_inl : S (EuclideanSpace.single (Sum.inl i) 1) = (EuclideanSpace.single i 1, 0) := by
      have hSc : (S : EuclideanSpace ℝ (ι ⊕ ι) → _) = splitSumEuclidean := hS
      rw [hSc, splitSumEuclidean_def]
      ext j <;> simp [PiLp.single_apply]
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h1 h2
    have h_inl : ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)
        (EuclideanSpace.single i 1) = (EuclideanSpace.single i 1, 0) := rfl
    rw [h1, ContinuousLinearMap.comp_apply, hS_inl, ← h_inl,
      ← ContinuousLinearMap.comp_apply, ← h2]
  have hv_inr (i : ι) : v (Sum.inr i) = v₂ i := by
    have h1 : ⟪v, EuclideanSpace.single (Sum.inr i) 1⟫ =
        (L.comp S) (EuclideanSpace.single (Sum.inr i) 1) :=
      InnerProductSpace.toDual_symm_apply.trans rfl
    have h2 : ⟪v₂, EuclideanSpace.single i 1⟫ =
        (L.comp (ContinuousLinearMap.inr ℝ _ _)) (EuclideanSpace.single i 1) :=
      InnerProductSpace.toDual_symm_apply.trans rfl
    have hS_inr : S (EuclideanSpace.single (Sum.inr i) 1) = (0, EuclideanSpace.single i 1) := by
      have hSc : (S : EuclideanSpace ℝ (ι ⊕ ι) → _) = splitSumEuclidean := hS
      rw [hSc, splitSumEuclidean_def]
      ext j <;> simp [PiLp.single_apply]
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h1 h2
    have h_inr : ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)
        (EuclideanSpace.single i 1) = (0, EuclideanSpace.single i 1) := rfl
    rw [h1, ContinuousLinearMap.comp_apply, hS_inr, ← h_inr,
      ← ContinuousLinearMap.comp_apply, ← h2]
  have hsq : ‖L.comp S‖ ^ 2 =
      ‖L.comp (ContinuousLinearMap.inl ℝ _ _)‖ ^ 2 +
      ‖L.comp (ContinuousLinearMap.inr ℝ _ _)‖ ^ 2 := by
    rw [hv_norm, hv₁_norm, hv₂_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp_rw [hv_inl, hv_inr]
  congr 1
  have hc : (-(‖L.comp S‖ ^ 2 : ℝ) / 2 : ℝ) =
      -(‖L.comp (ContinuousLinearMap.inl ℝ _ _)‖ ^ 2 : ℝ) / 2 +
      -(‖L.comp (ContinuousLinearMap.inr ℝ _ _)‖ ^ 2 : ℝ) / 2 := by
    linarith [hsq]
  exact_mod_cast hc

/-- **Sharp joint Euclidean Lipschitz bound**: if $A : \mathbb{R}^\iota \to \mathbb{R}^N$ is
$L$-Lipschitz ($L \ge 0$, $B \ge 0$, $N \ge 1$) with $\|A(g)\| \le \sqrt{B N}$ everywhere, then
for every $\tau \in [0, 1]$, $(g, g') \mapsto N^{-1}\langle A(g), A(I_\tau(g, g'))\rangle$ is
$(2 L \sqrt{B} / \sqrt{N})$-Lipschitz on `EuclideanSpace ℝ (ι ⊕ ι)`. -/
theorem lipschitzWith_normalizedInnerComp_gaussianCorrInterp {N : ℕ} (hN : 1 ≤ N)
    {L : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hA : LipschitzWith L A)
    (hbound : ∀ g : EuclideanSpace ℝ ι, ‖A g‖ ≤ Real.sqrt (B * N))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    LipschitzWith ⟨2 * (L : ℝ) * Real.sqrt B / Real.sqrt N, by positivity⟩
      (fun z : EuclideanSpace ℝ (ι ⊕ ι) ↦
        (N : ℝ)⁻¹ * ⟪A (splitSumEuclidean z).1,
          A (gaussianCorrInterp τ (splitSumEuclidean z).1 (splitSumEuclidean z).2)⟫) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  set x₁ := (splitSumEuclidean z₁).1
  set y₁ := (splitSumEuclidean z₁).2
  set x₂ := (splitSumEuclidean z₂).1
  set y₂ := (splitSumEuclidean z₂).2
  set w₁ := gaussianCorrInterp τ x₁ y₁
  set w₂ := gaussianCorrInterp τ x₂ y₂
  set ρ : ℝ := 1 - τ
  set s : ℝ := Real.sqrt (2 * τ - τ ^ 2)
  have hρ0 : 0 ≤ ρ := sub_nonneg.mpr hτ.2
  have hρ1 : ρ ≤ 1 := by linarith [hτ.1]
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hcirc : ρ ^ 2 + s ^ 2 = 1 := one_sub_sq_add_sqrt_sq hτ
  set a : ℝ := ‖x₁ - x₂‖
  set b : ℝ := ‖y₁ - y₂‖
  set d : ℝ := ‖z₁ - z₂‖
  have hd_sq : a ^ 2 + b ^ 2 = d ^ 2 := splitSumEuclidean_norm_sq z₁ z₂
  have hw_sub : ‖w₁ - w₂‖ ≤ ρ * a + s * b := by
    rw [show w₁ - w₂ = gaussianCorrInterp τ (x₁ - x₂) (y₁ - y₂) from
      (gaussianCorrInterp_sub τ x₁ x₂ y₁ y₂).symm, gaussianCorrInterp_def]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ0, Real.norm_of_nonneg hs0]
  have hsum_le : a + ‖w₁ - w₂‖ ≤ 2 * d := by
    have h1 : a + ‖w₁ - w₂‖ ≤ (1 + ρ) * a + s * b := by linarith
    have hsq : ((1 + ρ) * a + s * b) ^ 2 ≤ (2 * d) ^ 2 := by
      have hlag : ((1 + ρ) * a + s * b) ^ 2 + (s * a - (1 + ρ) * b) ^ 2 =
          ((1 + ρ) ^ 2 + s ^ 2) * (a ^ 2 + b ^ 2) := by ring
      have hcoeff : (1 + ρ) ^ 2 + s ^ 2 ≤ 4 := by nlinarith [hcirc, hρ1]
      nlinarith [hlag, hcoeff, hd_sq, sq_nonneg (s * a - (1 + ρ) * b), sq_nonneg d]
    have h2 : (1 + ρ) * a + s * b ≤ 2 * d := by
      nlinarith [hsq, norm_nonneg (z₁ - z₂),
        mul_nonneg (by linarith : 0 ≤ 1 + ρ) (norm_nonneg (x₁ - x₂)),
        mul_nonneg hs0 (norm_nonneg (y₁ - y₂))]
    exact h1.trans h2
  have hinner_diff : |⟪A x₁, A w₁⟫ - ⟪A x₂, A w₂⟫| ≤
      2 * (L : ℝ) * Real.sqrt (B * N) * d := by
    have hdecomp : ⟪A x₁, A w₁⟫ - ⟪A x₂, A w₂⟫ =
        ⟪A x₁ - A x₂, A w₁⟫ + ⟪A x₂, A w₁ - A w₂⟫ := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [hdecomp]
    have htri := abs_add_le ⟪A x₁ - A x₂, A w₁⟫ ⟪A x₂, A w₁ - A w₂⟫
    have hcs1 : |⟪A x₁ - A x₂, A w₁⟫| ≤ ‖A x₁ - A x₂‖ * ‖A w₁‖ := abs_real_inner_le_norm _ _
    have hcs2 : |⟪A x₂, A w₁ - A w₂⟫| ≤ ‖A x₂‖ * ‖A w₁ - A w₂‖ := abs_real_inner_le_norm _ _
    have hl1 : ‖A x₁ - A x₂‖ ≤ (L : ℝ) * a := by
      simpa [dist_eq_norm] using hA.dist_le_mul x₁ x₂
    have hl2 : ‖A w₁ - A w₂‖ ≤ (L : ℝ) * ‖w₁ - w₂‖ := by
      simpa [dist_eq_norm] using hA.dist_le_mul w₁ w₂
    have hb1 : ‖A w₁‖ ≤ Real.sqrt (B * N) := hbound w₁
    have hb2 : ‖A x₂‖ ≤ Real.sqrt (B * N) := hbound x₂
    calc |⟪A x₁ - A x₂, A w₁⟫ + ⟪A x₂, A w₁ - A w₂⟫|
        ≤ ‖A x₁ - A x₂‖ * ‖A w₁‖ + ‖A x₂‖ * ‖A w₁ - A w₂‖ := htri.trans (add_le_add hcs1 hcs2)
      _ ≤ ‖A x₁ - A x₂‖ * Real.sqrt (B * N) + Real.sqrt (B * N) * ‖A w₁ - A w₂‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hb1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hb2 (norm_nonneg _))
      _ = Real.sqrt (B * N) * (‖A x₁ - A x₂‖ + ‖A w₁ - A w₂‖) := by ring
      _ ≤ Real.sqrt (B * N) * ((L : ℝ) * (a + ‖w₁ - w₂‖)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (B * N) * ((L : ℝ) * (2 * d)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le L.coe_nonneg)
            (Real.sqrt_nonneg _)
      _ = 2 * (L : ℝ) * Real.sqrt (B * N) * d := by ring
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd_eq : d = dist z₁ z₂ := (dist_eq_norm z₁ z₂).symm
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
  calc (N : ℝ)⁻¹ * |⟪A x₁, A w₁⟫ - ⟪A x₂, A w₂⟫|
      ≤ (N : ℝ)⁻¹ * (2 * (L : ℝ) * Real.sqrt (B * N) * d) :=
        mul_le_mul_of_nonneg_left hinner_diff (inv_pos.mpr hNpos).le
    _ = ↑(⟨2 * (L : ℝ) * Real.sqrt B / Real.sqrt N, by positivity⟩ : ℝ≥0) * dist z₁ z₂ := by
        change (N : ℝ)⁻¹ * (2 * (L : ℝ) * Real.sqrt (B * N) * d) =
          (2 * (L : ℝ) * Real.sqrt B / Real.sqrt N) * dist z₁ z₂
        rw [← hd_eq, Real.sqrt_mul hB]
        have hsqN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
        have h1 : (N : ℝ)⁻¹ * (2 * (L : ℝ) * (Real.sqrt B * Real.sqrt N) * d) =
            (2 * (L : ℝ) * Real.sqrt B * d) * (Real.sqrt N / (N : ℝ)) := by ring
        have h2 : Real.sqrt N / (N : ℝ) = (Real.sqrt N)⁻¹ := by
          rw [div_eq_iff hNpos.ne', inv_mul_eq_div, eq_div_iff hsqN]
          exact Real.mul_self_sqrt hNpos.le
        rw [h1, h2]
        ring

/-- **Sharp two-sided sub-Gaussian concentration of normalized correlated inner products**:
if $A : \mathbb{R}^\iota \to \mathbb{R}^N$ ($N \ge 1$) is $L$-Lipschitz ($L > 0$) with
$\|A(g)\| \le \sqrt{B N}$ ($B > 0$), then for every $\tau \in [0, 1]$ and $t \ge 0$,
$$(\gamma_\iota \otimes \gamma_\iota)\bigl(\bigl\{(g, g') : \bigl|\tfrac{1}{N}\langle A(g),
  A(I_\tau(g, g'))\rangle - \chi_A(\tau)\bigr| \ge t\bigr\}\bigr)
  \le 2 \exp\!\left(-\frac{N t^2}{8 B L^2}\right).$$ -/
theorem measureReal_abs_normalizedInner_sub_corr_ge_le {N : ℕ} (hN : 1 ≤ N)
    {L : ℝ≥0} (hL : 0 < (L : ℝ)) {B : ℝ} (hB : 0 < B)
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hA : LipschitzWith L A)
    (hbound : ∀ g : EuclideanSpace ℝ ι, ‖A g‖ ≤ Real.sqrt (B * N))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))).real
        {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι |
          t ≤ |(N : ℝ)⁻¹ * ⟪A p.1, A (gaussianCorrInterp τ p.1 p.2)⟫ -
                normalizedGaussianOverlapCorr A τ|} ≤
      2 * Real.exp (-((N : ℝ) * t ^ 2 / (8 * B * (L : ℝ) ^ 2))) := by
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  let γ2 := stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))
  let F : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun p ↦
    (N : ℝ)⁻¹ * ⟪A p.1, A (gaussianCorrInterp τ p.1 p.2)⟫
  let K : ℝ≥0 := ⟨2 * (L : ℝ) * Real.sqrt B / Real.sqrt N, by positivity⟩
  have hlip : LipschitzWith K (F ∘ splitSumEuclidean) :=
    lipschitzWith_normalizedInnerComp_gaussianCorrInterp hN hB.le hA hbound hτ
  have hF_cont : Continuous F :=
    continuous_const.mul ((hA.continuous.comp continuous_fst).inner
      (hA.continuous.comp (continuous_gaussianCorrInterp τ)))
  have hmean : ∫ z, (F ∘ splitSumEuclidean) z ∂γ2 = normalizedGaussianOverlapCorr A τ := by
    have hmap := integral_map (μ := γ2) continuous_splitSumEuclidean.measurable.aemeasurable
      hF_cont.aestronglyMeasurable
    rw [map_splitSumEuclidean_stdGaussian] at hmap
    rw [Function.comp_def, ← hmap, normalizedGaussianOverlapCorr_def, gaussianOverlapCorr_def,
      ← integral_const_mul]
  have hset_meas : MeasurableSet {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι |
      t ≤ |F p - normalizedGaussianOverlapCorr A τ|} :=
    isClosed_le continuous_const (hF_cont.sub continuous_const).abs |>.measurableSet
  have hmeas_eq : (γ.prod γ).real {p | t ≤ |F p - normalizedGaussianOverlapCorr A τ|} =
      γ2.real {z | t ≤ |(F ∘ splitSumEuclidean) z - ∫ w, (F ∘ splitSumEuclidean) w ∂γ2|} := by
    rw [hmean, Measure.real_def, Measure.real_def, ← map_splitSumEuclidean_stdGaussian,
      Measure.map_apply continuous_splitSumEuclidean.measurable hset_meas]
    rfl
  rw [hmeas_eq]
  refine (measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith hlip ht).trans_eq ?_
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hK_val : (K : ℝ) = 2 * (L : ℝ) * Real.sqrt B / Real.sqrt N := rfl
  have hKsq : 2 * (K : ℝ) ^ 2 = 8 * B * (L : ℝ) ^ 2 / (N : ℝ) := by
    rw [hK_val, div_pow, mul_pow, mul_pow, Real.sq_sqrt hB.le, Real.sq_sqrt hNpos.le]
    ring
  rw [hKsq]
  congr 2
  have hden : 8 * B * (L : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp [hNpos.ne', hden]

/-- **Unit-scale specialization ($B = 1$)**: if $A : \mathbb{R}^\iota \to \mathbb{R}^N$
($N \ge 1$) is $L$-Lipschitz ($L > 0$) with $\|A(g)\| \le \sqrt{N}$ everywhere, then for every
$\tau \in [0, 1]$ and $t \ge 0$, the two-sided tail around $\chi_A(\tau)$ is at most
$2 \exp(-N t^2 / (8 L^2))$. -/
theorem measureReal_abs_normalizedInner_sub_corr_ge_le_of_unitScale {N : ℕ} (hN : 1 ≤ N)
    {L : ℝ≥0} (hL : 0 < (L : ℝ))
    {A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N)} (hA : LipschitzWith L A)
    (hbound : ∀ g : EuclideanSpace ℝ ι, ‖A g‖ ≤ Real.sqrt N)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))).real
        {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι |
          t ≤ |(N : ℝ)⁻¹ * ⟪A p.1, A (gaussianCorrInterp τ p.1 p.2)⟫ -
                normalizedGaussianOverlapCorr A τ|} ≤
      2 * Real.exp (-((N : ℝ) * t ^ 2 / (8 * (L : ℝ) ^ 2))) := by
  simpa only [one_mul, mul_one] using
    measureReal_abs_normalizedInner_sub_corr_ge_le hN hL zero_lt_one hA
      (fun g ↦ by simpa only [one_mul] using hbound g) hτ ht

end SharpConcentration

/-! ### Linear equality witnesses and necessity of the radial scale factor $B$ -/

section WitnessesAndSharpness

private lemma map_eval_stdGaussian {ι : Type*} [Fintype ι] (i₀ : ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun g : EuclideanSpace ℝ ι ↦ g i₀) =
      gaussianReal 0 1 := by
  have hcomp : (fun g : EuclideanSpace ℝ ι ↦ g i₀) ∘
      (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) = Function.eval i₀ := by
    funext f; rfl
  have hm1 : Measurable (fun g : EuclideanSpace ℝ ι ↦ g i₀) :=
    (PiLp.continuous_apply 2 _ i₀).measurable
  have hm2 : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable
  rw [← map_pi_eq_stdGaussian (ι := ι), Measure.map_map hm1 hm2, hcomp]
  exact (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i₀).map_eq

/-- Exact coordinate witness: for every finite $\iota$, $i_0 \in \iota$, and
$\tau \in \mathbb{R}$, $\Gamma_{g \mapsto g_{i_0}}(\tau) = 1 - \tau$. -/
theorem gaussianOverlapCorr_coord {ι : Type*} [Fintype ι] (i₀ : ι) (τ : ℝ) :
    gaussianOverlapCorr (fun g : EuclideanSpace ℝ ι ↦ g i₀) τ = 1 - τ := by
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  have hm_eval : Measurable (fun g : EuclideanSpace ℝ ι ↦ g i₀) :=
    (PiLp.continuous_apply 2 _ i₀).measurable
  have hlip_coord : LipschitzWith 1 (fun g : EuclideanSpace ℝ ι ↦ g i₀) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i₀
  have hcoord_sq : ∫ g : EuclideanSpace ℝ ι, (g i₀) ^ 2 ∂γ = 1 := by
    have hmap := integral_map (μ := γ) hm_eval.aemeasurable
      (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
    rw [map_eval_stdGaussian i₀] at hmap
    rw [← hmap]
    have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at hvar
    simpa [integral_id_gaussianReal] using hvar
  have hcoord_mean : ∫ g : EuclideanSpace ℝ ι, g i₀ ∂γ = 0 := by
    have hmap := integral_map (μ := γ) hm_eval.aemeasurable
      (f := fun x : ℝ ↦ x) continuous_id.aestronglyMeasurable
    rw [map_eval_stdGaussian i₀, integral_id_gaussianReal] at hmap
    exact hmap.symm
  have hcoord_int : Integrable (fun g : EuclideanSpace ℝ ι ↦ g i₀) γ :=
    integrable_of_lipschitzWith_stdGaussian hlip_coord
  have hcoord_sq_int : Integrable (fun g : EuclideanSpace ℝ ι ↦ (g i₀) ^ 2) γ := by
    simpa only [Real.norm_eq_abs, sq_abs] using integrable_norm_sq_of_lipschitzWith hlip_coord
  rw [gaussianOverlapCorr_def]
  have hrew : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ⟪p.1 i₀, gaussianCorrInterp τ p.1 p.2 i₀⟫) =
      fun p ↦ (1 - τ) * (p.1 i₀) ^ 2 + Real.sqrt (2 * τ - τ ^ 2) * (p.1 i₀ * p.2 i₀) := by
    funext p
    simp only [RCLike.inner_apply, conj_trivial, gaussianCorrInterp_def, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hfst_sq : ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, (p.1 i₀) ^ 2 ∂(γ.prod γ) = 1 := by
    have h1 := integral_fun_fst (μ := γ) (ν := γ) (fun g : EuclideanSpace ℝ ι ↦ (g i₀) ^ 2)
    simp only [probReal_univ, one_smul] at h1
    exact h1.trans hcoord_sq
  have hprod_mean : ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, p.1 i₀ * p.2 i₀ ∂(γ.prod γ) =
      0 := by
    rw [integral_prod_mul (μ := γ) (ν := γ) (f := fun g ↦ g i₀) (g := fun g ↦ g i₀),
      hcoord_mean, zero_mul]
  rw [hrew, integral_add ((hcoord_sq_int.comp_fst γ).const_mul _)
    ((hcoord_int.mul_prod hcoord_int).const_mul _),
    integral_const_mul, integral_const_mul, hfst_sq, hprod_mean]
  ring

/-- Exact identity witness: for every $N \ge 1$ and $\tau \in \mathbb{R}$,
$\chi_{\mathrm{id}_{\mathbb{R}^N}}(\tau) = 1 - \tau$. -/
theorem normalizedGaussianOverlapCorr_id {N : ℕ} (hN : 1 ≤ N) (τ : ℝ) :
    normalizedGaussianOverlapCorr (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) τ =
      1 - τ := by
  rw [normalizedGaussianOverlapCorr_eq_sum_coords LipschitzWith.id τ]
  simp_rw [id_eq, gaussianOverlapCorr_coord]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]

/-- **Necessity of the radial scale factor $B$**: for every nonempty finite $\iota$ and $N \ge 1$,
there exists a $1$-Lipschitz map $A : \mathbb{R}^\iota \to \mathbb{R}^N$ satisfying
$\|A(g)\| \le \sqrt{100 N}$ for all $g$ that violates the $B = 1$ concentration inequality at
$\tau = 0$ and $t = 8 / \sqrt{N}$. -/
theorem exists_oneLipschitz_violating_unitScale_concentration {ι : Type*} [Fintype ι] [Nonempty ι]
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N),
      LipschitzWith 1 A ∧
      (∀ g : EuclideanSpace ℝ ι, ‖A g‖ ≤ Real.sqrt (100 * N)) ∧
      2 * Real.exp (-((N : ℝ) * (8 / Real.sqrt N) ^ 2 / (8 * (1 : ℝ) ^ 2))) <
        ((stdGaussian (EuclideanSpace ℝ ι)).prod (stdGaussian (EuclideanSpace ℝ ι))).real
          {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι |
            8 / Real.sqrt N ≤ |(N : ℝ)⁻¹ * ⟪A p.1, A (gaussianCorrInterp 0 p.1 p.2)⟫ -
              normalizedGaussianOverlapCorr A 0|} := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let κ : ℝ → ℝ := fun u ↦ max (-1) (min 1 u)
  have hκ_lip : LipschitzWith 1 κ := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, κ]
    rw [abs_le]
    have hstep (a b : ℝ) : max (-1) (min 1 a) - max (-1) (min 1 b) ≤ |a - b| := by
      rw [sub_le_iff_le_add, max_le_iff]
      refine ⟨(le_max_left _ _).trans (by linarith [abs_nonneg (a - b)]), ?_⟩
      rcases le_total (1 : ℝ) b with hb1 | hb1
      · rw [min_eq_left hb1]
        exact (min_le_left _ _).trans ((le_max_right _ _).trans (by linarith [abs_nonneg (a - b)]))
      · rcases le_total (-1 : ℝ) b with hb2 | hb2
        · rw [min_eq_right hb1, max_eq_right hb2]
          exact (min_le_right _ _).trans (by linarith [le_abs_self (a - b)])
        · have hm : -1 ≤ max (-1) (min 1 b) := le_max_left _ _
          exact (min_le_right _ _).trans (by linarith [le_abs_self (a - b), hm])
    exact ⟨by have := hstep v u; rw [abs_sub_comm] at this; linarith, hstep u v⟩
  have hκ_abs : ∀ u : ℝ, |κ u| ≤ 1 := fun u ↦ abs_le.mpr
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hκ_sq_le : ∀ u : ℝ, (κ u) ^ 2 ≤ 1 := fun u ↦ by
    have h := abs_le.mp (hκ_abs u)
    nlinarith
  have hκ_odd : Function.Odd κ := fun u ↦ by
    dsimp only [κ]
    rcases le_total u (-1) with h1 | h1
    · have hmin1 : min 1 (-u) = 1 := min_eq_left (by linarith)
      have hmax1 : max (-1) (min 1 (-u)) = 1 := by rw [hmin1]; norm_num
      have hmin2 : min 1 u = u := min_eq_right (by linarith)
      have hmax2 : max (-1) (min 1 u) = -1 := by rw [hmin2]; exact max_eq_left h1
      rw [hmax1, hmax2]; norm_num
    · rcases le_total u 1 with h2 | h2
      · have hmin1 : min 1 (-u) = -u := min_eq_right (by linarith)
        have hmax1 : max (-1) (min 1 (-u)) = -u := by rw [hmin1]; exact max_eq_right (by linarith)
        have hmin2 : min 1 u = u := min_eq_right h2
        have hmax2 : max (-1) (min 1 u) = u := by rw [hmin2]; exact max_eq_right h1
        rw [hmax1, hmax2]
      · have hmin1 : min 1 (-u) = -u := min_eq_right (by linarith)
        have hmax1 : max (-1) (min 1 (-u)) = -1 := by rw [hmin1]; exact max_eq_left (by linarith)
        have hmin2 : min 1 u = 1 := min_eq_left h2
        have hmax2 : max (-1) (min 1 u) = 1 := by rw [hmin2]; norm_num
        rw [hmax1, hmax2]
  let A : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin N) :=
    fun g ↦ (9 * Real.sqrt N + κ (g i₀)) • e₀
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrtN_ge1 : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hA_lip : LipschitzWith 1 A := by
    refine LipschitzWith.of_dist_le_mul fun g h ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, A, ← sub_smul, norm_smul, he₀_norm, mul_one,
      Real.norm_eq_abs, add_sub_add_left_eq_sub]
    have h1 := hκ_lip.dist_le_mul (g i₀) (h i₀)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    exact h1.trans (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (g - h) i₀)
  have hA_bound : ∀ g : EuclideanSpace ℝ ι, ‖A g‖ ≤ Real.sqrt (100 * N) := fun g ↦ by
    have hκ1 := abs_le.mp (hκ_abs (g i₀))
    have h100 : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show ‖A g‖ = |9 * Real.sqrt N + κ (g i₀)| by simp [A, norm_smul, he₀_norm],
      abs_of_nonneg (by linarith), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 100), h100]
    linarith
  refine ⟨A, hA_lip, hA_bound, ?_⟩
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  set m₂ : ℝ := ∫ x : ℝ, (κ x) ^ 2 ∂gaussianReal 0 1
  have hm₂_le : m₂ ≤ 1 := by
    have h1 : ∫ x : ℝ, (κ x) ^ 2 ∂gaussianReal 0 1 ≤ ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 :=
      integral_mono (Integrable.of_bound (hκ_lip.continuous.pow 2).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hκ_sq_le x))
        (integrable_const 1) hκ_sq_le
    simpa [m₂] using h1
  have hκ_int : ∫ x : ℝ, κ x ∂gaussianReal 0 1 = 0 := by
    have h0 := IsGaussian.integral_comp_sub_eq_zero_of_odd (gaussianReal 0 1) hκ_odd
    simpa [integral_id_gaussianReal] using h0
  have hnorm_sq (g : EuclideanSpace ℝ ι) :
      ‖A g‖ ^ 2 = 81 * (N : ℝ) + 18 * Real.sqrt N * κ (g i₀) + (κ (g i₀)) ^ 2 := by
    rw [show ‖A g‖ = |9 * Real.sqrt N + κ (g i₀)| by simp [A, norm_smul, he₀_norm],
      sq_abs]
    have hsq : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    nlinarith [hsq]
  have hχ0 : normalizedGaussianOverlapCorr A 0 = 81 + m₂ / (N : ℝ) := by
    rw [normalizedGaussianOverlapCorr_zero]
    simp_rw [hnorm_sq]
    have hm_eval : Measurable (fun g : EuclideanSpace ℝ ι ↦ g i₀) :=
      (PiLp.continuous_apply 2 _ i₀).measurable
    have hint1 : Integrable (fun g : EuclideanSpace ℝ ι ↦ κ (g i₀)) γ :=
      Integrable.of_bound
        (hκ_lip.continuous.comp (PiLp.continuous_apply 2 _ i₀)).aestronglyMeasurable
        1 (ae_of_all _ fun g ↦ hκ_abs (g i₀))
    have hint2 : Integrable (fun g : EuclideanSpace ℝ ι ↦ (κ (g i₀)) ^ 2) γ :=
      Integrable.of_bound
        ((hκ_lip.continuous.comp (PiLp.continuous_apply 2 _ i₀)).pow 2).aestronglyMeasurable
        1 (ae_of_all _ fun g ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hκ_sq_le (g i₀))
    have hadd1 := integral_add ((integrable_const (81 * (N : ℝ))).add
      (hint1.const_mul (18 * Real.sqrt N))) hint2
    have hadd2 := integral_add (μ := γ) (integrable_const (81 * (N : ℝ)))
      (hint1.const_mul (18 * Real.sqrt N))
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [show γ = stdGaussian (EuclideanSpace ℝ ι) from rfl] at hadd1 hadd2
    rw [hadd1, hadd2, integral_const, probReal_univ, one_smul, integral_const_mul]
    have hev1 : ∫ g : EuclideanSpace ℝ ι, κ (g i₀) ∂γ = 0 := by
      have hmap := integral_map (μ := γ) hm_eval.aemeasurable
        hκ_lip.continuous.aestronglyMeasurable
      rw [map_eval_stdGaussian i₀, hκ_int] at hmap
      exact hmap.symm
    have hev2 : ∫ g : EuclideanSpace ℝ ι, (κ (g i₀)) ^ 2 ∂γ = m₂ := by
      have hmap := integral_map (μ := γ) hm_eval.aemeasurable
        (hκ_lip.continuous.pow 2).aestronglyMeasurable
      rw [map_eval_stdGaussian i₀] at hmap
      exact hmap.symm
    rw [hev1, hev2, mul_zero, add_zero]
    field_simp [hNpos.ne']
  have hsub : {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | 1 < p.1 i₀} ⊆
      {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι |
        8 / Real.sqrt N ≤ |(N : ℝ)⁻¹ * ⟪A p.1, A (gaussianCorrInterp 0 p.1 p.2)⟫ -
          normalizedGaussianOverlapCorr A 0|} := by
    intro p hp
    rw [mem_ofPred_eq] at hp ⊢
    rw [gaussianCorrInterp_zero, real_inner_self_eq_norm_sq, hnorm_sq, hχ0]
    have hκ1 : κ (p.1 i₀) = 1 := by
      dsimp only [κ]; rw [min_eq_left hp.le, max_eq_right (by norm_num)]
    rw [hκ1]
    have hval : (N : ℝ)⁻¹ * (81 * (N : ℝ) + 18 * Real.sqrt N * 1 + 1 ^ 2) - (81 + m₂ / (N : ℝ)) =
        18 / Real.sqrt N + (1 - m₂) / (N : ℝ) := by
      have hsqN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      have h1 : (N : ℝ)⁻¹ * (81 * (N : ℝ) + 18 * Real.sqrt N * 1 + 1 ^ 2) =
          81 + 18 * Real.sqrt N / (N : ℝ) + 1 / (N : ℝ) := by
        field_simp [hNpos.ne']
      have h2 : 18 * Real.sqrt N / (N : ℝ) = 18 / Real.sqrt N := by
        rw [div_eq_div_iff hNpos.ne' hsqN]
        have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hNpos.le
        nlinarith [hsq]
      rw [h1, h2]
      ring
    rw [hval]
    have hnonneg : 0 ≤ (1 - m₂) / (N : ℝ) := div_nonneg (by linarith) hNpos.le
    have hpos18 : 8 / Real.sqrt N ≤ 18 / Real.sqrt N :=
      div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    exact (hpos18.trans (by linarith)).trans (le_abs_self _)
  have hprob_tail : (γ.prod γ).real {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | 1 < p.1 i₀} =
      gaussianQ 1 := by
    let proj : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun p ↦ p.1 i₀
    have hproj_meas : Measurable proj :=
      ((PiLp.continuous_apply 2 _ i₀).comp continuous_fst).measurable
    have hmp_proj : MeasurePreserving proj (γ.prod γ) (gaussianReal 0 1) := by
      have h1 : MeasurePreserving (fun g : EuclideanSpace ℝ ι ↦ g i₀) γ (gaussianReal 0 1) :=
        ⟨(PiLp.continuous_apply 2 _ i₀).measurable, map_eval_stdGaussian i₀⟩
      exact h1.comp (MeasureTheory.measurePreserving_fst (μ := γ) (ν := γ))
    rw [gaussianQ_eq_measureReal_Ioi, Measure.real_def, Measure.real_def,
      ← hmp_proj.map_eq, Measure.map_apply hproj_meas measurableSet_Ioi]
    rfl
  have hQ1 : 2 * Real.exp (-8) < gaussianQ 1 := by
    have hgordon := div_add_one_lt_millsRatio 1
    rw [millsRatio_def, lt_div_iff₀ (gaussianPDFReal_pos 0 1 1 one_ne_zero)] at hgordon
    have hpdf : gaussianPDFReal 0 1 1 =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ)) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      norm_num
    rw [hpdf] at hgordon
    have hpi3 : Real.sqrt (2 * Real.pi) < 3 := lt_trans Real.sqrt_two_pi_lt (by norm_num)
    have hexp : (12 : ℝ) < Real.exp (15 / 2 : ℝ) := by
      have h1 : (1 + (15 / 4 : ℝ)) ≤ Real.exp (15 / 4 : ℝ) := by
        linarith [Real.add_one_le_exp (15 / 4 : ℝ)]
      have hsq : Real.exp (15 / 2 : ℝ) = Real.exp (15 / 4 : ℝ) ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      rw [hsq]
      nlinarith
    have hcoeff : 2 * Real.exp (-(15 / 2 : ℝ)) < 1 / (2 * Real.sqrt (2 * Real.pi)) := by
      rw [Real.exp_neg, lt_div_iff₀ (by positivity)]
      have h1 : 2 * (Real.exp (15 / 2 : ℝ))⁻¹ * (2 * Real.sqrt (2 * Real.pi)) <
          2 * (12 : ℝ)⁻¹ * (2 * 3) := by
        have hinv : (Real.exp (15 / 2 : ℝ))⁻¹ < (12 : ℝ)⁻¹ :=
          inv_strictAnti₀ (by norm_num) hexp
        nlinarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi),
          inv_pos.mpr (Real.exp_pos (15 / 2 : ℝ))]
      linarith
    have h8 : 2 * Real.exp (-8) = 2 * Real.exp (-(15 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]; norm_num
    rw [h8]
    have hmid : 2 * Real.exp (-(15 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) <
        (1 / (1 ^ 2 + 1 : ℝ)) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ))) := by
      have hr : (1 / (1 ^ 2 + 1 : ℝ)) * (Real.sqrt (2 * Real.pi))⁻¹ =
          1 / (2 * Real.sqrt (2 * Real.pi)) := by
        have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hs]
        norm_num
      rw [← mul_assoc, hr]
      exact mul_lt_mul_of_pos_right hcoeff (Real.exp_pos _)
    exact hmid.trans hgordon
  have hlhs : -((N : ℝ) * (8 / Real.sqrt N) ^ 2 / (8 * (1 : ℝ) ^ 2)) = -8 := by
    rw [div_pow, Real.sq_sqrt hNpos.le]
    field_simp [hNpos.ne']
  rw [hlhs]
  exact hQ1.trans_le (hprob_tail ▸ measureReal_mono hsub)

end WitnessesAndSharpness

end PaperLib.ProbabilityTheory
