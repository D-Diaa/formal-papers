module

public import PaperLib.Analysis.HomogeneousGroup.RocklandSpectral

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dilated Group Fourier Transform and Euler Dilation Differentiation

The dilated group Fourier transform $s \mapsto \widehat{K}(s \cdot \pi)$ on a homogeneous group $G$,
coordinate weight dilation matrices, the Euler radial differential operator
$\sum_{i=1}^n d_i u_i \partial_i$ and Euler dilation generator $\mathcal{E} K = -Q K -
\sum_{i=1}^n d_i u_i \partial_i K$, Schwartz-space stability, zero-integral cancellation,
operator-norm Euler differentiation of $\widehat{K}(s \cdot \pi)$, and concrete character/maximal
witnesses.

## Main declarations

- `HomogeneousGroup.weightDiagCLM`, `HomogeneousGroup.weightDiagCLM_def`,
  `HomogeneousGroup.weightDiagCLM_apply`: diagonal coordinate-weight map on $\mathbb{R}^n$.
- `HomogeneousGroup.dilatedFourier`, `HomogeneousGroup.dilatedFourier_def`,
  `HomogeneousGroup.dilatedFourier_of_pos`, `HomogeneousGroup.dilatedFourier_of_nonpos`,
  `HomogeneousGroup.dilatedFourier_eq_groupFourierTransform_dilatedKernel`,
  `HomogeneousGroup.opNorm_dilatedFourier_le`, `HomogeneousGroup.dilatedFourier_add`,
  `HomogeneousGroup.dilatedFourier_smul`, `HomogeneousGroup.dilatedFourier_mul`: dilated group
  Fourier transform and algebraic/dilation identities.
- `HomogeneousGroup.hasDerivAt_coords_dilation`, `HomogeneousGroup.hasDerivAt_coords_dilation_inv`,
  `HomogeneousGroup.eulerRadialOp`, `HomogeneousGroup.eulerKernel`,
  `HomogeneousGroup.hasDerivAt_dilatedKernel`, `HomogeneousGroup.deriv_dilatedKernel`,
  `HomogeneousGroup.smul_deriv_dilatedKernel`, `HomogeneousGroup.IsSmoothRapidDecay.eulerRadialOp`,
  `HomogeneousGroup.IsSmoothRapidDecay.eulerKernel`,
  `HomogeneousGroup.integral_eulerKernel_eq_zero`,
  `HomogeneousGroup.hasDerivAt_dilatedFourier`, `HomogeneousGroup.deriv_dilatedFourier`,
  `HomogeneousGroup.smul_deriv_dilatedFourier`,
  `HomogeneousGroup.hasDerivAt_dilatedFourier_comp_exp`: Euler differential calculus in physical
  and Fourier space.
- `HomogeneousGroup.dilatedFourier_multiplicative_pi_char_eq`,
  `HomogeneousGroup.exists_dilatedFourier_witness_multiplicative_pi`,
  `HomogeneousGroup.exists_haarConv_dilatedKernel_ne_zero`,
  `HomogeneousGroup.exists_dilatedFourier_nonpos_separation`: nontrivial positive and negative
  witnesses.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff

namespace HomogeneousGroup

section WeightDiag

/-- Diagonal coordinate-weight linear map $u \mapsto (d_i u_i)_{i=1}^n$ on $\mathbb{R}^n$. -/
noncomputable def weightDiagCLM (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] :
    (Fin (dim G) → ℝ) →L[ℝ] (Fin (dim G) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u i ↦ weights (G := G) i * u i
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c u ↦ by ext i; simp [mul_left_comm] }

/-- Definitional unfolding of `weightDiagCLM`. -/
theorem weightDiagCLM_def {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] (u : Fin (dim G) → ℝ) :
    weightDiagCLM G u = fun i ↦ weights (G := G) i * u i := rfl

/-- Coordinate evaluation of `weightDiagCLM`. -/
@[simp, grind =]
theorem weightDiagCLM_apply {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
    (u : Fin (dim G) → ℝ) (i : Fin (dim G)) :
    weightDiagCLM G u i = weights (G := G) i * u i := rfl

end WeightDiag

section GeneralGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- Dilated group Fourier transform $\widehat{K}(s \cdot \pi)$ for $s > 0$ (extended by $0$
for $s \le 0$). -/
noncomputable def dilatedFourier {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : G →* (H →L[ℂ] H)) (K : G → ℂ) (s : ℝ) : H →L[ℂ] H := by
  classical exact if hs : 0 < s then groupFourierTransform (dilateRep s hs π) K else 0

/-- Definitional unfolding of `dilatedFourier`. -/
theorem dilatedFourier_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : G →* (H →L[ℂ] H)) (K : G → ℂ) (s : ℝ) :
    dilatedFourier π K s =
      by classical exact if hs : 0 < s then groupFourierTransform (dilateRep s hs π) K else 0 :=
  rfl

/-- Evaluation of `dilatedFourier` at positive scale `s > 0`. -/
@[simp, grind =]
theorem dilatedFourier_of_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : G →* (H →L[ℂ] H)} {K : G → ℂ} {s : ℝ} (hs : 0 < s) :
    dilatedFourier π K s = groupFourierTransform (dilateRep s hs π) K := by
  classical simp [dilatedFourier_def, hs]

/-- Vanishing of `dilatedFourier` at nonpositive scale `s ≤ 0`. -/
@[simp, grind =]
theorem dilatedFourier_of_nonpos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : G →* (H →L[ℂ] H)} {K : G → ℂ} {s : ℝ} (hs : s ≤ 0) :
    dilatedFourier π K s = 0 := by
  classical simp [dilatedFourier_def, not_lt.mpr hs]

/-- For `s > 0`, `dilatedFourier π K s` equals `groupFourierTransform π (dilatedKernel s K)`. -/
theorem dilatedFourier_eq_groupFourierTransform_dilatedKernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {π : G →* (H →L[ℂ] H)} {K : G → ℂ}
    {s : ℝ} (hs : 0 < s) (hπ : IsStronglyContinuousUnitary π)
    (hK : Integrable K (haarMeasure G)) :
    dilatedFourier π K s = groupFourierTransform π (dilatedKernel s K) := by
  rw [dilatedFourier_of_pos hs, (groupFourierTransform_dilatedKernel hπ hs hK).symm]

/-- Operator-norm bound for `dilatedFourier`: `‖dilatedFourier π K s‖ ≤ ∫ x, ‖K x‖`. -/
theorem opNorm_dilatedFourier_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : G →* (H →L[ℂ] H)) (K : G → ℂ) (s : ℝ) :
    ‖dilatedFourier π K s‖ ≤ ∫ x : G, ‖K x‖ ∂haarMeasure G := by
  by_cases hs : 0 < s
  · rw [dilatedFourier_of_pos hs]; exact opNorm_groupFourierTransform_le _ _
  · rw [dilatedFourier_of_nonpos (not_lt.mp hs), norm_zero]
    exact integral_nonneg fun _ ↦ norm_nonneg _

/-- Additivity of `dilatedFourier` in the kernel. -/
theorem dilatedFourier_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : G →* (H →L[ℂ] H)} (hπ : IsStronglyContinuousUnitary π)
    {K₁ K₂ : G → ℂ} (hK₁ : Integrable K₁ (haarMeasure G))
    (hK₂ : Integrable K₂ (haarMeasure G)) (s : ℝ) :
    dilatedFourier π (fun x ↦ K₁ x + K₂ x) s =
      dilatedFourier π K₁ s + dilatedFourier π K₂ s := by
  by_cases hs : 0 < s
  · simp only [dilatedFourier_of_pos hs]
    exact groupFourierTransform_add (hπ.dilateRep hs) hK₁ hK₂
  · simp [not_lt.mp hs]

/-- Scalar homogeneity of `dilatedFourier` in the kernel. -/
theorem dilatedFourier_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : G →* (H →L[ℂ] H)} (hπ : IsStronglyContinuousUnitary π)
    (c : ℂ) {K : G → ℂ} (hK : Integrable K (haarMeasure G)) (s : ℝ) :
    dilatedFourier π (fun x ↦ c * K x) s = c • dilatedFourier π K s := by
  by_cases hs : 0 < s
  · simp only [dilatedFourier_of_pos hs]
    exact groupFourierTransform_smul (hπ.dilateRep hs) c hK
  · simp [not_lt.mp hs]

/-- Multiplication of scales for `dilatedFourier`:
for $r, s > 0$, `dilatedFourier π K (r * s) = dilatedFourier (dilateRep r hr π) K s`. -/
theorem dilatedFourier_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : G →* (H →L[ℂ] H)) (K : G → ℂ) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) :
    dilatedFourier π K (r * s) = dilatedFourier (dilateRep r hr π) K s := by
  rw [dilatedFourier_of_pos (mul_pos hr hs), dilatedFourier_of_pos hs]
  congr 1; ext1 x; simp only [dilateRep_apply, dilation_dilation hr hs]

/-- Dilation derivative in coordinates: for $s > 0$,
$\frac{d}{ds} \Phi(\delta_s(x)) = s^{-1} \Lambda \Phi(\delta_s(x))$. -/
theorem hasDerivAt_coords_dilation {s : ℝ} (hs : 0 < s) (x : G) :
    HasDerivAt (fun t : ℝ ↦ coords (dilation t x))
      (s⁻¹ • weightDiagCLM G (coords (dilation s x))) s := by
  rw [hasDerivAt_pi]; intro i
  simp only [coords_dilation, Pi.smul_apply, weightDiagCLM_apply, smul_eq_mul]
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ weights (G := G) i)
      (weights (G := G) i * s ^ (weights (G := G) i - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  convert hrpow.mul_const (coords x i) using 1
  rw [Real.rpow_sub_one hs.ne']; ring

/-- Inverse dilation derivative in coordinates: for $s > 0$,
$\frac{d}{ds} \Phi(\delta_{s^{-1}}(x)) = -s^{-1} \Lambda \Phi(\delta_{s^{-1}}(x))$. -/
theorem hasDerivAt_coords_dilation_inv {s : ℝ} (hs : 0 < s) (x : G) :
    HasDerivAt (fun t : ℝ ↦ coords (dilation t⁻¹ x))
      (-(s⁻¹ • weightDiagCLM G (coords (dilation s⁻¹ x)))) s := by
  rw [hasDerivAt_pi]; intro i
  simp only [coords_dilation, Pi.neg_apply, Pi.smul_apply, weightDiagCLM_apply, smul_eq_mul]
  have hrpow : HasDerivAt (fun t : ℝ ↦ t⁻¹ ^ weights (G := G) i)
      (-(weights (G := G) i * s ^ (-weights (G := G) i - 1))) s := by
    have h0 : HasDerivAt (fun t : ℝ ↦ t ^ (-weights (G := G) i))
        ((-weights (G := G) i) * s ^ (-weights (G := G) i - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    refine (h0.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [eventually_gt_nhds hs] with t ht
    rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le]
  convert hrpow.mul_const (coords x i) using 1
  rw [Real.inv_rpow hs.le, Real.rpow_sub_one hs.ne', Real.rpow_neg hs.le]; ring

/-- Euler radial differential operator $\sum_{i=1}^n d_i u_i \partial_i$ on $G$. -/
noncomputable def eulerRadialOp (K : G → ℂ) (x : G) : ℂ :=
  fderiv ℝ (K ∘ (coords (G := G)).symm) (coords x) (weightDiagCLM G (coords x))

/-- Definitional unfolding of `eulerRadialOp`. -/
theorem eulerRadialOp_def (K : G → ℂ) (x : G) :
    eulerRadialOp K x =
      fderiv ℝ (K ∘ (coords (G := G)).symm) (coords x) (weightDiagCLM G (coords x)) := rfl

/-- Euler dilation generator $\mathcal{E} K := -Q K - \sum_{i=1}^n d_i u_i \partial_i K$,
satisfying $s \partial_s K_s = (\mathcal{E} K)_s$ for $s > 0$. -/
noncomputable def eulerKernel (K : G → ℂ) (x : G) : ℂ :=
  -((homDim G : ℝ) : ℂ) * K x - eulerRadialOp K x

/-- Definitional unfolding of `eulerKernel`. -/
theorem eulerKernel_def (K : G → ℂ) (x : G) :
    eulerKernel K x = -((homDim G : ℝ) : ℂ) * K x - eulerRadialOp K x := rfl

/-- Pointwise Euler derivative formula for dilated kernels: for $s > 0$,
$\frac{d}{ds} K_s(x) = s^{-1} (\mathcal{E} K)_s(x)$. -/
theorem hasDerivAt_dilatedKernel {K : G → ℂ} {s : ℝ} (hs : 0 < s) (x : G)
    (hK : DifferentiableAt ℝ (K ∘ (coords (G := G)).symm) (coords (dilation s⁻¹ x))) :
    HasDerivAt (fun t : ℝ ↦ dilatedKernel t K x)
      ((s⁻¹ : ℂ) * dilatedKernel s (eulerKernel K) x) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ((t ^ (-homDim G) : ℝ) : ℂ))
      (((-homDim G * s ^ (-homDim G - 1) : ℝ) : ℂ)) s :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      (Real.hasDerivAt_rpow_const (Or.inl hs.ne'))).congr_deriv (by simp)
  have h2 : HasDerivAt (fun t : ℝ ↦ K (dilation t⁻¹ x))
      (-((s⁻¹ : ℂ) * eulerRadialOp K (dilation s⁻¹ x))) s := by
    have hcomp : HasDerivAt (fun t : ℝ ↦ K (dilation t⁻¹ x))
        (fderiv ℝ (K ∘ (coords (G := G)).symm) (coords (dilation s⁻¹ x))
          (-(s⁻¹ • weightDiagCLM G (coords (dilation s⁻¹ x))))) s :=
      (hK.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_coords_dilation_inv hs x)).congr_of_eventuallyEq
        (.of_forall fun t ↦ by simp only [Function.comp_apply, coords.symm_apply_apply])
    refine hcomp.congr_deriv ?_
    rw [map_neg, map_smul, Complex.real_smul, ← eulerRadialOp_def, Complex.ofReal_inv]
  have hmul := (h1.mul h2).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  refine hmul.congr_deriv ?_
  rw [Real.rpow_sub_one hs.ne']
  simp only [dilatedKernel_apply, eulerKernel_def]; push_cast; ring

/-- Derivative formula
`deriv (fun t ↦ dilatedKernel t K x) s = s⁻¹ * dilatedKernel s (eulerKernel K) x`. -/
theorem deriv_dilatedKernel {K : G → ℂ} {s : ℝ} (hs : 0 < s) (x : G)
    (hK : DifferentiableAt ℝ (K ∘ (coords (G := G)).symm) (coords (dilation s⁻¹ x))) :
    deriv (fun t : ℝ ↦ dilatedKernel t K x) s =
      (s⁻¹ : ℂ) * dilatedKernel s (eulerKernel K) x :=
  (hasDerivAt_dilatedKernel hs x hK).deriv

/-- Euler scaling identity for dilated kernels:
$s \cdot \partial_s K_s(x) = (\mathcal{E} K)_s(x)$. -/
theorem smul_deriv_dilatedKernel {K : G → ℂ} {s : ℝ} (hs : 0 < s) (x : G)
    (hK : DifferentiableAt ℝ (K ∘ (coords (G := G)).symm) (coords (dilation s⁻¹ x))) :
    (s : ℂ) * deriv (fun t : ℝ ↦ dilatedKernel t K x) s = dilatedKernel s (eulerKernel K) x := by
  rw [deriv_dilatedKernel hs x hK, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hs.ne')]

end GeneralGroup

section SmoothEuler

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SmoothHomogeneousGroup G]

private theorem norm_coords_le_rpow_maxWeight [Nontrivial G] (x : G) :
    ‖coords x‖ ≤ (2 : ℝ) ^ maxWeight G * (1 + homNorm x) ^ maxWeight G := by
  have h2x : 1 ≤ 2 * (1 + homNorm x) := by linarith [homNorm_nonneg x]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (Real.rpow_nonneg (by linarith [homNorm_nonneg x]) _))).2 fun i ↦ ?_
  rw [Real.norm_eq_abs]
  have h1 := abs_coords_le_rpow_homNorm x i
  have h2 : (2 * homNorm x) ^ weights (G := G) i ≤
      (2 * (1 + homNorm x)) ^ weights (G := G) i :=
    Real.rpow_le_rpow (by linarith [homNorm_nonneg x]) (by linarith) (weights_pos i).le
  have h3 : (2 * (1 + homNorm x)) ^ weights (G := G) i ≤
      (2 * (1 + homNorm x)) ^ maxWeight G :=
    Real.rpow_le_rpow_of_exponent_le h2x (weights_le_maxWeight i)
  exact (h1.trans (h2.trans h3)).trans_eq
    (Real.mul_rpow zero_le_two (by linarith [homNorm_nonneg x]))

private theorem norm_iteratedFDeriv_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (j : ℕ) (u : E) :
    ‖iteratedFDeriv ℝ j (L : E → F) u‖ ≤ ‖L‖ * (1 + ‖u‖) := by
  rcases j with _ | _ | j
  · rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm u).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg L))
  · rw [norm_iteratedFDeriv_one, L.fderiv]
    exact le_mul_of_one_le_right (norm_nonneg L) (by linarith [norm_nonneg u])
  · have hfd : fderiv ℝ (L : E → F) = fun _ ↦ L := by ext1 y; exact L.fderiv
    rw [← norm_iteratedFDeriv_fderiv, hfd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j),
      Pi.zero_apply, norm_zero]
    positivity

/-- Stability of $\mathcal{S}(G)$ under the Euler radial operator `eulerRadialOp`. -/
theorem IsSmoothRapidDecay.eulerRadialOp {K : G → ℂ} (hK : IsSmoothRapidDecay K) :
    IsSmoothRapidDecay (_root_.HomogeneousGroup.eulerRadialOp K) := by
  rcases subsingleton_or_nontrivial G with hsub | _
  · have heq : _root_.HomogeneousGroup.eulerRadialOp K = fun x : G ↦ (0 : ℂ) * K x := by
      ext x; simp [_root_.HomogeneousGroup.eulerRadialOp_def, Subsingleton.elim x 1, coords_one]
    rw [heq]; exact hK.smul 0
  · let E := Fin (dim G) → ℝ
    let F : E → ℂ := K ∘ (coords (G := G)).symm
    let L : E →L[ℝ] E := weightDiagCLM G
    let B : (E →L[ℝ] ℂ) →L[ℝ] E →L[ℝ] ℂ := ContinuousLinearMap.id ℝ (E →L[ℝ] ℂ)
    have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F := (isSmoothRapidDecay_iff.mp hK).1
    have hF'_cd : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fderiv ℝ F) :=
      hF_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have hL_cd : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (L : E → E) := L.contDiff.of_le le_top
    have hcomp : _root_.HomogeneousGroup.eulerRadialOp K ∘ (coords (G := G)).symm =
        fun u : E ↦ B (fderiv ℝ F u) (L u) := by
      ext u; simp [_root_.HomogeneousGroup.eulerRadialOp_def, B, L, F]
    refine isSmoothRapidDecay_iff.mpr
      ⟨hcomp ▸ B.isBoundedBilinearMap.contDiff.comp₂ hF'_cd hL_cd, fun k Lexp ↦ ?_⟩
    let L' : ℝ := max 0 Lexp + maxWeight G
    choose C hC using fun i : Fin (k + 1) ↦ (isSmoothRapidDecay_iff.mp hK).2 (i.1 + 1) L'
    let Cmax : ℝ := ∑ i : Fin (k + 1), C i
    have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun i _ ↦ (hC i).1
    refine ⟨(1 + (2 : ℝ) ^ maxWeight G) * ‖L‖ * Cmax *
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ), by positivity, fun x ↦ ?_⟩
    have h1x_pos : 0 < 1 + homNorm x := by linarith [homNorm_nonneg x]
    have hnorm_u : 1 + ‖coords x‖ ≤
        (1 + (2 : ℝ) ^ maxWeight G) * (1 + homNorm x) ^ maxWeight G := by
      have h1 : (1 : ℝ) ≤ (1 + homNorm x) ^ maxWeight G :=
        Real.one_le_rpow (by linarith [homNorm_nonneg x]) (maxWeight_pos (G := G)).le
      linarith [norm_coords_le_rpow_maxWeight x]
    have hbil := B.norm_iteratedFDeriv_le_of_bilinear_of_le_one hF'_cd hL_cd (coords x) (n := k)
      (by simp) ContinuousLinearMap.norm_id_le
    calc ‖iteratedFDeriv ℝ k (_root_.HomogeneousGroup.eulerRadialOp K ∘
          (coords (G := G)).symm) (coords x)‖
      _ ≤ ∑ i ∈ Finset.range (k + 1), ↑(k.choose i) *
            ‖iteratedFDeriv ℝ i (fderiv ℝ F) (coords x)‖ *
            ‖iteratedFDeriv ℝ (k - i) (L : E → E) (coords x)‖ := by
          rw [hcomp]; exact hbil
      _ ≤ ∑ i ∈ Finset.range (k + 1), ↑(k.choose i) *
            ((1 + (2 : ℝ) ^ maxWeight G) * ‖L‖ * Cmax * (1 + homNorm x) ^ (-Lexp)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i < k + 1 := Finset.mem_range.mp hi
          have hF_i :
              ‖iteratedFDeriv ℝ i (fderiv ℝ F) (coords x)‖ ≤ Cmax * (1 + homNorm x) ^ (-L') := by
            rw [norm_iteratedFDeriv_fderiv]
            exact ((hC ⟨i, hik⟩).2 x).trans (mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun j _ ↦ (hC j).1) (Finset.mem_univ (Fin.mk i hik)))
              (by positivity))
          have hL_j : ‖iteratedFDeriv ℝ (k - i) (L : E → E) (coords x)‖ ≤
              ‖L‖ * (1 + (2 : ℝ) ^ maxWeight G) * (1 + homNorm x) ^ maxWeight G :=
            (norm_iteratedFDeriv_clm_le L (k - i) (coords x)).trans
              ((mul_le_mul_of_nonneg_left hnorm_u (norm_nonneg L)).trans_eq (by ring))
          have hpow : (1 + homNorm x) ^ (-L') * (1 + homNorm x) ^ maxWeight G ≤
              (1 + homNorm x) ^ (-Lexp) := by
            rw [← Real.rpow_add h1x_pos]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith [homNorm_nonneg x])
              (by dsimp [L']; linarith [le_max_right 0 Lexp])
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ‖iteratedFDeriv ℝ i (fderiv ℝ F) (coords x)‖ *
                ‖iteratedFDeriv ℝ (k - i) (L : E → E) (coords x)‖
            _ ≤ (Cmax * (1 + homNorm x) ^ (-L')) *
                  (‖L‖ * (1 + (2 : ℝ) ^ maxWeight G) * (1 + homNorm x) ^ maxWeight G) :=
                mul_le_mul hF_i hL_j (norm_nonneg _) (by positivity)
            _ ≤ (1 + (2 : ℝ) ^ maxWeight G) * ‖L‖ * Cmax * (1 + homNorm x) ^ (-Lexp) := by
                calc _ = (1 + (2 : ℝ) ^ maxWeight G) * ‖L‖ * Cmax *
                      ((1 + homNorm x) ^ (-L') * (1 + homNorm x) ^ maxWeight G) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by rw [← Finset.sum_mul]; ring

/-- Stability of $\mathcal{S}(G)$ under the Euler dilation generator `eulerKernel`. -/
theorem IsSmoothRapidDecay.eulerKernel {K : G → ℂ} (hK : IsSmoothRapidDecay K) :
    IsSmoothRapidDecay (_root_.HomogeneousGroup.eulerKernel K) := by
  have hsm := (hK.smul (-((homDim G : ℝ) : ℂ))).add ((hK.eulerRadialOp).smul (-1))
  convert hsm using 1; ext x; simp [_root_.HomogeneousGroup.eulerKernel_def, sub_eq_add_neg]

private theorem integrable_one_add_homNorm_neg_homDim_sub_one :
    Integrable (fun x : G ↦ (1 + homNorm x) ^ (-(homDim G + 1))) (haarMeasure G) := by
  have hm : AEStronglyMeasurable (fun x : G ↦ (1 + homNorm x) ^ (-(homDim G + 1)))
      (haarMeasure G) :=
    ((continuous_const.add continuous_homNorm).rpow_const fun x ↦
      Or.inl (by change 1 + homNorm x ≠ 0; linarith [homNorm_nonneg x])).aestronglyMeasurable
  refine ⟨hm, ?_⟩; rw [HasFiniteIntegral]
  have hcongr : (fun x : G ↦ ‖(1 + homNorm x) ^ (-(homDim G + 1))‖ₑ) =
      fun x : G ↦ ENNReal.ofReal ((1 + homNorm x) ^ (-(homDim G + 1))) := by
    ext x
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [homNorm_nonneg x]) _)]
  rw [hcongr]; exact lintegral_one_add_homNorm_rpow_lt_top (G := G) (by linarith)

private theorem exists_bound_dilatedKernel_euler_on_Icc {K : G → ℂ} (hK : IsSmoothRapidDecay K)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc a b, ∀ x : G,
      ‖(t⁻¹ : ℂ) * dilatedKernel t (eulerKernel K) x‖ ≤
        M * (1 + homNorm x) ^ (-(homDim G + 1)) := by
  obtain ⟨C', hC'_nn, hC'⟩ := hK.eulerKernel.bound_rpow (homDim G + 1)
  let c : ℝ := min 1 b⁻¹
  have hc_pos : 0 < c := lt_min zero_lt_one (inv_pos.mpr (ha.trans_le hab))
  let M : ℝ := a⁻¹ * a ^ (-homDim G) * C' * c ^ (-(homDim G + 1))
  refine ⟨M, by positivity, fun t ht x ↦ ?_⟩
  have ht_pos : 0 < t := ha.trans_le ht.1
  have h1x_pos : 0 < 1 + homNorm x := by linarith [homNorm_nonneg x]
  have h1_ratio : c * (1 + homNorm x) ≤ 1 + homNorm (dilation t⁻¹ x) := by
    rw [homNorm_dilation (inv_nonneg.mpr ht_pos.le)]
    have hc1 : c ≤ 1 := min_le_left _ _
    have hc2 : c ≤ t⁻¹ := (min_le_right 1 b⁻¹).trans (inv_anti₀ ht_pos ht.2)
    nlinarith [homNorm_nonneg x]
  have hrpow_x : (1 + homNorm (dilation t⁻¹ x)) ^ (-(homDim G + 1)) ≤
      c ^ (-(homDim G + 1)) * (1 + homNorm x) ^ (-(homDim G + 1)) := by
    have hle := Real.rpow_le_rpow_of_nonpos (z := -(homDim G + 1)) (mul_pos hc_pos h1x_pos)
      h1_ratio (by linarith [homDim_nonneg (G := G)])
    rwa [Real.mul_rpow hc_pos.le h1x_pos.le] at hle
  have ht_inv : t⁻¹ ≤ a⁻¹ := inv_anti₀ ha ht.1
  have ht_Q : t ^ (-homDim G) ≤ a ^ (-homDim G) :=
    Real.rpow_le_rpow_of_nonpos ha ht.1 (neg_nonpos.mpr (homDim_nonneg (G := G)))
  calc ‖(t⁻¹ : ℂ) * dilatedKernel t (eulerKernel K) x‖
    _ = t⁻¹ * (t ^ (-homDim G) * ‖eulerKernel K (dilation t⁻¹ x)‖) := by
        rw [dilatedKernel_apply, norm_mul, norm_mul, norm_inv, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
          Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    _ ≤ a⁻¹ * (a ^ (-homDim G) * (C' * (1 + homNorm (dilation t⁻¹ x)) ^ (-(homDim G + 1)))) := by
        gcongr; exact hC' (dilation t⁻¹ x)
    _ ≤ a⁻¹ * (a ^ (-homDim G) * (C' * (c ^ (-(homDim G + 1)) *
          (1 + homNorm x) ^ (-(homDim G + 1))))) := by gcongr
    _ = M * (1 + homNorm x) ^ (-(homDim G + 1)) := by dsimp [M]; ring

/-- **Euler integral cancellation**: for every $K \in \mathcal{S}(G)$, the Euler dilation
generator has zero Haar integral: $\int_G (\mathcal{E} K)(x)\,d\mu(x) = 0$. -/
theorem integral_eulerKernel_eq_zero {K : G → ℂ} (hK : IsSmoothRapidDecay K) :
    ∫ x : G, eulerKernel K x ∂haarMeasure G = 0 := by
  obtain ⟨M, -, hbd⟩ := exists_bound_dilatedKernel_euler_on_Icc hK
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 3 / 2 by norm_num)
  have hF_meas : ∀ᶠ t in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun x : G ↦ dilatedKernel t K x) (haarMeasure G) := by
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with t _
    exact ((hK.continuous.comp (continuous_dilation t⁻¹)).const_mul _).aestronglyMeasurable
  have hdiff_all : ∀ x : G, ∀ t ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      HasDerivAt (fun s : ℝ ↦ dilatedKernel s K x)
        ((t⁻¹ : ℂ) * dilatedKernel t (eulerKernel K) x) t := fun x t ht ↦
    hasDerivAt_dilatedKernel (lt_of_lt_of_le (by norm_num) ht.1) x
      (((isSmoothRapidDecay_iff.mp hK).1.differentiable (by simp)) _)
  have hF'_meas : AEStronglyMeasurable
      (fun x : G ↦ ((1 : ℝ)⁻¹ : ℂ) * dilatedKernel 1 (eulerKernel K) x) (haarMeasure G) :=
    (((hK.eulerKernel.continuous.comp (continuous_dilation 1⁻¹)).const_mul _).const_mul
      _).aestronglyMeasurable
  have hF1_int : Integrable (fun x : G ↦ dilatedKernel 1 K x) (haarMeasure G) := by
    simpa [dilatedKernel_apply, dilation_one] using hK.integrable
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F := fun t x ↦ dilatedKernel t K x)
    (F' := fun t x ↦ (t⁻¹ : ℂ) * dilatedKernel t (eulerKernel K) x)
    (Icc_mem_nhds (by norm_num) (by norm_num)) hF_meas hF1_int hF'_meas
    (.of_forall fun x t ht ↦ hbd t ht x)
    (integrable_one_add_homNorm_neg_homDim_sub_one.const_mul M)
    (.of_forall hdiff_all)).2
  have hconst : ∀ᶠ t in 𝓝 (1 : ℝ),
      (∫ x : G, dilatedKernel t K x ∂haarMeasure G) = ∫ x : G, K x ∂haarMeasure G := by
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    have heq := integral_comp_dilation (G := G) ht (fun x ↦ dilatedKernel t K x)
    have hmul := congrArg (t ^ homDim G • ·) heq
    rw [smul_smul, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_smul,
      ← integral_smul] at hmul
    rw [← hmul]; refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [dilatedKernel_apply, dilation_inv_dilation ht, ← Complex.coe_smul, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add ht, add_neg_cancel,
      Real.rpow_zero, Complex.ofReal_one, one_mul]
  simpa [dilatedKernel_apply, dilation_one] using
    hder.unique ((hasDerivAt_const (1 : ℝ) _).congr_of_eventuallyEq hconst)

private theorem dilatedFourier_slope_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {π : G →* (H →L[ℂ] H)}
    (hπ : IsStronglyContinuousUnitary π) {K : G → ℂ} (hK : IsSmoothRapidDecay K)
    {s h : ℝ} (hs : 0 < s) (hsh : 0 < s + h) :
    h⁻¹ • (dilatedFourier π K (s + h) - dilatedFourier π K s) -
        (s⁻¹ : ℂ) • dilatedFourier π (eulerKernel K) s =
      groupFourierTransform π (fun x ↦
        (h⁻¹ : ℂ) * (dilatedKernel (s + h) K x - dilatedKernel s K x) -
        (s⁻¹ : ℂ) * dilatedKernel s (eulerKernel K) x) := by
  have hi1 := integrable_dilatedKernel hsh hK.integrable
  have hi2 := integrable_dilatedKernel hs hK.integrable
  have hi3 := integrable_dilatedKernel hs hK.eulerKernel.integrable
  rw [dilatedFourier_eq_groupFourierTransform_dilatedKernel hsh hπ hK.integrable,
    dilatedFourier_eq_groupFourierTransform_dilatedKernel hs hπ hK.integrable,
    dilatedFourier_eq_groupFourierTransform_dilatedKernel hs hπ hK.eulerKernel.integrable]
  have h12 : groupFourierTransform π (dilatedKernel (s + h) K) -
        groupFourierTransform π (dilatedKernel s K) =
      groupFourierTransform π (dilatedKernel (s + h) K - dilatedKernel s K) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (groupFourierTransform π (dilatedKernel s K)),
      ← groupFourierTransform_smul hπ (-1) hi2,
      ← groupFourierTransform_add hπ hi1 (hi2.const_mul (-1))]
    congr 1; ext x; simp [sub_eq_add_neg]
  have hs1 := groupFourierTransform_smul hπ (h⁻¹ : ℂ) (hi1.sub hi2)
  have hs2 := groupFourierTransform_smul hπ (s⁻¹ : ℂ) hi3
  rw [h12, ← Complex.coe_smul h⁻¹, Complex.ofReal_inv, ← hs1, ← hs2, sub_eq_add_neg,
    ← neg_one_smul ℂ (groupFourierTransform π
      (fun x ↦ (s⁻¹ : ℂ) * dilatedKernel s (eulerKernel K) x)),
    ← groupFourierTransform_smul hπ (-1) (hi3.const_mul _),
    ← groupFourierTransform_add hπ ((hi1.sub hi2).const_mul _) ((hi3.const_mul _).const_mul (-1))]
  congr 1; ext x; simp only [Pi.sub_apply]; ring

/-- Operator-norm Euler derivative of `dilatedFourier π K s`:
for $K \in \mathcal{S}(G)$, strongly continuous unitary $\pi$, and $s > 0$,
$\frac{d}{ds} \widehat{K}(s \cdot \pi) = s^{-1} \widehat{\mathcal{E} K}(s \cdot \pi)$
in $\mathcal{B}(H)$. -/
theorem hasDerivAt_dilatedFourier {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : G →* (H →L[ℂ] H)} (hπ : IsStronglyContinuousUnitary π)
    {K : G → ℂ} (hK : IsSmoothRapidDecay K) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ dilatedFourier π K t)
      ((s⁻¹ : ℂ) • dilatedFourier π (eulerKernel K) s) s := by
  have hs2 : 0 < s / 2 := by positivity
  obtain ⟨M, -, hbd⟩ := exists_bound_dilatedKernel_euler_on_Icc hK hs2 (b := 3 * s / 2)
    (by linarith)
  let D : ℝ → G → ℂ := fun h x ↦
    (h⁻¹ : ℂ) * (dilatedKernel (s + h) K x - dilatedKernel s K x) -
      (s⁻¹ : ℂ) * dilatedKernel s (eulerKernel K) x
  have hball : Metric.ball (0 : ℝ) (s / 2) \ {(0 : ℝ)} ∈ 𝓝[≠] (0 : ℝ) := by
    rw [Set.sdiff_eq, Set.inter_comm]
    exact inter_mem_nhdsWithin {(0 : ℝ)}ᶜ (Metric.ball_mem_nhds (0 : ℝ) hs2)
  have hD_norm : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ‖h⁻¹ • (dilatedFourier π K (s + h) - dilatedFourier π K s) -
        (s⁻¹ : ℂ) • dilatedFourier π (eulerKernel K) s‖ ≤ ∫ x : G, ‖D h x‖ ∂haarMeasure G := by
    filter_upwards [hball] with h ⟨hh_ball, _⟩
    have hsh_pos : 0 < s + h := by
      have hh_abs : |h| < s / 2 := by simpa [Real.dist_eq] using hh_ball
      linarith [abs_lt.mp hh_abs]
    rw [dilatedFourier_slope_eq hπ hK hs hsh_pos]; exact opNorm_groupFourierTransform_le π (D h)
  have h_meas : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      AEStronglyMeasurable (fun x : G ↦ ‖D h x‖) (haarMeasure G) := by
    filter_upwards [hball] with h ⟨hh_ball, _⟩
    have hsh_pos : 0 < s + h := by
      have hh_abs : |h| < s / 2 := by simpa [Real.dist_eq] using hh_ball
      linarith [abs_lt.mp hh_abs]
    exact (((((integrable_dilatedKernel hsh_pos hK.integrable).sub
      (integrable_dilatedKernel hs hK.integrable)).const_mul _).sub
      ((integrable_dilatedKernel hs hK.eulerKernel.integrable).const_mul _)).1.norm)
  have h_bound : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂haarMeasure G,
      ‖‖D h x‖‖ ≤ 2 * M * (1 + homNorm x) ^ (-(homDim G + 1)) := by
    filter_upwards [hball] with h ⟨hh_ball, hh_ne⟩
    have hh_abs : |h| < s / 2 := by simpa [Real.dist_eq] using hh_ball
    refine .of_forall fun x ↦ ?_
    have hIcc : s ∈ Set.Icc (s / 2) (3 * s / 2) ∧ s + h ∈ Set.Icc (s / 2) (3 * s / 2) :=
      ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith [abs_lt.mp hh_abs], by linarith [abs_lt.mp hh_abs]⟩⟩
    have hmvt : ‖dilatedKernel (s + h) K x - dilatedKernel s K x‖ ≤
        (M * (1 + homNorm x) ^ (-(homDim G + 1))) * |h| := by
      have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Set.Icc (s / 2) (3 * s / 2)) (f := fun t : ℝ ↦ dilatedKernel t K x)
        (fun t ht ↦ (hasDerivAt_dilatedKernel (lt_of_lt_of_le hs2 ht.1) x
          (((isSmoothRapidDecay_iff.mp hK).1.differentiable (by simp)) _)).hasDerivWithinAt)
        (fun t ht ↦ hbd t ht x) (convex_Icc (s / 2) (3 * s / 2)) hIcc.1 hIcc.2
      simpa [Real.norm_eq_abs, add_sub_cancel_left] using hle
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(h⁻¹ : ℂ) * (dilatedKernel (s + h) K x - dilatedKernel s K x)‖ ≤
        M * (1 + homNorm x) ^ (-(homDim G + 1)) := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg h))).trans_eq ?_
      rw [← mul_assoc, mul_comm |h|⁻¹, mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh_ne), mul_one]
    have h2 : ‖(s⁻¹ : ℂ) * dilatedKernel s (eulerKernel K) x‖ ≤
        M * (1 + homNorm x) ^ (-(homDim G + 1)) := hbd s hIcc.1 x
    calc _ ≤ M * (1 + homNorm x) ^ (-(homDim G + 1)) + M * (1 + homNorm x) ^ (-(homDim G + 1)) :=
          add_le_add h1 h2
      _ = 2 * M * (1 + homNorm x) ^ (-(homDim G + 1)) := by ring
  have h_lim : ∀ᵐ x ∂haarMeasure G, Tendsto (fun h : ℝ ↦ ‖D h x‖) (𝓝[≠] 0) (𝓝 0) :=
    .of_forall fun x ↦ by
      have hder := tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivAt_dilatedKernel hs x
        (((isSmoothRapidDecay_iff.mp hK).1.differentiable (by simp)) _)).tendsto_slope_zero
      exact hder.congr fun h ↦ by
        dsimp only [D]
        rw [Complex.real_smul, Complex.ofReal_inv]
  have hD_tendsto : Tendsto (fun h : ℝ ↦ ∫ x : G, ‖D h x‖ ∂haarMeasure G) (𝓝[≠] 0) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence
      (fun x : G ↦ 2 * M * (1 + homNorm x) ^ (-(homDim G + 1))) h_meas h_bound
      (integrable_one_add_homNorm_neg_homDim_sub_one.const_mul (2 * M)) h_lim
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD_tendsto
    (.of_forall fun _ ↦ norm_nonneg _) hD_norm

/-- Operator-norm derivative `deriv (fun t ↦ dilatedFourier π K t) s` for $s > 0$. -/
theorem deriv_dilatedFourier {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : G →* (H →L[ℂ] H)} (hπ : IsStronglyContinuousUnitary π)
    {K : G → ℂ} (hK : IsSmoothRapidDecay K) {s : ℝ} (hs : 0 < s) :
    deriv (fun t : ℝ ↦ dilatedFourier π K t) s =
      (s⁻¹ : ℂ) • dilatedFourier π (eulerKernel K) s :=
  (hasDerivAt_dilatedFourier hπ hK hs).deriv

/-- Euler scaling identity for the dilated group Fourier transform:
$s \cdot \frac{d}{ds} \widehat{K}(s \cdot \pi) = \widehat{\mathcal{E} K}(s \cdot \pi)$
for $K \in \mathcal{S}(G)$ and $s > 0$. -/
theorem smul_deriv_dilatedFourier {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : G →* (H →L[ℂ] H)} (hπ : IsStronglyContinuousUnitary π)
    {K : G → ℂ} (hK : IsSmoothRapidDecay K) {s : ℝ} (hs : 0 < s) :
    (s : ℂ) • deriv (fun t : ℝ ↦ dilatedFourier π K t) s =
      dilatedFourier π (eulerKernel K) s := by
  rw [deriv_dilatedFourier hπ hK hs, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne'), one_smul]

/-- Logarithmic-scale derivative of `dilatedFourier`:
$\frac{d}{du} \widehat{K}(e^u \cdot \pi) = \widehat{\mathcal{E} K}(e^u \cdot \pi)$. -/
theorem hasDerivAt_dilatedFourier_comp_exp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {π : G →* (H →L[ℂ] H)}
    (hπ : IsStronglyContinuousUnitary π) {K : G → ℂ} (hK : IsSmoothRapidDecay K) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ dilatedFourier π K (Real.exp t))
      (dilatedFourier π (eulerKernel K) (Real.exp u)) u := by
  have hcomp := (hasDerivAt_dilatedFourier hπ hK (Real.exp_pos u)).scomp u (Real.hasDerivAt_exp u)
  refine hcomp.congr_deriv ?_
  rw [← Complex.coe_smul (Real.exp u), smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.exp_pos u).ne', Complex.ofReal_one, one_smul]

end SmoothEuler

section ConcreteWitnesses

/-- Concrete Euclidean character scaling law on `Multiplicative (Fin 1 → ℝ)`:
for any character representation family $\pi_\eta(x) = e^{-2\pi i x_0 \eta_0}\mathrm{id}$,
`dilatedFourier (π ξ) K s = groupFourierTransform (π (s • ξ)) K` for every $s > 0$. -/
theorem dilatedFourier_multiplicative_pi_char_eq
    (π : (Fin 1 → ℝ) → Multiplicative (Fin 1 → ℝ) →* (ℂ →L[ℂ] ℂ))
    (hπ : ∀ (η : Fin 1 → ℝ) (x : Multiplicative (Fin 1 → ℝ)) (z : ℂ),
      π η x z = Complex.exp (-2 * Real.pi * Complex.I * ((coords x 0 : ℂ) * (η 0 : ℂ))) * z)
    (ξ : Fin 1 → ℝ) (K : Multiplicative (Fin 1 → ℝ) → ℂ) {s : ℝ} (hs : 0 < s) :
    dilatedFourier (π ξ) K s = groupFourierTransform (π (s • ξ)) K := by
  rw [dilatedFourier_of_pos hs]; congr 1
  apply MonoidHom.ext; intro x; apply ContinuousLinearMap.ext; intro z
  rw [dilateRep_apply, hπ (s • ξ) x z, hπ ξ (dilation s x) z]
  congr 2
  have h0 : coords (dilation s x) 0 = s * coords x 0 := by
    rw [coords_dilation]; change s ^ (1 : ℝ) * coords x 0 = _; rw [Real.rpow_one]
  rw [h0, Pi.smul_apply, smul_eq_mul]; push_cast; ring

private theorem exists_nonneg_isSmoothRapidDecay_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SmoothHomogeneousGroup G] :
    ∃ g : G → ℝ, Continuous g ∧ (∀ x : G, 0 ≤ g x) ∧ g 1 = 1 ∧
      IsSmoothRapidDecay (fun x : G ↦ ((g x : ℝ) : ℂ)) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let h : (Fin (dim G) → ℝ) → ℝ := fun u ↦ ∏ i : Fin (dim G), φ (u i)
  let g : G → ℝ := fun x ↦ h (coords x)
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := by
    have hprod : ∀ s : Finset (Fin (dim G)),
        ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin (dim G) → ℝ ↦ ∏ i ∈ s, φ (u i)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const (c := (1 : ℝ)))
      | insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact (φ.contDiff.comp ((contDiff_apply ℝ (fun _ ↦ ℝ) a).of_le le_top)).mul ih
    exact hprod Finset.univ
  have hf_comp : (fun x : G ↦ ((g x : ℝ) : ℂ)) ∘ (coords (G := G)).symm =
      fun u ↦ ((h u : ℝ) : ℂ) := by ext u; simp [g]
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) ((fun x : G ↦ ((g x : ℝ) : ℂ)) ∘ (coords (G := G)).symm) := by
    rw [hf_comp]; exact (Complex.ofRealCLM.contDiff.of_le le_top).comp hh_cd
  have hh_supp : HasCompactSupport h := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ : Fin (dim G) ↦ isCompact_closedBall (0 : ℝ) 2) fun u hu i _ ↦ ?_
    have hne : φ (u i) ≠ 0 := fun h0 ↦ hu (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hmem : u i ∈ Metric.ball (0 : ℝ) 2 := by rw [← φ.support_eq]; exact hne
    exact Metric.ball_subset_closedBall hmem
  have hf_supp : HasCompactSupport ((fun x : G ↦ ((g x : ℝ) : ℂ)) ∘ (coords (G := G)).symm) := by
    rw [hf_comp]; exact hh_supp.comp_left Complex.ofReal_zero
  have hφ0 : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  refine ⟨g, hh_cd.continuous.comp coords.continuous,
    fun x ↦ Finset.prod_nonneg fun _ _ ↦ φ.nonneg,
    by simp [g, h, hφ0], isSmoothRapidDecay_of_contDiff_hasCompactSupport hf_cd hf_supp⟩

/-- Constructive Euclidean witness on the nontrivial group `Multiplicative (Fin 1 → ℝ)`:
exhibits a strongly continuous unitary character family $\pi_\eta$ satisfying the scaling law
`dilatedFourier (π ξ) K s = groupFourierTransform (π (s • ξ)) K` for $s > 0$, together with a
smooth rapid-decay kernel $K \in \mathcal{S}$ whose dilated Fourier transform is nonzero at
$s = 1$ yet vanishes at $s = 0$. -/
theorem exists_dilatedFourier_witness_multiplicative_pi :
    ∃ (π : (Fin 1 → ℝ) → Multiplicative (Fin 1 → ℝ) →* (ℂ →L[ℂ] ℂ)),
      (∀ η, IsStronglyContinuousUnitary (π η)) ∧
      (∀ ξ K {s : ℝ}, 0 < s →
        dilatedFourier (π ξ) K s = groupFourierTransform (π (s • ξ)) K) ∧
      (∃ K : Multiplicative (Fin 1 → ℝ) → ℂ, IsSmoothRapidDecay K ∧
        dilatedFourier (π 0) K 1 ≠ 0 ∧ dilatedFourier (π 0) K 0 = 0) := by
  let π : (Fin 1 → ℝ) → Multiplicative (Fin 1 → ℝ) →* (ℂ →L[ℂ] ℂ) := fun η ↦
    { toFun := fun x ↦
        Complex.exp (-2 * Real.pi * Complex.I * ((coords x 0 : ℂ) * (η 0 : ℂ))) •
          ContinuousLinearMap.id ℂ ℂ
      map_one' := by
        ext
        have h0 : coords (1 : Multiplicative (Fin 1 → ℝ)) 0 = 0 := rfl
        simp [h0]
      map_mul' := fun x y ↦ by
        ext
        simp only [mul_apply_eq_comp, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          mul_one]
        have hxy : coords (x * y) 0 = coords x 0 + coords y 0 := rfl
        rw [hxy, Complex.ofReal_add, add_mul, mul_add, Complex.exp_add] }
  have hπ_def : ∀ (η : Fin 1 → ℝ) (x : Multiplicative (Fin 1 → ℝ)) (z : ℂ),
      π η x z = Complex.exp (-2 * Real.pi * Complex.I * ((coords x 0 : ℂ) * (η 0 : ℂ))) * z :=
    fun η x z ↦ by simp [π]
  have hπ_u : ∀ η, IsStronglyContinuousUnitary (π η) := fun η ↦ by
    refine ⟨fun x ↦ ?_, fun v ↦ ?_⟩
    · ext
      have hadj : ContinuousLinearMap.adjoint (π η x) 1 =
          starRingEnd ℂ
            (Complex.exp (-2 * Real.pi * Complex.I * ((coords x 0 : ℂ) * (η 0 : ℂ)))) := by
        dsimp only [π, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id, smul_apply, ContinuousLinearMap.id_apply,
          smul_eq_mul, mul_one]
      have hxinv : coords x⁻¹ 0 = -coords x 0 := rfl
      rw [hadj, hπ_def η x⁻¹ 1, mul_one, ← Complex.exp_conj]
      congr 2
      simp only [hxinv, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_neg]
      ring
    · have hc : Continuous (fun x : Multiplicative (Fin 1 → ℝ) ↦
          (coords x 0 : ℂ) * (η 0 : ℂ)) :=
        (Complex.continuous_ofReal.comp ((continuous_apply 0).comp coords.continuous)).mul
          continuous_const
      exact (Complex.continuous_exp.comp (continuous_const.mul hc)).mul continuous_const
  refine ⟨π, hπ_u, fun ξ K {s} hs ↦ dilatedFourier_multiplicative_pi_char_eq π hπ_def ξ K hs, ?_⟩
  obtain ⟨g, hg_cont, hg_nn, hg1, hK_srd⟩ :=
    exists_nonneg_isSmoothRapidDecay_one (G := Multiplicative (Fin 1 → ℝ))
  let K : Multiplicative (Fin 1 → ℝ) → ℂ := fun x ↦ ((g x : ℝ) : ℂ)
  refine ⟨K, hK_srd, ?_, dilatedFourier_of_nonpos le_rfl⟩
  intro hzero
  have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) hzero
  rw [dilatedFourier_of_pos zero_lt_one,
    groupFourierTransform_apply ((hπ_u 0).dilateRep zero_lt_one) hK_srd.integrable] at h1
  have h1' : ∫ x : Multiplicative (Fin 1 → ℝ), g x ∂haarMeasure _ = 0 := by
    have heq : (fun x : Multiplicative (Fin 1 → ℝ) ↦
        K x • (dilateRep 1 zero_lt_one (π 0) x⁻¹) (1 : ℂ)) = fun x ↦ ((g x : ℝ) : ℂ) := by
      ext x
      have hunit : dilateRep 1 zero_lt_one (π 0) x⁻¹ = ContinuousLinearMap.id ℂ ℂ := by
        ext; rw [dilateRep_apply, hπ_def]; simp
      simp [K, hunit]
    rw [heq, integral_complex_ofReal] at h1; exact Complex.ofReal_eq_zero.mp h1
  have hg_int : Integrable g (haarMeasure (Multiplicative (Fin 1 → ℝ))) := by
    have hnorm := hK_srd.integrable.norm
    exact hnorm.congr (.of_forall fun x ↦ by
      simp [Complex.norm_real, Real.norm_of_nonneg (hg_nn x)])
  have hpos : 0 < ∫ x : Multiplicative (Fin 1 → ℝ), g x ∂haarMeasure _ :=
    (integral_pos_iff_support_of_nonneg hg_nn hg_int).mpr
      (IsOpen.measure_pos (haarMeasure _)
        (isOpen_ne_fun hg_cont continuous_const) ⟨1, by simp [hg1]⟩)
  linarith

/-- Positive witness on any smooth homogeneous group $G$: there exist smooth rapid-decay functions
$f, K \in \mathcal{S}(G)$ such that the finite-scale maximal quantity
$\sup_{t \in [1, 2]} \|(f * K_t)(1)\|$ is strictly positive. -/
theorem exists_haarConv_dilatedKernel_ne_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SmoothHomogeneousGroup G] :
    ∃ f K : G → ℂ, IsSmoothRapidDecay f ∧ IsSmoothRapidDecay K ∧
      0 < ⨆ t : {t : ℝ // t ∈ Set.Icc (1 : ℝ) 2}, ‖haarConv f (dilatedKernel (t : ℝ) K) 1‖ₑ := by
  obtain ⟨h, hh_cont, hh_nn, hh1, hf_srd⟩ := exists_nonneg_isSmoothRapidDecay_one (G := G)
  let f : G → ℂ := fun x ↦ ((h x : ℝ) : ℂ)
  let g : G → ℝ := fun y ↦ h y * h y⁻¹
  have hg_cont : Continuous g := hh_cont.mul (hh_cont.comp continuous_inv)
  have hg_nn : ∀ y : G, 0 ≤ g y := fun y ↦ mul_nonneg (hh_nn y) (hh_nn y⁻¹)
  have hg_int : Integrable g (haarMeasure G) := by
    obtain ⟨C, -, hC⟩ := hf_srd.bound_rpow 0
    have hh_bd : ∀ z : G, h z ≤ C := fun z ↦ by
      have hz := hC z; simp only [neg_zero, Real.rpow_zero, mul_one] at hz
      simpa [Complex.norm_real, Real.norm_of_nonneg (hh_nn z)] using hz
    have hh_int : Integrable h (haarMeasure G) :=
      hf_srd.integrable.norm.congr (.of_forall fun z ↦ by
        simp [Complex.norm_real, Real.norm_of_nonneg (hh_nn z)])
    refine (hh_int.mul_const C).mono' hg_cont.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn y)]
    exact mul_le_mul_of_nonneg_left (hh_bd y⁻¹) (hh_nn y)
  have hint_pos : 0 < ∫ y : G, g y ∂haarMeasure G :=
    (integral_pos_iff_support_of_nonneg hg_nn hg_int).mpr
      (IsOpen.measure_pos (haarMeasure _) (isOpen_ne_fun hg_cont continuous_const) ⟨1, by
        simp [g, hh1]⟩)
  have hconv_eq : haarConv f (dilatedKernel 1 f) 1 = ((∫ y : G, g y ∂haarMeasure G : ℝ) : ℂ) := by
    rw [haarConv_def]
    have hfn : (fun y : G ↦ f y • dilatedKernel 1 f (y⁻¹ * 1)) = fun y ↦ ((g y : ℝ) : ℂ) := by
      ext y; simp [f, g, dilatedKernel_apply, dilation_one, smul_eq_mul]
    rw [hfn, integral_complex_ofReal]
  have h1_pos : 0 < ‖haarConv f (dilatedKernel 1 f) 1‖ₑ := by
    rw [hconv_eq, eNorm_pos]; exact_mod_cast hint_pos.ne'
  refine ⟨f, f, hf_srd, hf_srd, lt_of_lt_of_le h1_pos ?_⟩
  exact le_iSup (fun t : {t : ℝ // t ∈ Set.Icc (1 : ℝ) 2} ↦
    ‖haarConv f (dilatedKernel (t : ℝ) f) 1‖ₑ) ⟨1, ⟨le_rfl, by norm_num⟩⟩

/-- Negative separation witness on any nontrivial smooth homogeneous group $G$: the constant
function $1$ is continuous and bounded yet fails `IsSmoothRapidDecay`, and for any representation
$\pi$ and kernel $K$ that is nonzero at $s = 1$, `dilatedFourier π K 0 ≠ dilatedFourier π K 1`. -/
theorem exists_dilatedFourier_nonpos_separation :
    (∀ {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
        [MeasurableSpace G'] [BorelSpace G'] [SmoothHomogeneousGroup G'] [Nontrivial G'],
      Continuous (fun _ : G' ↦ (1 : ℂ)) ∧ (∀ _ : G', ‖(1 : ℂ)‖ ≤ 1) ∧
        ¬ IsSmoothRapidDecay (fun _ : G' ↦ (1 : ℂ))) ∧
    (∃ (π : Multiplicative (Fin 1 → ℝ) →* (ℂ →L[ℂ] ℂ))
        (K : Multiplicative (Fin 1 → ℝ) → ℂ),
      IsStronglyContinuousUnitary π ∧ IsSmoothRapidDecay K ∧
        dilatedFourier π K 0 = 0 ∧ dilatedFourier π K 1 ≠ 0) := by
  refine ⟨fun {_} _ _ _ _ _ _ _ ↦ ⟨continuous_const, fun _ ↦ by simp,
    not_isSmoothRapidDecay_const_one⟩, ?_⟩
  obtain ⟨π, hπ_u, _, K, hK_srd, h1, h0⟩ := exists_dilatedFourier_witness_multiplicative_pi
  exact ⟨π 0, K, hπ_u 0, hK_srd, h0, h1⟩

end ConcreteWitnesses

end HomogeneousGroup
