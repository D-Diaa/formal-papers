module

public import PaperLib.Analysis.OperatorIdeal.HomogeneousAsymptotics.WeylPeriodic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.PoissonSummation
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Poisson Summation Cube Comparison for Homogeneous Pseudodifferential Multipliers

Bridges the ambient homogeneous Fourier multiplier $B_0 \circ T_{b(2\pi \cdot)} \circ A_0$ on an
open cube $Q^\circ_{c, L} \subseteq \mathbb{R}^d$ ($d \ge 1$, $\tau > 0$) and the periodic cube
operator $P_{c, L}$ via Poisson summation and smooth off-diagonal lattice kernels:

- **Interior periodic comparison**
  (`MeasureTheory.Lp.memWeakSchattenZero_interior_sub_periodic_symbol`,
  `MeasureTheory.Lp.memWeakSchattenZero_interior_sub_periodic_operatorHomog`): on any strictly
  shrunk subcube $Q_\delta = Q^\circ_{c, L - 2\delta}$ ($0 < 2\delta < L$), the difference between
  the periodic cube multiplier and the Euclidean multiplier is represented by a $C^\infty$
  compactly supported kernel obtained by summing the translated off-diagonal lattice kernels over
  $k \in \mathbb{Z}^d \setminus \{0\}$, hence belongs to $\mathcal{S}_{p, \infty}^0$ for every
  $p > 0$.

## Main declarations

- `MeasureTheory.Lp.memWeakSchattenZero_interior_sub_periodic_symbol`
- `MeasureTheory.Lp.memWeakSchattenZero_interior_sub_periodic_operatorHomog`
-/

public section

noncomputable section

open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Module Set
open scoped BigOperators ComplexConjugate ComplexInnerProductSpace ContDiff ENNReal
  FourierTransform InnerProduct InnerProductSpace lp NNReal Pointwise RealInnerProductSpace
  SchwartzMap Topology

namespace MeasureTheory.Lp

section KernelTranslationInvariance

private theorem frequencyDeriv_const_spatial {d : ℕ} {m : ℝ} (a : TauCeti.Symbol d ℂ ℂ m)
    (ha : ∀ x ξ, a.coefficient (x, ξ) = a.coefficient (0, ξ)) (j : Fin d)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    (TauCeti.Symbol.frequencyDeriv j a).coefficient (x, ξ) =
      (TauCeti.Symbol.frequencyDeriv j a).coefficient (0, ξ) := by
  simp only [TauCeti.Symbol.coefficient_frequencyDeriv]
  rw [show (fun η ↦ a.coefficient (x, η)) = fun η ↦ a.coefficient (0, η) from funext (ha x)]

private theorem frequencyLaplacian_const_spatial {d : ℕ} {m : ℝ} (a : TauCeti.Symbol d ℂ ℂ m)
    (ha : ∀ x ξ, a.coefficient (x, ξ) = a.coefficient (0, ξ))
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    (TauCeti.Symbol.frequencyLaplacian a).coefficient (x, ξ) =
      (TauCeti.Symbol.frequencyLaplacian a).coefficient (0, ξ) := by
  simp only [TauCeti.Symbol.coefficient_frequencyLaplacian]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show (fun ζ ↦ a.coefficient (x, ζ)) = fun ζ ↦ a.coefficient (0, ζ) from funext (ha x)]

private theorem frequencyLaplacianPow_const_spatial {d : ℕ} :
    ∀ (N : ℕ) {m : ℝ} (a : TauCeti.Symbol d ℂ ℂ m),
      (∀ x ξ, a.coefficient (x, ξ) = a.coefficient (0, ξ)) →
      ∀ x ξ, (TauCeti.Symbol.frequencyLaplacianPow N a).coefficient (x, ξ) =
        (TauCeti.Symbol.frequencyLaplacianPow N a).coefficient (0, ξ)
  | 0, _, a, ha, x, ξ => by simpa using ha x ξ
  | N + 1, _, a, ha, x, ξ => by
      rw [TauCeti.Symbol.coefficient_frequencyLaplacianPow_succ,
        frequencyLaplacianPow_const_spatial N (TauCeti.Symbol.frequencyLaplacian a)
          (frequencyLaplacian_const_spatial a ha) x ξ]

private theorem quantizationKernel_eq_zero_sub_of_const_spatial {d : ℕ}
    {coeff : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ →L[ℂ] ℂ}
    (hcoeff : ∀ x ξ, coeff (x, ξ) = coeff (0, ξ)) (x y : EuclideanSpace ℝ (Fin d)) :
    TauCeti.quantizationKernel coeff x y = TauCeti.quantizationKernel coeff 0 (y - x) := by
  simp only [TauCeti.quantizationKernel_def, zero_sub, neg_sub]
  congr 1; ext ζ; rw [hcoeff x ((2 * Real.pi) • ζ)]

private theorem offDiagonalKernel_eq_zero_sub_of_const_spatial {d : ℕ} {m : ℝ}
    (a : TauCeti.Symbol d ℂ ℂ m) (ha : ∀ x ξ, a.coefficient (x, ξ) = a.coefficient (0, ξ))
    (x y : EuclideanSpace ℝ (Fin d)) :
    a.offDiagonalKernel x y = a.offDiagonalKernel 0 (y - x) := by
  by_cases hxy : x = y
  · subst hxy; simp [TauCeti.Symbol.offDiagonalKernel_self]
  · let N : ℕ := d + ⌈|m|⌉₊ + 1
    have hN : m - 2 * (N : ℝ) < -(d : ℝ) := by
      have hm_le : m ≤ (⌈|m|⌉₊ : ℝ) := (le_abs_self m).trans (Nat.le_ceil |m|)
      dsimp [N]; push_cast; linarith
    rw [a.offDiagonalKernel_eq hN hxy,
      a.offDiagonalKernel_eq hN (fun h ↦ hxy (sub_eq_zero.mp h.symm).symm), zero_sub,
      _root_.norm_neg, norm_sub_rev y x, quantizationKernel_eq_zero_sub_of_const_spatial
        (frequencyLaplacianPow_const_spatial N a ha) x y]

end KernelTranslationInvariance

section LatticeSummedKernel

private theorem norm_sub_sub_intLatticePoint_ge {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {L δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < L)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openEuclideanCube c (L - δ))
    (hy : y ∈ openEuclideanCube c (L - δ)) {k : Fin d → ℤ} (hk : k ≠ 0) :
    δ / 2 * ‖k‖ ≤ ‖y - x - L • intLatticePoint k‖ := by
  obtain ⟨i, hi⟩ : ∃ i, ‖k i‖ = ‖k‖ := by
    have : Nonempty (Fin d) := by
      by_contra h_empty
      have : IsEmpty (Fin d) := not_nonempty_iff.mp h_empty
      exact hk (Subsingleton.elim k 0)
    obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d ↦ ‖k j‖)
      Finset.univ_nonempty
    exact ⟨i, le_antisymm (norm_le_pi_norm k i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg (k i))).mpr fun j ↦ hi_max j (Finset.mem_univ j))⟩
  have hki_ge1 : (1 : ℝ) ≤ |(k i : ℝ)| := by
    have hi_ne : k i ≠ 0 := fun h0 ↦ by
      rw [h0, _root_.norm_zero] at hi; exact (norm_pos_iff.mpr hk).ne hi
    exact_mod_cast Int.one_le_abs hi_ne
  have hxi := mem_openEuclideanCube.mp hx i
  have hyi := mem_openEuclideanCube.mp hy i
  have hyx_lt : |y i - x i| < L - δ := by
    have htri : |y i - x i| ≤ |y i - c i| + |x i - c i| := by
      rw [show y i - x i = (y i - c i) - (x i - c i) by ring]; exact abs_sub _ _
    linarith
  have hcoord : δ / 2 * |(k i : ℝ)| ≤ |(y - x - L • intLatticePoint k) i| := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, intLatticePoint_apply, smul_eq_mul]
    have hrev : L * |(k i : ℝ)| - |y i - x i| ≤ |y i - x i - L * (k i : ℝ)| := by
      have h1 := abs_sub_abs_le_abs_sub (L * (k i : ℝ)) (y i - x i)
      rw [abs_mul, abs_of_pos (by linarith : 0 < L),
        show |L * (k i : ℝ) - (y i - x i)| = |y i - x i - L * (k i : ℝ)| from abs_sub_comm _ _]
        at h1
      exact h1
    have hgap : δ / 2 * |(k i : ℝ)| ≤ L * |(k i : ℝ)| - (L - δ) := by nlinarith
    linarith
  have hnorm_ki : |(k i : ℝ)| = ‖k‖ := by rw [← hi, Int.norm_eq_abs, ← Int.cast_abs]
  rw [← hnorm_ki]
  exact hcoord.trans (by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x - L • intLatticePoint k) i)

private theorem norm_offDiagonalKernel_intLatticePoint_le {d : ℕ} {m : ℝ}
    (a : TauCeti.Symbol d ℂ ℂ m) {N₀ : ℕ} {C₀ : ℝ}
    (hC₀ : ∀ x ∈ ({0} : Set (EuclideanSpace ℝ (Fin d))), ∀ y,
      ‖a.offDiagonalKernel x y‖ ≤ C₀ / ‖x - y‖ ^ (2 * N₀))
    (c : EuclideanSpace ℝ (Fin d)) {L δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < L)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openEuclideanCube c (L - δ))
    (hy : y ∈ openEuclideanCube c (L - δ)) {k : Fin d → ℤ} (hk : k ≠ 0) :
    ‖a.offDiagonalKernel 0 (y - x - L • intLatticePoint k) 1‖ ≤
      max C₀ 0 * (δ / 2) ^ (-(2 * (N₀ : ℝ))) * ‖k‖ ^ (-(2 * (N₀ : ℝ))) := by
  have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hdist_ge := norm_sub_sub_intLatticePoint_ge c hδ h2δ hx hy hk
  have hdist_pos : 0 < δ / 2 * ‖k‖ := mul_pos (half_pos hδ) hk_pos
  have h1 : ‖a.offDiagonalKernel 0 (y - x - L • intLatticePoint k) 1‖ ≤
      ‖a.offDiagonalKernel 0 (y - x - L • intLatticePoint k)‖ := by
    simpa using (a.offDiagonalKernel 0 (y - x - L • intLatticePoint k)).le_opNorm 1
  have h2 := hC₀ 0 rfl (y - x - L • intLatticePoint k)
  rw [zero_sub, _root_.norm_neg] at h2
  calc ‖a.offDiagonalKernel 0 (y - x - L • intLatticePoint k) 1‖
      ≤ max C₀ 0 / ‖y - x - L • intLatticePoint k‖ ^ (2 * N₀) :=
        (h1.trans h2).trans (div_le_div_of_nonneg_right (le_max_left C₀ 0) (by positivity))
    _ ≤ max C₀ 0 / (δ / 2 * ‖k‖) ^ (2 * N₀) :=
        div_le_div_of_nonneg_left (le_max_right C₀ 0) (pow_pos hdist_pos _)
          (pow_le_pow_left₀ hdist_pos.le hdist_ge _)
    _ = max C₀ 0 * (δ / 2) ^ (-(2 * (N₀ : ℝ))) * ‖k‖ ^ (-(2 * (N₀ : ℝ))) := by
        rw [div_eq_mul_inv, mul_pow, mul_inv, Real.rpow_neg (half_pos hδ).le,
          Real.rpow_neg hk_pos.le, show (2 * (N₀ : ℝ)) = ((2 * N₀ : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, Real.rpow_natCast]
        ring

private theorem exists_bound_iteratedFDeriv_quantizationKernel_zero {d : ℕ} {m_b : ℝ}
    (b_sym : TauCeti.Symbol d ℂ ℂ m_b) (r : ℕ) (hord : m_b + (r : ℝ) < -(d : ℝ)) :
    ContDiff ℝ r (fun z : EuclideanSpace ℝ (Fin d) ↦
      TauCeti.quantizationKernel b_sym.coefficient 0 z 1) ∧
    ∃ C_Φ : ℝ, 0 ≤ C_Φ ∧ ∀ i ≤ r, ∀ z : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ i (fun w ↦ TauCeti.quantizationKernel b_sym.coefficient 0 w 1) z‖ ≤
        C_Φ := by
  obtain ⟨Cb, hCb0, hCb⟩ := b_sym.exists_bound_coefficient {0} isCompact_singleton
  let ev1 : (ℂ →L[ℂ] ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.apply ℂ ℂ 1).restrictScalars ℝ
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun ζ ↦ b_sym.coefficient (0, (2 * Real.pi) • ζ) 1
  have hg_cont : Continuous g :=
    ev1.continuous.comp <| b_sym.contDiff_coefficient.continuous.comp
      (continuous_const.prodMk (continuous_id.const_smul (2 * Real.pi)))
  have hK_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦
      TauCeti.quantizationKernel b_sym.coefficient 0 z 1) = 𝓕 g := by
    ext z
    have hcomm := ev1.integral_comp_comm
      (TauCeti.integrable_quantizationKernel_integrand
        (b_sym.integrable_coefficient (by linarith) 0) z)
    change ev1 (TauCeti.quantizationKernel b_sym.coefficient 0 z) = 𝓕 g z
    rw [TauCeti.quantizationKernel_def, ← hcomm, Real.fourier_eq]
    exact integral_congr_ae (.of_forall fun ζ ↦ by simp [g, ev1, zero_sub, inner_neg_right])
  let maj : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ζ ↦
    Cb * (1 + ‖(2 * Real.pi) • ζ‖) ^ n * (1 + ‖(2 * Real.pi) • ζ‖ ^ 2) ^ (m_b / 2)
  have hmaj_int : ∀ n ≤ r, Integrable (maj n) volume := fun n hn ↦ by
    have hn' : (n : ℝ) ≤ r := by exact_mod_cast hn
    have h1 := TauCeti.integrable_one_add_mul_norm_pow_mul_rpow_neg_one_add_norm_sq
      (V := EuclideanSpace ℝ (Fin d)) volume zero_le_one n (r := -m_b)
      (by rw [finrank_euclideanSpace_fin]; linarith)
    simpa only [maj, one_mul, neg_neg, mul_assoc] using
      (h1.const_mul Cb).comp_smul Real.two_pi_pos.ne'
  have hpow_le : ∀ (n : ℕ) (ζ : EuclideanSpace ℝ (Fin d)),
      (2 * Real.pi * ‖innerSL (E := EuclideanSpace ℝ (Fin d)) ℝ‖) ^ n * ‖ζ‖ ^ n * ‖g ζ‖ ≤
        maj n ζ := fun n ζ ↦ by
    have hc_le : ‖g ζ‖ ≤ Cb * (1 + ‖(2 * Real.pi) • ζ‖ ^ 2) ^ (m_b / 2) :=
      ((b_sym.coefficient (0, (2 * Real.pi) • ζ)).le_opNorm 1 |>.trans_eq (by simp)).trans
        (hCb 0 rfl ((2 * Real.pi) • ζ))
    have hbase : (2 * Real.pi * ‖innerSL (E := EuclideanSpace ℝ (Fin d)) ℝ‖) * ‖ζ‖ ≤
        1 + ‖(2 * Real.pi) • ζ‖ := by
      have h1 : (2 * Real.pi * ‖innerSL (E := EuclideanSpace ℝ (Fin d)) ℝ‖) * ‖ζ‖ ≤
          2 * Real.pi * ‖ζ‖ := by
        have hin : ‖innerSL (E := EuclideanSpace ℝ (Fin d)) ℝ‖ ≤ 1 :=
          norm_innerSL_le ℝ (E := EuclideanSpace ℝ (Fin d))
        exact (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hin Real.two_pi_pos.le).trans_eq (mul_one _))
          (norm_nonneg ζ))
      rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le]
      linarith
    rw [← mul_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hbase n) hc_le
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp [maj]; ring)
  have hf_int : ∀ (n : ℕ), (n : ℕ∞) ≤ (r : ℕ∞) → Integrable (fun ζ ↦ ‖ζ‖ ^ n * ‖g ζ‖) :=
    fun n hn ↦ by
      have hn_nat : n ≤ r := by exact_mod_cast hn
      refine ((hmaj_int n hn_nat).const_mul ((2 * Real.pi)⁻¹ ^ n)).mono'
        ((continuous_norm.pow n).mul hg_cont.norm).aestronglyMeasurable (.of_forall fun ζ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hc_le : ‖g ζ‖ ≤ Cb * (1 + ‖(2 * Real.pi) • ζ‖ ^ 2) ^ (m_b / 2) :=
        ((b_sym.coefficient (0, (2 * Real.pi) • ζ)).le_opNorm 1 |>.trans_eq (by simp)).trans
          (hCb 0 rfl ((2 * Real.pi) • ζ))
      have h1 : ‖ζ‖ = (2 * Real.pi)⁻¹ * ‖(2 * Real.pi) • ζ‖ := by
        rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le,
          inv_mul_cancel_left₀ Real.two_pi_pos.ne']
      have h2 : ‖(2 * Real.pi) • ζ‖ ^ n ≤ (1 + ‖(2 * Real.pi) • ζ‖) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith) n
      rw [h1, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul h2 hc_le (norm_nonneg _) (by positivity)).trans_eq (by dsimp [maj]; ring))
        (by positivity)
  rw [hK_eq]
  refine ⟨Real.contDiff_fourier hf_int, ∑ i ∈ Finset.range (r + 1), ∫ ζ, maj i ζ,
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ζ ↦ by dsimp [maj]; positivity,
    fun i hi z ↦ ?_⟩
  rw [Real.iteratedFDeriv_fourier hf_int hg_cont.aestronglyMeasurable (mod_cast hi)]
  let L_in := innerSL (E := EuclideanSpace ℝ (Fin d)) ℝ
  have hmeas_pow : AEStronglyMeasurable
      (fun ζ ↦ VectorFourier.fourierPowSMulRight L_in g ζ i) volume :=
    (hg_cont.fourierPowSMulRight (L := L_in) i).aestronglyMeasurable
  have hint_pow : Integrable
      (fun ζ ↦ VectorFourier.fourierPowSMulRight L_in g ζ i) volume :=
    (hmaj_int i hi).mono' hmeas_pow (.of_forall fun ζ ↦
      (VectorFourier.norm_fourierPowSMulRight_le L_in g ζ i).trans (hpow_le i ζ))
  have hstep1 : ‖𝓕 (fun ζ ↦ VectorFourier.fourierPowSMulRight L_in g ζ i) z‖ ≤ ∫ ζ, maj i ζ :=
    (Real.norm_fourier_le_integral_norm _ z).trans <|
      integral_mono hint_pow.norm (hmaj_int i hi) fun ζ ↦
        (VectorFourier.norm_fourierPowSMulRight_le L_in g ζ i).trans (hpow_le i ζ)
  exact hstep1.trans (Finset.single_le_sum (f := fun j ↦ ∫ ζ, maj j ζ)
    (fun j _ ↦ integral_nonneg fun ζ ↦ by dsimp [maj]; positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

private theorem contDiff_cutoff_tsum_offDiagonalKernel {d : ℕ} (hd : 1 ≤ d) {m : ℝ}
    (a : TauCeti.Symbol d ℂ ℂ m)
    (c : EuclideanSpace ℝ (Fin d)) {L δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < L)
    {ψ₁ ψ₂' : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ₁_cd : ContDiff ℝ ∞ ψ₁) (hψ₁_cpt : HasCompactSupport ψ₁)
    (hψ₁_supp : tsupport ψ₁ ⊆ openEuclideanCube c (L - δ))
    (hψ₂'_cd : ContDiff ℝ ∞ ψ₂') (hψ₂'_cpt : HasCompactSupport ψ₂')
    (hψ₂'_supp : tsupport ψ₂' ⊆ openEuclideanCube c (L - δ)) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (ψ₁ p.1 : ℂ) * (ψ₂' p.2 : ℂ) *
        ∑' k : {k : Fin d → ℤ // k ≠ 0},
          a.offDiagonalKernel 0 (p.2 - p.1 - L • intLatticePoint k.1) 1) ∧
    (∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ψ₁ p.1 ≠ 0 → ψ₂' p.2 ≠ 0 →
      Summable (fun k : {k : Fin d → ℤ // k ≠ 0} ↦
        a.offDiagonalKernel 0 (p.2 - p.1 - L • intLatticePoint k.1) 1)) := by
  let U := openEuclideanCube c (L - δ) ×ˢ openEuclideanCube c (L - δ)
  let χ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ :=
    fun p ↦ (ψ₁ p.1 : ℂ) * (ψ₂' p.2 : ℂ)
  have hχ_cd : ContDiff ℝ ∞ χ :=
    ((Complex.ofRealCLM.contDiff.comp hψ₁_cd).comp contDiff_fst).mul
      ((Complex.ofRealCLM.contDiff.comp hψ₂'_cd).comp contDiff_snd)
  have hχ_cpt : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (hψ₁_cpt.prod hψ₂'_cpt) fun ⟨_, _⟩ hne ↦
      ⟨subset_tsupport ψ₁ (fun h ↦ hne (by simp [χ, h])),
        subset_tsupport ψ₂' (fun h ↦ hne (by simp [χ, h]))⟩
  have hχ_tsupp : tsupport χ ⊆ U :=
    (closure_minimal (fun ⟨_, _⟩ hne ↦ ⟨subset_tsupport ψ₁ (fun h ↦ hne (by simp [χ, h])),
        subset_tsupport ψ₂' (fun h ↦ hne (by simp [χ, h]))⟩)
      ((isClosed_tsupport ψ₁).prod (isClosed_tsupport ψ₂'))).trans
      (Set.prod_mono hψ₁_supp hψ₂'_supp)
  have hsum_U : ∀ p ∈ U, Summable (fun k : {k : Fin d → ℤ // k ≠ 0} ↦
      a.offDiagonalKernel 0 (p.2 - p.1 - L • intLatticePoint k.1) 1) := fun p hp ↦ by
    let N₀ : ℕ := d + ⌈|m|⌉₊ + 1
    have hN₀_ord : m - 2 * (N₀ : ℝ) < -(d : ℝ) := by
      have hm_le : m ≤ (⌈|m|⌉₊ : ℝ) := (le_abs_self m).trans (Nat.le_ceil |m|)
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      dsimp [N₀]; push_cast; linarith
    obtain ⟨C₀, hC₀⟩ := a.exists_norm_offDiagonalKernel_le (K := {0}) isCompact_singleton hN₀_ord
    have h2N₀_gt : -(2 * (N₀ : ℝ)) < -(Fintype.card (Fin d) : ℝ) := by
      simp only [Fintype.card_fin]; dsimp [N₀]; push_cast; linarith
    exact Summable.of_norm_bounded
      (((TauCeti.summable_pi_int_norm_rpow (-(2 * (N₀ : ℝ))) h2N₀_gt).subtype _).mul_left
        (max C₀ 0 * (δ / 2) ^ (-(2 * (N₀ : ℝ)))))
      fun k ↦ norm_offDiagonalKernel_intLatticePoint_le a hC₀ c hδ h2δ hp.1 hp.2 k.2
  refine ⟨?_, fun p hx hy ↦ hsum_U p ⟨hψ₁_supp (subset_tsupport ψ₁ hx),
    hψ₂'_supp (subset_tsupport ψ₂' hy)⟩⟩
  refine contDiff_iff_forall_nat_le.mpr fun r _ ↦ ?_
  let N : ℕ := d + r + ⌈|m|⌉₊ + 1
  have hN_ord : m - 2 * (N : ℝ) + (r : ℝ) < -(d : ℝ) := by
    have hm_le : m ≤ (⌈|m|⌉₊ : ℝ) := (le_abs_self m).trans (Nat.le_ceil |m|)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp [N]; push_cast; linarith
  have hN_ord0 : m - 2 * (N : ℝ) < -(d : ℝ) := by linarith
  set b_sym := TauCeti.Symbol.frequencyLaplacianPow N a
  obtain ⟨hΦ_cd, C_Φ, hC_Φ_nn, hC_Φ⟩ :=
    exists_bound_iteratedFDeriv_quantizationKernel_zero b_sym r hN_ord
  let m_inv : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun z ↦ (((-1 : ℝ) ^ N / ‖z‖ ^ (2 * N) : ℝ) : ℂ)
  have hm_cd : ContDiffOn ℝ r m_inv {(0 : EuclideanSpace ℝ (Fin d))}ᶜ := by
    have hd_pow : ContDiff ℝ r (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (2 * N)) := by
      simp_rw [pow_mul]; exact (contDiff_norm_sq ℝ).pow N
    exact Complex.ofRealCLM.contDiff.of_le (mod_cast le_top) |>.comp_contDiffOn <|
      contDiffOn_const.div hd_pow.contDiffOn fun z hz ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
  have hm_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ (0 : EuclideanSpace ℝ (Fin d)),
      m_inv (t • z) = t ^ (-(2 * N : ℤ)) • m_inv z := fun t ht z hz ↦ by
    rw [show (-(2 * N : ℤ)) = -((2 * N : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    simp only [m_inv, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
      Complex.real_smul, ← Complex.ofReal_mul]
    congr 1; field_simp [ht.ne', norm_ne_zero_iff.mpr hz]
  obtain ⟨A_inv, hA_inv⟩ := TauCeti.exists_norm_iteratedFDeriv_le_mul_zpow_of_smul_eq hm_cd hm_hom
  obtain ⟨C_χ, hC_χ_nn, hC_χ⟩ :=
    hχ_cpt.exists_bound_iteratedFDeriv_of_contDiff (n := r) (hχ_cd.of_le (mod_cast le_top))
  let diffL : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.snd ℝ _ _ - ContinuousLinearMap.fst ℝ _ _
  have hnorm_diffL : ‖diffL‖ ≤ 2 := (norm_sub_le _ _).trans (by
    linarith [ContinuousLinearMap.norm_snd_le ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)),
      ContinuousLinearMap.norm_fst_le ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))])
  let term : {k : Fin d → ℤ // k ≠ 0} →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ :=
    fun k p ↦ χ p * a.offDiagonalKernel 0 (p.2 - p.1 - L • intLatticePoint k.1) 1
  have htsum_eq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (ψ₁ p.1 : ℂ) * (ψ₂' p.2 : ℂ) * ∑' k : {k : Fin d → ℤ // k ≠ 0},
        a.offDiagonalKernel 0 (p.2 - p.1 - L • intLatticePoint k.1) 1) =
      fun p ↦ ∑' k : {k : Fin d → ℤ // k ≠ 0}, term k p := by
    ext p
    by_cases h1 : ψ₁ p.1 = 0
    · simp [term, χ, h1]
    · by_cases h2 : ψ₂' p.2 = 0
      · simp [term, χ, h2]
      · have hpU : p ∈ U := ⟨hψ₁_supp (subset_tsupport ψ₁ h1), hψ₂'_supp (subset_tsupport ψ₂' h2)⟩
        simpa [term, χ] using ((hsum_U p hpU).hasSum.mul_left (χ p)).tsum_eq.symm
  rw [htsum_eq]
  have hterm_cd : ∀ k : {k : Fin d → ℤ // k ≠ 0}, ContDiff ℝ r (term k) := fun k ↦ by
    have hshift_cd : ContDiff ℝ r (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        diffL p - L • intLatticePoint k.1) :=
      (diffL.contDiff.of_le (mod_cast le_top)).sub contDiff_const
    have hg_on : ContDiffOn ℝ r (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        m_inv (diffL p - L • intLatticePoint k.1) *
          TauCeti.quantizationKernel b_sym.coefficient 0
            (diffL p - L • intLatticePoint k.1) 1) U := by
      refine (hm_cd.comp hshift_cd.contDiffOn fun p hp ↦ ?_).mul
        (hΦ_cd.comp hshift_cd).contDiffOn
      have hge := norm_sub_sub_intLatticePoint_ge c hδ h2δ hp.1 hp.2 k.2
      exact norm_ne_zero_iff.mp ((mul_pos (half_pos hδ) (norm_pos_iff.mpr k.2)).trans_le hge).ne'
    have hmul_smul : ContDiff ℝ r (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        χ p * (m_inv (diffL p - L • intLatticePoint k.1) *
          TauCeti.quantizationKernel b_sym.coefficient 0
            (diffL p - L • intLatticePoint k.1) 1)) :=
      (ContinuousLinearMap.mul ℝ ℂ).flip.contDiff_of_tsupport_subset_right hg_on
        (hχ_cd.of_le (mod_cast le_top)).contDiffOn
        ((isOpen_openEuclideanCube c _).prod (isOpen_openEuclideanCube c _)) hχ_tsupp
    have hterm_eq : term k = fun p ↦ χ p * (m_inv (diffL p - L • intLatticePoint k.1) *
        TauCeti.quantizationKernel b_sym.coefficient 0 (diffL p - L • intLatticePoint k.1) 1) := by
      ext p; dsimp only [term, smul_eq_mul]
      by_cases hχ0 : χ p = 0
      · simp [hχ0]
      · have hpU : p ∈ U := hχ_tsupp (subset_tsupport χ hχ0)
        have hge := norm_sub_sub_intLatticePoint_ge c hδ h2δ hpU.1 hpU.2 k.2
        have hpos : 0 < δ / 2 * ‖k.1‖ := mul_pos (half_pos hδ) (norm_pos_iff.mpr k.2)
        have hne : (0 : EuclideanSpace ℝ (Fin d)) ≠ p.2 - p.1 - L • intLatticePoint k.1 :=
          fun h0 ↦ (hpos.trans_le (h0 ▸ hge)).ne' (by simp)
        rw [a.offDiagonalKernel_eq hN_ord0 hne, zero_sub, _root_.norm_neg]
        simp [m_inv, diffL, b_sym, Complex.real_smul]
    rwa [hterm_eq]
  let C_prod : ℝ := (2 : ℝ) ^ r * C_χ *
    ((4 : ℝ) ^ r * (A_inv : ℝ) * C_Φ * (1 + (δ / 2)⁻¹) ^ r) * (δ / 2) ^ (-(2 * (N : ℝ)))
  let v_bound : ℕ → {k : Fin d → ℤ // k ≠ 0} → ℝ :=
    fun _ k ↦ C_prod * ‖k.1‖ ^ (-(2 * (N : ℝ)))
  have hv_sum : ∀ s : ℕ, (s : ℕ∞) ≤ (r : ℕ∞) → Summable (v_bound s) := fun _ _ ↦ by
    have hgt : -(2 * (N : ℝ)) < -(Fintype.card (Fin d) : ℝ) := by
      simp only [Fintype.card_fin]; dsimp [N]; push_cast; linarith
    exact ((TauCeti.summable_pi_int_norm_rpow (-(2 * (N : ℝ))) hgt).subtype _).mul_left C_prod
  refine contDiff_tsum hterm_cd hv_sum fun s k p hs ↦ ?_
  have hs_nat : s ≤ r := by exact_mod_cast hs
  have hk_ge1 : (1 : ℝ) ≤ ‖k.1‖ := by
    obtain ⟨i, hi⟩ : ∃ i, k.1 i ≠ 0 := Function.ne_iff.mp k.2
    exact (by rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ ‖k.1 i‖).trans
      (norm_le_pi_norm k.1 i)
  have hk_pos : 0 < ‖k.1‖ := zero_lt_one.trans_le hk_ge1
  by_cases hp_supp : p ∈ tsupport χ
  · have hpU : p ∈ U := hχ_tsupp hp_supp
    set z₀ : EuclideanSpace ℝ (Fin d) := diffL p - L • intLatticePoint k.1
    have hz₀_ge : δ / 2 * ‖k.1‖ ≤ ‖z₀‖ :=
      norm_sub_sub_intLatticePoint_ge c hδ h2δ hpU.1 hpU.2 k.2
    have hz₀_pos : 0 < ‖z₀‖ := (mul_pos (half_pos hδ) hk_pos).trans_le hz₀_ge
    have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp hz₀_pos.ne'
    have hloc_eq : term k =ᶠ[𝓝 p] fun q ↦
        χ q * (m_inv (diffL q - L • intLatticePoint k.1) *
          TauCeti.quantizationKernel b_sym.coefficient 0
            (diffL q - L • intLatticePoint k.1) 1) := by
      filter_upwards [((isOpen_openEuclideanCube c _).prod
        (isOpen_openEuclideanCube c _)).mem_nhds hpU] with q hq
      have hge := norm_sub_sub_intLatticePoint_ge c hδ h2δ hq.1 hq.2 k.2
      have hne : (0 : EuclideanSpace ℝ (Fin d)) ≠ q.2 - q.1 - L • intLatticePoint k.1 :=
        fun h0 ↦ ((mul_pos (half_pos hδ) hk_pos).trans_le (h0 ▸ hge)).ne' (by simp)
      dsimp only [term]
      rw [a.offDiagonalKernel_eq hN_ord0 hne, zero_sub, _root_.norm_neg]
      simp [m_inv, diffL, b_sym, Complex.real_smul]
    rw [hloc_eq.iteratedFDeriv ℝ s |>.eq_of_nhds]
    let Ψ : EuclideanSpace ℝ (Fin d) → ℂ :=
      fun z ↦ m_inv z * TauCeti.quantizationKernel b_sym.coefficient 0 z 1
    have hΨ_cd_at : ∀ z ≠ 0, ContDiffAt ℝ r Ψ z := fun z hz ↦
      (hm_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hz)).mul hΦ_cd.contDiffAt
    have hΨ_deriv_z₀ : ∀ j ≤ s,
        ‖iteratedFDeriv ℝ j Ψ z₀‖ ≤
          (2 : ℝ) ^ j * (A_inv : ℝ) * C_Φ * (1 + (δ / 2)⁻¹) ^ r *
            (δ / 2) ^ (-(2 * (N : ℝ))) * ‖k.1‖ ^ (-(2 * (N : ℝ))) := fun j hj ↦ by
      have hj_r : j ≤ r := hj.trans hs_nat
      have hm_at := hm_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hz₀_ne)
      have hleib : ‖iteratedFDeriv ℝ j Ψ z₀‖ ≤
          ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) *
            ‖iteratedFDeriv ℝ l m_inv z₀‖ *
            ‖iteratedFDeriv ℝ (j - l)
              (fun w ↦ TauCeti.quantizationKernel b_sym.coefficient 0 w 1) z₀‖ := by
        obtain ⟨W, hW_mem, hW_cd⟩ := hm_at.contDiffOn (m := r) le_rfl (by simp)
        obtain ⟨V, hVW, hV_open, hz₀V⟩ := _root_.mem_nhds_iff.mp hW_mem
        rw [← iteratedFDerivWithin_of_isOpen j hV_open hz₀V]
        refine (norm_iteratedFDerivWithin_mul_le (hW_cd.mono hVW) hΦ_cd.contDiffOn
          hV_open.uniqueDiffOn hz₀V (mod_cast hj_r)).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [iteratedFDerivWithin_of_isOpen l hV_open hz₀V,
          iteratedFDerivWithin_of_isOpen (j - l) hV_open hz₀V]
      refine hleib.trans ?_
      have hterm_l : ∀ l ∈ Finset.range (j + 1),
          (j.choose l : ℝ) * ‖iteratedFDeriv ℝ l m_inv z₀‖ *
            ‖iteratedFDeriv ℝ (j - l)
              (fun w ↦ TauCeti.quantizationKernel b_sym.coefficient 0 w 1) z₀‖ ≤
          (j.choose l : ℝ) * ((A_inv : ℝ) * C_Φ * (1 + (δ / 2)⁻¹) ^ r *
            (δ / 2) ^ (-(2 * (N : ℝ))) * ‖k.1‖ ^ (-(2 * (N : ℝ)))) := fun l hl ↦ by
        have hl_r : l ≤ r := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hj_r
        have h1 := hA_inv l hl_r z₀ hz₀_ne
        have h2 := hC_Φ (j - l) ((Nat.sub_le j l).trans hj_r) z₀
        have hzpow_le : ‖z₀‖ ^ (-(2 * N : ℤ) - (l : ℤ)) ≤
            (1 + (δ / 2)⁻¹) ^ r * (δ / 2) ^ (-(2 * (N : ℝ))) * ‖k.1‖ ^ (-(2 * (N : ℝ))) := by
          have hz_inv : ‖z₀‖⁻¹ ≤ (δ / 2)⁻¹ * ‖k.1‖⁻¹ := by
            rw [← mul_inv]; exact inv_anti₀ (mul_pos (half_pos hδ) hk_pos) hz₀_ge
          have hz_inv_pow : ‖z₀‖⁻¹ ^ l ≤ (1 + (δ / 2)⁻¹) ^ r := by
            have hz_inv_le : ‖z₀‖⁻¹ ≤ 1 + (δ / 2)⁻¹ :=
              (hz_inv.trans ((mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hk_ge1)
                (by positivity)).trans_eq (mul_one _))).trans (by linarith)
            exact (pow_le_pow_left₀ (by positivity) hz_inv_le l).trans
              (pow_le_pow_right₀ (by linarith [inv_nonneg.mpr (half_pos hδ).le]) hl_r)
          have hz_2N : ‖z₀‖⁻¹ ^ (2 * N) ≤
              (δ / 2) ^ (-(2 * (N : ℝ))) * ‖k.1‖ ^ (-(2 * (N : ℝ))) :=
            (pow_le_pow_left₀ (by positivity) hz_inv (2 * N)).trans_eq <| by
              rw [mul_pow, inv_pow, inv_pow, Real.rpow_neg (half_pos hδ).le,
                Real.rpow_neg hk_pos.le,
                show (2 * (N : ℝ)) = ((2 * N : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_natCast, Real.rpow_natCast]
          rw [show (-(2 * N : ℤ) - (l : ℤ)) = -((l + 2 * N : ℕ) : ℤ) by push_cast; ring,
            zpow_neg, zpow_natCast, ← inv_pow, pow_add]
          exact (mul_le_mul hz_inv_pow hz_2N (by positivity) (by positivity)).trans_eq (by ring)
        calc (j.choose l : ℝ) * ‖iteratedFDeriv ℝ l m_inv z₀‖ *
              ‖iteratedFDeriv ℝ (j - l)
                (fun w ↦ TauCeti.quantizationKernel b_sym.coefficient 0 w 1) z₀‖
            ≤ (j.choose l : ℝ) * ((A_inv : ℝ) * ‖z₀‖ ^ (-(2 * N : ℤ) - (l : ℤ))) * C_Φ :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                (norm_nonneg _) (by positivity)
          _ = (j.choose l : ℝ) * (A_inv : ℝ) * C_Φ * ‖z₀‖ ^ (-(2 * N : ℤ) - (l : ℤ)) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left hzpow_le
                (by positivity : 0 ≤ (j.choose l : ℝ) * (A_inv : ℝ) * C_Φ)).trans_eq (by ring)
      calc ∑ l ∈ Finset.range (j + 1), _
          ≤ ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) *
              ((A_inv : ℝ) * C_Φ * (1 + (δ / 2)⁻¹) ^ r *
                (δ / 2) ^ (-(2 * (N : ℝ))) * ‖k.1‖ ^ (-(2 * (N : ℝ)))) := Finset.sum_le_sum hterm_l
        _ = _ := by rw [← Finset.sum_mul]; push_cast [← Nat.cast_sum, Nat.sum_range_choose]; ring
    have hΨ_comp : ∀ j ≤ s,
        ‖iteratedFDeriv ℝ j (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Ψ (diffL q - L • intLatticePoint k.1)) p‖ ≤
          (4 : ℝ) ^ r * (A_inv : ℝ) * C_Φ * (1 + (δ / 2)⁻¹) ^ r *
            (δ / 2) ^ (-(2 * (N : ℝ))) * ‖k.1‖ ^ (-(2 * (N : ℝ))) := fun j hj ↦ by
      have hshift_eq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Ψ (diffL q - L • intLatticePoint k.1)) =
          (fun w ↦ Ψ (w - L • intLatticePoint k.1)) ∘ diffL := rfl
      have h_at_shift : ContDiffAt ℝ r (fun w ↦ Ψ (w - L • intLatticePoint k.1)) (diffL p) :=
        (hΨ_cd_at z₀ hz₀_ne).comp (diffL p) (contDiffAt_id.sub contDiffAt_const)
      obtain ⟨W, hW_mem, hW_cd⟩ := h_at_shift.contDiffOn (m := r) le_rfl (by simp)
      obtain ⟨V, hVW, hV_open, hdpV⟩ := _root_.mem_nhds_iff.mp hW_mem
      have hp_pre : p ∈ diffL ⁻¹' V := hdpV
      have hopen_pre : IsOpen (diffL ⁻¹' V) := hV_open.preimage diffL.continuous
      have hcomp_deriv : iteratedFDeriv ℝ j
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            Ψ (diffL q - L • intLatticePoint k.1)) p =
          (iteratedFDeriv ℝ j (fun w ↦ Ψ (w - L • intLatticePoint k.1))
            (diffL p)).compContinuousLinearMap fun _ ↦ diffL := by
        rw [← iteratedFDerivWithin_of_isOpen j hopen_pre hp_pre, hshift_eq,
          diffL.iteratedFDerivWithin_comp_right (hW_cd.mono hVW) hV_open.uniqueDiffOn
            hopen_pre.uniqueDiffOn hp_pre (mod_cast (hj.trans hs_nat)),
          iteratedFDerivWithin_of_isOpen j hV_open hdpV]
      rw [hcomp_deriv]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        iteratedFDeriv_comp_sub j (L • intLatticePoint k.1) (diffL p)]
      have hpow2 : ‖diffL‖ ^ j ≤ (2 : ℝ) ^ j := pow_le_pow_left₀ (norm_nonneg _) hnorm_diffL j
      have h4 : (2 : ℝ) ^ j * (2 : ℝ) ^ j ≤ (4 : ℝ) ^ r := by
        calc (2 : ℝ) ^ j * (2 : ℝ) ^ j = (4 : ℝ) ^ j := by rw [← mul_pow]; norm_num
          _ ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (hj.trans hs_nat)
      calc ‖iteratedFDeriv ℝ j Ψ z₀‖ * ‖diffL‖ ^ j
          ≤ ((2 : ℝ) ^ j * (A_inv : ℝ) * C_Φ * (1 + (δ / 2)⁻¹) ^ r *
              (δ / 2) ^ (-(2 * (N : ℝ))) * ‖k.1‖ ^ (-(2 * (N : ℝ)))) * (2 : ℝ) ^ j :=
            mul_le_mul (hΨ_deriv_z₀ j hj) hpow2 (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ j * (2 : ℝ) ^ j) * ((A_inv : ℝ) * C_Φ * (1 + (δ / 2)⁻¹) ^ r *
              (δ / 2) ^ (-(2 * (N : ℝ))) * ‖k.1‖ ^ (-(2 * (N : ℝ)))) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq (by ring)
    obtain ⟨W, hW_mem, hW_cd⟩ :=
      ((hΨ_cd_at z₀ hz₀_ne).comp p
        ((diffL.contDiff.contDiffAt).sub contDiffAt_const)).contDiffOn (m := r) le_rfl (by simp)
    obtain ⟨V, hVW, hV_open, hpV⟩ := _root_.mem_nhds_iff.mp hW_mem
    rw [← iteratedFDerivWithin_of_isOpen s hV_open hpV]
    refine (norm_iteratedFDerivWithin_mul_le
      (hχ_cd.of_le (mod_cast le_top)).contDiffOn
      (hW_cd.mono hVW) hV_open.uniqueDiffOn hpV (mod_cast hs_nat)).trans ?_
    let B_Ψ : ℝ := (4 : ℝ) ^ r * (A_inv : ℝ) * C_Φ * (1 + (δ / 2)⁻¹) ^ r *
      (δ / 2) ^ (-(2 * (N : ℝ))) * ‖k.1‖ ^ (-(2 * (N : ℝ)))
    have hB_Ψ_nn : 0 ≤ B_Ψ := by dsimp [B_Ψ]; positivity
    have hv_eq : v_bound s k = (2 : ℝ) ^ r * C_χ * B_Ψ := by dsimp [v_bound, C_prod, B_Ψ]; ring
    calc ∑ i ∈ Finset.range (s + 1), (s.choose i : ℝ) *
            ‖iteratedFDerivWithin ℝ i χ V p‖ *
            ‖iteratedFDerivWithin ℝ (s - i)
              (fun q ↦ Ψ (diffL q - L • intLatticePoint k.1)) V p‖
        ≤ ∑ i ∈ Finset.range (s + 1), (s.choose i : ℝ) * C_χ * B_Ψ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_s : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [iteratedFDerivWithin_of_isOpen i hV_open hpV,
            iteratedFDerivWithin_of_isOpen (s - i) hV_open hpV]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hC_χ i (hi_s.trans hs_nat) p)
            (Nat.cast_nonneg _)) (hΨ_comp (s - i) (Nat.sub_le s i)) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) hC_χ_nn)
      _ = (2 : ℝ) ^ s * C_χ * B_Ψ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          push_cast [← Nat.cast_sum, Nat.sum_range_choose]; ring
      _ ≤ v_bound s k := by
          rw [hv_eq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hs_nat) hC_χ_nn) hB_Ψ_nn
  · have hzero_ev : term k =ᶠ[𝓝 p] fun _ ↦ 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hp_supp] with q hq
      simp [term, image_eq_zero_of_notMem_tsupport hq]
    rw [hzero_ev.iteratedFDeriv ℝ s |>.eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply,
      _root_.norm_zero]
    dsimp [v_bound, C_prod]; positivity

end LatticeSummedKernel

section PoissonComparison

private theorem cubeFourierBasis_repr_schwartz {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) {w : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hw_supp : Function.support (w : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ openEuclideanCube c L)
    (k : Fin d → ℤ) :
    (cubeFourierBasis c hL).repr
        (restrictComapCLM (E := ℂ) ℂ volume 2 (measurableSet_openEuclideanCube c L)
          (w.toLp 2 volume)) k =
      ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ⟪c, L⁻¹ • intLatticePoint k⟫) *
        𝓕 (w : EuclideanSpace ℝ (Fin d) → ℂ) (L⁻¹ • intLatticePoint k) := by
  let hQ := measurableSet_openEuclideanCube c L
  let μQ := volume.comap ((↑) : openEuclideanCube c L → EuclideanSpace ℝ (Fin d))
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  have hcongr_sub : ∫ x : openEuclideanCube c L,
      ⟪cubeFourierBasis c hL k x,
        restrictComapCLM (E := ℂ) ℂ volume 2 hQ (w.toLp 2 volume) x⟫_ℂ ∂μQ =
      ∫ x : openEuclideanCube c L,
        starRingEnd ℂ (cubeFourierFun c L k x.1) * w x.1 ∂μQ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_cubeFourierBasis c hL k,
      coeFn_restrictComapCLM (𝕜 := ℂ) hQ (w.toLp 2 volume),
      (ae_restrict_iff_subtype hQ).mp (ae_restrict_of_ae (w.coeFn_toLp 2 volume))] with x h1 h2 h3
    rw [h1, h2, Function.comp_apply, h3, RCLike.inner_apply, mul_comm]
  rw [hcongr_sub]
  have hmap_sub : ∫ x : openEuclideanCube c L,
      starRingEnd ℂ (cubeFourierFun c L k x.1) * w x.1 ∂μQ =
      ∫ y in openEuclideanCube c L, starRingEnd ℂ (cubeFourierFun c L k y) * w y := by
    have := (MeasurableEmbedding.subtype_coe hQ).integral_map (μ := μQ)
      (fun y : EuclideanSpace ℝ (Fin d) ↦ starRingEnd ℂ (cubeFourierFun c L k y) * w y)
    rw [map_comap_subtype_coe hQ] at this
    exact this.symm
  rw [hmap_sub, ← integral_indicator hQ]
  have hind_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      (openEuclideanCube c L).indicator
        (fun z ↦ starRingEnd ℂ (cubeFourierFun c L k z) * w z) y =
      ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ⟪c, L⁻¹ • intLatticePoint k⟫) *
        (𝐞 (-⟪y, L⁻¹ • intLatticePoint k⟫) • w y) := fun y ↦ by
    by_cases hyQ : y ∈ openEuclideanCube c L
    · rw [Set.indicator_of_mem hyQ, cubeFourierFun_def, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj, Circle.smul_def, Real.fourierChar_apply]
      have hconj_arg : starRingEnd ℂ
          (2 * Real.pi * Complex.I / L * ∑ j : Fin d, (k j : ℂ) * ((y j - c j : ℝ) : ℂ)) =
          ((2 * Real.pi * ⟪c, L⁻¹ • intLatticePoint k⟫ : ℝ) : ℂ) * Complex.I +
            ((2 * Real.pi * (-⟪y, L⁻¹ • intLatticePoint k⟫) : ℝ) : ℂ) * Complex.I := by
        have hsum_yc : (∑ j : Fin d, (k j : ℝ) * (y j - c j)) =
            L * ⟪y, L⁻¹ • intLatticePoint k⟫ - L * ⟪c, L⁻¹ • intLatticePoint k⟫ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct, PiLp.smul_apply, intLatticePoint_apply, smul_eq_mul,
            star_trivial, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hL.ne']
        have hcast : (2 * Real.pi * Complex.I / L *
            ∑ j : Fin d, (k j : ℂ) * ((y j - c j : ℝ) : ℂ)) =
            ((2 * Real.pi / L * ∑ j : Fin d, (k j : ℝ) * (y j - c j) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hcast, map_mul, Complex.conj_ofReal, Complex.conj_I, hsum_yc]
        push_cast; field_simp [hL.ne']; ring
      rw [hconj_arg, Complex.exp_add, show Complex.exp (((2 * Real.pi *
          ⟪c, L⁻¹ • intLatticePoint k⟫ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * Real.pi * Complex.I * ⟪c, L⁻¹ • intLatticePoint k⟫) by
          congr 1; push_cast; ring, smul_eq_mul]
      ring
    · simp [hyQ, Function.notMem_support.mp (fun h ↦ hyQ (hw_supp h))]
  simp_rw [hind_eq]
  rw [integral_const_mul, Real.fourier_eq]

private theorem hasSum_periodic_cubeFourierLp {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    (hL : 0 < L) (σ_b : lp (fun _ : Fin d → ℤ ↦ ℂ) ∞)
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let hQ := measurableSet_openEuclideanCube c L
    let R_in := restrictComapCLM (E := ℂ) ℂ volume 2 hQ
    let E_in := (extendByZeroComapₗᵢ (E := ℂ) ℂ volume (p := 2) hQ).toContinuousLinearMap
    HasSum (fun k : Fin d → ℤ ↦
      (σ_b k * (cubeFourierBasis c hL).repr (R_in v) k) • cubeFourierLp c hL k)
      ((E_in ∘L periodicFourierMultiplierCLM c hL σ_b ∘L R_in) v) := by
  intro hQ R_in E_in
  have h1 := ((cubeFourierBasis c hL).hasSum_repr (R_in v)).mapL
    (E_in ∘L periodicFourierMultiplierCLM c hL σ_b)
  refine h1.congr_fun fun k ↦ ?_
  simp only [comp_apply, map_smul, periodicFourierMultiplierCLM_cubeFourierBasis, smul_smul,
    E_in, LinearIsometry.coe_toContinuousLinearMap, ← cubeFourierLp_def]
  rw [mul_comm]

private theorem hasSum_cubeFourierLp_toLp_indicator_tsum {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {L : ℝ} (hL : 0 < L) {coeff_k : (Fin d → ℤ) → ℂ}
    (hsum_coeff : Summable (fun m : Fin d → ℤ ↦ ‖coeff_k m‖)) :
    ∃ (hg_L2 : MemLp ((openEuclideanCube c L).indicator
        fun x ↦ ∑' m : Fin d → ℤ, coeff_k m * cubeFourierFun c L m x) 2 volume),
      HasSum (fun m : Fin d → ℤ ↦ coeff_k m • cubeFourierLp c hL m)
        (hg_L2.toLp ((openEuclideanCube c L).indicator
          fun x ↦ ∑' m : Fin d → ℤ, coeff_k m * cubeFourierFun c L m x)) := by
  let hQ := measurableSet_openEuclideanCube c L
  have hcf_norm : ∀ (m : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)),
      ‖cubeFourierFun c L m x‖ = L ^ (-(d : ℝ) / 2) := fun m x ↦ by
    rw [cubeFourierFun_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      show 2 * Real.pi * Complex.I / L * ∑ j : Fin d, (m j : ℂ) * ((x j - c j : ℝ) : ℂ) =
        ((2 * Real.pi / L * ∑ j : Fin d, (m j : ℝ) * (x j - c j) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hM_sum : ∀ x, Summable (fun m : Fin d → ℤ ↦ ‖coeff_k m * cubeFourierFun c L m x‖) :=
    fun x ↦ (hsum_coeff.mul_right (L ^ (-(d : ℝ) / 2))).congr fun m ↦ by
      simp only [norm_mul, hcf_norm]
  let g_pt : EuclideanSpace ℝ (Fin d) → ℂ :=
    (openEuclideanCube c L).indicator fun x ↦ ∑' m : Fin d → ℤ, coeff_k m * cubeFourierFun c L m x
  have hg_meas : AEStronglyMeasurable g_pt volume :=
    (continuous_tsum (fun m ↦ by simp_rw [cubeFourierFun_def]; fun_prop)
      (hsum_coeff.mul_right (L ^ (-(d : ℝ) / 2)))
      fun m x ↦ by simp only [norm_mul, hcf_norm]; exact le_rfl).aestronglyMeasurable.indicator hQ
  let B_sum : ℝ := (∑' m : Fin d → ℤ, ‖coeff_k m‖) * L ^ (-(d : ℝ) / 2)
  have hQ_fin : volume (openEuclideanCube c L) ≠ ⊤ := (volume_openEuclideanCube_lt_top c L).ne
  have hg_L2 : MemLp g_pt 2 volume := by
    refine (memLp_indicator_const 2 hQ.nullMeasurableSet B_sum (Or.inr hQ_fin)).mono' hg_meas
      (.of_forall fun x ↦ ?_)
    by_cases hxQ : x ∈ openEuclideanCube c L
    · simp only [g_pt, Set.indicator_of_mem hxQ]
      exact (norm_tsum_le_tsum_norm (hM_sum x)).trans
        (((hM_sum x).tsum_le_tsum (fun m ↦ by simp only [norm_mul, hcf_norm]; exact le_rfl)
          (hsum_coeff.mul_right _)).trans_eq tsum_mul_right)
    · simp [g_pt, hxQ]
  refine ⟨hg_L2, ?_⟩
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have htail0 : Tendsto (fun F : Finset (Fin d → ℤ) ↦
      (∑' m : {m : Fin d → ℤ // m ∉ F}, ‖coeff_k m.1‖) *
        L ^ (-(d : ℝ) / 2) * L ^ ((d : ℝ) / 2)) atTop (𝓝 0) := by
    simpa [zero_mul] using
      ((tendsto_tsum_compl_atTop_zero fun m ↦ ‖coeff_k m‖).mul_const _).mul_const _
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun F ↦ ?_) htail0
  set C_F : ℝ := (∑' m : {m : Fin d → ℤ // m ∉ F}, ‖coeff_k m.1‖) * L ^ (-(d : ℝ) / 2)
  have hCF_nn : 0 ≤ C_F :=
    mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (Real.rpow_nonneg hL.le _)
  have hdom_F : MemLp ((openEuclideanCube c L).indicator fun _ ↦ (C_F : ℂ)) 2 volume :=
    memLp_indicator_const 2 hQ.nullMeasurableSet (C_F : ℂ) (Or.inr hQ_fin)
  have hpt_F : ∀ᵐ x ∂volume,
      ‖(((∑ m ∈ F, coeff_k m • cubeFourierLp c hL m) - hg_L2.toLp g_pt :
        Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ≤
      ‖((hdom_F.toLp ((openEuclideanCube c L).indicator fun _ ↦ (C_F : ℂ)) :
        Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) x‖ := by
    filter_upwards [Lp.coeFn_sub (∑ m ∈ F, coeff_k m • cubeFourierLp c hL m) (hg_L2.toLp g_pt),
      Lp.coeFn_fun_finsetSum F (fun m ↦ coeff_k m • cubeFourierLp c hL m),
      (ae_ball_iff F.countable_toSet).mpr fun m _ ↦
        (Lp.coeFn_smul (coeff_k m) (cubeFourierLp c hL m)).and (coeFn_cubeFourierLp c hL m),
      hg_L2.coeFn_toLp, hdom_F.coeFn_toLp] with x hsub hsum hmode hg hd
    rw [hsub, Pi.sub_apply, hsum, hg, hd]
    dsimp only [g_pt]
    by_cases hxQ : x ∈ openEuclideanCube c L
    · have hsum_on : (∑ m ∈ F, ((coeff_k m • cubeFourierLp c hL m : Lp ℂ 2 volume) :
          EuclideanSpace ℝ (Fin d) → ℂ) x) =
          ∑ m ∈ F, coeff_k m * cubeFourierFun c L m x :=
        Finset.sum_congr rfl fun m hm ↦ by
          rw [(hmode m hm).1, Pi.smul_apply, (hmode m hm).2, Set.indicator_of_mem hxQ, smul_eq_mul]
      rw [hsum_on, Set.indicator_of_mem hxQ, Set.indicator_of_mem hxQ,
        Complex.norm_real, Real.norm_of_nonneg hCF_nn, norm_sub_rev,
        ← (hM_sum x).of_norm.sum_add_tsum_subtype_compl F, add_sub_cancel_left]
      exact (norm_tsum_le_tsum_norm ((hM_sum x).subtype _)).trans
        ((((hM_sum x).subtype _).tsum_le_tsum
          (fun m ↦ by simp only [norm_mul, hcf_norm]; exact le_rfl)
          ((hsum_coeff.subtype _).mul_right _)).trans_eq tsum_mul_right)
    · have hsum_off : (∑ m ∈ F, ((coeff_k m • cubeFourierLp c hL m : Lp ℂ 2 volume) :
          EuclideanSpace ℝ (Fin d) → ℂ) x) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          rw [(hmode m hm).1, Pi.smul_apply, (hmode m hm).2, Set.indicator_of_notMem hxQ, smul_zero]
      simp [hxQ, hsum_off]
  have hnorm_le : ‖(∑ m ∈ F, coeff_k m • cubeFourierLp c hL m) - hg_L2.toLp g_pt‖ ≤
      ‖hdom_F.toLp ((openEuclideanCube c L).indicator fun _ ↦ (C_F : ℂ))‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hpt_F)
  refine hnorm_le.trans ?_
  rw [Lp.norm_toLp]
  have hel : eLpNorm ((openEuclideanCube c L).indicator fun _ ↦ (C_F : ℂ)) 2 volume ≤
      ENNReal.ofReal (C_F * L ^ ((d : ℝ) / 2)) := by
    refine (eLpNorm_indicator_const_le (C_F : ℂ) 2 hQ.nullMeasurableSet).trans_eq ?_
    rw [ENNReal.toReal_ofNat, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
      Complex.norm_real, Real.norm_of_nonneg hCF_nn, volume_openEuclideanCube c hL.le,
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hL.le d) (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.rpow_natCast L d, ← Real.rpow_mul hL.le,
      show (d : ℝ) * (1 / 2) = (d : ℝ) / 2 by ring, ENNReal.ofReal_mul hCF_nn]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hel).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hCF_nn (Real.rpow_nonneg hL.le _)))

private theorem ae_periodic_schwartz_eq_tsum_shifts {d : ℕ}
    {b₀ : EuclideanSpace ℝ (Fin d) → ℂ} (hb₀_tg : b₀.HasTemperateGrowth)
    (c : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    {C_b : ℝ} (hb₀_bdd : ∀ k : Fin d → ℤ, ‖b₀ ((2 * Real.pi / L) • intLatticePoint k)‖ ≤ C_b)
    {w : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hw_supp_Q : Function.support (w : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ openEuclideanCube c L) :
    let hQ := measurableSet_openEuclideanCube c L
    let σ_b := mkBoundedSeq (fun k ↦ b₀ ((2 * Real.pi / L) • intLatticePoint k)) hb₀_bdd
    let P_b := (extendByZeroComapₗᵢ (E := ℂ) ℂ volume (p := 2) hQ).toContinuousLinearMap ∘L
      periodicFourierMultiplierCLM c hL σ_b ∘L restrictComapCLM (E := ℂ) ℂ volume 2 hQ
    let ψ_sch : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      SchwartzMap.fourierMultiplierCLM ℂ (fun η ↦ b₀ ((2 * Real.pi) • η)) w
    (∀ x, Summable (fun k : Fin d → ℤ ↦ ψ_sch (x + L • intLatticePoint k))) ∧
    (∀ᵐ x ∂volume, x ∈ openEuclideanCube c L →
      (P_b (w.toLp 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) x =
        ∑' k : Fin d → ℤ, ψ_sch (x + L • intLatticePoint k)) := by
  intro hQ σ_b P_b ψ_sch
  have hrescaled_tg :
      (fun η : EuclideanSpace ℝ (Fin d) ↦ b₀ ((2 * Real.pi) • η)).HasTemperateGrowth :=
    hb₀_tg.comp (ContinuousLinearMap.lsmul ℝ ℝ (2 * Real.pi)).hasTemperateGrowth
  have hfourier_ψ : ∀ ζ : EuclideanSpace ℝ (Fin d),
      𝓕 (ψ_sch : EuclideanSpace ℝ (Fin d) → ℂ) ζ =
        b₀ ((2 * Real.pi) • ζ) * 𝓕 (w : EuclideanSpace ℝ (Fin d) → ℂ) ζ := fun ζ ↦ by
    rw [← SchwartzMap.fourier_coe]
    change (𝓕 (SchwartzMap.fourierMultiplierCLM ℂ (fun η ↦ b₀ ((2 * Real.pi) • η)) w)) ζ = _
    rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.smulLeftCLM_apply_apply hrescaled_tg, SchwartzMap.fourier_coe, smul_eq_mul]
  let R_in := restrictComapCLM (E := ℂ) ℂ volume 2 hQ
  let coeff_k : (Fin d → ℤ) → ℂ := fun k ↦
    σ_b k * (cubeFourierBasis c hL).repr (R_in (w.toLp 2 volume)) k
  let o_std := EuclideanSpace.basisFun (Fin d) ℝ
  let latEquiv : (Fin d → ℤ) ≃ₗ[ℤ] Submodule.span ℤ (Set.range o_std.toBasis) :=
    (o_std.toBasis.restrictScalars ℤ).equivFun.symm
  have hlat_coe : ∀ k : Fin d → ℤ, (latEquiv k : EuclideanSpace ℝ (Fin d)) =
      intLatticePoint k := fun k ↦ by
    ext i
    have h1 : o_std.repr (latEquiv k : EuclideanSpace ℝ (Fin d)) i = k i := by
      dsimp only [latEquiv]
      rw [← o_std.coe_toBasis_repr_apply, ← o_std.toBasis.restrictScalars_repr_apply ℤ,
        ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply, ← eq_intCast (algebraMap ℤ ℝ)]
    simpa [o_std, intLatticePoint_apply] using h1
  let scaleEquiv : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 L hL.ne')
  let f_dil : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleEquiv ψ_sch
  have hf_dil_apply : ∀ u, f_dil u = ψ_sch (L • u) := fun _ ↦ rfl
  have hfourier_dil : ∀ m : Fin d → ℤ,
      𝓕 (f_dil : EuclideanSpace ℝ (Fin d) → ℂ) (intLatticePoint m) =
        ((L ^ (-(d : ℝ)) : ℝ) : ℂ) * b₀ ((2 * Real.pi / L) • intLatticePoint m) *
          𝓕 (w : EuclideanSpace ℝ (Fin d) → ℂ) (L⁻¹ • intLatticePoint m) := fun m ↦ by
    have hcov := TauCeti.fourier_comp_smul (ψ_sch : EuclideanSpace ℝ (Fin d) → ℂ) L
      (intLatticePoint m)
    rw [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hL d)] at hcov
    change 𝓕 (fun u ↦ (ψ_sch : EuclideanSpace ℝ (Fin d) → ℂ) (L • u)) (intLatticePoint m) = _
    rw [hcov, hfourier_ψ, Complex.real_smul, smul_smul, div_eq_mul_inv,
      ← Real.rpow_natCast L d, ← Real.rpow_neg hL.le]
    ring_nf
  have hterm_per : ∀ (x : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ),
      coeff_k m * cubeFourierFun c L m x =
        𝓕 (f_dil : EuclideanSpace ℝ (Fin d) → ℂ) (intLatticePoint m) *
          Complex.exp (2 * Real.pi * Complex.I * ⟪L⁻¹ • x, intLatticePoint m⟫) := fun x m ↦ by
    dsimp only [coeff_k, σ_b]
    rw [mkBoundedSeq_apply, cubeFourierBasis_repr_schwartz c hL hw_supp_Q m,
      cubeFourierFun_def, hfourier_dil m]
    have hexp_combine :
        Complex.exp (2 * Real.pi * Complex.I * ⟪c, L⁻¹ • intLatticePoint m⟫) *
          Complex.exp (2 * Real.pi * Complex.I / L *
            ∑ j : Fin d, (m j : ℂ) * ((x j - c j : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ⟪L⁻¹ • x, intLatticePoint m⟫) := by
      rw [← Complex.exp_add]; congr 1
      have hsum_xc : (∑ j : Fin d, (m j : ℝ) * (x j - c j)) =
          L * ⟪L⁻¹ • x, intLatticePoint m⟫ - L * ⟪c, L⁻¹ • intLatticePoint m⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, PiLp.smul_apply, intLatticePoint_apply, smul_eq_mul,
          star_trivial, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hL.ne']
      have hcast : (∑ j : Fin d, (m j : ℂ) * ((x j - c j : ℝ) : ℂ)) =
          ((∑ j : Fin d, (m j : ℝ) * (x j - c j) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, hsum_xc]; push_cast; field_simp [hL.ne']; ring
    have hpow_L : ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) =
        ((L ^ (-(d : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hL]; congr 2; ring
    calc b₀ ((2 * Real.pi / L) • intLatticePoint m) *
          (((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ⟪c, L⁻¹ • intLatticePoint m⟫) *
            𝓕 (w : EuclideanSpace ℝ (Fin d) → ℂ) (L⁻¹ • intLatticePoint m)) *
          (((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I / L *
              ∑ j : Fin d, (m j : ℂ) * ((x j - c j : ℝ) : ℂ)))
        = (((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) *
            b₀ ((2 * Real.pi / L) • intLatticePoint m) *
            𝓕 (w : EuclideanSpace ℝ (Fin d) → ℂ) (L⁻¹ • intLatticePoint m) *
            (Complex.exp (2 * Real.pi * Complex.I * ⟪c, L⁻¹ • intLatticePoint m⟫) *
              Complex.exp (2 * Real.pi * Complex.I / L *
                ∑ j : Fin d, (m j : ℂ) * ((x j - c j : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hpow_L, hexp_combine]
  have hDisc : DiscreteTopology (Submodule.span ℤ (Set.range o_std.toBasis)) := by
    have : IsZLattice ℝ (Submodule.span ℤ (Set.range o_std.toBasis)) := by infer_instance
    infer_instance
  have hsum_coeff : Summable (fun m : Fin d → ℤ ↦ ‖coeff_k m‖) := by
    have hfourier_Z : Summable (fun m : Fin d → ℤ ↦
        ‖𝓕 (f_dil : EuclideanSpace ℝ (Fin d) → ℂ) (intLatticePoint m)‖) :=
      (latEquiv.toEquiv.summable_iff.mpr
        (ZLattice.summable_norm_poisson_left _ (𝓕 f_dil) 0)).congr fun m ↦ by
          rw [Function.comp_apply, LinearEquiv.coe_toEquiv, zero_add, SchwartzMap.fourier_coe,
            hlat_coe]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (hfourier_Z.mul_left (L ^ ((d : ℝ) / 2)))
    have hnorm_eq : ‖coeff_k m‖ * ‖cubeFourierFun c L m c‖ =
        ‖𝓕 (f_dil : EuclideanSpace ℝ (Fin d) → ℂ) (intLatticePoint m)‖ *
          ‖Complex.exp (2 * Real.pi * Complex.I * ⟪L⁻¹ • c, intLatticePoint m⟫)‖ := by
      rw [← norm_mul, ← norm_mul, hterm_per c m]
    have hcf_c : ‖cubeFourierFun c L m c‖ = L ^ (-(d : ℝ) / 2) := by
      simp [cubeFourierFun_def, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)]
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I *
        ⟪L⁻¹ • c, intLatticePoint m⟫)‖ = 1 := by
      rw [show 2 * Real.pi * Complex.I * ⟪L⁻¹ • c, intLatticePoint m⟫ =
          ((2 * Real.pi * ⟪L⁻¹ • c, intLatticePoint m⟫ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [hcf_c, hexp_norm, mul_one] at hnorm_eq
    calc ‖coeff_k m‖
        = L ^ ((d : ℝ) / 2) * (‖coeff_k m‖ * L ^ (-(d : ℝ) / 2)) := by
          rw [mul_comm (‖coeff_k m‖), ← mul_assoc, ← Real.rpow_add hL,
            show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
      _ ≤ _ := by rw [hnorm_eq]
  have hsum_ψ_lat : ∀ x, Summable (fun k : Fin d → ℤ ↦ ψ_sch (x + L • intLatticePoint k)) :=
    fun x ↦ (latEquiv.toEquiv.summable_iff.mpr
      (ZLattice.summable_poisson_left (Submodule.span ℤ (Set.range o_std.toBasis)) f_dil
        (L⁻¹ • x))).congr fun k ↦ by
      rw [Function.comp_apply, LinearEquiv.coe_toEquiv, hf_dil_apply, hlat_coe, smul_add,
        smul_inv_smul₀ hL.ne']
  have hpoisson_x : ∀ x : EuclideanSpace ℝ (Fin d),
      ∑' m : Fin d → ℤ, coeff_k m * cubeFourierFun c L m x =
        ∑' k : Fin d → ℤ, ψ_sch (x + L • intLatticePoint k) := fun x ↦ by
    have hp := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis f_dil o_std (L⁻¹ • x)
    rw [← o_std.coe_toBasis] at hp
    have hrhs : ∑' m : Fin d → ℤ, coeff_k m * cubeFourierFun c L m x =
        ∑' m : Submodule.span ℤ (Set.range o_std.toBasis),
          𝓕 (f_dil : EuclideanSpace ℝ (Fin d) → ℂ) m *
            Complex.exp (2 * Real.pi * Complex.I *
              ⟪L⁻¹ • x, (m : EuclideanSpace ℝ (Fin d))⟫) := by
      rw [← latEquiv.toEquiv.tsum_eq]
      exact tsum_congr fun m ↦ by rw [hterm_per x m, LinearEquiv.coe_toEquiv, hlat_coe]
    have hlhs : ∑' ℓ : Submodule.span ℤ (Set.range o_std.toBasis), f_dil (L⁻¹ • x + ℓ) =
        ∑' k : Fin d → ℤ, ψ_sch (x + L • intLatticePoint k) := by
      rw [← latEquiv.toEquiv.tsum_eq]
      exact tsum_congr fun k ↦ by
        rw [LinearEquiv.coe_toEquiv, hf_dil_apply, hlat_coe, smul_add, smul_inv_smul₀ hL.ne']
    rw [hrhs, ← hp, hlhs]
  obtain ⟨hg_L2, hhasSum_g⟩ := hasSum_cubeFourierLp_toLp_indicator_tsum c hL hsum_coeff
  have hhasSum_P := hasSum_periodic_cubeFourierLp c hL σ_b (w.toLp 2 volume)
  refine ⟨hsum_ψ_lat, ?_⟩
  rw [hhasSum_P.unique hhasSum_g]
  filter_upwards [hg_L2.coeFn_toLp] with x hx hxQ
  rw [hx, Set.indicator_of_mem hxQ, hpoisson_x x]

private theorem tsum_shifts_eq_integral_Kper {d : ℕ} [NeZero d] {m : ℝ}
    (a : TauCeti.Symbol d ℂ ℂ m) {b₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_eq : ∀ x ξ, a.coefficient (x, ξ) = b₀ ξ • ContinuousLinearMap.id ℂ ℂ)
    (hb₀_tg : b₀.HasTemperateGrowth)
    (c : EuclideanSpace ℝ (Fin d)) {L δ : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ < L)
    {ψ₁ ψ₂ ψ₂' : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ₂_cpt : HasCompactSupport ψ₂)
    (hψ₂_tsupp : tsupport ψ₂ ⊆ openEuclideanCube c (L - δ))
    (hψ₁_on : ∀ x ∈ openEuclideanCube c (L - 2 * δ), ψ₁ x = 1)
    (hψ₂'_on : ∀ y ∈ tsupport ψ₂, ψ₂' y = 1)
    (hsum_at : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ψ₁ p.1 ≠ 0 → ψ₂' p.2 ≠ 0 →
      Summable (fun k : {k : Fin d → ℤ // k ≠ 0} ↦
        a.offDiagonalKernel 0 (p.2 - p.1 - L • intLatticePoint k.1) 1))
    {K_per : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK_def : ∀ x y, K_per x y = (ψ₁ x : ℂ) * (ψ₂' y : ℂ) *
      ∑' k : {k : Fin d → ℤ // k ≠ 0},
        a.offDiagonalKernel 0 (y - x - L • intLatticePoint k.1) 1)
    {w : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hw_tsupp : tsupport (w : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ tsupport ψ₂)
    (hw_cpt : HasCompactSupport (w : EuclideanSpace ℝ (Fin d) → ℂ))
    {x : EuclideanSpace ℝ (Fin d)} (hxQδ : x ∈ openEuclideanCube c (L - 2 * δ)) :
    let ψ_sch : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
      SchwartzMap.fourierMultiplierCLM ℂ (fun η ↦ b₀ ((2 * Real.pi) • η)) w
    ∑' k : {k : Fin d → ℤ // k ≠ 0}, ψ_sch (x + L • intLatticePoint k.1) =
      ∫ y, K_per x y * w y := by
  intro ψ_sch
  have hQδ_sub_Q1 : openEuclideanCube c (L - 2 * δ) ⊆ openEuclideanCube c (L - δ) :=
    openEuclideanCube_mono c (by linarith)
  have ha_const : ∀ x' ξ', a.coefficient (x', ξ') = a.coefficient (0, ξ') := fun x' ξ' ↦ by
    rw [ha_eq x' ξ', ha_eq 0 ξ']
  let N₀ : ℕ := d + ⌈|m|⌉₊ + 1
  have hN₀_ord : m - 2 * (N₀ : ℝ) < -(d : ℝ) := by
    have hm_le : m ≤ (⌈|m|⌉₊ : ℝ) := (le_abs_self m).trans (Nat.le_ceil |m|)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    dsimp [N₀]; push_cast; linarith
  obtain ⟨C₀, hC₀⟩ := a.exists_norm_offDiagonalKernel_le (K := {0}) isCompact_singleton hN₀_ord
  have h2N₀_gt : -(2 * (N₀ : ℝ)) < -(Fintype.card (Fin d) : ℝ) := by
    simp only [Fintype.card_fin]; dsimp [N₀]; push_cast; linarith
  have hshift_eq : ∀ k : {k : Fin d → ℤ // k ≠ 0},
      ψ_sch (x + L • intLatticePoint k.1) =
        ∫ y : EuclideanSpace ℝ (Fin d),
          a.offDiagonalKernel 0 (y - x - L • intLatticePoint k.1) 1 * w y := fun k ↦ by
    have hx_not : x + L • intLatticePoint k.1 ∉ tsupport (w : EuclideanSpace ℝ (Fin d) → ℂ) :=
      fun hmem ↦ by
        have hge := norm_sub_sub_intLatticePoint_ge c hδ h2δ (hQδ_sub_Q1 hxQδ)
          (hψ₂_tsupp (hw_tsupp hmem)) k.2
        rw [show (x + L • intLatticePoint k.1) - x - L • intLatticePoint k.1 = 0 by abel,
          _root_.norm_zero] at hge
        exact ((mul_pos (half_pos hδ) (norm_pos_iff.mpr k.2)).trans_le hge).false
    have hq : ψ_sch (x + L • intLatticePoint k.1) =
        TauCeti.quantizeSchwartzValue a.coefficient w (x + L • intLatticePoint k.1) := by
      change SchwartzMap.fourierMultiplierCLM ℂ (fun η ↦ b₀ ((2 * Real.pi) • η)) w _ = _
      rw [← TauCeti.quantizeSchwartzValue_eq_fourierMultiplierCLM hb₀_tg]
      exact congrArg (fun coeff ↦ TauCeti.quantizeSchwartzValue coeff w _)
        (funext fun ⟨x', ξ'⟩ ↦ (ha_eq x' ξ').symm)
    rw [hq, a.quantizeSchwartzValue_eq_integral_offDiagonalKernel hw_cpt hx_not]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [offDiagonalKernel_eq_zero_sub_of_const_spatial a ha_const
        (x + L • intLatticePoint k.1) y,
      show y - (x + L • intLatticePoint k.1) = y - x - L • intLatticePoint k.1 by abel]
    simpa [smul_eq_mul, mul_comm] using
      (a.offDiagonalKernel 0 (y - x - L • intLatticePoint k.1)).map_smul (w y) 1
  simp_rw [hshift_eq]
  have hint_k : ∀ k : {k : Fin d → ℤ // k ≠ 0},
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        a.offDiagonalKernel 0 (y - x - L • intLatticePoint k.1) 1 * w y) volume := fun k ↦ by
    have hcont_on : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) ↦
        a.offDiagonalKernel 0 (y - x - L • intLatticePoint k.1) 1 * w y) (tsupport ψ₂) := by
      let ev1 : (ℂ →L[ℂ] ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.apply ℂ ℂ 1).restrictScalars ℝ
      have hoff_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ev1 (a.offDiagonalKernel q.1 q.2)) {q | q.1 ≠ q.2} :=
        (ev1.contDiff.comp_contDiffOn a.contDiffOn_offDiagonalKernel).continuousOn
      have hk_cont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) ↦
          ev1 (a.offDiagonalKernel 0 (y - x - L • intLatticePoint k.1))) (tsupport ψ₂) :=
        hoff_cont.comp (f := fun y ↦ (0, y - x - L • intLatticePoint k.1))
          (continuous_const.prodMk
            ((continuous_id.sub continuous_const).sub continuous_const)).continuousOn fun y hy ↦ by
            have hge := norm_sub_sub_intLatticePoint_ge c hδ h2δ (hQδ_sub_Q1 hxQδ)
              (hψ₂_tsupp hy) k.2
            intro h0
            have h0' : (0 : EuclideanSpace ℝ (Fin d)) = y - x - L • intLatticePoint k.1 := h0
            rw [← h0', _root_.norm_zero] at hge
            exact ((mul_pos (half_pos hδ) (norm_pos_iff.mpr k.2)).trans_le hge).false
      exact hk_cont.mul w.continuous.continuousOn
    exact (integrableOn_iff_integrable_of_support_subset (fun y hne ↦
      hw_tsupp (subset_tsupport _ fun hw0 ↦ hne (by simp [hw0])))).mp
      (hcont_on.integrableOn_compact hψ₂_cpt)
  have hpt_bound : ∀ (k : {k : Fin d → ℤ // k ≠ 0}) (y : EuclideanSpace ℝ (Fin d)),
      ‖a.offDiagonalKernel 0 (y - x - L • intLatticePoint k.1) 1 * w y‖ ≤
        (max C₀ 0 * (δ / 2) ^ (-(2 * (N₀ : ℝ))) * ‖k.1‖ ^ (-(2 * (N₀ : ℝ)))) * ‖w y‖ :=
    fun k y ↦ by
      by_cases hwy : w y = 0
      · simp [hwy]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (norm_offDiagonalKernel_intLatticePoint_le a hC₀ c hδ h2δ (hQδ_sub_Q1 hxQδ)
            (hψ₂_tsupp (hw_tsupp (subset_tsupport _ hwy))) k.2) (norm_nonneg _)
  have hsum_int_norm : Summable (fun k : {k : Fin d → ℤ // k ≠ 0} ↦
      ∫ y : EuclideanSpace ℝ (Fin d),
        ‖a.offDiagonalKernel 0 (y - x - L • intLatticePoint k.1) 1 * w y‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ (integral_mono (hint_k k).norm (w.integrable.norm.const_mul _)
        (hpt_bound k)).trans_eq (by rw [integral_const_mul, Function.comp_apply]; ring))
      (((TauCeti.summable_pi_int_norm_rpow (-(2 * (N₀ : ℝ))) h2N₀_gt).subtype _).mul_left
        (max C₀ 0 * (δ / 2) ^ (-(2 * (N₀ : ℝ))) * (∫ y, ‖w y‖)))
  rw [integral_tsum_of_summable_integral_norm hint_k hsum_int_norm]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [hK_def x y]
  by_cases hw0 : w y = 0
  · simp [hw0]
  · have hψ₁x : ψ₁ x = 1 := hψ₁_on x hxQδ
    have hψ₂'y : ψ₂' y = 1 := hψ₂'_on y (hw_tsupp (subset_tsupport _ hw0))
    rw [hψ₁x, hψ₂'y, Complex.ofReal_one, one_mul, one_mul,
      ← ((hsum_at (x, y) (by simp [hψ₁x]) (by simp [hψ₂'y])).hasSum.mul_right (w y)).tsum_eq]

private theorem periodic_sub_fourierMultiplier_schwartz_ae {d : ℕ} [NeZero d] {m : ℝ}
    (a : TauCeti.Symbol d ℂ ℂ m) {b₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_eq : ∀ x ξ, a.coefficient (x, ξ) = b₀ ξ • ContinuousLinearMap.id ℂ ℂ)
    (hb₀_tg : b₀.HasTemperateGrowth)
    (hb₀_lp : MemLp (fun η : EuclideanSpace ℝ (Fin d) ↦ b₀ ((2 * Real.pi) • η)) ∞ volume)
    (c : EuclideanSpace ℝ (Fin d)) {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (h2δ : 2 * δ < L)
    {C_b : ℝ} (hb₀_bdd : ∀ k : Fin d → ℤ, ‖b₀ ((2 * Real.pi / L) • intLatticePoint k)‖ ≤ C_b)
    {ψ₁ ψ₂ ψ₂' : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ₂_cpt : HasCompactSupport ψ₂)
    (hψ₂_tsupp : tsupport ψ₂ ⊆ openEuclideanCube c (L - δ))
    (hψ₁_on : ∀ x ∈ openEuclideanCube c (L - 2 * δ), ψ₁ x = 1)
    (hψ₂'_on : ∀ y ∈ tsupport ψ₂, ψ₂' y = 1)
    (hsum_at : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ψ₁ p.1 ≠ 0 → ψ₂' p.2 ≠ 0 →
      Summable (fun k : {k : Fin d → ℤ // k ≠ 0} ↦
        a.offDiagonalKernel 0 (p.2 - p.1 - L • intLatticePoint k.1) 1))
    {K_per : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK_def : ∀ x y, K_per x y = (ψ₁ x : ℂ) * (ψ₂' y : ℂ) *
      ∑' k : {k : Fin d → ℤ // k ≠ 0},
        a.offDiagonalKernel 0 (y - x - L • intLatticePoint k.1) 1)
    (hK_L2 : MemLp (Function.uncurry K_per) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume))
    (φ w : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hw_apply : ∀ y, w y = (ψ₂ y : ℂ) * φ y) :
    let hQ := measurableSet_openEuclideanCube c L
    let hQδ := measurableSet_openEuclideanCube c (L - 2 * δ)
    let σ_b := mkBoundedSeq (fun k ↦ b₀ ((2 * Real.pi / L) • intLatticePoint k)) hb₀_bdd
    (indicatorMulCLM (F := ℂ) (openEuclideanCube c (L - 2 * δ)) hQδ ∘L
      ((extendByZeroComapₗᵢ (E := ℂ) ℂ volume (p := 2) hQ).toContinuousLinearMap ∘L
        periodicFourierMultiplierCLM c hL σ_b ∘L restrictComapCLM (E := ℂ) ℂ volume 2 hQ -
        fourierMultiplierCLM ℂ (hb₀_lp.toLp (fun η ↦ b₀ ((2 * Real.pi) • η)))))
        (w.toLp 2 volume) =
    (indicatorMulCLM (F := ℂ) (openEuclideanCube c (L - 2 * δ)) hQδ ∘L
      hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry K_per))) (w.toLp 2 volume) := by
  intro hQ hQδ σ_b
  have hrescaled_tg :
      (fun η : EuclideanSpace ℝ (Fin d) ↦ b₀ ((2 * Real.pi) • η)).HasTemperateGrowth :=
    hb₀_tg.comp (ContinuousLinearMap.lsmul ℝ ℝ (2 * Real.pi)).hasTemperateGrowth
  set ψ_sch : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.fourierMultiplierCLM ℂ (fun η ↦ b₀ ((2 * Real.pi) • η)) w
  have hw_tsupp : tsupport (w : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ tsupport ψ₂ :=
    closure_minimal (fun y hy ↦ subset_tsupport ψ₂ fun h0 ↦
      hy (by rw [hw_apply, h0]; simp)) (isClosed_tsupport ψ₂)
  have hw_supp_Q : Function.support (w : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ openEuclideanCube c L :=
    (subset_tsupport _).trans (hw_tsupp.trans
      (hψ₂_tsupp.trans (openEuclideanCube_mono c (by linarith))))
  have hw_cpt : HasCompactSupport (w : EuclideanSpace ℝ (Fin d) → ℂ) :=
    HasCompactSupport.of_support_subset_isCompact hψ₂_cpt ((subset_tsupport _).trans hw_tsupp)
  obtain ⟨hsum_ψ_lat, hPb_ae⟩ := ae_periodic_schwartz_eq_tsum_shifts hb₀_tg c hL hb₀_bdd hw_supp_Q
  let P_b := (extendByZeroComapₗᵢ (E := ℂ) ℂ volume (p := 2) hQ).toContinuousLinearMap ∘L
    periodicFourierMultiplierCLM c hL σ_b ∘L restrictComapCLM (E := ℂ) ℂ volume 2 hQ
  set v_diff : Lp ℂ 2 volume := P_b (w.toLp 2 volume) -
    fourierMultiplierCLM ℂ (hb₀_lp.toLp (fun η ↦ b₀ ((2 * Real.pi) • η))) (w.toLp 2 volume)
  set v_hs : Lp ℂ 2 volume :=
    hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry K_per)) (w.toLp 2 volume)
  have hfm_ae : ((fourierMultiplierCLM ℂ (hb₀_lp.toLp (fun η ↦ b₀ ((2 * Real.pi) • η)))
      (w.toLp 2 volume) : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] ψ_sch := by
    rw [SchwartzMap.toLp_fourierMultiplierCLM_eq hrescaled_tg hb₀_lp w]
    exact ψ_sch.coeFn_toLp 2 volume
  have hQδ_sub_Q : openEuclideanCube c (L - 2 * δ) ⊆ openEuclideanCube c L :=
    openEuclideanCube_mono c (by linarith)
  change indicatorMulCLM (openEuclideanCube c (L - 2 * δ)) hQδ v_diff =
    indicatorMulCLM (openEuclideanCube c (L - 2 * δ)) hQδ v_hs
  refine Lp.ext ?_
  filter_upwards [coeFn_indicatorMulCLM hQδ v_diff,
    Lp.coeFn_sub (P_b (w.toLp 2 volume))
      (fourierMultiplierCLM ℂ (hb₀_lp.toLp _) (w.toLp 2 volume)),
    hPb_ae, hfm_ae, coeFn_indicatorMulCLM hQδ v_hs,
    coeFn_hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry K_per)) (w.toLp 2 volume),
    Measure.ae_ae_of_ae_prod hK_L2.coeFn_toLp]
    with x hx_l hsub hPb hψ hx_r hhs hKx
  rw [hx_l, hx_r]
  by_cases hxQδ : x ∈ openEuclideanCube c (L - 2 * δ)
  · rw [Set.indicator_of_mem hxQδ, Set.indicator_of_mem hxQδ, hsub, Pi.sub_apply,
      hPb (hQδ_sub_Q hxQδ), hψ, hhs]
    have hsplit_zero : (∑' k : Fin d → ℤ, ψ_sch (x + L • intLatticePoint k)) - ψ_sch x =
        ∑' k : {k : Fin d → ℤ // k ≠ 0}, ψ_sch (x + L • intLatticePoint k.1) := by
      have h0 := (hsum_ψ_lat x).sum_add_tsum_subtype_compl ({0} : Finset (Fin d → ℤ))
      simp only [Finset.sum_singleton, intLatticePoint_zero, smul_zero, add_zero] at h0
      let eqv : {k : Fin d → ℤ // k ∉ ({0} : Finset (Fin d → ℤ))} ≃
          {k : Fin d → ℤ // k ≠ 0} :=
        Equiv.subtypeEquivRight fun k ↦ Finset.notMem_singleton
      rw [← h0, add_sub_cancel_left, ← eqv.tsum_eq]
      rfl
    rw [hsplit_zero, tsum_shifts_eq_integral_Kper a ha_eq hb₀_tg c hδ h2δ hψ₂_cpt hψ₂_tsupp
      hψ₁_on hψ₂'_on hsum_at hK_def hw_tsupp hw_cpt hxQδ]
    refine integral_congr_ae ?_
    filter_upwards [hKx, w.coeFn_toLp 2 volume] with y hKxy hwy
    rw [hKxy, hwy, Function.uncurry_apply_pair]
  · rw [Set.indicator_of_notMem hxQδ, Set.indicator_of_notMem hxQδ]

private theorem hasTemperateGrowth_of_symbol_const_spatial {d : ℕ} {m : ℝ}
    (a : TauCeti.Symbol d ℂ ℂ m) {b₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_eq : ∀ x ξ, a.coefficient (x, ξ) = b₀ ξ • ContinuousLinearMap.id ℂ ℂ) :
    b₀.HasTemperateGrowth := by
  let ev1 : (ℂ →L[ℂ] ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.apply ℂ ℂ 1).restrictScalars ℝ
  have h0_cd : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ a.coefficient (0, ξ)) :=
    a.contDiff_coefficient.comp (contDiff_const.prodMk contDiff_id)
  have hb₀_eq : b₀ = fun ξ ↦ ev1 (a.coefficient (0, ξ)) := by ext ξ; simp [ev1, ha_eq 0 ξ]
  have hb₀_cd : ContDiff ℝ ∞ b₀ := by rw [hb₀_eq]; exact ev1.contDiff.comp h0_cd
  refine Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow
    (m := m) hb₀_cd fun k ↦ ?_
  choose C _ hC using fun β : List (Fin d) ↦ a.exists_bound {0} isCompact_singleton [] β
  refine ⟨∑ w_idx : Fin k → Fin d, C (List.ofFn w_idx), fun ξ ↦ ?_⟩
  rw [hb₀_eq]
  refine (TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv
    ((ev1.contDiff.comp h0_cd).of_le (mod_cast le_top)) ξ).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w_idx _ ↦ ?_
  rw [ev1.coordinateDeriv_comp_left (List.ofFn w_idx)
    (h0_cd.of_le (mod_cast le_top)) ξ]
  have hle := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).le_opNorm
    (TauCeti.coordinateDeriv (List.ofFn w_idx) (fun η ↦ a.coefficient (0, η)) ξ)
  have hnorm1 : ‖ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun L_op ↦ by simpa using L_op.le_opNorm 1
  have h2 : ‖ev1 (TauCeti.coordinateDeriv (List.ofFn w_idx) (fun η ↦ a.coefficient (0, η)) ξ)‖ ≤
      ‖TauCeti.mixedDeriv [] (List.ofFn w_idx) a.coefficient 0 ξ‖ := by
    simpa [ev1, TauCeti.mixedDeriv_def] using hle.trans
      ((mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg _)).trans_eq (one_mul _))
  simpa [List.length_ofFn] using h2.trans (hC (List.ofFn w_idx) 0 rfl ξ)

private theorem eq_comp_indicatorMulCLM_of_schwartz_mul {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) {L δ : ℝ}
    {ψ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ₂_cd : ContDiff ℝ ∞ ψ₂) (hψ₂_cpt : HasCompactSupport ψ₂)
    (hψ₂_on : ∀ y ∈ openEuclideanCube c (L - 2 * δ), ψ₂ y = 1)
    (L_lhs L_rhs : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (h_agree_sch : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      let w : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
        (hψ₂_cpt.comp_left Complex.ofReal_zero |>.mul_right).toSchwartzMap
          ((Complex.ofRealCLM.contDiff.comp hψ₂_cd).mul (φ.smooth ⊤))
      L_lhs (w.toLp 2 volume) = L_rhs (w.toLp 2 volume)) :
    let hQδ := measurableSet_openEuclideanCube c (L - 2 * δ)
    L_lhs ∘L indicatorMulCLM (F := ℂ) (openEuclideanCube c (L - 2 * δ)) hQδ =
      L_rhs ∘L indicatorMulCLM (F := ℂ) (openEuclideanCube c (L - 2 * δ)) hQδ := by
  intro hQδ
  obtain ⟨M_ψ, hM_ψ⟩ := hψ₂_cd.continuous.bounded_above_of_compact_support hψ₂_cpt
  ext1 u
  set v := indicatorMulCLM (F := ℂ) (openEuclideanCube c (L - 2 * δ)) hQδ u
  have hmem : v ∈ closure (Set.range (SchwartzMap.toLpCLM ℝ (E := EuclideanSpace ℝ (Fin d))
      ℂ 2 (μ := volume))) := by
    rw [(SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top).closure_range]
    exact mem_univ v
  obtain ⟨seq, hseq_range, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose φ hφ using hseq_range
  have hφ_lim : Tendsto (fun n ↦ (φ n).toLp 2 volume) atTop (𝓝 v) := by
    convert hseq_lim using 2 with n; exact hφ n
  let w : ℕ → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun n ↦
    (hψ₂_cpt.comp_left Complex.ofReal_zero |>.mul_right).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp hψ₂_cd).mul ((φ n).smooth ⊤))
  have hw_apply : ∀ n y, w n y = (ψ₂ y : ℂ) * φ n y := fun n y ↦
    HasCompactSupport.toSchwartzMap_toFun _ _ y
  let C_ψ : ℝ := max M_ψ 1
  have hC_ψ_nn : 0 ≤ C_ψ := le_trans zero_le_one (le_max_right M_ψ 1)
  have hw_dist : ∀ n, ‖(w n).toLp 2 volume - v‖ ≤ C_ψ * ‖(φ n).toLp 2 volume - v‖ := fun n ↦ by
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hC_ψ_nn, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.eLpNorm_ne_top _)) ?_
    have hpt : ∀ᵐ y ∂volume, ‖(((w n).toLp 2 volume - v : Lp ℂ 2 volume) :
        EuclideanSpace ℝ (Fin d) → ℂ) y‖ ≤
        C_ψ * ‖(((φ n).toLp 2 volume - v : Lp ℂ 2 volume) :
          EuclideanSpace ℝ (Fin d) → ℂ) y‖ := by
      filter_upwards [Lp.coeFn_sub ((w n).toLp 2 volume) v,
        Lp.coeFn_sub ((φ n).toLp 2 volume) v,
        (w n).coeFn_toLp 2 volume, (φ n).coeFn_toLp 2 volume,
        coeFn_indicatorMulCLM hQδ u] with y hsub_w hsub_φ hw hφy hv
      rw [hsub_w, hsub_φ, Pi.sub_apply, Pi.sub_apply, hw, hw_apply, hφy]
      have hψ_le : |ψ₂ y| ≤ C_ψ := by
        have := hM_ψ y; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left M_ψ 1)
      have hv_eq : (ψ₂ y : ℂ) * (v : EuclideanSpace ℝ (Fin d) → ℂ) y =
          (v : EuclideanSpace ℝ (Fin d) → ℂ) y := by
        change (ψ₂ y : ℂ) *
          (indicatorMulCLM (openEuclideanCube c (L - 2 * δ)) hQδ u :
            EuclideanSpace ℝ (Fin d) → ℂ) y =
          (indicatorMulCLM (openEuclideanCube c (L - 2 * δ)) hQδ u :
            EuclideanSpace ℝ (Fin d) → ℂ) y
        rw [hv]
        by_cases hy : y ∈ openEuclideanCube c (L - 2 * δ) <;> simp [hy, hψ₂_on]
      rw [show (ψ₂ y : ℂ) * φ n y - (v : EuclideanSpace ℝ (Fin d) → ℂ) y =
          (ψ₂ y : ℂ) * (φ n y - (v : EuclideanSpace ℝ (Fin d) → ℂ) y) by rw [mul_sub, hv_eq],
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hψ_le (norm_nonneg _)
    calc eLpNorm (((w n).toLp 2 volume - v : Lp ℂ 2 volume)) 2 volume
        ≤ eLpNorm (((C_ψ • ((φ n).toLp 2 volume - v) : Lp ℂ 2 volume) :
            EuclideanSpace ℝ (Fin d) → ℂ)) 2 volume :=
          eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (by
            filter_upwards [hpt, Lp.coeFn_smul C_ψ ((φ n).toLp 2 volume - v)] with y hy hsm
            rw [hsm, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC_ψ_nn]; exact hy)
      _ = ENNReal.ofReal C_ψ * eLpNorm (((φ n).toLp 2 volume - v : Lp ℂ 2 volume)) 2 volume := by
          rw [eLpNorm_congr_ae (Lp.coeFn_smul C_ψ ((φ n).toLp 2 volume - v)),
            eLpNorm_const_smul, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
            Real.norm_of_nonneg hC_ψ_nn]
  have hw_lim : Tendsto (fun n ↦ (w n).toLp 2 volume) atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (.of_forall hw_dist) ?_
    simpa [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim).const_mul C_ψ
  exact tendsto_nhds_unique ((L_lhs.continuous.tendsto v).comp hw_lim)
    (((L_rhs.continuous.tendsto v).comp hw_lim).congr fun n ↦ (h_agree_sch (φ n)).symm)

/-- **Scalar interior periodic comparison**: for a translation-invariant scalar symbol
$a \in S^m_{1, 0}(\mathbb{R}^d \times \mathbb{R}^d; \mathbb{C})$ (`a.coefficient (x, ξ) = b₀ ξ`)
with bounded rescaled profile $b_0(2\pi \cdot) \in L^\infty(\mathbb{R}^d)$ and bounded lattice
restriction $k \mapsto b_0((2\pi / L) \cdot k)$, on any shrunk subcube
$Q_\delta = Q^\circ_{c, L - 2\delta}$ ($0 < \delta$, $2\delta < L$) we have
$$\mathbf{1}_{Q_\delta} \circ \bigl(E_Q P_{c, L, \sigma_{b_0}} R_Q - T_{b_0(2\pi \cdot)}\bigr)
  \circ \mathbf{1}_{Q_\delta} \in \mathcal{S}_{p, \infty}^0 \qquad \text{for every } p > 0.$$ -/
theorem memWeakSchattenZero_interior_sub_periodic_symbol
    {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (a : TauCeti.Symbol d ℂ ℂ m)
    {b₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_eq : ∀ x ξ, a.coefficient (x, ξ) = b₀ ξ • ContinuousLinearMap.id ℂ ℂ)
    (hb₀_lp : MemLp (fun η : EuclideanSpace ℝ (Fin d) ↦ b₀ ((2 * Real.pi) • η)) ∞ volume)
    (c : EuclideanSpace ℝ (Fin d)) {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (h2δ : 2 * δ < L)
    {C_b : ℝ} (hb₀_bdd : ∀ k : Fin d → ℤ, ‖b₀ ((2 * Real.pi / L) • intLatticePoint k)‖ ≤ C_b)
    {p : ℝ} (hp : 0 < p) :
    let hQ := measurableSet_openEuclideanCube c L
    let hQδ := measurableSet_openEuclideanCube c (L - 2 * δ)
    let σ_b := mkBoundedSeq (fun k ↦ b₀ ((2 * Real.pi / L) • intLatticePoint k)) hb₀_bdd
    (indicatorMulCLM (F := ℂ) (openEuclideanCube c (L - 2 * δ)) hQδ ∘L
      ((extendByZeroComapₗᵢ (E := ℂ) ℂ volume (p := 2) hQ).toContinuousLinearMap ∘L
        periodicFourierMultiplierCLM c hL σ_b ∘L restrictComapCLM (E := ℂ) ℂ volume 2 hQ -
        fourierMultiplierCLM ℂ (hb₀_lp.toLp (fun η ↦ b₀ ((2 * Real.pi) • η)))) ∘L
      indicatorMulCLM (F := ℂ) (openEuclideanCube c (L - 2 * δ)) hQδ).MemWeakSchattenZero p := by
  have : NeZero d := ⟨Nat.ne_of_gt (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))⟩
  intro hQ hQδ σ_b
  have hcl_sub : closure (openEuclideanCube c (L - 2 * δ)) ⊆ openEuclideanCube c (L - δ) :=
    (closure_minimal (openEuclideanCube_subset_euclideanCube c (L - 2 * δ))
      (isCompact_euclideanCube c (L - 2 * δ)).isClosed).trans fun x hx ↦
      mem_openEuclideanCube.mpr fun i ↦ (mem_euclideanCube.mp hx i).trans_lt (by linarith)
  have hKδ : IsCompact (closure (openEuclideanCube c (L - 2 * δ))) :=
    (isBounded_openEuclideanCube c (L - 2 * δ)).isCompact_closure
  obtain ⟨ψ₁, hψ₁_cd, _, hψ₁_one, hψ₁_cpt, hψ₁_tsupp⟩ :=
    hKδ.exists_contDiff_cutoff (isOpen_openEuclideanCube c (L - δ)) hcl_sub
  obtain ⟨ψ₂, hψ₂_cd, _, hψ₂_one, hψ₂_cpt, hψ₂_tsupp⟩ :=
    hKδ.exists_contDiff_cutoff (isOpen_openEuclideanCube c (L - δ)) hcl_sub
  obtain ⟨ψ₂', hψ₂'_cd, _, hψ₂'_one, hψ₂'_cpt, hψ₂'_tsupp⟩ :=
    hψ₂_cpt.exists_contDiff_cutoff (isOpen_openEuclideanCube c (L - δ)) hψ₂_tsupp
  have hψ₁_on : ∀ x ∈ openEuclideanCube c (L - 2 * δ), ψ₁ x = 1 := fun x hx ↦
    interior_subset (hψ₁_one (subset_closure hx))
  have hψ₂_on : ∀ y ∈ openEuclideanCube c (L - 2 * δ), ψ₂ y = 1 := fun y hy ↦
    interior_subset (hψ₂_one (subset_closure hy))
  have hψ₂'_on : ∀ y ∈ tsupport ψ₂, ψ₂' y = 1 := fun y hy ↦ interior_subset (hψ₂'_one hy)
  obtain ⟨hK_cd, hsum_at⟩ := contDiff_cutoff_tsum_offDiagonalKernel hd a c hδ h2δ
    hψ₁_cd hψ₁_cpt hψ₁_tsupp hψ₂'_cd hψ₂'_cpt hψ₂'_tsupp
  let K_per : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x y ↦ (ψ₁ x : ℂ) * (ψ₂' y : ℂ) *
      ∑' k : {k : Fin d → ℤ // k ≠ 0},
        a.offDiagonalKernel 0 (y - x - L • intLatticePoint k.1) 1
  have hK_uncurry_cd : ContDiff ℝ ∞ (Function.uncurry K_per) := hK_cd
  have hK_supp : HasCompactSupport (Function.uncurry K_per) :=
    HasCompactSupport.of_support_subset_isCompact (hψ₁_cpt.prod hψ₂'_cpt) fun ⟨_, _⟩ hne ↦
      ⟨subset_tsupport ψ₁ fun h ↦ hne (by simp [K_per, Function.uncurry, h]),
        subset_tsupport ψ₂' fun h ↦ hne (by simp [K_per, Function.uncurry, h])⟩
  have hK_L2 : MemLp (Function.uncurry K_per) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) :=
    hK_uncurry_cd.continuous.memLp_of_hasCompactSupport hK_supp
  have hb₀_tg : b₀.HasTemperateGrowth := hasTemperateGrowth_of_symbol_const_spatial a ha_eq
  have hop_eq := eq_comp_indicatorMulCLM_of_schwartz_mul c hψ₂_cd hψ₂_cpt hψ₂_on
    (indicatorMulCLM (F := ℂ) (openEuclideanCube c (L - 2 * δ)) hQδ ∘L
      ((extendByZeroComapₗᵢ (E := ℂ) ℂ volume (p := 2) hQ).toContinuousLinearMap ∘L
        periodicFourierMultiplierCLM c hL σ_b ∘L restrictComapCLM (E := ℂ) ℂ volume 2 hQ -
        fourierMultiplierCLM ℂ (hb₀_lp.toLp (fun η ↦ b₀ ((2 * Real.pi) • η)))))
    (indicatorMulCLM (F := ℂ) (openEuclideanCube c (L - 2 * δ)) hQδ ∘L
      hilbertSchmidtIntegralCLM (hK_L2.toLp (Function.uncurry K_per)))
    fun φ ↦ periodic_sub_fourierMultiplier_schwartz_ae a ha_eq hb₀_tg hb₀_lp c hL hδ h2δ hb₀_bdd
      hψ₂_cpt hψ₂_tsupp hψ₁_on hψ₂'_on hsum_at (fun _ _ ↦ rfl) hK_L2 φ _
      (HasCompactSupport.toSchwartzMap_toFun _ _)
  simp only [comp_assoc] at hop_eq
  rw [hop_eq]
  exact ContinuousLinearMap.MemWeakSchattenZero.comp_comp _
    (memWeakSchattenZero_hilbertSchmidtIntegralCLM_of_contDiff_hasCompactSupport
      hd hK_uncurry_cd hK_supp hK_L2 hp) _

private theorem indicatorMulCLM_comp_toSpanSingleton_compLpL {H₂ : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (w : H₂) :
    indicatorMulCLM (F := H₂) S hS ∘L (toSpanSingleton ℂ w).compLpL 2 volume =
      (toSpanSingleton ℂ w).compLpL 2 volume ∘L indicatorMulCLM (F := ℂ) S hS := by
  ext1 f; refine Lp.ext ?_
  filter_upwards [coeFn_indicatorMulCLM (F := H₂) hS ((toSpanSingleton ℂ w).compLpL 2 volume f),
    (toSpanSingleton ℂ w).coeFn_compLpL (p := 2) f,
    (toSpanSingleton ℂ w).coeFn_compLpL (p := 2) (indicatorMulCLM (F := ℂ) S hS f),
    coeFn_indicatorMulCLM (F := ℂ) hS f] with x h1 h2 h3 h4
  simp only [comp_apply]; rw [h1, h3, toSpanSingleton_apply]
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, h2, toSpanSingleton_apply, h4, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, h4, Set.indicator_of_notMem hx, zero_smul]

private theorem innerSL_compLpL_comp_indicatorMulCLM {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (v : H₁) :
    (innerSL ℂ v).compLpL 2 volume ∘L indicatorMulCLM (F := H₁) S hS =
      indicatorMulCLM (F := ℂ) S hS ∘L (innerSL ℂ v).compLpL 2 volume := by
  ext1 u; refine Lp.ext ?_
  filter_upwards [(innerSL ℂ v).coeFn_compLpL (p := 2) (indicatorMulCLM (F := H₁) S hS u),
    coeFn_indicatorMulCLM (F := H₁) hS u,
    coeFn_indicatorMulCLM (F := ℂ) hS ((innerSL ℂ v).compLpL 2 volume u),
    (innerSL ℂ v).coeFn_compLpL (p := 2) u] with y h1 h2 h3 h4
  simp only [comp_apply]; rw [h1, h2, h3]
  by_cases hy : y ∈ S
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, h4]
  · rw [Set.indicator_of_notMem hy, map_zero, Set.indicator_of_notMem hy]

private theorem sandwich_indicatorMulCLM_entry {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (v : H₁) (w : H₂)
    (T : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    indicatorMulCLM (F := H₂) S hS ∘L
        ((toSpanSingleton ℂ w).compLpL 2 volume ∘L T ∘L (innerSL ℂ v).compLpL 2 volume) ∘L
        indicatorMulCLM (F := H₁) S hS =
      (toSpanSingleton ℂ w).compLpL 2 volume ∘L
        (indicatorMulCLM (F := ℂ) S hS ∘L T ∘L indicatorMulCLM (F := ℂ) S hS) ∘L
        (innerSL ℂ v).compLpL 2 volume := by
  calc indicatorMulCLM (F := H₂) S hS ∘L
          ((toSpanSingleton ℂ w).compLpL 2 volume ∘L T ∘L (innerSL ℂ v).compLpL 2 volume) ∘L
          indicatorMulCLM (F := H₁) S hS
      = (indicatorMulCLM (F := H₂) S hS ∘L (toSpanSingleton ℂ w).compLpL 2 volume) ∘L T ∘L
          ((innerSL ℂ v).compLpL 2 volume ∘L indicatorMulCLM (F := H₁) S hS) := by
        simp only [comp_assoc]
    _ = _ := by
        rw [indicatorMulCLM_comp_toSpanSingleton_compLpL, innerSL_compLpL_comp_indicatorMulCLM]
        simp only [comp_assoc]

private theorem sandwich_sum_comp {ι₁ ι₂ E F G H : Type*} [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : G →L[ℂ] H) (A : E →L[ℂ] F) (T : ι₁ → ι₂ → F →L[ℂ] G) :
    B ∘L (∑ i : ι₁, ∑ j : ι₂, T i j) ∘L A = ∑ i : ι₁, ∑ j : ι₂, (B ∘L T i j ∘L A) := by
  ext1 u
  simp only [comp_apply, sum_apply, map_sum]

/-- **Operator-valued interior periodic comparison**: on any strictly shrunk subcube
$Q_\delta = Q^\circ_{c, L - 2\delta}$ ($0 < \delta$, $2\delta < L$), the difference between the
periodic cube operator $P_{c, L}$ for $B_0 \circ b((2\pi / L) \cdot) \circ A_0$ and the ambient
Euclidean multiplier $B_0 \circ T_{b(2\pi \cdot)} \circ A_0$ belongs to $\mathcal{S}_{p, \infty}^0$
for every $p > 0$. -/
theorem memWeakSchattenZero_interior_sub_periodic_operatorHomog
    {H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup M₁] [InnerProductSpace ℂ M₁] [CompleteSpace M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℂ M₂] [CompleteSpace M₂]
    {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    (c : EuclideanSpace ℝ (Fin d)) {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (h2δ : 2 * δ < L)
    (A₀ : H₁ →L[ℂ] M₁) (B₀ : M₂ →L[ℂ] H₂)
    (X_inf : EuclideanSpace ℝ (Fin d) → M₁ →L[ℂ] M₂)
    (hX_cd : ContDiffOn ℝ ∞ X_inf {(0 : EuclideanSpace ℝ (Fin d))}ᶜ)
    (hX_hom : ∀ (t : ℝ), 0 < t → ∀ ξ ≠ 0, X_inf (t • ξ) = t ^ (-τ) • X_inf ξ)
    {C_b : ℝ} (hM_b : ∀ k : Fin d → ℤ,
      ‖B₀ ∘L cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi / L) • intLatticePoint k) ∘L A₀‖ ≤
        C_b)
    {p : ℝ} (hp : 0 < p) :
    let hQδ := measurableSet_openEuclideanCube c (L - 2 * δ)
    let M_lat := fun k : Fin d → ℤ ↦
      B₀ ∘L cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi / L) • intLatticePoint k) ∘L A₀
    let hbX_lp := memLp_cutoffHomogFreq_two_pi hτ X_inf hX_cd hX_hom
    (indicatorMulCLM (F := H₂) (openEuclideanCube c (L - 2 * δ)) hQδ ∘L
      (periodicCubeOperatorCLM c hL M_lat hM_b -
        B₀.compLpL 2 volume ∘L
          operatorFourierMultiplierCLM (hbX_lp.toLp
            (fun η ↦ cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η))) ∘L
          A₀.compLpL 2 volume) ∘L
      indicatorMulCLM (F := H₁) (openEuclideanCube c (L - 2 * δ)) hQδ).MemWeakSchattenZero p := by
  intro hQδ M_lat hbX_lp
  let hQ := measurableSet_openEuclideanCube c L
  let b₁ := stdOrthonormalBasis ℂ H₁
  let b₂ := stdOrthonormalBasis ℂ H₂
  set M_X := hbX_lp.toLp (fun η ↦ cutoffHomogFreq X_inf hX_cd hX_hom ((2 * Real.pi) • η))
  let Φ_BA : (M₁ →L[ℂ] M₂) →L[ℂ] (H₁ →L[ℂ] H₂) :=
    (ContinuousLinearMap.compL ℂ H₁ M₂ H₂ B₀).comp
      ((ContinuousLinearMap.compL ℂ H₁ M₁ M₂).flip A₀)
  set M_Y := Φ_BA.compLp M_X
  have hBA_op : B₀.compLpL 2 volume ∘L operatorFourierMultiplierCLM M_X ∘L A₀.compLpL 2 volume =
      operatorFourierMultiplierCLM M_Y := by
    rw [operatorFourierMultiplierCLM_comp_compLpL, compLpL_comp_operatorFourierMultiplierCLM]
    congr 1
  have hM_entry : ∀ (i : Fin (Module.finrank ℂ H₁)) (j : Fin (Module.finrank ℂ H₂))
      (k : Fin d → ℤ), ‖⟪b₂ j, (M_lat k) (b₁ i)⟫_ℂ‖ ≤ max C_b 0 := fun i j k ↦ by
    calc ‖⟪b₂ j, (M_lat k) (b₁ i)⟫_ℂ‖ ≤ ‖b₂ j‖ * ‖(M_lat k) (b₁ i)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖M_lat k‖ * ‖b₁ i‖) := by
          rw [b₂.norm_eq_one j]
          exact mul_le_mul_of_nonneg_left ((M_lat k).le_opNorm _) zero_le_one
      _ = ‖M_lat k‖ := by rw [b₁.norm_eq_one i, one_mul, mul_one]
      _ ≤ max C_b 0 := (hM_b k).trans (le_max_left C_b 0)
  rw [hBA_op, sub_comp, comp_sub, periodicCubeOperatorCLM_def,
    operatorFourierMultiplierCLM_eq_sum_fourierMultiplierCLM M_Y,
    sandwich_sum_comp, sandwich_sum_comp, ← Finset.sum_sub_distrib]
  refine ContinuousLinearMap.MemWeakSchattenZero.sum hp fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine ContinuousLinearMap.MemWeakSchattenZero.sum hp fun j _ ↦ ?_
  set L_ij : (H₁ →L[ℂ] H₂) →L[ℂ] ℂ :=
    (innerSL ℂ (stdOrthonormalBasis ℂ H₂ j)).comp
      ((ContinuousLinearMap.apply ℂ H₂) (stdOrthonormalBasis ℂ H₁ i))
  set Ψ_ij : (M₁ →L[ℂ] M₂) →L[ℝ] (ℂ →L[ℂ] ℂ) :=
    (((ContinuousLinearMap.lsmul ℂ ℂ).comp L_ij).comp Φ_BA).restrictScalars ℝ
  set a_ij : TauCeti.Symbol d ℂ ℂ (-τ) := (cutoffHomogSymbol X_inf hX_cd hX_hom).map Ψ_ij
  let b₀ : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun ξ ↦ L_ij (Φ_BA (cutoffHomogFreq X_inf hX_cd hX_hom ξ))
  have ha_eq : ∀ x ξ, a_ij.coefficient (x, ξ) = b₀ ξ • ContinuousLinearMap.id ℂ ℂ :=
    fun x ξ ↦ by
      apply ContinuousLinearMap.ext; intro z
      simp [a_ij, Ψ_ij, b₀, coefficient_cutoffHomogSymbol_eq_freq]
  have hb₀_lp : MemLp (fun η : EuclideanSpace ℝ (Fin d) ↦ b₀ ((2 * Real.pi) • η)) ∞ volume :=
    (Lp.memLp (L_ij.compLp M_Y)).ae_eq <| by
      filter_upwards [L_ij.coeFn_compLp M_Y, Φ_BA.coeFn_compLp M_X, hbX_lp.coeFn_toLp]
        with η h1 h2 h3; rw [h1, h2, h3]
  have htoLp_eq : L_ij.compLp M_Y = hb₀_lp.toLp (fun η ↦ b₀ ((2 * Real.pi) • η)) := by
    refine Lp.ext ?_
    filter_upwards [L_ij.coeFn_compLp M_Y, Φ_BA.coeFn_compLp M_X, hbX_lp.coeFn_toLp,
      hb₀_lp.coeFn_toLp] with η h1 h2 h3 h4; rw [h1, h2, h3, h4]
  have hb₀_bdd : ∀ k : Fin d → ℤ, ‖b₀ ((2 * Real.pi / L) • intLatticePoint k)‖ ≤ max C_b 0 :=
    fun k ↦ by simpa [b₀, L_ij, Φ_BA, M_lat, b₁, b₂] using hM_entry i j k
  have hseq : mkBoundedSeq (fun k ↦ ⟪b₂ j, (M_lat k) (b₁ i)⟫_ℂ) (hM_entry i j) =
      mkBoundedSeq (fun k ↦ b₀ ((2 * Real.pi / L) • intLatticePoint k)) hb₀_bdd := by
    ext k; rfl
  let T₁ := (extendByZeroComapₗᵢ (E := ℂ) ℂ volume (p := 2) hQ).toContinuousLinearMap ∘L
    periodicFourierMultiplierCLM c hL
      (mkBoundedSeq (fun k ↦ ⟪b₂ j, (M_lat k) (b₁ i)⟫_ℂ) (hM_entry i j)) ∘L
    restrictComapCLM (E := ℂ) ℂ volume 2 hQ
  let T₂ := fourierMultiplierCLM ℂ (L_ij.compLp M_Y)
  change ContinuousLinearMap.MemWeakSchattenZero p
    (indicatorMulCLM (F := H₂) (openEuclideanCube c (L - 2 * δ)) hQδ ∘L
        ((toSpanSingleton ℂ (b₂ j)).compLpL 2 volume ∘L T₁ ∘L
          (innerSL ℂ (b₁ i)).compLpL 2 volume) ∘L
        indicatorMulCLM (F := H₁) (openEuclideanCube c (L - 2 * δ)) hQδ -
      indicatorMulCLM (F := H₂) (openEuclideanCube c (L - 2 * δ)) hQδ ∘L
        ((toSpanSingleton ℂ (b₂ j)).compLpL 2 volume ∘L T₂ ∘L
          (innerSL ℂ (b₁ i)).compLpL 2 volume) ∘L
        indicatorMulCLM (F := H₁) (openEuclideanCube c (L - 2 * δ)) hQδ)
  rw [sandwich_indicatorMulCLM_entry hQδ (b₁ i) (b₂ j) T₁,
    sandwich_indicatorMulCLM_entry hQδ (b₁ i) (b₂ j) T₂,
    ← comp_sub, ← sub_comp, ← comp_sub, ← sub_comp]
  dsimp only [T₁, T₂]; rw [hseq, htoLp_eq]
  exact ContinuousLinearMap.MemWeakSchattenZero.comp_comp
    ((toSpanSingleton ℂ (b₂ j)).compLpL 2 volume)
    (memWeakSchattenZero_interior_sub_periodic_symbol hd a_ij ha_eq hb₀_lp c hL hδ h2δ
      hb₀_bdd hp)
    ((innerSL ℂ (b₁ i)).compLpL 2 volume)

end PoissonComparison

end MeasureTheory.Lp

end

