module

public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Birth–Persistence Coordinates, Persistence Surfaces, Persistence Blocks, and Tent Templates

Planar persistence diagram vectorizations in birth–persistence coordinates
$(b, d) \mapsto (b, d - b)$ on `AlgebraicTopology.PlanarDiagramSpace`: Adams et al. persistence
surfaces, Chan–Islambekov–Luchinsky–Sanders persistence blocks, and Perea–Munch–Khasawneh tent
template summaries.

## Main definitions

- `PaperLib.AlgebraicTopology.birthPersistence`,
  `PaperLib.AlgebraicTopology.birthPersistenceEquiv`.
- `PaperLib.AlgebraicTopology.isotropicGaussian1D`, `PaperLib.AlgebraicTopology.stdNormalCdf`,
  `PaperLib.AlgebraicTopology.isotropicGaussian2D`,
  `PaperLib.AlgebraicTopology.persistenceRampWeight`,
  `PaperLib.AlgebraicTopology.persistenceSurface`,
  `PaperLib.AlgebraicTopology.PlanarDiagramSpace.persistenceSurface`.
- `PaperLib.AlgebraicTopology.persistenceBlockBox`,
  `PaperLib.AlgebraicTopology.persistenceBlock`,
  `PaperLib.AlgebraicTopology.PlanarDiagramSpace.persistenceBlock`.
- `PaperLib.AlgebraicTopology.tentTemplateKernel`,
  `PaperLib.AlgebraicTopology.tentTemplateSummary`,
  `PaperLib.AlgebraicTopology.PlanarDiagramSpace.tentTemplateSummary`.

## Main results

- `PaperLib.AlgebraicTopology.birthPersistence_mem_diagonal_iff`,
  `PaperLib.AlgebraicTopology.lipschitzWith_birthPersistence`.
- `PaperLib.AlgebraicTopology.integral_isotropicGaussian1D`,
  `PaperLib.AlgebraicTopology.intervalIntegral_isotropicGaussian1D_eq_stdNormalCdf_sub`,
  `PaperLib.AlgebraicTopology.isotropicGaussian2D_eq_mul`,
  `PaperLib.AlgebraicTopology.integral_isotropicGaussian2D`,
  `PaperLib.AlgebraicTopology.intervalIntegral_isotropicGaussian2D`,
  `PaperLib.AlgebraicTopology.persistenceRampWeight_eq_max_min`,
  `PaperLib.AlgebraicTopology.lipschitzWith_persistenceRampWeight`,
  `PaperLib.AlgebraicTopology.persistenceSurface_pos`,
  `PaperLib.AlgebraicTopology.persistenceSurface_sumElim_diagonal_right`,
  `PaperLib.AlgebraicTopology.intervalIntegral_persistenceSurface`,
  `PaperLib.AlgebraicTopology.integral_persistenceSurface`.
- `PaperLib.AlgebraicTopology.forall_mem_persistenceBlockBox_snd_nonneg_iff`,
  `PaperLib.AlgebraicTopology.forall_mem_persistenceBlockBox_snd_pos_iff`,
  `PaperLib.AlgebraicTopology.intervalIntegral_persistenceBlockBox`,
  `PaperLib.AlgebraicTopology.intervalIntegral_persistenceBlockBox_of_subset`,
  `PaperLib.AlgebraicTopology.intervalIntegral_persistenceBlock`.
- `PaperLib.AlgebraicTopology.hasCompactSupport_tentTemplateKernel`,
  `PaperLib.AlgebraicTopology.tentTemplateKernel_diagonal_eq_zero`,
  `PaperLib.AlgebraicTopology.tentTemplateKernel_diagonal_pos_of_lt`,
  `PaperLib.AlgebraicTopology.lipschitzWith_tentTemplateKernel`,
  `PaperLib.AlgebraicTopology.lipschitzWith_tentTemplateKernel_birthPersistence`,
  `PaperLib.AlgebraicTopology.tentTemplateKernel_birthPersistence_lipschitz_sharp`,
  `PaperLib.AlgebraicTopology.abs_tentTemplateSummary_sub_le_sum_dist`,
  `PaperLib.AlgebraicTopology.abs_tentTemplateSummary_sub_le_pequiv`.

## References

- H. Adams, T. Emerson, M. Kirby, R. Neville, C. Peterson, P. Shipman, S. Chepushtanova,
  E. Hanson, F. Motta, and L. Ziegelmeier, *Persistence Images: A Stable Vector Representation
  of Persistent Homology*, J. Mach. Learn. Res. 18 (2017), 1–35, arXiv:1507.06217.
- K. C. Chan, U. Islambekov, A. V. Luchinsky, and J. Sanders, *A computationally efficient
  framework for vector representation of persistence diagrams*, arXiv:2109.08239.
- J. A. Perea, E. Munch, and F. A. Khasawneh, *Approximating Continuous Functions on Persistence
  Diagrams Using Template Functions*, Found. Comput. Math. 23 (2023), 1215–1272,
  DOI:10.1007/s10208-022-09567-7.
-/

public section

namespace PaperLib.AlgebraicTopology

open _root_.AlgebraicTopology

variable {ι κ : Type*}

/-! ### Birth–persistence coordinates and off-diagonal multiset summation -/

section BirthPersistence

private lemma prod_dist_eq (p q : ℝ × ℝ) : dist p q = max |p.1 - q.1| |p.2 - q.2| := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]

private lemma sum_eq_offDiagMultiset_map_sum [Fintype ι] (f : ℝ × ℝ → ℝ)
    (hf : ∀ p : ℝ × ℝ, p.1 = p.2 → f p = 0) (D : ι → ℝ × ℝ) :
    ∑ i : ι, f (D i) = ((offDiagMultiset D).map f).sum := by
  classical
  rw [offDiagMultiset_def]
  have hsplit := Multiset.filter_add_not (fun p : ℝ × ℝ ↦ p.1 ≠ p.2) (Finset.univ.val.map D)
  have hzero : ((Finset.univ.val.map D |>.filter fun p : ℝ × ℝ ↦ ¬(p.1 ≠ p.2)).map f).sum = 0 := by
    rw [Multiset.sum_eq_zero]; intro y hy; rcases Multiset.mem_map.mp hy with ⟨p, hp, rfl⟩
    simp only [Multiset.mem_filter, not_not] at hp; exact hf p hp.2
  have hsum := congrArg (fun m : Multiset (ℝ × ℝ) ↦ (m.map f).sum) hsplit
  rw [Multiset.map_add, Multiset.sum_add, hzero, add_zero, Multiset.map_map,
    ← Finset.sum_eq_multiset_sum] at hsum
  exact hsum.symm

private lemma sum_eq_of_offDiagMultiset_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (f : ℝ × ℝ → ℝ) (hf : ∀ p : ℝ × ℝ, p.1 = p.2 → f p = 0)
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} (h : offDiagMultiset D₁ = offDiagMultiset D₂) :
    ∑ i : ι₁, f (D₁ i) = ∑ j : ι₂, f (D₂ j) := by
  rw [sum_eq_offDiagMultiset_map_sum f hf D₁, sum_eq_offDiagMultiset_map_sum f hf D₂, h]

private lemma exists_ofFamily_eq (X : PlanarDiagramSpace) :
    ∃ (n : ℕ) (D : Fin n → ℝ × ℝ), X = PlanarDiagramSpace.ofFamily D := by
  induction X using Quotient.ind with
  | _ R =>
    refine ⟨R.1, R.2, Quotient.sound ?_⟩
    change planarBottleneckDist R.2 (R.2 ∘ (Fintype.equivFin (Fin R.1)).symm) = 0
    rw [planarBottleneckDist_comp_equiv_right, planarBottleneckDist_self]

/-- Birth–persistence coordinate transform $(b, d) \mapsto (b, d - b)$ on
$\mathbb{R} \times \mathbb{R}$. -/
def birthPersistence (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 - p.1)

lemma birthPersistence_def (p : ℝ × ℝ) : birthPersistence p = (p.1, p.2 - p.1) := by rfl

@[simp, grind =] lemma birthPersistence_fst (p : ℝ × ℝ) : (birthPersistence p).1 = p.1 := by rfl

@[simp, grind =] lemma birthPersistence_snd (p : ℝ × ℝ) :
    (birthPersistence p).2 = p.2 - p.1 := by rfl

lemma birthPersistence_snd_eq_persistenceLifespan (p : ℝ × ℝ) :
    (birthPersistence p).2 = persistenceLifespan p := by
  rw [birthPersistence_snd, persistenceLifespan_apply]

/-- Bundled equivalence $(b, d) \leftrightarrow (b, d - b)$ on $\mathbb{R} \times \mathbb{R}$. -/
def birthPersistenceEquiv : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun := birthPersistence
  invFun bp := (bp.1, bp.1 + bp.2)
  left_inv p := by ext <;> simp [birthPersistence_def]
  right_inv bp := by ext <;> simp [birthPersistence_def]

@[simp, grind =] lemma birthPersistenceEquiv_apply (p : ℝ × ℝ) :
    birthPersistenceEquiv p = birthPersistence p := by rfl

@[simp, grind =] lemma birthPersistenceEquiv_symm_apply (bp : ℝ × ℝ) :
    birthPersistenceEquiv.symm bp = (bp.1, bp.1 + bp.2) := by rfl

/-- Characterization of `Set.diagonal ℝ` as `(birthPersistence p).2 = 0`. -/
@[grind =] lemma birthPersistence_mem_diagonal_iff {p : ℝ × ℝ} :
    p ∈ Set.diagonal ℝ ↔ (birthPersistence p).2 = 0 := by
  rw [Set.mem_diagonal_iff, birthPersistence_snd, sub_eq_zero, eq_comm]

lemma isBirthDeathPair_iff_birthPersistence_snd_nonneg {p : ℝ × ℝ} :
    IsBirthDeathPair p ↔ 0 ≤ (birthPersistence p).2 := by
  rw [isBirthDeathPair_iff, birthPersistence_snd, sub_nonneg]

lemma IsBirthDeathPair.birthPersistence_snd_nonneg {p : ℝ × ℝ} (hp : IsBirthDeathPair p) :
    0 ≤ (birthPersistence p).2 := isBirthDeathPair_iff_birthPersistence_snd_nonneg.mp hp

/-- `birthPersistence` is $2$-Lipschitz in planar $L^\infty$ `dist`. -/
theorem lipschitzWith_birthPersistence : LipschitzWith 2 birthPersistence := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_ofNat, prod_dist_eq, birthPersistence_fst, birthPersistence_fst,
    birthPersistence_snd_eq_persistenceLifespan, birthPersistence_snd_eq_persistenceLifespan]
  have hfst : |p.1 - q.1| ≤ dist p q := prod_dist_eq p q ▸ le_max_left _ _
  exact max_le (by linarith [dist_nonneg (x := p) (y := q)]) (abs_persistenceLifespan_sub_le p q)

/-- Continuity of `birthPersistence` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_birthPersistence : Continuous birthPersistence :=
  lipschitzWith_birthPersistence.continuous

/-- The inverse transform `(b, p) ↦ (b, b + p)` is $2$-Lipschitz in planar $L^\infty$ `dist`. -/
theorem lipschitzWith_birthPersistenceEquiv_symm :
    LipschitzWith 2 birthPersistenceEquiv.symm := by
  refine LipschitzWith.of_dist_le_mul fun bp₁ bp₂ ↦ ?_
  rw [NNReal.coe_ofNat, prod_dist_eq, birthPersistenceEquiv_symm_apply,
    birthPersistenceEquiv_symm_apply]
  have h1 : |bp₁.1 - bp₂.1| ≤ dist bp₁ bp₂ := prod_dist_eq bp₁ bp₂ ▸ le_max_left _ _
  have h2 : |bp₁.2 - bp₂.2| ≤ dist bp₁ bp₂ := prod_dist_eq bp₁ bp₂ ▸ le_max_right _ _
  have hadd : (bp₁.1 + bp₁.2) - (bp₂.1 + bp₂.2) = (bp₁.1 - bp₂.1) + (bp₁.2 - bp₂.2) := by ring
  refine max_le (by linarith [dist_nonneg (x := bp₁) (y := bp₂)]) ?_
  rw [hadd]; exact (abs_add_le _ _).trans (by linarith)

/-- Continuity of `birthPersistenceEquiv.symm` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_birthPersistenceEquiv_symm : Continuous birthPersistenceEquiv.symm :=
  lipschitzWith_birthPersistenceEquiv_symm.continuous

end BirthPersistence

/-! ### Isotropic Gaussian kernels, ramp weights, and persistence surfaces -/

section PersistenceSurface

private lemma exp_neg_div_two_sq_le_one {r : ℝ} (hr : 0 ≤ r) (σ : ℝ) :
    Real.exp (- r / (2 * σ ^ 2)) ≤ 1 := by
  rw [Real.exp_le_one_iff, div_nonpos_iff]; right; exact ⟨neg_nonpos.mpr hr, by positivity⟩

/-- One-dimensional isotropic Gaussian kernel with mean $\mu$ and standard deviation $\sigma$. -/
noncomputable def isotropicGaussian1D (μ σ x : ℝ) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (- (x - μ) ^ 2 / (2 * σ ^ 2))

lemma isotropicGaussian1D_def (μ σ x : ℝ) : isotropicGaussian1D μ σ x =
    (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (- (x - μ) ^ 2 / (2 * σ ^ 2)) := by rfl

lemma isotropicGaussian1D_nonneg (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (x : ℝ) :
    0 ≤ isotropicGaussian1D μ σ x := by rw [isotropicGaussian1D_def]; positivity

/-- Strict positivity of `isotropicGaussian1D` for $\sigma > 0$. -/
theorem isotropicGaussian1D_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 < isotropicGaussian1D μ σ x := by rw [isotropicGaussian1D_def]; positivity

lemma isotropicGaussian1D_comm (μ x σ : ℝ) :
    isotropicGaussian1D μ σ x = isotropicGaussian1D x σ μ := by
  rw [isotropicGaussian1D_def, isotropicGaussian1D_def, ← neg_sub μ x, neg_sq]

lemma isotropicGaussian1D_sub_eq_add (μ σ t : ℝ) :
    isotropicGaussian1D μ σ (μ - t) = isotropicGaussian1D μ σ (μ + t) := by
  rw [isotropicGaussian1D_def, isotropicGaussian1D_def]; congr 2; ring

@[simp, grind =] lemma isotropicGaussian1D_self (μ σ : ℝ) :
    isotropicGaussian1D μ σ μ = 1 / (Real.sqrt (2 * Real.pi) * σ) := by
  simp [isotropicGaussian1D_def]

lemma isotropicGaussian1D_le (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (x : ℝ) :
    isotropicGaussian1D μ σ x ≤ 1 / (Real.sqrt (2 * Real.pi) * σ) := by
  rw [isotropicGaussian1D_def]
  simpa using mul_le_mul_of_nonneg_left
    (exp_neg_div_two_sq_le_one (sq_nonneg (x - μ)) σ) (by positivity)

/-- Continuity of `isotropicGaussian1D μ σ` in $x \in \mathbb{R}$. -/
theorem continuous_isotropicGaussian1D (μ σ : ℝ) : Continuous (isotropicGaussian1D μ σ) := by
  unfold isotropicGaussian1D; fun_prop

/-- Standard normal cumulative distribution function
$\Phi(z) = \int_{(-\infty, z]} \psi_{0, 1}(u)\,du$. -/
noncomputable def stdNormalCdf (z : ℝ) : ℝ := ∫ u in Set.Iic z, isotropicGaussian1D 0 1 u

lemma stdNormalCdf_def (z : ℝ) :
    stdNormalCdf z = ∫ u in Set.Iic z, isotropicGaussian1D 0 1 u := by rfl

private lemma isotropicGaussian1D_eq_inv_mul_zero_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    isotropicGaussian1D μ σ u = σ⁻¹ * isotropicGaussian1D 0 1 ((u - μ) / σ) := by
  rw [isotropicGaussian1D_def, isotropicGaussian1D_def]
  have hpre : 1 / (Real.sqrt (2 * Real.pi) * σ) = σ⁻¹ * (1 / (Real.sqrt (2 * Real.pi) * 1)) := by
    simp [one_div, mul_inv_rev]
  have hexp : -(u - μ) ^ 2 / (2 * σ ^ 2) = -((u - μ) / σ - 0) ^ 2 / (2 * 1 ^ 2) := by
    have hne : σ ≠ 0 := hσ.ne'
    field_simp; ring
  rw [hpre, hexp, mul_assoc]

/-- Global Lebesgue integrability of `isotropicGaussian1D μ σ` on $\mathbb{R}$ for $\sigma > 0$. -/
theorem integrable_isotropicGaussian1D (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    MeasureTheory.Integrable (isotropicGaussian1D μ σ) := by
  have heq : isotropicGaussian1D μ σ = fun x ↦
      (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(2 * σ ^ 2)⁻¹ * (x - μ) ^ 2) := by
    ext x; rw [isotropicGaussian1D_def]; congr 2; ring
  rw [heq]; exact ((integrable_exp_neg_mul_sq (by positivity)).comp_sub_right μ).const_mul _

/-- Unit normalization $\int_{\mathbb{R}} \psi_{\mu, \sigma}(x)\,dx = 1$ for $\sigma > 0$. -/
theorem integral_isotropicGaussian1D (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x, isotropicGaussian1D μ σ x) = 1 := by
  simp_rw [isotropicGaussian1D_def, MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * σ ^ 2))) μ]
  have hexp : (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * σ ^ 2))) =
      fun x : ℝ ↦ Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ 2) := by ext x; congr 1; ring
  have hdiv : Real.pi / (2 * σ ^ 2)⁻¹ = (2 * Real.pi) * σ ^ 2 := by rw [div_inv_eq_mul]; ring
  rw [hexp, integral_gaussian, hdiv, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (σ ^ 2),
    Real.sqrt_sq hσ.le, one_div_mul_cancel (by positivity)]

/-- Interval integral of `isotropicGaussian1D μ σ` in terms of `stdNormalCdf` for $\sigma > 0$. -/
theorem intervalIntegral_isotropicGaussian1D_eq_stdNormalCdf_sub (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (u₁ u₂ : ℝ) : ∫ u in u₁..u₂, isotropicGaussian1D μ σ u =
      stdNormalCdf ((u₂ - μ) / σ) - stdNormalCdf ((u₁ - μ) / σ) := by
  simp_rw [isotropicGaussian1D_eq_inv_mul_zero_one μ hσ, intervalIntegral.integral_const_mul]
  have hsub : (∫ u in u₁..u₂, isotropicGaussian1D 0 1 ((u - μ) / σ)) =
      σ * ∫ z in (u₁ - μ) / σ..(u₂ - μ) / σ, isotropicGaussian1D 0 1 z := by
    rw [intervalIntegral.integral_comp_sub_right (fun t ↦ isotropicGaussian1D 0 1 (t / σ)) μ,
      intervalIntegral.integral_comp_div (isotropicGaussian1D 0 1) hσ.ne', smul_eq_mul]
  rw [hsub, inv_mul_cancel_left₀ hσ.ne', ← intervalIntegral.integral_Iic_sub_Iic
    (integrable_isotropicGaussian1D 0 zero_lt_one).integrableOn
    (integrable_isotropicGaussian1D 0 zero_lt_one).integrableOn, ← stdNormalCdf_def,
    ← stdNormalCdf_def]

/-- Two-dimensional isotropic Gaussian kernel with mean $\mu \in \mathbb{R}^2$ and scale
$\sigma \in \mathbb{R}$. -/
noncomputable def isotropicGaussian2D (μ : ℝ × ℝ) (σ : ℝ) (xy : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (- ((xy.1 - μ.1) ^ 2 + (xy.2 - μ.2) ^ 2) / (2 * σ ^ 2))

lemma isotropicGaussian2D_def (μ : ℝ × ℝ) (σ : ℝ) (xy : ℝ × ℝ) :
    isotropicGaussian2D μ σ xy = (1 / (2 * Real.pi * σ ^ 2)) *
      Real.exp (- ((xy.1 - μ.1) ^ 2 + (xy.2 - μ.2) ^ 2) / (2 * σ ^ 2)) := by rfl

/-- Tensor-product factorization of `isotropicGaussian2D` into $1\mathrm{D}$ Gaussian kernels
(valid for all $\sigma \in \mathbb{R}$, in particular $\sigma > 0$). -/
theorem isotropicGaussian2D_eq_mul (μ : ℝ × ℝ) (σ : ℝ) (xy : ℝ × ℝ) :
    isotropicGaussian2D μ σ xy =
      isotropicGaussian1D μ.1 σ xy.1 * isotropicGaussian1D μ.2 σ xy.2 := by
  rw [isotropicGaussian2D_def, isotropicGaussian1D_def, isotropicGaussian1D_def]
  have hsq : Real.sqrt (2 * Real.pi) * σ * (Real.sqrt (2 * Real.pi) * σ) = 2 * Real.pi * σ ^ 2 := by
    calc Real.sqrt (2 * Real.pi) * σ * (Real.sqrt (2 * Real.pi) * σ)
        = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) * σ ^ 2 := by ring
      _ = 2 * Real.pi * σ ^ 2 := by rw [Real.mul_self_sqrt (by positivity)]
  have hexp : Real.exp (- (xy.1 - μ.1) ^ 2 / (2 * σ ^ 2)) *
        Real.exp (- (xy.2 - μ.2) ^ 2 / (2 * σ ^ 2)) =
      Real.exp (- ((xy.1 - μ.1) ^ 2 + (xy.2 - μ.2) ^ 2) / (2 * σ ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 / (2 * Real.pi * σ ^ 2)) *
        Real.exp (- ((xy.1 - μ.1) ^ 2 + (xy.2 - μ.2) ^ 2) / (2 * σ ^ 2))
      = (1 / (Real.sqrt (2 * Real.pi) * σ) * (1 / (Real.sqrt (2 * Real.pi) * σ))) *
          (Real.exp (- (xy.1 - μ.1) ^ 2 / (2 * σ ^ 2)) *
            Real.exp (- (xy.2 - μ.2) ^ 2 / (2 * σ ^ 2))) := by rw [one_div_mul_one_div, hsq, hexp]
    _ = _ := by ring

lemma isotropicGaussian2D_nonneg (μ : ℝ × ℝ) (σ : ℝ) (xy : ℝ × ℝ) :
    0 ≤ isotropicGaussian2D μ σ xy := by rw [isotropicGaussian2D_def]; positivity

/-- Strict positivity of `isotropicGaussian2D` for $\sigma > 0$. -/
theorem isotropicGaussian2D_pos (μ : ℝ × ℝ) {σ : ℝ} (hσ : 0 < σ) (xy : ℝ × ℝ) :
    0 < isotropicGaussian2D μ σ xy := by rw [isotropicGaussian2D_def]; positivity

/-- Peak evaluation `isotropicGaussian2D μ σ μ = 1 / (2 * Real.pi * σ ^ 2)`. -/
@[simp, grind =] lemma isotropicGaussian2D_self (μ : ℝ × ℝ) (σ : ℝ) :
    isotropicGaussian2D μ σ μ = 1 / (2 * Real.pi * σ ^ 2) := by simp [isotropicGaussian2D_def]

/-- Peak upper bound `isotropicGaussian2D μ σ xy ≤ 1 / (2 * Real.pi * σ ^ 2)`. -/
theorem isotropicGaussian2D_le (μ : ℝ × ℝ) (σ : ℝ) (xy : ℝ × ℝ) :
    isotropicGaussian2D μ σ xy ≤ 1 / (2 * Real.pi * σ ^ 2) := by
  rw [isotropicGaussian2D_def]
  simpa using mul_le_mul_of_nonneg_left
    (exp_neg_div_two_sq_le_one (add_nonneg (sq_nonneg _) (sq_nonneg _)) σ) (by positivity)

/-- Symmetry of `isotropicGaussian2D` in its mean $\mu$ and evaluation point $xy$. -/
theorem isotropicGaussian2D_comm (μ xy : ℝ × ℝ) (σ : ℝ) :
    isotropicGaussian2D μ σ xy = isotropicGaussian2D xy σ μ := by
  rw [isotropicGaussian2D_eq_mul, isotropicGaussian2D_eq_mul,
    isotropicGaussian1D_comm μ.1 xy.1 σ, isotropicGaussian1D_comm μ.2 xy.2 σ]

lemma isotropicGaussian2D_symm_reflect (μ : ℝ × ℝ) (σ u v : ℝ) :
    isotropicGaussian2D μ σ (μ.1 - u, μ.2 - v) = isotropicGaussian2D μ σ (μ.1 + u, μ.2 + v) := by
  rw [isotropicGaussian2D_eq_mul, isotropicGaussian2D_eq_mul,
    isotropicGaussian1D_sub_eq_add μ.1 σ u, isotropicGaussian1D_sub_eq_add μ.2 σ v]

/-- Continuity of `isotropicGaussian2D μ σ` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_isotropicGaussian2D (μ : ℝ × ℝ) (σ : ℝ) :
    Continuous (isotropicGaussian2D μ σ) := by
  have heq : isotropicGaussian2D μ σ =
      fun xy ↦ isotropicGaussian1D μ.1 σ xy.1 * isotropicGaussian1D μ.2 σ xy.2 :=
    funext (isotropicGaussian2D_eq_mul μ σ)
  rw [heq]
  exact ((continuous_isotropicGaussian1D μ.1 σ).comp continuous_fst).mul
    ((continuous_isotropicGaussian1D μ.2 σ).comp continuous_snd)

/-- Iterated rectangle integral factorization for `isotropicGaussian2D` (valid for all
$\sigma \in \mathbb{R}$, in particular $\sigma > 0$). -/
theorem intervalIntegral_isotropicGaussian2D (μ : ℝ × ℝ) (σ x₁ x₂ y₁ y₂ : ℝ) :
    ∫ x in x₁..x₂, ∫ y in y₁..y₂, isotropicGaussian2D μ σ (x, y) =
      (∫ x in x₁..x₂, isotropicGaussian1D μ.1 σ x) *
        (∫ y in y₁..y₂, isotropicGaussian1D μ.2 σ y) := by
  simp_rw [isotropicGaussian2D_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]

/-- Global Lebesgue integrability of `isotropicGaussian2D μ σ` on $\mathbb{R} \times \mathbb{R}$
for $\sigma > 0$. -/
theorem integrable_isotropicGaussian2D (μ : ℝ × ℝ) {σ : ℝ} (hσ : 0 < σ) :
    MeasureTheory.Integrable (isotropicGaussian2D μ σ) := by
  rw [funext (isotropicGaussian2D_eq_mul μ σ)]
  exact (integrable_isotropicGaussian1D μ.1 hσ).smul_prod (integrable_isotropicGaussian1D μ.2 hσ)

/-- Unit normalization $\int_{\mathbb{R}^2} \phi_{\mu, \sigma}(x, y)\,dx\,dy = 1$ for
$\sigma > 0$. -/
theorem integral_isotropicGaussian2D (μ : ℝ × ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ xy, isotropicGaussian2D μ σ xy) = 1 := by
  simp_rw [isotropicGaussian2D_eq_mul]
  exact (MeasureTheory.integral_prod_mul (isotropicGaussian1D μ.1 σ)
    (isotropicGaussian1D μ.2 σ)).trans (by
      rw [integral_isotropicGaussian1D μ.1 hσ, integral_isotropicGaussian1D μ.2 hσ, mul_one])

/-- Piecewise-linear persistence ramp weight vanishing for $p \le 0$, equal to $p / p_{\max}$
on $(0, p_{\max})$, and equal to $1$ for $p \ge p_{\max}$. -/
noncomputable def persistenceRampWeight (pMax p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else if p < pMax then p / pMax else 1

lemma persistenceRampWeight_def (pMax p : ℝ) :
    persistenceRampWeight pMax p = if p ≤ 0 then 0 else if p < pMax then p / pMax else 1 := by rfl

/-- `persistenceRampWeight` vanishes for all $p \le 0$. -/
@[simp, grind =] lemma persistenceRampWeight_of_nonpos (pMax : ℝ) {p : ℝ} (hp : p ≤ 0) :
    persistenceRampWeight pMax p = 0 := by rw [persistenceRampWeight_def, ite_eq_left hp]

/-- Evaluation of `persistenceRampWeight` on the linear ramp $(0, p_{\max})$. -/
@[simp, grind =] lemma persistenceRampWeight_of_mem_Ioo {pMax p : ℝ} (hp0 : 0 < p)
    (hpMax : p < pMax) : persistenceRampWeight pMax p = p / pMax := by
  rw [persistenceRampWeight_def, ite_eq_right (not_le.mpr hp0), ite_eq_left hpMax]

/-- Saturation of `persistenceRampWeight` at $1$ for $p \ge p_{\max}$ when $p_{\max} > 0$. -/
@[simp, grind =] lemma persistenceRampWeight_of_le {pMax p : ℝ} (hpMax : 0 < pMax)
    (hp : pMax ≤ p) : persistenceRampWeight pMax p = 1 := by
  rw [persistenceRampWeight_def, ite_eq_right (not_le.mpr (hpMax.trans_le hp)),
    ite_eq_right (not_lt.mpr hp)]

/-- Min–max identity `persistenceRampWeight pMax p = max 0 (min 1 (p / pMax))` for
$p_{\max} > 0$. -/
theorem persistenceRampWeight_eq_max_min {pMax : ℝ} (hpMax : 0 < pMax) (p : ℝ) :
    persistenceRampWeight pMax p = max 0 (min 1 (p / pMax)) := by
  rcases le_or_gt p 0 with hp0 | hp0
  · rw [persistenceRampWeight_of_nonpos pMax hp0]
    have hdiv : p / pMax ≤ 0 := div_nonpos_of_nonpos_of_nonneg hp0 hpMax.le
    rw [min_eq_right (hdiv.trans zero_le_one), max_eq_left hdiv]
  · rcases lt_or_ge p pMax with hlt | hge
    · rw [persistenceRampWeight_of_mem_Ioo hp0 hlt, min_eq_right ((div_le_one hpMax).mpr hlt.le),
        max_eq_right (div_nonneg hp0.le hpMax.le)]
    · rw [persistenceRampWeight_of_le hpMax hge, min_eq_left ((one_le_div hpMax).mpr hge),
        max_eq_right zero_le_one]

/-- Nonnegativity of `persistenceRampWeight` for all $p_{\max}, p \in \mathbb{R}$. -/
lemma persistenceRampWeight_nonneg (pMax p : ℝ) : 0 ≤ persistenceRampWeight pMax p := by
  rw [persistenceRampWeight_def]; split_ifs with hp0 hlt
  · exact le_rfl
  · exact div_nonneg (lt_of_not_ge hp0).le ((lt_of_not_ge hp0).trans hlt).le
  · exact zero_le_one

/-- Upper bound `persistenceRampWeight pMax p ≤ 1` for all $p_{\max}, p \in \mathbb{R}$. -/
lemma persistenceRampWeight_le_one (pMax p : ℝ) : persistenceRampWeight pMax p ≤ 1 := by
  rw [persistenceRampWeight_def]; split_ifs with hp0 hlt
  · exact zero_le_one
  · exact (div_le_one ((lt_of_not_ge hp0).trans hlt)).mpr hlt.le
  · exact le_rfl

/-- Strict positivity of `persistenceRampWeight pMax p` when $p_{\max} > 0$ and $p > 0$. -/
lemma persistenceRampWeight_pos_of_pos {pMax p : ℝ} (hpMax : 0 < pMax) (hp : 0 < p) :
    0 < persistenceRampWeight pMax p := by
  rcases lt_or_ge p pMax with hlt | hge
  · rw [persistenceRampWeight_of_mem_Ioo hp hlt]; exact div_pos hp hpMax
  · rw [persistenceRampWeight_of_le hpMax hge]; exact zero_lt_one

/-- Monotonicity of `persistenceRampWeight pMax` when $p_{\max} > 0$. -/
theorem monotone_persistenceRampWeight {pMax : ℝ} (hpMax : 0 < pMax) :
    Monotone (persistenceRampWeight pMax) := fun p q hpq ↦ by
  rw [persistenceRampWeight_eq_max_min hpMax p, persistenceRampWeight_eq_max_min hpMax q]
  exact max_le_max_left 0 (min_le_min_left 1 (div_le_div_of_nonneg_right hpq hpMax.le))

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs a b 0

private lemma abs_min_one_sub_le (a b : ℝ) : |min 1 a - min 1 b| ≤ |a - b| := by
  simpa using abs_min_sub_min_le_max 1 a 1 b

/-- Lipschitz continuity of `persistenceRampWeight pMax` with constant
`Real.toNNReal (1 / pMax)` for $p_{\max} > 0$. -/
theorem lipschitzWith_persistenceRampWeight {pMax : ℝ} (hpMax : 0 < pMax) :
    LipschitzWith (Real.toNNReal (1 / pMax)) (persistenceRampWeight pMax) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq,
    persistenceRampWeight_eq_max_min hpMax p, persistenceRampWeight_eq_max_min hpMax q]
  refine (abs_max_zero_sub_le _ _).trans ((abs_min_one_sub_le _ _).trans ?_)
  rw [← sub_div, abs_div, abs_of_pos hpMax, one_div_mul_eq_div]

/-- Explicit `(1 / pMax)`-Lipschitz bound for `persistenceRampWeight pMax` when $p_{\max} > 0$. -/
theorem abs_persistenceRampWeight_sub_le {pMax : ℝ} (hpMax : 0 < pMax) (p q : ℝ) :
    |persistenceRampWeight pMax p - persistenceRampWeight pMax q| ≤ (1 / pMax) * |p - q| := by
  have h := (lipschitzWith_persistenceRampWeight hpMax).dist_le_mul p q
  rwa [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h

/-- Continuity of `persistenceRampWeight pMax` on $\mathbb{R}$ for $p_{\max} > 0$. -/
theorem continuous_persistenceRampWeight {pMax : ℝ} (hpMax : 0 < pMax) :
    Continuous (persistenceRampWeight pMax) :=
  (lipschitzWith_persistenceRampWeight hpMax).continuous

/-- Adams et al. persistence surface of a finite planar diagram $D : \iota \to \mathbb{R}^2$. -/
noncomputable def persistenceSurface [Fintype ι] (σ pMax : ℝ) (D : ι → ℝ × ℝ)
    (xy : ℝ × ℝ) : ℝ :=
  ∑ i, persistenceRampWeight pMax ((D i).2 - (D i).1) *
    isotropicGaussian2D (birthPersistence (D i)) σ xy

lemma persistenceSurface_def [Fintype ι] (σ pMax : ℝ) (D : ι → ℝ × ℝ) (xy : ℝ × ℝ) :
    persistenceSurface σ pMax D xy = ∑ i, persistenceRampWeight pMax ((D i).2 - (D i).1) *
      isotropicGaussian2D (birthPersistence (D i)) σ xy := by rfl

@[simp, grind =] lemma persistenceSurface_of_isEmpty [Fintype ι] [IsEmpty ι] (σ pMax : ℝ)
    (D : ι → ℝ × ℝ) (xy : ℝ × ℝ) : persistenceSurface σ pMax D xy = 0 := by
  simp [persistenceSurface_def]

/-- Reindexing invariance of `persistenceSurface` along $e : \kappa \simeq \iota$. -/
theorem persistenceSurface_comp_equiv [Fintype ι] [Fintype κ] (σ pMax : ℝ)
    (D : ι → ℝ × ℝ) (e : κ ≃ ι) (xy : ℝ × ℝ) :
    persistenceSurface σ pMax (D ∘ e) xy = persistenceSurface σ pMax D xy := by
  simp only [persistenceSurface_def, Function.comp_apply]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Additivity of `persistenceSurface` under disjoint union `Sum.elim`. -/
theorem persistenceSurface_sumElim [Fintype ι] [Fintype κ] (σ pMax : ℝ)
    (D₁ : ι → ℝ × ℝ) (D₂ : κ → ℝ × ℝ) (xy : ℝ × ℝ) :
    persistenceSurface σ pMax (Sum.elim D₁ D₂) xy =
      persistenceSurface σ pMax D₁ xy + persistenceSurface σ pMax D₂ xy := by
  simp only [persistenceSurface_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- Unconditional diagonal invariance of `persistenceSurface` for all $\sigma, p_{\max}$. -/
theorem persistenceSurface_sumElim_diagonal_right [Fintype ι] [Fintype κ] (σ pMax : ℝ)
    (D : ι → ℝ × ℝ) {ΔK : κ → ℝ × ℝ} (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) (xy : ℝ × ℝ) :
    persistenceSurface σ pMax (Sum.elim D ΔK) xy = persistenceSurface σ pMax D xy := by
  rw [persistenceSurface_sumElim]
  have hzero : persistenceSurface σ pMax ΔK xy = 0 := Finset.sum_eq_zero fun k _ ↦ by
    have hk : (ΔK k).1 = (ΔK k).2 := hΔ k
    rw [hk, sub_self, persistenceRampWeight_of_nonpos _ le_rfl, zero_mul]
  rw [hzero, add_zero]

/-- Nonnegativity of `persistenceSurface` for $\sigma > 0$ and $p_{\max} > 0$. -/
theorem persistenceSurface_nonneg [Fintype ι] {σ pMax : ℝ} (hσ : 0 < σ) (hpMax : 0 < pMax)
    (D : ι → ℝ × ℝ) (xy : ℝ × ℝ) : 0 ≤ persistenceSurface σ pMax D xy := by
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (isotropicGaussian2D_pos _ hσ xy).le
  rw [persistenceRampWeight_eq_max_min hpMax]; exact le_max_left _ _

/-- Strict positivity of `persistenceSurface` when $\sigma > 0$, $p_{\max} > 0$, and at least one
point lies strictly above the diagonal. -/
theorem persistenceSurface_pos [Fintype ι] {σ pMax : ℝ} (hσ : 0 < σ) (hpMax : 0 < pMax)
    {D : ι → ℝ × ℝ} (hne : ∃ i, (D i).1 < (D i).2) (xy : ℝ × ℝ) :
    0 < persistenceSurface σ pMax D xy := by
  obtain ⟨i₀, hi₀⟩ := hne; rw [persistenceSurface_def]
  exact (mul_pos (persistenceRampWeight_pos_of_pos hpMax (sub_pos.mpr hi₀))
    (isotropicGaussian2D_pos _ hσ xy)).trans_le (Finset.single_le_sum (fun j _ ↦ mul_nonneg
      (persistenceRampWeight_nonneg pMax ((D j).2 - (D j).1))
      (isotropicGaussian2D_pos _ hσ xy).le) (Finset.mem_univ i₀))

/-- Continuity of `persistenceSurface σ pMax D` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_persistenceSurface [Fintype ι] (σ pMax : ℝ) (D : ι → ℝ × ℝ) :
    Continuous (persistenceSurface σ pMax D) :=
  continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (continuous_isotropicGaussian2D (birthPersistence (D i)) σ)

/-- Integrability of `persistenceSurface σ pMax D` on any compact rectangle
`Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂`. -/
theorem integrableOn_persistenceSurface_Icc_prod [Fintype ι] (σ pMax : ℝ) (D : ι → ℝ × ℝ)
    (x₁ x₂ y₁ y₂ : ℝ) : MeasureTheory.IntegrableOn (persistenceSurface σ pMax D)
      (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) :=
  (continuous_persistenceSurface σ pMax D).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

/-- Iterated pixel-rectangle integral decomposition of `persistenceSurface` into weighted
products of $1\mathrm{D}$ Gaussian integrals (valid for all $\sigma, p_{\max}$, in particular
$\sigma > 0$). -/
theorem intervalIntegral_persistenceSurface [Fintype ι] (σ pMax : ℝ) (D : ι → ℝ × ℝ)
    (x₁ x₂ y₁ y₂ : ℝ) :
    ∫ x in x₁..x₂, ∫ y in y₁..y₂, persistenceSurface σ pMax D (x, y) =
      ∑ i, persistenceRampWeight pMax ((D i).2 - (D i).1) *
        (∫ x in x₁..x₂, isotropicGaussian1D (D i).1 σ x) *
        (∫ y in y₁..y₂, isotropicGaussian1D ((D i).2 - (D i).1) σ y) := by
  have hinner (x : ℝ) : (∫ y in y₁..y₂, persistenceSurface σ pMax D (x, y)) =
      ∑ i, persistenceRampWeight pMax ((D i).2 - (D i).1) * isotropicGaussian1D (D i).1 σ x *
        ∫ y in y₁..y₂, isotropicGaussian1D ((D i).2 - (D i).1) σ y := by
    simp only [persistenceSurface_def]; rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [intervalIntegral.integral_const_mul, isotropicGaussian2D_eq_mul,
        intervalIntegral.integral_const_mul, birthPersistence_fst, birthPersistence_snd, mul_assoc]
    · intro i _
      exact (continuous_const.mul ((continuous_isotropicGaussian2D (birthPersistence (D i)) σ).comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable y₁ y₂
  simp_rw [hinner]; rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  · intro i _; exact (((continuous_const.mul (continuous_isotropicGaussian1D (D i).1 σ)).mul
      continuous_const).intervalIntegrable x₁ x₂)

/-- Global Lebesgue integrability of `persistenceSurface σ pMax D` on $\mathbb{R} \times \mathbb{R}$
for $\sigma > 0$. -/
theorem integrable_persistenceSurface [Fintype ι] {σ : ℝ} (hσ : 0 < σ) (pMax : ℝ)
    (D : ι → ℝ × ℝ) : MeasureTheory.Integrable (persistenceSurface σ pMax D) :=
  MeasureTheory.integrable_finsetSum _ fun i _ ↦
    (integrable_isotropicGaussian2D (birthPersistence (D i)) hσ).const_mul _

/-- Total planar integral of `persistenceSurface σ pMax D` over $\mathbb{R} \times \mathbb{R}$ for
$\sigma > 0$, equal to the sum of ramp weights $\sum_i w_{p_{\max}}(d_i - b_i)$. -/
theorem integral_persistenceSurface [Fintype ι] {σ : ℝ} (hσ : 0 < σ) (pMax : ℝ)
    (D : ι → ℝ × ℝ) : (∫ xy, persistenceSurface σ pMax D xy) =
      ∑ i, persistenceRampWeight pMax ((D i).2 - (D i).1) := by
  simp_rw [persistenceSurface_def]
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
    (integrable_isotropicGaussian2D (birthPersistence (D i)) hσ).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, integral_isotropicGaussian2D _ hσ, mul_one]

namespace PlanarDiagramSpace

/-- Persistence surface descended canonically to `PlanarDiagramSpace`. -/
noncomputable def persistenceSurface (σ pMax : ℝ) : PlanarDiagramSpace → (ℝ × ℝ) → ℝ :=
  Quotient.lift
    (fun R : RawPlanarDiagram ↦ PaperLib.AlgebraicTopology.persistenceSurface σ pMax R.2)
    fun R₁ R₂ h ↦ funext fun xy ↦ by
      exact sum_eq_of_offDiagMultiset_eq
        (fun p ↦ persistenceRampWeight pMax (p.2 - p.1) *
          isotropicGaussian2D (birthPersistence p) σ xy)
        (fun p hp ↦ by rw [hp, sub_self, persistenceRampWeight_of_nonpos _ le_rfl, zero_mul])
        ((planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq R₁.2 R₂.2).mp h)

/-- Evaluation of `PlanarDiagramSpace.persistenceSurface` on `ofFamily D`. -/
@[simp, grind =] theorem persistenceSurface_ofFamily [Fintype ι] (σ pMax : ℝ)
    (D : ι → ℝ × ℝ) (xy : ℝ × ℝ) :
    persistenceSurface σ pMax (_root_.AlgebraicTopology.PlanarDiagramSpace.ofFamily D) xy =
      PaperLib.AlgebraicTopology.persistenceSurface σ pMax D xy :=
  PaperLib.AlgebraicTopology.persistenceSurface_comp_equiv σ pMax D (Fintype.equivFin ι).symm xy

/-- Nonnegativity of `PlanarDiagramSpace.persistenceSurface` for $\sigma > 0$, $p_{\max} > 0$. -/
theorem persistenceSurface_nonneg {σ pMax : ℝ} (hσ : 0 < σ) (hpMax : 0 < pMax)
    (X : PlanarDiagramSpace) (xy : ℝ × ℝ) : 0 ≤ persistenceSurface σ pMax X xy := by
  obtain ⟨_, D, rfl⟩ := exists_ofFamily_eq X
  rw [persistenceSurface_ofFamily]
  exact PaperLib.AlgebraicTopology.persistenceSurface_nonneg hσ hpMax D xy

/-- Continuity of `PlanarDiagramSpace.persistenceSurface σ pMax X` on $\mathbb{R}^2$. -/
theorem continuous_persistenceSurface (σ pMax : ℝ) (X : PlanarDiagramSpace) :
    Continuous (persistenceSurface σ pMax X) := by
  obtain ⟨_, D, rfl⟩ := exists_ofFamily_eq X
  rw [funext (persistenceSurface_ofFamily σ pMax D)]
  exact PaperLib.AlgebraicTopology.continuous_persistenceSurface σ pMax D

end PlanarDiagramSpace

end PersistenceSurface

/-! ### Persistence blocks, half-plane characterizations, and exact rectangle integrals -/

section PersistenceBlock

/-- Persistence block box $E_\tau(b, p) = [b - \tau p, b + \tau p] \times [p - \tau p, p + \tau p]$
in birth–persistence coordinates `bp = (b, p)`. -/
def persistenceBlockBox (τ : ℝ) (bp : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (bp.1 - τ * bp.2) (bp.1 + τ * bp.2) ×ˢ Set.Icc (bp.2 - τ * bp.2) (bp.2 + τ * bp.2)

lemma persistenceBlockBox_def (τ : ℝ) (bp : ℝ × ℝ) :
    persistenceBlockBox τ bp = Set.Icc (bp.1 - τ * bp.2) (bp.1 + τ * bp.2) ×ˢ
      Set.Icc (bp.2 - τ * bp.2) (bp.2 + τ * bp.2) := by rfl

@[grind =] lemma mem_persistenceBlockBox_iff {τ : ℝ} {bp xy : ℝ × ℝ} :
    xy ∈ persistenceBlockBox τ bp ↔ bp.1 - τ * bp.2 ≤ xy.1 ∧ xy.1 ≤ bp.1 + τ * bp.2 ∧
      bp.2 - τ * bp.2 ≤ xy.2 ∧ xy.2 ≤ bp.2 + τ * bp.2 := by
  rw [persistenceBlockBox_def, Set.mem_prod, Set.mem_Icc, Set.mem_Icc, and_assoc]

/-- Side-length formulation of `persistenceBlockBox τ bp` with $\lambda = 2\tau p$. -/
lemma persistenceBlockBox_eq_halfWidth (τ : ℝ) (bp : ℝ × ℝ) :
    persistenceBlockBox τ bp =
      Set.Icc (bp.1 - (2 * τ * bp.2) / 2) (bp.1 + (2 * τ * bp.2) / 2) ×ˢ
        Set.Icc (bp.2 - (2 * τ * bp.2) / 2) (bp.2 + (2 * τ * bp.2) / 2) := by
  have hhalf : 2 * τ * bp.2 / 2 = τ * bp.2 := by ring
  rw [persistenceBlockBox_def, hhalf]

@[simp, grind =] lemma persistenceBlockBox_of_snd_eq_zero (τ b : ℝ) :
    persistenceBlockBox τ (b, 0) = {(b, 0)} := by
  ext xy; simp only [mem_persistenceBlockBox_iff, mul_zero, sub_zero, add_zero,
    Set.mem_singleton_iff, Prod.ext_iff]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨le_antisymm h2 h1, le_antisymm h4 h3⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩⟩

lemma measurableSet_persistenceBlockBox (τ : ℝ) (bp : ℝ × ℝ) :
    MeasurableSet (persistenceBlockBox τ bp) := measurableSet_Icc.prod measurableSet_Icc

/-- Sharp upper-half-plane containment: for `bp.2 > 0` and `τ ≥ 0`, every point of
`persistenceBlockBox τ bp` satisfies `0 ≤ xy.2` iff `τ ≤ 1`. -/
theorem forall_mem_persistenceBlockBox_snd_nonneg_iff {τ : ℝ} {bp : ℝ × ℝ}
    (hτ : 0 ≤ τ) (hbp : 0 < bp.2) :
    (∀ xy ∈ persistenceBlockBox τ bp, 0 ≤ xy.2) ↔ τ ≤ 1 := by
  constructor
  · intro h
    have hnonneg : 0 ≤ τ * bp.2 := mul_nonneg hτ hbp.le
    have hbot : (bp.1, bp.2 - τ * bp.2) ∈ persistenceBlockBox τ bp := by
      rw [mem_persistenceBlockBox_iff]; exact ⟨by linarith, by linarith, le_rfl, by linarith⟩
    exact (mul_le_iff_le_one_left hbp).mp (by linarith [h _ hbot])
  · intro hle xy hxy; rw [mem_persistenceBlockBox_iff] at hxy
    linarith [hxy.2.2.1, mul_le_of_le_one_left hbp.le hle]

/-- Sharp open-upper-half-plane containment: for `bp.2 > 0` and `τ ≥ 0`, every point of
`persistenceBlockBox τ bp` satisfies `0 < xy.2` iff `τ < 1`. -/
theorem forall_mem_persistenceBlockBox_snd_pos_iff {τ : ℝ} {bp : ℝ × ℝ}
    (hτ : 0 ≤ τ) (hbp : 0 < bp.2) :
    (∀ xy ∈ persistenceBlockBox τ bp, 0 < xy.2) ↔ τ < 1 := by
  constructor
  · intro h
    have hnonneg : 0 ≤ τ * bp.2 := mul_nonneg hτ hbp.le
    have hbot : (bp.1, bp.2 - τ * bp.2) ∈ persistenceBlockBox τ bp := by
      rw [mem_persistenceBlockBox_iff]; exact ⟨by linarith, by linarith, le_rfl, by linarith⟩
    exact (mul_lt_iff_lt_one_left hbp).mp (by linarith [h _ hbot])
  · intro hlt xy hxy; rw [mem_persistenceBlockBox_iff] at hxy
    linarith [hxy.2.2.1, mul_lt_of_lt_one_left hbp hlt]

/-- Any point `xy` with `0 < xy.2` lies outside `persistenceBlockBox τ (birthPersistence p)`
whenever $p \in \mathrm{diagonal}\,\mathbb{R}$ (in particular for all $\tau \in [0, 1]$). -/
lemma not_mem_persistenceBlockBox_birthPersistence_of_mem_diagonal (τ : ℝ)
    {p xy : ℝ × ℝ} (hp : p ∈ Set.diagonal ℝ) (hxy : 0 < xy.2) :
    xy ∉ persistenceBlockBox τ (birthPersistence p) := by
  intro hmem; rw [mem_persistenceBlockBox_iff, birthPersistence_mem_diagonal_iff.mp hp] at hmem
  linarith [hmem.2.2.2]

/-- For any `xy` with `xy.2 ≠ 0`, the indicator of `persistenceBlockBox τ (b, 0)` vanishes. -/
theorem indicator_persistenceBlockBox_zero_eq_zero_of_snd_ne_zero (τ b : ℝ) {xy : ℝ × ℝ}
    (hxy : xy.2 ≠ 0) :
    (persistenceBlockBox τ (b, 0)).indicator (fun _ ↦ (1 : ℝ)) xy = 0 := by
  rw [persistenceBlockBox_of_snd_eq_zero]
  exact Set.indicator_of_notMem (fun h ↦ hxy (congrArg Prod.snd h)) _

/-- Chan–Islambekov–Luchinsky–Sanders persistence block summary of a finite planar diagram. -/
noncomputable def persistenceBlock [Fintype ι] (τ : ℝ) (D : ι → ℝ × ℝ) (xy : ℝ × ℝ) : ℝ :=
  ∑ i, (persistenceBlockBox τ (birthPersistence (D i))).indicator (fun _ ↦ (1 : ℝ)) xy

lemma persistenceBlock_def [Fintype ι] (τ : ℝ) (D : ι → ℝ × ℝ) (xy : ℝ × ℝ) :
    persistenceBlock τ D xy = ∑ i,
      (persistenceBlockBox τ (birthPersistence (D i))).indicator (fun _ ↦ (1 : ℝ)) xy := by rfl

@[simp, grind =] lemma persistenceBlock_of_isEmpty [Fintype ι] [IsEmpty ι] (τ : ℝ)
    (D : ι → ℝ × ℝ) (xy : ℝ × ℝ) : persistenceBlock τ D xy = 0 := by simp [persistenceBlock_def]

/-- Reindexing invariance of `persistenceBlock` along $e : \kappa \simeq \iota$. -/
theorem persistenceBlock_comp_equiv [Fintype ι] [Fintype κ] (τ : ℝ) (D : ι → ℝ × ℝ)
    (e : κ ≃ ι) (xy : ℝ × ℝ) : persistenceBlock τ (D ∘ e) xy = persistenceBlock τ D xy := by
  simp only [persistenceBlock_def, Function.comp_apply]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

lemma persistenceBlock_nonneg [Fintype ι] (τ : ℝ) (D : ι → ℝ × ℝ) (xy : ℝ × ℝ) :
    0 ≤ persistenceBlock τ D xy := by
  rw [persistenceBlock_def]
  exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- Additivity of `persistenceBlock` under disjoint union `Sum.elim`. -/
theorem persistenceBlock_sumElim [Fintype ι] [Fintype κ] (τ : ℝ)
    (D₁ : ι → ℝ × ℝ) (D₂ : κ → ℝ × ℝ) (xy : ℝ × ℝ) :
    persistenceBlock τ (Sum.elim D₁ D₂) xy =
      persistenceBlock τ D₁ xy + persistenceBlock τ D₂ xy := by
  simp only [persistenceBlock_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- On `0 < xy.2`, appending any family of diagonal points leaves `persistenceBlock τ`
unchanged. -/
theorem persistenceBlock_sumElim_diagonal_right [Fintype ι] [Fintype κ] (τ : ℝ)
    (D : ι → ℝ × ℝ) {ΔK : κ → ℝ × ℝ} (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ)
    {xy : ℝ × ℝ} (hxy : 0 < xy.2) :
    persistenceBlock τ (Sum.elim D ΔK) xy = persistenceBlock τ D xy := by
  rw [persistenceBlock_sumElim]
  have hzero : persistenceBlock τ ΔK xy = 0 := by
    rw [persistenceBlock_def]; refine Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem
      (not_mem_persistenceBlockBox_birthPersistence_of_mem_diagonal τ (hΔ k) hxy) _
  rw [hzero, add_zero]

/-- Contrast on $y = 0$: a raw diagonal point `(b, b)` contributes `1` to `persistenceBlock τ`
at `(b, 0)`. -/
theorem persistenceBlock_diagonal_eval_zero (τ b : ℝ) :
    persistenceBlock τ (fun _ : Fin 1 ↦ (b, b)) (b, 0) = 1 := by
  rw [persistenceBlock_def, Fintype.sum_unique]
  have hbp : birthPersistence (b, b) = (b, 0) := by ext <;> simp [birthPersistence_def]
  rw [hbp, persistenceBlockBox_of_snd_eq_zero, Set.indicator_of_mem (Set.mem_singleton _)]

/-- Appending a diagonal point `(b, b)` increases raw `persistenceBlock τ D (b, 0)` by `1`. -/
theorem persistenceBlock_sumElim_diagonal_eval_zero [Fintype ι] (τ : ℝ) (D : ι → ℝ × ℝ) (b : ℝ) :
    persistenceBlock τ (Sum.elim D (fun _ : Fin 1 ↦ (b, b))) (b, 0) =
      persistenceBlock τ D (b, 0) + 1 := by
  rw [persistenceBlock_sumElim, persistenceBlock_diagonal_eval_zero]

private lemma prod_indicator_one {α β : Type*} (S : Set α) (T : Set β) (x : α) (y : β) :
    (S ×ˢ T).indicator (fun _ ↦ (1 : ℝ)) (x, y) =
      S.indicator (fun _ ↦ (1 : ℝ)) x * T.indicator (fun _ ↦ (1 : ℝ)) y := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;> simp [hx, hy]

private lemma intervalIntegral_indicator_Icc {a b : ℝ} (hab : a ≤ b) (u v : ℝ) :
    ∫ x in a..b, (Set.Icc u v).indicator (fun _ ↦ (1 : ℝ)) x = max 0 (min b v - max a u) := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_indicator measurableSet_Icc,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def]
  have hae : Set.Ioc a b ∩ Set.Icc u v =ᵐ[MeasureTheory.volume] Set.Ioc (max a u) (min b v) := by
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume u] with x hx
    exact ⟨fun ⟨⟨hax, hxb⟩, hux, hxv⟩ ↦
      ⟨max_lt hax (lt_of_le_of_ne hux hx.symm), le_min hxb hxv⟩,
      fun ⟨hmax, hmin⟩ ↦ ⟨⟨(le_max_left a u).trans_lt hmax, hmin.trans (min_le_left b v)⟩,
        (le_max_right a u).trans hmax.le, hmin.trans (min_le_right b v)⟩⟩
  rw [MeasureTheory.measure_congr hae, Real.volume_Ioc, ENNReal.toReal_ofReal', max_comm]

/-- Integrability of the indicator of `persistenceBlockBox τ bp` on any compact rectangle
`Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂`. -/
theorem integrableOn_indicator_persistenceBlockBox (τ : ℝ) (bp : ℝ × ℝ) (x₁ x₂ y₁ y₂ : ℝ) :
    MeasureTheory.IntegrableOn ((persistenceBlockBox τ bp).indicator fun _ ↦ (1 : ℝ))
      (Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂) :=
  ((continuousOn_const (c := (1 : ℝ))).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).indicator (measurableSet_persistenceBlockBox τ bp)

/-- Exact $2\mathrm{D}$ rectangle integral of a single persistence block indicator over
$[x_1, x_2] \times [y_1, y_2]$ with $x_1 \le x_2$ and $y_1 \le y_2$. -/
theorem intervalIntegral_persistenceBlockBox {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (τ : ℝ) (bp : ℝ × ℝ) :
    ∫ x in x₁..x₂, ∫ y in y₁..y₂, (persistenceBlockBox τ bp).indicator (fun _ ↦ (1 : ℝ)) (x, y) =
      max 0 (min x₂ (bp.1 + τ * bp.2) - max x₁ (bp.1 - τ * bp.2)) *
        max 0 (min y₂ (bp.2 + τ * bp.2) - max y₁ (bp.2 - τ * bp.2)) := by
  simp_rw [persistenceBlockBox_def, prod_indicator_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]
  rw [intervalIntegral_indicator_Icc hx, intervalIntegral_indicator_Icc hy]

/-- Specialization of `intervalIntegral_persistenceBlockBox` on an enclosing rectangle
$[x_1, x_2] \times [y_1, y_2]$ when $\tau \ge 0$ and $p \ge 0$, yielding $4\tau^2 p^2$. -/
theorem intervalIntegral_persistenceBlockBox_of_subset {x₁ x₂ y₁ y₂ τ : ℝ} {bp : ℝ × ℝ}
    (hτ : 0 ≤ τ) (hbp : 0 ≤ bp.2) (hx₁ : x₁ ≤ bp.1 - τ * bp.2) (hx₂ : bp.1 + τ * bp.2 ≤ x₂)
    (hy₁ : y₁ ≤ bp.2 - τ * bp.2) (hy₂ : bp.2 + τ * bp.2 ≤ y₂) :
    ∫ x in x₁..x₂, ∫ y in y₁..y₂, (persistenceBlockBox τ bp).indicator (fun _ ↦ (1 : ℝ)) (x, y) =
      4 * τ ^ 2 * bp.2 ^ 2 := by
  have hmul : 0 ≤ τ * bp.2 := mul_nonneg hτ hbp
  have hx : x₁ ≤ x₂ := by linarith
  have hy : y₁ ≤ y₂ := by linarith
  rw [intervalIntegral_persistenceBlockBox hx hy, min_eq_right hx₂, max_eq_right hx₁,
    min_eq_right hy₂, max_eq_right hy₁, max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- Any diagonal point $p \in \mathrm{diagonal}\,\mathbb{R}$ has zero $2\mathrm{D}$ integral for
`persistenceBlockBox τ (birthPersistence p)` over every rectangle $[x_1, x_2] \times [y_1, y_2]$. -/
theorem intervalIntegral_persistenceBlockBox_diagonal (x₁ x₂ y₁ y₂ τ : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ Set.diagonal ℝ) :
    ∫ x in x₁..x₂, ∫ y in y₁..y₂,
        (persistenceBlockBox τ (birthPersistence p)).indicator (fun _ ↦ (1 : ℝ)) (x, y) = 0 := by
  have hp0 : (birthPersistence p).2 = 0 := birthPersistence_mem_diagonal_iff.mp hp
  have hinner (x : ℝ) :
      ∫ y in y₁..y₂,
          (persistenceBlockBox τ (birthPersistence p)).indicator (fun _ ↦ (1 : ℝ)) (x, y) = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (0 : ℝ)] with y hy _
    refine Set.indicator_of_notMem (fun hmem ↦ hy ?_) _
    rw [mem_persistenceBlockBox_iff, hp0] at hmem; linarith [hmem.2.2.1, hmem.2.2.2]
  simp_rw [hinner, intervalIntegral.integral_zero]

private lemma intervalIntegrable_indicator_Icc (a b u v : ℝ) :
    IntervalIntegrable ((Set.Icc u v).indicator (fun _ ↦ (1 : ℝ))) MeasureTheory.volume a b :=
  ⟨(intervalIntegrable_const (c := (1 : ℝ)) (a := a) (b := b)).1.indicator measurableSet_Icc,
   (intervalIntegrable_const (c := (1 : ℝ)) (a := a) (b := b)).2.indicator measurableSet_Icc⟩

/-- Appending any family of diagonal points leaves the $2\mathrm{D}$ rectangle integral of
`persistenceBlock τ` unchanged. -/
theorem intervalIntegral_persistenceBlock_sumElim_diagonal_right [Fintype ι] [Fintype κ]
    (x₁ x₂ y₁ y₂ τ : ℝ) (D : ι → ℝ × ℝ) {ΔK : κ → ℝ × ℝ} (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) :
    ∫ x in x₁..x₂, ∫ y in y₁..y₂, persistenceBlock τ (Sum.elim D ΔK) (x, y) =
      ∫ x in x₁..x₂, ∫ y in y₁..y₂, persistenceBlock τ D (x, y) := by
  have hae (x : ℝ) : (∫ y in y₁..y₂, persistenceBlock τ (Sum.elim D ΔK) (x, y)) =
      ∫ y in y₁..y₂, persistenceBlock τ D (x, y) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (0 : ℝ)] with y hy _
    simp only [persistenceBlock_sumElim]
    have hzero : persistenceBlock τ ΔK (x, y) = 0 := by
      rw [persistenceBlock_def]
      refine Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (fun hmem ↦ hy ?_) _
      rw [mem_persistenceBlockBox_iff, birthPersistence_mem_diagonal_iff.mp (hΔ k)] at hmem
      linarith [hmem.2.2.1, hmem.2.2.2]
    rw [hzero, add_zero]
  simp_rw [hae]

/-- Exact $2\mathrm{D}$ rectangle integral decomposition of `persistenceBlock τ D` over
$[x_1, x_2] \times [y_1, y_2]$ with $x_1 \le x_2$ and $y_1 \le y_2$. -/
theorem intervalIntegral_persistenceBlock [Fintype ι] {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂)
    (hy : y₁ ≤ y₂) (τ : ℝ) (D : ι → ℝ × ℝ) :
    ∫ x in x₁..x₂, ∫ y in y₁..y₂, persistenceBlock τ D (x, y) =
      ∑ i, max 0 (min x₂ ((D i).1 + τ * ((D i).2 - (D i).1)) -
          max x₁ ((D i).1 - τ * ((D i).2 - (D i).1))) *
        max 0 (min y₂ (((D i).2 - (D i).1) + τ * ((D i).2 - (D i).1)) -
          max y₁ (((D i).2 - (D i).1) - τ * ((D i).2 - (D i).1))) := by
  have hinner (x : ℝ) : (∫ y in y₁..y₂, persistenceBlock τ D (x, y)) =
      ∑ i, (Set.Icc ((D i).1 - τ * ((D i).2 - (D i).1))
          ((D i).1 + τ * ((D i).2 - (D i).1))).indicator (fun _ ↦ (1 : ℝ)) x *
        ∫ y in y₁..y₂, (Set.Icc (((D i).2 - (D i).1) - τ * ((D i).2 - (D i).1))
          (((D i).2 - (D i).1) + τ * ((D i).2 - (D i).1))).indicator (fun _ ↦ (1 : ℝ)) y := by
    simp only [persistenceBlock_def]; rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [persistenceBlockBox_def, birthPersistence_fst, birthPersistence_snd]
      simp_rw [prod_indicator_one, intervalIntegral.integral_const_mul]
    · intro i _; rw [persistenceBlockBox_def, birthPersistence_fst, birthPersistence_snd]
      simp_rw [prod_indicator_one]; exact (intervalIntegrable_indicator_Icc y₁ y₂ _ _).const_mul _
  simp_rw [hinner]; rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral_indicator_Icc hx,
      intervalIntegral_indicator_Icc hy]
  · intro i _; exact (intervalIntegrable_indicator_Icc x₁ x₂ _ _).mul_const _

namespace PlanarDiagramSpace

/-- Persistence block summary descended to `PlanarDiagramSpace` on the open upper half-plane
`{xy : ℝ × ℝ // 0 < xy.2}`. -/
noncomputable def persistenceBlock (τ : ℝ) : PlanarDiagramSpace → {xy : ℝ × ℝ // 0 < xy.2} → ℝ :=
  Quotient.lift
    (fun R : RawPlanarDiagram ↦ fun xy : {xy : ℝ × ℝ // 0 < xy.2} ↦
      PaperLib.AlgebraicTopology.persistenceBlock τ R.2 xy.1)
    fun R₁ R₂ h ↦ funext fun xy ↦ by
      exact sum_eq_of_offDiagMultiset_eq
        (fun p ↦ (persistenceBlockBox τ (birthPersistence p)).indicator (fun _ ↦ (1 : ℝ)) xy.1)
        (fun p hp ↦ Set.indicator_of_notMem
          (not_mem_persistenceBlockBox_birthPersistence_of_mem_diagonal τ hp xy.2) _)
        ((planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq R₁.2 R₂.2).mp h)

/-- Evaluation of `PlanarDiagramSpace.persistenceBlock` on `ofFamily D` on
`{xy : ℝ × ℝ // 0 < xy.2}`. -/
@[simp, grind =] theorem persistenceBlock_ofFamily [Fintype ι] (τ : ℝ) (D : ι → ℝ × ℝ)
    (xy : {xy : ℝ × ℝ // 0 < xy.2}) :
    persistenceBlock τ (_root_.AlgebraicTopology.PlanarDiagramSpace.ofFamily D) xy =
      PaperLib.AlgebraicTopology.persistenceBlock τ D xy.1 := by
  change PaperLib.AlgebraicTopology.persistenceBlock τ (D ∘ (Fintype.equivFin ι).symm) xy.1 =
    PaperLib.AlgebraicTopology.persistenceBlock τ D xy.1
  exact PaperLib.AlgebraicTopology.persistenceBlock_comp_equiv τ D (Fintype.equivFin ι).symm xy.1

/-- Nonnegativity of `PlanarDiagramSpace.persistenceBlock` on `{xy : ℝ × ℝ // 0 < xy.2}`. -/
theorem persistenceBlock_nonneg (τ : ℝ) (X : PlanarDiagramSpace)
    (xy : {xy : ℝ × ℝ // 0 < xy.2}) : 0 ≤ persistenceBlock τ X xy := by
  obtain ⟨_, D, rfl⟩ := exists_ofFamily_eq X
  rw [persistenceBlock_ofFamily]
  exact PaperLib.AlgebraicTopology.persistenceBlock_nonneg τ D xy.1

end PlanarDiagramSpace

end PersistenceBlock

/-! ### Tent template kernels and template function vectorization -/

section TentTemplate

/-- Perea–Munch–Khasawneh tent template kernel centered at `center` with radius `δ`. -/
noncomputable def tentTemplateKernel (center : ℝ × ℝ) (δ : ℝ) (bp : ℝ × ℝ) : ℝ :=
  max 0 (1 - (1 / δ) * max |bp.1 - center.1| |bp.2 - center.2|)

lemma tentTemplateKernel_def (center : ℝ × ℝ) (δ : ℝ) (bp : ℝ × ℝ) :
    tentTemplateKernel center δ bp =
      max 0 (1 - (1 / δ) * max |bp.1 - center.1| |bp.2 - center.2|) := by rfl

lemma tentTemplateKernel_eq_max_zero_dist (center : ℝ × ℝ) (δ : ℝ) (bp : ℝ × ℝ) :
    tentTemplateKernel center δ bp = max 0 (1 - (1 / δ) * dist bp center) := by
  rw [tentTemplateKernel_def, prod_dist_eq]

/-- Nonnegativity of `tentTemplateKernel`. -/
lemma tentTemplateKernel_nonneg (center : ℝ × ℝ) (δ : ℝ) (bp : ℝ × ℝ) :
    0 ≤ tentTemplateKernel center δ bp := le_max_left _ _

/-- Upper bound `tentTemplateKernel center δ bp ≤ 1` for $\delta > 0$. -/
lemma tentTemplateKernel_le_one (center : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) (bp : ℝ × ℝ) :
    tentTemplateKernel center δ bp ≤ 1 := by
  rw [tentTemplateKernel_eq_max_zero_dist]
  have hnonneg : 0 ≤ (1 / δ) * dist bp center := mul_nonneg (one_div_pos.mpr hδ).le dist_nonneg
  exact max_le zero_le_one (by linarith)

@[simp, grind =] lemma tentTemplateKernel_self (center : ℝ × ℝ) (δ : ℝ) :
    tentTemplateKernel center δ center = 1 := by simp [tentTemplateKernel_eq_max_zero_dist]

/-- Exact positivity characterization of `tentTemplateKernel` for $\delta > 0$. -/
theorem tentTemplateKernel_pos_iff {center : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ) {bp : ℝ × ℝ} :
    0 < tentTemplateKernel center δ bp ↔ bp ∈ Metric.ball center δ := by
  rw [tentTemplateKernel_eq_max_zero_dist, lt_max_iff, lt_self_iff_false, false_or,
    Metric.mem_ball, sub_pos, one_div_mul_eq_div, div_lt_one hδ]

lemma tentTemplateKernel_eq_zero_of_not_mem_closedBall {center : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    {bp : ℝ × ℝ} (hbp : bp ∉ Metric.closedBall center δ) : tentTemplateKernel center δ bp = 0 := by
  rw [tentTemplateKernel_eq_max_zero_dist, max_eq_left]
  rw [Metric.mem_closedBall, not_le] at hbp
  have hge : 1 ≤ (1 / δ) * dist bp center := by
    rw [one_div_mul_eq_div, le_div_iff₀ hδ, one_mul]; exact hbp.le
  linarith

/-- Support of `tentTemplateKernel center δ` equals `Metric.ball center δ` for $\delta > 0$. -/
theorem support_tentTemplateKernel_eq_ball (center : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Function.support (tentTemplateKernel center δ) = Metric.ball center δ := by
  ext bp; rw [Function.mem_support, ← tentTemplateKernel_pos_iff hδ]
  exact ⟨fun h ↦ lt_of_le_of_ne (tentTemplateKernel_nonneg _ _ _) h.symm, fun h ↦ h.ne'⟩

/-- Topological support containment `tsupport (tentTemplateKernel center δ) ⊆ closedBall center δ`
for $\delta > 0$. -/
theorem tsupport_tentTemplateKernel_subset_closedBall (center : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) :
    tsupport (tentTemplateKernel center δ) ⊆ Metric.closedBall center δ := by
  rw [tsupport, support_tentTemplateKernel_eq_ball center hδ]
  exact Metric.isClosed_closedBall.closure_subset_iff.mpr Metric.ball_subset_closedBall

/-- Compact support of `tentTemplateKernel center δ` inside `Metric.closedBall center δ` for
$\delta > 0$. -/
theorem hasCompactSupport_tentTemplateKernel (center : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (tentTemplateKernel center δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall center δ)
    ((support_tentTemplateKernel_eq_ball center hδ).symm ▸ Metric.ball_subset_closedBall)

/-- Sharp diagonal-vanishing theorem: if $0 < \delta$ and $\delta \le \mathrm{center}.2$, then
`tentTemplateKernel center δ` vanishes identically along the $b'$-axis `(b', 0)`. -/
theorem tentTemplateKernel_diagonal_eq_zero {center : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcenter : δ ≤ center.2) (b' : ℝ) : tentTemplateKernel center δ (b', 0) = 0 := by
  rw [tentTemplateKernel_eq_max_zero_dist, max_eq_left]
  have hdist : δ ≤ dist (b', (0 : ℝ)) center := by
    rw [prod_dist_eq]
    have hc : δ ≤ |0 - center.2| := by
      rw [zero_sub, abs_neg, abs_of_pos (hδ.trans_le hcenter)]; exact hcenter
    exact hc.trans (le_max_right _ _)
  have hge : 1 ≤ (1 / δ) * dist (b', (0 : ℝ)) center := by
    rw [one_div_mul_eq_div, le_div_iff₀ hδ, one_mul]; exact hdist
  linarith

/-- Sharpness counterexample: when $0 < \mathrm{center}.2 < \delta$, `(center.1, 0)` evaluates
strictly positively to `1 - center.2 / δ`. -/
theorem tentTemplateKernel_diagonal_pos_of_lt {center : ℝ × ℝ} {δ : ℝ}
    (hc : 0 < center.2) (hlt : center.2 < δ) :
    tentTemplateKernel center δ (center.1, 0) = 1 - center.2 / δ ∧
      0 < tentTemplateKernel center δ (center.1, 0) := by
  have hδ : 0 < δ := hc.trans hlt
  have hdist : dist (center.1, (0 : ℝ)) center = center.2 := by
    rw [prod_dist_eq, sub_self, abs_zero, zero_sub, abs_neg, abs_of_pos hc, max_eq_right hc.le]
  have hpos : 0 < 1 - center.2 / δ := by rw [sub_pos, div_lt_one hδ]; exact hlt
  rw [tentTemplateKernel_eq_max_zero_dist, hdist, one_div_mul_eq_div, max_eq_right hpos.le]
  exact ⟨rfl, hpos⟩

/-- Lipschitz stability of `tentTemplateKernel center δ` on birth–persistence coordinates with
constant `Real.toNNReal (1 / δ)` for $\delta > 0$. -/
theorem lipschitzWith_tentTemplateKernel (center : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (1 / δ)) (tentTemplateKernel center δ) := by
  refine LipschitzWith.of_dist_le_mul fun bp₁ bp₂ ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq,
    tentTemplateKernel_eq_max_zero_dist, tentTemplateKernel_eq_max_zero_dist]
  refine (abs_max_zero_sub_le _ _).trans ?_
  have hsub : (1 - (1 / δ) * dist bp₁ center) - (1 - (1 / δ) * dist bp₂ center) =
      -((1 / δ) * (dist bp₁ center - dist bp₂ center)) := by ring
  rw [hsub, abs_neg, abs_mul, abs_of_pos (one_div_pos.mpr hδ)]
  exact mul_le_mul_of_nonneg_left (abs_dist_sub_le bp₁ bp₂ center) (one_div_pos.mpr hδ).le

/-- Continuity of `tentTemplateKernel center δ` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_tentTemplateKernel (center : ℝ × ℝ) (δ : ℝ) :
    Continuous (tentTemplateKernel center δ) := by
  have heq : tentTemplateKernel center δ = fun bp ↦ max 0 (1 - (1 / δ) * dist bp center) :=
    funext (tentTemplateKernel_eq_max_zero_dist center δ)
  rw [heq]; exact continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_id.dist continuous_const)))

/-- Lipschitz stability of `p ↦ tentTemplateKernel center δ (birthPersistence p)` in planar
$L^\infty$ `dist` with constant `Real.toNNReal (2 / δ)` for $\delta > 0$. -/
theorem lipschitzWith_tentTemplateKernel_birthPersistence (center : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (2 / δ))
      (fun p ↦ tentTemplateKernel center δ (birthPersistence p)) := by
  have hcomp := (lipschitzWith_tentTemplateKernel center hδ).comp lipschitzWith_birthPersistence
  have hconst : Real.toNNReal (1 / δ) * 2 = Real.toNNReal (2 / δ) := by
    apply NNReal.eq; rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]; ring
  rwa [hconst] at hcomp

/-- Pointwise `(2 / δ)`-Lipschitz bound for `tentTemplateKernel center δ ∘ birthPersistence`
in planar $L^\infty$ `dist` when $\delta > 0$. -/
theorem abs_tentTemplateKernel_birthPersistence_sub_le (center : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ)
    (q₁ q₂ : ℝ × ℝ) :
    |tentTemplateKernel center δ (birthPersistence q₁) -
        tentTemplateKernel center δ (birthPersistence q₂)| ≤ (2 / δ) * dist q₁ q₂ := by
  have h := (lipschitzWith_tentTemplateKernel_birthPersistence center hδ).dist_le_mul q₁ q₂
  rwa [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h

/-- Sharpness of the Lipschitz constant `2 / δ` for `tentTemplateKernel center δ ∘ birthPersistence`
at center `(0, p)` witnessed by `q₁ = (0, p)` and `q₂ = (-ε, p + ε)` when `0 < δ`, `0 < ε`, and
`2 * ε ≤ δ`. -/
theorem tentTemplateKernel_birthPersistence_lipschitz_sharp (p : ℝ) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) (hεδ : 2 * ε ≤ δ) :
    let q₁ : ℝ × ℝ := (0, p)
    let q₂ : ℝ × ℝ := (-ε, p + ε)
    dist q₁ q₂ = ε ∧
      tentTemplateKernel (0, p) δ (birthPersistence q₁) -
        tentTemplateKernel (0, p) δ (birthPersistence q₂) = (2 / δ) * dist q₁ q₂ := by
  intro q₁ q₂
  have hdist : dist q₁ q₂ = ε := by
    rw [prod_dist_eq]
    have h1 : |q₁.1 - q₂.1| = ε := by simp [q₁, q₂, abs_of_pos hε]
    have h2 : |q₁.2 - q₂.2| = ε := by simp [q₁, q₂, abs_of_pos hε]
    rw [h1, h2, max_self]
  have hbp₁ : birthPersistence q₁ = (0, p) := by ext <;> simp [birthPersistence_def, q₁]
  have hdist₂ : dist (birthPersistence q₂) (0, p) = 2 * ε := by
    rw [prod_dist_eq]
    have h1 : |(birthPersistence q₂).1 - 0| = ε := by simp [birthPersistence_def, q₂, abs_of_pos hε]
    have heq : (birthPersistence q₂).2 - p = 2 * ε := by simp [birthPersistence_def, q₂]; ring
    rw [h1, heq, abs_of_pos (by positivity), max_eq_right (by linarith)]
  have hnonneg : 0 ≤ 1 - (1 / δ) * (2 * ε) := by
    rw [one_div_mul_eq_div, sub_nonneg]; exact (div_le_one hδ).mpr hεδ
  refine ⟨hdist, ?_⟩
  rw [hbp₁, tentTemplateKernel_self, tentTemplateKernel_eq_max_zero_dist, hdist₂,
    max_eq_right hnonneg, hdist]; ring

/-- Perea–Munch–Khasawneh tent template summary $G_{(b, p), \delta}(D)$ of a finite diagram. -/
noncomputable def tentTemplateSummary [Fintype ι] (center : ℝ × ℝ) (δ : ℝ)
    (D : ι → ℝ × ℝ) : ℝ := ∑ i, tentTemplateKernel center δ (birthPersistence (D i))

lemma tentTemplateSummary_def [Fintype ι] (center : ℝ × ℝ) (δ : ℝ) (D : ι → ℝ × ℝ) :
    tentTemplateSummary center δ D =
      ∑ i, tentTemplateKernel center δ (birthPersistence (D i)) := by rfl

@[simp, grind =] lemma tentTemplateSummary_of_isEmpty [Fintype ι] [IsEmpty ι] (center : ℝ × ℝ)
    (δ : ℝ) (D : ι → ℝ × ℝ) : tentTemplateSummary center δ D = 0 := by
  simp [tentTemplateSummary_def]

/-- Reindexing invariance of `tentTemplateSummary` along $e : \kappa \simeq \iota$. -/
theorem tentTemplateSummary_comp_equiv [Fintype ι] [Fintype κ] (center : ℝ × ℝ) (δ : ℝ)
    (D : ι → ℝ × ℝ) (e : κ ≃ ι) :
    tentTemplateSummary center δ (D ∘ e) = tentTemplateSummary center δ D := by
  simp only [tentTemplateSummary_def, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

lemma tentTemplateSummary_nonneg [Fintype ι] (center : ℝ × ℝ) (δ : ℝ) (D : ι → ℝ × ℝ) :
    0 ≤ tentTemplateSummary center δ D :=
  Finset.sum_nonneg fun i _ ↦ tentTemplateKernel_nonneg center δ (birthPersistence (D i))

/-- Additivity of `tentTemplateSummary` under disjoint union `Sum.elim`. -/
theorem tentTemplateSummary_sumElim [Fintype ι] [Fintype κ] (center : ℝ × ℝ) (δ : ℝ)
    (D₁ : ι → ℝ × ℝ) (D₂ : κ → ℝ × ℝ) :
    tentTemplateSummary center δ (Sum.elim D₁ D₂) =
      tentTemplateSummary center δ D₁ + tentTemplateSummary center δ D₂ := by
  simp only [tentTemplateSummary_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- Diagonal invariance of `tentTemplateSummary`: when $0 < \delta$ and
$\delta \le \mathrm{center}.2$, appending diagonal points leaves `tentTemplateSummary` unchanged. -/
theorem tentTemplateSummary_sumElim_diagonal_right [Fintype ι] [Fintype κ]
    {center : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ) (hcenter : δ ≤ center.2)
    (D : ι → ℝ × ℝ) {ΔK : κ → ℝ × ℝ} (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) :
    tentTemplateSummary center δ (Sum.elim D ΔK) = tentTemplateSummary center δ D := by
  rw [tentTemplateSummary_sumElim]
  have hzero : tentTemplateSummary center δ ΔK = 0 := Finset.sum_eq_zero fun k _ ↦ by
    have hbp : birthPersistence (ΔK k) = ((birthPersistence (ΔK k)).1, 0) :=
      Prod.ext rfl (birthPersistence_mem_diagonal_iff.mp (hΔ k))
    rw [hbp, tentTemplateKernel_diagonal_eq_zero hδ hcenter]
  rw [hzero, add_zero]

/-- Sharpness counterexample: when $0 < \mathrm{center}.2 < \delta$, evaluating
`tentTemplateSummary center δ` on `[(center.1, center.1)]` yields a strictly positive value. -/
theorem tentTemplateSummary_diagonal_pos_of_lt {center : ℝ × ℝ} {δ : ℝ}
    (hc : 0 < center.2) (hlt : center.2 < δ) :
    0 < tentTemplateSummary center δ (fun _ : Fin 1 ↦ (center.1, center.1)) := by
  rw [tentTemplateSummary_def, Fintype.sum_unique]
  have hbp : birthPersistence (center.1, center.1) = (center.1, 0) := by
    ext <;> simp [birthPersistence_def]
  rw [hbp]; exact (tentTemplateKernel_diagonal_pos_of_lt hc hlt).2

/-- Common-index `(2 / δ)`-Lipschitz stability of `tentTemplateSummary center δ` in planar
$L^\infty$ `dist` when $\delta > 0$. -/
theorem abs_tentTemplateSummary_sub_le_sum_dist [Fintype ι] (center : ℝ × ℝ) {δ : ℝ}
    (hδ : 0 < δ) (D₁ D₂ : ι → ℝ × ℝ) :
    |tentTemplateSummary center δ D₁ - tentTemplateSummary center δ D₂| ≤
      (2 / δ) * ∑ i, dist (D₁ i) (D₂ i) := by
  rw [tentTemplateSummary_def, tentTemplateSummary_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    abs_tentTemplateKernel_birthPersistence_sub_le center hδ (D₁ i) (D₂ i))

private lemma pequiv_sum_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (m : ι₁ ≃. ι₂)
    (g : ι₂ → ℝ) : ∑ j : ι₂, g j = (∑ i : ι₁, match m i with | some j => g j | none => 0) +
      ∑ j : ι₂, if m.symm j = none then g j else 0 := by
  classical
  have hsplit : ∑ j : ι₂, g j = (∑ j : ι₂, if m.symm j = none then 0 else g j) +
      ∑ j : ι₂, if m.symm j = none then g j else 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hsplit]; congr 1
  have hlhs (i : ι₁) : (match m i with | some j => g j | none => 0) =
      ∑ j : ι₂, if m i = some j then g j else 0 := by rcases m i with _ | j <;> simp
  simp_rw [hlhs]; rw [Finset.sum_comm]; symm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [← m.eq_some_iff]; rcases m.symm j with _ | i <;> simp

/-- Partial-matching `(2 / δ)`-Lipschitz stability of `tentTemplateSummary center δ` along any
partial bijection `m : ι₁ ≃. ι₂` when $0 < \delta$ and $\delta \le \mathrm{center}.2$. -/
theorem abs_tentTemplateSummary_sub_le_pequiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {center : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ) (hcenter : δ ≤ center.2)
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    |tentTemplateSummary center δ D₁ - tentTemplateSummary center δ D₂| ≤
      (2 / δ) * ((∑ i : ι₁, match m i with
          | some j => dist (D₁ i) (D₂ j)
          | none => dist (D₁ i) (diagonalProj (D₁ i))) +
        ∑ j : ι₂, if m.symm j = none then dist (D₂ j) (diagonalProj (D₂ j)) else 0) := by
  let f (q : ℝ × ℝ) : ℝ := tentTemplateKernel center δ (birthPersistence q)
  have hf_diag (q : ℝ × ℝ) : f (diagonalProj q) = 0 := by
    have hbp : birthPersistence (diagonalProj q) = ((birthPersistence (diagonalProj q)).1, 0) :=
      Prod.ext rfl (birthPersistence_mem_diagonal_iff.mp (diagonalProj_mem_diagonal q))
    dsimp only [f]; rw [hbp, tentTemplateKernel_diagonal_eq_zero hδ hcenter]
  have hsub : tentTemplateSummary center δ D₁ - tentTemplateSummary center δ D₂ =
      (∑ i : ι₁, (f (D₁ i) - match m i with | some j => f (D₂ j) | none => 0)) -
        ∑ j : ι₂, if m.symm j = none then f (D₂ j) else 0 := by
    rw [tentTemplateSummary_def, tentTemplateSummary_def]
    change (∑ i : ι₁, f (D₁ i)) - (∑ j : ι₂, f (D₂ j)) = _
    rw [pequiv_sum_eq m (fun j ↦ f (D₂ j)), ← sub_sub, Finset.sum_sub_distrib]
  rw [hsub, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rcases m i with _ | j
    · rw [sub_zero, ← sub_zero (f (D₁ i)), ← hf_diag (D₁ i)]
      exact abs_tentTemplateKernel_birthPersistence_sub_le center hδ (D₁ i) (diagonalProj (D₁ i))
    · exact abs_tentTemplateKernel_birthPersistence_sub_le center hδ (D₁ i) (D₂ j)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    split_ifs
    · rw [← sub_zero (f (D₂ j)), ← hf_diag (D₂ j)]
      exact abs_tentTemplateKernel_birthPersistence_sub_le center hδ (D₂ j) (diagonalProj (D₂ j))
    · rw [abs_zero, mul_zero]

namespace PlanarDiagramSpace

/-- Tent template summary descended canonically to `PlanarDiagramSpace` whenever $0 < \delta$
and $\delta \le \mathrm{center}.2$ (in particular whenever $0 < \delta < \mathrm{center}.2$). -/
noncomputable def tentTemplateSummary (center : ℝ × ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hcenter : δ ≤ center.2) : PlanarDiagramSpace → ℝ :=
  Quotient.lift
    (fun R : RawPlanarDiagram ↦ PaperLib.AlgebraicTopology.tentTemplateSummary center δ R.2)
    fun R₁ R₂ h ↦ by
      exact sum_eq_of_offDiagMultiset_eq
        (fun p ↦ tentTemplateKernel center δ (birthPersistence p))
        (fun p hp ↦ by
          have hbp : birthPersistence p = ((birthPersistence p).1, 0) :=
            Prod.ext rfl (birthPersistence_mem_diagonal_iff.mp hp)
          rw [hbp, tentTemplateKernel_diagonal_eq_zero hδ hcenter])
        ((planarBottleneckDist_eq_zero_iff_offDiagMultiset_eq R₁.2 R₂.2).mp h)

/-- Evaluation of `PlanarDiagramSpace.tentTemplateSummary` on `ofFamily D`. -/
@[simp, grind =] theorem tentTemplateSummary_ofFamily [Fintype ι] (center : ℝ × ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hcenter : δ ≤ center.2) (D : ι → ℝ × ℝ) :
    tentTemplateSummary center δ hδ hcenter
        (_root_.AlgebraicTopology.PlanarDiagramSpace.ofFamily D) =
      PaperLib.AlgebraicTopology.tentTemplateSummary center δ D :=
  PaperLib.AlgebraicTopology.tentTemplateSummary_comp_equiv center δ D (Fintype.equivFin ι).symm

/-- Nonnegativity of `PlanarDiagramSpace.tentTemplateSummary`. -/
theorem tentTemplateSummary_nonneg (center : ℝ × ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hcenter : δ ≤ center.2) (X : PlanarDiagramSpace) :
    0 ≤ tentTemplateSummary center δ hδ hcenter X := by
  obtain ⟨_, D, rfl⟩ := exists_ofFamily_eq X
  rw [tentTemplateSummary_ofFamily]
  exact PaperLib.AlgebraicTopology.tentTemplateSummary_nonneg center δ D

end PlanarDiagramSpace

end TentTemplate

/-! ### Positive and negative benchmarks on `{(0, 4), (1, 3)}` -/

section Benchmarks

/-- Concrete positive evaluations on the two-bar birth–death diagram `{(0, 4), (1, 3)}`:
strict positivity and total planar integral `3 / 2` of `persistenceSurface 1 4`, overlap value `2`
and enclosing rectangle integral `20` of `persistenceBlock (1 / 2)`, and value `1` of
`tentTemplateSummary (0, 3) 2`. -/
theorem twoBar_surface_block_tent_benchmark :
    let D : Fin 2 → ℝ × ℝ := ![((0 : ℝ), 4), ((1 : ℝ), 3)]
    (∀ i, IsBirthDeathPair (D i)) ∧ 0 < persistenceSurface 1 4 D (0, 0) ∧
      (∫ xy, persistenceSurface 1 4 D xy) = 3 / 2 ∧ persistenceBlock (1 / 2) D (1, 5 / 2) = 2 ∧
      (∫ x in (-3 : ℝ)..4, ∫ y in (0 : ℝ)..7, persistenceBlock (1 / 2) D (x, y)) = 20 ∧
      tentTemplateSummary (0, 3) 2 D = 1 := by
  intro D
  have hD : ∀ i, IsBirthDeathPair (D i) := fun i ↦ by fin_cases i <;> simp [D, isBirthDeathPair_iff]
  have hpos : 0 < persistenceSurface 1 4 D (0, 0) :=
    persistenceSurface_pos zero_lt_one (by norm_num : (0 : ℝ) < 4) ⟨0, by simp [D]⟩ (0, 0)
  have hint : (∫ xy, persistenceSurface 1 4 D xy) = 3 / 2 := by
    rw [integral_persistenceSurface zero_lt_one, Fin.sum_univ_two]
    simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      persistenceRampWeight_def]; norm_num
  have hblock : persistenceBlock (1 / 2) D (1, 5 / 2) = 2 := by
    rw [persistenceBlock_def, Fin.sum_univ_two, Set.indicator_of_mem, Set.indicator_of_mem]
    · norm_num
    · simp [D, mem_persistenceBlockBox_iff]; norm_num
    · simp [D, mem_persistenceBlockBox_iff]; norm_num
  have hblockInt :
      (∫ x in (-3 : ℝ)..4, ∫ y in (0 : ℝ)..7, persistenceBlock (1 / 2) D (x, y)) = 20 := by
    rw [intervalIntegral_persistenceBlock (by norm_num) (by norm_num), Fin.sum_univ_two]
    simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have htent : tentTemplateSummary (0, 3) 2 D = 1 := by
    rw [tentTemplateSummary_def, Fin.sum_univ_two]
    simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      tentTemplateKernel_def, birthPersistence_fst, birthPersistence_snd]; norm_num
  exact ⟨hD, hpos, hint, hblock, hblockInt, htent⟩

/-- Negative benchmarks (hypothesis sharpness): at `center = (0, 1)` and `δ = 2` (violating
`δ ≤ center.2`), `∅` and `{(0, 0)}` coincide in `PlanarDiagramSpace` yet have distinct raw
`tentTemplateSummary` values (`0` vs `1 / 2`); and for `τ = 3 / 2 > 1`, `persistenceBlock (3 / 2)`
on `{(0, 4), (1, 3)}` is strictly positive at `(0, -1)` in the open lower half-plane `{y < 0}`. -/
theorem twoBar_sharpness_counterexamples :
    let D : Fin 2 → ℝ × ℝ := ![((0 : ℝ), 4), ((1 : ℝ), 3)]
    _root_.AlgebraicTopology.PlanarDiagramSpace.ofFamily (Fin.elim0 : Fin 0 → ℝ × ℝ) =
        _root_.AlgebraicTopology.PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ ((0 : ℝ), 0)) ∧
      tentTemplateSummary (0, 1) 2 (Fin.elim0 : Fin 0 → ℝ × ℝ) = 0 ∧
      tentTemplateSummary (0, 1) 2 (fun _ : Fin 1 ↦ ((0 : ℝ), 0)) = 1 / 2 ∧
      tentTemplateSummary (0, 1) 2 (Sum.elim D (fun _ : Fin 1 ↦ ((0 : ℝ), 0))) ≠
        tentTemplateSummary (0, 1) 2 D ∧ persistenceBlock (3 / 2) D (0, -1) = 2 := by
  intro D
  have heq : _root_.AlgebraicTopology.PlanarDiagramSpace.ofFamily (Fin.elim0 : Fin 0 → ℝ × ℝ) =
      _root_.AlgebraicTopology.PlanarDiagramSpace.ofFamily (fun _ : Fin 1 ↦ ((0 : ℝ), 0)) := by
    have hsum := _root_.AlgebraicTopology.PlanarDiagramSpace.ofFamily_sumElim_diagonal_right
      (Fin.elim0 : Fin 0 → ℝ × ℝ) (ΔK := fun _ : Fin 1 ↦ ((0 : ℝ), 0)) (fun _ ↦ rfl)
    let e : Fin 1 ≃ Fin 0 ⊕ Fin 1 := (Equiv.emptySum Empty (Fin 1)).symm.trans
      (Equiv.sumCongr finZeroEquiv.symm (Equiv.refl (Fin 1)))
    have hcomp : Sum.elim (Fin.elim0 : Fin 0 → ℝ × ℝ) (fun _ : Fin 1 ↦ ((0 : ℝ), 0)) ∘ e =
        (fun _ : Fin 1 ↦ ((0 : ℝ), 0)) := by funext i; fin_cases i; rfl
    rw [← hsum, ← _root_.AlgebraicTopology.PlanarDiagramSpace.ofFamily_comp_equiv _ e, hcomp]
  have hdiag : tentTemplateSummary (0, 1) 2 (fun _ : Fin 1 ↦ ((0 : ℝ), 0)) = 1 / 2 := by
    rw [tentTemplateSummary_def, Fintype.sum_unique, tentTemplateKernel_def,
      birthPersistence_fst, birthPersistence_snd]; norm_num
  have hlower : persistenceBlock (3 / 2) D (0, -1) = 2 := by
    rw [persistenceBlock_def, Fin.sum_univ_two, Set.indicator_of_mem, Set.indicator_of_mem]
    · norm_num
    · simp [D, mem_persistenceBlockBox_iff]; norm_num
    · simp [D, mem_persistenceBlockBox_iff]; norm_num
  exact ⟨heq, by simp, hdiag, by rw [tentTemplateSummary_sumElim, hdiag]; linarith, hlower⟩

end Benchmarks

end PaperLib.AlgebraicTopology
