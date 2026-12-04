module

public import PaperLib.Analysis.Fourier.HeisenbergFourier.BargmannRep
public import PaperLib.Analysis.Fourier.HeisenbergFourier.PartialIsometry
public import PaperLib.Analysis.HomogeneousHardy.Polynomial
public import PaperLib.Analysis.HomogeneousHardy.Schwartz

import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Heisenberg Group Fourier Transform and Sub-Laplacian Multipliers

This module develops the group Fourier transform $\mathcal{F}(f)(\lambda)$ on `CRHeisenberg n`
with respect to the irreducible Bargmann–Fock representations $\Pi_\lambda$, bounded diagonal
multipliers and fractional sub-Laplacian powers $\mathcal{L}_\lambda^{-\gamma}$ on
`bargmannSpace lam n`, and polynomial-weighted difference-differential operators
$\Delta_P f(\lambda) = \mathcal{F}(P f)(\lambda)$.

All results in this module are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.CRHeisenberg.heisenbergFourierTransform`,
  `PaperLib.CRHeisenberg.heisenbergFourierTransform_apply`,
  `PaperLib.CRHeisenberg.opNorm_heisenbergFourierTransform_le`,
  `PaperLib.CRHeisenberg.adjoint_heisenbergFourierTransform`,
  `PaperLib.CRHeisenberg.heisenbergFourierTransform_leftTranslate`,
  `PaperLib.CRHeisenberg.heisenbergFourierTransform_rightTranslate`,
  `PaperLib.CRHeisenberg.heisenbergFourierTransform_haarConv`,
  `PaperLib.CRHeisenberg.heisenbergFourierTransform_dilatedKernel`:
  the Heisenberg group Fourier transform and its norm, adjoint, translation, convolution, and
  Carnot dilation laws.
- `PaperLib.CRHeisenberg.bargmannDiagOp`, `PaperLib.CRHeisenberg.subLaplacianMultiplier`,
  `PaperLib.CRHeisenberg.subLaplacianMultiplier_apply_basis`,
  `PaperLib.CRHeisenberg.isSelfAdjoint_subLaplacianMultiplier`,
  `PaperLib.CRHeisenberg.opNorm_subLaplacianMultiplier_le`,
  `PaperLib.CRHeisenberg.subLaplacianMultiplier_dilate`,
  `PaperLib.CRHeisenberg.isHilbertSchmidt_comp_subLaplacianMultiplier_iff`,
  `PaperLib.CRHeisenberg.hilbertSchmidtNorm_sq_comp_subLaplacianMultiplier`,
  `PaperLib.CRHeisenberg.hilbertSchmidtNorm_sq_subLaplacianMultiplier_comp`:
  diagonal multipliers on `bargmannSpace lam n`, bounded fractional powers of the sub-Laplacian,
  and Hilbert–Schmidt Parseval identities.
- `PaperLib.CRHeisenberg.heisenbergDiffDelta`,
  `PaperLib.CRHeisenberg.norm_le_of_mem_homogPolySubmodule`,
  `PaperLib.CRHeisenberg.integrable_mul_schwartzEval_of_mem_homogPolySubmodule`:
  polynomial-weighted Fourier transform operators and Haar integrability of polynomial–Schwartz
  products.
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal lp

namespace PaperLib.CRHeisenberg

/-! ### 1. Group Fourier Transform on `CRHeisenberg n` -/

section GroupFourier

private lemma integrable_smul_bargmannRep {lam : ℝ} {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (v : bargmannSpace lam n) :
    Integrable (fun x : CRHeisenberg n ↦ f x • bargmannRep lam n x v)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  have := HomogeneousGroup.secondCountableTopology (CRHeisenberg n)
  have hcont : Continuous (fun x : CRHeisenberg n ↦ bargmannRep lam n x v) :=
    (bargmannRep_isStronglyContinuousUnitary lam n).continuous_apply v
  refine (hf.norm.mul_const ‖v‖).mono' (hf.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [norm_smul, norm_bargmannRep_apply]

/-- The **Heisenberg group Fourier transform**
$\mathcal{F}(f)(\lambda) = \int_{\mathbb{H}^n} f(x)\, \Pi_\lambda(x)\, dx
\in \mathcal{B}(\mathcal{H}_{|\lambda|})$ for `f : CRHeisenberg n → ℂ`. -/
@[expose] def heisenbergFourierTransform (lam : ℝ) (n : ℕ) (f : CRHeisenberg n → ℂ) :
    bargmannSpace lam n →L[ℂ] bargmannSpace lam n :=
  HomogeneousGroup.groupFourierTransform (bargmannRep lam n) (fun x ↦ f x⁻¹)

/-- Definitional unfolding of `PaperLib.CRHeisenberg.heisenbergFourierTransform`. -/
theorem heisenbergFourierTransform_def (lam : ℝ) (n : ℕ) (f : CRHeisenberg n → ℂ) :
    heisenbergFourierTransform lam n f =
      HomogeneousGroup.groupFourierTransform (bargmannRep lam n) (fun x ↦ f x⁻¹) :=
  rfl

/-- Pointwise evaluation of `PaperLib.CRHeisenberg.heisenbergFourierTransform` on Haar-integrable
functions `f`. -/
theorem heisenbergFourierTransform_apply {lam : ℝ} {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (v : bargmannSpace lam n) :
    heisenbergFourierTransform lam n f v =
      ∫ x : CRHeisenberg n, f x • bargmannRep lam n x v
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  rw [heisenbergFourierTransform_def,
    HomogeneousGroup.groupFourierTransform_apply
      (bargmannRep_isStronglyContinuousUnitary lam n) hf.comp_inv v]
  rw [← integral_inv_eq_self _ μ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp

/-- Operator-norm bound `‖heisenbergFourierTransform lam n f‖ ≤ ∫ x, ‖f x‖ ∂μ`. -/
theorem opNorm_heisenbergFourierTransform_le (lam : ℝ) (n : ℕ) (f : CRHeisenberg n → ℂ) :
    ‖heisenbergFourierTransform lam n f‖ ≤
      ∫ x : CRHeisenberg n, ‖f x‖ ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  rw [heisenbergFourierTransform_def]
  refine (HomogeneousGroup.opNorm_groupFourierTransform_le (bargmannRep lam n) _).trans_eq ?_
  exact integral_inv_eq_self (fun x ↦ ‖f x‖) μ

/-- Almost-everywhere congruence of `PaperLib.CRHeisenberg.heisenbergFourierTransform`. -/
theorem heisenbergFourierTransform_congr_ae (lam : ℝ) (n : ℕ) {f g : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hfg : f =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)] g) :
    heisenbergFourierTransform lam n f = heisenbergFourierTransform lam n g := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hinv_ae : (fun x : CRHeisenberg n ↦ f x⁻¹) =ᵐ[μ] (fun x ↦ g x⁻¹) :=
    (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae hfg
  exact HomogeneousGroup.groupFourierTransform_congr_ae
    (bargmannRep_isStronglyContinuousUnitary lam n) hf.comp_inv hinv_ae

/-- Zero-function evaluation of `PaperLib.CRHeisenberg.heisenbergFourierTransform`. -/
@[simp]
theorem heisenbergFourierTransform_zero (lam : ℝ) (n : ℕ) :
    heisenbergFourierTransform lam n 0 = 0 := by
  ext v
  rw [heisenbergFourierTransform_apply (integrable_zero _ _ _) v]
  simp

/-- Additivity of `PaperLib.CRHeisenberg.heisenbergFourierTransform`. -/
theorem heisenbergFourierTransform_add (lam : ℝ) (n : ℕ) {f g : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hg : Integrable g (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    heisenbergFourierTransform lam n (fun x ↦ f x + g x) =
      heisenbergFourierTransform lam n f + heisenbergFourierTransform lam n g := by
  rw [heisenbergFourierTransform_def, heisenbergFourierTransform_def,
    heisenbergFourierTransform_def]
  exact HomogeneousGroup.groupFourierTransform_add
    (bargmannRep_isStronglyContinuousUnitary lam n) hf.comp_inv hg.comp_inv

/-- Complex scalar homogeneity of `PaperLib.CRHeisenberg.heisenbergFourierTransform`. -/
theorem heisenbergFourierTransform_smul (lam : ℝ) (n : ℕ) (c : ℂ) {f : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    heisenbergFourierTransform lam n (fun x ↦ c * f x) =
      c • heisenbergFourierTransform lam n f := by
  rw [heisenbergFourierTransform_def, heisenbergFourierTransform_def]
  exact HomogeneousGroup.groupFourierTransform_smul
    (bargmannRep_isStronglyContinuousUnitary lam n) c hf.comp_inv

/-- Negation equivariance of `PaperLib.CRHeisenberg.heisenbergFourierTransform`. -/
theorem heisenbergFourierTransform_neg (lam : ℝ) (n : ℕ) {f : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    heisenbergFourierTransform lam n (fun x ↦ -f x) = -heisenbergFourierTransform lam n f := by
  have hfun : (fun x ↦ -f x) = fun x ↦ (-1 : ℂ) * f x := funext fun x ↦ by ring
  rw [hfun, heisenbergFourierTransform_smul lam n (-1) hf, neg_one_smul]

/-- Difference linearity of `PaperLib.CRHeisenberg.heisenbergFourierTransform`. -/
theorem heisenbergFourierTransform_sub (lam : ℝ) (n : ℕ) {f g : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hg : Integrable g (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    heisenbergFourierTransform lam n (fun x ↦ f x - g x) =
      heisenbergFourierTransform lam n f - heisenbergFourierTransform lam n g := by
  have hfun : (fun x ↦ f x - g x) = fun x ↦ f x + (-g x) :=
    funext fun x ↦ sub_eq_add_neg _ _
  have hg' : Integrable (fun x ↦ -g x) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := hg.neg
  rw [hfun, heisenbergFourierTransform_add lam n hf hg',
    heisenbergFourierTransform_neg lam n hg, sub_eq_add_neg]

/-- Adjoint involution:
`adjoint (heisenbergFourierTransform lam n f) = heisenbergFourierTransform lam n f^*` where
`f^*(x) = conj (f x⁻¹)`. -/
theorem adjoint_heisenbergFourierTransform (lam : ℝ) (n : ℕ) {f : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    ContinuousLinearMap.adjoint (heisenbergFourierTransform lam n f) =
      heisenbergFourierTransform lam n (fun x ↦ starRingEnd ℂ (f x⁻¹)) := by
  rw [heisenbergFourierTransform_def, heisenbergFourierTransform_def]
  have hadj := HomogeneousGroup.adjoint_groupFourierTransform
    (bargmannRep_isStronglyContinuousUnitary lam n) hf.comp_inv
  simpa only [inv_inv] using hadj

/-- Left-translation equivariance:
`ℱ(fun x ↦ f (g⁻¹ * x))(λ) = Π_λ(g) ∘L ℱ(f)(λ)`. -/
theorem heisenbergFourierTransform_leftTranslate (lam : ℝ) (n : ℕ) (g : CRHeisenberg n)
    {f : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    heisenbergFourierTransform lam n (fun x ↦ f (g⁻¹ * x)) =
      bargmannRep lam n g ∘L heisenbergFourierTransform lam n f := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hf_tr : Integrable (fun x : CRHeisenberg n ↦ f (g⁻¹ * x)) μ :=
    hf.comp_mul_left g⁻¹
  apply ContinuousLinearMap.ext
  intro v
  rw [heisenbergFourierTransform_apply hf_tr v, ContinuousLinearMap.comp_apply,
    heisenbergFourierTransform_apply hf v,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_smul_bargmannRep hf v)]
  rw [← integral_mul_left_eq_self (μ := μ) (E := bargmannSpace lam n)
    (fun x ↦ f (g⁻¹ * x) • bargmannRep lam n x v) g]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [inv_mul_cancel_left, map_smul, map_mul]
  rfl

/-- Right-translation equivariance:
`ℱ(fun x ↦ f (x * g))(λ) = ℱ(f)(λ) ∘L Π_λ(g⁻¹)`. -/
theorem heisenbergFourierTransform_rightTranslate (lam : ℝ) (n : ℕ) (g : CRHeisenberg n)
    {f : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    heisenbergFourierTransform lam n (fun x ↦ f (x * g)) =
      heisenbergFourierTransform lam n f ∘L bargmannRep lam n g⁻¹ := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hf_tr : Integrable (fun x : CRHeisenberg n ↦ f (x * g)) μ :=
    hf.comp_mul_right g
  apply ContinuousLinearMap.ext
  intro v
  rw [heisenbergFourierTransform_apply hf_tr v, ContinuousLinearMap.comp_apply,
    heisenbergFourierTransform_apply hf (bargmannRep lam n g⁻¹ v)]
  rw [← integral_mul_right_eq_self (μ := μ) (E := bargmannSpace lam n)
    (fun x ↦ f (x * g) • bargmannRep lam n x v) g⁻¹]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [inv_mul_cancel_right, map_mul]
  rfl

/-- Inversion identity for Haar convolution: `(f * g)(x⁻¹) = (g̃ * f̃)(x)` where
`f̃(y) = f(y⁻¹)` and `g̃(y) = g(y⁻¹)`. -/
theorem haarConv_inv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
    (f g : G → ℂ) (x : G) :
    HomogeneousGroup.haarConv f g x⁻¹ =
      HomogeneousGroup.haarConv (fun y ↦ g y⁻¹) (fun y ↦ f y⁻¹) x := by
  rw [HomogeneousGroup.haarConv_def, HomogeneousGroup.haarConv_def]
  rw [← integral_mul_left_eq_self (μ := HomogeneousGroup.haarMeasure G) (E := ℂ)
    (fun y : G ↦ f y • g (y⁻¹ * x⁻¹)) x⁻¹]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  simp only [smul_eq_mul, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
  exact mul_comm _ _

/-- Convolution homomorphism:
`heisenbergFourierTransform lam n (HomogeneousGroup.haarConv f g) =
  heisenbergFourierTransform lam n f ∘L heisenbergFourierTransform lam n g`. -/
theorem heisenbergFourierTransform_haarConv (lam : ℝ) (n : ℕ) {f g : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hg : Integrable g (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    heisenbergFourierTransform lam n (HomogeneousGroup.haarConv f g) =
      heisenbergFourierTransform lam n f ∘L heisenbergFourierTransform lam n g := by
  have hfun : (fun x : CRHeisenberg n ↦ HomogeneousGroup.haarConv f g x⁻¹) =
      HomogeneousGroup.haarConv (fun y ↦ g y⁻¹) (fun y ↦ f y⁻¹) :=
    funext (haarConv_inv f g)
  rw [heisenbergFourierTransform_def, hfun,
    HomogeneousGroup.groupFourierTransform_haarConv
      (bargmannRep_isStronglyContinuousUnitary lam n) hg.comp_inv hf.comp_inv]
  rfl

/-- Anisotropic Carnot dilation intertwining for
`PaperLib.CRHeisenberg.heisenbergFourierTransform`. -/
theorem heisenbergFourierTransform_dilatedKernel {lam r : ℝ} (hlam : lam ≠ 0) (hr : 0 < r)
    (n : ℕ) {f : CRHeisenberg n → ℂ}
    (hf : Integrable f (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    (bargmannDilate lam r hlam hr n).toLinearIsometry.toContinuousLinearMap ∘L
        heisenbergFourierTransform (r ^ 2 * lam) n f ∘L
        (bargmannDilate lam r hlam hr n).symm.toLinearIsometry.toContinuousLinearMap =
      heisenbergFourierTransform lam n (HomogeneousGroup.dilatedKernel r f) := by
  let D := (bargmannDilate lam r hlam hr n).toLinearIsometry.toContinuousLinearMap
  let Dinv := (bargmannDilate lam r hlam hr n).symm.toLinearIsometry.toContinuousLinearMap
  have hdil_int := HomogeneousGroup.integrable_dilatedKernel hr hf
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    heisenbergFourierTransform_apply hf (Dinv v),
    heisenbergFourierTransform_apply hdil_int v,
    ← ContinuousLinearMap.integral_comp_comm D (integrable_smul_bargmannRep hf (Dinv v))]
  have hcomp := HomogeneousGroup.integral_comp_dilation (G := CRHeisenberg n) hr
    (fun x : CRHeisenberg n ↦ HomogeneousGroup.dilatedKernel r f x • bargmannRep lam n x v)
  have hfun : (fun x : CRHeisenberg n ↦
      HomogeneousGroup.dilatedKernel r f (HomogeneousGroup.dilation r x) •
        bargmannRep lam n (HomogeneousGroup.dilation r x) v) =
      fun x : CRHeisenberg n ↦ (r ^ (-HomogeneousGroup.homDim (CRHeisenberg n)) : ℝ) •
        D (f x • bargmannRep (r ^ 2 * lam) n x (Dinv v)) := by
    ext x
    rw [HomogeneousGroup.dilatedKernel_apply, HomogeneousGroup.dilation_inv_dilation hr,
      homogeneousGroup_dilation_eq hr.le x, ← bargmannDilate_intertwine hlam hr x,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_smul,
      ← Complex.coe_smul, mul_smul]
  rw [hfun, integral_smul] at hcomp
  exact smul_right_injective (bargmannSpace lam n)
    (Real.rpow_pos_of_pos hr _).ne' hcomp

end GroupFourier

/-! ### 2. Diagonal Operators and Sub-Laplacian Fractional Powers -/

section DiagAndSubLaplacian

private lemma memℓp_infty_of_bdd {n : ℕ} (m : (Fin n → ℕ) → ℂ)
    (hm : ∃ M : ℝ, ∀ α, ‖m α‖ ≤ M) : Memℓp m ∞ :=
  memℓp_infty ⟨hm.choose, by rintro _ ⟨α, rfl⟩; exact hm.choose_spec α⟩

/-- Bounded diagonal operator on `bargmannSpace lam n` acting entrywise on the orthonormal
monomial basis `bargmannBasis lam hlam n` by a bounded multiplier `m : (Fin n → ℕ) → ℂ`. -/
def bargmannDiagOp (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (m : (Fin n → ℕ) → ℂ)
    (hm : ∃ M : ℝ, ∀ α, ‖m α‖ ≤ M) :
    bargmannSpace lam n →L[ℂ] bargmannSpace lam n :=
  let b := bargmannBasis lam hlam n
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.diagonalCLM (p := 2) ⟨m, memℓp_infty_of_bdd m hm⟩).comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Action of `PaperLib.CRHeisenberg.bargmannDiagOp` on `bargmannBasis` coordinates. -/
@[simp]
theorem repr_bargmannDiagOp (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (m : (Fin n → ℕ) → ℂ)
    (hm : ∃ M : ℝ, ∀ α, ‖m α‖ ≤ M) (v : bargmannSpace lam n) (α : Fin n → ℕ) :
    (bargmannBasis lam hlam n).repr (bargmannDiagOp lam hlam m hm v) α =
      m α * (bargmannBasis lam hlam n).repr v α := by
  change (bargmannBasis lam hlam n).repr
    ((bargmannBasis lam hlam n).repr.symm
      (lp.diagonalCLM (p := 2) ⟨m, memℓp_infty_of_bdd m hm⟩
        ((bargmannBasis lam hlam n).repr v))) α = _
  simp

/-- Definitional expansion of `PaperLib.CRHeisenberg.bargmannDiagOp` in the monomial Hilbert
basis. -/
theorem bargmannDiagOp_def (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (m : (Fin n → ℕ) → ℂ)
    (hm : ∃ M : ℝ, ∀ α, ‖m α‖ ≤ M) (v : bargmannSpace lam n) :
    bargmannDiagOp lam hlam m hm v =
      ∑' α : Fin n → ℕ,
        (m α * ⟪bargmannBasis lam hlam n α, v⟫_ℂ) • bargmannBasis lam hlam n α := by
  let b := bargmannBasis lam hlam n
  have hsum := (b.hasSum_repr (bargmannDiagOp lam hlam m hm v)).tsum_eq
  refine hsum.symm.trans (tsum_congr fun α ↦ ?_)
  rw [repr_bargmannDiagOp, b.repr_apply_apply]

/-- Action of `PaperLib.CRHeisenberg.bargmannDiagOp` on a monomial basis element. -/
@[simp]
theorem bargmannDiagOp_apply_basis (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (m : (Fin n → ℕ) → ℂ)
    (hm : ∃ M : ℝ, ∀ α, ‖m α‖ ≤ M) (α : Fin n → ℕ) :
    bargmannDiagOp lam hlam m hm (bargmannBasis lam hlam n α) =
      m α • bargmannBasis lam hlam n α := by
  classical
  let b := bargmannBasis lam hlam n
  apply b.repr.injective
  ext β
  rw [repr_bargmannDiagOp, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, b.repr_self]
  by_cases h : α = β
  · subst h; simp [lp.single_apply]
  · simp [lp.single_apply, Ne.symm h]

/-- Congruence of `PaperLib.CRHeisenberg.bargmannDiagOp` in the symbol and boundedness proof. -/
theorem bargmannDiagOp_congr {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} {m₁ m₂ : (Fin n → ℕ) → ℂ}
    {hm₁ : ∃ M : ℝ, ∀ α, ‖m₁ α‖ ≤ M} {hm₂ : ∃ M : ℝ, ∀ α, ‖m₂ α‖ ≤ M}
    (h : ∀ α, m₁ α = m₂ α) :
    bargmannDiagOp lam hlam m₁ hm₁ = bargmannDiagOp lam hlam m₂ hm₂ := by
  apply ContinuousLinearMap.ext
  intro v
  apply (bargmannBasis lam hlam n).repr.injective
  ext α
  simp [h α]

/-- Operator-norm bound for `PaperLib.CRHeisenberg.bargmannDiagOp`. -/
theorem opNorm_bargmannDiagOp_le {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (m : (Fin n → ℕ) → ℂ)
    (hm : ∃ M : ℝ, ∀ α, ‖m α‖ ≤ M) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ α, ‖m α‖ ≤ M) :
    ‖bargmannDiagOp lam hlam m hm‖ ≤ M := by
  let b := bargmannBasis lam hlam n
  let d : ℓ^∞(Fin n → ℕ, ℂ) := ⟨m, memℓp_infty_of_bdd m hm⟩
  have hd_norm : ‖d‖ ≤ M := lp.norm_le_of_forall_le hM fun α ↦ hbound α
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  have hrepr : b.repr (bargmannDiagOp lam hlam m hm v) = lp.diagonalCLM (p := 2) d (b.repr v) := by
    ext α; rw [repr_bargmannDiagOp, lp.diagonalCLM_apply]
  calc ‖bargmannDiagOp lam hlam m hm v‖
      = ‖b.repr (bargmannDiagOp lam hlam m hm v)‖ := (b.repr.norm_map _).symm
    _ = ‖lp.diagonalCLM (p := 2) d (b.repr v)‖ := by rw [hrepr]
    _ ≤ ‖lp.diagonalCLM (p := 2) d‖ * ‖b.repr v‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖d‖ * ‖v‖ := by rw [lp.norm_diagonalCLM, b.repr.norm_map]
    _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right hd_norm (norm_nonneg v)

/-- Hilbert-space adjoint of `PaperLib.CRHeisenberg.bargmannDiagOp`. -/
theorem adjoint_bargmannDiagOp (lam : ℝ) (hlam : lam ≠ 0) {n : ℕ} (m : (Fin n → ℕ) → ℂ)
    (hm : ∃ M : ℝ, ∀ α, ‖m α‖ ≤ M)
    (hm' : ∃ M : ℝ, ∀ α, ‖starRingEnd ℂ (m α)‖ ≤ M :=
      ⟨hm.choose, fun α ↦ by simpa only [Complex.norm_conj] using hm.choose_spec α⟩) :
    ContinuousLinearMap.adjoint (bargmannDiagOp lam hlam m hm) =
      bargmannDiagOp lam hlam (fun α ↦ starRingEnd ℂ (m α)) hm' := by
  let b := bargmannBasis lam hlam n
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  rw [← (b.hasSum_inner_mul_inner (bargmannDiagOp lam hlam (fun α ↦ starRingEnd ℂ (m α)) hm' u)
      v).tsum_eq,
    ← (b.hasSum_inner_mul_inner u (bargmannDiagOp lam hlam m hm v)).tsum_eq]
  refine tsum_congr fun α ↦ ?_
  have hL : ⟪bargmannDiagOp lam hlam (fun α ↦ starRingEnd ℂ (m α)) hm' u, b α⟫_ℂ =
      m α * ⟪u, b α⟫_ℂ := by
    rw [← inner_conj_symm _ (b α), ← b.repr_apply_apply]
    dsimp only [b]
    rw [repr_bargmannDiagOp, map_mul, Complex.conj_conj,
      (bargmannBasis lam hlam n).repr_apply_apply, inner_conj_symm]
  have hR : ⟪b α, bargmannDiagOp lam hlam m hm v⟫_ℂ = m α * ⟪b α, v⟫_ℂ := by
    rw [← b.repr_apply_apply]
    dsimp only [b]
    rw [repr_bargmannDiagOp, (bargmannBasis lam hlam n).repr_apply_apply]
  rw [hL, hR]
  ring

private def subLaplacianSymbol (lam : ℝ) (n : ℕ) (γ : ℝ) (α : Fin n → ℕ) : ℂ :=
  if 0 ≤ γ then (((((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (-γ) : ℝ) : ℂ) else 0

private lemma subLaplacianSymbol_nonneg {lam : ℝ} {n : ℕ} {γ : ℝ} (α : Fin n → ℕ) :
    0 ≤ (((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (-γ) := by
  positivity

private lemma subLaplacianSymbol_bdd (lam : ℝ) (hlam : lam ≠ 0) (n : ℕ) (γ : ℝ) :
    ∃ M : ℝ, ∀ α : Fin n → ℕ, ‖subLaplacianSymbol lam n γ α‖ ≤ M := by
  by_cases hγ : 0 ≤ γ
  · by_cases hn : 1 ≤ n
    · refine ⟨((n : ℝ) * |lam|) ^ (-γ), fun α ↦ ?_⟩
      simp only [subLaplacianSymbol, hγ, ↓reduceIte, Complex.norm_real,
        Real.norm_of_nonneg (subLaplacianSymbol_nonneg α)]
      have hpos : 0 < (n : ℝ) * |lam| :=
        mul_pos (Nat.cast_pos.mpr hn) (abs_pos.mpr hlam)
      have hle : (n : ℝ) * |lam| ≤ ((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam| := by
        have hnat : (n : ℝ) ≤ ((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_add_left n _
        exact mul_le_mul_of_nonneg_right hnat (abs_nonneg lam)
      exact Real.rpow_le_rpow_of_nonpos hpos hle (neg_nonpos.mpr hγ)
    · have hn0 : n = 0 := by omega
      subst hn0
      refine ⟨1, fun α ↦ ?_⟩
      simp only [subLaplacianSymbol, hγ, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty,
        mul_zero, add_zero, Nat.cast_zero, zero_mul, Complex.norm_real]
      by_cases hγ0 : γ = 0
      · simp [hγ0]
      · simp [Real.zero_rpow (neg_ne_zero.mpr hγ0)]
  · refine ⟨0, fun α ↦ ?_⟩
    simp [subLaplacianSymbol, hγ]

/-- Bounded fractional sub-Laplacian multiplier $\mathcal{L}_\lambda^{-\gamma}$ on
`bargmannSpace lam n`, acting diagonally by `(((2 * |α| + n) * |lam|) ^ (-γ))` for `0 ≤ γ`
and totalized to `0` for `γ < 0`. -/
def subLaplacianMultiplier (lam : ℝ) (hlam : lam ≠ 0) (n : ℕ) (γ : ℝ) :
    bargmannSpace lam n →L[ℂ] bargmannSpace lam n :=
  bargmannDiagOp lam hlam (subLaplacianSymbol lam n γ) (subLaplacianSymbol_bdd lam hlam n γ)

/-- Action of `PaperLib.CRHeisenberg.subLaplacianMultiplier` on `bargmannBasis` coordinates. -/
@[simp]
theorem repr_subLaplacianMultiplier (lam : ℝ) (hlam : lam ≠ 0) (n : ℕ) (γ : ℝ)
    (v : bargmannSpace lam n) (α : Fin n → ℕ) :
    (bargmannBasis lam hlam n).repr (subLaplacianMultiplier lam hlam n γ v) α =
      (if 0 ≤ γ then (((((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (-γ) : ℝ) : ℂ) else 0) *
        (bargmannBasis lam hlam n).repr v α :=
  repr_bargmannDiagOp lam hlam _ _ v α

/-- Definitional expansion of `PaperLib.CRHeisenberg.subLaplacianMultiplier` in the monomial Hilbert
basis. -/
theorem subLaplacianMultiplier_def (lam : ℝ) (hlam : lam ≠ 0) (n : ℕ) (γ : ℝ)
    (v : bargmannSpace lam n) :
    subLaplacianMultiplier lam hlam n γ v =
      ∑' α : Fin n → ℕ,
        ((if 0 ≤ γ then (((((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (-γ) : ℝ) : ℂ)
          else 0) * ⟪bargmannBasis lam hlam n α, v⟫_ℂ) • bargmannBasis lam hlam n α :=
  bargmannDiagOp_def lam hlam _ _ v

/-- Action of `PaperLib.CRHeisenberg.subLaplacianMultiplier` on a monomial basis element for
`0 ≤ γ`. -/
theorem subLaplacianMultiplier_apply_basis {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} {γ : ℝ}
    (hγ : 0 ≤ γ) (α : Fin n → ℕ) :
    subLaplacianMultiplier lam hlam n γ (bargmannBasis lam hlam n α) =
      (((((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (-γ) : ℝ) : ℂ) •
        bargmannBasis lam hlam n α := by
  change bargmannDiagOp lam hlam (subLaplacianSymbol lam n γ)
    (subLaplacianSymbol_bdd lam hlam n γ) (bargmannBasis lam hlam n α) = _
  rw [bargmannDiagOp_apply_basis]
  simp [subLaplacianSymbol, hγ]

/-- Self-adjointness of `PaperLib.CRHeisenberg.subLaplacianMultiplier`. -/
theorem isSelfAdjoint_subLaplacianMultiplier (lam : ℝ) (hlam : lam ≠ 0) (n : ℕ) (γ : ℝ) :
    IsSelfAdjoint (subLaplacianMultiplier lam hlam n γ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  change ContinuousLinearMap.adjoint
    (bargmannDiagOp lam hlam (subLaplacianSymbol lam n γ) (subLaplacianSymbol_bdd lam hlam n γ)) =
    bargmannDiagOp lam hlam (subLaplacianSymbol lam n γ) (subLaplacianSymbol_bdd lam hlam n γ)
  rw [adjoint_bargmannDiagOp]
  refine bargmannDiagOp_congr hlam fun α ↦ ?_
  by_cases hγ : 0 ≤ γ <;> simp [subLaplacianSymbol, hγ]

/-- Adjoint identity for `PaperLib.CRHeisenberg.subLaplacianMultiplier`. -/
@[simp]
theorem adjoint_subLaplacianMultiplier (lam : ℝ) (hlam : lam ≠ 0) (n : ℕ) (γ : ℝ) :
    ContinuousLinearMap.adjoint (subLaplacianMultiplier lam hlam n γ) =
      subLaplacianMultiplier lam hlam n γ :=
  (isSelfAdjoint_subLaplacianMultiplier lam hlam n γ).adjoint_eq

/-- Operator-norm bound `‖subLaplacianMultiplier lam hlam n γ‖ ≤ (n * |lam|) ^ (-γ)` for
`1 ≤ n` and `0 ≤ γ`. -/
theorem opNorm_subLaplacianMultiplier_le {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ‖subLaplacianMultiplier lam hlam n γ‖ ≤ ((n : ℝ) * |lam|) ^ (-γ) := by
  refine opNorm_bargmannDiagOp_le hlam (subLaplacianSymbol lam n γ)
    (subLaplacianSymbol_bdd lam hlam n γ)
    (Real.rpow_nonneg (by positivity) _) fun α ↦ ?_
  simp only [subLaplacianSymbol, hγ, ↓reduceIte, Complex.norm_real,
    Real.norm_of_nonneg (subLaplacianSymbol_nonneg α)]
  have hpos : 0 < (n : ℝ) * |lam| := mul_pos (Nat.cast_pos.mpr hn) (abs_pos.mpr hlam)
  have hle : (n : ℝ) * |lam| ≤ ((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam| := by
    have hnat : (n : ℝ) ≤ ((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left n _
    exact mul_le_mul_of_nonneg_right hnat (abs_nonneg lam)
  exact Real.rpow_le_rpow_of_nonpos hpos hle (neg_nonpos.mpr hγ)

/-- Anisotropic Carnot dilation homogeneity of `PaperLib.CRHeisenberg.subLaplacianMultiplier`:
conjugating `subLaplacianMultiplier (r ^ 2 * lam) n γ` by `bargmannDilate` yields
`r ^ (-2 * γ) • subLaplacianMultiplier lam n γ`. -/
theorem subLaplacianMultiplier_dilate {lam r : ℝ} (hlam : lam ≠ 0) (hr : 0 < r) (n : ℕ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (bargmannDilate lam r hlam hr n).toLinearIsometry.toContinuousLinearMap ∘L
        subLaplacianMultiplier (r ^ 2 * lam) (mul_ne_zero (pow_ne_zero 2 hr.ne') hlam) n γ ∘L
        (bargmannDilate lam r hlam hr n).symm.toLinearIsometry.toContinuousLinearMap =
      ((r ^ (-2 * γ) : ℝ) : ℂ) • subLaplacianMultiplier lam hlam n γ := by
  have hr2lam : r ^ 2 * lam ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr.ne') hlam
  let b := bargmannBasis lam hlam n
  let b' := bargmannBasis (r ^ 2 * lam) hr2lam n
  let D := (bargmannDilate lam r hlam hr n).toLinearIsometry.toContinuousLinearMap
  let Dinv := (bargmannDilate lam r hlam hr n).symm.toLinearIsometry.toContinuousLinearMap
  have hDinv_basis : ∀ α : Fin n → ℕ, Dinv (b α) = b' α := fun α ↦ by
    change (bargmannDilate lam r hlam hr n).symm (b α) = b' α
    rw [← bargmannDilate_basis (lam := lam) (r := r) hlam hr α,
      (bargmannDilate lam r hlam hr n).symm_apply_apply]
  have hD_basis : ∀ α : Fin n → ℕ, D (b' α) = b α := fun α ↦
    bargmannDilate_basis hlam hr α
  have hbasis_eq : ∀ α : Fin n → ℕ,
      (D ∘L subLaplacianMultiplier (r ^ 2 * lam) hr2lam n γ ∘L Dinv) (b α) =
        (((r ^ (-2 * γ) : ℝ) : ℂ) • subLaplacianMultiplier lam hlam n γ) (b α) := fun α ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hDinv_basis α,
      subLaplacianMultiplier_apply_basis hr2lam hγ α, map_smul, hD_basis α,
      smul_apply, subLaplacianMultiplier_apply_basis hlam hγ α, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul]
    congr 1
    have habs : |r ^ 2 * lam| = r ^ 2 * |lam| := by rw [abs_mul, abs_of_pos (sq_pos_of_pos hr)]
    have hexp : ((2 : ℕ) : ℝ) * (-γ) = -2 * γ := by norm_num
    rw [habs, ← mul_assoc, mul_comm _ (r ^ 2), mul_assoc,
      Real.mul_rpow (sq_nonneg r) (by positivity), ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr.le, hexp]
  apply ContinuousLinearMap.ext
  intro v
  have hL : HasSum (fun α ↦ b.repr v α •
      (D ∘L subLaplacianMultiplier (r ^ 2 * lam) hr2lam n γ ∘L Dinv) (b α))
      ((D ∘L subLaplacianMultiplier (r ^ 2 * lam) hr2lam n γ ∘L Dinv) v) := by
    have := (b.hasSum_repr v).mapL
      (D ∘L subLaplacianMultiplier (r ^ 2 * lam) hr2lam n γ ∘L Dinv)
    simpa [LinearMap.map_smul] using this
  have hR : HasSum (fun α ↦ b.repr v α •
      (((r ^ (-2 * γ) : ℝ) : ℂ) • subLaplacianMultiplier lam hlam n γ) (b α))
      ((((r ^ (-2 * γ) : ℝ) : ℂ) • subLaplacianMultiplier lam hlam n γ) v) := by
    have := (b.hasSum_repr v).mapL
      (((r ^ (-2 * γ) : ℝ) : ℂ) • subLaplacianMultiplier lam hlam n γ)
    simpa [LinearMap.map_smul] using this
  simp_rw [hbasis_eq] at hL
  exact hL.unique hR

private lemma norm_sq_comp_subLaplacianMultiplier_basis {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : bargmannSpace lam n →L[ℂ] H) {γ : ℝ} (hγ : 0 ≤ γ) (α : Fin n → ℕ) :
    ‖(T ∘L subLaplacianMultiplier lam hlam n γ) (bargmannBasis lam hlam n α)‖ ^ 2 =
      ((((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (-2 * γ)) *
        ‖T (bargmannBasis lam hlam n α)‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, subLaplacianMultiplier_apply_basis hlam hγ α, map_smul,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (subLaplacianSymbol_nonneg α), mul_pow,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
  congr 2
  ring

/-- Characterization of the Hilbert–Schmidt property for right composition with
`PaperLib.CRHeisenberg.subLaplacianMultiplier`. -/
theorem isHilbertSchmidt_comp_subLaplacianMultiplier_iff {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : bargmannSpace lam n →L[ℂ] H) {γ : ℝ} (hγ : 0 ≤ γ) :
    (T ∘L subLaplacianMultiplier lam hlam n γ).IsHilbertSchmidt ↔
      Summable fun α : Fin n → ℕ ↦
        ((((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (-2 * γ)) *
          ‖T (bargmannBasis lam hlam n α)‖ ^ 2 := by
  let b := bargmannBasis lam hlam n
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable _ b]
  dsimp only [b]
  simp_rw [norm_sq_comp_subLaplacianMultiplier_basis hlam T hγ]

/-- Spectral Parseval formula for the squared Hilbert–Schmidt norm of
`T ∘L subLaplacianMultiplier lam hlam n γ`. -/
theorem hilbertSchmidtNorm_sq_comp_subLaplacianMultiplier {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : bargmannSpace lam n →L[ℂ] H) {γ : ℝ} (hγ : 0 ≤ γ)
    (hsumm : Summable fun α : Fin n → ℕ ↦
      ((((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (-2 * γ)) *
        ‖T (bargmannBasis lam hlam n α)‖ ^ 2) :
    (T ∘L subLaplacianMultiplier lam hlam n γ).hilbertSchmidtNorm ^ 2 =
      ∑' α : Fin n → ℕ,
        ((((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (-2 * γ)) *
          ‖T (bargmannBasis lam hlam n α)‖ ^ 2 := by
  let b := bargmannBasis lam hlam n
  have hHS : (T ∘L subLaplacianMultiplier lam hlam n γ).IsHilbertSchmidt :=
    (isHilbertSchmidt_comp_subLaplacianMultiplier_iff hlam T hγ).mpr hsumm
  rw [← hHS.tsum_norm_sq_apply b]
  exact tsum_congr (norm_sq_comp_subLaplacianMultiplier_basis hlam T hγ)

/-- Hilbert–Schmidt norm equality `‖M ∘L T‖_{HS} = ‖T^* ∘L M‖_{HS}` for
`M = subLaplacianMultiplier lam hlam n γ`. -/
theorem hilbertSchmidtNorm_subLaplacianMultiplier_comp_eq {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ)
    (γ : ℝ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] bargmannSpace lam n) :
    (subLaplacianMultiplier lam hlam n γ ∘L T).hilbertSchmidtNorm =
      (ContinuousLinearMap.adjoint T ∘L
        subLaplacianMultiplier lam hlam n γ).hilbertSchmidtNorm := by
  have hadj : ContinuousLinearMap.adjoint (subLaplacianMultiplier lam hlam n γ ∘L T) =
      ContinuousLinearMap.adjoint T ∘L subLaplacianMultiplier lam hlam n γ := by
    rw [ContinuousLinearMap.adjoint_comp, adjoint_subLaplacianMultiplier]
  rw [← ContinuousLinearMap.hilbertSchmidtNorm_adjoint (subLaplacianMultiplier lam hlam n γ ∘L T),
    hadj]

/-- Characterization of the Hilbert–Schmidt property for left composition with
`PaperLib.CRHeisenberg.subLaplacianMultiplier`. -/
theorem isHilbertSchmidt_subLaplacianMultiplier_comp_iff {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] bargmannSpace lam n) {γ : ℝ} (hγ : 0 ≤ γ) :
    (subLaplacianMultiplier lam hlam n γ ∘L T).IsHilbertSchmidt ↔
      Summable fun α : Fin n → ℕ ↦
        ((((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (-2 * γ)) *
          ‖ContinuousLinearMap.adjoint T (bargmannBasis lam hlam n α)‖ ^ 2 := by
  have hadj : ContinuousLinearMap.adjoint (subLaplacianMultiplier lam hlam n γ ∘L T) =
      ContinuousLinearMap.adjoint T ∘L subLaplacianMultiplier lam hlam n γ := by
    rw [ContinuousLinearMap.adjoint_comp, adjoint_subLaplacianMultiplier]
  rw [← ContinuousLinearMap.isHilbertSchmidt_adjoint_iff, hadj]
  exact isHilbertSchmidt_comp_subLaplacianMultiplier_iff hlam (ContinuousLinearMap.adjoint T) hγ

/-- Spectral Parseval formula for the squared Hilbert–Schmidt norm of
`subLaplacianMultiplier lam hlam n γ ∘L T`. -/
theorem hilbertSchmidtNorm_sq_subLaplacianMultiplier_comp {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] bargmannSpace lam n) {γ : ℝ} (hγ : 0 ≤ γ)
    (hsumm : Summable fun α : Fin n → ℕ ↦
      ((((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (-2 * γ)) *
        ‖ContinuousLinearMap.adjoint T (bargmannBasis lam hlam n α)‖ ^ 2) :
    (subLaplacianMultiplier lam hlam n γ ∘L T).hilbertSchmidtNorm ^ 2 =
      ∑' α : Fin n → ℕ,
        ((((2 * ∑ j : Fin n, α j + n : ℕ) : ℝ) * |lam|) ^ (-2 * γ)) *
          ‖ContinuousLinearMap.adjoint T (bargmannBasis lam hlam n α)‖ ^ 2 := by
  rw [hilbertSchmidtNorm_subLaplacianMultiplier_comp_eq]
  exact hilbertSchmidtNorm_sq_comp_subLaplacianMultiplier hlam
    (ContinuousLinearMap.adjoint T) hγ hsumm

end DiagAndSubLaplacian

/-! ### 3. Difference-Differential Operator `heisenbergDiffDelta` -/

section DiffDelta

/-- The polynomial-weighted Fourier difference-differential operator
$\Delta_P f(\lambda) := \mathcal{F}(P f)(\lambda)$ on `bargmannSpace lam n`. -/
@[expose] def heisenbergDiffDelta {n : ℕ} (P : CRHeisenberg n → ℂ) (lam : ℝ)
    (f : CRHeisenberg n → ℂ) : bargmannSpace lam n →L[ℂ] bargmannSpace lam n :=
  heisenbergFourierTransform lam n (fun x ↦ P x * f x)

/-- Definitional unfolding of `PaperLib.CRHeisenberg.heisenbergDiffDelta`. -/
theorem heisenbergDiffDelta_def {n : ℕ} (P : CRHeisenberg n → ℂ) (lam : ℝ)
    (f : CRHeisenberg n → ℂ) :
    heisenbergDiffDelta P lam f = heisenbergFourierTransform lam n (fun x ↦ P x * f x) := rfl

/-- Pointwise evaluation of `PaperLib.CRHeisenberg.heisenbergDiffDelta` when `P * f` is
integrable. -/
theorem heisenbergDiffDelta_apply {n : ℕ} {P : CRHeisenberg n → ℂ} {lam : ℝ}
    {f : CRHeisenberg n → ℂ}
    (hPf : Integrable (fun x ↦ P x * f x) (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (v : bargmannSpace lam n) :
    heisenbergDiffDelta P lam f v =
      ∫ x : CRHeisenberg n, (P x * f x) • bargmannRep lam n x v
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) :=
  heisenbergFourierTransform_apply hPf v

/-- Zero-weight identity for `PaperLib.CRHeisenberg.heisenbergDiffDelta`. -/
@[simp]
theorem heisenbergDiffDelta_zero_left {n : ℕ} (lam : ℝ) (f : CRHeisenberg n → ℂ) :
    heisenbergDiffDelta (0 : CRHeisenberg n → ℂ) lam f = 0 := by
  rw [heisenbergDiffDelta_def]
  simp only [Pi.zero_apply, zero_mul]
  exact heisenbergFourierTransform_zero lam n

/-- Zero-function identity for `PaperLib.CRHeisenberg.heisenbergDiffDelta`. -/
@[simp]
theorem heisenbergDiffDelta_zero_right {n : ℕ} (P : CRHeisenberg n → ℂ) (lam : ℝ) :
    heisenbergDiffDelta P lam 0 = 0 := by
  rw [heisenbergDiffDelta_def]
  simp only [Pi.zero_apply, mul_zero]
  exact heisenbergFourierTransform_zero lam n

/-- Constant-one polynomial recovers `PaperLib.CRHeisenberg.heisenbergFourierTransform`. -/
theorem heisenbergDiffDelta_one_left {n : ℕ} (lam : ℝ) (f : CRHeisenberg n → ℂ) :
    heisenbergDiffDelta (fun _ : CRHeisenberg n ↦ (1 : ℂ)) lam f =
      heisenbergFourierTransform lam n f := by
  simp [heisenbergDiffDelta_def]

/-- Additivity of `PaperLib.CRHeisenberg.heisenbergDiffDelta` in the polynomial weight. -/
theorem heisenbergDiffDelta_add_left {n : ℕ} {P₁ P₂ : CRHeisenberg n → ℂ} (lam : ℝ)
    {f : CRHeisenberg n → ℂ}
    (h₁ : Integrable (fun x ↦ P₁ x * f x) (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (h₂ : Integrable (fun x ↦ P₂ x * f x) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    heisenbergDiffDelta (fun x ↦ P₁ x + P₂ x) lam f =
      heisenbergDiffDelta P₁ lam f + heisenbergDiffDelta P₂ lam f := by
  rw [heisenbergDiffDelta_def, heisenbergDiffDelta_def, heisenbergDiffDelta_def]
  have hfun : (fun x ↦ (P₁ x + P₂ x) * f x) = fun x ↦ P₁ x * f x + P₂ x * f x :=
    funext fun x ↦ add_mul _ _ _
  rw [hfun, heisenbergFourierTransform_add lam n h₁ h₂]

/-- Additivity of `PaperLib.CRHeisenberg.heisenbergDiffDelta` in the function argument. -/
theorem heisenbergDiffDelta_add_right {n : ℕ} (P : CRHeisenberg n → ℂ) (lam : ℝ)
    {f₁ f₂ : CRHeisenberg n → ℂ}
    (h₁ : Integrable (fun x ↦ P x * f₁ x) (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (h₂ : Integrable (fun x ↦ P x * f₂ x) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    heisenbergDiffDelta P lam (fun x ↦ f₁ x + f₂ x) =
      heisenbergDiffDelta P lam f₁ + heisenbergDiffDelta P lam f₂ := by
  rw [heisenbergDiffDelta_def, heisenbergDiffDelta_def, heisenbergDiffDelta_def]
  have hfun : (fun x ↦ P x * (f₁ x + f₂ x)) = fun x ↦ P x * f₁ x + P x * f₂ x :=
    funext fun x ↦ mul_add _ _ _
  rw [hfun, heisenbergFourierTransform_add lam n h₁ h₂]

/-- Complex scalar homogeneity of `PaperLib.CRHeisenberg.heisenbergDiffDelta` in the polynomial
weight. -/
theorem heisenbergDiffDelta_smul_left {n : ℕ} (c : ℂ) (P : CRHeisenberg n → ℂ) (lam : ℝ)
    {f : CRHeisenberg n → ℂ}
    (hPf : Integrable (fun x ↦ P x * f x) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    heisenbergDiffDelta (fun x ↦ c * P x) lam f = c • heisenbergDiffDelta P lam f := by
  rw [heisenbergDiffDelta_def, heisenbergDiffDelta_def]
  have hfun : (fun x ↦ (c * P x) * f x) = fun x ↦ c * (P x * f x) :=
    funext fun x ↦ mul_assoc _ _ _
  rw [hfun, heisenbergFourierTransform_smul lam n c hPf]

/-- Complex scalar homogeneity of `PaperLib.CRHeisenberg.heisenbergDiffDelta` in the function
argument. -/
theorem heisenbergDiffDelta_smul_right {n : ℕ} (P : CRHeisenberg n → ℂ) (lam : ℝ) (c : ℂ)
    {f : CRHeisenberg n → ℂ}
    (hPf : Integrable (fun x ↦ P x * f x) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    heisenbergDiffDelta P lam (fun x ↦ c * f x) = c • heisenbergDiffDelta P lam f := by
  rw [heisenbergDiffDelta_def, heisenbergDiffDelta_def]
  have hfun : (fun x ↦ P x * (c * f x)) = fun x ↦ c * (P x * f x) :=
    funext fun x ↦ mul_left_comm _ _ _
  rw [hfun, heisenbergFourierTransform_smul lam n c hPf]

/-- Negation equivariance of `PaperLib.CRHeisenberg.heisenbergDiffDelta` in the polynomial
weight. -/
theorem heisenbergDiffDelta_neg_left {n : ℕ} (P : CRHeisenberg n → ℂ) (lam : ℝ)
    {f : CRHeisenberg n → ℂ}
    (hPf : Integrable (fun x ↦ P x * f x) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    heisenbergDiffDelta (fun x ↦ -P x) lam f = -heisenbergDiffDelta P lam f := by
  have hfun : (fun x ↦ -P x) = fun x ↦ (-1 : ℂ) * P x := funext fun x ↦ by ring
  rw [hfun, heisenbergDiffDelta_smul_left (-1) P lam hPf, neg_one_smul]

/-- Negation equivariance of `PaperLib.CRHeisenberg.heisenbergDiffDelta` in the function
argument. -/
theorem heisenbergDiffDelta_neg_right {n : ℕ} (P : CRHeisenberg n → ℂ) (lam : ℝ)
    {f : CRHeisenberg n → ℂ}
    (hPf : Integrable (fun x ↦ P x * f x) (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    heisenbergDiffDelta P lam (fun x ↦ -f x) = -heisenbergDiffDelta P lam f := by
  have hfun : (fun x ↦ -f x) = fun x ↦ (-1 : ℂ) * f x := funext fun x ↦ by ring
  rw [hfun, heisenbergDiffDelta_smul_right P lam (-1) hPf, neg_one_smul]

private lemma norm_homogMonomial_le {n s : ℕ} {J : HomogMultiIndex n} (hJ : J.homogDegree ≤ s)
    (p : CRHeisenberg n) :
    ‖homogMonomial J p‖ ≤ (1 + koranyiNorm p) ^ s := by
  have h1K : 1 ≤ 1 + koranyiNorm p := by linarith [koranyiNorm_nonneg p]
  have hcoord : ∀ k : Fin n, ‖p.horiz k‖ ≤ 1 + koranyiNorm p := fun k ↦ by
    have hk : ‖p.horiz k‖ ^ 2 ≤ ‖p.horiz‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun j ↦ ‖p.horiz j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have hkn : ‖p.horiz k‖ ≤ koranyiNorm p :=
      (le_of_sq_le_sq hk (norm_nonneg _)).trans (norm_horiz_le_koranyiNorm p)
    linarith
  have hvert : |p.vert| ≤ (1 + koranyiNorm p) ^ 2 := by
    have hv := abs_vert_le_sq_koranyiNorm p
    have hK2 : koranyiNorm p ^ 2 ≤ (1 + koranyiNorm p) ^ 2 :=
      pow_le_pow_left₀ (koranyiNorm_nonneg p) (by linarith) 2
    exact hv.trans hK2
  rw [homogMonomial_def, norm_mul, norm_mul, norm_prod, norm_prod]
  have hhol : (∏ k : Fin n, ‖p.horiz k ^ J.hol k‖) ≤
      (1 + koranyiNorm p) ^ ∑ k : Fin n, J.hol k := by
    rw [← Finset.prod_pow_eq_pow_sum]
    gcongr with k
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcoord k) _
  have hanti : (∏ k : Fin n, ‖conj (p.horiz k) ^ J.anti k‖) ≤
      (1 + koranyiNorm p) ^ ∑ k : Fin n, J.anti k := by
    rw [← Finset.prod_pow_eq_pow_sum]
    gcongr with k
    rw [norm_pow, Complex.norm_conj]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcoord k) _
  have hv_pow : ‖(p.vert : ℂ) ^ J.vert‖ ≤ (1 + koranyiNorm p) ^ (2 * J.vert) := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) hvert _
  calc (∏ k : Fin n, ‖p.horiz k ^ J.hol k‖) *
        (∏ k : Fin n, ‖conj (p.horiz k) ^ J.anti k‖) * ‖(p.vert : ℂ) ^ J.vert‖
      ≤ (1 + koranyiNorm p) ^ (∑ k : Fin n, J.hol k) *
          (1 + koranyiNorm p) ^ (∑ k : Fin n, J.anti k) * (1 + koranyiNorm p) ^ (2 * J.vert) :=
        mul_le_mul (mul_le_mul hhol hanti (by positivity) (by positivity))
          hv_pow (by positivity) (by positivity)
    _ = (1 + koranyiNorm p) ^ J.homogDegree := by
        rw [HomogMultiIndex.homogDegree_def, pow_add, pow_add]
    _ ≤ (1 + koranyiNorm p) ^ s := pow_le_pow_right₀ h1K hJ

/-- Polynomial growth bound on elements of `homogPolySubmodule n s` in terms of
`(1 + koranyiNorm x) ^ s`. -/
theorem norm_le_of_mem_homogPolySubmodule {n s : ℕ} {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : CRHeisenberg n, ‖P x‖ ≤ C * (1 + koranyiNorm x) ^ s := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨J, hJ, rfl⟩
      exact ⟨1, zero_le_one, fun p ↦ (norm_homogMonomial_le hJ p).trans_eq (one_mul _).symm⟩
  | zero => exact ⟨0, le_rfl, fun _ ↦ by simp⟩
  | add x y _ _ hx hy =>
      rcases hx with ⟨Cx, hCx, hbx⟩
      rcases hy with ⟨Cy, hCy, hby⟩
      refine ⟨Cx + Cy, add_nonneg hCx hCy, fun p ↦ ?_⟩
      calc ‖(x + y) p‖ ≤ ‖x p‖ + ‖y p‖ := norm_add_le _ _
        _ ≤ Cx * (1 + koranyiNorm p) ^ s + Cy * (1 + koranyiNorm p) ^ s :=
            add_le_add (hbx p) (hby p)
        _ = (Cx + Cy) * (1 + koranyiNorm p) ^ s := by ring
  | smul c x _ hx =>
      rcases hx with ⟨Cx, hCx, hbx⟩
      refine ⟨‖c‖ * Cx, mul_nonneg (norm_nonneg c) hCx, fun p ↦ ?_⟩
      calc ‖(c • x) p‖ = ‖c‖ * ‖x p‖ := by rw [Pi.smul_apply, smul_eq_mul, norm_mul]
        _ ≤ ‖c‖ * (Cx * (1 + koranyiNorm p) ^ s) :=
            mul_le_mul_of_nonneg_left (hbx p) (norm_nonneg c)
        _ = (‖c‖ * Cx) * (1 + koranyiNorm p) ^ s := by ring

/-- Haar integrability of `P * schwartzEval φ` for any homogeneous polynomial
`P ∈ homogPolySubmodule n s` and Schwartz test function `φ : SchwartzSpace n`. -/
theorem integrable_mul_schwartzEval_of_mem_homogPolySubmodule {n s : ℕ}
    {P : CRHeisenberg n → ℂ} (hP : P ∈ homogPolySubmodule n s) (φ : SchwartzSpace n) :
    Integrable (fun x : CRHeisenberg n ↦ P x * schwartzEval φ x)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let Q : ℝ := HomogeneousGroup.homDim (CRHeisenberg n)
  obtain ⟨CP, hCP, hbP⟩ := norm_le_of_mem_homogPolySubmodule hP
  obtain ⟨Cφ, hCφ, hbφ⟩ := (isSmoothRapidDecay_schwartzEval φ).bound_rpow ((s : ℝ) + Q + 1)
  have hcont : Continuous (fun x : CRHeisenberg n ↦ P x * schwartzEval φ x) :=
    (continuous_of_mem_homogPolySubmodule hP).mul (continuous_schwartzEval φ)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have hpt : ∀ x : CRHeisenberg n,
      ‖P x * schwartzEval φ x‖ₑ ≤
        ENNReal.ofReal (CP * 2 ^ s * Cφ) *
          ENNReal.ofReal ((1 + HomogeneousGroup.homNorm x) ^ (-(Q + 1))) := fun x ↦ by
    have hK_le : 1 + koranyiNorm x ≤ 2 * (1 + HomogeneousGroup.homNorm x) := by
      linarith [koranyiNorm_le_two_mul_homNorm x, HomogeneousGroup.homNorm_nonneg x]
    have h1h_pos : 0 < 1 + HomogeneousGroup.homNorm x := by
      linarith [HomogeneousGroup.homNorm_nonneg x]
    have hPs : ‖P x‖ ≤ CP * 2 ^ s * (1 + HomogeneousGroup.homNorm x) ^ s := by
      have hpow : (1 + koranyiNorm x) ^ s ≤ 2 ^ s * (1 + HomogeneousGroup.homNorm x) ^ s :=
        (pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg x]) hK_le s).trans_eq (mul_pow _ _ _)
      calc ‖P x‖ ≤ CP * (1 + koranyiNorm x) ^ s := hbP x
        _ ≤ CP * (2 ^ s * (1 + HomogeneousGroup.homNorm x) ^ s) :=
            mul_le_mul_of_nonneg_left hpow hCP
        _ = CP * 2 ^ s * (1 + HomogeneousGroup.homNorm x) ^ s := by ring
    have hrpow_comb :
        (1 + HomogeneousGroup.homNorm x) ^ s *
          (1 + HomogeneousGroup.homNorm x) ^ (-((s : ℝ) + Q + 1)) =
        (1 + HomogeneousGroup.homNorm x) ^ (-(Q + 1)) := by
      rw [← Real.rpow_natCast _ s, ← Real.rpow_add h1h_pos]
      congr 1
      ring
    have hmul_le : ‖P x * schwartzEval φ x‖ ≤
        (CP * 2 ^ s * Cφ) * (1 + HomogeneousGroup.homNorm x) ^ (-(Q + 1)) := by
      rw [norm_mul]
      calc ‖P x‖ * ‖schwartzEval φ x‖
          ≤ (CP * 2 ^ s * (1 + HomogeneousGroup.homNorm x) ^ s) *
              (Cφ * (1 + HomogeneousGroup.homNorm x) ^ (-((s : ℝ) + Q + 1))) :=
            mul_le_mul hPs (hbφ x) (norm_nonneg _) (by positivity)
        _ = (CP * 2 ^ s * Cφ) * ((1 + HomogeneousGroup.homNorm x) ^ s *
              (1 + HomogeneousGroup.homNorm x) ^ (-((s : ℝ) + Q + 1))) := by ring
        _ = (CP * 2 ^ s * Cφ) * (1 + HomogeneousGroup.homNorm x) ^ (-(Q + 1)) := by
            rw [hrpow_comb]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hmul_le
  have hm : Measurable (fun x : CRHeisenberg n ↦
      ENNReal.ofReal ((1 + HomogeneousGroup.homNorm x) ^ (-(Q + 1)))) :=
    (ENNReal.continuous_ofReal.comp ((continuous_const.add
      HomogeneousGroup.continuous_homNorm).rpow_const fun x ↦
        Or.inl (by change 1 + HomogeneousGroup.homNorm x ≠ 0
                   linarith [HomogeneousGroup.homNorm_nonneg x]))).measurable
  rw [HasFiniteIntegral]
  calc ∫⁻ x : CRHeisenberg n, ‖P x * schwartzEval φ x‖ₑ ∂μ
      ≤ ∫⁻ x : CRHeisenberg n, ENNReal.ofReal (CP * 2 ^ s * Cφ) *
          ENNReal.ofReal ((1 + HomogeneousGroup.homNorm x) ^ (-(Q + 1))) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (CP * 2 ^ s * Cφ) *
          ∫⁻ x : CRHeisenberg n,
            ENNReal.ofReal ((1 + HomogeneousGroup.homNorm x) ^ (-(Q + 1))) ∂μ :=
        lintegral_const_mul _ hm
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (HomogeneousGroup.lintegral_one_add_homNorm_rpow_lt_top (G := CRHeisenberg n)
          (by dsimp [Q]; linarith))

/-- Polynomial-additivity of `PaperLib.CRHeisenberg.heisenbergDiffDelta` on Schwartz functions. -/
theorem heisenbergDiffDelta_schwartz_add_left {n s : ℕ} {P₁ P₂ : CRHeisenberg n → ℂ}
    (hP₁ : P₁ ∈ homogPolySubmodule n s) (hP₂ : P₂ ∈ homogPolySubmodule n s)
    (lam : ℝ) (φ : SchwartzSpace n) :
    heisenbergDiffDelta (fun x ↦ P₁ x + P₂ x) lam (schwartzEval φ) =
      heisenbergDiffDelta P₁ lam (schwartzEval φ) +
        heisenbergDiffDelta P₂ lam (schwartzEval φ) :=
  heisenbergDiffDelta_add_left lam
    (integrable_mul_schwartzEval_of_mem_homogPolySubmodule hP₁ φ)
    (integrable_mul_schwartzEval_of_mem_homogPolySubmodule hP₂ φ)

/-- Schwartz-additivity of `PaperLib.CRHeisenberg.heisenbergDiffDelta` for a homogeneous
polynomial. -/
theorem heisenbergDiffDelta_schwartz_add_right {n s : ℕ} {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s) (lam : ℝ) (φ ψ : SchwartzSpace n) :
    heisenbergDiffDelta P lam (schwartzEval (φ + ψ)) =
      heisenbergDiffDelta P lam (schwartzEval φ) +
        heisenbergDiffDelta P lam (schwartzEval ψ) := by
  have hfun : schwartzEval (φ + ψ) = fun x ↦ schwartzEval φ x + schwartzEval ψ x :=
    funext (schwartzEval_add φ ψ)
  rw [hfun]
  exact heisenbergDiffDelta_add_right P lam
    (integrable_mul_schwartzEval_of_mem_homogPolySubmodule hP φ)
    (integrable_mul_schwartzEval_of_mem_homogPolySubmodule hP ψ)

/-- Polynomial-scaling of `PaperLib.CRHeisenberg.heisenbergDiffDelta` on Schwartz functions. -/
theorem heisenbergDiffDelta_schwartz_smul_left {n s : ℕ} (c : ℂ) {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s) (lam : ℝ) (φ : SchwartzSpace n) :
    heisenbergDiffDelta (fun x ↦ c * P x) lam (schwartzEval φ) =
      c • heisenbergDiffDelta P lam (schwartzEval φ) :=
  heisenbergDiffDelta_smul_left c P lam
    (integrable_mul_schwartzEval_of_mem_homogPolySubmodule hP φ)

/-- Schwartz-scaling of `PaperLib.CRHeisenberg.heisenbergDiffDelta` for a homogeneous polynomial. -/
theorem heisenbergDiffDelta_schwartz_smul_right {n s : ℕ} {P : CRHeisenberg n → ℂ}
    (hP : P ∈ homogPolySubmodule n s) (lam : ℝ) (c : ℂ) (φ : SchwartzSpace n) :
    heisenbergDiffDelta P lam (schwartzEval (c • φ)) =
      c • heisenbergDiffDelta P lam (schwartzEval φ) := by
  have hfun : schwartzEval (c • φ) = fun x ↦ c * schwartzEval φ x :=
    funext (schwartzEval_smul c φ)
  rw [hfun]
  exact heisenbergDiffDelta_smul_right P lam c
    (integrable_mul_schwartzEval_of_mem_homogPolySubmodule hP φ)

end DiffDelta

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness on `CRHeisenberg 1`: evaluating `subLaplacianMultiplier` on the
ground-state vector `bargmannBasis lam hlam 1 0` scales by `|lam| ^ (-γ)`. -/
theorem subLaplacianMultiplier_groundState {lam : ℝ} (hlam : lam ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    subLaplacianMultiplier lam hlam 1 γ (bargmannBasis lam hlam 1 0) =
      ((|lam| ^ (-γ) : ℝ) : ℂ) • bargmannBasis lam hlam 1 0 := by
  simpa using subLaplacianMultiplier_apply_basis hlam hγ (n := 1) 0

end NonVacuity

end PaperLib.CRHeisenberg
