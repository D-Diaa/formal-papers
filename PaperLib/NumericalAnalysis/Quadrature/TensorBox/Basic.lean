module

public import PaperLib.Analysis.StokesOseenExterior.BoxIntegralRepresentation
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Closed Axis-Aligned Boxes, Tensor-Product Quadrature, and Polynomial Exactness

Develops box topology, compactness, and measure equivalence for canonical axis-aligned boxes
`TauCeti.PDE.closedBox` and `FiniteElement.openBox` in `EuclideanSpace ℝ (Fin d)`,
dimension-generic tensor-product unit quadrature `Quadrature.tensorProdEval`, affine-mapped box
quadrature `Quadrature.boxEval`, tensor Gauss–Legendre rules `Quadrature.tensorGaussLegendreEval`
and `Quadrature.boxGaussLegendreEval`, weight-norm stability bounds, multi-dimensional affine
pullback and product-separation integral identities, and exact integration on
`FiniteElement.coordPolySubmodule` and `FiniteElement.totalDegreePolySubmodule`.

## Main declarations

* `Quadrature.openBox_subset_closedBox`, `Quadrature.convex_closedBox`,
  `Quadrature.isClosed_closedBox`, `Quadrature.isCompact_closedBox`,
  `Quadrature.nonempty_closedBox`, `Quadrature.closure_openBox_eq_closedBox`,
  `Quadrature.boxAffineMap_mapsTo_closedBox`, `Quadrature.preimage_boxAffineMap_closedBox`,
  `Quadrature.volume_closedBox`, `Quadrature.openBox_ae_eq_closedBox`,
  `Quadrature.integral_openBox_eq_integral_closedBox`.
* `Quadrature.tensorProdEval`, `Quadrature.tensorProdWeightNorm`, `Quadrature.boxEval`,
  `Quadrature.tensorGaussLegendreEval`, `Quadrature.boxGaussLegendreEval`,
  `Quadrature.boxEval_eq_tensorProdEval_jacobian`, `Quadrature.boxEval_eq_tensorProdEval_det`,
  `Quadrature.norm_tensorProdEval_le`, `Quadrature.norm_boxEval_le`.
* `Quadrature.integral_openBox_eq_affine_pullback`,
  `Quadrature.integral_openBox_eq_affine_pullback_real`, `Quadrature.tensorProdEval_prod`,
  `Quadrature.integral_openBox_zero_one_prod`, `Quadrature.integral_openBox_zero_one_monomialFun`,
  `Quadrature.tensorProdEval_eq_integral_of_mem_coordPolySubmodule`,
  `Quadrature.boxEval_eq_integral_of_mem_coordPolySubmodule`,
  `Quadrature.tensorProdEval_eq_integral_of_mem_totalDegreePolySubmodule`,
  `Quadrature.boxEval_eq_integral_of_mem_totalDegreePolySubmodule`,
  `Quadrature.tensorGaussLegendreEval_eq_integral_of_mem_coordPolySubmodule`,
  `Quadrature.boxGaussLegendreEval_eq_integral_of_mem_coordPolySubmodule`,
  `Quadrature.tensorGaussLegendreEval_eq_integral_of_mem_totalDegreePolySubmodule`,
  `Quadrature.boxGaussLegendreEval_eq_integral_of_mem_totalDegreePolySubmodule`.
-/

@[expose] public section

open MeasureTheory

namespace Quadrature

/-! ### Closed axis-aligned boxes in `EuclideanSpace ℝ (Fin d)` -/

section ClosedBox

variable {d : ℕ}

/-- Every open box `FiniteElement.openBox a b` is contained in `TauCeti.PDE.closedBox a b`. -/
theorem openBox_subset_closedBox (a b : Fin d → ℝ) :
    (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))) ⊆ TauCeti.PDE.closedBox a b := by
  intro x hx
  rw [TauCeti.PDE.mem_closedBox]
  rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hx
  exact fun i ↦ ⟨(hx i).1.le, (hx i).2.le⟩

/-- Every `TauCeti.PDE.closedBox a b` is convex. -/
theorem convex_closedBox (a b : Fin d → ℝ) : Convex ℝ (TauCeti.PDE.closedBox a b) := by
  intro x hx y hy c t hc ht hct
  rw [TauCeti.PDE.mem_closedBox] at hx hy ⊢
  intro i
  have hxi := hx i; have hyi := hy i
  have ha : a i = c * a i + t * a i := by linear_combination -a i * hct
  have hb : b i = c * b i + t * b i := by linear_combination -b i * hct
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    ⟨by nlinarith [hxi.1, hyi.1], by nlinarith [hxi.2, hyi.2]⟩

/-- Every `TauCeti.PDE.closedBox a b` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_closedBox (a b : Fin d → ℝ) : IsClosed (TauCeti.PDE.closedBox a b) := by
  have hEq : TauCeti.PDE.closedBox a b = ⋂ i : Fin d,
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (a i) (b i) := by
    ext x; simp [TauCeti.PDE.mem_closedBox, Set.mem_Icc]
  rw [hEq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

/-- Every `TauCeti.PDE.closedBox a b` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_closedBox (a b : Fin d → ℝ) : IsCompact (TauCeti.PDE.closedBox a b) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    √(∑ i : Fin d, (max |a i| |b i|) ^ 2)).of_isClosed_subset (isClosed_closedBox a b) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hxi := (TauCeti.PDE.mem_closedBox.mp hx) i
  have hle : |x i| ≤ max |a i| |b i| := abs_le.mpr
    ⟨by linarith [neg_abs_le (a i), le_max_left |a i| |b i|],
     by linarith [le_abs_self (b i), le_max_right |a i| |b i|]⟩
  simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg (x i)]) hle

/-- Whenever `∀ i, a i ≤ b i`, `TauCeti.PDE.closedBox a b` is nonempty. -/
theorem nonempty_closedBox {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) :
    (TauCeti.PDE.closedBox a b).Nonempty :=
  ⟨WithLp.toLp 2 a, TauCeti.PDE.mem_closedBox.mpr fun i ↦ ⟨le_rfl, hab i⟩⟩

/-- The closure of a nonempty open box `FiniteElement.openBox a b` is
`TauCeti.PDE.closedBox a b`. -/
theorem closure_openBox_eq_closedBox {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    closure (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))) =
      TauCeti.PDE.closedBox a b := by
  refine subset_antisymm
    (closure_minimal (openBox_subset_closedBox a b) (isClosed_closedBox a b)) fun x hx ↦ ?_
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (a i + b i) / 2)
  let y : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦ (1 - ((m : ℝ) + 2)⁻¹) • x + ((m : ℝ) + 2)⁻¹ • c
  have hy_mem : ∀ m : ℕ, y m ∈ (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))) := by
    intro m; rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff]; intro i
    have hm_pos : (0 : ℝ) < ((m : ℝ) + 2)⁻¹ := by positivity
    have hm_lt : ((m : ℝ) + 2)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    have hci : a i < c i ∧ c i < b i := ⟨by dsimp [c]; linarith [hab i],
      by dsimp [c]; linarith [hab i]⟩
    have hxi := (TauCeti.PDE.mem_closedBox.mp hx) i
    change a i < (1 - ((m : ℝ) + 2)⁻¹) * x i + ((m : ℝ) + 2)⁻¹ * c i ∧
      (1 - ((m : ℝ) + 2)⁻¹) * x i + ((m : ℝ) + 2)⁻¹ * c i < b i
    exact ⟨by nlinarith, by nlinarith⟩
  have hinv : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hy_lim : Filter.Tendsto y Filter.atTop (nhds x) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul_const x
    simpa using h1.add (hinv.smul_const c)
  exact mem_closure_of_tendsto hy_lim (Filter.Eventually.of_forall hy_mem)

/-- `FiniteElement.boxAffineMap a b` maps `TauCeti.PDE.closedBox 0 1` into
`TauCeti.PDE.closedBox a b` when `∀ i, a i ≤ b i`. -/
theorem boxAffineMap_mapsTo_closedBox {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) :
    Set.MapsTo (FiniteElement.boxAffineMap a b)
      (TauCeti.PDE.closedBox 0 1) (TauCeti.PDE.closedBox a b) := by
  intro x hx
  rw [TauCeti.PDE.mem_closedBox]
  intro i
  have hxi := (TauCeti.PDE.mem_closedBox.mp hx) i
  simp only [Pi.zero_apply, Pi.one_apply] at hxi
  have hi : 0 ≤ b i - a i := sub_nonneg.mpr (hab i)
  rw [FiniteElement.boxAffineMap_apply]
  exact ⟨by nlinarith [hxi.1], by nlinarith [hxi.2]⟩

/-- Preimage of `TauCeti.PDE.closedBox a b` under `FiniteElement.boxAffineMap a b` is
`TauCeti.PDE.closedBox 0 1` when `∀ i, a i < b i`. -/
theorem preimage_boxAffineMap_closedBox {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    (FiniteElement.boxAffineMap a b) ⁻¹' TauCeti.PDE.closedBox a b =
      TauCeti.PDE.closedBox 0 1 := by
  ext x
  simp only [Set.mem_preimage, TauCeti.PDE.mem_closedBox, FiniteElement.boxAffineMap_apply,
    Pi.zero_apply, Pi.one_apply]
  refine forall_congr' fun i ↦ ?_
  have hi : 0 < b i - a i := sub_pos.mpr (hab i)
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- Volume of `TauCeti.PDE.closedBox a b` equals `ENNReal.ofReal (∏ i, (b i - a i))` when
`∀ i, a i ≤ b i`. -/
theorem volume_closedBox {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) :
    volume (TauCeti.PDE.closedBox a b) = ENNReal.ofReal (∏ i : Fin d, (b i - a i)) := by
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      TauCeti.PDE.closedBox a b = Set.Icc a b := by
    ext x; simp [TauCeti.PDE.mem_closedBox, Pi.le_def, forall_and]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (isClosed_closedBox a b).measurableSet.nullMeasurableSet, hpre, Real.volume_Icc_pi,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.mpr (hab i)]

/-- `FiniteElement.openBox a b` and `TauCeti.PDE.closedBox a b` agree almost everywhere when
`∀ i, a i ≤ b i`. -/
theorem openBox_ae_eq_closedBox {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) :
    (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
      TauCeti.PDE.closedBox a b := by
  refine measure_symmDiff_eq_zero_iff.mp ?_
  have hsub := openBox_subset_closedBox a b
  rw [symmDiff_of_le hsub]
  have hdiff := measure_sdiff hsub (FiniteElement.openBox a b).isOpen.nullMeasurableSet
    (FiniteElement.volume_openBox_ne_top a b)
  rw [volume_closedBox hab, FiniteElement.volume_openBox_of_le hab, tsub_self] at hdiff
  exact hdiff

/-- Set integrals over `FiniteElement.openBox a b` and `TauCeti.PDE.closedBox a b` agree whenever
`∀ i, a i ≤ b i`. -/
theorem integral_openBox_eq_integral_closedBox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (f : EuclideanSpace ℝ (Fin d) → E) :
    (∫ x in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))), f x) =
      ∫ x in TauCeti.PDE.closedBox a b, f x :=
  setIntegral_congr_set (openBox_ae_eq_closedBox hab)

end ClosedBox

/-! ### Tensor-product unit and box quadrature rules -/

section TensorBoxEval

/-- Evaluation of the `d`-dimensional tensor-product quadrature rule built from 1D unit rules
`rules : ∀ i : Fin d, UnitRule (n i)` on `[0, 1]^d`. -/
def tensorProdEval {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) (f : EuclideanSpace ℝ (Fin d) → E) : E :=
  ∑ idx : (i : Fin d) → Fin (n i),
    (∏ i : Fin d, (rules i).weights (idx i)) •
      f (WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i)))

theorem tensorProdEval_def {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) :
    tensorProdEval (E := E) rules = fun f ↦ ∑ idx : (i : Fin d) → Fin (n i),
      (∏ i : Fin d, (rules i).weights (idx i)) •
        f (WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i))) := rfl

@[simp, grind =]
theorem tensorProdEval_apply {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) (f : EuclideanSpace ℝ (Fin d) → E) :
    tensorProdEval rules f = ∑ idx : (i : Fin d) → Fin (n i),
      (∏ i : Fin d, (rules i).weights (idx i)) •
        f (WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i))) := rfl

theorem tensorProdEval_zero {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) : tensorProdEval rules (fun _ ↦ (0 : E)) = 0 := by
  simp [tensorProdEval_apply]

theorem tensorProdEval_add {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) (f g : EuclideanSpace ℝ (Fin d) → E) :
    tensorProdEval rules (fun x ↦ f x + g x) = tensorProdEval rules f + tensorProdEval rules g := by
  simp [tensorProdEval_apply, smul_add, Finset.sum_add_distrib]

theorem tensorProdEval_sub {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) (f g : EuclideanSpace ℝ (Fin d) → E) :
    tensorProdEval rules (fun x ↦ f x - g x) = tensorProdEval rules f - tensorProdEval rules g := by
  simp [tensorProdEval_apply, smul_sub, Finset.sum_sub_distrib]

theorem tensorProdEval_smul {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → E) :
    tensorProdEval rules (fun x ↦ c • f x) = c • tensorProdEval rules f := by
  simp only [tensorProdEval_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

theorem tensorProdEval_const {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) (c : E) :
    tensorProdEval rules (fun _ ↦ c) = (∏ i : Fin d, ∑ j : Fin (n i), (rules i).weights j) • c := by
  rw [tensorProdEval_apply, ← Finset.sum_smul, Fintype.prod_sum]

theorem tensorProdEval_congr {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) {f g : EuclideanSpace ℝ (Fin d) → E}
    (h : ∀ idx : (i : Fin d) → Fin (n i),
      f (WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i))) =
        g (WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i)))) :
    tensorProdEval rules f = tensorProdEval rules g :=
  Finset.sum_congr rfl fun idx _ ↦ by rw [h idx]

theorem tensorProdEval_congr_on_closedBox {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {rules : ∀ i : Fin d, UnitRule (n i)}
    (hrules : ∀ i, (rules i).IsInUnitInterval) {f g : EuclideanSpace ℝ (Fin d) → E}
    (h : Set.EqOn f g (TauCeti.PDE.closedBox 0 1)) :
    tensorProdEval rules f = tensorProdEval rules g :=
  tensorProdEval_congr rules fun idx ↦ h (TauCeti.PDE.mem_closedBox.mpr fun i ↦ by
    simpa using (UnitRule.isInUnitInterval_iff _).mp (hrules i) (idx i))

theorem tensorProdEval_nonneg {d : ℕ} {n : Fin d → ℕ} {rules : ∀ i : Fin d, UnitRule (n i)}
    (hw : ∀ i j, 0 ≤ (rules i).weights j) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ idx : (i : Fin d) → Fin (n i),
      0 ≤ f (WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i)))) :
    0 ≤ tensorProdEval rules f :=
  Finset.sum_nonneg fun idx _ ↦ smul_nonneg (Finset.prod_nonneg fun i _ ↦ hw i (idx i)) (hf idx)

theorem tensorProdEval_mono {d : ℕ} {n : Fin d → ℕ} {rules : ∀ i : Fin d, UnitRule (n i)}
    (hw : ∀ i j, 0 ≤ (rules i).weights j) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : ∀ idx : (i : Fin d) → Fin (n i),
      f (WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i))) ≤
        g (WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i)))) :
    tensorProdEval rules f ≤ tensorProdEval rules g :=
  Finset.sum_le_sum fun idx _ ↦
    smul_le_smul_of_nonneg_left (hfg idx) (Finset.prod_nonneg fun i _ ↦ hw i (idx i))

/-- Tensor-product `ℓ¹` weight norm `∏ i, (rules i).weightNorm`. -/
def tensorProdWeightNorm {d : ℕ} {n : Fin d → ℕ} (rules : ∀ i : Fin d, UnitRule (n i)) : ℝ :=
  ∏ i : Fin d, (rules i).weightNorm

theorem tensorProdWeightNorm_def {d : ℕ} {n : Fin d → ℕ} (rules : ∀ i : Fin d, UnitRule (n i)) :
    tensorProdWeightNorm rules = ∏ i : Fin d, (rules i).weightNorm := rfl

@[simp, grind =]
theorem tensorProdWeightNorm_apply {d : ℕ} {n : Fin d → ℕ} (rules : ∀ i : Fin d, UnitRule (n i)) :
    tensorProdWeightNorm rules = ∏ i : Fin d, (rules i).weightNorm := rfl

theorem tensorProdWeightNorm_nonneg {d : ℕ} {n : Fin d → ℕ}
    (rules : ∀ i : Fin d, UnitRule (n i)) : 0 ≤ tensorProdWeightNorm rules :=
  Finset.prod_nonneg fun i _ ↦ (rules i).weightNorm_nonneg

theorem tensorProdWeightNorm_eq_sum_abs {d : ℕ} {n : Fin d → ℕ}
    (rules : ∀ i : Fin d, UnitRule (n i)) :
    tensorProdWeightNorm rules =
      ∑ idx : (i : Fin d) → Fin (n i), |∏ i : Fin d, (rules i).weights (idx i)| := by
  rw [tensorProdWeightNorm_apply]
  simp_rw [UnitRule.weightNorm_apply, Fintype.prod_sum, Finset.abs_prod]

theorem tensorProdWeightNorm_eq_one_of_isPositive {d : ℕ} {n deg : Fin d → ℕ}
    {rules : ∀ i : Fin d, UnitRule (n i)} (hpos : ∀ i, (rules i).IsPositive)
    (hdeg : ∀ i, (rules i).IsExactOfDegree (deg i)) : tensorProdWeightNorm rules = 1 :=
  Finset.prod_eq_one fun i _ ↦ UnitRule.weightNorm_eq_one_of_isPositive (hpos i) (hdeg i)

theorem one_le_tensorProdWeightNorm_of_isExactOfDegree {d : ℕ} {n deg : Fin d → ℕ}
    {rules : ∀ i : Fin d, UnitRule (n i)} (hdeg : ∀ i, (rules i).IsExactOfDegree (deg i)) :
    1 ≤ tensorProdWeightNorm rules := by
  exact Finset.prod_induction _ (fun x ↦ (1 : ℝ) ≤ x)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun i _ ↦
    UnitRule.one_le_weightNorm_of_isExactOfDegree (hdeg i)

/-- Stability bound for `tensorProdEval` in terms of `tensorProdWeightNorm`. -/
theorem norm_tensorProdEval_le {d : ℕ} {n : Fin d → ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (rules : ∀ i : Fin d, UnitRule (n i)) {f : EuclideanSpace ℝ (Fin d) → E}
    {C : ℝ} (hf : ∀ idx : (i : Fin d) → Fin (n i),
      ‖f (WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i)))‖ ≤ C) :
    ‖tensorProdEval rules f‖ ≤ tensorProdWeightNorm rules * C := by
  calc ‖tensorProdEval rules f‖
      ≤ ∑ idx : (i : Fin d) → Fin (n i), |∏ i : Fin d, (rules i).weights (idx i)| *
          ‖f (WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i)))‖ :=
        (norm_sum_le _ _).trans_eq (by simp_rw [norm_smul, Real.norm_eq_abs])
    _ ≤ ∑ idx : (i : Fin d) → Fin (n i), |∏ i : Fin d, (rules i).weights (idx i)| * C := by
        gcongr with idx; exact hf idx
    _ = tensorProdWeightNorm rules * C := by
        rw [← Finset.sum_mul, tensorProdWeightNorm_eq_sum_abs]

theorem norm_tensorProdEval_le_of_closedBox {d : ℕ} {n : Fin d → ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {rules : ∀ i : Fin d, UnitRule (n i)}
    (hrules : ∀ i, (rules i).IsInUnitInterval) {f : EuclideanSpace ℝ (Fin d) → E} {C : ℝ}
    (hf : ∀ x ∈ TauCeti.PDE.closedBox 0 1, ‖f x‖ ≤ C) :
    ‖tensorProdEval rules f‖ ≤ tensorProdWeightNorm rules * C :=
  norm_tensorProdEval_le rules fun idx ↦ hf _ (TauCeti.PDE.mem_closedBox.mpr fun i ↦ by
    simpa using (UnitRule.isInUnitInterval_iff _).mp (hrules i) (idx i))

/-- Tensor-product quadrature mapped affinely onto the physical box `[a, b]` via
`FiniteElement.boxAffineMap a b` and Jacobian `∏ i, (b i - a i)`. -/
noncomputable def boxEval {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) (a b : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → E) : E :=
  (∏ i : Fin d, (b i - a i)) •
    tensorProdEval rules (fun x ↦ f (FiniteElement.boxAffineMap a b x))

theorem boxEval_def {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) (a b : Fin d → ℝ) :
    boxEval (E := E) rules a b = fun f ↦ (∏ i : Fin d, (b i - a i)) •
      tensorProdEval rules (fun x ↦ f (FiniteElement.boxAffineMap a b x)) := rfl

@[simp, grind =]
theorem boxEval_apply {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) (a b : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → E) :
    boxEval rules a b f = (∏ i : Fin d, (b i - a i)) •
      tensorProdEval rules (fun x ↦ f (FiniteElement.boxAffineMap a b x)) := rfl

theorem boxEval_eq_tensorProdEval_jacobian {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (rules : ∀ i : Fin d, UnitRule (n i)) (a b : Fin d → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → E) :
    boxEval rules a b f = tensorProdEval rules (fun x ↦
      (∏ i : Fin d, (b i - a i)) • f (FiniteElement.boxAffineMap a b x)) := by
  rw [boxEval_apply, tensorProdEval_smul]

theorem boxEval_eq_tensorProdEval_det {d : ℕ} {n : Fin d → ℕ}
    (rules : ∀ i : Fin d, UnitRule (n i)) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    boxEval rules a b f = tensorProdEval rules (fun x ↦ f (FiniteElement.boxAffineMap a b x) *
      LinearMap.det ((FiniteElement.boxLinearEquiv hab :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).toLinearMap)) := by
  rw [boxEval_eq_tensorProdEval_jacobian, FiniteElement.det_boxLinearEquiv hab]
  exact tensorProdEval_congr rules fun _ ↦ by simp [smul_eq_mul, mul_comm]

theorem boxEval_zero {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) (a b : Fin d → ℝ) :
    boxEval rules a b (fun _ ↦ (0 : E)) = 0 := by simp [boxEval_apply]

theorem boxEval_add {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) (a b : Fin d → ℝ) (f g : EuclideanSpace ℝ (Fin d) → E) :
    boxEval rules a b (fun y ↦ f y + g y) = boxEval rules a b f + boxEval rules a b g := by
  rw [boxEval_apply, tensorProdEval_add, smul_add, ← boxEval_apply, ← boxEval_apply]

theorem boxEval_sub {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) (a b : Fin d → ℝ) (f g : EuclideanSpace ℝ (Fin d) → E) :
    boxEval rules a b (fun y ↦ f y - g y) = boxEval rules a b f - boxEval rules a b g := by
  rw [boxEval_apply, tensorProdEval_sub, smul_sub, ← boxEval_apply, ← boxEval_apply]

theorem boxEval_smul {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) (a b : Fin d → ℝ) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → E) :
    boxEval rules a b (fun y ↦ c • f y) = c • boxEval rules a b f := by
  rw [boxEval_apply, tensorProdEval_smul, smul_comm, ← boxEval_apply]

theorem boxEval_const {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) (a b : Fin d → ℝ) (c : E) :
    boxEval rules a b (fun _ ↦ c) =
      ((∏ i : Fin d, (b i - a i)) * ∏ i : Fin d, ∑ j : Fin (n i), (rules i).weights j) • c := by
  rw [boxEval_apply, tensorProdEval_const, smul_smul]

theorem boxEval_congr {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (rules : ∀ i : Fin d, UnitRule (n i)) (a b : Fin d → ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → E}
    (h : ∀ idx : (i : Fin d) → Fin (n i),
      f (FiniteElement.boxAffineMap a b (WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i)))) =
        g (FiniteElement.boxAffineMap a b (WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i))))) :
    boxEval rules a b f = boxEval rules a b g :=
  congrArg ((∏ i : Fin d, (b i - a i)) • ·) (tensorProdEval_congr rules h)

theorem boxEval_congr_on_closedBox {d : ℕ} {n : Fin d → ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {rules : ∀ i : Fin d, UnitRule (n i)}
    (hrules : ∀ i, (rules i).IsInUnitInterval) {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    {f g : EuclideanSpace ℝ (Fin d) → E} (h : Set.EqOn f g (TauCeti.PDE.closedBox a b)) :
    boxEval rules a b f = boxEval rules a b g :=
  congrArg ((∏ i : Fin d, (b i - a i)) • ·)
    (tensorProdEval_congr_on_closedBox hrules fun _ hx ↦ h (boxAffineMap_mapsTo_closedBox hab hx))

theorem boxEval_nonneg {d : ℕ} {n : Fin d → ℕ} {rules : ∀ i : Fin d, UnitRule (n i)}
    (hw : ∀ i j, 0 ≤ (rules i).weights j) {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ idx : (i : Fin d) → Fin (n i), 0 ≤ f (FiniteElement.boxAffineMap a b
      (WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i))))) :
    0 ≤ boxEval rules a b f :=
  smul_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hab i)) (tensorProdEval_nonneg hw hf)

theorem boxEval_mono {d : ℕ} {n : Fin d → ℕ} {rules : ∀ i : Fin d, UnitRule (n i)}
    (hw : ∀ i j, 0 ≤ (rules i).weights j) {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : ∀ idx : (i : Fin d) → Fin (n i),
      f (FiniteElement.boxAffineMap a b (WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i)))) ≤
        g (FiniteElement.boxAffineMap a b (WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i))))) :
    boxEval rules a b f ≤ boxEval rules a b g :=
  smul_le_smul_of_nonneg_left (tensorProdEval_mono hw hfg)
    (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hab i))

/-- Stability bound for `boxEval` in terms of box volume and `tensorProdWeightNorm`. -/
theorem norm_boxEval_le {d : ℕ} {n : Fin d → ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (rules : ∀ i : Fin d, UnitRule (n i)) {a b : Fin d → ℝ}
    (hab : ∀ i, a i ≤ b i) {f : EuclideanSpace ℝ (Fin d) → E} {C : ℝ}
    (hf : ∀ idx : (i : Fin d) → Fin (n i),
      ‖f (FiniteElement.boxAffineMap a b (WithLp.toLp 2 (fun i ↦ (rules i).nodes (idx i))))‖ ≤ C) :
    ‖boxEval rules a b f‖ ≤ (∏ i : Fin d, (b i - a i)) * tensorProdWeightNorm rules * C := by
  have hJ : 0 ≤ ∏ i : Fin d, (b i - a i) := Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hab i)
  rw [boxEval_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hJ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_tensorProdEval_le rules hf) hJ

theorem norm_boxEval_le_of_closedBox {d : ℕ} {n : Fin d → ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {rules : ∀ i : Fin d, UnitRule (n i)}
    (hrules : ∀ i, (rules i).IsInUnitInterval) {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    {f : EuclideanSpace ℝ (Fin d) → E} {C : ℝ} (hf : ∀ y ∈ TauCeti.PDE.closedBox a b, ‖f y‖ ≤ C) :
    ‖boxEval rules a b f‖ ≤ (∏ i : Fin d, (b i - a i)) * tensorProdWeightNorm rules * C :=
  norm_boxEval_le rules hab fun idx ↦ hf _ (boxAffineMap_mapsTo_closedBox hab
    (TauCeti.PDE.mem_closedBox.mpr fun i ↦ by
      simpa using (UnitRule.isInUnitInterval_iff _).mp (hrules i) (idx i)))

/-- Isotropic `(k + 1)^d`-point tensor-product Gauss–Legendre quadrature on `[0, 1]^d`. -/
noncomputable def tensorGaussLegendreEval (d k : ℕ) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : EuclideanSpace ℝ (Fin d) → E) : E :=
  tensorProdEval (fun _ : Fin d ↦ gaussLegendreUnitRule k) f

theorem tensorGaussLegendreEval_def (d k : ℕ) {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    tensorGaussLegendreEval (E := E) d k =
      tensorProdEval (fun _ : Fin d ↦ gaussLegendreUnitRule k) := rfl

@[simp, grind =]
theorem tensorGaussLegendreEval_apply (d k : ℕ) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : EuclideanSpace ℝ (Fin d) → E) :
    tensorGaussLegendreEval d k f =
      tensorProdEval (fun _ : Fin d ↦ gaussLegendreUnitRule k) f := rfl

/-- Isotropic `(k + 1)^d`-point tensor-product Gauss–Legendre quadrature on `[a, b]`. -/
noncomputable def boxGaussLegendreEval (d k : ℕ) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → E) : E :=
  boxEval (fun _ : Fin d ↦ gaussLegendreUnitRule k) a b f

theorem boxGaussLegendreEval_def (d k : ℕ) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : Fin d → ℝ) :
    boxGaussLegendreEval (E := E) d k a b =
      boxEval (fun _ : Fin d ↦ gaussLegendreUnitRule k) a b := rfl

@[simp, grind =]
theorem boxGaussLegendreEval_apply (d k : ℕ) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → E) :
    boxGaussLegendreEval d k a b f = boxEval (fun _ : Fin d ↦ gaussLegendreUnitRule k) a b f := rfl

theorem tensorProdWeightNorm_gaussLegendre (d k : ℕ) :
    tensorProdWeightNorm (fun _ : Fin d ↦ gaussLegendreUnitRule k) = 1 :=
  tensorProdWeightNorm_eq_one_of_isPositive
    (fun _ ↦ isPositive_gaussLegendreUnitRule k) (fun _ ↦ isExactOfDegree_gaussLegendreUnitRule k)

end TensorBoxEval

/-! ### Multi-dimensional box integrals and polynomial exactness -/

section BoxIntegralsAndExactness

/-- Affine change of variables for set integrals on `FiniteElement.openBox a b` when
`∀ i, a i < b i`. -/
theorem integral_openBox_eq_affine_pullback {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (f : EuclideanSpace ℝ (Fin d) → E) :
    (∫ y in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))), f y) =
      (∏ i : Fin d, (b i - a i)) •
        ∫ x in (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))),
          f (FiniteElement.boxAffineMap a b x) := by
  let e := FiniteElement.boxLinearEquiv hab
  let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 a
  let φ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    e.toHomeomorph.trans (Homeomorph.addRight c)
  have hφ_eq : (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      FiniteElement.boxAffineMap a b :=
    funext fun x ↦ (FiniteElement.boxAffineMap_eq_boxLinearEquiv_add hab x).symm
  have hdet : LinearMap.det (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∏ i : Fin d, (b i - a i) := FiniteElement.det_boxLinearEquiv hab
  have hJ_pos : 0 < ∏ i : Fin d, (b i - a i) := Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab i)
  have hmap_e : Measure.map (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) volume =
      ENNReal.ofReal (∏ i : Fin d, (b i - a i))⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    change Measure.map ((e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) volume = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (f := (e : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
      (hdet ▸ hJ_pos.ne'), hdet, abs_of_pos (inv_pos.mpr hJ_pos)]
  have hmap_φ : Measure.map (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) volume =
      ENNReal.ofReal (∏ i : Fin d, (b i - a i))⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hcomp : (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        (Homeomorph.addRight c) ∘ (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := rfl
    rw [hcomp, ← Measure.map_map (Homeomorph.addRight c).measurable e.continuous.measurable,
      hmap_e, Measure.map_smul]
    · simpa using congrArg ((ENNReal.ofReal (∏ i : Fin d, (b i - a i))⁻¹) • ·)
        (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) c).map_eq
    · exact (Homeomorph.addRight c).measurable.aemeasurable
  have hset := φ.isClosedEmbedding.setIntegral_map (μ := volume) (f := f)
    (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))
  rw [hmap_φ, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    hφ_eq, FiniteElement.preimage_boxAffineMap_openBox hab] at hset
  have hsmul := congrArg ((∏ i : Fin d, (b i - a i)) • ·) hset
  rw [smul_smul, mul_inv_cancel₀ hJ_pos.ne', one_smul] at hsmul
  exact hsmul

/-- Scalar version of `Quadrature.integral_openBox_eq_affine_pullback`. -/
theorem integral_openBox_eq_affine_pullback_real {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ y in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))), f y) =
      (∏ i : Fin d, (b i - a i)) *
        ∫ x in (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))),
          f (FiniteElement.boxAffineMap a b x) :=
  integral_openBox_eq_affine_pullback hab f

/-- Product separation for `tensorProdEval` on separable functions `x ↦ ∏ i, g i (x i)`. -/
theorem tensorProdEval_prod {d : ℕ} {n : Fin d → ℕ} (rules : ∀ i : Fin d, UnitRule (n i))
    (g : Fin d → ℝ → ℝ) :
    tensorProdEval rules (fun x ↦ ∏ i : Fin d, g i (x i)) = ∏ i : Fin d, (rules i).eval (g i) := by
  rw [tensorProdEval_apply]
  simp_rw [smul_eq_mul, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i j ↦ (rules i).weights j * g i ((rules i).nodes j))]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [UnitRule.eval_apply]; simp_rw [smul_eq_mul]

/-- Product separation for the integral over the reference open unit cube `(0, 1)^d`. -/
theorem integral_openBox_zero_one_prod {d : ℕ} (g : Fin d → ℝ → ℝ) :
    (∫ x in (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))),
        ∏ i : Fin d, g i (x i)) =
      ∏ i : Fin d, ∫ t in (0 : ℝ)..1, g i t := by
  let Q₀ := (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d)))
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' Q₀ =
      Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1 := by
    ext x; simp [Q₀, FiniteElement.mem_openBox_iff, Set.mem_pi, Set.mem_Ioo]
  have hpi : ∫ x in Q₀, (∏ i : Fin d, g i (x i)) =
      ∫ x in Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1), ∏ i : Fin d, g i (x i) := by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding (fun x ↦ ∏ i : Fin d, g i (x i)) Q₀, hpre]
  rw [hpi, ← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
  have hind : (Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1)).indicator
      (fun x : Fin d → ℝ ↦ ∏ i : Fin d, g i (x i)) =
      fun x : Fin d → ℝ ↦ ∏ i : Fin d, (Set.Ioo (0 : ℝ) 1).indicator (g i) (x i) := by
    ext x; by_cases hx : x ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1)
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind, integral_fin_nat_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one]

/-- Exact integral of a coordinate monomial `FiniteElement.monomialFun α` on `(0, 1)^d`. -/
theorem integral_openBox_zero_one_monomialFun {d : ℕ} (α : Fin d → ℕ) :
    (∫ x in (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))),
        FiniteElement.monomialFun α x) =
      ∏ i : Fin d, ((α i : ℝ) + 1)⁻¹ := by
  have hfun : (FiniteElement.monomialFun α : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun x ↦ ∏ i : Fin d, (x i) ^ (α i) := funext fun x ↦ FiniteElement.monomialFun_def α x
  rw [hfun, integral_openBox_zero_one_prod (fun i t ↦ t ^ (α i))]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [integral_pow]; simp [one_div]

/-- Exactness of `tensorProdEval rules` on `FiniteElement.coordPolySubmodule p`. -/
theorem tensorProdEval_eq_integral_of_mem_coordPolySubmodule {d : ℕ} {n p : Fin d → ℕ}
    {rules : ∀ i : Fin d, UnitRule (n i)} (hrules : ∀ i, (rules i).IsExactOfDegree (p i))
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ FiniteElement.coordPolySubmodule p) :
    tensorProdEval rules q =
      ∫ x in (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))), q x := by
  let Q₀ := (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d)))
  rw [FiniteElement.coordPolySubmodule_def] at hq
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hq
  · rintro _ ⟨α, hα, rfl⟩
    have hfun : (FiniteElement.monomialFun α : EuclideanSpace ℝ (Fin d) → ℝ) =
        fun x ↦ ∏ i : Fin d, (x i) ^ (α i) := funext fun x ↦ FiniteElement.monomialFun_def α x
    rw [hfun, tensorProdEval_prod rules (fun i t ↦ t ^ (α i)), ← hfun,
      integral_openBox_zero_one_monomialFun]
    exact Finset.prod_congr rfl fun i _ ↦ (hrules i).eval_pow (hα i)
  · intro q₁ q₂ hq₁ hq₂ ih₁ ih₂
    have hq₁' : q₁ ∈ FiniteElement.coordPolySubmodule p := by
      rwa [FiniteElement.coordPolySubmodule_def]
    have hq₂' : q₂ ∈ FiniteElement.coordPolySubmodule p := by
      rwa [FiniteElement.coordPolySubmodule_def]
    have hi₁ : IntegrableOn q₁ Q₀ volume :=
      ((FiniteElement.contDiff_of_mem_coordPolySubmodule hq₁').continuous.continuousOn
        |>.integrableOn_compact (isCompact_closedBox 0 1)).mono_set (openBox_subset_closedBox 0 1)
    have hi₂ : IntegrableOn q₂ Q₀ volume :=
      ((FiniteElement.contDiff_of_mem_coordPolySubmodule hq₂').continuous.continuousOn
        |>.integrableOn_compact (isCompact_closedBox 0 1)).mono_set (openBox_subset_closedBox 0 1)
    change tensorProdEval rules (fun x ↦ q₁ x + q₂ x) = ∫ x in Q₀, q₁ x + q₂ x
    rw [tensorProdEval_add, integral_add hi₁ hi₂, ih₁, ih₂]
  · intro c q₁ _ ih₁
    change tensorProdEval rules (fun x ↦ c • q₁ x) = ∫ x in Q₀, c • q₁ x
    rw [tensorProdEval_smul, integral_smul, ih₁]

/-- Exactness of `boxEval rules a b` on `FiniteElement.coordPolySubmodule p` when
`∀ i, a i ≤ b i`. -/
theorem boxEval_eq_integral_of_mem_coordPolySubmodule {d : ℕ} {n p : Fin d → ℕ}
    {rules : ∀ i : Fin d, UnitRule (n i)} (hrules : ∀ i, (rules i).IsExactOfDegree (p i))
    {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ FiniteElement.coordPolySubmodule p) :
    boxEval rules a b q =
      ∫ y in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))), q y := by
  by_cases hlt : ∀ i, a i < b i
  · rw [boxEval_apply, smul_eq_mul, tensorProdEval_eq_integral_of_mem_coordPolySubmodule hrules
      (FiniteElement.comp_boxAffineMap_mem_coordPolySubmodule a b hq),
      integral_openBox_eq_affine_pullback_real hlt]
  · push Not at hlt; obtain ⟨i₀, hi₀⟩ := hlt
    have hprod : ∏ i : Fin d, (b i - a i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [le_antisymm (hab i₀) hi₀])
    have hempty : (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; intro y hy
      rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hy; linarith [hy i₀]
    rw [boxEval_apply, hprod, zero_smul, hempty, setIntegral_empty]

/-- Exactness of `tensorProdEval rules` on `FiniteElement.totalDegreePolySubmodule d m` when
`∀ i, m ≤ p i`. -/
theorem tensorProdEval_eq_integral_of_mem_totalDegreePolySubmodule {d m : ℕ} {n p : Fin d → ℕ}
    {rules : ∀ i : Fin d, UnitRule (n i)} (hmp : ∀ i, m ≤ p i)
    (hrules : ∀ i, (rules i).IsExactOfDegree (p i)) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ FiniteElement.totalDegreePolySubmodule d m) :
    tensorProdEval rules q =
      ∫ x in (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))), q x :=
  tensorProdEval_eq_integral_of_mem_coordPolySubmodule hrules
    (FiniteElement.totalDegreePolySubmodule_le_coordPolySubmodule hmp hq)

/-- Exactness of `boxEval rules a b` on `FiniteElement.totalDegreePolySubmodule d m` when
`∀ i, m ≤ p i` and `∀ i, a i ≤ b i`. -/
theorem boxEval_eq_integral_of_mem_totalDegreePolySubmodule {d m : ℕ} {n p : Fin d → ℕ}
    {rules : ∀ i : Fin d, UnitRule (n i)} (hmp : ∀ i, m ≤ p i)
    (hrules : ∀ i, (rules i).IsExactOfDegree (p i)) {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ FiniteElement.totalDegreePolySubmodule d m) :
    boxEval rules a b q =
      ∫ y in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))), q y :=
  boxEval_eq_integral_of_mem_coordPolySubmodule hrules hab
    (FiniteElement.totalDegreePolySubmodule_le_coordPolySubmodule hmp hq)

/-- Exactness of `tensorGaussLegendreEval d k` on `FiniteElement.coordPolySubmodule p`
(`∀ i, p i ≤ 2 * k + 1`). -/
theorem tensorGaussLegendreEval_eq_integral_of_mem_coordPolySubmodule {d k : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, p i ≤ 2 * k + 1) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ FiniteElement.coordPolySubmodule p) :
    tensorGaussLegendreEval d k q =
      ∫ x in (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))), q x :=
  tensorProdEval_eq_integral_of_mem_coordPolySubmodule
    (fun i ↦ (isExactOfDegree_gaussLegendreUnitRule k).mono (hp i)) hq

/-- Exactness of `boxGaussLegendreEval d k a b` on `FiniteElement.coordPolySubmodule p`
(`∀ i, p i ≤ 2 * k + 1`, `∀ i, a i ≤ b i`). -/
theorem boxGaussLegendreEval_eq_integral_of_mem_coordPolySubmodule {d k : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, p i ≤ 2 * k + 1) {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ FiniteElement.coordPolySubmodule p) :
    boxGaussLegendreEval d k a b q =
      ∫ y in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))), q y :=
  boxEval_eq_integral_of_mem_coordPolySubmodule
    (fun i ↦ (isExactOfDegree_gaussLegendreUnitRule k).mono (hp i)) hab hq

/-- Exactness of `tensorGaussLegendreEval d k` on `FiniteElement.totalDegreePolySubmodule d m`
(`m ≤ 2 * k + 1`). -/
theorem tensorGaussLegendreEval_eq_integral_of_mem_totalDegreePolySubmodule {d k m : ℕ}
    (hm : m ≤ 2 * k + 1) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ FiniteElement.totalDegreePolySubmodule d m) :
    tensorGaussLegendreEval d k q =
      ∫ x in (FiniteElement.openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))), q x :=
  tensorGaussLegendreEval_eq_integral_of_mem_coordPolySubmodule (p := fun _ ↦ m) (fun _ ↦ hm)
    (FiniteElement.totalDegreePolySubmodule_le_coordPolySubmodule (fun _ ↦ le_rfl) hq)

/-- Exactness of `boxGaussLegendreEval d k a b` on `FiniteElement.totalDegreePolySubmodule d m`
(`m ≤ 2 * k + 1`, `∀ i, a i ≤ b i`). -/
theorem boxGaussLegendreEval_eq_integral_of_mem_totalDegreePolySubmodule {d k m : ℕ}
    (hm : m ≤ 2 * k + 1) {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ FiniteElement.totalDegreePolySubmodule d m) :
    boxGaussLegendreEval d k a b q =
      ∫ y in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))), q y :=
  boxGaussLegendreEval_eq_integral_of_mem_coordPolySubmodule (p := fun _ ↦ m) (fun _ ↦ hm) hab
    (FiniteElement.totalDegreePolySubmodule_le_coordPolySubmodule (fun _ ↦ le_rfl) hq)

end BoxIntegralsAndExactness

end Quadrature
