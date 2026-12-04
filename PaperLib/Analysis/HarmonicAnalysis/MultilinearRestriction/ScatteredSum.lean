module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.PoissonSummation

/-!
# Scattered Modulation Sums and Local Constancy

Quantitative local-constancy inequalities for functions whose Fourier transform is supported in a
coordinate cube of half-sidelength `σ`, together with `L^p` boundedness (`1 ≤ p ≤ ∞`) and the
`ℓ²`-`L²` square-function extension.

## Main declarations

* `PaperLib.MeasureTheory.scatteredWeight`, `PaperLib.MeasureTheory.summable_scatteredWeight`,
  `PaperLib.MeasureTheory.summable_sqrt_scatteredWeight`, `PaperLib.MeasureTheory.latticeShift`,
  `PaperLib.MeasureTheory.spatialShift`, `PaperLib.MeasureTheory.eLpNorm_spatialShift`.
* `PaperLib.MeasureTheory.scatteredSum`, `PaperLib.MeasureTheory.doubleScatteredSum`,
  `PaperLib.MeasureTheory.eLpNorm_scatteredSum_le`,
  `PaperLib.MeasureTheory.eLpNorm_doubleScatteredSum_le`.
* `PaperLib.MeasureTheory.scattered_modulation_bound_of_fourierInv`,
  `PaperLib.MeasureTheory.scattered_modulation_bound`,
  `PaperLib.MeasureTheory.scattered_modulation_bound_schwartz`.
* `PaperLib.MeasureTheory.scatteredSquareNorm`, `PaperLib.MeasureTheory.scatteredSquareSum`,
  `PaperLib.MeasureTheory.doubleScatteredSquareSum`,
  `PaperLib.MeasureTheory.scattered_square_bound_of_fourierInv`,
  `PaperLib.MeasureTheory.scattered_square_bound`.
* `PaperLib.MeasureTheory.exists_nonzero_bandlimited_schwartz`,
  `PaperLib.MeasureTheory.exists_pos_scatteredSum_bandlimited`.

## References

* J. Bourgain and C. Demeter, *The proof of the $l^2$ Decoupling Conjecture*, Ann. of Math. **182**
  (2015), no. 1, 351–389, DOI:10.4007/annals.2015.182.1.9.
* J. Bennett, A. Carbery, and T. Tao, *On the multilinear restriction and Kakeya conjectures*,
  Acta Math. **196** (2006), no. 2, 261–302, DOI:10.1007/s11511-006-0006-4.
* C. Demeter, *Fourier Restriction, Decoupling, and Applications*, Cambridge Studies in Advanced
  Mathematics **184**, Cambridge University Press, 2019, DOI:10.1017/9781108584401.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics **249**,
  Springer, 2014, DOI:10.1007/978-1-4939-1194-3.
-/

public section

noncomputable section

open scoped ENNReal FourierTransform RealInnerProductSpace ContDiff SchwartzMap
open Complex Filter Function MeasureTheory Set Topology

namespace PaperLib.MeasureTheory

/-! ### Lattice weights and shifts -/

section WeightsAndShifts

variable {d M : ℕ}

private abbrev intVec {d : ℕ} (l : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (l i : ℝ)

/-- The polynomial decay weight `(1 + ‖l‖) ^ (-M)` on `Fin d → ℤ`. -/
def scatteredWeight {d : ℕ} (M : ℕ) (l : Fin d → ℤ) : ℝ :=
  (1 + ‖(WithLp.toLp 2 (fun i ↦ (l i : ℝ)) : EuclideanSpace ℝ (Fin d))‖) ^ (-(M : ℝ))

theorem scatteredWeight_def (M : ℕ) (l : Fin d → ℤ) : scatteredWeight M l =
    (1 + ‖(WithLp.toLp 2 (fun i ↦ (l i : ℝ)) : EuclideanSpace ℝ (Fin d))‖) ^ (-(M : ℝ)) := by
  rw [scatteredWeight]

theorem scatteredWeight_pos (M : ℕ) (l : Fin d → ℤ) : 0 < scatteredWeight M l :=
  Real.rpow_pos_of_pos (by positivity) _

theorem scatteredWeight_nonneg (M : ℕ) (l : Fin d → ℤ) : 0 ≤ scatteredWeight M l :=
  (scatteredWeight_pos M l).le

@[simp, grind =]
theorem scatteredWeight_zero (M : ℕ) : scatteredWeight (d := d) M 0 = 1 := by
  simp [scatteredWeight_def,
    show (WithLp.toLp 2 (fun _ : Fin d ↦ (0 : ℝ)) : EuclideanSpace ℝ (Fin d)) = 0 by ext; simp]

@[simp, grind =]
theorem scatteredWeight_neg (M : ℕ) (l : Fin d → ℤ) :
    scatteredWeight M (-l) = scatteredWeight M l := by
  rw [scatteredWeight_def, scatteredWeight_def,
    show (WithLp.toLp 2 (fun i : Fin d ↦ ((-l) i : ℝ)) : EuclideanSpace ℝ (Fin d)) =
      -WithLp.toLp 2 (fun i ↦ (l i : ℝ)) by ext; simp, norm_neg]

theorem scatteredWeight_eq_inv_pow (M : ℕ) (l : Fin d → ℤ) : scatteredWeight M l =
    ((1 + ‖(WithLp.toLp 2 (fun i ↦ (l i : ℝ)) : EuclideanSpace ℝ (Fin d))‖) ^ M)⁻¹ := by
  rw [scatteredWeight_def, Real.rpow_neg (by positivity), Real.rpow_natCast]

private def intLatticeEquiv (d : ℕ) :
    (Fin d → ℤ) ≃ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ)) :=
  ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.restrictScalars ℤ).equivFun.symm.toEquiv

private theorem coe_intLatticeEquiv (d : ℕ) (l : Fin d → ℤ) :
    (intLatticeEquiv d l : EuclideanSpace ℝ (Fin d)) = intVec l := by
  let o := EuclideanSpace.basisFun (Fin d) ℝ
  ext i
  change
    o.repr ((o.toBasis.restrictScalars ℤ).equivFun.symm l : EuclideanSpace ℝ (Fin d)) i = l i
  rw [← o.coe_toBasis_repr_apply, ← o.toBasis.restrictScalars_repr_apply ℤ,
    ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]; simp

private theorem summable_one_add_norm_rpow_int {r : ℝ} (hr : (d : ℝ) < r) :
    Summable fun l : Fin d → ℤ ↦ (1 + ‖intVec l‖) ^ (-r) := by
  set L := Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ))
  have hL : Summable fun v : L ↦ (1 + ‖(v : EuclideanSpace ℝ (Fin d))‖) ^ (-r) := by
    refine Summable.of_norm_bounded_eventually (ZLattice.summable_norm_rpow L (-r) (by
      rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]; linarith)) ?_
    filter_upwards [(Set.finite_singleton (0 : L)).compl_mem_cofinite] with v hv
    have hvpos : 0 < ‖(v : EuclideanSpace ℝ (Fin d))‖ := by simpa using hv
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
      show ‖v‖ = ‖(v : EuclideanSpace ℝ (Fin d))‖ from rfl, Real.rpow_neg hvpos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hvpos r)
      (Real.rpow_le_rpow hvpos.le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  exact (hL.comp_injective (intLatticeEquiv d).injective).congr fun _ ↦ by
    simp [coe_intLatticeEquiv]

private theorem summable_mul_of_bdd {α : Type*} {w : α → ℝ} (a : α → ℝ)
    (hw : ∀ l, 0 ≤ w l) (ha : ∀ l, 0 ≤ a l) (hsum : Summable w) (hB : ∃ B, ∀ l, a l ≤ B) :
    Summable fun l ↦ w l * a l :=
  let ⟨B, hB⟩ := hB
  Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (hw l) (ha l))
    (fun l ↦ mul_le_mul_of_nonneg_left ((hB l).trans (le_max_left _ _)) (hw l))
    (hsum.mul_right (max B 0))

/-- The lattice weight `scatteredWeight M` is summable over `Fin d → ℤ` whenever `d < M`. -/
theorem summable_scatteredWeight (hM : d < M) : Summable (scatteredWeight (d := d) M) :=
  summable_one_add_norm_rpow_int (by exact_mod_cast hM)

/-- The total lattice weight `∑' l, scatteredWeight M l` is strictly positive for `d < M`. -/
theorem tsum_scatteredWeight_pos (hM : d < M) : 0 < ∑' l : Fin d → ℤ, scatteredWeight M l :=
  lt_of_lt_of_le zero_lt_one <| by
    simpa using (summable_scatteredWeight hM).le_tsum 0 fun l _ ↦ scatteredWeight_nonneg M l

/-- The square root of `scatteredWeight M` is summable over `Fin d → ℤ` whenever `2 * d < M`. -/
theorem summable_sqrt_scatteredWeight (hM : 2 * d < M) :
    Summable (fun l : Fin d → ℤ ↦ Real.sqrt (scatteredWeight M l)) :=
  (summable_one_add_norm_rpow_int (r := (M : ℝ) / 2)
    (by linarith [show (2 * d : ℝ) < M by exact_mod_cast hM])).congr fun l ↦ by
      rw [scatteredWeight_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring

/-- The scaled lattice translation vector `(4 * σ)⁻¹ • l` in `EuclideanSpace ℝ (Fin d)`. -/
def latticeShift {d : ℕ} (σ : ℝ) (l : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (4 * σ)⁻¹ • WithLp.toLp 2 (fun i ↦ (l i : ℝ))

theorem latticeShift_def (σ : ℝ) (l : Fin d → ℤ) :
    latticeShift σ l = (4 * σ)⁻¹ • WithLp.toLp 2 (fun i ↦ (l i : ℝ)) := by rw [latticeShift]

@[simp, grind =]
theorem latticeShift_apply (σ : ℝ) (l : Fin d → ℤ) (i : Fin d) :
    latticeShift σ l i = (4 * σ)⁻¹ * (l i : ℝ) := by rw [latticeShift_def]; rfl

@[simp, grind =]
theorem latticeShift_zero (σ : ℝ) : latticeShift (d := d) σ 0 = 0 := by ext; simp

@[simp, grind =]
theorem latticeShift_add (σ : ℝ) (l₁ l₂ : Fin d → ℤ) :
    latticeShift σ (l₁ + l₂) = latticeShift σ l₁ + latticeShift σ l₂ := by ext; simp [mul_add]

/-- Spatial translation `(τ_h F)(x) = F (x - h)`. -/
def spatialShift {α β : Type*} [Sub α] (h : α) (F : α → β) (x : α) : β := F (x - h)

theorem spatialShift_def {α β : Type*} [Sub α] (h : α) (F : α → β) :
    spatialShift h F = fun x ↦ F (x - h) := by ext x; rw [spatialShift]

@[simp, grind =]
theorem spatialShift_apply {α β : Type*} [Sub α] (h : α) (F : α → β) (x : α) :
    spatialShift h F x = F (x - h) := by rw [spatialShift]

@[simp, grind =]
theorem spatialShift_zero {α β : Type*} [SubNegZeroMonoid α] (F : α → β) :
    spatialShift 0 F = F := by ext; simp

theorem spatialShift_spatialShift {α β : Type*} [AddCommGroup α] (h₁ h₂ : α) (F : α → β) :
    spatialShift h₁ (spatialShift h₂ F) = spatialShift (h₁ + h₂) F := by ext; simp [sub_sub]

/-- Spatial translation preserves `eLpNorm` under any right-translation-invariant measure. -/
theorem eLpNorm_spatialShift {α E : Type*} [AddCommGroup α] [MeasurableSpace α] [MeasurableAdd α]
    [NormedAddCommGroup E] {μ : Measure α} [μ.IsAddRightInvariant] {F : α → E}
    (hF : AEStronglyMeasurable F μ) (h : α) (p : ℝ≥0∞) :
    eLpNorm (spatialShift h F) p μ = eLpNorm F p μ := by
  rw [show spatialShift h F = F ∘ fun x ↦ x + (-h) by ext; simp [sub_eq_add_neg]]
  exact eLpNorm_comp_measurePreserving hF (measurePreserving_add_right μ (-h))

end WeightsAndShifts

/-! ### Scattered modulation sums and `L^p` boundedness -/

section ScatteredSums

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]

section ScatteredSumAPI

variable (σ : ℝ) (M : ℕ) (C : ℝ) (F : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d))

/-- First-order scattered modulation sum
`[F]_{σ, M, C}(x) = ∑' l : Fin d → ℤ, (C * (1 + ‖l‖) ^ (-M)) * ‖F (x - (4 * σ)⁻¹ • l)‖`. -/
def scatteredSum : ℝ :=
  ∑' l : Fin d → ℤ, (C * scatteredWeight M l) * ‖spatialShift (latticeShift σ l) F x‖

theorem scatteredSum_def : scatteredSum σ M C F x =
    ∑' l : Fin d → ℤ, (C * scatteredWeight M l) * ‖spatialShift (latticeShift σ l) F x‖ := by
  rw [scatteredSum]

@[simp, grind =]
theorem scatteredSum_zero : scatteredSum σ M C (0 : EuclideanSpace ℝ (Fin d) → E) x = 0 := by
  simp [scatteredSum_def]

/-- Second-order (double) scattered modulation sum
`|\![F]\!|_{σ, M, C}(x) = ∑' (l₁, l₂), A_{l₁} A_{l₂} ‖F (x - (4 * σ)⁻¹ • (l₁ + l₂))‖`. -/
def doubleScatteredSum : ℝ :=
  ∑' p : (Fin d → ℤ) × (Fin d → ℤ), (C * scatteredWeight M p.1) * (C * scatteredWeight M p.2) *
    ‖spatialShift (latticeShift σ (p.1 + p.2)) F x‖

theorem doubleScatteredSum_def : doubleScatteredSum σ M C F x =
    ∑' p : (Fin d → ℤ) × (Fin d → ℤ), (C * scatteredWeight M p.1) * (C * scatteredWeight M p.2) *
      ‖spatialShift (latticeShift σ (p.1 + p.2)) F x‖ := by
  rw [doubleScatteredSum]

@[simp, grind =]
theorem doubleScatteredSum_zero :
    doubleScatteredSum σ M C (0 : EuclideanSpace ℝ (Fin d) → E) x = 0 := by
  simp [doubleScatteredSum_def]

theorem doubleScatteredSum_nonneg : 0 ≤ doubleScatteredSum σ M C F x :=
  tsum_nonneg fun p ↦ by
    rw [show (C * scatteredWeight M p.1) * (C * scatteredWeight M p.2) * _ =
      C ^ 2 * (scatteredWeight M p.1 * scatteredWeight M p.2) *
        ‖spatialShift (latticeShift σ (p.1 + p.2)) F x‖ by ring]
    exact mul_nonneg (mul_nonneg (sq_nonneg C)
      (mul_nonneg (scatteredWeight_nonneg M p.1) (scatteredWeight_nonneg M p.2))) (norm_nonneg _)

end ScatteredSumAPI

theorem scatteredSum_nonneg (σ : ℝ) (M : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (F : EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ scatteredSum σ M C F x :=
  tsum_nonneg fun l ↦ mul_nonneg (mul_nonneg hC (scatteredWeight_nonneg M l)) (norm_nonneg _)

/-- For a bounded function `F` and `d < M`, the `scatteredSum` series converges everywhere. -/
theorem summable_scatteredSum_of_bdd {M : ℕ} (hM : d < M) (σ C : ℝ)
    {F : EuclideanSpace ℝ (Fin d) → E} (hF : ∃ B : ℝ, ∀ y, ‖F y‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun l : Fin d → ℤ ↦
      (C * scatteredWeight M l) * ‖spatialShift (latticeShift σ l) F x‖ :=
  ((summable_mul_of_bdd (fun l ↦ ‖spatialShift (latticeShift σ l) F x‖) (scatteredWeight_nonneg M)
    (fun _ ↦ norm_nonneg _) (summable_scatteredWeight hM)
    (let ⟨B, hB⟩ := hF; ⟨B, fun _ ↦ hB _⟩)).mul_left C).congr fun _ ↦ by ring

/-- For a bounded function `F` and `d < M`, the `doubleScatteredSum` series converges everywhere. -/
theorem summable_doubleScatteredSum_of_bdd {M : ℕ} (hM : d < M) (σ C : ℝ)
    {F : EuclideanSpace ℝ (Fin d) → E} (hF : ∃ B : ℝ, ∀ y, ‖F y‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      (C * scatteredWeight M p.1) * (C * scatteredWeight M p.2) *
        ‖spatialShift (latticeShift σ (p.1 + p.2)) F x‖ :=
  ((summable_mul_of_bdd (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
      ‖spatialShift (latticeShift σ (p.1 + p.2)) F x‖)
    (fun p ↦ mul_nonneg (scatteredWeight_nonneg M p.1) (scatteredWeight_nonneg M p.2))
    (fun _ ↦ norm_nonneg _)
    ((summable_scatteredWeight (d := d) hM).mul_of_nonneg (summable_scatteredWeight (d := d) hM)
      (scatteredWeight_nonneg M) (scatteredWeight_nonneg M))
    (let ⟨B, hB⟩ := hF; ⟨B, fun _ ↦ hB _⟩)).mul_left (C ^ 2)).congr fun _ ↦ by ring

/-- Iterating `scatteredSum` twice on a bounded function reproduces `doubleScatteredSum`. -/
theorem doubleScatteredSum_eq_iterated {M : ℕ} (hM : d < M) (σ : ℝ) {C : ℝ} (hC : 0 ≤ C)
    {F : EuclideanSpace ℝ (Fin d) → E} (hF : ∃ B : ℝ, ∀ y, ‖F y‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    doubleScatteredSum σ M C F x = scatteredSum σ M C (scatteredSum σ M C F) x := by
  have hsum := summable_doubleScatteredSum_of_bdd hM σ C hF x
  rw [doubleScatteredSum_def, hsum.tsum_prod' hsum.prod_factor, scatteredSum_def]
  refine tsum_congr fun l₁ ↦ ?_
  rw [spatialShift_apply, Real.norm_of_nonneg (scatteredSum_nonneg σ M hC F _),
    scatteredSum_def, ← tsum_mul_left]
  exact tsum_congr fun l₂ ↦ by simp only [spatialShift_apply, latticeShift_add, sub_sub, mul_assoc]

private theorem eLpNorm_tsum_ennreal_le {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ι → α → ℝ≥0∞}
    (hg : ∀ i, AEMeasurable (g i) μ) :
    eLpNorm (fun x ↦ ∑' i, g i x) p μ ≤ ∑' i, eLpNorm (g i) p μ := by
  have h_sum : AEStronglyMeasurable (fun x ↦ ∑' i, g i x) μ :=
    (AEMeasurable.tsum hg).aestronglyMeasurable
  have h_i (i : ι) := (hg i).aestronglyMeasurable
  by_cases hp_top : p = (⊤ : ℝ≥0∞)
  · subst hp_top; rw [eLpNorm_exponent_top h_sum]; simp_rw [eLpNorm_exponent_top (h_i _)]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_all_iff.2 fun i ↦ ae_le_eLpNormEssSup (f := g i) (μ := μ)] with x hx
    simpa [eNorm_eq_self] using CompleteLattice.summable.tsum_le_tsum
      (fun i ↦ by simpa [eNorm_eq_self] using hx i) CompleteLattice.summable
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hq1 : 1 ≤ p.toReal := by
      rwa [← ENNReal.toReal_one, ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top]
    have hqpos : 0 < p.toReal := zero_lt_one.trans_le hq1
    have hsup (x) : (∑' i, g i x) ^ p.toReal = ⨆ s : Finset ι, (∑ i ∈ s, g i x) ^ p.toReal := by
      rw [tsum_eq_iSup_sum, ← ENNReal.iSup_rpow_of_pos hqpos]
    classical
    rw [eLpNorm_eq_eLpNorm' hp0 hp_top h_sum, eLpNorm'_eq_lintegral_eNorm]
    simp_rw [eLpNorm_eq_eLpNorm' hp0 hp_top (h_i _), eNorm_eq_self, hsup]
    rw [lintegral_iSup_directed (fun s ↦ (Finset.aemeasurable_fun_sum s fun i _ ↦ hg i).pow_const _)
      fun s t ↦ ⟨s ∪ t,
        fun _ ↦ ENNReal.rpow_le_rpow
          (Finset.sum_le_sum_of_subset Finset.subset_union_left) hqpos.le,
        fun _ ↦ ENNReal.rpow_le_rpow
          (Finset.sum_le_sum_of_subset Finset.subset_union_right) hqpos.le⟩]
    refine (ENNReal.rpow_le_rpow_iff hqpos).1 ?_
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hqpos.ne', ENNReal.rpow_one]
    refine iSup_le fun s ↦ ?_
    have hpow := ENNReal.rpow_le_rpow
      ((eLpNorm'_sum_le (fun i _ ↦ h_i i) hq1).trans (sum_le_tsum s)) hqpos.le
    rw [eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hqpos.ne',
      ENNReal.rpow_one] at hpow
    simpa [eNorm_eq_self, Finset.sum_apply] using hpow

private theorem enorm_tsum_nonneg_le {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ‖∑' i, f i‖ₑ ≤ ∑' i, ‖f i‖ₑ := by
  by_cases hsum : Summable f
  · rw [Real.eNorm_of_nonneg (tsum_nonneg hf), ENNReal.ofReal_tsum_of_nonneg hf hsum]
    exact le_of_eq (tsum_congr fun i ↦ (Real.eNorm_of_nonneg (hf i)).symm)
  · rw [tsum_eq_zero_of_not_summable hsum, eNorm_zero]; exact zero_le

private theorem eLpNorm_weighted_shift_tsum_le {ι : Type*} [Countable ι]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : Summable w)
    (h : ι → EuclideanSpace ℝ (Fin d)) {F : EuclideanSpace ℝ (Fin d) → E}
    (hF : AEStronglyMeasurable F volume) :
    eLpNorm (fun x ↦ ∑' i, w i * ‖spatialShift (h i) F x‖) p volume ≤
      ENNReal.ofReal (∑' i, w i) * eLpNorm F p volume := by
  have hshift (i : ι) : AEStronglyMeasurable (spatialShift (h i) F) volume :=
    hF.comp_measurePreserving (measurePreserving_add_right volume (-h i))
  have h_aesm : AEStronglyMeasurable (fun x ↦ ∑' i, w i * ‖spatialShift (h i) F x‖) volume :=
    (AEMeasurable.tsum fun i ↦ aemeasurable_const.mul (hshift i).norm.aemeasurable
      ).aestronglyMeasurable
  have hterm (i : ι) :
      eLpNorm (fun x ↦ ENNReal.ofReal (w i) * ‖spatialShift (h i) F x‖ₑ) p volume =
        ENNReal.ofReal (w i) * eLpNorm F p volume := by
    rw [show (fun x ↦ ENNReal.ofReal (w i) * ‖spatialShift (h i) F x‖ₑ) =
      (w i).toNNReal • fun x ↦ ‖spatialShift (h i) F x‖ₑ by
        ext; simp [ENNReal.ofReal, ENNReal.smul_def],
      eLpNorm_const_smul_nnreal, eLpNorm_eNorm (hf := hshift i), eLpNorm_spatialShift hF]; rfl
  refine (eLpNorm_mono_eNorm h_aesm fun x ↦ ?_).trans <|
    (eLpNorm_tsum_ennreal_le hp (g := fun i x ↦ ENNReal.ofReal (w i) *
      ‖spatialShift (h i) F x‖ₑ) fun i ↦ aemeasurable_const.mul (hshift i).eNorm).trans_eq ?_
  · rw [eNorm_eq_self]
    exact (enorm_tsum_nonneg_le fun i ↦ mul_nonneg (hw i) (norm_nonneg _)).trans_eq <|
      tsum_congr fun i ↦ by
        rw [Real.eNorm_of_nonneg (mul_nonneg (hw i) (norm_nonneg _)), ENNReal.ofReal_mul (hw i),
          ofReal_norm]
  · rw [tsum_congr hterm, ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hw hsum]

/-- `L^p` boundedness of `scatteredSum` for all `1 ≤ p ≤ ∞` and `d < M`. -/
theorem eLpNorm_scatteredSum_le {M : ℕ} (hM : d < M) {p : ℝ≥0∞} (hp : 1 ≤ p) (σ : ℝ)
    {C : ℝ} (hC : 0 ≤ C) {F : EuclideanSpace ℝ (Fin d) → E}
    (hF : AEStronglyMeasurable F volume) :
    eLpNorm (scatteredSum σ M C F) p volume ≤
      ENNReal.ofReal (∑' l : Fin d → ℤ, C * scatteredWeight M l) * eLpNorm F p volume :=
  eLpNorm_weighted_shift_tsum_le hp (fun _ ↦ mul_nonneg hC (scatteredWeight_nonneg M _))
    ((summable_scatteredWeight hM).mul_left C) (latticeShift σ) hF

/-- `L^p` boundedness of `doubleScatteredSum` for all `1 ≤ p ≤ ∞` and `d < M`. -/
theorem eLpNorm_doubleScatteredSum_le {M : ℕ} (hM : d < M) {p : ℝ≥0∞} (hp : 1 ≤ p) (σ : ℝ)
    {C : ℝ} (hC : 0 ≤ C) {F : EuclideanSpace ℝ (Fin d) → E}
    (hF : AEStronglyMeasurable F volume) :
    eLpNorm (doubleScatteredSum σ M C F) p volume ≤
      ENNReal.ofReal ((∑' l : Fin d → ℤ, C * scatteredWeight M l) ^ 2) * eLpNorm F p volume := by
  have hsum := (summable_scatteredWeight (d := d) hM).mul_left C
  have hprod := hsum.mul_of_nonneg hsum
    (fun _ ↦ mul_nonneg hC (scatteredWeight_nonneg M _))
    (fun _ ↦ mul_nonneg hC (scatteredWeight_nonneg M _))
  have heq : (∑' q : (Fin d → ℤ) × (Fin d → ℤ),
      (C * scatteredWeight M q.1) * (C * scatteredWeight M q.2)) =
      (∑' l : Fin d → ℤ, C * scatteredWeight M l) ^ 2 := by
    rw [hprod.tsum_prod' hprod.prod_factor, sq]
    simp_rw [tsum_mul_left, tsum_mul_right, tsum_mul_left]
  rw [← heq]
  exact eLpNorm_weighted_shift_tsum_le hp
    (fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦ mul_nonneg (mul_nonneg hC (scatteredWeight_nonneg M q.1))
      (mul_nonneg hC (scatteredWeight_nonneg M q.2)))
    hprod (fun q ↦ latticeShift σ (q.1 + q.2)) hF

end ScatteredSums

/-! ### Fourier-series local constancy -/

section LocalConstancy

private def bump1D : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, zero_lt_one, by norm_num⟩

private def prodBump (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) : ℂ := ∏ i : Fin d, (bump1D (v i) : ℂ)

private theorem contDiff_prodBump (d : ℕ) : ContDiff ℝ ∞ (prodBump d) := by
  classical
  suffices ∀ s : Finset (Fin d), ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin d) ↦
      ∏ i ∈ s, (bump1D (v i) : ℂ) from this Finset.univ
  intro s; induction s using Finset.induction with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (Complex.ofRealCLM.contDiff.comp
      (bump1D.contDiff.comp (EuclideanSpace.proj a).contDiff)).mul ih

private theorem prodBump_eq_one {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ i, |v i| ≤ 1) :
    prodBump d v = 1 :=
  Finset.prod_eq_one fun i _ ↦ by
    have hm : v i ∈ Metric.closedBall (0 : ℝ) bump1D.rIn := by
      simpa [bump1D, Metric.mem_closedBall, Real.dist_eq] using hv i
    simp [bump1D.one_of_mem_closedBall hm]

private theorem prodBump_eq_zero_of_exists_ge {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    {i : Fin d} (hi : 3 / 2 ≤ |v i|) : prodBump d v = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) <| by
    have hnot : v i ∉ Function.support (bump1D : ℝ → ℝ) := by
      rw [bump1D.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
      simpa [bump1D] using not_lt.2 hi
    simp [Function.notMem_support.1 hnot]

private theorem norm_le_sqrt_mul_of_coord_le {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 ≤ r) (hv : ∀ i, |v i| ≤ r) : ‖v‖ ≤ Real.sqrt d * r := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt d * r) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (v i), hv i]) (hv i)
      _ = d * r ^ 2 := by simp
  nlinarith [norm_nonneg v, mul_nonneg (Real.sqrt_nonneg d) hr]

private theorem hasCompactSupport_prodBump (d : ℕ) : HasCompactSupport (prodBump d) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d * (3 / 2))) fun v hv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_sqrt_mul_of_coord_le (by norm_num) fun i ↦ by
        by_contra h; exact hv (prodBump_eq_zero_of_exists_ge (not_le.1 h).le)

private theorem fourierChar_coe_mul (a b : ℝ) :
    (Real.fourierChar a : ℂ) * (Real.fourierChar b : ℂ) = (Real.fourierChar (a + b) : ℂ) := by
  rw [← Circle.coe_mul, AddChar.map_add_eq_mul]

private theorem integrable_fourierChar_mul {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable g) (h : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ ↦ (Real.fourierChar ⟪ξ, h⟫ : ℂ) * g ξ) volume := by
  have hcont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦ (Real.fourierChar ⟪ξ, h⟫ : ℂ) :=
    continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
  exact hg.norm.mono' (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ by simp)

private theorem fourierInv_norm_le {d : ℕ} {F g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hinv : ∀ y, F y = 𝓕⁻ g y) (y : EuclideanSpace ℝ (Fin d)) : ‖F y‖ ≤ ∫ ξ, ‖g ξ‖ := by
  rw [hinv y, Real.fourierInv_eq_fourier_neg]; exact Real.norm_fourier_le_integral_norm g (-y)

private def fourierBumpCoeff {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (l : Fin d → ℤ) : ℂ :=
  (((4 : ℝ) ^ d)⁻¹ : ℝ) • 𝓕 (prodBump d) (-(u + (4 : ℝ)⁻¹ • intVec l))

private theorem exists_norm_fourierBumpCoeff_le (d M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin d), (∀ i, |u i| ≤ 1) →
      ∀ l : Fin d → ℤ, ‖fourierBumpCoeff u l‖ ≤ C * scatteredWeight M l := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le
    (contDiff_prodBump d) (hasCompactSupport_prodBump d) M
  set C₁ : ℝ := max C₀ 1
  refine ⟨((4 : ℝ) ^ d)⁻¹ * (4 + 4 * Real.sqrt d) ^ M * C₁,
    by have : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _); positivity, fun u hu l ↦ ?_⟩
  set L := intVec l; set ζ := -(u + (4 : ℝ)⁻¹ • L)
  have h1 : ‖(4 : ℝ)⁻¹ • L‖ ≤ ‖ζ‖ + ‖u‖ :=
    (show (4 : ℝ)⁻¹ • L = (-ζ) - u by simp [ζ]) ▸ (norm_sub_le (-ζ) u).trans (by rw [norm_neg])
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
  have hu_norm : ‖u‖ ≤ Real.sqrt d := by simpa using norm_le_sqrt_mul_of_coord_le zero_le_one hu
  have hpow := (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖L‖ ≤ (4 + 4 * Real.sqrt d) * (1 + ‖ζ‖) by
      nlinarith [norm_nonneg ζ, Real.sqrt_nonneg d]) M).trans_eq (mul_pow _ _ _)
  rw [scatteredWeight_eq_inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm,
    show ‖fourierBumpCoeff u l‖ = ((4 : ℝ) ^ d)⁻¹ * ‖𝓕 (prodBump d) ζ‖ by
      rw [fourierBumpCoeff, norm_smul, Real.norm_of_nonneg (by positivity)]]
  calc (1 + ‖L‖) ^ M * (((4 : ℝ) ^ d)⁻¹ * ‖𝓕 (prodBump d) ζ‖)
      ≤ ((4 + 4 * Real.sqrt d) ^ M * (1 + ‖ζ‖) ^ M) *
          (((4 : ℝ) ^ d)⁻¹ * ‖𝓕 (prodBump d) ζ‖) := by gcongr
    _ = ((4 : ℝ) ^ d)⁻¹ * (4 + 4 * Real.sqrt d) ^ M *
          ((1 + ‖ζ‖) ^ M * ‖𝓕 (prodBump d) ζ‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((hC₀ ζ).trans (le_max_left _ _)) (by positivity)

private theorem hasSum_fourierBumpCoeff {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) :
    HasSum (fun l : Fin d → ℤ ↦
      fourierBumpCoeff u l * (Real.fourierChar (-⟪v, (4 : ℝ)⁻¹ • intVec l⟫) : ℂ))
      (Real.fourierChar ⟪u, v⟫ : ℂ) := by
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun w ↦
    (Real.fourierChar ⟪w, (4 : ℝ) • u⟫ : ℂ) * prodBump d ((4 : ℝ) • w)
  have hg_smooth : ContDiff ℝ ∞ g := by
    have hph : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin d) ↦
        (Real.fourierChar ⟪w, (4 : ℝ) • u⟫ : ℂ) := by
      rw [show (fun w ↦ (Real.fourierChar ⟪w, (4 : ℝ) • u⟫ : ℂ)) =
          fun w ↦ cexp (((2 * Real.pi * ⟪(4 : ℝ) • u, w⟫ : ℝ) : ℂ) * I) by
        ext w; rw [Real.fourierChar_apply, real_inner_comm]]
      exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (innerSL ℝ ((4 : ℝ) • u)).contDiff)).mul contDiff_const)
    exact hph.mul ((contDiff_prodBump d).comp (by fun_prop))
  have hg_supp : HasCompactSupport g := ((hasCompactSupport_prodBump d).comp_homeomorph
    (Homeomorph.smulOfNeZero (4 : ℝ) (by norm_num))).mul_left
  let G : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := hg_supp.toSchwartzMap hg_smooth
  have hG_coe (w) : G w = g w := hg_supp.toSchwartzMap_toFun hg_smooth w
  have hG_fourier (z : EuclideanSpace ℝ (Fin d)) : 𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ) z =
      (((4 : ℝ) ^ d)⁻¹ : ℝ) • 𝓕 (prodBump d) ((4 : ℝ)⁻¹ • z - u) := by
    rw [show (G : EuclideanSpace ℝ (Fin d) → ℂ) =
        fun w ↦ Real.fourierChar ⟪w, (4 : ℝ) • u⟫ • prodBump d ((4 : ℝ) • w) by
      ext w; rw [hG_coe, Circle.smul_def, smul_eq_mul],
      TauCeti.fourier_fourierChar_smul, TauCeti.fourier_comp_smul, finrank_euclideanSpace_fin,
      abs_of_pos (by positivity)]
    congr 2; rw [smul_sub, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  set o := EuclideanSpace.basisFun (Fin d) ℝ
  have hpoisson := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis G o ((4 : ℝ)⁻¹ • v)
  have hlhs : (∑' ℓ : Submodule.span ℤ (Set.range o), G ((4 : ℝ)⁻¹ • v + ℓ)) =
      (Real.fourierChar ⟪u, v⟫ : ℂ) := by
    rw [tsum_eq_single (0 : Submodule.span ℤ (Set.range o))]
    · rw [ZeroMemClass.coe_zero, add_zero, hG_coe]
      simp only [g, smul_smul, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_smul,
        prodBump_eq_one hv, mul_one, real_inner_smul_right, real_inner_comm]
      exact congrArg (fun r : ℝ ↦ (Real.fourierChar r : ℂ)) (by ring)
    · intro ℓ hℓ; obtain ⟨l, rfl⟩ := (intLatticeEquiv d).surjective ℓ
      obtain ⟨i, hi⟩ : ∃ i : Fin d, l i ≠ 0 := by
        by_contra h; push Not at h
        exact hℓ (Subtype.ext (by rw [coe_intLatticeEquiv, funext h]; ext; simp))
      have hli : (1 : ℝ) ≤ |(l i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
      have hcoord : 3 / 2 ≤ |((4 : ℝ) • ((4 : ℝ)⁻¹ • v + (intLatticeEquiv d l : _))) i| := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_smul]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coe_intLatticeEquiv]
        have htri := abs_sub_abs_le_abs_add (4 * (l i : ℝ)) (v i)
        rw [add_comm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at htri; linarith [hv i]
      rw [hG_coe]; change _ * prodBump d _ = 0
      rw [prodBump_eq_zero_of_exists_ge hcoord, mul_zero]
  have hrhs_eq : (∑' m : Submodule.span ℤ (Set.range o), 𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ) m *
        cexp (2 * Real.pi * I * ⟪(4 : ℝ)⁻¹ • v, (m : _)⟫)) =
      ∑' l : Fin d → ℤ,
        fourierBumpCoeff u l * (Real.fourierChar (-⟪v, (4 : ℝ)⁻¹ • intVec l⟫) : ℂ) := by
    rw [← ((Equiv.neg (Fin d → ℤ)).trans (intLatticeEquiv d)).tsum_eq]
    refine tsum_congr fun l ↦ ?_
    rw [show (((Equiv.neg (Fin d → ℤ)).trans (intLatticeEquiv d) l : _) :
        EuclideanSpace ℝ (Fin d)) = -intVec l by
      ext i; change ((intLatticeEquiv d (-l) : EuclideanSpace ℝ (Fin d))) i = _
      rw [coe_intLatticeEquiv]; simp, hG_fourier]
    congr 1
    · simp only [fourierBumpCoeff]; congr 2; rw [smul_neg, neg_sub_left, add_comm]
    · rw [Real.fourierChar_apply, inner_neg_right, real_inner_smul_left, real_inner_smul_right]
      congr 1; push_cast; ring
  obtain ⟨C, _, hC⟩ := exists_norm_fourierBumpCoeff_le d (d + 1)
  have hsum : Summable fun l : Fin d → ℤ ↦
      fourierBumpCoeff u l * (Real.fourierChar (-⟪v, (4 : ℝ)⁻¹ • intVec l⟫) : ℂ) :=
    Summable.of_norm_bounded ((summable_scatteredWeight (Nat.lt_succ_self d)).mul_left C) fun l ↦ by
      rw [norm_mul, Circle.norm_coe, mul_one]; exact hC u hu l
  have h := hsum.hasSum; rwa [← hrhs_eq, ← hpoisson, hlhs] at h

private theorem scattered_modulation_first {d M : ℕ} (hM : d < M) {C : ℝ}
    (hc_bound : ∀ u : EuclideanSpace ℝ (Fin d), (∀ i, |u i| ≤ 1) →
      ∀ l : Fin d → ℤ, ‖fourierBumpCoeff u l‖ ≤ C * scatteredWeight M l)
    {σ : ℝ} (hσ : 0 < σ) (ξ₀ x₀ : EuclideanSpace ℝ (Fin d))
    {F g : EuclideanSpace ℝ (Fin d) → ℂ} (hinv : ∀ y, F y = 𝓕⁻ g y) (hg : Integrable g)
    (hsupp : ∀ ξ, g ξ ≠ 0 → ∀ i, |ξ i - ξ₀ i| ≤ σ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, |x i - x₀ i| ≤ σ⁻¹) :
    ‖F x‖ ≤ scatteredSum σ M C F x₀ := by
  let e : ℝ → ℂ := fun r ↦ (Real.fourierChar r : ℂ)
  set u := σ • (x - x₀)
  have hu : ∀ i, |u i| ≤ 1 := fun i ↦ by
    simp only [u, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_of_pos hσ]
    exact (mul_le_mul_of_nonneg_left (hx i) hσ.le).trans_eq (mul_inv_cancel₀ hσ.ne')
  let c (l : Fin d → ℤ) : ℂ := e ⟪ξ₀, x - x₀⟫ * fourierBumpCoeff u l * e ⟪ξ₀, latticeShift σ l⟫
  let φ (l : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
    c l * (e ⟪ξ, x₀ - latticeShift σ l⟫ * g ξ)
  have hφ_int (l) : Integrable (φ l) volume :=
    (integrable_fourierChar_mul hg (x₀ - latticeShift σ l)).const_mul (c l)
  have hφ_sum : Summable fun l : Fin d → ℤ ↦ ∫ ξ, ‖φ l ξ‖ := by
    simp_rw [show ∀ l ξ, ‖φ l ξ‖ = ‖fourierBumpCoeff u l‖ * ‖g ξ‖ from
        fun _ _ ↦ by simp [φ, c, e],
      integral_const_mul]
    exact Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))
      (fun l ↦
        mul_le_mul_of_nonneg_right (hc_bound u hu l) (integral_nonneg fun _ ↦ norm_nonneg _))
      (((summable_scatteredWeight hM).mul_left C).mul_right (∫ ξ, ‖g ξ‖))
  have hpt (ξ : EuclideanSpace ℝ (Fin d)) :
      (Real.fourierChar ⟪ξ, x⟫ : ℂ) * g ξ = ∑' l : Fin d → ℤ, φ l ξ := by
    by_cases hg0 : g ξ = 0
    · simp [φ, hg0]
    · set v := σ⁻¹ • (ξ - ξ₀)
      have hv : ∀ i, |v i| ≤ 1 := fun i ↦ by
        simp only [v, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.2 hσ)]
        exact (mul_le_mul_of_nonneg_left (hsupp ξ hg0 i) (inv_nonneg.2 hσ.le)).trans_eq
          (inv_mul_cancel₀ hσ.ne')
      have hhs := ((hasSum_fourierBumpCoeff hu hv).mul_left (e ⟪ξ₀, x - x₀⟫)).mul_right
        (e ⟪ξ, x₀⟫ * g ξ)
      have htarget : e ⟪ξ₀, x - x₀⟫ * e ⟪u, v⟫ * (e ⟪ξ, x₀⟫ * g ξ) = e ⟪ξ, x⟫ * g ξ := by
        rw [← mul_assoc, fourierChar_coe_mul, fourierChar_coe_mul]
        refine congrArg (· * g ξ) (congrArg e ?_)
        have huv : ⟪u, v⟫ = ⟪ξ - ξ₀, x - x₀⟫ := by
          simp only [u, v, real_inner_smul_left, real_inner_smul_right, real_inner_comm]
          rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul]
        rw [huv, inner_sub_left, inner_sub_right, inner_sub_right]; ring
      change e ⟪ξ, x⟫ * g ξ = _; rw [← htarget, ← hhs.tsum_eq]; refine tsum_congr fun l ↦ ?_
      have hexp : e (-⟪v, (4 : ℝ)⁻¹ • intVec l⟫) * e ⟪ξ, x₀⟫ =
          e ⟪ξ₀, latticeShift σ l⟫ * e ⟪ξ, x₀ - latticeShift σ l⟫ := by
        rw [fourierChar_coe_mul, fourierChar_coe_mul]; refine congrArg e ?_
        have hvl : ⟪v, (4 : ℝ)⁻¹ • intVec l⟫ = ⟪ξ - ξ₀, latticeShift σ l⟫ := by
          simp only [v, latticeShift_def, real_inner_smul_left, real_inner_smul_right]
          rw [mul_inv, mul_comm (4 : ℝ)⁻¹ σ⁻¹]; ring
        rw [hvl, inner_sub_left, inner_sub_right]; ring
      calc _ = e ⟪ξ₀, x - x₀⟫ * fourierBumpCoeff u l *
              (e (-⟪v, (4 : ℝ)⁻¹ • intVec l⟫) * e ⟪ξ, x₀⟫) * g ξ := by ring
        _ = φ l ξ := by rw [hexp]; simp only [φ, c]; ring
  have hFx : F x = ∑' l : Fin d → ℤ, c l * spatialShift (latticeShift σ l) F x₀ := by
    rw [hinv x, Real.fourierInv_eq]; simp_rw [Circle.smul_def, smul_eq_mul, hpt]
    rw [← integral_tsum_of_summable_integral_norm hφ_int hφ_sum]
    exact tsum_congr fun l ↦ by
      simp only [φ, e, integral_const_mul, spatialShift_apply, hinv, Real.fourierInv_eq,
        Circle.smul_def, smul_eq_mul]
  have hsum_rhs :=
    summable_scatteredSum_of_bdd hM σ C (F := F) ⟨_, fourierInv_norm_le hinv⟩ x₀
  have hle (l) : ‖c l * spatialShift (latticeShift σ l) F x₀‖ ≤
      (C * scatteredWeight M l) * ‖spatialShift (latticeShift σ l) F x₀‖ := by
    simp only [c, e, norm_mul, Circle.norm_coe, one_mul, mul_one]
    exact mul_le_mul_of_nonneg_right (hc_bound u hu l) (norm_nonneg _)
  have hsum_lhs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hsum_rhs
  rw [hFx, scatteredSum_def]
  exact (norm_tsum_le_tsum_norm hsum_lhs).trans (hsum_lhs.tsum_le_tsum hle hsum_rhs)

private theorem spatialShift_eq_fourierInv {d : ℕ} {F g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hinv : ∀ y, F y = 𝓕⁻ g y) (h y : EuclideanSpace ℝ (Fin d)) :
    spatialShift h F y = 𝓕⁻ (fun ξ ↦ (Real.fourierChar ⟪ξ, -h⟫ : ℂ) * g ξ) y := by
  rw [spatialShift_apply, hinv (y - h), Real.fourierInv_eq, Real.fourierInv_eq]
  congr 1 with ξ
  rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    fourierChar_coe_mul, inner_neg_right, inner_sub_right, sub_eq_add_neg]

/-- **Scattered modulation bound (Fourier-inversion form)**: for `d < M`, there exists
`C = C(d, M) > 0` such that if `F = 𝓕⁻ g` with `g` integrable and supported in
`{ξ | ∀ i, |ξ i - ξ₀ i| ≤ σ}` and `∀ i, |x i - x₀ i| ≤ σ⁻¹`, then
`‖F x‖ ≤ scatteredSum σ M C F x₀ ≤ doubleScatteredSum σ M C F x`. -/
theorem scattered_modulation_bound_of_fourierInv {d M : ℕ} (hM : d < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ : ℝ}, 0 < σ → ∀ (ξ₀ x₀ : EuclideanSpace ℝ (Fin d))
      (F g : EuclideanSpace ℝ (Fin d) → ℂ), (∀ y, F y = 𝓕⁻ g y) → Integrable g →
        (∀ ξ, g ξ ≠ 0 → ∀ i, |ξ i - ξ₀ i| ≤ σ) → ∀ x : EuclideanSpace ℝ (Fin d),
          (∀ i, |x i - x₀ i| ≤ σ⁻¹) → ‖F x‖ ≤ scatteredSum σ M C F x₀ ∧
            scatteredSum σ M C F x₀ ≤ doubleScatteredSum σ M C F x := by
  obtain ⟨C, hC, hc_bound⟩ := exists_norm_fourierBumpCoeff_le d M
  refine ⟨C, hC, fun {σ} hσ ξ₀ x₀ F g hinv hg hsupp x hx ↦
    ⟨scattered_modulation_first hM hc_bound hσ ξ₀ x₀ hinv hg hsupp hx, ?_⟩⟩
  have hF_bdd : ∃ B : ℝ, ∀ y, ‖F y‖ ≤ B := ⟨_, fourierInv_norm_le hinv⟩
  rw [doubleScatteredSum_eq_iterated hM σ hC.le hF_bdd x, scatteredSum_def, scatteredSum_def]
  have hsc_bdd : ∃ B : ℝ, ∀ y, ‖scatteredSum σ M C F y‖ ≤ B :=
    ⟨(∑' l : Fin d → ℤ, C * scatteredWeight M l) * (∫ ξ, ‖g ξ‖), fun y ↦ by
      rw [Real.norm_of_nonneg (scatteredSum_nonneg σ M hC.le F y), scatteredSum_def,
        ← tsum_mul_right]
      exact (summable_scatteredSum_of_bdd hM σ C hF_bdd y).tsum_le_tsum (fun l ↦
        mul_le_mul_of_nonneg_left (fourierInv_norm_le hinv _)
          (mul_nonneg hC.le (scatteredWeight_nonneg M l)))
        (((summable_scatteredWeight hM).mul_left C).mul_right _)⟩
  refine (summable_scatteredSum_of_bdd hM σ C hF_bdd x₀).tsum_le_tsum (fun l₁ ↦ ?_)
    (summable_scatteredSum_of_bdd hM σ C hsc_bdd x)
  refine mul_le_mul_of_nonneg_left ((scattered_modulation_first hM hc_bound hσ ξ₀ x
    (spatialShift_eq_fourierInv hinv (latticeShift σ l₁))
    (integrable_fourierChar_mul hg (-latticeShift σ l₁))
    (fun ξ hξ ↦ hsupp ξ fun h0 ↦ hξ (by simp [h0]))
    (fun i ↦ by rw [abs_sub_comm]; exact hx i)).trans_eq ?_)
    (mul_nonneg hC.le (scatteredWeight_nonneg M l₁))
  rw [spatialShift_apply, Real.norm_of_nonneg (scatteredSum_nonneg σ M hC.le F _),
    scatteredSum_def, scatteredSum_def]
  exact tsum_congr fun l₂ ↦ by simp [spatialShift_apply, sub_sub, add_comm]

/-- **Scattered modulation bound**: for `d < M`, there exists `C = C(d, M) > 0`
such that for continuous integrable `F` with integrable `𝓕 F` supported in
`{ξ | ∀ i, |ξ i - ξ₀ i| ≤ σ}` and `∀ i, |x i - x₀ i| ≤ σ⁻¹`,
`‖F x‖ ≤ scatteredSum σ M C F x₀ ≤ doubleScatteredSum σ M C F x`. -/
theorem scattered_modulation_bound {d M : ℕ} (hM : d < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ : ℝ}, 0 < σ → ∀ (ξ₀ x₀ : EuclideanSpace ℝ (Fin d))
      (F : EuclideanSpace ℝ (Fin d) → ℂ), Continuous F → Integrable F → Integrable (𝓕 F) →
        (∀ ξ, 𝓕 F ξ ≠ 0 → ∀ i, |ξ i - ξ₀ i| ≤ σ) → ∀ x : EuclideanSpace ℝ (Fin d),
          (∀ i, |x i - x₀ i| ≤ σ⁻¹) → ‖F x‖ ≤ scatteredSum σ M C F x₀ ∧
            scatteredSum σ M C F x₀ ≤ doubleScatteredSum σ M C F x :=
  let ⟨C, hC, h⟩ := scattered_modulation_bound_of_fourierInv hM
  ⟨C, hC, fun hσ ξ₀ x₀ F hcont hF hFhat hsupp x hx ↦ h hσ ξ₀ x₀ F (𝓕 F)
    (fun _ ↦ (hF.fourierInv_fourier_eq hFhat hcont.continuousAt).symm) hFhat hsupp x hx⟩

/-- Specialization of `scattered_modulation_bound` to Schwartz functions. -/
theorem scattered_modulation_bound_schwartz {d M : ℕ} (hM : d < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ : ℝ}, 0 < σ → ∀ (ξ₀ x₀ : EuclideanSpace ℝ (Fin d))
      (F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        (∀ ξ, 𝓕 (F : EuclideanSpace ℝ (Fin d) → ℂ) ξ ≠ 0 → ∀ i, |ξ i - ξ₀ i| ≤ σ) →
        ∀ x : EuclideanSpace ℝ (Fin d), (∀ i, |x i - x₀ i| ≤ σ⁻¹) →
          ‖F x‖ ≤ scatteredSum σ M C (F : EuclideanSpace ℝ (Fin d) → ℂ) x₀ ∧
            scatteredSum σ M C (F : EuclideanSpace ℝ (Fin d) → ℂ) x₀ ≤
              doubleScatteredSum σ M C (F : EuclideanSpace ℝ (Fin d) → ℂ) x :=
  let ⟨C, hC, h⟩ := scattered_modulation_bound hM
  ⟨C, hC, fun hσ ξ₀ x₀ F hsupp x hx ↦ h hσ ξ₀ x₀ F F.continuous F.integrable
    (by simpa [SchwartzMap.fourier_coe] using (𝓕 F).integrable) hsupp x hx⟩

end LocalConstancy

/-! ### Square-function scattered modulation bound -/

section SquareFunction

section SquareDefs

variable {d : ℕ} {ι I E : Type*} [MeasurableSpace I] [NormedAddCommGroup E]

section SquareAPI

variable (s : Finset ι) (μ : Measure I) (σ : ℝ) (M : ℕ) (C : ℝ)
  (F : ι → I → EuclideanSpace ℝ (Fin d) → E) (x : EuclideanSpace ℝ (Fin d))

/-- Combined `ℓ²(s, L²(I, μ))` norm `√(∑ q ∈ s, ∫ t, ‖F q t x‖ ^ 2 ∂μ)`. -/
def scatteredSquareNorm : ℝ := Real.sqrt (∑ q ∈ s, ∫ t, ‖F q t x‖ ^ 2 ∂μ)

theorem scatteredSquareNorm_def :
    scatteredSquareNorm s μ F x = Real.sqrt (∑ q ∈ s, ∫ t, ‖F q t x‖ ^ 2 ∂μ) := by
  rw [scatteredSquareNorm]

theorem scatteredSquareNorm_nonneg : 0 ≤ scatteredSquareNorm s μ F x := Real.sqrt_nonneg _

@[simp, grind =]
theorem scatteredSquareNorm_empty : scatteredSquareNorm (∅ : Finset ι) μ F x = 0 := by
  simp [scatteredSquareNorm_def]

@[simp, grind =]
theorem scatteredSquareNorm_zero :
    scatteredSquareNorm s μ (0 : ι → I → EuclideanSpace ℝ (Fin d) → E) x = 0 := by
  simp [scatteredSquareNorm_def]

theorem scatteredSquareNorm_spatialShift (h : EuclideanSpace ℝ (Fin d)) :
    scatteredSquareNorm s μ (fun q t ↦ spatialShift h (F q t)) x =
      spatialShift h (scatteredSquareNorm s μ F) x := by
  rw [scatteredSquareNorm_def, spatialShift_apply, scatteredSquareNorm_def]; rfl

/-- First-order scattered sum of `scatteredSquareNorm` with weights `√(scatteredWeight M l)`. -/
def scatteredSquareSum : ℝ :=
  ∑' l : Fin d → ℤ, (C * Real.sqrt (scatteredWeight M l)) *
    scatteredSquareNorm s μ (fun q t ↦ spatialShift (latticeShift σ l) (F q t)) x

theorem scatteredSquareSum_def : scatteredSquareSum s μ σ M C F x =
    ∑' l : Fin d → ℤ, (C * Real.sqrt (scatteredWeight M l)) *
      scatteredSquareNorm s μ (fun q t ↦ spatialShift (latticeShift σ l) (F q t)) x := by
  rw [scatteredSquareSum]

@[simp, grind =]
theorem scatteredSquareSum_empty : scatteredSquareSum (∅ : Finset ι) μ σ M C F x = 0 := by
  simp [scatteredSquareSum_def]

@[simp, grind =]
theorem scatteredSquareSum_zero :
    scatteredSquareSum s μ σ M C (0 : ι → I → EuclideanSpace ℝ (Fin d) → E) x = 0 := by
  simp [scatteredSquareSum_def, scatteredSquareNorm_def]

/-- Double scattered sum of `scatteredSquareNorm` with weights
`√(scatteredWeight M l₁) * √(scatteredWeight M l₂)`. -/
def doubleScatteredSquareSum : ℝ :=
  ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
    (C * Real.sqrt (scatteredWeight M p.1)) * (C * Real.sqrt (scatteredWeight M p.2)) *
      scatteredSquareNorm s μ (fun q t ↦ spatialShift (latticeShift σ (p.1 + p.2)) (F q t)) x

theorem doubleScatteredSquareSum_def : doubleScatteredSquareSum s μ σ M C F x =
    ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
      (C * Real.sqrt (scatteredWeight M p.1)) * (C * Real.sqrt (scatteredWeight M p.2)) *
        scatteredSquareNorm s μ
          (fun q t ↦ spatialShift (latticeShift σ (p.1 + p.2)) (F q t)) x := by
  rw [doubleScatteredSquareSum]

@[simp, grind =]
theorem doubleScatteredSquareSum_empty :
    doubleScatteredSquareSum (∅ : Finset ι) μ σ M C F x = 0 := by
  simp [doubleScatteredSquareSum_def]

@[simp, grind =]
theorem doubleScatteredSquareSum_zero :
    doubleScatteredSquareSum s μ σ M C (0 : ι → I → EuclideanSpace ℝ (Fin d) → E) x = 0 := by
  simp [doubleScatteredSquareSum_def, scatteredSquareNorm_def]

theorem doubleScatteredSquareSum_nonneg : 0 ≤ doubleScatteredSquareSum s μ σ M C F x :=
  tsum_nonneg fun p ↦ by
    rw [show (C * Real.sqrt (scatteredWeight M p.1)) * (C * Real.sqrt (scatteredWeight M p.2)) * _ =
      C ^ 2 * (Real.sqrt (scatteredWeight M p.1) * Real.sqrt (scatteredWeight M p.2)) *
        scatteredSquareNorm s μ
          (fun q t ↦ spatialShift (latticeShift σ (p.1 + p.2)) (F q t)) x by ring]
    exact mul_nonneg (mul_nonneg (sq_nonneg C)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (scatteredSquareNorm_nonneg _ _ _ _)

end SquareAPI

theorem scatteredSquareSum_nonneg (s : Finset ι) (μ : Measure I) (σ : ℝ) (M : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (F : ι → I → EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ scatteredSquareSum s μ σ M C F x :=
  tsum_nonneg fun _ ↦ mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _))
    (scatteredSquareNorm_nonneg _ _ _ _)

private theorem sq_tsum_mul_le {α : Type*} {w a : α → ℝ} (hw : ∀ l, 0 ≤ w l)
    (hsum_w : Summable w) (hsum_wa : Summable fun l ↦ w l * a l)
    (hsum_wa2 : Summable fun l ↦ w l * a l ^ 2) :
    (∑' l, w l * a l) ^ 2 ≤ (∑' l, w l) * ∑' l, w l * a l ^ 2 := by
  have hfin (s : Finset α) :
      (∑ l ∈ s, w l * a l) ^ 2 ≤ (∑ l ∈ s, w l) * ∑ l ∈ s, w l * a l ^ 2 := by
    simpa only [← mul_assoc, Real.mul_self_sqrt (hw _), mul_pow, Real.sq_sqrt (hw _)] using
      Finset.sum_mul_sq_le_sq_mul_sq s (fun l ↦ Real.sqrt (w l)) (fun l ↦ Real.sqrt (w l) * a l)
  exact le_of_tendsto (hsum_wa.hasSum.pow 2) <| Eventually.of_forall fun s ↦
    (hfin s).trans (mul_le_mul (hsum_w.sum_le_tsum s fun _ _ ↦ hw _)
      (hsum_wa2.sum_le_tsum s fun _ _ ↦ mul_nonneg (hw _) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hw _) (sq_nonneg _)) (tsum_nonneg hw))

private theorem sqrt_tsum_le_tsum_sqrt {α : Type*} {a : α → ℝ}
    (ha : ∀ l, 0 ≤ a l) (hsum_sqrt : Summable fun l ↦ Real.sqrt (a l)) :
    Real.sqrt (∑' l, a l) ≤ ∑' l, Real.sqrt (a l) := by
  refine Real.sqrt_le_iff.2 ⟨tsum_nonneg fun _ ↦ Real.sqrt_nonneg _,
    (Summable.of_nonneg_of_le ha (fun l ↦ by
      simpa [Real.mul_self_sqrt (ha l)] using mul_le_mul_of_nonneg_right
        (hsum_sqrt.le_tsum l fun _ _ ↦ Real.sqrt_nonneg _) (Real.sqrt_nonneg (a l)))
      (hsum_sqrt.mul_left _)).tsum_le_of_sum_le fun s ↦ ?_⟩
  calc ∑ l ∈ s, a l = ∑ l ∈ s, Real.sqrt (a l) ^ 2 :=
        Finset.sum_congr rfl fun l _ ↦ (Real.sq_sqrt (ha l)).symm
    _ ≤ (∑ l ∈ s, Real.sqrt (a l)) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    _ ≤ (∑' l, Real.sqrt (a l)) ^ 2 := pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
        (hsum_sqrt.sum_le_tsum s fun _ _ ↦ Real.sqrt_nonneg _) 2

private theorem integrable_tsum_nonneg {κ : Type*} [Countable κ] {μ : Measure I}
    {ψ : κ → I → ℝ} (hψ_nn : ∀ l t, 0 ≤ ψ l t) (hψ_int : ∀ l, Integrable (ψ l) μ)
    (hψ_sum : Summable fun l ↦ ∫ t, ‖ψ l t‖ ∂μ) : Integrable (fun t ↦ ∑' l, ψ l t) μ :=
  ⟨(AEMeasurable.tsum fun l ↦ (hψ_int l).aemeasurable).aestronglyMeasurable,
    lt_of_le_of_lt ((lintegral_mono fun t ↦ enorm_tsum_nonneg_le fun l ↦ hψ_nn l t).trans_eq
      (lintegral_tsum fun l ↦ (hψ_int l).aestronglyMeasurable.eNorm)) <| by
      simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hψ_int _),
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hψ_sum]
      exact ENNReal.ofReal_lt_top⟩

private theorem exists_bdd_scatteredSquareNorm {s : Finset ι} {μ : Measure I}
    {F : ι → I → EuclideanSpace ℝ (Fin d) → E}
    (h_bdd : ∀ q ∈ s, ∃ B : ℝ, ∀ y, ∫ t, ‖F q t y‖ ^ 2 ∂μ ≤ B) :
    ∃ BS : ℝ, ∀ y, scatteredSquareNorm s μ F y ≤ BS := by
  classical
  choose B_q hB_q using h_bdd
  refine ⟨Real.sqrt (∑ q ∈ s.attach, max (B_q q.1 q.2) 0), fun y ↦ Real.sqrt_le_sqrt ?_⟩
  rw [← Finset.sum_attach s]
  exact Finset.sum_le_sum fun q _ ↦ (hB_q q.1 q.2 y).trans (le_max_left _ _)

private theorem scattered_square_step {M : ℕ} (hM : 2 * d < M) {C : ℝ} (hC : 0 < C)
    (s : Finset ι) (μ : Measure I) (σ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d))
    (F : ι → I → EuclideanSpace ℝ (Fin d) → E)
    (hpt : ∀ q ∈ s, ∀ t, ‖F q t x‖ ≤ scatteredSum σ M C (F q t) x₀)
    (hF_bdd : ∀ q ∈ s, ∀ t, ∃ B : ℝ, ∀ y, ‖F q t y‖ ≤ B)
    (h_int : ∀ q ∈ s, ∀ y, Integrable (fun t ↦ ‖F q t y‖ ^ 2) μ)
    (h_bdd : ∀ q ∈ s, ∃ B : ℝ, ∀ y, ∫ t, ‖F q t y‖ ^ 2 ∂μ ≤ B) :
    scatteredSquareNorm s μ F x ≤
      scatteredSquareSum s μ σ M (C * Real.sqrt (∑' l : Fin d → ℤ, scatteredWeight M l)) F x₀ := by
  have hMd : d < M := by omega
  set W : ℝ := ∑' l : Fin d → ℤ, scatteredWeight M l
  let w := scatteredWeight (d := d) M
  let sh (l : Fin d → ℤ) := fun q t ↦ spatialShift (latticeShift σ l) (F q t)
  let N (l : Fin d → ℤ) := scatteredSquareNorm s μ (sh l) x₀
  have hw := summable_scatteredWeight (d := d) hMd
  have hw_nn := scatteredWeight_nonneg (d := d) M
  have hpt_sq (q) (hq : q ∈ s) (t) :
      ‖F q t x‖ ^ 2 ≤ (C ^ 2 * W) * ∑' l, w l * ‖sh l q t x₀‖ ^ 2 := by
    obtain ⟨B, hB⟩ := hF_bdd q hq t
    have hsc : scatteredSum σ M C (F q t) x₀ = C * ∑' l, w l * ‖sh l q t x₀‖ := by
      rw [scatteredSum_def, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by simp only [w, sh]; ring
    have hsq1 := (pow_le_pow_left₀ (norm_nonneg _) (hpt q hq t) 2).trans_eq (by rw [hsc, mul_pow])
    linarith [mul_le_mul_of_nonneg_left (sq_tsum_mul_le hw_nn hw
      (summable_mul_of_bdd (fun l ↦ ‖sh l q t x₀‖) hw_nn (fun _ ↦ norm_nonneg _) hw
        ⟨B, fun _ ↦ hB _⟩)
      (summable_mul_of_bdd (fun l ↦ ‖sh l q t x₀‖ ^ 2) hw_nn (fun _ ↦ sq_nonneg _) hw
        ⟨(max B 0) ^ 2, fun _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          ((hB _).trans (le_max_left _ _)) 2⟩)) (sq_nonneg C)]
  have hsum_q (q) (hq : q ∈ s) : Summable fun l ↦ w l * ∫ t, ‖sh l q t x₀‖ ^ 2 ∂μ :=
    summable_mul_of_bdd (fun l ↦ ∫ t, ‖sh l q t x₀‖ ^ 2 ∂μ) hw_nn
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hw
      (let ⟨B, hB⟩ := h_bdd q hq; ⟨B, fun _ ↦ hB _⟩)
  have hint_sq (q) (hq : q ∈ s) :
      ∫ t, ‖F q t x‖ ^ 2 ∂μ ≤ (C ^ 2 * W) * ∑' l, w l * ∫ t, ‖sh l q t x₀‖ ^ 2 ∂μ := by
    let ψ (l) (t) := w l * ‖sh l q t x₀‖ ^ 2
    have hψ_int (l) : Integrable (ψ l) μ := (h_int q hq (x₀ - latticeShift σ l)).const_mul _
    have hψ_sum : Summable fun l ↦ ∫ t, ‖ψ l t‖ ∂μ := (hsum_q q hq).congr fun l ↦ by
      simp [ψ, w, abs_of_nonneg (hw_nn l), integral_const_mul]
    calc ∫ t, ‖F q t x‖ ^ 2 ∂μ ≤ (C ^ 2 * W) * ∫ t, (∑' l, ψ l t) ∂μ := by
          rw [← integral_const_mul]
          exact integral_mono (h_int q hq x)
            ((integrable_tsum_nonneg (fun l _ ↦ mul_nonneg (hw_nn l) (sq_nonneg _))
              hψ_int hψ_sum).const_mul _)
            (hpt_sq q hq)
      _ = _ := by
          rw [← integral_tsum_of_summable_integral_norm hψ_int hψ_sum]
          exact congrArg _ <| tsum_congr fun l ↦ by simp [ψ, integral_const_mul]
  have hsum_s : ∑ q ∈ s, ∫ t, ‖F q t x‖ ^ 2 ∂μ ≤ (C ^ 2 * W) * ∑' l, w l * N l ^ 2 := by
    calc ∑ q ∈ s, ∫ t, ‖F q t x‖ ^ 2 ∂μ
        ≤ (C ^ 2 * W) * ∑ q ∈ s, ∑' l, w l * ∫ t, ‖sh l q t x₀‖ ^ 2 ∂μ := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hint_sq
      _ = (C ^ 2 * W) * ∑' l, ∑ q ∈ s, w l * ∫ t, ‖sh l q t x₀‖ ^ 2 ∂μ := by
          rw [Summable.tsum_finsetSum hsum_q]
      _ = _ := congrArg _ <| tsum_congr fun l ↦ by
          rw [← Finset.mul_sum, show N l ^ 2 = _ from
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
  have hsum_sqrt : Summable fun l ↦ Real.sqrt (w l * N l ^ 2) := by
    refine (summable_mul_of_bdd N (fun _ ↦ Real.sqrt_nonneg _)
      (fun _ ↦ scatteredSquareNorm_nonneg _ _ _ _) (summable_sqrt_scatteredWeight hM)
      (let ⟨BS, hBS⟩ := exists_bdd_scatteredSquareNorm h_bdd; ⟨BS, fun _ ↦ hBS _⟩)).congr fun l ↦ ?_
    rw [Real.sqrt_mul (hw_nn l), Real.sqrt_sq (scatteredSquareNorm_nonneg _ _ _ _)]
  have hW_nn : 0 ≤ W := (tsum_scatteredWeight_pos hMd).le
  rw [scatteredSquareNorm_def]
  calc Real.sqrt (∑ q ∈ s, ∫ t, ‖F q t x‖ ^ 2 ∂μ)
      ≤ (C * Real.sqrt W) * Real.sqrt (∑' l, w l * N l ^ 2) := by
        rw [← Real.sqrt_sq hC.le, ← Real.sqrt_mul (sq_nonneg C), ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hsum_s
    _ ≤ (C * Real.sqrt W) * ∑' l, Real.sqrt (w l * N l ^ 2) := mul_le_mul_of_nonneg_left
        (sqrt_tsum_le_tsum_sqrt (fun _ ↦ mul_nonneg (hw_nn _) (sq_nonneg _)) hsum_sqrt)
        (by positivity)
    _ = scatteredSquareSum s μ σ M (C * Real.sqrt W) F x₀ := by
        rw [scatteredSquareSum_def, ← tsum_mul_left]
        exact tsum_congr fun l ↦ by
          rw [Real.sqrt_mul (hw_nn l), Real.sqrt_sq (scatteredSquareNorm_nonneg _ _ _ _)]
          simp only [sh]; ring

end SquareDefs

/-- **Square-function scattered modulation bound (Fourier-inversion form)**: for `2 * d < M`,
there exists `C' = C'(d, M) > 0` such that for `F q t = 𝓕⁻ (g q t)` with `g q t` integrable and
supported in `{ξ | ∀ i, |ξ i - ξ₀ q t i| ≤ σ}`, uniformly `L²(μ)`-bounded in `y`, and
`∀ i, |x i - x₀ i| ≤ σ⁻¹`,
`scatteredSquareNorm s μ F x ≤ scatteredSquareSum s μ σ M C' F x₀ ≤ doubleScatteredSquareSum ...`.
-/
theorem scattered_square_bound_of_fourierInv {d M : ℕ} (hM : 2 * d < M) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {ι I : Type*} [MeasurableSpace I] (s : Finset ι) (μ : Measure I)
      {σ : ℝ}, 0 < σ → ∀ (ξ₀ : ι → I → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d))
        (F g : ι → I → EuclideanSpace ℝ (Fin d) → ℂ), (∀ q ∈ s, ∀ t y, F q t y = 𝓕⁻ (g q t) y) →
        (∀ q ∈ s, ∀ t, Integrable (g q t)) →
        (∀ q ∈ s, ∀ t ξ, g q t ξ ≠ 0 → ∀ i, |ξ i - ξ₀ q t i| ≤ σ) →
        (∀ q ∈ s, ∀ y, Integrable (fun t ↦ ‖F q t y‖ ^ 2) μ) →
        (∀ q ∈ s, ∃ B : ℝ, ∀ y, ∫ t, ‖F q t y‖ ^ 2 ∂μ ≤ B) → ∀ x : EuclideanSpace ℝ (Fin d),
          (∀ i, |x i - x₀ i| ≤ σ⁻¹) →
            scatteredSquareNorm s μ F x ≤ scatteredSquareSum s μ σ M C' F x₀ ∧
              scatteredSquareSum s μ σ M C' F x₀ ≤ doubleScatteredSquareSum s μ σ M C' F x := by
  have hMd : d < M := by omega
  obtain ⟨C, hC, hmod⟩ := scattered_modulation_bound_of_fourierInv (d := d) hMd
  set C' : ℝ := C * Real.sqrt (∑' l : Fin d → ℤ, scatteredWeight M l)
  have hC'_pos : 0 < C' := mul_pos hC (Real.sqrt_pos.2 (tsum_scatteredWeight_pos hMd))
  refine ⟨C', hC'_pos, fun {_ _} _ s μ {σ} hσ ξ₀ x₀ F g hinv hg hsupp h_int h_bdd x hx ↦ ?_⟩
  have hF_bdd (q) (hq : q ∈ s) (t) : ∃ B : ℝ, ∀ y, ‖F q t y‖ ≤ B :=
    ⟨_, fourierInv_norm_le (hinv q hq t)⟩
  refine ⟨scattered_square_step hM hC s μ σ x₀ x F
    (fun q hq t ↦ (hmod hσ (ξ₀ q t) x₀ (F q t) (g q t) (hinv q hq t) (hg q hq t)
      (hsupp q hq t) x hx).1) hF_bdd h_int h_bdd, ?_⟩
  obtain ⟨BS, hBS⟩ := exists_bdd_scatteredSquareNorm h_bdd
  let w (l : Fin d → ℤ) := C' * Real.sqrt (scatteredWeight M l)
  let sh (l : Fin d → ℤ) := fun q t ↦ spatialShift (latticeShift σ l) (F q t)
  have hw_nn (l) : 0 ≤ w l := mul_nonneg hC'_pos.le (Real.sqrt_nonneg _)
  have hsum_w : Summable w := (summable_sqrt_scatteredWeight (d := d) hM).mul_left C'
  have hsum_lhs := summable_mul_of_bdd (fun l ↦ scatteredSquareNorm s μ (sh l) x₀)
    hw_nn (fun _ ↦ scatteredSquareNorm_nonneg _ _ _ _) hsum_w ⟨BS, fun _ ↦ hBS _⟩
  have hsum_prod := summable_mul_of_bdd
    (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ scatteredSquareNorm s μ (sh (p.1 + p.2)) x)
    (fun p ↦ mul_nonneg (hw_nn p.1) (hw_nn p.2)) (fun _ ↦ scatteredSquareNorm_nonneg _ _ _ _)
    (hsum_w.mul_of_nonneg hsum_w hw_nn hw_nn) ⟨BS, fun _ ↦ hBS _⟩
  have hsum_rhs :
      Summable fun l₁ ↦ ∑' l₂, w l₁ * w l₂ * scatteredSquareNorm s μ (sh (l₁ + l₂)) x :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦
        mul_nonneg (mul_nonneg (hw_nn _) (hw_nn _)) (scatteredSquareNorm_nonneg _ _ _ _))
      (fun l₁ ↦ by
        rw [← tsum_mul_right, ← tsum_mul_left]
        exact (hsum_prod.prod_factor l₁).tsum_le_tsum (fun l₂ ↦ by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((hBS _).trans (le_max_left _ _)) (hw_nn _)) (hw_nn _))
          ((hsum_w.mul_right (max BS 0)).mul_left _))
      (hsum_w.mul_right ((∑' l₂, w l₂) * max BS 0))
  rw [scatteredSquareSum_def, doubleScatteredSquareSum_def,
    hsum_prod.tsum_prod' hsum_prod.prod_factor]
  refine hsum_lhs.tsum_le_tsum (fun l₁ ↦ ?_) hsum_rhs
  have hstep := scattered_square_step hM hC s μ σ x x₀ (sh l₁)
    (fun q hq t ↦ (hmod hσ (ξ₀ q t) x (sh l₁ q t)
      (fun ξ ↦ (Real.fourierChar ⟪ξ, -latticeShift σ l₁⟫ : ℂ) * g q t ξ)
      (spatialShift_eq_fourierInv (hinv q hq t) (latticeShift σ l₁))
      (integrable_fourierChar_mul (hg q hq t) (-latticeShift σ l₁))
      (fun ξ hξ ↦ hsupp q hq t ξ fun h0 ↦ hξ (by simp [h0]))
      x₀ (fun i ↦ by rw [abs_sub_comm]; exact hx i)).1)
    (fun q hq t ↦ let ⟨B, hB⟩ := hF_bdd q hq t; ⟨B, fun y ↦ hB (y - latticeShift σ l₁)⟩)
    (fun q hq y ↦ h_int q hq (y - latticeShift σ l₁))
    (fun q hq ↦ let ⟨B, hB⟩ := h_bdd q hq; ⟨B, fun y ↦ hB (y - latticeShift σ l₁)⟩)
  refine (mul_le_mul_of_nonneg_left hstep (hw_nn l₁)).trans_eq ?_
  rw [scatteredSquareSum_def, ← tsum_mul_left]
  exact tsum_congr fun l₂ ↦ by
    simp only [sh, w, C', scatteredSquareNorm_def, spatialShift_apply,
      latticeShift_add, sub_sub, add_comm, mul_assoc]

/-- **Square-function scattered modulation bound**: for `2 * d < M`, there exists
`C' = C'(d, M) > 0` such that for continuous integrable `F q t` (`q ∈ s`) with integrable
`𝓕 (F q t)` supported in `{ξ | ∀ i, |ξ i - ξ₀ q t i| ≤ σ}`, uniformly `L²(μ)`-bounded in `y`,
and `∀ i, |x i - x₀ i| ≤ σ⁻¹`,
`scatteredSquareNorm s μ F x ≤ scatteredSquareSum s μ σ M C' F x₀ ≤ doubleScatteredSquareSum ...`.
-/
theorem scattered_square_bound {d M : ℕ} (hM : 2 * d < M) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {ι I : Type*} [MeasurableSpace I] (s : Finset ι) (μ : Measure I)
      {σ : ℝ}, 0 < σ → ∀ (ξ₀ : ι → I → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d))
        (F : ι → I → EuclideanSpace ℝ (Fin d) → ℂ), (∀ q ∈ s, ∀ t, Continuous (F q t)) →
        (∀ q ∈ s, ∀ t, Integrable (F q t)) → (∀ q ∈ s, ∀ t, Integrable (𝓕 (F q t))) →
        (∀ q ∈ s, ∀ t ξ, 𝓕 (F q t) ξ ≠ 0 → ∀ i, |ξ i - ξ₀ q t i| ≤ σ) →
        (∀ q ∈ s, ∀ y, Integrable (fun t ↦ ‖F q t y‖ ^ 2) μ) →
        (∀ q ∈ s, ∃ B : ℝ, ∀ y, ∫ t, ‖F q t y‖ ^ 2 ∂μ ≤ B) → ∀ x : EuclideanSpace ℝ (Fin d),
          (∀ i, |x i - x₀ i| ≤ σ⁻¹) →
            scatteredSquareNorm s μ F x ≤ scatteredSquareSum s μ σ M C' F x₀ ∧
              scatteredSquareSum s μ σ M C' F x₀ ≤
                doubleScatteredSquareSum s μ σ M C' F x :=
  let ⟨C', hC', h⟩ := scattered_square_bound_of_fourierInv hM
  ⟨C', hC', fun {_ _} _ s μ {_} hσ ξ₀ x₀ F hcont hF hFhat hsupp h_int h_bdd x hx ↦
    h s μ hσ ξ₀ x₀ F (fun q t ↦ 𝓕 (F q t))
      (fun q hq t _ ↦ ((hF q hq t).fourierInv_fourier_eq (hFhat q hq t)
        (hcont q hq t).continuousAt).symm) hFhat hsupp h_int h_bdd x hx⟩

end SquareFunction

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- For every `d : ℕ`, `σ > 0`, and frequency center `ξ₀`, there exists a Schwartz function whose
Fourier transform is supported in `{ξ | ∀ i, |ξ i - ξ₀ i| ≤ σ}` and satisfies `0 < ‖F 0‖`. -/
theorem exists_nonzero_bandlimited_schwartz (d : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (ξ₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      0 < ‖F 0‖ ∧ ∀ ξ, 𝓕 (F : EuclideanSpace ℝ (Fin d) → ℂ) ξ ≠ 0 → ∀ i, |ξ i - ξ₀ i| ≤ σ := by
  let gFun : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ prodBump d ((2 * σ⁻¹) • (ξ - ξ₀))
  have hg_smooth : ContDiff ℝ ∞ gFun := (contDiff_prodBump d).comp (by fun_prop)
  have hg_supp : HasCompactSupport gFun := (hasCompactSupport_prodBump d).comp_homeomorph
    ((Homeomorph.subRight ξ₀).trans (Homeomorph.smulOfNeZero (2 * σ⁻¹) (by positivity)))
  let g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := hg_supp.toSchwartzMap hg_smooth
  let F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕⁻ g
  refine ⟨F, ?_, ?_⟩
  · have hg_int : Integrable gFun volume :=
      hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp
    have hF0 : F 0 = ∫ ξ, gFun ξ := by
      rw [show F 0 = 𝓕⁻ (g : EuclideanSpace ℝ (Fin d) → ℂ) 0 from
        congrFun (SchwartzMap.fourierInv_coe g) 0, Real.fourierInv_eq]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by
        simp [g, hg_supp.toSchwartzMap_toFun hg_smooth])
    have hre_pos : 0 < ∫ ξ, (gFun ξ).re :=
      integral_pos_of_integrable_nonneg_ne_zero (Complex.continuous_re.comp hg_smooth.continuous)
        (Complex.reCLM.integrable_comp hg_int) (fun ξ ↦ by
          rw [show gFun ξ = ((∏ i : Fin d, bump1D (((2 * σ⁻¹) • (ξ - ξ₀)) i) : ℝ) : ℂ) by
            simp [gFun, prodBump], Complex.ofReal_re]
          exact Finset.prod_nonneg fun _ _ ↦ bump1D.nonneg) (x := ξ₀) (by
            have : gFun ξ₀ = 1 := by
              simp only [gFun, sub_self, smul_zero]; exact prodBump_eq_one fun _ ↦ by simp
            rw [this, Complex.one_re]; exact one_ne_zero)
    exact lt_of_lt_of_le hre_pos
      ((hF0 ▸ (Complex.reCLM.integral_comp_comm hg_int).symm) ▸ Complex.re_le_norm _)
  · intro ξ hξ i
    rw [show 𝓕 (F : EuclideanSpace ℝ (Fin d) → ℂ) = (g : EuclideanSpace ℝ (Fin d) → ℂ) by
      rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq],
      hg_supp.toSchwartzMap_toFun hg_smooth] at hξ
    by_contra hlt; push Not at hlt
    exact hξ (prodBump_eq_zero_of_exists_ge (i := i) <| by
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * σ⁻¹)]
      have : 2 < 2 * σ⁻¹ * |ξ i - ξ₀ i| :=
        calc (2 : ℝ) = 2 * σ⁻¹ * σ := by field_simp
          _ < _ := by gcongr
      linarith)

/-- Non-vacuity witness: for every `d < M`, `σ > 0`, `C > 0`, and `ξ₀`, there exists a
band-limited Schwartz function whose `scatteredSum` is strictly positive at `0`. -/
theorem exists_pos_scatteredSum_bandlimited {d M : ℕ} (hM : d < M) {σ C : ℝ}
    (hσ : 0 < σ) (hC : 0 < C) (ξ₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ F : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      (∀ ξ, 𝓕 (F : EuclideanSpace ℝ (Fin d) → ℂ) ξ ≠ 0 → ∀ i, |ξ i - ξ₀ i| ≤ σ) ∧
        0 < scatteredSum σ M C (F : EuclideanSpace ℝ (Fin d) → ℂ) 0 := by
  obtain ⟨F, hF0, hsupp⟩ := exists_nonzero_bandlimited_schwartz d hσ ξ₀
  have hF_bdd : ∃ B : ℝ, ∀ y, ‖(F : EuclideanSpace ℝ (Fin d) → ℂ) y‖ ≤ B := by
    obtain ⟨B, hB⟩ := F.decay' 0 0
    exact ⟨B, fun y ↦ by
      have hy := hB y; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hy; exact hy⟩
  have h0 := (summable_scatteredSum_of_bdd hM σ C hF_bdd 0).le_tsum 0 fun _ _ ↦
    mul_nonneg (mul_nonneg hC.le (scatteredWeight_nonneg M _)) (norm_nonneg _)
  rw [← scatteredSum_def] at h0
  exact ⟨F, hsupp, lt_of_lt_of_le (show 0 < (C * scatteredWeight (d := d) M 0) *
    ‖spatialShift (latticeShift σ 0) (F : EuclideanSpace ℝ (Fin d) → ℂ) 0‖ by
      simpa using mul_pos hC hF0) h0⟩

end Witnesses

end PaperLib.MeasureTheory
