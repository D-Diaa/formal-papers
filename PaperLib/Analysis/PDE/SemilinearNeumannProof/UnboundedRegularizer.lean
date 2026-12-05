module

public import PaperLib.Analysis.PDE.SemilinearNeumannProof.UnboundedPartition
public import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicRegularizer

/-!
# Unbounded-Domain Parabolic Neumann Right Regularizer

Constructs the unbounded-domain right regularizer `unboundedRegularizer` using the locally finite
`tsumSupportedParabolicC2` and `tsumSupportedHolder` operators from `UnboundedPartition`, and proves
its linearity, zero initial condition, homogeneous Neumann boundary condition, uniform Schauder norm
bound, lower-order norm bound, and operator error estimate `‖L(R f) - f‖` depending solely on the
finite geometric overlap multiplicity `P.overlapPair`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Finset TauCeti ParabolicSpaceTime
  ParabolicC2HolderSpace
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Laplacian
  BoundedContinuousFunction

open TauCeti.PDE

namespace PaperLib.PDE

/-! ### Section 1: Cutoff Extensions for Unbounded Partitions -/

section UnboundedCutoffExtension

variable {n : ℕ}

private local instance instNormedGradUR (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance

private local instance instNormedSpaceGradUR (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance

private local instance instNormedHessUR (m : ℕ) :
    NormedAddCommGroup
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
  inferInstance

private local instance instNormedSpaceHessUR (m : ℕ) :
    NormedSpace ℝ
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
  inferInstance

private def extInterior0U {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ) (f : CylHolder α D.interiorSet τ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  extendCylByCutoff hα₀ hα₁ hτ id le_rfl LipschitzWith.id P.eta0 P.eta0HolderConst
    P.eta0HolderConst_nonneg
    (fun w ↦ abs_le.mpr ⟨by linarith [P.eta0_nonneg w], P.eta0_le_one w⟩)
    P.hold_eta0
    (fun w hne ↦ subset_closure (P.tsupport_eta0_subset (subset_tsupport _ hne)))
    f

private lemma extInterior0U_apply_cyl {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ) (f : CylHolder α D.interiorSet τ)
    (p : closure (parabolicCylinder D.interiorSet τ)) :
    extInterior0U hα₀ hα₁ P hτ f (cylToSlab hτ p) = P.eta0 p.1.space * f p := by
  by_cases hne : P.eta0 p.1.space ≠ 0
  · have hne' : P.eta0 (cylToSlab hτ p).1.space ≠ 0 := by simpa [coe_cylToSlab] using hne
    rw [extInterior0U, extendCylByCutoff_apply_of_ne_zero (hne := hne')]
    simp only [coe_cylToSlab, id_eq]
    congr 2
    ext <;> simp
  · rw [not_not] at hne
    have h0' : P.eta0 (cylToSlab hτ p).1.space = 0 := by simpa [coe_cylToSlab] using hne
    rw [extInterior0U, extendCylByCutoff_apply_of_eq_zero (h0 := h0'), hne, zero_mul]

private lemma extInterior0U_sub {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ) (f₁ f₂ : CylHolder α D.interiorSet τ) :
    extInterior0U hα₀ hα₁ P hτ (f₁ - f₂) =
      extInterior0U hα₀ hα₁ P hτ f₁ - extInterior0U hα₀ hα₁ P hτ f₂ :=
  extendCylByCutoff_sub ..

private lemma norm_extInterior0U_le {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ) (f : CylHolder α D.interiorSet τ) :
    ‖extInterior0U hα₀ hα₁ P hτ f‖ ≤ (2 + P.eta0HolderConst) * ‖f‖ :=
  (norm_extendCylByCutoff_le ..).trans_eq (by norm_num)

private lemma lipschitzWith_chart_comp_evenReflectU (hn : 0 < n)
    {δ : ℝ} {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ}
    {z₀ : EuclideanSpace ℝ (Fin n)}
    (Φ : StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀) :
    LipschitzWith 2 (fun w ↦ Φ.toFun (pnsEvenRefl hn w)) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h1 := Φ.lip_toFun (pnsEvenRefl hn w₁) (pnsEvenRefl hn w₂)
  have h2 : ‖pnsEvenRefl hn w₁ - pnsEvenRefl hn w₂‖ ≤ ‖w₁ - w₂‖ := by
    simpa [dist_eq_norm] using (lipschitzWith_evenReflect hn).dist_le_mul w₁ w₂
  change ‖Φ.toFun (pnsEvenRefl hn w₁) - Φ.toFun (pnsEvenRefl hn w₂)‖ ≤ (2 : ℝ) * ‖w₁ - w₂‖
  linarith [norm_nonneg (pnsEvenRefl hn w₁ - pnsEvenRefl hn w₂)]

private lemma hold_eta_comp_chart_evenReflectU (hn : 0 < n) {α : ℝ≥0} (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) (w₁ w₂ : EuclideanSpace ℝ (Fin n)) :
    |P.eta j ((P.chart j hj).toFun (pnsEvenRefl hn w₁)) -
      P.eta j ((P.chart j hj).toFun (pnsEvenRefl hn w₂))| ≤
      (2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ‖w₁ - w₂‖ ^ (α : ℝ) := by
  have h1 := P.hold_eta j ((P.chart j hj).toFun (pnsEvenRefl hn w₁))
    ((P.chart j hj).toFun (pnsEvenRefl hn w₂))
  have hlip : ‖(P.chart j hj).toFun (pnsEvenRefl hn w₁) -
      (P.chart j hj).toFun (pnsEvenRefl hn w₂)‖ ≤ 2 * ‖w₁ - w₂‖ := by
    simpa [dist_eq_norm] using
      (lipschitzWith_chart_comp_evenReflectU hn (P.chart j hj)).dist_le_mul w₁ w₂
  have h2pow : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (show (α : ℝ) ≤ 1 from hα₁.le)
  have hrpow : ‖(P.chart j hj).toFun (pnsEvenRefl hn w₁) -
      (P.chart j hj).toFun (pnsEvenRefl hn w₂)‖ ^ (α : ℝ) ≤ 2 * ‖w₁ - w₂‖ ^ (α : ℝ) := by
    calc _ ≤ (2 * ‖w₁ - w₂‖) ^ (α : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hlip α.coe_nonneg
      _ = (2 : ℝ) ^ (α : ℝ) * ‖w₁ - w₂‖ ^ (α : ℝ) :=
          Real.mul_rpow (by norm_num) (norm_nonneg _)
      _ ≤ 2 * ‖w₁ - w₂‖ ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (norm_nonneg _) _)
  have hnn : 0 ≤ P.etaHolderConst * r⁻¹ ^ (α : ℝ) :=
    mul_nonneg P.etaHolderConst_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _)
  exact h1.trans ((mul_le_mul_of_nonneg_left hrpow hnn).trans_eq (by ring))

private lemma chart_evenReflect_mem_closureU (hn : 0 < n) {α : ℝ≥0}
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) (w : EuclideanSpace ℝ (Fin n))
    (hne : P.eta j ((P.chart j hj).toFun (pnsEvenRefl hn w)) ≠ 0) :
    (P.chart j hj).toFun (pnsEvenRefl hn w) ∈ closure D.interiorSet := by
  have hts : (P.chart j hj).toFun (pnsEvenRefl hn w) ∈ tsupport (P.eta j) :=
    subset_tsupport _ hne
  have hnorm : ‖pnsEvenRefl hn w‖ ≤ r / 2 := by
    simpa only [(P.chart j hj).left_inv] using P.tsupport_eta_inv_subset j hj _ hts
  exact ((P.chart j hj).mem_closure_iff (pnsEvenRefl hn w) (by linarith)).mpr
    (verticalCoord_evenReflect_nonneg hn w)

private def extBoundaryEvenU (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) {τ : ℝ} (hτ : 0 < τ) (f : CylHolder α D.interiorSet τ) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ :=
  extendCylByCutoff hα₀ hα₁ hτ
    (fun w ↦ (P.chart j hj).toFun (pnsEvenRefl hn w)) (K_ψ := 2) (by norm_num)
    (lipschitzWith_chart_comp_evenReflectU hn (P.chart j hj))
    (fun w ↦ P.eta j ((P.chart j hj).toFun (pnsEvenRefl hn w)))
    (2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ))
    (mul_nonneg (mul_nonneg (by norm_num) P.etaHolderConst_nonneg)
      (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _))
    (fun w ↦ abs_le.mpr ⟨by linarith [P.eta_nonneg j ((P.chart j hj).toFun (pnsEvenRefl hn w))],
      P.eta_le_one j _⟩)
    (hold_eta_comp_chart_evenReflectU hn hα₁ hr P hj)
    (chart_evenReflect_mem_closureU hn hr h4r P hj)
    f

private lemma extBoundaryEvenU_verticalReflect (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) {τ : ℝ} (hτ : 0 < τ) (f : CylHolder α D.interiorSet τ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f (slabSpaceMap (verticalReflect hn) p) =
      extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f p := by
  obtain ⟨w, t, rfl⟩ : ∃ w t, slabMk w t = p := ⟨_, _, slabMk_space_slabTime p⟩
  rw [slabSpaceMap_slabMk]
  by_cases hne : P.eta j ((P.chart j hj).toFun (pnsEvenRefl hn w)) ≠ 0
  · have hne1 : P.eta j ((P.chart j hj).toFun (pnsEvenRefl hn
        (slabMk (verticalReflect hn w) t).1.space)) ≠ 0 := by
      simpa [space_slabMk, evenReflect_verticalReflect] using hne
    have hne2 : P.eta j ((P.chart j hj).toFun (pnsEvenRefl hn (slabMk w t).1.space)) ≠ 0 := by
      simpa [space_slabMk] using hne
    rw [extBoundaryEvenU, extendCylByCutoff_apply_of_ne_zero (hne := hne1),
      extendCylByCutoff_apply_of_ne_zero (hne := hne2)]
    simp only [space_slabMk, time_slabMk, evenReflect_verticalReflect]
  · rw [not_not] at hne
    have h01 : P.eta j ((P.chart j hj).toFun (pnsEvenRefl hn
        (slabMk (verticalReflect hn w) t).1.space)) = 0 := by
      simpa [space_slabMk, evenReflect_verticalReflect] using hne
    have h02 : P.eta j ((P.chart j hj).toFun (pnsEvenRefl hn (slabMk w t).1.space)) = 0 := by
      simpa [space_slabMk] using hne
    rw [extBoundaryEvenU, extendCylByCutoff_apply_of_eq_zero (h0 := h01),
      extendCylByCutoff_apply_of_eq_zero (h0 := h02)]

private lemma extBoundaryEvenU_pullback_apply (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) {τ : ℝ} (hτ : 0 < τ) (f : CylHolder α D.interiorSet τ)
    (p : closure (parabolicCylinder D.interiorSet τ)) :
    extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f
        (slabSpaceMap (P.chart j hj).invFun (cylToSlab hτ p)) =
      P.eta j p.1.space * f p := by
  set x := p.1.space
  set w := (P.chart j hj).invFun x
  set t := slabTime (cylToSlab hτ p)
  have hmk : cylToSlab hτ p = slabMk x t := by
    simpa only [coe_cylToSlab, x, t] using (slabMk_space_slabTime (cylToSlab hτ p)).symm
  rw [hmk, slabSpaceMap_slabMk]
  have hx_cl : x ∈ closure D.interiorSet := ((mem_closure_parabolicCylinder_iff hτ).mp p.2).1
  by_cases hne : P.eta j ((P.chart j hj).toFun (pnsEvenRefl hn w)) ≠ 0
  · have hts : (P.chart j hj).toFun (pnsEvenRefl hn w) ∈ tsupport (P.eta j) :=
      subset_tsupport _ hne
    have hnorm_ev : ‖pnsEvenRefl hn w‖ ≤ r / 2 := by
      simpa only [(P.chart j hj).left_inv] using P.tsupport_eta_inv_subset j hj _ hts
    have hnorm_w : ‖w‖ < ρ₁ := by
      rw [← norm_evenReflect hn w]; linarith
    have hvw : 0 ≤ verticalCoord w :=
      ((P.chart j hj).mem_closure_iff w hnorm_w).mp (by rwa [(P.chart j hj).right_inv])
    have hev : pnsEvenRefl hn w = w := evenReflect_of_verticalCoord_nonneg hn hvw
    have hne' : P.eta j ((P.chart j hj).toFun (pnsEvenRefl hn (slabMk w t).1.space)) ≠ 0 := by
      simpa [space_slabMk] using hne
    rw [extBoundaryEvenU, extendCylByCutoff_apply_of_ne_zero (hne := hne')]
    have hfx : (P.chart j hj).toFun (pnsEvenRefl hn (slabMk w t).1.space) = p.1.space := by
      rw [space_slabMk, hev, (P.chart j hj).right_inv]
    refine congrArg₂ (· * ·) (congrArg (P.eta j) hfx)
      (congrArg f (Subtype.ext (ParabolicSpaceTime.ext ?_ ?_)))
    · rw [space_ofCoords, hfx]
    · rw [time_ofCoords, time_slabMk, ← time_slabMk x t, ← hmk, coe_cylToSlab]
  · rw [not_not] at hne
    have h0' : P.eta j ((P.chart j hj).toFun (pnsEvenRefl hn (slabMk w t).1.space)) = 0 := by
      simpa [space_slabMk] using hne
    have hηx : P.eta j x = 0 := by
      by_contra hx_ne
      have hts : x ∈ tsupport (P.eta j) := subset_tsupport _ hx_ne
      have hnorm_w : ‖w‖ ≤ r / 2 := P.tsupport_eta_inv_subset j hj x hts
      have hvw : 0 ≤ verticalCoord w :=
        ((P.chart j hj).mem_closure_iff w (by linarith)).mp (by rwa [(P.chart j hj).right_inv])
      have hev : pnsEvenRefl hn w = w := evenReflect_of_verticalCoord_nonneg hn hvw
      rw [hev, (P.chart j hj).right_inv] at hne
      exact hx_ne hne
    rw [extBoundaryEvenU, extendCylByCutoff_apply_of_eq_zero (h0 := h0'), hηx, zero_mul]

private lemma extBoundaryEvenU_sub (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) {τ : ℝ} (hτ : 0 < τ) (f₁ f₂ : CylHolder α D.interiorSet τ) :
    extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ (f₁ - f₂) =
      extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f₁ -
      extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f₂ :=
  extendCylByCutoff_sub ..

private lemma norm_extBoundaryEvenU_le (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) {τ : ℝ} (hτ : 0 < τ) (f : CylHolder α D.interiorSet τ) :
    ‖extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f‖ ≤
      (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ‖f‖ :=
  (norm_extendCylByCutoff_le ..).trans_eq (by norm_num)

private lemma partition_ext_sum_eqU (hn : 0 < n) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ) (f : CylHolder α D.interiorSet τ)
    (p : closure (parabolicCylinder D.interiorSet τ)) :
    P.zeta0 p.1.space * extInterior0U hα₀ hα₁ P hτ f (cylToSlab hτ p) +
      bdryTsum P (fun j hj ↦ P.zeta j hj p.1.space *
        extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f
          (slabSpaceMap (P.chart j hj).invFun (cylToSlab hτ p))) = f p := by
  have h0 : P.zeta0 p.1.space * extInterior0U hα₀ hα₁ P hτ f (cylToSlab hτ p) =
      P.eta0 p.1.space * f p := by
    rw [extInterior0U_apply_cyl]
    by_cases hne : P.eta0 p.1.space ≠ 0
    · rw [P.zeta0_eq_one_on_tsupport _ (subset_tsupport _ hne), one_mul]
    · rw [not_not] at hne; rw [hne, zero_mul, mul_zero]
  obtain ⟨S, hS, _, hScov⟩ := P.overlap_ball p.1.space
  have hnot_supp : ∀ j (hj : j ∈ P.bdryIdx), j ∉ S → p.1.space ∉ tsupport (P.zeta j hj) :=
    fun j hj hjS hts ↦ hjS (hScov j hj p.1.space (mem_closedBall_self hr.le) hts)
  have hzero_zeta : ∀ j (hj : j ∈ P.bdryIdx), j ∉ S → P.zeta j hj p.1.space = 0 :=
    fun j hj hjS ↦ by by_contra hne; exact hnot_supp j hj hjS (subset_tsupport _ hne)
  have hzero_eta : ∀ j (hj : j ∈ P.bdryIdx), j ∉ S → P.eta j p.1.space = 0 :=
    fun j hj hjS ↦ by
      by_contra hne
      have hts : p.1.space ∈ tsupport (P.zeta j hj) := subset_tsupport _ (by
        rw [Function.mem_support, P.zeta_eq_one_on_tsupport j hj _ (subset_tsupport _ hne)]
        norm_num)
      exact hnot_supp j hj hjS hts
  have hsum : bdryTsum P (fun j hj ↦ P.zeta j hj p.1.space *
        extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f
          (slabSpaceMap (P.chart j hj).invFun (cylToSlab hτ p))) =
      (∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
        (fun _ ↦ P.eta j p.1.space) (fun _ ↦ 0)) * f p := by
    rw [bdryTsum_eq_sum_of_supp P hS (fun j hj hjS ↦ by rw [hzero_zeta j hj hjS, zero_mul]),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hjS ↦ ?_
    have hj := hS j hjS
    simp only [hj, ↓reduceDIte]
    rw [extBoundaryEvenU_pullback_apply]
    by_cases hne : P.eta j p.1.space ≠ 0
    · rw [P.zeta_eq_one_on_tsupport j hj _ (subset_tsupport _ hne), one_mul]
    · rw [not_not] at hne; rw [hne, zero_mul, mul_zero]
  have heta_eq : (∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
        (fun _ ↦ P.eta j p.1.space) (fun _ ↦ 0)) =
      ∑' j, @ite _ (j ∈ P.bdryIdx) (Classical.dec _) (P.eta j p.1.space) 0 := by
    rw [tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun j hjS ↦ by simp [hS j hjS]
    · intro j hjS
      by_cases hj : j ∈ P.bdryIdx
      · simp [hj, hzero_eta j hj hjS]
      · simp [hj]
  rw [h0, hsum, heta_eq, ← add_mul,
    P.sum_eta_eq_one p.1.space ((mem_closure_parabolicCylinder_iff hτ).mp p.2).1, one_mul]

end UnboundedCutoffExtension

/-! ### Section 2: Unbounded Right Regularizer and Operator Error Bounds -/

section UnboundedRegularizer

variable {n : ℕ}

private local instance instNormedGradUR2 (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance

private local instance instNormedSpaceGradUR2 (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance

private local instance instNormedHessUR2 (m : ℕ) :
    NormedAddCommGroup
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
  inferInstance

private local instance instNormedSpaceHessUR2 (m : ℕ) :
    NormedSpace ℝ
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
  inferInstance

private lemma mulC2_eq_compU {α : ℝ≥0} (hα : α ≤ 1) {τ : ℝ} (hτ : 0 < τ)
    (χ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ) :
    mulC2 hα hτ χ u = (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα χ u :=
  ParabolicC2HolderSpace.ext fun p ↦ by
    rw [mulC2_apply, ContinuousLinearMap.compParabolicC2Holder₂_apply,
      ContinuousLinearMap.mul_apply']

private def interiorCutoffC2U {α : ℝ≥0}
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  liftSpatialC2 hτ P.zeta0 P.zeta0Const P.zeta0Const_nonneg P.contDiff_zeta0
    (fun x ↦ abs_le.mpr ⟨by linarith [P.zeta0_nonneg x], P.zeta0_le_one x⟩)
    P.norm_fderiv_zeta0 P.norm_fderiv2_zeta0 P.hold_fderiv2_zeta0

private def boundaryCutoffC2U {α : ℝ≥0}
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {j : Fin n → ℤ} (hj : j ∈ P.bdryIdx) {τ : ℝ} (hτ : 0 < τ) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  liftSpatialC2 hτ (P.zeta j hj) P.zetaConst P.zetaConst_nonneg (P.contDiff_zeta j hj)
    (fun x ↦ abs_le.mpr ⟨by linarith [P.zeta_nonneg j hj x], P.zeta_le_one j hj x⟩)
    (P.norm_fderiv_zeta j hj) (P.norm_fderiv2_zeta j hj) (P.hold_fderiv2_zeta j hj)

private def regInteriorPotU {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  heatDuhamelPotentialL hα₀ hα₁ hτ (extInterior0U hα₀ hα₁ P hτ f)

private def regBdryPotU (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) (hτ : (0 : ℝ) < τ) (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  heatDuhamelPotentialL hα₀ hα₁ hτ (extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f)

private def regBdryPullbackU (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r) {j : Fin n → ℤ}
    (hj : j ∈ P.bdryIdx) (hτ : (0 : ℝ) < τ) (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  pullbackParabolicC2 hα₀ hα₁ hK₂i hKδi (P.chart j hj) hτ
    (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f)

private lemma regBdryTerm_supp (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) (f : CylHolder α D.interiorSet (τ : ℝ))
    (j : Fin n → ℤ) (hj : j ∈ P.bdryIdx)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
    (hp : p.1.space ∉ tsupport (P.zeta j hj)) :
    mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
      (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f) p = 0 := by
  rw [mulC2_apply, boundaryCutoffC2U, liftSpatialC2_apply]
  have h0 : P.zeta j hj p.1.space = 0 := by
    by_contra hne; exact hp (subset_tsupport _ hne)
  rw [h0, zero_mul]

private lemma norm_regBdryTerm_le (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {C_D : ℝ} (hCD_nn : 0 ≤ C_D)
    (hCD : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖heatDuhamelPotentialL hα₀ hα₁ hτ g‖ ≤ C_D * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ)) (j : Fin n → ℤ) (hj : j ∈ P.bdryIdx) :
    ‖mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
        (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)‖ ≤
      1200 * (1 + 3 * P.zetaConst) *
        (5 + 2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv)) *
        C_D * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ‖f‖ := by
  have hζj : ‖boundaryCutoffC2U P hj hτ‖ ≤ 1 + 3 * P.zetaConst := by
    rw [boundaryCutoffC2U]; exact norm_liftSpatialC2_le ..
  have hvj : ‖regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f‖ ≤
      C_D * ((3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ‖f‖) := by
    have heq : ‖regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f‖ =
        ‖heatDuhamelPotentialL hα₀ hα₁ hτ (extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f)‖ := by
      rw [ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq]; rfl
    rw [heq]
    exact (hCD _).trans (mul_le_mul_of_nonneg_left
      (norm_extBoundaryEvenU_le hn hα₀ hα₁ hr h4r P hj hτ f) hCD_nn)
  have hwj : ‖regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f‖ ≤
      (5 + 2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv)) *
        (C_D * ((3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ‖f‖)) := by
    rw [regBdryPullbackU]
    exact (norm_pullbackParabolicC2_apply_le ..).trans
      (mul_le_mul_of_nonneg_left hvj (by positivity))
  have hnnj : 0 ≤ 1 + 3 * P.zetaConst := by linarith [P.zetaConst_nonneg]
  calc _ ≤ 1200 * ‖boundaryCutoffC2U P hj hτ‖ *
        ‖regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f‖ := norm_mulC2_le ..
    _ ≤ 1200 * (1 + 3 * P.zetaConst) *
        ((5 + 2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv)) *
          (C_D * ((3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ‖f‖))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hζj (by norm_num)) hwj
          (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma regBdryTerm_bound_nonneg {α : ℝ≥0}
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ≥0} {C_D : ℝ} (hCD_nn : 0 ≤ C_D) (f : CylHolder α D.interiorSet (τ : ℝ)) :
    0 ≤ 1200 * (1 + 3 * P.zetaConst) *
      (5 + 2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv)) *
      C_D * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ‖f‖ := by
  have := P.zetaConst_nonneg
  have := P.etaHolderConst_nonneg
  positivity

private def unboundedBdrySum (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {C_D : ℝ} (hCD_nn : 0 ≤ C_D)
    (hCD : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖heatDuhamelPotentialL hα₀ hα₁ hτ g‖ ≤ C_D * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  tsumSupportedParabolicC2 hr P hτ
    (fun _ hj ↦ mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
      (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f))
    (regBdryTerm_supp hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f)
    (regBdryTerm_bound_nonneg hK₂i hKδi hr P hCD_nn f)
    (norm_regBdryTerm_le hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f)

/-- Unbounded-domain parabolic Neumann right regularizer. -/
def unboundedRegularizer (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {C_D : ℝ} (hCD_nn : 0 ≤ C_D)
    (hCD : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖heatDuhamelPotentialL hα₀ hα₁ hτ g‖ ≤ C_D * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  mulC2 hα₁.le hτ (interiorCutoffC2U P hτ) (regInteriorPotU hα₀ hα₁ P hτ f) +
    unboundedBdrySum hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f

theorem unboundedRegularizer_sub (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {C_D : ℝ} (hCD_nn : 0 ≤ C_D)
    (hCD : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖heatDuhamelPotentialL hα₀ hα₁ hτ g‖ ≤ C_D * ‖g‖)
    (f₁ f₂ : CylHolder α D.interiorSet (τ : ℝ)) :
    unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD (f₁ - f₂) =
      unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f₁ -
      unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f₂ := by
  have h0 : regInteriorPotU hα₀ hα₁ P hτ (f₁ - f₂) =
      regInteriorPotU hα₀ hα₁ P hτ f₁ - regInteriorPotU hα₀ hα₁ P hτ f₂ := by
    simp [regInteriorPotU, extInterior0U_sub]
  have hb : ∀ j (hj : j ∈ P.bdryIdx),
      regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ (f₁ - f₂) =
      regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f₁ -
      regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f₂ := fun j hj ↦ by
    simp [regBdryPullbackU, regBdryPotU, extBoundaryEvenU_sub]
  refine ParabolicC2HolderSpace.ext fun p ↦ ?_
  have hsub_b :
      unboundedBdrySum hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD (f₁ - f₂) p =
      unboundedBdrySum hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f₁ p -
      unboundedBdrySum hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f₂ p := by
    simp only [unboundedBdrySum, tsumSupportedParabolicC2_apply]
    obtain ⟨S, hS, _, hScov⟩ := P.overlap_ball p.1.space
    have hsupp : ∀ g j (hj : j ∈ P.bdryIdx), j ∉ S →
        mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
          (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ g) p = 0 := fun g j hj hjS ↦
      regBdryTerm_supp hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ g j hj p fun hts ↦
        hjS (hScov j hj p.1.space (mem_closedBall_self hr.le) hts)
    rw [bdryTsum_eq_sum_of_supp P hS (hsupp (f₁ - f₂)),
      bdryTsum_eq_sum_of_supp P hS (hsupp f₁),
      bdryTsum_eq_sum_of_supp P hS (hsupp f₂), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hjS ↦ ?_
    have hj := hS j hjS
    simp only [hj, ↓reduceDIte, hb j hj, mulC2_sub, map_sub, _root_.sub_apply]
  simp only [unboundedRegularizer, map_sub, map_add, _root_.sub_apply, _root_.add_apply,
    h0, mulC2_sub, hsub_b]
  ring

theorem unboundedRegularizer_zero_init (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {C_D : ℝ} (hCD_nn : 0 ≤ C_D)
    (hCD : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖heatDuhamelPotentialL hα₀ hα₁ hτ g‖ ≤ C_D * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f
      (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := by
  have hv0 : regInteriorPotU hα₀ hα₁ P hτ f (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := by
    simp [regInteriorPotU]
  have hvb : ∀ j (hj : j ∈ P.bdryIdx),
      regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f
        (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0 := fun j hj ↦ by
    rw [regBdryPullbackU, pullbackParabolicC2_apply, slabSpaceMap_slabMk]
    simp [regBdryPotU]
  simp only [unboundedRegularizer, map_add, _root_.add_apply]
  rw [mulC2_apply, hv0, mul_zero, zero_add, unboundedBdrySum, tsumSupportedParabolicC2_apply]
  obtain ⟨S, hS, _, hScov⟩ := P.overlap_ball x
  rw [bdryTsum_eq_sum_of_supp P hS (fun j hj hjS ↦
    regBdryTerm_supp hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f j hj _ fun hts ↦
      hjS (hScov j hj x (mem_closedBall_self hr.le) (by simpa [space_slabMk] using hts)))]
  refine Finset.sum_eq_zero fun j hjS ↦ ?_
  have hj := hS j hjS
  simp [hj, hvb j hj]

theorem unboundedRegularizer_neumann (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} (hopen : IsOpen D.interiorSet)
    (hbdry_eq : D.boundarySet = frontier D.interiorSet)
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {C_D : ℝ} (hCD_nn : 0 ≤ C_D)
    (hCD : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖heatDuhamelPotentialL hα₀ hα₁ hτ g‖ ≤ C_D * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D.boundarySet) (t : Icc (0 : ℝ) (τ : ℝ)) :
    ⟪gradient (fun y ↦ unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f
        (slabMk y t)) x, D.outwardNormal x⟫_ℝ = 0 := by
  set u := unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f
  rw [inner_gradient_eq_fderiv, (u.hasSpatialFDerivAt t x).fderiv]
  change spatialFDerivL (unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f)
    (slabMk x t) (D.outwardNormal x) = 0
  rw [unboundedRegularizer, map_add, _root_.add_apply, _root_.add_apply]
  have h0 : spatialFDerivL
      (mulC2 hα₁.le hτ (interiorCutoffC2U P hτ) (regInteriorPotU hα₀ hα₁ P hτ f))
      (slabMk x t) (D.outwardNormal x) = 0 := by
    rw [mulC2_eq_compU, ContinuousLinearMap.spatialFDerivL_compParabolicC2Holder₂]
    simp only [ContinuousLinearMap.mul_apply', interiorCutoffC2U, liftSpatialC2_apply,
      spatialFDerivL_liftSpatialC2, space_slabMk]
    have hx_not : x ∉ D.interiorSet := by
      rw [hbdry_eq] at hx
      intro hmem
      exact hx.2 (hopen.interior_eq.symm ▸ hmem)
    have hζ0 : P.zeta0 x = 0 := by
      by_contra hne
      exact hx_not (P.tsupport_zeta0_subset (subset_tsupport _ hne))
    have hdζ0 : fderiv ℝ P.zeta0 x (D.outwardNormal x) = 0 := by
      rw [← inner_gradient_eq_fderiv]; exact P.zeta0_neumann x hx
    rw [hζ0, hdζ0]; ring
  have hb : spatialFDerivL
      (unboundedBdrySum hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f)
      (slabMk x t) (D.outwardNormal x) = 0 := by
    rw [unboundedBdrySum, spatialFDerivL_tsumSupportedParabolicC2]
    obtain ⟨S, hS, _, hScov⟩ := P.overlap_ball x
    have hzero : ∀ j (hj : j ∈ P.bdryIdx), j ∉ S →
        spatialFDerivL (mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
          (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)) (slabMk x t) = 0 :=
      fun j hj hjS ↦ by
        have hnot : x ∉ tsupport (P.zeta j hj) :=
          fun hts ↦ hjS (hScov j hj x (mem_closedBall_self hr.le) hts)
        have hev : (fun y ↦ mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
            (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f) (slabMk y t)) =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
          exact regBdryTerm_supp hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f j hj (slabMk y t)
            (by simpa [space_slabMk] using hy)
        rw [← ((mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
          (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)).hasSpatialFDerivAt t x).fderiv,
          hev.fderiv_eq]
        simp
    rw [bdryTsum_eq_sum_of_supp P hS hzero, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j hjS ↦ ?_
    have hj := hS j hjS
    simp only [hj, ↓reduceDIte]
    rw [mulC2_eq_compU, ContinuousLinearMap.spatialFDerivL_compParabolicC2Holder₂]
    simp only [ContinuousLinearMap.mul_apply', boundaryCutoffC2U, liftSpatialC2_apply,
      spatialFDerivL_liftSpatialC2, space_slabMk]
    have hdζ : fderiv ℝ (P.zeta j hj) x (D.outwardNormal x) = 0 := by
      rw [← inner_gradient_eq_fderiv]; exact P.zeta_neumann j hj x hx
    rw [hdζ, zero_mul, add_zero]
    by_cases hζ0 : P.zeta j hj x = 0
    · rw [hζ0, zero_mul]
    · set wj := regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f
      set vj := regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f
      set w := (P.chart j hj).invFun x
      have hts : x ∈ tsupport (P.zeta j hj) := subset_tsupport _ hζ0
      have hnw : ‖w‖ ≤ Real.sqrt 2 * r := P.tsupport_zeta_inv_subset j hj x hts
      have hsqrt2 : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hw_lt : ‖w‖ < ρ₁ := by nlinarith
      have hvw : verticalCoord w = 0 :=
        ((P.chart j hj).mem_boundary_iff w hw_lt).mp (by rwa [(P.chart j hj).right_inv])
      have hcomp_eq : (fun y ↦ wj (slabMk y t)) ∘ (P.chart j hj).toFun = fun z ↦ vj (slabMk z t) :=
        funext fun z ↦ by
          simp only [Function.comp_apply, wj, vj, regBdryPullbackU, pullbackParabolicC2_apply,
            slabSpaceMap_slabMk, (P.chart j hj).left_inv]
      have hvert0 : fderiv ℝ (fun z ↦ vj (slabMk z t)) w (verticalBasisVec hn) = 0 := by
        rw [(vj.hasSpatialFDerivAt t w).fderiv]
        exact spatialFDerivL_heatDuhamelPotentialL_verticalBasisVec_eq_zero hn hα₀ hα₁ hτ
          (extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f)
          (extBoundaryEvenU_verticalReflect hn hα₀ hα₁ hr h4r P hj hτ f) t hvw
      have hneu_w : ⟪gradient (fun y ↦ wj (slabMk y t)) ((P.chart j hj).toFun w),
          D.outwardNormal ((P.chart j hj).toFun w)⟫_ℝ = 0 :=
        ((P.chart j hj).neumann_iff hn w hw_lt hvw (fun y ↦ wj (slabMk y t))
          (wj.hasSpatialFDerivAt t _).differentiableAt).mpr (by rw [hcomp_eq]; exact hvert0)
      rw [(P.chart j hj).right_inv, inner_gradient_eq_fderiv,
        (wj.hasSpatialFDerivAt t x).fderiv] at hneu_w
      rw [hneu_w, mul_zero]
  rw [h0, hb, add_zero]

theorem norm_unboundedRegularizer_le (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {C_D : ℝ} (hCD_nn : 0 ≤ C_D)
    (hCD : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖heatDuhamelPotentialL hα₀ hα₁ hτ g‖ ≤ C_D * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ‖unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f‖ ≤
      (1200 * (1 + 3 * P.zeta0Const) * C_D * (2 + P.eta0HolderConst) +
        (P.overlapPair : ℝ) * (6 + 4 * r⁻¹ ^ (α : ℝ)) *
          (1200 * (1 + 3 * P.zetaConst) *
            (5 + 2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv)) *
            C_D * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)))) * ‖f‖ := by
  have hζ0 : ‖interiorCutoffC2U P hτ‖ ≤ 1 + 3 * P.zeta0Const := by
    rw [interiorCutoffC2U]; exact norm_liftSpatialC2_le ..
  have hv0 : ‖regInteriorPotU hα₀ hα₁ P hτ f‖ ≤ C_D * ((2 + P.eta0HolderConst) * ‖f‖) := by
    have heq : ‖regInteriorPotU hα₀ hα₁ P hτ f‖ =
        ‖heatDuhamelPotentialL hα₀ hα₁ hτ (extInterior0U hα₀ hα₁ P hτ f)‖ := by
      rw [ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq]; rfl
    rw [heq]
    exact (hCD _).trans (mul_le_mul_of_nonneg_left (norm_extInterior0U_le hα₀ hα₁ P hτ f) hCD_nn)
  have hterm0 :
      ‖mulC2 hα₁.le hτ (interiorCutoffC2U P hτ) (regInteriorPotU hα₀ hα₁ P hτ f)‖ ≤
        1200 * (1 + 3 * P.zeta0Const) * C_D * (2 + P.eta0HolderConst) * ‖f‖ := by
    have h1 := norm_mulC2_le hα₁.le hτ (interiorCutoffC2U P hτ) (regInteriorPotU hα₀ hα₁ P hτ f)
    have hnn0 : 0 ≤ 1 + 3 * P.zeta0Const := by linarith [P.zeta0Const_nonneg]
    calc _ ≤ 1200 * (1 + 3 * P.zeta0Const) * (C_D * ((2 + P.eta0HolderConst) * ‖f‖)) :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hζ0 (by norm_num)) hv0
            (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have htermb : ‖unboundedBdrySum hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f‖ ≤
      (P.overlapPair : ℝ) * (6 + 4 * r⁻¹ ^ (α : ℝ)) *
        (1200 * (1 + 3 * P.zetaConst) *
          (5 + 2 * (6 + K₂_inv) ^ 2 + 48 * (K₂_inv + K_δ_inv)) *
          C_D * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ‖f‖) := by
    have h1 := norm_tsumSupportedParabolicC2_le hr P hτ
      (fun _ hj ↦ mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
        (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f))
      (regBdryTerm_supp hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f)
      (regBdryTerm_bound_nonneg hK₂i hKδi hr P hCD_nn f)
      (norm_regBdryTerm_le hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f)
    rw [unboundedBdrySum, ParabolicC2HolderSpace.norm_eq]
    rw [ParabolicC2HolderSpace.norm_eq] at h1
    exact h1
  have hreg_eq : ‖unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f‖ ≤
      ‖mulC2 hα₁.le hτ (interiorCutoffC2U P hτ) (regInteriorPotU hα₀ hα₁ P hτ f)‖ +
      ‖unboundedBdrySum hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f‖ := by
    rw [unboundedRegularizer, ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq,
      ParabolicC2HolderSpace.norm_eq, map_add, map_add, map_add, map_add]
    generalize mulC2 hα₁.le hτ (interiorCutoffC2U P hτ) (regInteriorPotU hα₀ hα₁ P hτ f) = u0
    generalize unboundedBdrySum hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f = ub
    linarith [norm_add_le (valueL u0) (valueL ub),
      norm_add_le (spatialFDerivL u0) (spatialFDerivL ub),
      norm_add_le (spatialSecondFDerivL u0) (spatialSecondFDerivL ub),
      norm_add_le (timeDerivL u0) (timeDerivL ub)]
  exact (hreg_eq.trans (add_le_add hterm0 htermb)).trans_eq (by ring)

private lemma heatOpL_eq {α : ℝ≥0} (hα : α ≤ 1) {τ : ℝ} {hτ : 0 < τ} :
    heatOpL (n := n) hα (hτ := hτ) =
      parabolicOperatorL hα (HolderSpace.const (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)))
        0 0 := by
  ext u p
  simp [heatOpL_apply, parabolicOperatorL_apply]

private lemma derivs_mulC2_zero_of_notMem_tsupport {α : ℝ≥0} (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {j : Fin n → ℤ} (hj : j ∈ P.bdryIdx) {τ : ℝ} (hτ : 0 < τ)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
    (hp : p.1.space ∉ tsupport (P.zeta j hj)) :
    timeDerivL (mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ) w) p = 0 ∧
      spatialSecondFDerivL (mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ) w) p = 0 := by
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  rw [space_slabMk] at hp
  have hopen_c : IsOpen (tsupport (P.zeta j hj))ᶜ := (isClosed_tsupport _).isOpen_compl
  have hzero_on : ∀ q : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
      q.1.space ∉ tsupport (P.zeta j hj) →
      mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ) w q = 0 := fun q hq ↦ by
    rw [mulC2_apply, boundaryCutoffC2U, liftSpatialC2_apply]
    have h0 : P.zeta j hj q.1.space = 0 := by by_contra hne; exact hq (subset_tsupport _ hne)
    rw [h0, zero_mul]
  refine ⟨?_, ?_⟩
  · have hconst : timeExtension hτ.le
        (valueL (mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ) w)) x = fun _ ↦ 0 := by
      funext s; rw [timeExtension_def]; exact hzero_on _ (by simpa [space_slabMk] using hp)
    have h1 := (mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ) w).hasTimeDerivWithinAt x t
    rw [hconst] at h1
    have h2 := hasDerivWithinAt_const (t : ℝ) (Icc 0 τ) (0 : ℝ)
    rw [← h1.derivWithin (uniqueDiffOn_Icc hτ t t.2), h2.derivWithin (uniqueDiffOn_Icc hτ t t.2)]
  · have hfd_ev : ∀ y ∈ (tsupport (P.zeta j hj))ᶜ,
        spatialFDerivL (mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ) w) (slabMk y t) = 0 :=
      fun y hy ↦ by
        have hev : (fun z ↦ mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ) w (slabMk z t))
            =ᶠ[𝓝 y] 0 := by
          filter_upwards [hopen_c.mem_nhds hy] with z hz
          exact hzero_on (slabMk z t) (by simpa [space_slabMk] using hz)
        rw [← ((mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ) w).hasSpatialFDerivAt t y).fderiv,
          hev.fderiv_eq]
        simp
    have hev : (fun y ↦ spatialFDerivL (mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ) w)
        (slabMk y t)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen_c.mem_nhds hp] with y hy; exact hfd_ev y hy
    rw [← ((mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ) w).hasSpatialSecondFDerivAt t x).fderiv,
      hev.fderiv_eq]
    simp

private lemma heatOpL_mulC2_sub_zero_of_notMem_tsupport {α : ℝ≥0} (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {j : Fin n → ℤ} (hj : j ∈ P.bdryIdx) {τ : ℝ} (hτ : 0 < τ)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
    (hp : p.1.space ∉ tsupport (P.zeta j hj)) :
    (heatOpL hα₁.le (mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ) w) -
      (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
        (valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ))
        (heatOpL hα₁.le w)) p = 0 := by
  have ⟨hdt, hfd2⟩ := derivs_mulC2_zero_of_notMem_tsupport hα₁ P hj hτ w p hp
  have hζ0 : P.zeta j hj p.1.space = 0 := by by_contra hne; exact hp (subset_tsupport _ hne)
  rw [HolderSpace.sub_apply, heatOpL_apply, hdt, hfd2, map_zero, sub_self,
    ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply', valueHolderL_apply,
    boundaryCutoffC2U, liftSpatialC2_apply, hζ0, zero_mul, sub_self]

private lemma norm_unboundedRegularizer_lower_le (hn : 0 < n) {α τ : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {C_D ε : ℝ} (hCD_nn : 0 ≤ C_D) (hε : 0 ≤ ε)
    (hCD : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖heatDuhamelPotentialL hα₀ hα₁ hτ g‖ ≤ C_D * ‖g‖)
    (hlow_duh : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖valueHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ +
        ‖spatialFDerivHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ ≤ ε * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ‖valueHolderL hα₁.le
        (unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f)‖ +
      ‖spatialFDerivHolderL hα₁.le
        (unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f)‖ ≤
      ((1 + 2 * max 1 P.zeta0Const + 3 * P.zeta0Const) * (2 + P.eta0HolderConst) +
        2 * (P.overlapPair : ℝ) * (2 + 2 * r⁻¹ ^ (α : ℝ)) *
          (1 + 2 * max 1 P.zetaConst + 3 * P.zetaConst) * (2 * (6 + K₂_inv)) *
          (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ))) * ε * ‖f‖ := by
  have hzeta0 := P.zeta0Const_nonneg
  have hzeta := P.zetaConst_nonneg
  have heta0 := P.eta0HolderConst_nonneg
  have heta := P.etaHolderConst_nonneg
  have hv0_low : ‖valueHolderL hα₁.le (regInteriorPotU hα₀ hα₁ P hτ f)‖ +
      ‖spatialFDerivHolderL hα₁.le (regInteriorPotU hα₀ hα₁ P hτ f)‖ ≤
      ε * ((2 + P.eta0HolderConst) * ‖f‖) :=
    (hlow_duh _).trans (mul_le_mul_of_nonneg_left (norm_extInterior0U_le hα₀ hα₁ P hτ f) hε)
  have hχ0_v : ‖valueHolderL hα₁.le (interiorCutoffC2U P hτ)‖ ≤ 1 + 2 * max 1 P.zeta0Const :=
    norm_valueHolderL_liftSpatialC2_le hα₀ hα₁ hτ ..
  have hχ0_g : ‖spatialFDerivHolderL hα₁.le (interiorCutoffC2U P hτ)‖ ≤ 3 * P.zeta0Const :=
    norm_spatialFDerivHolderL_liftSpatialC2_le hα₀ hα₁ hτ ..
  have h0_low : ‖valueHolderL hα₁.le
        (mulC2 hα₁.le hτ (interiorCutoffC2U P hτ) (regInteriorPotU hα₀ hα₁ P hτ f))‖ +
      ‖spatialFDerivHolderL hα₁.le
        (mulC2 hα₁.le hτ (interiorCutoffC2U P hτ) (regInteriorPotU hα₀ hα₁ P hτ f))‖ ≤
      (1 + 2 * max 1 P.zeta0Const + 3 * P.zeta0Const) * (2 + P.eta0HolderConst) * ε * ‖f‖ :=
    (norm_mulC2_lower_le ..).trans ((mul_le_mul (add_le_add hχ0_v hχ0_g) hv0_low
      (by positivity) (by positivity)).trans_eq (by ring))
  have hbj_low : ∀ j (hj : j ∈ P.bdryIdx),
      ‖valueHolderL hα₁.le (mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
        (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f))‖ +
      ‖spatialFDerivHolderL hα₁.le (mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
        (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f))‖ ≤
      (1 + 2 * max 1 P.zetaConst + 3 * P.zetaConst) * (2 * (6 + K₂_inv)) *
        (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ε * ‖f‖ := fun j hj ↦ by
    have hχj_v : ‖valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ)‖ ≤ 1 + 2 * max 1 P.zetaConst :=
      norm_valueHolderL_liftSpatialC2_le hα₀ hα₁ hτ ..
    have hχj_g : ‖spatialFDerivHolderL hα₁.le (boundaryCutoffC2U P hj hτ)‖ ≤ 3 * P.zetaConst :=
      norm_spatialFDerivHolderL_liftSpatialC2_le hα₀ hα₁ hτ ..
    have hwj_low : ‖valueHolderL hα₁.le (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)‖ +
        ‖spatialFDerivHolderL hα₁.le (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)‖ ≤
        2 * (6 + K₂_inv) * (ε * ((3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ‖f‖)) :=
      (norm_valueHolderL_add_spatialFDerivHolderL_pullbackParabolicC2_le ..).trans
        (mul_le_mul_of_nonneg_left
          ((hlow_duh _).trans (mul_le_mul_of_nonneg_left
            (norm_extBoundaryEvenU_le hn hα₀ hα₁ hr h4r P hj hτ f) hε)) (by positivity))
    exact (norm_mulC2_lower_le ..).trans ((mul_le_mul (add_le_add hχj_v hχj_g) hwj_low
      (by positivity) (by positivity)).trans_eq (by ring))
  have hb_sum_low := norm_valueHolderL_add_spatialFDerivHolderL_tsumSupportedParabolicC2_le
    hα₁.le hr P hτ
    (fun _ hj ↦ mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
      (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f))
    (regBdryTerm_supp hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f)
    (regBdryTerm_bound_nonneg hK₂i hKδi hr P hCD_nn f) (by positivity)
    (norm_regBdryTerm_le hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f) hbj_low
  rw [unboundedRegularizer, map_add, map_add]
  dsimp only [unboundedBdrySum]
  have hv_add := norm_add_le
    (valueHolderL hα₁.le
      (mulC2 hα₁.le hτ (interiorCutoffC2U P hτ) (regInteriorPotU hα₀ hα₁ P hτ f)))
    (valueHolderL hα₁.le (tsumSupportedParabolicC2 hr P hτ
      (fun _ hj ↦ mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
        (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f))
      (regBdryTerm_supp hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f)
      (regBdryTerm_bound_nonneg hK₂i hKδi hr P hCD_nn f)
      (norm_regBdryTerm_le hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f)))
  have hg_add := norm_add_le
    (spatialFDerivHolderL hα₁.le
      (mulC2 hα₁.le hτ (interiorCutoffC2U P hτ) (regInteriorPotU hα₀ hα₁ P hτ f)))
    (spatialFDerivHolderL hα₁.le (tsumSupportedParabolicC2 hr P hτ
      (fun _ hj ↦ mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
        (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f))
      (regBdryTerm_supp hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f)
      (regBdryTerm_bound_nonneg hK₂i hKδi hr P hCD_nn f)
      (norm_regBdryTerm_le hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f)))
  calc _ ≤ (‖valueHolderL hα₁.le
          (mulC2 hα₁.le hτ (interiorCutoffC2U P hτ) (regInteriorPotU hα₀ hα₁ P hτ f))‖ +
        ‖spatialFDerivHolderL hα₁.le
          (mulC2 hα₁.le hτ (interiorCutoffC2U P hτ) (regInteriorPotU hα₀ hα₁ P hτ f))‖) +
      (‖valueHolderL hα₁.le (tsumSupportedParabolicC2 hr P hτ
          (fun _ hj ↦ mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
            (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f))
          (regBdryTerm_supp hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f)
          (regBdryTerm_bound_nonneg hK₂i hKδi hr P hCD_nn f)
          (norm_regBdryTerm_le hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f))‖ +
        ‖spatialFDerivHolderL hα₁.le (tsumSupportedParabolicC2 hr P hτ
          (fun _ hj ↦ mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
            (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f))
          (regBdryTerm_supp hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ f)
          (regBdryTerm_bound_nonneg hK₂i hKδi hr P hCD_nn f)
          (norm_regBdryTerm_le hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f))‖) := by linarith
    _ ≤ _ := (add_le_add h0_low hb_sum_low).trans_eq (by ring)

private lemma exists_SPrin_unbounded (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hr : 0 < r) (hr1 : r ≤ 1) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {C_D : ℝ} (hCD_nn : 0 ≤ C_D)
    (hCD : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖heatDuhamelPotentialL hα₀ hα₁ hτ g‖ ≤ C_D * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ∃ SPrin : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ p, SPrin p = bdryTsum P fun j hj ↦
        P.zeta j hj p.1.space *
          pullbackPrincipalErr hα₀ hα₁ hK₂i (P.chart j hj) hτ
            (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f) p) ∧
      ‖SPrin‖ ≤
        ((P.overlapPair : ℝ) * (6 * (n : ℝ) * K₂_inv * (7 + K₂_inv)) * C_D *
            (3 + 2 * P.etaHolderConst)) * r ^ (1 - (α : ℝ)) * ‖f‖ +
        ((P.overlapPair : ℝ) *
            (3 * (n : ℝ) * (3 * K₂_inv * r * (1 + 2 * max 1 P.zetaConst) + (K₂_inv + 4)) +
              (1 + 2 * r⁻¹ ^ (α : ℝ)) * (9 * (n : ℝ))) *
            C_D * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ))) *
          (τ : ℝ) ^ ((α : ℝ) / 2) * ‖f‖ := by
  have hzeta := P.zetaConst_nonneg
  have heta := P.etaHolderConst_nonneg
  set M_ext := 3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)
  have hM_ext : 0 ≤ M_ext := by positivity
  let gPrin : (j : Fin n → ℤ) → j ∈ P.bdryIdx →
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun j hj ↦
    (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
      (valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ))
      (pullbackPrincipalErr hα₀ hα₁ hK₂i (P.chart j hj) hτ
        (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f))
  have hgPrin_supp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → gPrin j hj p = 0 :=
    fun j hj p hp ↦ by
      dsimp only [gPrin]
      simp only [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
        valueHolderL_apply, boundaryCutoffC2U, liftSpatialC2_apply]
      have h0 : P.zeta j hj p.1.space = 0 := by by_contra hne; exact hp (subset_tsupport _ hne)
      rw [h0, zero_mul]
  set C_p1 := 6 * (n : ℝ) * K₂_inv * (7 + K₂_inv)
  set C_p2 := 3 * (n : ℝ) * (3 * K₂_inv * r * (1 + 2 * max 1 P.zetaConst) + (K₂_inv + 4))
  set M_pH := C_p1 * r * (C_D * M_ext * ‖f‖) +
    C_p2 * ((τ : ℝ) ^ ((α : ℝ) / 2) * (C_D * M_ext * ‖f‖))
  set M_psup := 9 * (n : ℝ) * ((τ : ℝ) ^ ((α : ℝ) / 2) * (C_D * M_ext * ‖f‖))
  have hvj_bd : ∀ j (hj : j ∈ P.bdryIdx),
      ‖regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f‖ ≤ C_D * M_ext * ‖f‖ := fun j hj ↦ by
    have heq : ‖regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f‖ =
        ‖heatDuhamelPotentialL hα₀ hα₁ hτ (extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f)‖ := by
      rw [ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq]; rfl
    rw [heq]
    simpa only [M_ext, mul_assoc] using (hCD _).trans
      (mul_le_mul_of_nonneg_left (norm_extBoundaryEvenU_le hn hα₀ hα₁ hr h4r P hj hτ f) hCD_nn)
  have hD2_bd : ∀ j (hj : j ∈ P.bdryIdx),
      ‖(spatialSecondFDerivL
        (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f)).toBoundedContinuousFunction‖ ≤
        (τ : ℝ) ^ ((α : ℝ) / 2) * (C_D * M_ext * ‖f‖) := fun j hj ↦ by
    have hvj' : ‖heatDuhamelPotentialL hα₀ hα₁ hτ
        (extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f)‖ ≤ C_D * M_ext * ‖f‖ := by
      have heq : ‖heatDuhamelPotentialL hα₀ hα₁ hτ
          (extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f)‖ =
          ‖regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f‖ := by
        rw [ParabolicC2HolderSpace.norm_eq, ParabolicC2HolderSpace.norm_eq]; rfl
      rw [heq]; exact hvj_bd j hj
    exact (norm_spatialSecondFDerivL_bcf_heatDuhamelPotentialL_le hα₀ hα₁ hτ
      (extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f)).trans
      (mul_le_mul_of_nonneg_left hvj' (Real.rpow_nonneg hτ.le _))
  have hgPrin_norm : ∀ j hj, ‖gPrin j hj‖ ≤ M_pH := fun j hj ↦ by
    dsimp only [gPrin]
    have hζ_le : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
        ‖valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ) p‖ ≤ 1 := fun p ↦ by
      rw [valueHolderL_apply, boundaryCutoffC2U, liftSpatialC2_apply, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [P.zeta_nonneg j hj p.1.space], P.zeta_le_one j hj p.1.space⟩
    have hζ_supp : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
        3 * r < ‖p.1.space - P.center j hj‖ →
        valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ) p = 0 := fun p hgt ↦ by
      rw [valueHolderL_apply, boundaryCutoffC2U, liftSpatialC2_apply]
      by_contra hne
      linarith [P.tsupport_zeta_dist_center j hj p.1.space (subset_tsupport _ hne)]
    have hmain := norm_mul_pullbackPrincipalErr_le hα₀ hα₁ hK₂i hr (P.chart j hj) hτ
      (valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ)) hζ_le hζ_supp
      (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f)
    have hnn_ζ : (nnHolderNorm α (valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ) : _ → _) : ℝ) ≤
        1 + 2 * max 1 P.zetaConst := by
      have h1 : (nnHolderNorm α (valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ) : _ → _) : ℝ) ≤
          ‖valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ)‖ := by
        simpa only [HolderSpace.coe_toBoundedContinuousFunction] using
          (valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ)).nnHolderNorm_le
      exact h1.trans (norm_valueHolderL_liftSpatialC2_le hα₀ hα₁ hτ ..)
    refine hmain.trans (add_le_add (mul_le_mul_of_nonneg_left (hvj_bd j hj) (by positivity)) ?_)
    have hcoef : 3 * (n : ℝ) * (3 * K₂_inv * r *
        (nnHolderNorm α (valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ) : _ → _) : ℝ) +
        (K₂_inv + 4)) ≤ C_p2 := by dsimp only [C_p2]; gcongr
    exact mul_le_mul hcoef (hD2_bd j hj) (norm_nonneg _) (by positivity)
  have hgPrin_bcf : ∀ j hj, ‖(gPrin j hj).toBoundedContinuousFunction‖ ≤ M_psup := fun j hj ↦ by
    dsimp only [gPrin]
    have hζ_le : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ,
        ‖valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ) p‖ ≤ 1 := fun p ↦ by
      rw [valueHolderL_apply, boundaryCutoffC2U, liftSpatialC2_apply, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [P.zeta_nonneg j hj p.1.space], P.zeta_le_one j hj p.1.space⟩
    exact (norm_bcf_mul_pullbackPrincipalErr_le hα₀ hα₁ hK₂i (P.chart j hj) hτ _ hζ_le _).trans
      (mul_le_mul_of_nonneg_left (hD2_bd j hj) (by positivity))
  refine ⟨tsumSupportedHolder hr P gPrin hgPrin_supp (by positivity) (by positivity)
    hgPrin_norm hgPrin_bcf, fun p ↦ ?_, ?_⟩
  · rw [tsumSupportedHolder_apply]
    simp [gPrin, ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
      valueHolderL_apply, boundaryCutoffC2U, liftSpatialC2_apply]
  · have h1 := norm_tsumSupportedHolder_le hr P gPrin hgPrin_supp (by positivity) (by positivity)
      hgPrin_norm hgPrin_bcf
    have hr_dec : r * M_ext ≤ (3 + 2 * P.etaHolderConst) * r ^ (1 - (α : ℝ)) := by
      have hr_le : r ≤ r ^ (1 - (α : ℝ)) := by
        have h1' : (1 - (α : ℝ)) ≤ 1 := by linarith [show (0 : ℝ) < (α : ℝ) from hα₀]
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr1 h1'
      have hrr : r * r⁻¹ ^ (α : ℝ) = r ^ (1 - (α : ℝ)) := by
        rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_one_add' hr.le
          (by linarith [show (α : ℝ) < 1 from hα₁])]
        ring_nf
      calc r * M_ext = 3 * r + 2 * P.etaHolderConst * (r * r⁻¹ ^ (α : ℝ)) := by
            dsimp only [M_ext]; ring
        _ = 3 * r + 2 * P.etaHolderConst * r ^ (1 - (α : ℝ)) := by rw [hrr]
        _ ≤ 3 * r ^ (1 - (α : ℝ)) + 2 * P.etaHolderConst * r ^ (1 - (α : ℝ)) := by gcongr
        _ = (3 + 2 * P.etaHolderConst) * r ^ (1 - (α : ℝ)) := by ring
    have hlead : (P.overlapPair : ℝ) * (C_p1 * r * (C_D * M_ext * ‖f‖)) ≤
        ((P.overlapPair : ℝ) * C_p1 * C_D * (3 + 2 * P.etaHolderConst)) *
          r ^ (1 - (α : ℝ)) * ‖f‖ := by
      have hrw : (P.overlapPair : ℝ) * (C_p1 * r * (C_D * M_ext * ‖f‖)) =
          ((P.overlapPair : ℝ) * C_p1 * C_D * ‖f‖) * (r * M_ext) := by ring
      rw [hrw]
      exact (mul_le_mul_of_nonneg_left hr_dec (by positivity)).trans_eq (by ring)
    calc _ ≤ (P.overlapPair : ℝ) * M_pH +
          (P.overlapPair : ℝ) * (1 + 2 * r⁻¹ ^ (α : ℝ)) * M_psup := h1
      _ = (P.overlapPair : ℝ) * (C_p1 * r * (C_D * M_ext * ‖f‖)) +
          ((P.overlapPair : ℝ) * (C_p2 + (1 + 2 * r⁻¹ ^ (α : ℝ)) * (9 * (n : ℝ))) *
            C_D * M_ext) * (τ : ℝ) ^ ((α : ℝ) / 2) * ‖f‖ := by dsimp only [M_pH, M_psup]; ring
      _ ≤ _ := (add_le_add hlead le_rfl).trans_eq (by dsimp only [C_p1, C_p2, M_ext])

private lemma exists_SLow_unbounded (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {ε : ℝ} (hε : 0 ≤ ε)
    (hlow_duh : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖valueHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ +
        ‖spatialFDerivHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ ≤ ε * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ∃ SLow : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ p, SLow p = bdryTsum P fun j hj ↦
        P.zeta j hj p.1.space *
          pullbackLowerErr hα₁ hKδi (P.chart j hj) hτ
            (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f) p) ∧
      ‖SLow‖ ≤
        (P.overlapPair : ℝ) * (2 + 2 * r⁻¹ ^ (α : ℝ)) * (1 + 2 * max 1 P.zetaConst) *
          (2 * (n : ℝ) * (K₂_inv + K_δ_inv)) *
          (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ε * ‖f‖ := by
  have hzeta := P.zetaConst_nonneg
  have heta := P.etaHolderConst_nonneg
  set M_ext := 3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)
  have hM_ext : 0 ≤ M_ext := by positivity
  let gLow : (j : Fin n → ℤ) → j ∈ P.bdryIdx →
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun j hj ↦
    (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
      (valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ))
      (pullbackLowerErr hα₁ hKδi (P.chart j hj) hτ
        (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f))
  have hgLow_supp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → gLow j hj p = 0 :=
    fun j hj p hp ↦ by
      dsimp only [gLow]
      simp only [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
        valueHolderL_apply, boundaryCutoffC2U, liftSpatialC2_apply]
      have h0 : P.zeta j hj p.1.space = 0 := by by_contra hne; exact hp (subset_tsupport _ hne)
      rw [h0, zero_mul]
  set M_low := (1 + 2 * max 1 P.zetaConst) * (2 * (n : ℝ) * (K₂_inv + K_δ_inv)) * M_ext * ε * ‖f‖
  have hgLow_norm : ∀ j hj, ‖gLow j hj‖ ≤ M_low := fun j hj ↦ by
    dsimp only [gLow]
    have hχj_v : ‖valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ)‖ ≤ 1 + 2 * max 1 P.zetaConst :=
      norm_valueHolderL_liftSpatialC2_le hα₀ hα₁ hτ ..
    have h1' : ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂
        (valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ))
        (pullbackLowerErr hα₁ hKδi (P.chart j hj) hτ
          (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f))‖ ≤
        ‖valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ)‖ *
          ‖pullbackLowerErr hα₁ hKδi (P.chart j hj) hτ
            (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f)‖ :=
      ((ContinuousLinearMap.mul ℝ ℝ).norm_compHolder₂_apply_le _ _).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_mul_le ℝ ℝ))
          (norm_nonneg _))
    have h2 := norm_pullbackLowerErr_le hα₁ hK₂i hKδi (P.chart j hj) hτ
      (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f)
    have hvj_low :
        ‖valueHolderL hα₁.le (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f)‖ +
          ‖spatialFDerivHolderL hα₁.le (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f)‖ ≤
          ε * (M_ext * ‖f‖) :=
      (hlow_duh _).trans (mul_le_mul_of_nonneg_left
        (norm_extBoundaryEvenU_le hn hα₀ hα₁ hr h4r P hj hτ f) hε)
    have h3 : ‖spatialFDerivHolderL hα₁.le (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f)‖ ≤
        ε * (M_ext * ‖f‖) := by
      linarith [norm_nonneg (valueHolderL hα₁.le (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f))]
    calc _ ≤ (1 + 2 * max 1 P.zetaConst) *
          ((2 * (n : ℝ) * (K₂_inv + K_δ_inv)) * (ε * (M_ext * ‖f‖))) :=
          h1'.trans (mul_le_mul hχj_v
            (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
            (norm_nonneg _) (by positivity))
      _ = M_low := by dsimp only [M_low]; ring
  refine ⟨tsumSupportedHolder hr P gLow hgLow_supp (by positivity) (by positivity) hgLow_norm
    (fun j hj ↦ (HolderSpace.norm_toBoundedContinuousFunction_le _).trans (hgLow_norm j hj)),
    fun p ↦ ?_, ?_⟩
  · rw [tsumSupportedHolder_apply]
    simp [gLow, ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
      valueHolderL_apply, boundaryCutoffC2U, liftSpatialC2_apply]
  · exact (norm_tsumSupportedHolder_le hr P gLow hgLow_supp (by positivity) (by positivity)
      hgLow_norm _).trans_eq (by dsimp only [M_low, M_ext]; ring)

private lemma exists_SComm_unbounded (hn : 0 < n) {α τ : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {ε : ℝ} (hε : 0 ≤ ε)
    (hlow_duh : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖valueHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ +
        ‖spatialFDerivHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ ≤ ε * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ∃ SComm : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      (∀ p, SComm p = bdryTsum P fun j hj ↦
        heatOpL hα₁.le (mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
          (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)) p -
        P.zeta j hj p.1.space *
          heatOpL hα₁.le (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f) p) ∧
      ‖SComm‖ ≤
        (P.overlapPair : ℝ) * (2 + 2 * r⁻¹ ^ (α : ℝ)) *
          (16 * (n : ℝ) * P.zetaConst * (6 + K₂_inv)) *
          (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) * ε * ‖f‖ := by
  have hzeta := P.zetaConst_nonneg
  have heta := P.etaHolderConst_nonneg
  set M_ext := 3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)
  have hM_ext : 0 ≤ M_ext := by positivity
  have hA : ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
      (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))‖ ≤ n :=
    (HolderSpace.norm_const_le _).trans (norm_traceL_le n)
  let gComm : (j : Fin n → ℤ) → j ∈ P.bdryIdx →
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ := fun j hj ↦
    heatOpL hα₁.le (mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
        (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)) -
      (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
        (valueHolderL hα₁.le (boundaryCutoffC2U P hj hτ))
        (heatOpL hα₁.le (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f))
  have hgComm_supp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → gComm j hj p = 0 :=
    fun j hj p hp ↦ heatOpL_mulC2_sub_zero_of_notMem_tsupport hα₁ P hj hτ _ p hp
  set M_comm := 16 * (n : ℝ) * P.zetaConst * (6 + K₂_inv) * M_ext * ε * ‖f‖
  have hgComm_norm : ∀ j hj, ‖gComm j hj‖ ≤ M_comm := fun j hj ↦ by
    dsimp only [gComm]
    rw [heatOpL_eq, mulC2_eq_compU]
    have h1 := norm_parabolicOperatorL_mul_sub_mul_parabolicOperatorL_le hα₁.le
      (HolderSpace.const (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))) 0 0
      (boundaryCutoffC2U P hj hτ) (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
    have hχj_g : ‖spatialFDerivHolderL hα₁.le (boundaryCutoffC2U P hj hτ)‖ ≤ 3 * P.zetaConst :=
      norm_spatialFDerivHolderL_liftSpatialC2_le hα₀ hα₁ hτ ..
    have hχj_h : ‖spatialSecondFDerivL (boundaryCutoffC2U P hj hτ)‖ ≤ 2 * P.zetaConst :=
      norm_spatialSecondFDerivL_liftSpatialC2_le ..
    have ht0 : ‖timeDerivL (boundaryCutoffC2U P hj hτ)‖ = 0 := by
      rw [boundaryCutoffC2U, timeDerivL_liftSpatialC2, norm_zero]
    have hcoef : ‖timeDerivL (boundaryCutoffC2U P hj hτ)‖ +
        ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
          (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))‖ *
          ‖spatialSecondFDerivL (boundaryCutoffC2U P hj hτ)‖ +
        (‖(0 : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
            ((EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ))‖ +
          2 * ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
            (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))‖) *
          ‖spatialFDerivHolderL hα₁.le (boundaryCutoffC2U P hj hτ)‖ ≤
        8 * (n : ℝ) * P.zetaConst := by
      rw [ht0, norm_zero, zero_add, zero_add]
      have h_a := mul_le_mul hA hχj_h (norm_nonneg _) (Nat.cast_nonneg n)
      have h_b := mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2))
        hχj_g (norm_nonneg _) (by positivity)
      linarith
    have hwj_low : ‖valueHolderL hα₁.le (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)‖ +
        ‖spatialFDerivHolderL hα₁.le (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)‖ ≤
        2 * (6 + K₂_inv) * (ε * (M_ext * ‖f‖)) :=
      (norm_valueHolderL_add_spatialFDerivHolderL_pullbackParabolicC2_le ..).trans
        (mul_le_mul_of_nonneg_left
          ((hlow_duh _).trans (mul_le_mul_of_nonneg_left
            (norm_extBoundaryEvenU_le hn hα₀ hα₁ hr h4r P hj hτ f) hε)) (by positivity))
    exact h1.trans ((mul_le_mul hcoef hwj_low (by positivity) (by positivity)).trans_eq
      (by dsimp only [M_comm]; ring))
  refine ⟨tsumSupportedHolder hr P gComm hgComm_supp (by positivity) (by positivity) hgComm_norm
    (fun j hj ↦ (HolderSpace.norm_toBoundedContinuousFunction_le _).trans (hgComm_norm j hj)),
    fun p ↦ ?_, ?_⟩
  · rw [tsumSupportedHolder_apply]
    simp [gComm, HolderSpace.sub_apply, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.mul_apply', valueHolderL_apply, boundaryCutoffC2U, liftSpatialC2_apply]
  · exact (norm_tsumSupportedHolder_le hr P gComm hgComm_supp (by positivity) (by positivity)
      hgComm_norm _).trans_eq (by dsimp only [M_comm, M_ext]; ring)

/-- Unified error norm bound for the unbounded right regularizer `L(R f) - f` in `CylHolder`. -/
theorem norm_parabolicOpCyl_unboundedRegularizer_sub_le (hn : 0 < n) {α τ : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv) (hr : 0 < r) (hr1 : r ≤ 1) (h4r : 4 * r ≤ ρ₁)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    (hτ : (0 : ℝ) < τ) {C_D M_bc ε : ℝ} (hCD_nn : 0 ≤ C_D) (hM_bc : 0 ≤ M_bc) (hε : 0 ≤ ε)
    (b_cyl : HolderSpace α (closure (parabolicCylinder D.interiorSet (τ : ℝ)))
      (EuclideanSpace ℝ (Fin n)))
    (c_cyl : CylHolder α D.interiorSet (τ : ℝ))
    (hb : ‖b_cyl‖ ≤ M_bc) (hc : ‖c_cyl‖ ≤ M_bc)
    (hCD : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖heatDuhamelPotentialL hα₀ hα₁ hτ g‖ ≤ C_D * ‖g‖)
    (hlow_duh : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖valueHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ +
        ‖spatialFDerivHolderL hα₁.le (heatDuhamelPotentialL hα₀ hα₁ hτ g)‖ ≤ ε * ‖g‖)
    (f : CylHolder α D.interiorSet (τ : ℝ)) :
    ‖parabolicOpCyl hα₁.le hτ b_cyl c_cyl
        (unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f) - f‖ ≤
      ((P.overlapPair : ℝ) * (6 * (n : ℝ) * K₂_inv * (7 + K₂_inv)) * C_D *
          (3 + 2 * P.etaHolderConst)) * r ^ (1 - (α : ℝ)) * ‖f‖ +
      ((P.overlapPair : ℝ) *
          (3 * (n : ℝ) * (3 * K₂_inv * r * (1 + 2 * max 1 P.zetaConst) + (K₂_inv + 4)) +
            (1 + 2 * r⁻¹ ^ (α : ℝ)) * (9 * (n : ℝ))) *
          C_D * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ))) *
        (τ : ℝ) ^ ((α : ℝ) / 2) * ‖f‖ +
      ((P.overlapPair : ℝ) * (2 + 2 * r⁻¹ ^ (α : ℝ)) * (1 + 2 * max 1 P.zetaConst) *
          (2 * (n : ℝ) * (K₂_inv + K_δ_inv)) * (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)) +
        (8 * (n : ℝ) * P.zeta0Const * (2 + P.eta0HolderConst) +
          (P.overlapPair : ℝ) * (2 + 2 * r⁻¹ ^ (α : ℝ)) *
            (16 * (n : ℝ) * P.zetaConst * (6 + K₂_inv)) *
            (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ))) +
        M_bc * ((1 + 2 * max 1 P.zeta0Const + 3 * P.zeta0Const) * (2 + P.eta0HolderConst) +
          2 * (P.overlapPair : ℝ) * (2 + 2 * r⁻¹ ^ (α : ℝ)) *
            (1 + 2 * max 1 P.zetaConst + 3 * P.zetaConst) * (2 * (6 + K₂_inv)) *
            (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ)))) * ε * ‖f‖ := by
  have hzeta0 := P.zeta0Const_nonneg
  have heta0 := P.eta0HolderConst_nonneg
  obtain ⟨SPrin, hSPrin_ap, hSPrin_norm⟩ :=
    exists_SPrin_unbounded hn hα₀ hα₁ hK₂i hr hr1 h4r P hτ hCD_nn hCD f
  obtain ⟨SLow, hSLow_ap, hSLow_norm⟩ :=
    exists_SLow_unbounded hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hε hlow_duh f
  obtain ⟨SComm, hSComm_ap, hSComm_norm⟩ :=
    exists_SComm_unbounded hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hε hlow_duh f
  let comm0 := heatOpL hα₁.le
      (mulC2 hα₁.le hτ (interiorCutoffC2U P hτ) (regInteriorPotU hα₀ hα₁ P hτ f)) -
    (ContinuousLinearMap.mul ℝ ℝ).compHolder₂
      (valueHolderL hα₁.le (interiorCutoffC2U P hτ))
      (heatOpL hα₁.le (regInteriorPotU hα₀ hα₁ P hτ f))
  have hcomm0_norm : ‖comm0‖ ≤ 8 * (n : ℝ) * P.zeta0Const * (2 + P.eta0HolderConst) * ε * ‖f‖ := by
    dsimp only [comm0]
    rw [heatOpL_eq, mulC2_eq_compU]
    have h1 := norm_parabolicOperatorL_mul_sub_mul_parabolicOperatorL_le hα₁.le
      (HolderSpace.const (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))) 0 0
      (interiorCutoffC2U P hτ) (regInteriorPotU hα₀ hα₁ P hτ f)
    have hA : ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
        (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))‖ ≤ n :=
      (HolderSpace.norm_const_le _).trans (norm_traceL_le n)
    have hχ0_g : ‖spatialFDerivHolderL hα₁.le (interiorCutoffC2U P hτ)‖ ≤ 3 * P.zeta0Const :=
      norm_spatialFDerivHolderL_liftSpatialC2_le hα₀ hα₁ hτ ..
    have hχ0_h : ‖spatialSecondFDerivL (interiorCutoffC2U P hτ)‖ ≤ 2 * P.zeta0Const :=
      norm_spatialSecondFDerivL_liftSpatialC2_le ..
    have ht0 : ‖timeDerivL (interiorCutoffC2U P hτ)‖ = 0 := by
      rw [interiorCutoffC2U, timeDerivL_liftSpatialC2, norm_zero]
    have hcoef : ‖timeDerivL (interiorCutoffC2U P hτ)‖ +
        ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
          (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))‖ *
          ‖spatialSecondFDerivL (interiorCutoffC2U P hτ)‖ +
        (‖(0 : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
            ((EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ))‖ +
          2 * ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) 0 τ)
            (traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ))‖) *
          ‖spatialFDerivHolderL hα₁.le (interiorCutoffC2U P hτ)‖ ≤
        8 * (n : ℝ) * P.zeta0Const := by
      rw [ht0, norm_zero, zero_add, zero_add]
      have h_a := mul_le_mul hA hχ0_h (norm_nonneg _) (Nat.cast_nonneg n)
      have h_b := mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2))
        hχ0_g (norm_nonneg _) (by positivity)
      linarith
    have hv0_low : ‖valueHolderL hα₁.le (regInteriorPotU hα₀ hα₁ P hτ f)‖ +
        ‖spatialFDerivHolderL hα₁.le (regInteriorPotU hα₀ hα₁ P hτ f)‖ ≤
        ε * ((2 + P.eta0HolderConst) * ‖f‖) :=
      (hlow_duh _).trans (mul_le_mul_of_nonneg_left (norm_extInterior0U_le hα₀ hα₁ P hτ f) hε)
    exact h1.trans ((mul_le_mul hcoef hv0_low (by positivity) (by positivity)).trans_eq (by ring))
  set u := unboundedRegularizer hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f
  let errBC :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).compHolder₂
      (HolderSpace.compLipschitzL (cylToSlab hτ) (isometry_cylToSlab hτ).lipschitzWith
        (spatialFDerivHolderL hα₁.le u)) b_cyl +
    (ContinuousLinearMap.mul ℝ ℝ).compHolder₂ c_cyl
      (restrictToCyl α D.interiorSet hτ (valueHolderL hα₁.le u))
  have hdec : parabolicOpCyl hα₁.le hτ b_cyl c_cyl u - f =
      -restrictToCyl α D.interiorSet hτ SPrin + (-restrictToCyl α D.interiorSet hτ SLow) +
        restrictToCyl α D.interiorSet hτ (comm0 + SComm) + errBC := by
    ext p
    have hpart := partition_ext_sum_eqU hn hα₀ hα₁ hr h4r P hτ f p
    have hv0_eq : heatOpL hα₁.le (regInteriorPotU hα₀ hα₁ P hτ f) (cylToSlab hτ p) =
        extInterior0U hα₀ hα₁ P hτ f (cylToSlab hτ p) := by
      rw [regInteriorPotU, heatOpL_heatDuhamelPotentialL]
    have hw_eq : ∀ j (hj : j ∈ P.bdryIdx),
        heatOpL hα₁.le (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f) (cylToSlab hτ p) =
        extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f
          (slabSpaceMap (P.chart j hj).invFun (cylToSlab hτ p)) -
        pullbackPrincipalErr hα₀ hα₁ hK₂i (P.chart j hj) hτ
          (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f) (cylToSlab hτ p) -
        pullbackLowerErr hα₁ hKδi (P.chart j hj) hτ
          (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f) (cylToSlab hτ p) := fun j hj ↦ by
      rw [heatOpL_apply, regBdryPullbackU, timeDerivL_pullbackParabolicC2,
        laplacian_pullbackParabolicC2_eq]
      have hpot := congrArg (fun g ↦ g (slabSpaceMap (P.chart j hj).invFun (cylToSlab hτ p)))
        (heatOpL_heatDuhamelPotentialL hα₀ hα₁ hτ
          (extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f))
      rw [heatOpL_apply] at hpot
      have hpot' : timeDerivL (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f)
            (slabSpaceMap (P.chart j hj).invFun (cylToSlab hτ p)) -
          traceL (spatialSecondFDerivL (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f)
            (slabSpaceMap (P.chart j hj).invFun (cylToSlab hτ p))) =
          extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f
            (slabSpaceMap (P.chart j hj).invFun (cylToSlab hτ p)) := hpot
      linarith
    obtain ⟨S, hS, _, hScov⟩ := P.overlap_ball p.1.space
    have hnot_supp : ∀ j (hj : j ∈ P.bdryIdx), j ∉ S → p.1.space ∉ tsupport (P.zeta j hj) :=
      fun j hj hjS hts ↦ hjS (hScov j hj p.1.space (mem_closedBall_self hr.le) hts)
    have hnot_cyl : ∀ j (hj : j ∈ P.bdryIdx), j ∉ S →
        (cylToSlab hτ p).1.space ∉ tsupport (P.zeta j hj) :=
      fun j hj hjS ↦ by simpa [coe_cylToSlab] using hnot_supp j hj hjS
    have hzero_z : ∀ j (hj : j ∈ P.bdryIdx), j ∉ S → P.zeta j hj p.1.space = 0 :=
      fun j hj hjS ↦ by by_contra hne; exact hnot_supp j hj hjS (subset_tsupport _ hne)
    have hheat_b : heatOpL hα₁.le
        (unboundedBdrySum hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f) (cylToSlab hτ p) =
        ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
          (fun hj ↦ heatOpL hα₁.le (mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
            (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)) (cylToSlab hτ p))
          (fun _ ↦ 0) := by
      rw [heatOpL_apply, unboundedBdrySum, timeDerivL_tsumSupportedParabolicC2,
        spatialSecondFDerivL_tsumSupportedParabolicC2,
        bdryTsum_eq_sum_of_supp P hS (fun j hj hjS ↦
          (derivs_mulC2_zero_of_notMem_tsupport hα₁ P hj hτ _ _ (hnot_cyl j hj hjS)).1),
        bdryTsum_eq_sum_of_supp P hS (fun j hj hjS ↦
          (derivs_mulC2_zero_of_notMem_tsupport hα₁ P hj hτ _ _ (hnot_cyl j hj hjS)).2),
        map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hjS ↦ ?_
      have hj := hS j hjS
      simp only [hj, ↓reduceDIte, heatOpL_apply]
    have hpart_S := bdryTsum_eq_sum_of_supp P hS (g := fun j hj ↦ P.zeta j hj p.1.space *
      extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f
        (slabSpaceMap (P.chart j hj).invFun (cylToSlab hτ p)))
      (fun j hj hjS ↦ by rw [hzero_z j hj hjS, zero_mul])
    have hP_S : SPrin (cylToSlab hτ p) =
        ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
          (fun hj ↦ P.zeta j hj p.1.space *
            pullbackPrincipalErr hα₀ hα₁ hK₂i (P.chart j hj) hτ
              (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f) (cylToSlab hτ p))
          (fun _ ↦ 0) := by
      rw [hSPrin_ap]
      simpa only [coe_cylToSlab] using bdryTsum_eq_sum_of_supp P hS
        (g := fun j hj ↦ P.zeta j hj (cylToSlab hτ p).1.space *
          pullbackPrincipalErr hα₀ hα₁ hK₂i (P.chart j hj) hτ
            (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f) (cylToSlab hτ p))
        (fun j hj hjS ↦ by rw [coe_cylToSlab, hzero_z j hj hjS, zero_mul])
    have hL_S : SLow (cylToSlab hτ p) =
        ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
          (fun hj ↦ P.zeta j hj p.1.space *
            pullbackLowerErr hα₁ hKδi (P.chart j hj) hτ
              (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f) (cylToSlab hτ p))
          (fun _ ↦ 0) := by
      rw [hSLow_ap]
      simpa only [coe_cylToSlab] using bdryTsum_eq_sum_of_supp P hS
        (g := fun j hj ↦ P.zeta j hj (cylToSlab hτ p).1.space *
          pullbackLowerErr hα₁ hKδi (P.chart j hj) hτ
            (regBdryPotU hn hα₀ hα₁ hr h4r P hj hτ f) (cylToSlab hτ p))
        (fun j hj hjS ↦ by rw [coe_cylToSlab, hzero_z j hj hjS, zero_mul])
    have hC_S : SComm (cylToSlab hτ p) =
        ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
          (fun hj ↦ heatOpL hα₁.le (mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
              (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)) (cylToSlab hτ p) -
            P.zeta j hj p.1.space *
              heatOpL hα₁.le (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
                (cylToSlab hτ p))
          (fun _ ↦ 0) := by
      rw [hSComm_ap]
      simpa only [coe_cylToSlab] using bdryTsum_eq_sum_of_supp P hS
        (g := fun j hj ↦ heatOpL hα₁.le (mulC2 hα₁.le hτ (boundaryCutoffC2U P hj hτ)
            (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)) (cylToSlab hτ p) -
          P.zeta j hj (cylToSlab hτ p).1.space *
            heatOpL hα₁.le (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f)
              (cylToSlab hτ p))
        (fun j hj hjS ↦ by
          have hdz := derivs_mulC2_zero_of_notMem_tsupport hα₁ P hj hτ
            (regBdryPullbackU hn hα₀ hα₁ hK₂i hKδi hr h4r P hj hτ f) (cylToSlab hτ p)
            (hnot_cyl j hj hjS)
          rw [heatOpL_apply, hdz.1, hdz.2, map_zero, sub_self, coe_cylToSlab,
            hzero_z j hj hjS, zero_mul, sub_self])
    have hsum_bdry :
        heatOpL hα₁.le (unboundedBdrySum hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f)
          (cylToSlab hτ p) =
        bdryTsum P (fun j hj ↦ P.zeta j hj p.1.space *
          extBoundaryEvenU hn hα₀ hα₁ hr h4r P hj hτ f
            (slabSpaceMap (P.chart j hj).invFun (cylToSlab hτ p))) -
        SPrin (cylToSlab hτ p) - SLow (cylToSlab hτ p) + SComm (cylToSlab hτ p) := by
      rw [hheat_b, hpart_S, hP_S, hL_S, hC_S, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hjS ↦ ?_
      have hj := hS j hjS
      simp only [hj, ↓reduceDIte, hw_eq j hj]
      ring
    have hpop : parabolicOpCyl hα₁.le hτ b_cyl c_cyl u p =
        heatOpL hα₁.le u (cylToSlab hτ p) + errBC p := by
      have hhlap := heatOpL_apply_laplacian hα₁.le u (cylToSlab hτ p)
      rw [coe_cylToSlab] at hhlap
      rw [parabolicOpCyl_apply, ← hhlap]
      have hgrad : ⟪b_cyl p, gradient (fun y ↦ u (slabMk y (slabTime (cylToSlab hτ p))))
          p.1.space⟫_ℝ = spatialFDerivL u (cylToSlab hτ p) (b_cyl p) := by
        rw [real_inner_comm, inner_gradient_eq_fderiv,
          (u.hasSpatialFDerivAt (slabTime (cylToSlab hτ p)) p.1.space).fderiv]
        have hmk : slabMk p.1.space (slabTime (cylToSlab hτ p)) = cylToSlab hτ p := by
          simpa only [coe_cylToSlab] using slabMk_space_slabTime (cylToSlab hτ p)
        rw [hmk]
      simp only [errBC, HolderSpace.add_apply, ContinuousLinearMap.compHolder₂_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.mul_apply',
        HolderSpace.compLipschitzL_apply, spatialFDerivHolderL_apply, restrictToCyl_apply,
        valueHolderL_apply, hgrad]
      ring
    simp only [HolderSpace.sub_apply, HolderSpace.add_apply, HolderSpace.neg_apply,
      restrictToCyl_apply, hpop]
    have hheat : heatOpL hα₁.le u (cylToSlab hτ p) =
        heatOpL hα₁.le (mulC2 hα₁.le hτ (interiorCutoffC2U P hτ) (regInteriorPotU hα₀ hα₁ P hτ f))
          (cylToSlab hτ p) +
        heatOpL hα₁.le (unboundedBdrySum hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hCD f)
          (cylToSlab hτ p) := by
      dsimp only [u]; rw [unboundedRegularizer, map_add, HolderSpace.add_apply]
    rw [hheat, hsum_bdry]
    simp only [comm0, HolderSpace.sub_apply, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.mul_apply', valueHolderL_apply, interiorCutoffC2U, liftSpatialC2_apply,
      coe_cylToSlab, hv0_eq]
    linarith [hpart]
  have hrest_le : ∀ g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) ℝ,
      ‖restrictToCyl α D.interiorSet hτ g‖ ≤ ‖g‖ := fun g ↦
    ((restrictToCyl α D.interiorSet hτ).le_opNorm g).trans
      (mul_le_of_le_one_left (norm_nonneg g) (norm_restrictToCyl_le α D.interiorSet hτ))
  have hPrin_le := (norm_neg (restrictToCyl α D.interiorSet hτ SPrin)).le.trans
    ((hrest_le SPrin).trans hSPrin_norm)
  have hLow_le := (norm_neg (restrictToCyl α D.interiorSet hτ SLow)).le.trans
    ((hrest_le SLow).trans hSLow_norm)
  have hComm_le := (hrest_le (comm0 + SComm)).trans
    ((norm_add_le _ _).trans (add_le_add hcomm0_norm hSComm_norm))
  have hBC_le : ‖errBC‖ ≤
      M_bc * ((1 + 2 * max 1 P.zeta0Const + 3 * P.zeta0Const) * (2 + P.eta0HolderConst) +
        2 * (P.overlapPair : ℝ) * (2 + 2 * r⁻¹ ^ (α : ℝ)) *
          (1 + 2 * max 1 P.zetaConst + 3 * P.zetaConst) * (2 * (6 + K₂_inv)) *
          (3 + 2 * P.etaHolderConst * r⁻¹ ^ (α : ℝ))) * ε * ‖f‖ := by
    have hreg_low := norm_unboundedRegularizer_lower_le hn hα₀ hα₁ hK₂i hKδi hr h4r P hτ hCD_nn hε
      hCD hlow_duh f
    have hgrad_r : ‖HolderSpace.compLipschitzL (cylToSlab (Ω := D.interiorSet) hτ)
        (isometry_cylToSlab (Ω := D.interiorSet) hτ).lipschitzWith
        (spatialFDerivHolderL hα₁.le u)‖ ≤ ‖spatialFDerivHolderL hα₁.le u‖ :=
      ((HolderSpace.compLipschitzL (cylToSlab (Ω := D.interiorSet) hτ)
        (isometry_cylToSlab (Ω := D.interiorSet) hτ).lipschitzWith).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _)
          (HolderSpace.norm_compLipschitzL_le_one
            (isometry_cylToSlab (Ω := D.interiorSet) hτ).lipschitzWith))
    have hb_term : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).compHolder₂
        (HolderSpace.compLipschitzL (cylToSlab (Ω := D.interiorSet) hτ)
          (isometry_cylToSlab (Ω := D.interiorSet) hτ).lipschitzWith
          (spatialFDerivHolderL hα₁.le u)) b_cyl‖ ≤ M_bc * ‖spatialFDerivHolderL hα₁.le u‖ :=
      (ContinuousLinearMap.norm_id_compHolder₂_apply_le _ _).trans
        ((mul_le_mul hgrad_r hb (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
    have hc_term : ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ c_cyl
        (restrictToCyl α D.interiorSet hτ (valueHolderL hα₁.le u))‖ ≤
        M_bc * ‖valueHolderL hα₁.le u‖ :=
      ((ContinuousLinearMap.mul ℝ ℝ).norm_compHolder₂_apply_le _ _).trans
        (mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _)
          (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)).trans hc) (hrest_le _) (norm_nonneg _) hM_bc)
    dsimp only [errBC]
    have hcomb : M_bc * ‖spatialFDerivHolderL hα₁.le u‖ + M_bc * ‖valueHolderL hα₁.le u‖ =
        M_bc * (‖valueHolderL hα₁.le u‖ + ‖spatialFDerivHolderL hα₁.le u‖) := by ring
    exact (norm_add_le _ _).trans (((add_le_add hb_term hc_term).trans_eq hcomb).trans
      ((mul_le_mul_of_nonneg_left hreg_low hM_bc).trans_eq (by ring)))
  rw [hdec]
  have htri1 := norm_add_le
    (-restrictToCyl α D.interiorSet hτ SPrin + -restrictToCyl α D.interiorSet hτ SLow +
      restrictToCyl α D.interiorSet hτ (comm0 + SComm)) errBC
  have htri2 := norm_add_le
    (-restrictToCyl α D.interiorSet hτ SPrin + -restrictToCyl α D.interiorSet hτ SLow)
    (restrictToCyl α D.interiorSet hτ (comm0 + SComm))
  have htri3 := norm_add_le
    (-restrictToCyl α D.interiorSet hτ SPrin) (-restrictToCyl α D.interiorSet hτ SLow)
  exact (htri1.trans (add_le_add (htri2.trans (add_le_add (htri3.trans
    (add_le_add hPrin_le hLow_le)) hComm_le)) hBC_le)).trans_eq (by ring)

end UnboundedRegularizer

end PaperLib.PDE

end
