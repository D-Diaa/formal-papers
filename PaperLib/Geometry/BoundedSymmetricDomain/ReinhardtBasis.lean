module

public import PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel
public import PaperLib.Geometry.BoundedSymmetricDomain.ReinhardtLaurent
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# $L^2$-Allowable Laurent Monomials and Bergman Orthonormal Bases on Reinhardt Domains

Euclidean-space bridges (`Complex.mem_image_ofLp_iff`, `Complex.isReinhardt_image_ofLp_iff`,
`Complex.restrict_puncturedReinhardt_eq`), $L^2$-allowable Laurent multi-indices
`Complex.l2Allowable` (proving $L^2$-integrability on an open domain prevents vanishing along
coordinates with negative exponents), Bergman monomials `Complex.bergmanMonomial`, pairwise
orthogonality on open Reinhardt domains, completeness and the canonical Hilbert basis
`Complex.reinhardtBergmanBasis` for connected open Reinhardt domains `Ω ⊆ EuclideanSpace ℂ ι`, and
the unconditionally convergent Bergman kernel Laurent expansion
`Complex.bergmanKernel_eq_tsum_laurentMonomial`.

## Main declarations

* `Complex.mem_image_ofLp_iff`, `Complex.isReinhardt_image_ofLp_iff`,
  `Complex.isOpen_image_ofLp_iff`, `Complex.isPreconnected_image_ofLp_iff`,
  `Complex.isConnected_image_ofLp_iff`, `Complex.volume_exists_coord_eq_zero`,
  `Complex.restrict_puncturedReinhardt_eq`: bridges between `EuclideanSpace ℂ ι` and `ι → ℂ`.
* `Complex.differentiableOn_laurentMonomial_lp`,
  `Complex.differentiableOn_laurentMonomial_of_nonneg`, `Complex.l2Allowable`,
  `Complex.forall_ne_zero_of_memLp_laurentMonomial`,
  `Complex.mem_l2Allowable_iff_memLp`, `Complex.mem_l2Allowable_iff_forall_ne_zero`,
  `Complex.bergmanMonomial`, `Complex.representative_bergmanMonomial`,
  `Complex.norm_sq_bergmanMonomial`, `Complex.norm_bergmanMonomial_pos`,
  `Complex.mem_l2Allowable_iff_exists_mem_bergmanSpace`: $L^2$-allowable indices and Bergman
  monomial elements.
* `Complex.inner_bergmanMonomial_eq_zero_of_ne`, `Complex.orthonormal_bergmanMonomial_unit`,
  `Complex.eq_zero_of_forall_inner_bergmanMonomial_eq_zero`, `Complex.reinhardtBergmanBasis`,
  `Complex.hasSum_reinhardtBergmanBasis`, `Complex.hasSum_bergmanKernel_laurentMonomial`,
  `Complex.bergmanKernel_eq_tsum_laurentMonomial`, `Complex.re_bergmanKernel_self_eq_tsum`:
  orthogonality, Hilbert-basis completeness, and Bergman kernel Laurent series.
* `Complex.nonneg_mem_l2Allowable_ball`, `Complex.not_mem_l2Allowable_ball_of_neg`,
  `Complex.mem_l2Allowable_annularPolydisc`: positive and negative $L^2$-allowable witnesses.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real InnerProductSpace

namespace Complex

/-! ### `EuclideanSpace` Bridges and Coordinate-Axis Measure Nullity -/

section EuclideanBridge

variable {ι : Type*}

/-- Membership in `WithLp.ofLp '' Ω` reduces to `WithLp.toLp 2 z ∈ Ω`. -/
theorem mem_image_ofLp_iff {Ω : Set (EuclideanSpace ℂ ι)} {z : ι → ℂ} :
    z ∈ WithLp.ofLp '' Ω ↔ WithLp.toLp 2 z ∈ Ω :=
  ⟨fun ⟨_, hw, h⟩ ↦ h ▸ hw, fun hz ↦ ⟨WithLp.toLp 2 z, hz, rfl⟩⟩

/-- Reinhardt invariance of `WithLp.ofLp '' Ω` in terms of coordinate moduli on
`EuclideanSpace ℂ ι`. -/
theorem isReinhardt_image_ofLp_iff {Ω : Set (EuclideanSpace ℂ ι)} :
    IsReinhardt (WithLp.ofLp '' Ω) ↔
      ∀ ⦃z w : EuclideanSpace ℂ ι⦄, z ∈ Ω → (∀ i, ‖w i‖ = ‖z i‖) → w ∈ Ω := by
  rw [isReinhardt_iff]
  exact ⟨fun h z w hz hw ↦ mem_image_ofLp_iff.mp (h ⟨z, hz, rfl⟩ hw),
    fun h z w hz hw ↦ ⟨WithLp.toLp 2 w, h (mem_image_ofLp_iff.mp hz) hw, rfl⟩⟩

/-- `IsOpen (WithLp.ofLp '' Ω)` is equivalent to `IsOpen Ω`. -/
theorem isOpen_image_ofLp_iff [Finite ι] {Ω : Set (EuclideanSpace ℂ ι)} :
    IsOpen (WithLp.ofLp '' Ω) ↔ IsOpen Ω := by
  cases nonempty_fintype ι
  exact ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).toContinuousLinearEquiv.toHomeomorph).isOpen_image

/-- `IsPreconnected (WithLp.ofLp '' Ω)` is equivalent to `IsPreconnected Ω`. -/
theorem isPreconnected_image_ofLp_iff [Finite ι] {Ω : Set (EuclideanSpace ℂ ι)} :
    IsPreconnected (WithLp.ofLp '' Ω) ↔ IsPreconnected Ω := by
  cases nonempty_fintype ι
  let e : EuclideanSpace ℂ ι ≃ₜ (ι → ℂ) :=
    (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toContinuousLinearEquiv.toHomeomorph
  refine ⟨fun h ↦ ?_, fun h ↦ h.image e e.continuous.continuousOn⟩
  have heq : e.symm '' (WithLp.ofLp '' Ω) = Ω := by ext x; simp [e]
  exact heq ▸ h.image e.symm e.continuous_invFun.continuousOn

/-- `IsConnected (WithLp.ofLp '' Ω)` is equivalent to `IsConnected Ω`. -/
theorem isConnected_image_ofLp_iff [Finite ι] {Ω : Set (EuclideanSpace ℂ ι)} :
    IsConnected (WithLp.ofLp '' Ω) ↔ IsConnected Ω := by
  simp [IsConnected, isPreconnected_image_ofLp_iff, image_nonempty]

/-- The union of coordinate hyperplanes `{z : EuclideanSpace ℂ ι | ∃ i, z i = 0}` has volume
zero. -/
theorem volume_exists_coord_eq_zero [Fintype ι] :
    (volume : Measure (EuclideanSpace ℂ ι)) {z : EuclideanSpace ℂ ι | ∃ i, z i = 0} = 0 := by
  classical
  have heq : {z : EuclideanSpace ℂ ι | ∃ i, z i = 0} = ⋃ i : ι, (LinearMap.ker
      ((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).toLinearMap.restrictScalars ℝ) :
      Set (EuclideanSpace ℂ ι)) := by ext z; simp
  rw [heq]; refine measure_iUnion_null fun i ↦ Measure.addHaar_submodule volume _ fun htop ↦ ?_
  have hmem : EuclideanSpace.single i (1 : ℂ) ∈ LinearMap.ker
      ((EuclideanSpace.proj i : EuclideanSpace ℂ ι →L[ℂ] ℂ).toLinearMap.restrictScalars ℝ) :=
    htop ▸ Submodule.mem_top
  change (EuclideanSpace.single i (1 : ℂ)) i = 0 at hmem; simp at hmem

/-- Puncturing the coordinate axes inside `Ω : Set (EuclideanSpace ℂ ι)` does not change the
restricted volume measure. -/
theorem restrict_puncturedReinhardt_eq [Fintype ι] (Ω : Set (EuclideanSpace ℂ ι)) :
    (volume : Measure (EuclideanSpace ℂ ι)).restrict {z ∈ Ω | ∀ i, z i ≠ 0} =
      (volume : Measure (EuclideanSpace ℂ ι)).restrict Ω := by
  refine Measure.restrict_congr_set (Filter.eventuallyEqSet_iff.mpr ?_)
  have hae : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℂ ι)), ∀ i, z i ≠ 0 := ae_iff.mpr (by
    convert volume_exists_coord_eq_zero using 2
    ext z; simp)
  filter_upwards [hae] with z hz
  change (z ∈ Ω ∧ ∀ i, z i ≠ 0) ↔ z ∈ Ω
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hz⟩⟩

private lemma ae_restrict_forall_ne_zero [Fintype ι] (Ω : Set (EuclideanSpace ℂ ι)) :
    ∀ᵐ z ∂((volume : Measure (EuclideanSpace ℂ ι)).restrict Ω), ∀ i, z i ≠ 0 := by
  rw [ae_iff]
  refine nonpos_iff_eq_zero.mp ((measure_mono (t := {z | ∃ i, z i = 0}) fun z hz ↦ ?_).trans
    ((Measure.restrict_apply_le Ω {z | ∃ i, z i = 0}).trans_eq volume_exists_coord_eq_zero))
  by_contra h; exact hz fun i hi ↦ h ⟨i, hi⟩

end EuclideanBridge

/-! ### $L^2$-Allowable Multi-Indices and Bergman Monomials -/

section L2Allowable

variable {ι : Type*} [Fintype ι]

/-- Complex differentiability of `fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z` on
`Ω : Set (EuclideanSpace ℂ ι)` whenever negative exponents avoid the coordinate axes on `Ω`. -/
theorem differentiableOn_laurentMonomial_lp (α : ι → ℤ) {Ω : Set (EuclideanSpace ℂ ι)}
    (hΩ : ∀ i, α i < 0 → ∀ z ∈ Ω, z i ≠ 0) :
    DifferentiableOn ℂ (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z) Ω :=
  (differentiableOn_laurentMonomial α fun i hi z hz ↦
    hΩ i hi (WithLp.toLp 2 z) (mem_image_ofLp_iff.mp hz)).comp
    (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toContinuousLinearEquiv.differentiable.differentiableOn
    fun z hz ↦ ⟨z, hz, rfl⟩

/-- Nonnegative-exponent Laurent monomials are entire on `EuclideanSpace ℂ ι`. -/
theorem differentiableOn_laurentMonomial_of_nonneg {α : ι → ℤ} (hα : ∀ i, 0 ≤ α i)
    (Ω : Set (EuclideanSpace ℂ ι)) :
    DifferentiableOn ℂ (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z) Ω :=
  differentiableOn_laurentMonomial_lp α fun i hi ↦ (not_le.mpr hi (hα i)).elim

/-- The set `𝒮₂(Ω) = {α : ι → ℤ | e_α ∈ A²(Ω)}` of $L^2$-allowable Laurent multi-indices on
`Ω : Set (EuclideanSpace ℂ ι)`. -/
def l2Allowable (Ω : Set (EuclideanSpace ℂ ι)) : Set (ι → ℤ) :=
  {α | DifferentiableOn ℂ (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z) Ω ∧
    MemLp (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z) 2 (volume.restrict Ω)}

/-- Definitional unfolding of `Complex.l2Allowable`. -/
theorem l2Allowable_def (Ω : Set (EuclideanSpace ℂ ι)) :
    l2Allowable Ω = {α | DifferentiableOn ℂ (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z) Ω ∧
      MemLp (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z) 2 (volume.restrict Ω)} := rfl

/-- Membership characterization of `Complex.l2Allowable`. -/
@[simp, grind =] theorem mem_l2Allowable_iff {Ω : Set (EuclideanSpace ℂ ι)} {α : ι → ℤ} :
    α ∈ l2Allowable Ω ↔ DifferentiableOn ℂ (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z) Ω ∧
      MemLp (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z) 2 (volume.restrict Ω) := Iff.rfl

private lemma not_integrableOn_zpow_sq_ball (r : ℝ) (hr : 0 < r) (m : ℤ) (hm : m < 0) :
    ¬ IntegrableOn (fun w : ℂ ↦ ‖w ^ m‖ ^ 2) (ball (0 : ℂ) r) volume := by
  intro hint; let δ : ℝ := min 1 r; have hδ_pos : 0 < δ := lt_min zero_lt_one hr
  let c₀ : ℝ := (3 / 4 : ℝ) * (volume : Measure ℂ).real (ball (0 : ℂ) 1)
  have hc₀_pos : 0 < c₀ :=
    mul_pos (by norm_num) (Metric.measureReal_ball_pos volume (0 : ℂ) one_pos)
  let A : ℕ → Set ℂ := fun k ↦
    closedBall (0 : ℂ) (δ / 2 ^ (2 * k + 1)) \ ball (0 : ℂ) (δ / 2 ^ (2 * k + 2))
  have hA_meas (k : ℕ) : MeasurableSet (A k) := measurableSet_closedBall.diff measurableSet_ball
  have hA_sub (k : ℕ) : A k ⊆ ball (0 : ℂ) r := fun w hw ↦ mem_ball_zero_iff.mpr <|
    (mem_closedBall_zero_iff.mp hw.1).trans_lt
      ((div_lt_self hδ_pos (one_lt_pow₀ one_lt_two (by omega))).trans_le (min_le_right _ _))
  have hA_disj : Pairwise fun k n ↦ Disjoint (A k) (A n) := fun k n hkn ↦
    Set.disjoint_left.mpr fun w hwk hwn ↦ by
      have hk1 := mem_closedBall_zero_iff.mp hwk.1
      have hk2 := le_of_not_gt (mt mem_ball_zero_iff.mpr hwk.2)
      have hn1 := mem_closedBall_zero_iff.mp hwn.1
      have hn2 := le_of_not_gt (mt mem_ball_zero_iff.mpr hwn.2)
      rcases lt_or_gt_of_ne hkn with hlt | hlt
      · linarith [div_lt_div_of_pos_left hδ_pos (by positivity)
          (pow_lt_pow_right₀ one_lt_two (by omega : 2 * k + 2 < 2 * n + 1))]
      · linarith [div_lt_div_of_pos_left hδ_pos (by positivity)
          (pow_lt_pow_right₀ one_lt_two (by omega : 2 * n + 2 < 2 * k + 1))]
  have hA_lower (k : ℕ) : c₀ ≤ ∫ w in A k, ‖w ^ m‖ ^ 2 ∂volume := by
    let r₁ : ℝ := δ / 2 ^ (2 * k + 2); let r₂ : ℝ := δ / 2 ^ (2 * k + 1)
    have hr₁ : 0 < r₁ := div_pos hδ_pos (by positivity)
    have hr₂ : r₁ ≤ r₂ := div_le_div_of_nonneg_left hδ_pos.le (by positivity)
      (pow_le_pow_right₀ one_le_two (by omega))
    have hA_vol : (volume : Measure ℂ).real (A k) =
        (3 / 4 : ℝ) * r₂ ^ 2 * (volume : Measure ℂ).real (ball (0 : ℂ) 1) := by
      rw [show A k = closedBall (0 : ℂ) r₂ \ ball 0 r₁ by rfl,
        Measure.addHaar_real_closedBall_sdiff_ball volume 0 hr₁ hr₂, Complex.finrank_real_complex,
        show r₁ = r₂ / 2 by dsimp [r₁, r₂]; rw [pow_succ, ← div_div]]; ring
    let j : ℕ := (-m).toNat; have hm_eq : m = -(j : ℤ) := by omega
    have hj_pos : 1 ≤ j := by omega
    have hpt : ∀ w ∈ A k, r₂⁻¹ ^ 2 ≤ ‖w ^ m‖ ^ 2 := fun w hw ↦ by
      have hw_pos : 0 < ‖w‖ := hr₁.trans_le (le_of_not_gt (mt mem_ball_zero_iff.mpr hw.2))
      have hw_le_one : ‖w‖ ≤ 1 := (mem_closedBall_zero_iff.mp hw.1).trans
        ((div_le_self hδ_pos.le (one_le_pow₀ one_le_two)).trans (min_le_left _ _))
      rw [norm_zpow, hm_eq, zpow_neg, zpow_natCast, inv_pow, inv_pow, ← pow_mul]
      exact (inv_anti₀ (pow_pos hw_pos 2)
          (pow_le_pow_left₀ hw_pos.le (mem_closedBall_zero_iff.mp hw.1) 2)).trans
        (inv_anti₀ (pow_pos hw_pos _) (pow_le_pow_of_le_one hw_pos.le hw_le_one (by omega)))
    have hconst : IntegrableOn (fun _ : ℂ ↦ r₂⁻¹ ^ 2) (A k) volume := integrableOn_const
      (((measure_mono sdiff_subset).trans_lt (measure_closedBall_lt_top (x := (0 : ℂ)))).ne)
    calc c₀ = r₂⁻¹ ^ 2 * (volume : Measure ℂ).real (A k) := by
          dsimp [c₀]; rw [hA_vol]; field_simp [(hr₁.trans_le hr₂).ne']
      _ = ∫ _ in A k, r₂⁻¹ ^ 2 ∂volume := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ w in A k, ‖w ^ m‖ ^ 2 ∂volume :=
          setIntegral_mono_on hconst (hint.mono_set (hA_sub k)) (hA_meas k) hpt
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ w in ball (0 : ℂ) r, ‖w ^ m‖ ^ 2 ∂volume) / c₀)
  have hN_lt := (div_lt_iff₀ hc₀_pos).mp hN
  have hsum_le : (N : ℝ) * c₀ ≤ ∫ w in ball (0 : ℂ) r, ‖w ^ m‖ ^ 2 ∂volume := calc
    (N : ℝ) * c₀ = ∑ k ∈ Finset.range N, c₀ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range N, ∫ w in A k, ‖w ^ m‖ ^ 2 ∂volume :=
        Finset.sum_le_sum fun k _ ↦ hA_lower k
    _ = ∫ w in ⋃ k ∈ Finset.range N, A k, ‖w ^ m‖ ^ 2 ∂volume := by
        rw [← integral_biUnion_finset (Finset.range N) (fun k _ ↦ hA_meas k)
          (fun i _ j _ hij ↦ hA_disj hij) (fun k _ ↦ hint.mono_set (hA_sub k))]
    _ ≤ ∫ w in ball (0 : ℂ) r, ‖w ^ m‖ ^ 2 ∂volume :=
        setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
          ((iUnion₂_subset fun k _ ↦ hA_sub k).eventuallySubset)
  linarith

private lemma memLp_laurentMonomial_ofLp_iff {Ω : Set (EuclideanSpace ℂ ι)} {α : ι → ℤ} :
    MemLp (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z) 2 (volume.restrict Ω) ↔
      MemLp (laurentMonomial α) 2 (volume.restrict (WithLp.ofLp '' Ω)) := by
  let e : EuclideanSpace ℂ ι ≃ᵐ (ι → ℂ) := (MeasurableEquiv.toLp 2 (ι → ℂ)).symm
  have hpre : e ⁻¹' (WithLp.ofLp '' Ω) = Ω := Set.ext fun _ ↦ mem_image_ofLp_iff
  have hmp_res := hpre ▸ (PiLp.volume_preserving_symm_measurableEquiv_toLp
    (fun _ : ι ↦ ℂ)).restrict_preimage_emb e.measurableEmbedding (WithLp.ofLp '' Ω)
  refine ⟨fun hm ↦ (hm.comp_measurePreserving (hmp_res.symm e)).ae_eq
      (Eventually.of_forall fun x ↦ by simp [e]), fun hm ↦ hm.comp_measurePreserving hmp_res⟩

private lemma forall_ne_zero_of_memLp_laurentMonomial_fin {m : ℕ} {U : Set (Fin (m + 1) → ℂ)}
    (hU : IsOpen U) {α : Fin (m + 1) → ℤ} (hm : MemLp (laurentMonomial α) 2 (volume.restrict U))
    {i : Fin (m + 1)} (hi : α i < 0) {x₀ : Fin (m + 1) → ℂ} (hx₀ : x₀ ∈ U) : x₀ i ≠ 0 := by
  intro hx₀i
  let e_split : (Fin (m + 1) → ℂ) ≃ᵐ (ℂ × (Fin m → ℂ)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℂ) i
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let center (j : Fin m) : ℂ :=
    let y := x₀ (i.succAbove j); if ‖y‖ < r / 2 then ((r / 4 : ℝ) : ℂ) else y
  let B : Set (Fin m → ℂ) := univ.pi fun j ↦ ball (center j) (r / 8)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_ball
  have hB_pos : 0 < (volume : Measure (Fin m → ℂ)) B := by
    rw [volume_pi, Measure.pi_pi, pos_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (Metric.measure_ball_pos volume _ (by positivity)).ne'
  have hB_fin : (volume : Measure (Fin m → ℂ)) B < ⊤ := by
    rw [volume_pi, Measure.pi_pi]; exact ENNReal.prod_lt_top fun _ _ ↦ measure_ball_lt_top
  have hB_real_pos : 0 < (volume : Measure (Fin m → ℂ)).real B :=
    ENNReal.toReal_pos hB_pos.ne' hB_fin.ne
  have hB_norm (j : Fin m) {w : ℂ} (hw : w ∈ ball (center j) (r / 8)) :
      r / 8 ≤ ‖w‖ ∧ ‖w‖ ≤ ‖center j‖ + r / 8 := by
    rw [mem_ball, dist_eq_norm] at hw; constructor
    · have hc_ge : r / 4 ≤ ‖center j‖ := by
        dsimp [center]; split_ifs with hlt
        · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        · linarith [not_lt.mp hlt]
      have h1 := norm_sub_norm_le (center j) w; rw [norm_sub_rev] at h1; linarith
    · calc ‖w‖ = ‖(w - center j) + center j‖ := by ring_nf
        _ ≤ ‖w - center j‖ + ‖center j‖ := norm_add_le _ _
        _ ≤ ‖center j‖ + r / 8 := by linarith
  have hprod_sub : e_split ⁻¹' (ball (0 : ℂ) r ×ˢ B) ⊆ U := fun x hx ↦ by
    refine hball ?_; rw [ball_pi x₀ hr]; intro k _; by_cases hk : k = i
    · subst hk; simpa [hx₀i, e_split] using hx.1
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      have hx2 : x (i.succAbove j) ∈ ball (center j) (r / 8) := by
        simpa [e_split, B, Fin.removeNth_apply] using hx.2 j trivial
      rw [mem_ball, dist_eq_norm] at hx2 ⊢; dsimp [center] at hx2; split_ifs at hx2 with hlt
      · have hnr : ‖((r / 4 : ℝ) : ℂ)‖ = r / 4 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have htri : ‖x (i.succAbove j)‖ ≤
            ‖x (i.succAbove j) - ((r / 4 : ℝ) : ℂ)‖ + ‖((r / 4 : ℝ) : ℂ)‖ := by
          simpa [sub_add_cancel] using norm_add_le (x (i.succAbove j) - ((r / 4 : ℝ) : ℂ))
            ((r / 4 : ℝ) : ℂ)
        linarith [norm_sub_le (x (i.succAbove j)) (x₀ (i.succAbove j))]
      · exact hx2.trans (by linarith)
  let tailExp : Fin m → ℤ := α ∘ i.succAbove
  have hm_split : MemLp (fun p : ℂ × (Fin m → ℂ) ↦ p.1 ^ α i * laurentMonomial tailExp p.2) 2
      (volume.restrict (ball (0 : ℂ) r ×ˢ B)) := by
    have hmp2_res := (volume_preserving_piFinSuccAbove (fun _ ↦ ℂ) i).restrict_preimage_emb
      e_split.measurableEmbedding (ball (0 : ℂ) r ×ˢ B)
    refine ((hm.mono_measure (Measure.restrict_mono hprod_sub le_rfl)).comp_measurePreserving
      (hmp2_res.symm e_split)).ae_eq (Eventually.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, laurentMonomial_apply, e_split, tailExp,
      MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [i.prod_univ_succAbove]; simp
  have hint_split : Integrable (fun p : ℂ × (Fin m → ℂ) ↦
      ‖p.1 ^ α i‖ ^ 2 * ‖laurentMonomial tailExp p.2‖ ^ 2)
      ((volume.restrict (ball (0 : ℂ) r)).prod (volume.restrict B)) := by
    have hsq := (memLp_two_iff_integrable_sq_norm hm_split.aestronglyMeasurable).mp hm_split
    have hint_prod := IntegrableOn.congr_fun hsq (fun p _ ↦ by rw [norm_mul, mul_pow])
      (measurableSet_ball.prod hB_meas)
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_prod
  have hB_lower : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ B, c ≤ ‖laurentMonomial tailExp y‖ ^ 2 := by
    have hcoord (j : Fin m) : ∃ cj : ℝ, 0 < cj ∧ ∀ w ∈ ball (center j) (r / 8),
        cj ≤ ‖w ^ tailExp j‖ ^ 2 := by
      by_cases hexp : 0 ≤ tailExp j
      · let k : ℕ := (tailExp j).toNat; have hcast : tailExp j = (k : ℤ) := by omega
        refine ⟨(r / 8) ^ (2 * k), by positivity, fun w hw ↦ ?_⟩
        rw [norm_zpow, hcast, zpow_natCast, ← pow_mul, mul_comm]
        exact pow_le_pow_left₀ (by positivity) (hB_norm j hw).1 _
      · let k : ℕ := (-tailExp j).toNat; have hcast : tailExp j = -(k : ℤ) := by omega
        refine ⟨(‖center j‖ + r / 8)⁻¹ ^ (2 * k), by positivity, fun w hw ↦ ?_⟩
        rw [norm_zpow, hcast, zpow_neg, zpow_natCast, inv_pow, inv_pow, ← pow_mul, mul_comm k 2]
        have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) (hB_norm j hw).1
        rw [← inv_pow, ← inv_pow]; exact pow_le_pow_left₀ (by positivity)
          ((inv_le_inv₀ (by positivity) hw_pos).mpr (hB_norm j hw).2) _
    choose cj hcj_pos hcj using hcoord
    refine ⟨∏ j : Fin m, cj j, Finset.prod_pos fun j _ ↦ hcj_pos j, fun y hy ↦ ?_⟩
    rw [norm_laurentMonomial, ← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun j _ ↦ (hcj_pos j).le) fun j _ ↦
      by simpa [norm_zpow] using hcj j (y j) (hy j trivial)
  obtain ⟨c, hc_pos, hB_bd⟩ := hB_lower
  have hint_const_ball : IntegrableOn (fun w : ℂ ↦ (c * (volume : Measure (Fin m → ℂ)).real B) *
      ‖w ^ α i‖ ^ 2) (ball (0 : ℂ) r) volume := by
    have hmeas_w : AEStronglyMeasurable (fun w : ℂ ↦
        (c * (volume : Measure (Fin m → ℂ)).real B) * ‖w ^ α i‖ ^ 2)
        (volume.restrict (ball (0 : ℂ) r)) :=
      ((measurable_id.pow_const (α i)).norm.pow_const 2 |>.const_mul _).aestronglyMeasurable
    refine (Integrable.integral_prod_left hint_split).mono' hmeas_w ?_
    filter_upwards [hint_split.prod_right_ae] with w hy_int
    calc ‖(c * (volume : Measure (Fin m → ℂ)).real B) * ‖w ^ α i‖ ^ 2‖
        = (c * (volume : Measure (Fin m → ℂ)).real B) * ‖w ^ α i‖ ^ 2 :=
            Real.norm_of_nonneg (by positivity)
      _ = ∫ _ in B, ‖w ^ α i‖ ^ 2 * c ∂volume := by rw [setIntegral_const, smul_eq_mul]; ring
      _ ≤ ∫ y in B, ‖w ^ α i‖ ^ 2 * ‖laurentMonomial tailExp y‖ ^ 2 ∂volume :=
          setIntegral_mono_on (integrableOn_const hB_fin.ne) hy_int hB_meas fun y hy ↦
            mul_le_mul_of_nonneg_left (hB_bd y hy) (sq_nonneg _)
  have hint_ball : IntegrableOn (fun w : ℂ ↦ ‖w ^ α i‖ ^ 2) (ball (0 : ℂ) r) volume :=
    (hint_const_ball.const_mul (c * (volume : Measure (Fin m → ℂ)).real B)⁻¹).congr
      (Eventually.of_forall fun w ↦ by
        dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (mul_pos hc_pos hB_real_pos).ne', one_mul])
  exact not_integrableOn_zpow_sq_ball r hr (α i) hi hint_ball

/-- On an open set `Ω ⊆ EuclideanSpace ℂ ι`, if `laurentMonomial α` is $L^2$-integrable on `Ω`,
then every coordinate with negative exponent `α i < 0` never vanishes on `Ω`. -/
theorem forall_ne_zero_of_memLp_laurentMonomial {Ω : Set (EuclideanSpace ℂ ι)} (hΩ : IsOpen Ω)
    {α : ι → ℤ}
    (hm : MemLp (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z) 2 (volume.restrict Ω))
    {i : ι} (hi : α i < 0) {z : EuclideanSpace ℂ ι} (hz : z ∈ Ω) : z i ≠ 0 := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let eqv : ι ≃ Fin (m + 1) := (Fintype.equivFin ι).trans (Fin.castOrderIso hm_eq).toEquiv
  let e_pi : (ι → ℂ) ≃ᵐ (Fin (m + 1) → ℂ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) eqv
  let U : Set (Fin (m + 1) → ℂ) := e_pi '' (WithLp.ofLp '' Ω)
  have hU_open : IsOpen U :=
    (Homeomorph.piCongrLeft eqv).isOpen_image.mpr (isOpen_image_ofLp_iff.mpr hΩ)
  have he_symm (x : Fin (m + 1) → ℂ) (k : ι) : e_pi.symm x k = x (eqv k) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℂ) eqv (e_pi.symm x) k
    simpa [e_pi] using h.symm
  have hmU : MemLp (laurentMonomial (α ∘ eqv.symm)) 2 (volume.restrict U) := by
    have hpre1 : e_pi ⁻¹' U = WithLp.ofLp '' Ω := e_pi.preimage_image _
    have hmp1_res := hpre1 ▸ (volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ)
      eqv).restrict_preimage_emb e_pi.measurableEmbedding U
    refine ((memLp_laurentMonomial_ofLp_iff.mp hm).comp_measurePreserving
      (hmp1_res.symm e_pi)).ae_eq (Eventually.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, laurentMonomial_apply]
    exact Fintype.prod_equiv eqv _ _ fun k ↦ by rw [he_symm, eqv.symm_apply_apply]
  have hne := forall_ne_zero_of_memLp_laurentMonomial_fin hU_open hmU (i := eqv i)
    (by simpa using hi) ⟨z.ofLp, ⟨z, hz, rfl⟩, rfl⟩
  have hval : e_pi z.ofLp (eqv i) = z.ofLp i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℂ) eqv z.ofLp i
  rwa [hval] at hne

/-- On an open set `Ω ⊆ EuclideanSpace ℂ ι`, `α ∈ l2Allowable Ω` if and only if
`fun z ↦ laurentMonomial α z` belongs to `L²(volume.restrict Ω)`. -/
theorem mem_l2Allowable_iff_memLp {Ω : Set (EuclideanSpace ℂ ι)} (hΩ : IsOpen Ω) {α : ι → ℤ} :
    α ∈ l2Allowable Ω ↔
      MemLp (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z) 2 (volume.restrict Ω) :=
  ⟨fun h ↦ h.2, fun hm ↦ ⟨differentiableOn_laurentMonomial_lp α fun _ hi _ hz ↦
    forall_ne_zero_of_memLp_laurentMonomial hΩ hm hi hz, hm⟩⟩

/-- On an open set `Ω ⊆ EuclideanSpace ℂ ι`, `α ∈ l2Allowable Ω` if and only if all negative
exponents avoid the coordinate axes on `Ω` and `laurentMonomial α` is $L^2$-integrable on `Ω`. -/
theorem mem_l2Allowable_iff_forall_ne_zero {Ω : Set (EuclideanSpace ℂ ι)} (hΩ : IsOpen Ω)
    {α : ι → ℤ} :
    α ∈ l2Allowable Ω ↔ (∀ i, α i < 0 → ∀ z ∈ Ω, z i ≠ 0) ∧
      MemLp (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z) 2 (volume.restrict Ω) := by
  rw [mem_l2Allowable_iff_memLp hΩ]
  exact ⟨fun hm ↦ ⟨fun i hi z hz ↦ forall_ne_zero_of_memLp_laurentMonomial hΩ hm hi hz, hm⟩,
    fun h ↦ h.2⟩

/-- The Bergman-space element `BergmanSpace.of (laurentMonomial α)` associated with an
$L^2$-allowable multi-index `α : l2Allowable Ω`. -/
noncomputable def bergmanMonomial (Ω : Set (EuclideanSpace ℂ ι)) (α : l2Allowable Ω) :
    bergmanSpace (volume : Measure (EuclideanSpace ℂ ι)) Ω :=
  BergmanSpace.of (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α.1 z) α.2.1 α.2.2

/-- Definitional unfolding of `Complex.bergmanMonomial`. -/
theorem bergmanMonomial_def (Ω : Set (EuclideanSpace ℂ ι)) (α : l2Allowable Ω) :
    bergmanMonomial Ω α =
      BergmanSpace.of (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α.1 z) α.2.1 α.2.2 := rfl

/-- On an open set `Ω ⊆ EuclideanSpace ℂ ι`, the canonical representative of `bergmanMonomial Ω α`
agrees everywhere on `Ω` with `laurentMonomial α.1`. -/
@[simp, grind =] theorem representative_bergmanMonomial {Ω : Set (EuclideanSpace ℂ ι)}
    (hΩ : IsOpen Ω) (α : l2Allowable Ω) {z : EuclideanSpace ℂ ι} (hz : z ∈ Ω) :
    BergmanSpace.representative (bergmanMonomial Ω α) z = laurentMonomial α.1 z :=
  BergmanSpace.representative_of hΩ _ α.2.1 α.2.2 hz

/-- Squared $L^2$ norm of `bergmanMonomial Ω α` as a set integral over `Ω`. -/
theorem norm_sq_bergmanMonomial (Ω : Set (EuclideanSpace ℂ ι)) (α : l2Allowable Ω) :
    ‖bergmanMonomial Ω α‖ ^ 2 =
      ∫ z in Ω, ‖laurentMonomial α.1 z‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℂ ι)) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), Submodule.coe_inner, L2.inner_def, bergmanMonomial_def]
  have hae := BergmanSpace.coeFn_of (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α.1 z) α.2.1
    α.2.2
  have hint : ∫ z in Ω, inner ℂ
        ((BergmanSpace.of (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α.1 z) α.2.1 α.2.2 :
          Lp ℂ 2 (volume.restrict Ω)) z)
        ((BergmanSpace.of (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α.1 z) α.2.1 α.2.2 :
          Lp ℂ 2 (volume.restrict Ω)) z) ∂volume =
      ((∫ z in Ω, ‖laurentMonomial α.1 z‖ ^ 2 ∂volume : ℝ) : ℂ) :=
    (integral_congr_ae (hae.mono fun z hz ↦ by
      dsimp only at hz ⊢; rw [hz, RCLike.inner_apply, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, RCLike.ofReal_eq_complex_ofReal])).trans integral_ofReal
  rw [hint, RCLike.re_eq_complex_re, Complex.ofReal_re]

/-- For an open nonempty set `Ω ⊆ EuclideanSpace ℂ ι` and `α : l2Allowable Ω`,
`0 < ‖bergmanMonomial Ω α‖`. -/
theorem norm_bergmanMonomial_pos {Ω : Set (EuclideanSpace ℂ ι)} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (α : l2Allowable Ω) : 0 < ‖bergmanMonomial Ω α‖ := by
  rw [norm_pos_iff]; intro h0
  have h0' : (bergmanMonomial Ω α : Lp ℂ 2 (volume.restrict Ω)) = 0 := congrArg Subtype.val h0
  have heq := BergmanSpace.eqOn_representative hΩ_open (differentiableOn_const (0 : ℂ))
    (u := bergmanMonomial Ω α)
    ((h0' ▸ Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).trans (Eventually.of_forall fun _ ↦ rfl))
  obtain ⟨z, hzU, hz_ne⟩ := nonempty_puncturedReinhardt_of_isOpen
    (isOpen_image_ofLp_iff.mpr hΩ_open) (hΩ_ne.image _)
  have hval := heq (mem_image_ofLp_iff.mp hzU)
  simp only [representative_bergmanMonomial hΩ_open α (mem_image_ofLp_iff.mp hzU)] at hval
  exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ zpow_ne_zero (α.1 i) (hz_ne i)) hval

/-- On an open set `Ω ⊆ EuclideanSpace ℂ ι`, `α ∈ l2Allowable Ω` if and only if
`laurentMonomial α` represents an element of `bergmanSpace volume Ω`. -/
theorem mem_l2Allowable_iff_exists_mem_bergmanSpace {Ω : Set (EuclideanSpace ℂ ι)} (hΩ : IsOpen Ω)
    {α : ι → ℤ} :
    α ∈ l2Allowable Ω ↔ ∃ u : bergmanSpace (volume : Measure (EuclideanSpace ℂ ι)) Ω,
      (u : Lp ℂ 2 (volume.restrict Ω)) =ᵐ[volume.restrict Ω]
        fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z :=
  ⟨fun hα ↦ ⟨bergmanMonomial Ω ⟨α, hα⟩, BergmanSpace.coeFn_of _ hα.1 hα.2⟩,
    fun ⟨u, hu⟩ ↦ (mem_l2Allowable_iff_memLp hΩ).mpr
      ((Lp.memLp (u : Lp ℂ 2 (volume.restrict Ω))).ae_eq hu)⟩

end L2Allowable

/-! ### Orthogonality, Completeness, Hilbert Basis, and Bergman Kernel Expansion -/

section ReinhardtBasis

variable {ι : Type*} [Fintype ι]

private noncomputable def rotMap (θ : ι → ℝ) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι where
  toFun z := WithLp.toLp 2 fun i ↦ Complex.exp (θ i * I) * z i
  invFun z := WithLp.toLp 2 fun i ↦ Complex.exp (-(θ i * I)) * z i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by
    ext i; simp only [RingHom.id_apply, PiLp.smul_apply, Complex.real_smul]
    change Complex.exp (θ i * I) * ((r : ℂ) * x i) = (r : ℂ) * (Complex.exp (θ i * I) * x i)
    ring
  left_inv x := by
    ext i; change Complex.exp (-(θ i * I)) * (Complex.exp (θ i * I) * x i) = x i
    rw [← mul_assoc, ← Complex.exp_add]; simp
  right_inv x := by
    ext i; change Complex.exp (θ i * I) * (Complex.exp (-(θ i * I)) * x i) = x i
    rw [← mul_assoc, ← Complex.exp_add]; simp
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖Complex.exp (θ i * I) * x i‖ ^ 2 = ‖x i‖ ^ 2
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma rotMap_apply (θ : ι → ℝ) (z : EuclideanSpace ℂ ι) (i : ι) :
    rotMap θ z i = Complex.exp (θ i * I) * z i := rfl

private lemma norm_rotMap_apply (θ : ι → ℝ) (z : EuclideanSpace ℂ ι) (i : ι) :
    ‖rotMap θ z i‖ = ‖z i‖ := by
  rw [rotMap_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma continuous_rotMap :
    Continuous fun p : (ι → ℝ) × EuclideanSpace ℂ ι ↦ rotMap p.1 p.2 := by
  let L₁ : EuclideanSpace ℂ ι →L[ℂ] (ι → ℂ) :=
    (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toContinuousLinearEquiv
  let L₂ : (ι → ℂ) →L[ℂ] EuclideanSpace ℂ ι :=
    (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toContinuousLinearEquiv
  have heq : (fun p : (ι → ℝ) × EuclideanSpace ℂ ι ↦ rotMap p.1 p.2) =
      fun p ↦ L₂ fun i ↦ Complex.exp (p.1 i * I) * (L₁ p.2) i := funext fun p ↦ rfl
  rw [heq]; refine L₂.continuous.comp (continuous_pi fun i ↦ ?_)
  exact (Complex.continuous_exp.comp ((continuous_ofReal.comp ((continuous_apply i).comp
    continuous_fst)).mul continuous_const)).mul
    ((continuous_apply i).comp (L₁.continuous.comp continuous_snd))

private lemma rotMap_measurePreserving_restrict {Ω : Set (EuclideanSpace ℂ ι)}
    (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω)) (θ : ι → ℝ) :
    MeasurePreserving (rotMap θ) (volume.restrict Ω) (volume.restrict Ω) := by
  have hpre : rotMap θ ⁻¹' Ω = Ω := Set.ext fun z ↦ by
    have hnorm : ∀ i, ‖rotMap θ z i‖ = ‖z i‖ := norm_rotMap_apply θ z
    exact ⟨fun hz ↦ (isReinhardt_image_ofLp_iff.mp hΩ_reinh) hz fun i ↦ (hnorm i).symm,
      fun hz ↦ (isReinhardt_image_ofLp_iff.mp hΩ_reinh) hz hnorm⟩
  have hmp : MeasurePreserving (rotMap θ) volume volume := (rotMap θ).measurePreserving
  have hemb := (rotMap θ).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  simpa only [hpre] using hmp.restrict_preimage_emb hemb Ω

private lemma inner_bergmanSpace_eq {Ω : Set (EuclideanSpace ℂ ι)}
    {u v : bergmanSpace (volume : Measure (EuclideanSpace ℂ ι)) Ω} {g f : EuclideanSpace ℂ ι → ℂ}
    (hu : (u : Lp ℂ 2 (volume.restrict Ω)) =ᵐ[volume.restrict Ω] g)
    (hv : (v : Lp ℂ 2 (volume.restrict Ω)) =ᵐ[volume.restrict Ω] f) :
    inner ℂ u v = ∫ z in Ω, conj (g z) * f z ∂(volume : Measure (EuclideanSpace ℂ ι)) := by
  rw [Submodule.coe_inner, L2.inner_def]
  exact integral_congr_ae (hu.mp (hv.mono fun z hfz hgz ↦ by
    dsimp only; rw [hfz, hgz, RCLike.inner_apply, mul_comm]))

private lemma conj_cexp_ofReal_mul_I (t : ℝ) :
    conj (Complex.exp (t * I)) = Complex.exp (-(t * I)) := by
  rw [← Complex.exp_conj]; simp

/-- Pairwise orthogonality of distinct Bergman monomials `bergmanMonomial Ω α` and
`bergmanMonomial Ω β` on any open Reinhardt domain `Ω ⊆ EuclideanSpace ℂ ι`. -/
theorem inner_bergmanMonomial_eq_zero_of_ne {Ω : Set (EuclideanSpace ℂ ι)}
    (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω)) {α β : l2Allowable Ω} (hne : α ≠ β) :
    inner ℂ (bergmanMonomial Ω α) (bergmanMonomial Ω β) = 0 := by
  classical
  have hne_val : α.1 ≠ β.1 := fun h ↦ hne (Subtype.ext h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne_val
  let k : ℤ := β.1 i - α.1 i
  let θ : ι → ℝ := Function.update 0 i (Real.pi / (k : ℝ))
  have hmp := rotMap_measurePreserving_restrict hΩ_reinh θ
  have hinner : inner ℂ (bergmanMonomial Ω α) (bergmanMonomial Ω β) =
      ∫ z in Ω, conj (laurentMonomial α.1 z) * laurentMonomial β.1 z ∂volume :=
    inner_bergmanSpace_eq (BergmanSpace.coeFn_of _ α.2.1 α.2.2)
      (BergmanSpace.coeFn_of _ β.2.1 β.2.2)
  have hrot_term (z : EuclideanSpace ℂ ι) :
      conj (laurentMonomial α.1 (rotMap θ z)) * laurentMonomial β.1 (rotMap θ z) =
        -(conj (laurentMonomial α.1 z) * laurentMonomial β.1 z) := by
    simp only [laurentMonomial_apply, map_prod, rotMap_apply]
    have hexp_mul (j : ι) :
        conj ((Complex.exp (θ j * I) * z j) ^ α.1 j) *
            (Complex.exp (θ j * I) * z j) ^ β.1 j =
          Complex.exp (((β.1 j - α.1 j : ℤ) : ℂ) * (θ j * I)) *
            (conj (z j ^ α.1 j) * z j ^ β.1 j) := by
      rw [mul_zpow, mul_zpow, map_mul, map_zpow₀, conj_cexp_ofReal_mul_I,
        ← Complex.exp_int_mul, ← Complex.exp_int_mul]
      have harg : (α.1 j : ℂ) * -(θ j * I) + (β.1 j : ℂ) * (θ j * I) =
          ((β.1 j - α.1 j : ℤ) : ℂ) * (θ j * I) := by push_cast; ring
      rw [show (Complex.exp ((α.1 j : ℂ) * -(θ j * I)) * conj (z j ^ α.1 j)) *
            (Complex.exp ((β.1 j : ℂ) * (θ j * I)) * z j ^ β.1 j) =
          (Complex.exp ((α.1 j : ℂ) * -(θ j * I)) * Complex.exp ((β.1 j : ℂ) * (θ j * I))) *
            (conj (z j ^ α.1 j) * z j ^ β.1 j) by ring, ← Complex.exp_add, harg]
    rw [← Finset.prod_mul_distrib]
    simp_rw [hexp_mul, Finset.prod_mul_distrib]
    have hphase : (∏ j : ι, Complex.exp (((β.1 j - α.1 j : ℤ) : ℂ) * (θ j * I))) = -1 := by
      have hsingle : ∀ j : ι,
          Complex.exp (((β.1 j - α.1 j : ℤ) : ℂ) * (θ j * I)) = if j = i then -1 else 1 := by
        intro j; by_cases hji : j = i
        · subst hji; simp only [θ, Function.update_self, ↓reduceIte]
          have harg : ((β.1 j - α.1 j : ℤ) : ℂ) * ((Real.pi / (k : ℝ) : ℝ) * I) =
              Real.pi * I := by
            have hsub : ((β.1 j : ℂ) - (α.1 j : ℂ)) ≠ 0 :=
              sub_ne_zero.mpr (Int.cast_injective.ne hi.symm)
            rw [Complex.ofReal_div, Complex.ofReal_intCast]
            dsimp only [k]; push_cast; field_simp [hsub]
          rw [harg, Complex.exp_pi_mul_I]
        · simp [θ, hji]
      simp_rw [hsingle]; simp
    rw [hphase]; ring
  have hmp_me : MeasurePreserving (rotMap θ).toHomeomorph.toMeasurableEquiv
      (volume.restrict Ω) (volume.restrict Ω) := hmp
  have hint_eq : (∫ z in Ω, conj (laurentMonomial α.1 (rotMap θ z)) *
        laurentMonomial β.1 (rotMap θ z) ∂volume) =
      ∫ z in Ω, conj (laurentMonomial α.1 z) * laurentMonomial β.1 z ∂volume :=
    hmp_me.integral_comp'
      (g := fun z ↦ conj (laurentMonomial α.1 z) * laurentMonomial β.1 z)
  have hneg : inner ℂ (bergmanMonomial Ω α) (bergmanMonomial Ω β) =
      -inner ℂ (bergmanMonomial Ω α) (bergmanMonomial Ω β) := by
    calc inner ℂ (bergmanMonomial Ω α) (bergmanMonomial Ω β)
        = ∫ z in Ω, conj (laurentMonomial α.1 (rotMap θ z)) *
            laurentMonomial β.1 (rotMap θ z) ∂volume := (hinner.trans hint_eq.symm)
      _ = ∫ z in Ω, -(conj (laurentMonomial α.1 z) * laurentMonomial β.1 z) ∂volume :=
          integral_congr_ae (ae_of_all _ hrot_term)
      _ = -inner ℂ (bergmanMonomial Ω α) (bergmanMonomial Ω β) := by
          rw [integral_neg, hinner]
  have h2 : (2 : ℂ) * inner ℂ (bergmanMonomial Ω α) (bergmanMonomial Ω β) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Orthonormality of the normalized Bergman monomials
`fun α : l2Allowable Ω ↦ ((‖bergmanMonomial Ω α‖⁻¹ : ℝ) : ℂ) • bergmanMonomial Ω α`
on any open nonempty Reinhardt domain `Ω ⊆ EuclideanSpace ℂ ι`. -/
theorem orthonormal_bergmanMonomial_unit {Ω : Set (EuclideanSpace ℂ ι)} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω)) :
    Orthonormal ℂ (fun α : l2Allowable Ω ↦
      ((‖bergmanMonomial Ω α‖⁻¹ : ℝ) : ℂ) • bergmanMonomial Ω α) := by
  classical
  rw [orthonormal_iff_ite]; intro α β; by_cases hαβ : α = β
  · subst hαβ; simp only [↓reduceIte]
    rw [Submodule.coe_inner, SetLike.val_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    have hpos : (‖bergmanMonomial Ω α‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_bergmanMonomial_pos hΩ_open hΩ_ne α).ne'
    change (((‖bergmanMonomial Ω α‖⁻¹ : ℝ) : ℂ) * (((‖bergmanMonomial Ω α‖⁻¹ : ℝ) : ℂ) *
      ((‖(bergmanMonomial Ω α : Lp ℂ 2 (volume.restrict Ω))‖ : ℂ) ^ 2))) = 1
    rw [show ‖(bergmanMonomial Ω α : Lp ℂ 2 (volume.restrict Ω))‖ = ‖bergmanMonomial Ω α‖ from rfl]
    push_cast; field_simp [hpos]
  · simp only [hαβ, ↓reduceIte]
    rw [Submodule.coe_inner, SetLike.val_smul, SetLike.val_smul, inner_smul_left,
      inner_smul_right, ← Submodule.coe_inner,
      inner_bergmanMonomial_eq_zero_of_ne hΩ_reinh hαβ, mul_zero, mul_zero]

private lemma integral_Icc_cexp_int_mul_I (k : ℤ) :
    ∫ t in Icc (0 : ℝ) (2 * Real.pi), Complex.exp ((k : ℂ) * (t * I)) ∂volume =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hk_ne : (k : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    let F : ℝ → ℂ := fun t ↦ ((k : ℂ) * I)⁻¹ * Complex.exp ((k : ℂ) * (t * I))
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp ((k : ℂ) * (t * I))) t := fun t _ ↦ by
      have ht : HasDerivAt (fun s : ℝ ↦ (k : ℂ) * ((s : ℂ) * I)) ((k : ℂ) * I) t := by
        simpa [mul_assoc] using
          ((Complex.ofRealCLM.hasDerivAt.mul_const I).const_mul (k : ℂ))
      have hd := ht.cexp.const_mul ((k : ℂ) * I)⁻¹
      rwa [mul_comm (Complex.exp _) ((k : ℂ) * I), ← mul_assoc, inv_mul_cancel₀ hk_ne,
        one_mul] at hd
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp ((k : ℂ) * (t * I))) volume 0
        (2 * Real.pi) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp ((k : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I)) = 1 := by
      have harg : (k : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I) = (k : ℤ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    dsimp [F]; rw [h2pi]; simp

private lemma torusAvg_laurentCoeff_eq {Ω : Set (EuclideanSpace ℂ ι)} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω))
    {f : EuclideanSpace ℂ ι → ℂ} (hf : DifferentiableOn ℂ f Ω)
    {r₀ : ι → ℝ} (hr₀ : ∀ i, 0 < r₀ i)
    (hUr₀ : (fun i ↦ (r₀ i : ℂ)) ∈ WithLp.ofLp '' Ω)
    (α : ι → ℤ) {z : EuclideanSpace ℂ ι} (hz : z ∈ Ω) (hz_ne : ∀ i, z i ≠ 0) :
    ∫ θ : ι → ℝ, (∏ i, Complex.exp (-(α i : ℂ) * (θ i * I))) * f (rotMap θ z)
        ∂(Measure.pi fun _ ↦ volume.restrict (Icc (0 : ℝ) (2 * Real.pi))) =
      ((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card ι *
        (laurentMonomial α z * reinhardtLaurentCoeff (fun w ↦ f (WithLp.toLp 2 w)) r₀ α) := by
  classical
  let μ_θ : Measure (ι → ℝ) := Measure.pi fun _ ↦ volume.restrict (Icc (0 : ℝ) (2 * Real.pi))
  let F : (ι → ℂ) → ℂ := fun w ↦ f (WithLp.toLp 2 w)
  let U : Set (ι → ℂ) := WithLp.ofLp '' Ω
  have hUo : IsOpen U := isOpen_image_ofLp_iff.mpr hΩ_open
  have hUc : IsPreconnected U := isPreconnected_image_ofLp_iff.mpr hΩ_conn.isPreconnected
  have hF : DifferentiableOn ℂ F (puncturedReinhardt U) := by
    have hL := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toContinuousLinearEquiv.differentiable
    exact hf.comp hL.differentiableOn fun w hw ↦ mem_image_ofLp_iff.mp hw.1
  have hzU : z.ofLp ∈ puncturedReinhardt U := ⟨mem_image_ofLp_iff.mpr hz, hz_ne⟩
  have hnorm_sum : Summable fun γ : ι → ℤ ↦
      ‖laurentMonomial γ z.ofLp * reinhardtLaurentCoeff F r₀ γ‖ := by
    simpa [smul_eq_mul] using summable_norm_reinhardtLaurentCoeff_of_isReinhardt
      hUo hUc hΩ_reinh hF hr₀ hUr₀ hzU
  let K : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Icc (0 : ℝ) (2 * Real.pi)
  have hμ_eq : μ_θ = (volume : Measure (ι → ℝ)).restrict K :=
    (Measure.restrict_pi_pi (fun _ : ι ↦ (volume : Measure ℝ)) _).symm
  have hK_fin : μ_θ univ < ⊤ := by
    rw [hμ_eq, Measure.restrict_apply_univ]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have hfin_μ : IsFiniteMeasure μ_θ := ⟨hK_fin⟩
  have hdom : HasSum
      (fun γ : ι → ℤ ↦ ∫ θ : ι → ℝ,
        ((∏ i, Complex.exp (-(α i : ℂ) * (θ i * I))) *
          (laurentMonomial γ (rotMap θ z).ofLp * reinhardtLaurentCoeff F r₀ γ)) ∂μ_θ)
      (∫ θ : ι → ℝ, (∏ i, Complex.exp (-(α i : ℂ) * (θ i * I))) * f (rotMap θ z) ∂μ_θ) := by
    refine hasSum_integral_of_dominated_convergence
      (fun γ _ ↦ ‖laurentMonomial γ z.ofLp * reinhardtLaurentCoeff F r₀ γ‖)
      (fun γ ↦ ?_) (fun γ ↦ ae_of_all _ fun θ ↦ ?_) (ae_of_all _ fun _ ↦ hnorm_sum)
      (integrable_const _) (ae_of_all _ fun θ ↦ ?_)
    · have hcont : Continuous fun θ : ι → ℝ ↦
          (∏ i, Complex.exp (-(α i : ℂ) * (θ i * I))) *
            (laurentMonomial γ (rotMap θ z).ofLp * reinhardtLaurentCoeff F r₀ γ) := by
        refine (continuous_finsetProd Finset.univ fun i _ ↦ ?_).mul
          ((continuous_finsetProd Finset.univ fun i _ ↦ ?_).mul continuous_const)
        · exact Complex.continuous_exp.comp
            (continuous_const.mul ((continuous_ofReal.comp (continuous_apply i)).mul
              continuous_const))
        · have hne_rot : ∀ θ : ι → ℝ, (rotMap θ z).ofLp i ≠ 0 := fun θ ↦ by
            rw [← norm_ne_zero_iff, norm_rotMap_apply]; exact norm_ne_zero_iff.mpr (hz_ne i)
          exact ((Complex.continuous_exp.comp ((continuous_ofReal.comp (continuous_apply i)).mul
            continuous_const)).mul continuous_const).zpow₀ _ fun θ ↦ Or.inl (hne_rot θ)
      exact hcont.aestronglyMeasurable
    · simp only [norm_mul, norm_prod, norm_laurentMonomial, norm_rotMap_apply]
      have h1 : (∏ i : ι, ‖Complex.exp (-(α i : ℂ) * ((θ i : ℂ) * I))‖) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by
          have harg : -(α i : ℂ) * ((θ i : ℂ) * I) = ((-(α i : ℝ) * θ i : ℝ) : ℂ) * I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul]
    · have hrot_mem : (rotMap θ z).ofLp ∈ puncturedReinhardt U :=
        ⟨⟨rotMap θ z, (isReinhardt_image_ofLp_iff.mp hΩ_reinh) hz (norm_rotMap_apply θ z), rfl⟩,
          fun i ↦ by
            rw [← norm_ne_zero_iff, norm_rotMap_apply]; exact norm_ne_zero_iff.mpr (hz_ne i)⟩
      simpa [F, smul_eq_mul] using
        (hasSum_reinhardtLaurentCoeff_of_isReinhardt hUo hUc hΩ_reinh hF hr₀ hUr₀ hrot_mem).mul_left
          (∏ i, Complex.exp (-(α i : ℂ) * (θ i * I)))
  have hterm (γ : ι → ℤ) :
      (∫ θ : ι → ℝ, (∏ i, Complex.exp (-(α i : ℂ) * (θ i * I))) *
          (laurentMonomial γ (rotMap θ z).ofLp * reinhardtLaurentCoeff F r₀ γ) ∂μ_θ) =
        if γ = α then ((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card ι *
          (laurentMonomial α z * reinhardtLaurentCoeff F r₀ α) else 0 := by
    have hfac (θ : ι → ℝ) :
        (∏ i, Complex.exp (-(α i : ℂ) * (θ i * I))) *
            (laurentMonomial γ (rotMap θ z).ofLp * reinhardtLaurentCoeff F r₀ γ) =
          (∏ i, Complex.exp (((γ i - α i : ℤ) : ℂ) * (θ i * I))) *
            (laurentMonomial γ z * reinhardtLaurentCoeff F r₀ γ) := by
      simp only [laurentMonomial_apply, rotMap_apply]
      have hrot_p (i : ι) :
          Complex.exp (-(α i : ℂ) * (θ i * I)) * (Complex.exp (θ i * I) * z i) ^ γ i =
            Complex.exp (((γ i - α i : ℤ) : ℂ) * (θ i * I)) * z i ^ γ i := by
        rw [mul_zpow, ← Complex.exp_int_mul, ← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [← mul_assoc, ← Finset.prod_mul_distrib]
      simp_rw [hrot_p, Finset.prod_mul_distrib, mul_assoc]
    simp_rw [hfac, integral_mul_const]
    have hprod_int : (∫ θ : ι → ℝ, ∏ i, Complex.exp (((γ i - α i : ℤ) : ℂ) * (θ i * I)) ∂μ_θ) =
        ∏ i, ∫ t in Icc (0 : ℝ) (2 * Real.pi),
          Complex.exp (((γ i - α i : ℤ) : ℂ) * (t * I)) ∂volume := by
      dsimp only [μ_θ]
      exact integral_fintype_prod_eq_prod (E := fun _ ↦ ℝ)
        (fun i (t : ℝ) ↦ Complex.exp (((γ i - α i : ℤ) : ℂ) * (t * I)))
    rw [hprod_int]; simp_rw [integral_Icc_cexp_int_mul_I, sub_eq_zero]
    by_cases hγα : γ = α
    · subst hγα; simp [Finset.prod_const, Finset.card_univ]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hγα
      have hprod0 : (∏ j : ι, if γ j = α j then (2 * Real.pi : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp [hγα, hprod0]
  have hsingle : HasSum
      (fun γ : ι → ℤ ↦ ∫ θ : ι → ℝ,
        ((∏ i, Complex.exp (-(α i : ℂ) * (θ i * I))) *
          (laurentMonomial γ (rotMap θ z).ofLp * reinhardtLaurentCoeff F r₀ γ)) ∂μ_θ)
      (((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card ι *
        (laurentMonomial α z * reinhardtLaurentCoeff F r₀ α)) :=
    (hasSum_ite_eq α _).congr_fun hterm
  exact hdom.unique hsingle

private lemma torusAvg_enorm_sq_bound {Ω : Set (EuclideanSpace ℂ ι)} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω))
    {f : EuclideanSpace ℂ ι → ℂ} (hf_diff : DifferentiableOn ℂ f Ω)
    {r₀ : ι → ℝ} (hr₀ : ∀ i, 0 < r₀ i)
    (hUr₀ : (fun i ↦ (r₀ i : ℂ)) ∈ WithLp.ofLp '' Ω)
    (α : ι → ℤ) {z : EuclideanSpace ℂ ι} (hz : z ∈ Ω) (hz_ne : ∀ i, z i ≠ 0) :
    let μ_θ : Measure (ι → ℝ) := Measure.pi fun _ ↦ volume.restrict (Icc (0 : ℝ) (2 * Real.pi))
    let F : (ι → ℂ) → ℂ := fun w ↦ f (WithLp.toLp 2 w)
    ENNReal.ofReal ((2 * Real.pi) ^ Fintype.card ι) *
        ‖reinhardtLaurentCoeff F r₀ α‖ₑ ^ 2 * ‖laurentMonomial α z‖ₑ ^ 2 ≤
      ∫⁻ θ : ι → ℝ, ‖f (rotMap θ z)‖ₑ ^ 2 ∂μ_θ := by
  classical
  intro μ_θ F
  let K : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Icc (0 : ℝ) (2 * Real.pi)
  have hμ_eq : μ_θ = (volume : Measure (ι → ℝ)).restrict K :=
    (Measure.restrict_pi_pi (fun _ : ι ↦ (volume : Measure ℝ)) _).symm
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hfin_μ : IsFiniteMeasure μ_θ :=
    ⟨by rw [hμ_eq, Measure.restrict_apply_univ]; exact hK_comp.measure_lt_top⟩
  have hμ_real : μ_θ.real univ = (2 * Real.pi) ^ Fintype.card ι := by
    rw [measureReal_def, Measure.pi_univ]
    simp only [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal Real.two_pi_pos.le,
      Finset.prod_const, Finset.card_univ]
  have havg := torusAvg_laurentCoeff_eq hΩ_open hΩ_conn hΩ_reinh hf_diff hr₀ hUr₀ α hz hz_ne
  have hcont_θ : Continuous fun θ : ι → ℝ ↦ f (rotMap θ z) :=
    hf_diff.continuousOn.comp_continuous (continuous_rotMap.comp (continuous_id.prodMk
      continuous_const)) fun θ ↦ (isReinhardt_image_ofLp_iff.mp hΩ_reinh) hz
      (norm_rotMap_apply θ z)
  have hint_θ : Integrable (fun θ : ι → ℝ ↦ ‖f (rotMap θ z)‖) μ_θ := by
    rw [hμ_eq]; exact hcont_θ.norm.continuousOn.integrableOn_compact hK_comp
  have hint_θ2 : Integrable (fun θ : ι → ℝ ↦ ‖f (rotMap θ z)‖ ^ 2) μ_θ := by
    rw [hμ_eq]; exact (hcont_θ.norm.pow 2).continuousOn.integrableOn_compact hK_comp
  have hnorm_avg : (2 * Real.pi) ^ Fintype.card ι *
      (‖laurentMonomial α z‖ * ‖reinhardtLaurentCoeff F r₀ α‖) ≤
      ∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ∂μ_θ := by
    have h1 : ‖((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card ι *
        (laurentMonomial α z * reinhardtLaurentCoeff F r₀ α)‖ =
        (2 * Real.pi) ^ Fintype.card ι *
          (‖laurentMonomial α z‖ * ‖reinhardtLaurentCoeff F r₀ α‖) := by
      simp [norm_pow, Complex.norm_real]
    rw [← h1, ← havg]
    refine (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun θ ↦ ?_))
    dsimp only; rw [norm_mul, norm_prod]
    have hprod1 : (∏ i : ι, ‖Complex.exp (-(α i : ℂ) * ((θ i : ℂ) * I))‖) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        have harg : -(α i : ℂ) * ((θ i : ℂ) * I) = ((-(α i : ℝ) * θ i : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hprod1, one_mul]
  have hcs : ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
      (∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ∂μ_θ) ^ 2 ≤
      ∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ^ 2 ∂μ_θ := by
    let M : ℝ := ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * ∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ∂μ_θ
    have hnonneg : 0 ≤ ∫ θ : ι → ℝ, (‖f (rotMap θ z)‖ - M) ^ 2 ∂μ_θ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : (∫ θ : ι → ℝ, (‖f (rotMap θ z)‖ - M) ^ 2 ∂μ_θ) =
        (∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ^ 2 ∂μ_θ) -
          2 * M * (∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ∂μ_θ) + M ^ 2 * μ_θ.real univ := by
      have hsub : (fun θ : ι → ℝ ↦ (‖f (rotMap θ z)‖ - M) ^ 2) =
          fun θ ↦ ‖f (rotMap θ z)‖ ^ 2 - (2 * M) * ‖f (rotMap θ z)‖ + M ^ 2 := by
        ext θ; ring
      have hexp1 :
          (∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ^ 2 - (2 * M) * ‖f (rotMap θ z)‖ + M ^ 2 ∂μ_θ) =
          (∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ^ 2 - (2 * M) * ‖f (rotMap θ z)‖ ∂μ_θ) +
            ∫ _ : ι → ℝ, M ^ 2 ∂μ_θ :=
        integral_add (hint_θ2.sub (hint_θ.const_mul (2 * M))) (integrable_const _)
      have hexp2 :
          (∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ^ 2 - (2 * M) * ‖f (rotMap θ z)‖ ∂μ_θ) =
          (∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ^ 2 ∂μ_θ) -
            2 * M * (∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ∂μ_θ) := by
        rw [integral_sub hint_θ2 (hint_θ.const_mul (2 * M)), integral_const_mul]
      rw [hsub, hexp1, hexp2, integral_const, smul_eq_mul, mul_comm (μ_θ.real univ) (M ^ 2)]
    have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ Fintype.card ι := pow_pos Real.two_pi_pos _
    rw [hexpand, hμ_real] at hnonneg
    have hident : -2 * M * (∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ∂μ_θ) +
        M ^ 2 * (2 * Real.pi) ^ Fintype.card ι =
        -((2 * Real.pi) ^ Fintype.card ι)⁻¹ * (∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ∂μ_θ) ^ 2 := by
      dsimp [M]; field_simp [h2pi_pos.ne']; ring
    linarith
  have hsq_bound : (2 * Real.pi) ^ Fintype.card ι *
      (‖reinhardtLaurentCoeff F r₀ α‖ ^ 2 * ‖laurentMonomial α z‖ ^ 2) ≤
      ∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ^ 2 ∂μ_θ := by
    have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ Fintype.card ι := pow_pos Real.two_pi_pos _
    have hsq_avg := pow_le_pow_left₀ (by positivity) hnorm_avg 2
    calc (2 * Real.pi) ^ Fintype.card ι *
            (‖reinhardtLaurentCoeff F r₀ α‖ ^ 2 * ‖laurentMonomial α z‖ ^ 2)
        = ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
            ((2 * Real.pi) ^ Fintype.card ι *
              (‖laurentMonomial α z‖ * ‖reinhardtLaurentCoeff F r₀ α‖)) ^ 2 := by
            field_simp [h2pi_pos.ne']
      _ ≤ ((2 * Real.pi) ^ Fintype.card ι)⁻¹ * (∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ∂μ_θ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_avg (by positivity)
      _ ≤ ∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ^ 2 ∂μ_θ := hcs
  have he_eq : ENNReal.ofReal (∫ θ : ι → ℝ, ‖f (rotMap θ z)‖ ^ 2 ∂μ_θ) =
      ∫⁻ θ : ι → ℝ, ‖f (rotMap θ z)‖ₑ ^ 2 ∂μ_θ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_θ2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← he_eq, mul_assoc, ← ofReal_norm (reinhardtLaurentCoeff F r₀ α),
    ← ofReal_norm (laurentMonomial α z), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (pow_nonneg Real.two_pi_pos.le _)]
  exact ENNReal.ofReal_le_ofReal hsq_bound

private lemma mem_l2Allowable_of_reinhardtLaurentCoeff_ne_zero
    {Ω : Set (EuclideanSpace ℂ ι)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω))
    {u : bergmanSpace (volume : Measure (EuclideanSpace ℂ ι)) Ω}
    {r₀ : ι → ℝ} (hr₀ : ∀ i, 0 < r₀ i)
    (hUr₀ : (fun i ↦ (r₀ i : ℂ)) ∈ WithLp.ofLp '' Ω)
    {α : ι → ℤ}
    (hc_ne : reinhardtLaurentCoeff (fun w ↦ BergmanSpace.representative u (WithLp.toLp 2 w))
      r₀ α ≠ 0) : α ∈ l2Allowable Ω := by
  classical
  let f : EuclideanSpace ℂ ι → ℂ := BergmanSpace.representative u
  let F : (ι → ℂ) → ℂ := fun w ↦ f (WithLp.toLp 2 w)
  let μ_θ : Measure (ι → ℝ) := Measure.pi fun _ ↦ volume.restrict (Icc (0 : ℝ) (2 * Real.pi))
  let g : EuclideanSpace ℂ ι → ℂ := Ω.piecewise f 0
  have hf_diff : DifferentiableOn ℂ f Ω := BergmanSpace.differentiableOn_representative u
  have hg_meas : Measurable g :=
    hf_diff.continuousOn.measurable_piecewise continuousOn_const hΩ_open.measurableSet
  have hae_punc : ∀ᵐ z ∂(volume.restrict Ω), ∀ i, z i ≠ 0 := ae_restrict_forall_ne_zero Ω
  have hmeas_laur : Measurable (fun z : EuclideanSpace ℂ ι ↦ ‖laurentMonomial α z‖ₑ ^ 2) := by
    have hm : Measurable fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        (((continuous_apply i).comp
          (WithLp.linearEquiv 2 ℂ
            (ι → ℂ)).toContinuousLinearEquiv.continuous).measurable).pow_const (α i)
    exact hm.eNorm.pow_const 2
  have htonelli : ENNReal.ofReal ((2 * Real.pi) ^ Fintype.card ι) *
      ‖reinhardtLaurentCoeff F r₀ α‖ₑ ^ 2 *
      (∫⁻ z in Ω, ‖laurentMonomial α z‖ₑ ^ 2 ∂volume) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ Fintype.card ι) *
        ∫⁻ z in Ω, ‖g z‖ₑ ^ 2 ∂volume := by
    have hmeas_prod :
        Measurable (fun p : (ι → ℝ) × EuclideanSpace ℂ ι ↦ ‖g (rotMap p.1 p.2)‖ₑ ^ 2) :=
      (hg_meas.comp continuous_rotMap.measurable).eNorm.pow_const 2
    have hrot_lin (θ : ι → ℝ) :
        ∫⁻ z in Ω, ‖g (rotMap θ z)‖ₑ ^ 2 ∂volume = ∫⁻ z in Ω, ‖g z‖ₑ ^ 2 ∂volume :=
      (rotMap_measurePreserving_restrict hΩ_reinh θ).lintegral_comp_emb
        (rotMap θ).toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun z ↦ ‖g z‖ₑ ^ 2)
    calc ENNReal.ofReal ((2 * Real.pi) ^ Fintype.card ι) *
            ‖reinhardtLaurentCoeff F r₀ α‖ₑ ^ 2 *
            ∫⁻ z in Ω, ‖laurentMonomial α z‖ₑ ^ 2 ∂volume
        = ∫⁻ z in Ω, ENNReal.ofReal ((2 * Real.pi) ^ Fintype.card ι) *
            ‖reinhardtLaurentCoeff F r₀ α‖ₑ ^ 2 * ‖laurentMonomial α z‖ₑ ^ 2 ∂volume := by
            rw [lintegral_const_mul _ hmeas_laur]
      _ ≤ ∫⁻ z in Ω, ∫⁻ θ : ι → ℝ, ‖g (rotMap θ z)‖ₑ ^ 2 ∂μ_θ ∂volume := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem hΩ_open.measurableSet, hae_punc] with z hz hz_ne
            refine (torusAvg_enorm_sq_bound hΩ_open hΩ_conn hΩ_reinh hf_diff hr₀ hUr₀ α hz
              hz_ne).trans_eq (lintegral_congr_ae (ae_of_all _ fun θ ↦ ?_))
            have hrot_mem : rotMap θ z ∈ Ω :=
              (isReinhardt_image_ofLp_iff.mp hΩ_reinh) hz (norm_rotMap_apply θ z)
            dsimp only
            rw [show g (rotMap θ z) = f (rotMap θ z) from Set.piecewise_eqOn Ω f 0 hrot_mem]
      _ = ∫⁻ θ : ι → ℝ, ∫⁻ z in Ω, ‖g (rotMap θ z)‖ₑ ^ 2 ∂volume ∂μ_θ :=
            (lintegral_lintegral_swap hmeas_prod.aemeasurable).symm
      _ = ∫⁻ _ : ι → ℝ, ∫⁻ z in Ω, ‖g z‖ₑ ^ 2 ∂volume ∂μ_θ := by simp_rw [hrot_lin]
      _ = ENNReal.ofReal ((2 * Real.pi) ^ Fintype.card ι) * ∫⁻ z in Ω, ‖g z‖ₑ ^ 2 ∂volume := by
            rw [lintegral_const, Measure.pi_univ]
            simp only [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
              Finset.prod_const, Finset.card_univ]
            rw [← ENNReal.ofReal_pow Real.two_pi_pos.le, mul_comm]
  have hg_memLp : MemLp g 2 (volume.restrict Ω) := by
    refine (Lp.memLp (u : Lp ℂ 2 (volume.restrict Ω))).ae_eq ?_
    filter_upwards [BergmanSpace.coeFn_ae_eq_representative u,
      ae_restrict_mem hΩ_open.measurableSet] with z hzu hzΩ
    exact hzu.trans (Set.piecewise_eqOn Ω f 0 hzΩ).symm
  have hg_lt_top : ∫⁻ z in Ω, ‖g z‖ₑ ^ 2 ∂volume < ⊤ := by
    have hsq := (memLp_two_iff_integrable_sq_norm hg_memLp.aestronglyMeasurable).mp hg_memLp
    have hfin := hsq.hasFiniteIntegral
    have hcongr : (∫⁻ a : EuclideanSpace ℂ ι in Ω, ‖‖g a‖ ^ 2‖ₑ ∂volume) =
        ∫⁻ z : EuclideanSpace ℂ ι in Ω, ‖g z‖ₑ ^ 2 ∂volume :=
      lintegral_congr_ae (ae_of_all _ fun a ↦ by
        dsimp only
        rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])
    rwa [HasFiniteIntegral, hcongr] at hfin
  have hfac_ne0 :
      ENNReal.ofReal ((2 * Real.pi) ^ Fintype.card ι) *
        ‖reinhardtLaurentCoeff F r₀ α‖ₑ ^ 2 ≠ 0 := by
    have h2pi_ne0 : ENNReal.ofReal ((2 * Real.pi) ^ Fintype.card ι) ≠ 0 := by
      simp [pow_pos Real.two_pi_pos]
    have hc_enorm_ne0 : ‖reinhardtLaurentCoeff F r₀ α‖ₑ ≠ 0 := by simpa using hc_ne
    exact mul_ne_zero h2pi_ne0 (pow_ne_zero 2 hc_enorm_ne0)
  have hRHS_lt :
      ENNReal.ofReal ((2 * Real.pi) ^ Fintype.card ι) * ∫⁻ z in Ω, ‖g z‖ₑ ^ 2 ∂volume < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_lt_top
  have hlaur_lt_top : ∫⁻ z in Ω, ‖laurentMonomial α z‖ₑ ^ 2 ∂volume < ⊤ := by
    by_contra htop; have heq := top_le_iff.mp (not_lt.mp htop)
    rw [heq, ENNReal.mul_top hfac_ne0] at htonelli
    exact not_le_of_gt hRHS_lt htonelli
  have hα_aes : AEStronglyMeasurable (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z)
      (volume.restrict Ω) := by
    have hcont : ContinuousOn (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z)
        {z ∈ Ω | ∀ i, z i ≠ 0} :=
      differentiableOn_laurentMonomial_lp α (Ω := {z ∈ Ω | ∀ i, z i ≠ 0})
        (fun _ _ z hz ↦ hz.2 _) |>.continuousOn
    have hmeas_set : MeasurableSet {z : EuclideanSpace ℂ ι | z ∈ Ω ∧ ∀ i, z i ≠ 0} := by
      have hset_eq : {z : EuclideanSpace ℂ ι | z ∈ Ω ∧ ∀ i, z i ≠ 0} =
          Ω ∩ ⋂ i : ι, (fun z : EuclideanSpace ℂ ι ↦ z i) ⁻¹' {(0 : ℂ)}ᶜ := by
        ext z; simp
      rw [hset_eq]
      exact hΩ_open.measurableSet.inter (MeasurableSet.iInter fun i ↦
        isClosed_singleton.isOpen_compl.measurableSet.preimage
          ((continuous_apply i).comp
            (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toContinuousLinearEquiv.continuous).measurable)
    have haes : AEStronglyMeasurable (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z)
        ((volume : Measure (EuclideanSpace ℂ ι)).restrict {z ∈ Ω | ∀ i, z i ≠ 0}) :=
      hcont.aestronglyMeasurable hmeas_set
    rwa [restrict_puncturedReinhardt_eq] at haes
  refine (mem_l2Allowable_iff_memLp hΩ_open).mpr
    ((memLp_two_iff_integrable_sq_norm hα_aes).mpr ⟨hα_aes.norm.pow 2, ?_⟩)
  have hcongr : (∫⁻ a : EuclideanSpace ℂ ι in Ω, ‖‖laurentMonomial α a‖ ^ 2‖ₑ ∂volume) =
      ∫⁻ z : EuclideanSpace ℂ ι in Ω, ‖laurentMonomial α z‖ₑ ^ 2 ∂volume :=
    lintegral_congr_ae (ae_of_all _ fun a ↦ by
      dsimp only
      rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])
  rwa [HasFiniteIntegral, hcongr]

private lemma inner_bergmanMonomial_eq_const_mul_coeff {Ω : Set (EuclideanSpace ℂ ι)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω))
    {u : bergmanSpace (volume : Measure (EuclideanSpace ℂ ι)) Ω}
    {r₀ : ι → ℝ} (hr₀ : ∀ i, 0 < r₀ i)
    (hUr₀ : (fun i ↦ (r₀ i : ℂ)) ∈ WithLp.ofLp '' Ω)
    (α : l2Allowable Ω)
    (horth : inner ℂ (bergmanMonomial Ω α) u = 0) :
    reinhardtLaurentCoeff (fun w ↦ BergmanSpace.representative u (WithLp.toLp 2 w))
      r₀ α.1 = 0 := by
  classical
  let f : EuclideanSpace ℂ ι → ℂ := BergmanSpace.representative u
  let F : (ι → ℂ) → ℂ := fun w ↦ f (WithLp.toLp 2 w)
  let cα : ℂ := reinhardtLaurentCoeff F r₀ α.1
  let μ_θ : Measure (ι → ℝ) := Measure.pi fun _ ↦ volume.restrict (Icc (0 : ℝ) (2 * Real.pi))
  let K : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Icc (0 : ℝ) (2 * Real.pi)
  have hfin_μ : IsFiniteMeasure μ_θ := ⟨by
    change (Measure.pi fun _ : ι ↦ volume.restrict (Icc (0 : ℝ) (2 * Real.pi))) univ < ⊤
    rw [(Measure.restrict_pi_pi (fun _ : ι ↦ (volume : Measure ℝ))
      (fun _ : ι ↦ Icc (0 : ℝ) (2 * Real.pi))).symm, Measure.restrict_apply_univ]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top⟩
  have hf_diff : DifferentiableOn ℂ f Ω := BergmanSpace.differentiableOn_representative u
  let g : EuclideanSpace ℂ ι → ℂ := Ω.piecewise f 0
  have hg_meas : Measurable g :=
    hf_diff.continuousOn.measurable_piecewise continuousOn_const hΩ_open.measurableSet
  have hae_punc : ∀ᵐ z ∂(volume.restrict Ω), ∀ i, z i ≠ 0 := ae_restrict_forall_ne_zero Ω
  have hα_orth : ∫ z in Ω, conj (laurentMonomial α.1 z) * f z ∂volume = 0 := by
    rw [bergmanMonomial_def] at horth
    rwa [inner_bergmanSpace_eq (BergmanSpace.coeFn_of _ α.2.1 α.2.2)
      (BergmanSpace.coeFn_ae_eq_representative u)] at horth
  let H (θ : ι → ℝ) (z : EuclideanSpace ℂ ι) : ℂ :=
    conj (laurentMonomial α.1 (rotMap θ z)) * g (rotMap θ z)
  have hf_memLp : MemLp f 2 (volume.restrict Ω) :=
    (Lp.memLp (u : Lp ℂ 2 (volume.restrict Ω))).ae_eq
      (BergmanSpace.coeFn_ae_eq_representative u)
  have hprod_int1 : Integrable (fun z : EuclideanSpace ℂ ι ↦ conj (laurentMonomial α.1 z) * f z)
      (volume.restrict Ω) := by
    have hsq_sum : Integrable (fun z : EuclideanSpace ℂ ι ↦ ‖laurentMonomial α.1 z‖ ^ 2 + ‖f z‖ ^ 2)
        (volume.restrict Ω) :=
      ((memLp_two_iff_integrable_sq_norm α.2.2.aestronglyMeasurable).mp α.2.2).add
        ((memLp_two_iff_integrable_sq_norm hf_memLp.aestronglyMeasurable).mp hf_memLp)
    have haes : AEStronglyMeasurable
        (fun z : EuclideanSpace ℂ ι ↦ conj (laurentMonomial α.1 z) * f z)
        (volume.restrict Ω) :=
      (continuous_star.comp_aestronglyMeasurable α.2.2.aestronglyMeasurable).mul
        hf_memLp.aestronglyMeasurable
    refine hsq_sum.mono' haes (ae_of_all _ fun z ↦ ?_)
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖laurentMonomial α.1 z‖ - ‖f z‖)]
  have hH_meas : AEStronglyMeasurable (Function.uncurry H) (μ_θ.prod (volume.restrict Ω)) := by
    have hm_e : Measurable (fun z : EuclideanSpace ℂ ι ↦ conj (laurentMonomial α.1 z)) := by
      have hne_laur : Measurable fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α.1 z :=
        Finset.measurable_prod Finset.univ fun i _ ↦
          (((continuous_apply i).comp
            (WithLp.linearEquiv 2 ℂ
              (ι → ℂ)).toContinuousLinearEquiv.continuous).measurable).pow_const (α.1 i)
      exact continuous_conj.measurable.comp hne_laur
    exact ((hm_e.comp continuous_rotMap.measurable).mul
      (hg_meas.comp continuous_rotMap.measurable)).aestronglyMeasurable
  have hH_slice_int (θ : ι → ℝ) : Integrable (H θ) (volume.restrict Ω) := by
    have hmp := rotMap_measurePreserving_restrict hΩ_reinh θ
    have h1 : Integrable (fun z : EuclideanSpace ℂ ι ↦
          conj (laurentMonomial α.1 (rotMap θ z)) * f (rotMap θ z))
        (volume.restrict Ω) := (hmp.integrable_comp_emb
      (rotMap θ).toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hprod_int1
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with z hz
    have hrot_mem : rotMap θ z ∈ Ω :=
      (isReinhardt_image_ofLp_iff.mp hΩ_reinh) hz (norm_rotMap_apply θ z)
    change conj (laurentMonomial α.1 (rotMap θ z)) * f (rotMap θ z) =
      conj (laurentMonomial α.1 (rotMap θ z)) * g (rotMap θ z)
    rw [show g (rotMap θ z) = f (rotMap θ z) from Set.piecewise_eqOn Ω f 0 hrot_mem]
  have hH_slice_norm (θ : ι → ℝ) :
      ∫ z in Ω, ‖H θ z‖ ∂volume = ∫ z in Ω, ‖conj (laurentMonomial α.1 z) * f z‖ ∂volume := by
    have hmp_me : MeasurePreserving (rotMap θ).toHomeomorph.toMeasurableEquiv
        (volume.restrict Ω) (volume.restrict Ω) := rotMap_measurePreserving_restrict hΩ_reinh θ
    calc ∫ z in Ω, ‖H θ z‖ ∂volume
        = ∫ z in Ω, ‖conj (laurentMonomial α.1 (rotMap θ z)) * f (rotMap θ z)‖ ∂volume := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with z hz
            have hrot_mem : rotMap θ z ∈ Ω :=
              (isReinhardt_image_ofLp_iff.mp hΩ_reinh) hz (norm_rotMap_apply θ z)
            change ‖conj (laurentMonomial α.1 (rotMap θ z)) * g (rotMap θ z)‖ =
              ‖conj (laurentMonomial α.1 (rotMap θ z)) * f (rotMap θ z)‖
            rw [show g (rotMap θ z) = f (rotMap θ z) from Set.piecewise_eqOn Ω f 0 hrot_mem]
      _ = ∫ z in Ω, ‖conj (laurentMonomial α.1 z) * f z‖ ∂volume :=
            hmp_me.integral_comp' (g := fun z ↦ ‖conj (laurentMonomial α.1 z) * f z‖)
  have hH_prod_int : Integrable (Function.uncurry H) (μ_θ.prod (volume.restrict Ω)) :=
    (integrable_prod_iff hH_meas).mpr ⟨ae_of_all _ hH_slice_int, by
      dsimp only [Function.uncurry]; simp_rw [hH_slice_norm]; exact integrable_const _⟩
  have hH_slice_val (θ : ι → ℝ) : ∫ z in Ω, H θ z ∂volume = 0 := by
    have hmp_me : MeasurePreserving (rotMap θ).toHomeomorph.toMeasurableEquiv
        (volume.restrict Ω) (volume.restrict Ω) := rotMap_measurePreserving_restrict hΩ_reinh θ
    calc ∫ z in Ω, H θ z ∂volume
        = ∫ z in Ω, conj (laurentMonomial α.1 (rotMap θ z)) * f (rotMap θ z) ∂volume := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with z hz
            have hrot_mem : rotMap θ z ∈ Ω :=
              (isReinhardt_image_ofLp_iff.mp hΩ_reinh) hz (norm_rotMap_apply θ z)
            change conj (laurentMonomial α.1 (rotMap θ z)) * g (rotMap θ z) =
              conj (laurentMonomial α.1 (rotMap θ z)) * f (rotMap θ z)
            rw [show g (rotMap θ z) = f (rotMap θ z) from Set.piecewise_eqOn Ω f 0 hrot_mem]
      _ = ∫ z in Ω, conj (laurentMonomial α.1 z) * f z ∂volume :=
            hmp_me.integral_comp' (g := fun z ↦ conj (laurentMonomial α.1 z) * f z)
      _ = 0 := hα_orth
  have hswap : (∫ z in Ω, ∫ θ : ι → ℝ, H θ z ∂μ_θ ∂volume) = 0 := by
    rw [← integral_integral_swap hH_prod_int]
    simp_rw [hH_slice_val, integral_zero]
  have hinner_θ : ∀ᵐ z ∂(volume.restrict Ω),
      (∫ θ : ι → ℝ, H θ z ∂μ_θ) =
        (((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card ι * cα) *
          ((‖laurentMonomial α.1 z‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet, hae_punc] with z hz hz_ne
    have hfac_θ (θ : ι → ℝ) :
        H θ z = (conj (laurentMonomial α.1 z)) *
          ((∏ i, Complex.exp (-(α.1 i : ℂ) * (θ i * I))) * f (rotMap θ z)) := by
      have hrot_mem : rotMap θ z ∈ Ω :=
        (isReinhardt_image_ofLp_iff.mp hΩ_reinh) hz (norm_rotMap_apply θ z)
      have hconj_rot :
          conj (laurentMonomial α.1 (rotMap θ z)) =
            conj (laurentMonomial α.1 z) * ∏ i, Complex.exp (-(α.1 i : ℂ) * (θ i * I)) := by
        simp only [laurentMonomial_apply, map_prod, rotMap_apply]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [mul_zpow, map_mul, map_zpow₀, conj_cexp_ofReal_mul_I, ← Complex.exp_int_mul]
        have harg : (α.1 i : ℂ) * -(θ i * I) = -(α.1 i : ℂ) * (θ i * I) := by ring
        rw [harg, map_zpow₀]; ring
      change conj (laurentMonomial α.1 (rotMap θ z)) * g (rotMap θ z) =
        conj (laurentMonomial α.1 z) *
          ((∏ i, Complex.exp (-(α.1 i : ℂ) * (θ i * I))) * f (rotMap θ z))
      rw [show g (rotMap θ z) = f (rotMap θ z) from Set.piecewise_eqOn Ω f 0 hrot_mem,
        hconj_rot, mul_assoc]
    simp_rw [hfac_θ, integral_const_mul]
    rw [torusAvg_laurentCoeff_eq hΩ_open hΩ_conn hΩ_reinh hf_diff hr₀ hUr₀ α.1 hz hz_ne]
    have hsq : conj (laurentMonomial α.1 z) * laurentMonomial α.1 z =
        ((‖laurentMonomial α.1 z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc conj (laurentMonomial α.1 z) *
            (((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card ι * (laurentMonomial α.1 z * cα))
        = (((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card ι * cα) *
            (conj (laurentMonomial α.1 z) * laurentMonomial α.1 z) := by ring
      _ = (((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card ι * cα) *
            ((‖laurentMonomial α.1 z‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
  have hfin_eq :
      (((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card ι * cα) *
        ((‖bergmanMonomial Ω α‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [norm_sq_bergmanMonomial, ← RCLike.ofReal_eq_complex_ofReal,
      ← integral_ofReal (𝕜 := ℂ), ← integral_const_mul]
    exact (integral_congr_ae (hinner_θ.mono fun _ h ↦ h.symm)).trans hswap
  have h2pi_c : ((2 * Real.pi : ℝ) : ℂ) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')
  have hnorm_c : ((‖bergmanMonomial Ω α‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (pow_ne_zero 2 (norm_bergmanMonomial_pos hΩ_open hΩ_conn.nonempty α).ne')
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hfin_eq).resolve_right hnorm_c)).resolve_left h2pi_c

/-- Completeness of `{bergmanMonomial Ω α | α ∈ l2Allowable Ω}` in `bergmanSpace volume Ω` on
any connected open Reinhardt domain `Ω ⊆ EuclideanSpace ℂ ι`. -/
theorem eq_zero_of_forall_inner_bergmanMonomial_eq_zero {Ω : Set (EuclideanSpace ℂ ι)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω))
    {u : bergmanSpace (volume : Measure (EuclideanSpace ℂ ι)) Ω}
    (hu : ∀ α : l2Allowable Ω, inner ℂ (bergmanMonomial Ω α) u = 0) : u = 0 := by
  let U : Set (ι → ℂ) := WithLp.ofLp '' Ω
  obtain ⟨z₀, hz₀U, hz₀_ne⟩ := nonempty_puncturedReinhardt_of_isOpen
    (isOpen_image_ofLp_iff.mpr hΩ_open) (hΩ_conn.nonempty.image _)
  let r₀ : ι → ℝ := fun i ↦ ‖z₀ i‖
  have hr₀ : ∀ i, 0 < r₀ i := fun i ↦ norm_pos_iff.mpr (hz₀_ne i)
  have hUr₀ : (fun i ↦ (r₀ i : ℂ)) ∈ U := (isReinhardt_iff.mp hΩ_reinh) hz₀U fun i ↦ by simp [r₀]
  let f : EuclideanSpace ℂ ι → ℂ := BergmanSpace.representative u
  let F : (ι → ℂ) → ℂ := fun w ↦ f (WithLp.toLp 2 w)
  let c : (ι → ℤ) → ℂ := reinhardtLaurentCoeff F r₀
  have hc_zero : ∀ α : ι → ℤ, c α = 0 := fun α ↦ by
    by_contra hc_ne
    have hα_mem := mem_l2Allowable_of_reinhardtLaurentCoeff_ne_zero hΩ_open hΩ_conn hΩ_reinh
      hr₀ hUr₀ hc_ne
    exact hc_ne (inner_bergmanMonomial_eq_const_mul_coeff hΩ_open hΩ_conn hΩ_reinh
      hr₀ hUr₀ ⟨α, hα_mem⟩ (hu ⟨α, hα_mem⟩))
  have hae_punc : ∀ᵐ z ∂(volume.restrict Ω), ∀ i, z i ≠ 0 := ae_restrict_forall_ne_zero Ω
  have hf_zero : ∀ z ∈ Ω, (∀ i, z i ≠ 0) → f z = 0 := fun z hz hz_ne ↦ by
    have hzU : z.ofLp ∈ puncturedReinhardt U := ⟨mem_image_ofLp_iff.mpr hz, hz_ne⟩
    have hF : DifferentiableOn ℂ F (puncturedReinhardt U) := by
      have hL := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toContinuousLinearEquiv.differentiable
      exact (BergmanSpace.differentiableOn_representative u).comp hL.differentiableOn
        fun w hw ↦ mem_image_ofLp_iff.mp hw.1
    have hs := hasSum_reinhardtLaurentCoeff_of_isReinhardt (isOpen_image_ofLp_iff.mpr hΩ_open)
      (isPreconnected_image_ofLp_iff.mpr hΩ_conn.isPreconnected) hΩ_reinh hF hr₀ hUr₀ hzU
    have hs0 : HasSum (fun α : ι → ℤ ↦ laurentMonomial α z.ofLp • c α) 0 := by
      simp [hc_zero]
    exact hs.unique hs0
  have hu_ae0 : (u : Lp ℂ 2 (volume.restrict Ω)) =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [BergmanSpace.coeFn_ae_eq_representative u,
      ae_restrict_mem hΩ_open.measurableSet, hae_punc] with z hzu hz hz_ne
    exact hzu.trans (hf_zero z hz hz_ne)
  exact Subtype.ext (Lp.ext (hu_ae0.trans (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).symm))

/-- The canonical Hilbert basis of normalized Bergman monomials
`fun α : l2Allowable Ω ↦ (‖bergmanMonomial Ω α‖⁻¹ : ℂ) • bergmanMonomial Ω α` for the Bergman
space on any connected open Reinhardt domain `Ω ⊆ EuclideanSpace ℂ ι`. -/
noncomputable def reinhardtBergmanBasis {Ω : Set (EuclideanSpace ℂ ι)} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω)) :
    HilbertBasis (l2Allowable Ω) ℂ (bergmanSpace (volume : Measure (EuclideanSpace ℂ ι)) Ω) :=
  let _ : CompleteSpace (bergmanSpace (volume : Measure (EuclideanSpace ℂ ι)) Ω) :=
    BergmanSpace.completeSpace hΩ_open
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_bergmanMonomial_unit hΩ_open hΩ_conn.nonempty hΩ_reinh) <| by
    rw [Submodule.eq_bot_iff]; intro u hu
    refine eq_zero_of_forall_inner_bergmanMonomial_eq_zero hΩ_open hΩ_conn hΩ_reinh fun α ↦ ?_
    have hmem : (((‖bergmanMonomial Ω α‖⁻¹ : ℝ) : ℂ) • bergmanMonomial Ω α) ∈
        Submodule.span ℂ (Set.range fun β : l2Allowable Ω ↦
          ((‖bergmanMonomial Ω β‖⁻¹ : ℝ) : ℂ) • bergmanMonomial Ω β) :=
      Submodule.subset_span ⟨α, rfl⟩
    have h0 := (Submodule.mem_orthogonal _ u).mp hu _ hmem
    rw [Submodule.coe_inner, SetLike.val_smul, inner_smul_left, Complex.conj_ofReal,
      Complex.ofReal_inv] at h0
    have hpos : ((‖bergmanMonomial Ω α‖ : ℂ)⁻¹) ≠ 0 := inv_ne_zero
      (Complex.ofReal_ne_zero.mpr (norm_bergmanMonomial_pos hΩ_open hΩ_conn.nonempty α).ne')
    exact (mul_eq_zero.mp h0).resolve_left hpos

/-- Evaluation of `reinhardtBergmanBasis` at an $L^2$-allowable multi-index `α : l2Allowable Ω`. -/
@[simp, grind =] theorem reinhardtBergmanBasis_apply {Ω : Set (EuclideanSpace ℂ ι)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω))
    (α : l2Allowable Ω) :
    reinhardtBergmanBasis hΩ_open hΩ_conn hΩ_reinh α =
      ((‖bergmanMonomial Ω α‖⁻¹ : ℝ) : ℂ) • bergmanMonomial Ω α := by
  let _ : CompleteSpace (bergmanSpace (volume : Measure (EuclideanSpace ℂ ι)) Ω) :=
    BergmanSpace.completeSpace hΩ_open
  rw [reinhardtBergmanBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Unconditional Fourier–Laurent expansion of any `u : bergmanSpace volume Ω` in terms of
`reinhardtBergmanBasis`. -/
theorem hasSum_reinhardtBergmanBasis {Ω : Set (EuclideanSpace ℂ ι)} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω))
    (u : bergmanSpace (volume : Measure (EuclideanSpace ℂ ι)) Ω) :
    HasSum (fun α : l2Allowable Ω ↦
      (inner ℂ (reinhardtBergmanBasis hΩ_open hΩ_conn hΩ_reinh α) u) •
        reinhardtBergmanBasis hΩ_open hΩ_conn hΩ_reinh α) u := by
  let _ : CompleteSpace (bergmanSpace (volume : Measure (EuclideanSpace ℂ ι)) Ω) :=
    BergmanSpace.completeSpace hΩ_open
  let b := reinhardtBergmanBasis hΩ_open hΩ_conn hΩ_reinh
  simpa only [b.repr_apply_apply] using b.hasSum_repr u

/-- Unconditional expansion of the Bergman kernel `bergmanKernel volume Ω z w` over `l2Allowable Ω`
on any connected open Reinhardt domain `Ω ⊆ EuclideanSpace ℂ ι`. -/
theorem hasSum_bergmanKernel_laurentMonomial {Ω : Set (EuclideanSpace ℂ ι)} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω))
    {z w : EuclideanSpace ℂ ι} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    HasSum (fun α : l2Allowable Ω ↦
        (laurentMonomial α.1 z * conj (laurentMonomial α.1 w)) /
          ((‖bergmanMonomial Ω α‖ ^ 2 : ℝ) : ℂ))
      (bergmanKernel (volume : Measure (EuclideanSpace ℂ ι)) Ω z w) := by
  let _ : CompleteSpace (bergmanSpace (volume : Measure (EuclideanSpace ℂ ι)) Ω) :=
    BergmanSpace.completeSpace hΩ_open
  let b := reinhardtBergmanBasis hΩ_open hΩ_conn hΩ_reinh
  let u_z : bergmanSpace (volume : Measure (EuclideanSpace ℂ ι)) Ω :=
    BergmanSpace.of (fun ζ : EuclideanSpace ℂ ι ↦ bergmanKernel volume Ω ζ z)
      (differentiableOn_bergmanKernel_left hΩ_open hz) (memLp_bergmanKernel_left hΩ_open hz)
  let u_w : bergmanSpace (volume : Measure (EuclideanSpace ℂ ι)) Ω :=
    BergmanSpace.of (fun ζ : EuclideanSpace ℂ ι ↦ bergmanKernel volume Ω ζ w)
      (differentiableOn_bergmanKernel_left hΩ_open hw) (memLp_bergmanKernel_left hΩ_open hw)
  have hu_inner {ζ₀ : EuclideanSpace ℂ ι} (hζ₀ : ζ₀ ∈ Ω)
      (u₀ : bergmanSpace (volume : Measure (EuclideanSpace ℂ ι)) Ω)
      (hu₀ : u₀ = BergmanSpace.of (fun ζ : EuclideanSpace ℂ ι ↦ bergmanKernel volume Ω ζ ζ₀)
        (differentiableOn_bergmanKernel_left hΩ_open hζ₀)
        (memLp_bergmanKernel_left hΩ_open hζ₀))
      (v : bergmanSpace (volume : Measure (EuclideanSpace ℂ ι)) Ω) :
      inner ℂ u₀ v = BergmanSpace.representative v ζ₀ := by
    rw [hu₀, inner_bergmanSpace_eq
      (BergmanSpace.coeFn_of _ (differentiableOn_bergmanKernel_left hΩ_open hζ₀)
        (memLp_bergmanKernel_left hΩ_open hζ₀))
      (BergmanSpace.coeFn_ae_eq_representative v)]
    have hrep := integral_bergmanKernel_mul_eq hΩ_open hζ₀
      (BergmanSpace.differentiableOn_representative v)
      ((Lp.memLp (v : Lp ℂ 2 (volume.restrict Ω))).ae_eq
        (BergmanSpace.coeFn_ae_eq_representative v))
    have hcongr : (∫ ζ in Ω, conj (bergmanKernel volume Ω ζ ζ₀) *
          BergmanSpace.representative v ζ ∂volume) =
        ∫ ζ in Ω, bergmanKernel volume Ω ζ₀ ζ * BergmanSpace.representative v ζ ∂volume :=
      setIntegral_congr_fun hΩ_open.measurableSet fun ζ _ ↦ by
        rw [bergmanKernel_conj_symm, starRingEnd_self_apply]
    exact hcongr.trans hrep
  have hinner_zw : inner ℂ u_z u_w = bergmanKernel volume Ω z w := by
    rw [hu_inner hz u_z rfl u_w]
    exact BergmanSpace.representative_of hΩ_open _ (differentiableOn_bergmanKernel_left hΩ_open hw)
      (memLp_bergmanKernel_left hΩ_open hw) hz
  have hterm (α : l2Allowable Ω) :
      inner ℂ u_z (b α) * inner ℂ (b α) u_w =
        (laurentMonomial α.1 z * conj (laurentMonomial α.1 w)) /
          ((‖bergmanMonomial Ω α‖ ^ 2 : ℝ) : ℂ) := by
    have hb_rep (ζ₀ : EuclideanSpace ℂ ι) (hζ₀ : ζ₀ ∈ Ω) :
        BergmanSpace.representative (b α) ζ₀ =
          ((‖bergmanMonomial Ω α‖⁻¹ : ℝ) : ℂ) * laurentMonomial α.1 ζ₀ := by
      have hba : b α = BergmanSpace.of
          (fun ζ : EuclideanSpace ℂ ι ↦
            ((‖bergmanMonomial Ω α‖⁻¹ : ℝ) : ℂ) * laurentMonomial α.1 ζ)
          (α.2.1.const_mul _) (α.2.2.const_mul _) := by
        apply Subtype.ext; apply Lp.ext
        have h1 : ((bergmanMonomial Ω α : bergmanSpace volume Ω) : Lp ℂ 2 (volume.restrict Ω))
            =ᵐ[volume.restrict Ω] fun ζ : EuclideanSpace ℂ ι ↦ laurentMonomial α.1 ζ := by
          rw [bergmanMonomial_def]
          exact BergmanSpace.coeFn_of
            (fun ζ : EuclideanSpace ℂ ι ↦ laurentMonomial α.1 ζ) α.2.1 α.2.2
        have h2 := BergmanSpace.coeFn_of
          (fun ζ : EuclideanSpace ℂ ι ↦
            ((‖bergmanMonomial Ω α‖⁻¹ : ℝ) : ℂ) * laurentMonomial α.1 ζ)
          (α.2.1.const_mul _) (α.2.2.const_mul _)
        have hcoe : ((b α : bergmanSpace volume Ω) : Lp ℂ 2 (volume.restrict Ω)) =
            ((‖bergmanMonomial Ω α‖⁻¹ : ℝ) : ℂ) •
              ((bergmanMonomial Ω α : bergmanSpace volume Ω) : Lp ℂ 2 (volume.restrict Ω)) := by
          simp [b, reinhardtBergmanBasis_apply]
        rw [hcoe]
        filter_upwards [Lp.coeFn_smul ((‖bergmanMonomial Ω α‖⁻¹ : ℝ) : ℂ)
          ((bergmanMonomial Ω α : bergmanSpace volume Ω) : Lp ℂ 2 (volume.restrict Ω)), h1, h2]
          with ζ hsmul h1ζ h2ζ
        rw [hsmul, Pi.smul_apply, smul_eq_mul, h1ζ]
        exact h2ζ.symm
      rw [hba]; exact BergmanSpace.representative_of hΩ_open _ _ _ hζ₀
    have h1 : inner ℂ u_z (b α) =
        ((‖bergmanMonomial Ω α‖⁻¹ : ℝ) : ℂ) * laurentMonomial α.1 z := by
      rw [hu_inner hz u_z rfl (b α), hb_rep z hz]
    have h2 : inner ℂ (b α) u_w =
        ((‖bergmanMonomial Ω α‖⁻¹ : ℝ) : ℂ) * conj (laurentMonomial α.1 w) := by
      rw [← inner_conj_symm (𝕜 := ℂ), hu_inner hw u_w rfl (b α), hb_rep w hw, map_mul,
        Complex.conj_ofReal]
    rw [h1, h2]; push_cast; rw [div_eq_mul_inv]; ring
  rw [← hinner_zw]
  exact (b.hasSum_inner_mul_inner u_z u_w).congr_fun fun α ↦ (hterm α).symm

/-- Summability of the Bergman kernel Laurent series on connected open Reinhardt domains. -/
theorem summable_bergmanKernel_laurentMonomial {Ω : Set (EuclideanSpace ℂ ι)} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω))
    {z w : EuclideanSpace ℂ ι} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    Summable fun α : l2Allowable Ω ↦
      (laurentMonomial α.1 z * conj (laurentMonomial α.1 w)) /
        ((‖bergmanMonomial Ω α‖ ^ 2 : ℝ) : ℂ) :=
  (hasSum_bergmanKernel_laurentMonomial hΩ_open hΩ_conn hΩ_reinh hz hw).summable

/-- **Bergman kernel Laurent expansion on connected open Reinhardt domains.** For every `z, w ∈ Ω`,
`bergmanKernel volume Ω z w` equals the unconditionally convergent series
`∑' α : l2Allowable Ω, laurentMonomial α.1 z * conj (laurentMonomial α.1 w) /`
`‖bergmanMonomial Ω α‖ ^ 2`. -/
theorem bergmanKernel_eq_tsum_laurentMonomial {Ω : Set (EuclideanSpace ℂ ι)} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω))
    {z w : EuclideanSpace ℂ ι} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    bergmanKernel (volume : Measure (EuclideanSpace ℂ ι)) Ω z w =
      ∑' α : l2Allowable Ω, (laurentMonomial α.1 z * conj (laurentMonomial α.1 w)) /
        ((‖bergmanMonomial Ω α‖ ^ 2 : ℝ) : ℂ) :=
  (hasSum_bergmanKernel_laurentMonomial hΩ_open hΩ_conn hΩ_reinh hz hw).tsum_eq.symm

/-- Diagonal real Bergman kernel expansion
`(bergmanKernel volume Ω z z).re =`
`∑' α : l2Allowable Ω, ‖laurentMonomial α.1 z‖ ^ 2 / ‖bergmanMonomial Ω α‖ ^ 2`. -/
theorem re_bergmanKernel_self_eq_tsum {Ω : Set (EuclideanSpace ℂ ι)} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) (hΩ_reinh : IsReinhardt (WithLp.ofLp '' Ω))
    {z : EuclideanSpace ℂ ι} (hz : z ∈ Ω) :
    (bergmanKernel (volume : Measure (EuclideanSpace ℂ ι)) Ω z z).re =
      ∑' α : l2Allowable Ω, ‖laurentMonomial α.1 z‖ ^ 2 / ‖bergmanMonomial Ω α‖ ^ 2 := by
  have hs :=
    (hasSum_bergmanKernel_laurentMonomial hΩ_open hΩ_conn hΩ_reinh hz hz).mapL Complex.reCLM
  have hterm (α : l2Allowable Ω) :
      Complex.reCLM ((laurentMonomial α.1 z * conj (laurentMonomial α.1 z)) /
          ((‖bergmanMonomial Ω α‖ ^ 2 : ℝ) : ℂ)) =
        ‖laurentMonomial α.1 z‖ ^ 2 / ‖bergmanMonomial Ω α‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.reCLM_apply]
    norm_cast
  simpa only [Complex.reCLM_apply, hterm] using hs.tsum_eq.symm

/-! ### Positive and Negative Witnesses -/

/-- Non-vacuity witness: every nonnegative multi-index `α : ι → ℤ` belongs to
`l2Allowable (ball (0 : EuclideanSpace ℂ ι) 1)`. -/
theorem nonneg_mem_l2Allowable_ball {α : ι → ℤ} (hα : ∀ i, 0 ≤ α i) :
    α ∈ l2Allowable (ball (0 : EuclideanSpace ℂ ι) 1) := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℂ ι)).restrict (ball 0 1)) :=
    ⟨by simp [measure_ball_lt_top]⟩
  refine ⟨differentiableOn_laurentMonomial_of_nonneg hα _, MemLp.of_bound ?_ 1 ?_⟩
  · exact (differentiableOn_laurentMonomial_of_nonneg hα _).continuousOn.aestronglyMeasurable
      measurableSet_ball
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [norm_laurentMonomial]
    refine Finset.prod_le_one₀ (fun i _ ↦ zpow_nonneg (norm_nonneg _) _) fun i _ ↦ ?_
    lift α i to ℕ using hα i with k
    rw [zpow_natCast]; exact pow_le_one₀ (norm_nonneg _)
      ((PiLp.norm_apply_le z i).trans (mem_ball_zero_iff.mp hz).le)

/-- Non-tautology witness: any multi-index `α` with a negative coordinate `α i < 0` is excluded from
`l2Allowable (ball (0 : EuclideanSpace ℂ ι) 1)`. -/
theorem not_mem_l2Allowable_ball_of_neg {α : ι → ℤ} (hα : ∃ i, α i < 0) :
    α ∉ l2Allowable (ball (0 : EuclideanSpace ℂ ι) 1) := fun h ↦ by
  obtain ⟨i, hi⟩ := hα
  exact forall_ne_zero_of_memLp_laurentMonomial isOpen_ball h.2 hi (mem_ball_self one_pos) rfl

/-- Laurent witness: on the punctured polyannulus
`Ω = {z : EuclideanSpace ℂ ι | ∀ i, (1 / 2 : ℝ) < ‖z i‖ ∧ ‖z i‖ < 1}`, `Ω` is open, connected,
and Reinhardt, and **every** `α : ι → ℤ` (including negative exponents) belongs to
`l2Allowable Ω`. -/
theorem mem_l2Allowable_annularPolydisc (α : ι → ℤ) :
    let Ω : Set (EuclideanSpace ℂ ι) := {z | ∀ i, (1 / 2 : ℝ) < ‖z i‖ ∧ ‖z i‖ < 1}
    IsOpen Ω ∧ IsConnected Ω ∧ IsReinhardt (WithLp.ofLp '' Ω) ∧ α ∈ l2Allowable Ω := by
  intro Ω
  let U : Set (ι → ℂ) := Set.univ.pi fun _ ↦ ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (1 / 2)
  have himg : WithLp.ofLp '' Ω = U := by
    ext w; rw [mem_image_ofLp_iff]
    dsimp only [Ω, U]
    simp only [Set.mem_ofPred_eq, mem_univ_pi, Set.mem_sdiff, mem_ball_zero_iff,
      mem_closedBall_zero_iff, not_le]
    exact ⟨fun h i ↦ ⟨(h i).2, (h i).1⟩, fun h i ↦ ⟨(h i).2, (h i).1⟩⟩
  have hUo : IsOpen U := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball.sdiff isClosed_closedBall
  have hUc : IsConnected U := by
    refine ⟨⟨fun _ ↦ (3 / 4 : ℂ), fun _ _ ↦ ⟨mem_ball_zero_iff.mpr ?_,
        fun h ↦ not_lt_of_ge (mem_closedBall_zero_iff.mp h) ?_⟩⟩,
      isPreconnected_univ_pi fun _ ↦
        _root_.TauCeti.Complex.isPreconnected_ball_diff_closedBall (by norm_num) 1⟩
    · rw [Complex.norm_div, Complex.norm_ofNat, Complex.norm_ofNat]; norm_num
    · rw [Complex.norm_div, Complex.norm_ofNat, Complex.norm_ofNat]; norm_num
  have hΩo : IsOpen Ω := isOpen_image_ofLp_iff.mp (himg ▸ hUo)
  have hΩc : IsConnected Ω := isConnected_image_ofLp_iff.mp (himg ▸ hUc)
  have hΩr : IsReinhardt (WithLp.ofLp '' Ω) := isReinhardt_image_ofLp_iff.mpr fun z w hz hw i ↦ by
    simpa only [hw i] using hz i
  have hΩ_sub : Ω ⊆ ball (0 : EuclideanSpace ℂ ι) (√(Fintype.card ι : ℝ) + 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, PiLp.norm_eq_of_L2]
    calc √(∑ i : ι, ‖z i‖ ^ 2) ≤ √(∑ _ : ι, (1 : ℝ)) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ by
            have := (hz i).2; nlinarith [norm_nonneg (z i)])
      _ = √(Fintype.card ι : ℝ) := by simp
      _ < √(Fintype.card ι : ℝ) + 1 := lt_add_one _
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℂ ι)).restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hΩ_sub).trans_lt measure_ball_lt_top⟩
  have hdiff : DifferentiableOn ℂ (fun z : EuclideanSpace ℂ ι ↦ laurentMonomial α z) Ω :=
    differentiableOn_laurentMonomial_lp α fun i _ z hz ↦
      norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans (hz i).1)
  refine ⟨hΩo, hΩc, hΩr, hdiff, MemLp.of_bound
      (hdiff.continuousOn.aestronglyMeasurable hΩo.measurableSet)
      (∏ i : ι, max (1 : ℝ) (2 ^ (-α i))) ?_⟩
  filter_upwards [ae_restrict_mem hΩo.measurableSet] with z hz
  rw [norm_laurentMonomial]
  refine Finset.prod_le_prod₀ (fun i _ ↦ zpow_nonneg (norm_nonneg _) _) fun i _ ↦ ?_
  by_cases hi : 0 ≤ α i
  · lift α i to ℕ using hi with k
    rw [zpow_natCast]
    exact (pow_le_one₀ (norm_nonneg _) (hz i).2.le).trans (le_max_left _ _)
  · have hpos : (1 / 2 : ℝ) < ‖z i‖ := (hz i).1
    have hinv : ‖z i‖⁻¹ < 2 := by
      rw [inv_lt_comm₀ (by positivity) (by positivity)]; simpa using hpos
    let k : ℕ := (-α i).toNat
    have hk : α i = -(k : ℤ) := by omega
    have hk_neg : -α i = (k : ℤ) := by omega
    conv_lhs => rw [hk, zpow_neg, zpow_natCast, ← inv_pow]
    calc (‖z i‖⁻¹) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hinv.le k
      _ = (2 : ℝ) ^ (-α i) := by rw [hk_neg, zpow_natCast]
      _ ≤ max (1 : ℝ) (2 ^ (-α i)) := le_max_right _ _

end ReinhardtBasis

end Complex
