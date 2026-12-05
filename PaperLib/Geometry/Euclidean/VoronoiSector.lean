module

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Geometry.Euclidean.VoronoiDomainCell

import Mathlib.Analysis.Convex.Measure

/-!
# Planar Voronoi Perpendicular-Chord Exit Geometry and Sector Area Bounds

Perpendicular-chord exit heights `chordUpperHeight`, `chordLowerHeight`, closure points
`chordUpperPoint`, `chordLowerPoint`, subtended sector angles `sourceSectorAngle`,
`sensorSectorAngle` in `(0, π)`, disk-sector lower bounds, two-sector cell cover, and planar
Lebesgue area bounds on `Metric.domainVoronoiCell Ω s i`, with a concrete two-site disk witness.

## Main declarations

* `EuclideanGeometry.chordUpperHeight`, `EuclideanGeometry.chordLowerHeight`,
  `EuclideanGeometry.chordUpperPoint`, `EuclideanGeometry.chordLowerPoint`
* `EuclideanGeometry.sourceUpperAngle`, `EuclideanGeometry.sourceLowerAngle`,
  `EuclideanGeometry.sourceSectorAngle`, `EuclideanGeometry.sensorUpperAngle`,
  `EuclideanGeometry.sensorLowerAngle`, `EuclideanGeometry.sensorSectorAngle`
* `EuclideanGeometry.annularSector_subset_closedBall_inter_closure_domainVoronoiCell`,
  `EuclideanGeometry.annularSector_subradius_subset_closedBall_inter_closure_domainVoronoiCell`,
  `EuclideanGeometry.sourceSectorAngle_mul_sq_le_measureReal`,
  `EuclideanGeometry.domainVoronoiCell_subset_union_annularSector`,
  `EuclideanGeometry.measureReal_domainVoronoiCell_le`
-/

public section

open MeasureTheory Metric Set
open scoped EuclideanGeometry InnerProductSpace Pointwise Real

namespace EuclideanGeometry

section PerpendicularChordDefs

variable (Ω : Set (EuclideanSpace ℝ (Fin 2))) (x x_star : EuclideanSpace ℝ (Fin 2))
  {N : ℕ} (s : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin N) (r' : ℝ)

/-- Upper perpendicular chord height from `p₀ = r' • x + (1 - r') • x_star` in `V_i(Ω, s)`. -/
noncomputable def chordUpperHeight : ℝ :=
  sSup {h : ℝ | 0 ≤ h ∧ (r' • x + (1 - r') • x_star) +
    h • unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0) + Real.pi / 2) ∈
    Metric.domainVoronoiCell Ω s i}

theorem chordUpperHeight_def : chordUpperHeight Ω x x_star s i r' =
    sSup {h : ℝ | 0 ≤ h ∧ (r' • x + (1 - r') • x_star) +
      h • unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0) + Real.pi / 2) ∈
      Metric.domainVoronoiCell Ω s i} := by rfl

/-- Lower perpendicular chord height from `p₀ = r' • x + (1 - r') • x_star` in `V_i(Ω, s)`. -/
noncomputable def chordLowerHeight : ℝ :=
  sSup {h : ℝ | 0 ≤ h ∧ (r' • x + (1 - r') • x_star) -
    h • unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0) + Real.pi / 2) ∈
    Metric.domainVoronoiCell Ω s i}

theorem chordLowerHeight_def : chordLowerHeight Ω x x_star s i r' =
    sSup {h : ℝ | 0 ≤ h ∧ (r' • x + (1 - r') • x_star) -
      h • unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0) + Real.pi / 2) ∈
      Metric.domainVoronoiCell Ω s i} := by rfl

/-- Upper perpendicular-chord exit point on `closure (Metric.domainVoronoiCell Ω s i)`. -/
noncomputable def chordUpperPoint : EuclideanSpace ℝ (Fin 2) :=
  (r' • x + (1 - r') • x_star) + chordUpperHeight Ω x x_star s i r' •
    unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0) + Real.pi / 2)

theorem chordUpperPoint_def : chordUpperPoint Ω x x_star s i r' =
    (r' • x + (1 - r') • x_star) + chordUpperHeight Ω x x_star s i r' •
      unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0) + Real.pi / 2) := by rfl

/-- Lower perpendicular-chord exit point on `closure (Metric.domainVoronoiCell Ω s i)`. -/
noncomputable def chordLowerPoint : EuclideanSpace ℝ (Fin 2) :=
  (r' • x + (1 - r') • x_star) - chordLowerHeight Ω x x_star s i r' •
    unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0) + Real.pi / 2)

theorem chordLowerPoint_def : chordLowerPoint Ω x x_star s i r' =
    (r' • x + (1 - r') • x_star) - chordLowerHeight Ω x x_star s i r' •
      unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0) + Real.pi / 2) := by rfl

/-- Upper half-angle subtended at `x_star` by the perpendicular chord through `p₀`. -/
noncomputable def sourceUpperAngle : ℝ :=
  Real.arctan (chordUpperHeight Ω x x_star s i r' / (dist x x_star * r'))

theorem sourceUpperAngle_def : sourceUpperAngle Ω x x_star s i r' =
    Real.arctan (chordUpperHeight Ω x x_star s i r' / (dist x x_star * r')) := by rfl

/-- Lower half-angle subtended at `x_star` by the perpendicular chord through `p₀`. -/
noncomputable def sourceLowerAngle : ℝ :=
  Real.arctan (chordLowerHeight Ω x x_star s i r' / (dist x x_star * r'))

theorem sourceLowerAngle_def : sourceLowerAngle Ω x x_star s i r' =
    Real.arctan (chordLowerHeight Ω x x_star s i r' / (dist x x_star * r')) := by rfl

/-- Total sector angle subtended at `x_star` by the perpendicular chord through `p₀`. -/
noncomputable def sourceSectorAngle : ℝ :=
  sourceUpperAngle Ω x x_star s i r' + sourceLowerAngle Ω x x_star s i r'

theorem sourceSectorAngle_def : sourceSectorAngle Ω x x_star s i r' =
    sourceUpperAngle Ω x x_star s i r' + sourceLowerAngle Ω x x_star s i r' := by rfl

/-- Upper half-angle subtended at `x` by the perpendicular chord through `p₀`. -/
noncomputable def sensorUpperAngle : ℝ :=
  Real.arctan (chordUpperHeight Ω x x_star s i r' / (dist x x_star * (1 - r')))

theorem sensorUpperAngle_def : sensorUpperAngle Ω x x_star s i r' =
    Real.arctan (chordUpperHeight Ω x x_star s i r' / (dist x x_star * (1 - r'))) := by rfl

/-- Lower half-angle subtended at `x` by the perpendicular chord through `p₀`. -/
noncomputable def sensorLowerAngle : ℝ :=
  Real.arctan (chordLowerHeight Ω x x_star s i r' / (dist x x_star * (1 - r')))

theorem sensorLowerAngle_def : sensorLowerAngle Ω x x_star s i r' =
    Real.arctan (chordLowerHeight Ω x x_star s i r' / (dist x x_star * (1 - r'))) := by rfl

/-- Total sector angle subtended at `x` by the perpendicular chord through `p₀`. -/
noncomputable def sensorSectorAngle : ℝ :=
  sensorUpperAngle Ω x x_star s i r' + sensorLowerAngle Ω x x_star s i r'

theorem sensorSectorAngle_def : sensorSectorAngle Ω x x_star s i r' =
    sensorUpperAngle Ω x x_star s i r' + sensorLowerAngle Ω x x_star s i r' := by rfl

end PerpendicularChordDefs

section PlanarHelpers

private lemma planar_ext_voronoi {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by ext j; fin_cases j <;> assumption

private lemma rot90_unitDir_eq (θ : ℝ) : rot90 (unitDir θ) = unitDir (θ + Real.pi / 2) := by
  rw [← rot90LI_apply, ← planarRot_pi_div_two, planarRot_unitDir, add_comm]

private lemma unitDir_add_eq_smul_add_smul (θ₀ ψ : ℝ) :
    unitDir (θ₀ + ψ) = Real.cos ψ • unitDir θ₀ + Real.sin ψ • unitDir (θ₀ + Real.pi / 2) := by
  rw [add_comm, unitDir_add, planarRot_apply, rot90_unitDir_eq]

private lemma sub_eq_dist_smul_unitDir (x x_star : EuclideanSpace ℝ (Fin 2)) :
    x_star - x =
      dist x x_star • unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0)) := by
  have hnorm : dist x x_star = Real.sqrt ((x_star 0 - x 0) ^ 2 + (x_star 1 - x 1) ^ 2) := by
    rw [dist_comm, ← Real.sqrt_sq dist_nonneg, dist_sq_eq]
  apply planar_ext_voronoi <;> simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    unitDir_apply_zero, unitDir_apply_one, hnorm, Real.norm_mul_cos_arctan2,
    Real.norm_mul_sin_arctan2]

private lemma unitDir_arctan2_rev {x x_star : EuclideanSpace ℝ (Fin 2)} (h : 0 < dist x x_star) :
    unitDir (Real.arctan2 (x 1 - x_star 1) (x 0 - x_star 0)) =
      -unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0)) := by
  have h1 : x - x_star =
      dist x x_star • unitDir (Real.arctan2 (x 1 - x_star 1) (x 0 - x_star 0)) :=
    dist_comm x x_star ▸ sub_eq_dist_smul_unitDir x_star x
  have h2 : x - x_star =
      dist x x_star • (-unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0))) := by
    rw [smul_neg, ← sub_eq_dist_smul_unitDir x x_star]; abel
  exact smul_right_injective _ h.ne' (h1.symm.trans h2)

private lemma unitDir_rev_add_eq_neg_smul_sub_smul {x x_star : EuclideanSpace ℝ (Fin 2)}
    (hdist : 0 < dist x x_star) (ψ : ℝ) :
    unitDir (Real.arctan2 (x 1 - x_star 1) (x 0 - x_star 0) + ψ) =
      -(Real.cos ψ • unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0))) -
        Real.sin ψ •
          unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0) + Real.pi / 2) := by
  rw [add_comm, unitDir_add, unitDir_arctan2_rev hdist, map_neg, planarRot_unitDir, add_comm,
    unitDir_add_eq_smul_add_smul]; module

private lemma basis_expansion_unitDir (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    v = ⟪v, unitDir θ⟫_ℝ • unitDir θ +
      ⟪v, unitDir (θ + Real.pi / 2)⟫_ℝ • unitDir (θ + Real.pi / 2) := by
  simpa only [rot90_unitDir_eq] using eq_inner_smul_add_rot90_of_norm_eq_one (norm_unitDir θ) v

private lemma chordSet_bddAbove_of_bounded {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_bdd : Bornology.IsBounded S) (p₀ w : EuclideanSpace ℝ (Fin 2)) (hw : ‖w‖ = 1) :
    BddAbove {h : ℝ | 0 ≤ h ∧ p₀ + h • w ∈ S} := by
  obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall p₀
  refine ⟨max R 0, fun h ⟨hh0, hhmem⟩ ↦ ?_⟩
  have hnorm : dist (p₀ + h • w) p₀ = h := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh0, hw, mul_one]
  exact (hnorm ▸ Metric.mem_closedBall.mp (hR hhmem)).trans (le_max_left R 0)

private lemma arctan_mem_Ioo_of_pos {z : ℝ} (hz : 0 < z) :
    Real.arctan z ∈ Set.Ioo 0 (Real.pi / 2) :=
  ⟨Real.arctan_pos.mpr hz, Real.arctan_lt_pi_div_two z⟩

private lemma endpoints_mem_closure_domainVoronoiCell
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {x x_star : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) (hx_star : x_star ∈ Ω)
    {N : ℕ} {s : Fin N → EuclideanSpace ℝ (Fin 2)} {i : Fin N} (hsi : s i = x)
    (hle : ∀ j : Fin N, dist x_star x ≤ dist x_star (s j))
    (hlt : ∀ j : Fin N, j < i → dist x_star x < dist x_star (s j)) :
    x ∈ closure (Metric.domainVoronoiCell Ω s i) ∧
      x_star ∈ closure (Metric.domainVoronoiCell Ω s i) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x + t • x_star) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have himg : (fun t : ℝ ↦ (1 - t) • x + t • x_star) '' Set.Ioo (0 : ℝ) 1 ⊆
      Metric.domainVoronoiCell Ω s i := fun _ ⟨_, ht, h⟩ ↦
    h ▸ interior_subset (Metric.openSegment_subset_interior_domainVoronoiCell
      hΩ_open hΩ_conv hx hx_star hsi hle hlt ht)
  have hmem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) := closure_mono himg
    (image_closure_subset_closure_image hcont (Set.mem_image_of_mem _
      (by rwa [closure_Ioo zero_ne_one] : t ∈ closure (Set.Ioo (0 : ℝ) 1))))
  exact ⟨by simpa using hmem 0 ⟨le_rfl, zero_le_one⟩, by simpa using hmem 1 ⟨zero_le_one, le_rfl⟩⟩

private lemma convex_combo_three_mem {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex ℝ K)
    {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)} (hp₁ : p₁ ∈ K) (hp₂ : p₂ ∈ K) (hp₃ : p₃ ∈ K)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    a • p₁ + b • p₂ + c • p₃ ∈ K := by
  by_cases hbc : b + c = 0
  · simpa [show b = 0 by linarith, show c = 0 by linarith, show a = 1 by linarith] using hp₁
  · have hbc_pos : 0 < b + c := lt_of_le_of_ne (add_nonneg hb hc) (Ne.symm hbc)
    have hq := hK hp₂ hp₃ (div_nonneg hb hbc_pos.le) (div_nonneg hc hbc_pos.le)
      (by rw [← add_div, div_self hbc])
    have hcomb : a • p₁ + b • p₂ + c • p₃ =
        a • p₁ + (b + c) • ((b / (b + c)) • p₂ + (c / (b + c)) • p₃) := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc, mul_div_cancel₀ _ hbc, add_assoc]
    exact hcomb ▸ hK hp₁ hq ha hbc_pos.le (by linarith)

private lemma volume_closedBall_inter_closure_eq {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C) :
    volume (Metric.closedBall x₀ r ∩ closure C) = volume (Metric.closedBall x₀ r ∩ C) := by
  refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right _ subset_closure))
  have hsub : Metric.closedBall x₀ r ∩ closure C ⊆ (Metric.closedBall x₀ r ∩ C) ∪ frontier C :=
    fun q ⟨hqB, hqK⟩ ↦ by_cases (fun hqC : q ∈ C ↦ Or.inl ⟨hqB, hqC⟩)
      (fun hqC ↦ Or.inr ⟨hqK, fun hqint ↦ hqC (interior_subset hqint)⟩)
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq
    (by rw [hC.addHaar_frontier volume, add_zero])

private lemma ray_le_sSup_of_mem_closure {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    {p₀ w : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ interior C)
    (hbdd : BddAbove {h : ℝ | 0 ≤ h ∧ p₀ + h • w ∈ C}) {y : ℝ} (hy0 : 0 ≤ y)
    (hy_mem : p₀ + y • w ∈ closure C) : y ≤ sSup {h : ℝ | 0 ≤ h ∧ p₀ + h • w ∈ C} := by
  by_cases hy : y = 0
  · subst hy; exact le_csSup hbdd ⟨le_rfl, by simpa using interior_subset hp₀⟩
  have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  set ε := min (1 / 2 : ℝ) (η / (2 * y))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hη (by positivity))
  have hε1 : 0 ≤ 1 - ε := sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))
  have hint := interior_subset
    (hC.combo_interior_closure_mem_interior hp₀ hy_mem (a := ε) (b := 1 - ε) hε0 hε1 (by ring))
  have hcomb : ε • p₀ + (1 - ε) • (p₀ + y • w) = p₀ + ((1 - ε) * y) • w := by module
  have hle_sup := le_csSup hbdd ⟨mul_nonneg hε1 hy0, hcomb ▸ hint⟩
  have hεy : ε * y ≤ η / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hy0).trans_eq
    (by field_simp [hy_pos.ne'])
  linarith

private lemma sqrt_mul_cos_sin_arctan {ξ η : ℝ} (hξ : 0 < ξ) :
    Real.sqrt (ξ ^ 2 + η ^ 2) * Real.cos (Real.arctan (η / ξ)) = ξ ∧
      Real.sqrt (ξ ^ 2 + η ^ 2) * Real.sin (Real.arctan (η / ξ)) = η := by
  rw [Real.cos_arctan, Real.sin_arctan, show 1 + (η / ξ) ^ 2 = (ξ ^ 2 + η ^ 2) / ξ ^ 2 by
    field_simp [hξ.ne'], Real.sqrt_div (by positivity), Real.sqrt_sq hξ.le]
  have hsqrt_ne : Real.sqrt (ξ ^ 2 + η ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  constructor <;> field_simp [hξ.ne', hsqrt_ne]

private lemma norm_smul_add_smul_unitDir (θ ξ η : ℝ) :
    ‖ξ • unitDir θ + η • unitDir (θ + Real.pi / 2)‖ = Real.sqrt (ξ ^ 2 + η ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← rot90_unitDir_eq, norm_add_sq_real, norm_smul, norm_smul,
    norm_rot90, norm_unitDir, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, real_inner_smul_left, real_inner_smul_right, inner_self_rot90]; ring_nf

private lemma mem_annularSector_of_perp_bounds
    {c p : EuclideanSpace ℝ (Fin 2)} {R θ d h_lo h_up : ℝ}
    (hpR : dist p c ≤ R) (hd : 0 < d) (hh_lo : 0 < h_lo) (hh_up : 0 < h_up)
    (hξ : 0 < ⟪p - c, unitDir θ⟫_ℝ)
    (hlo_mul : -(⟪p - c, unitDir θ⟫_ℝ * h_lo) ≤ d * ⟪p - c, unitDir (θ + Real.pi / 2)⟫_ℝ)
    (hup_mul : d * ⟪p - c, unitDir (θ + Real.pi / 2)⟫_ℝ ≤ ⟪p - c, unitDir θ⟫_ℝ * h_up) :
    p ∈ annularSector c 0 R (θ + (Real.arctan (h_up / d) - Real.arctan (h_lo / d)) / 2)
      (Real.arctan (h_up / d) + Real.arctan (h_lo / d)) := by
  set ξ := ⟪p - c, unitDir θ⟫_ℝ; set η := ⟪p - c, unitDir (θ + Real.pi / 2)⟫_ℝ
  set ψ := Real.arctan (η / ξ)
  have hψ_lo : -Real.arctan (h_lo / d) ≤ ψ := Real.arctan_neg (h_lo / d) ▸
    Real.arctan_mono (by rw [← neg_div, div_le_div_iff₀ hd hξ]; linarith)
  have hψ_up : ψ ≤ Real.arctan (h_up / d) :=
    Real.arctan_mono (by rw [div_le_div_iff₀ hξ hd]; linarith)
  have hα_lo := arctan_mem_Ioo_of_pos (div_pos hh_lo hd)
  have hα_up := arctan_mem_Ioo_of_pos (div_pos hh_up hd)
  have hpc_exp := basis_expansion_unitDir θ (p - c)
  have hρ_eq : dist p c = Real.sqrt (ξ ^ 2 + η ^ 2) := by
    rw [dist_eq_norm, hpc_exp, norm_smul_add_smul_unitDir]
  obtain ⟨hcos_eq, hsin_eq⟩ := sqrt_mul_cos_sin_arctan hξ
  have hp_polar : p = c + dist p c • unitDir (θ + ψ) := by
    rw [hρ_eq, unitDir_add_eq_smul_add_smul θ ψ, smul_add, smul_smul, smul_smul, hcos_eq,
      hsin_eq, ← hpc_exp, add_sub_cancel]
  rw [mem_annularSector_iff_polar le_rfl (by linarith [hα_up.1, hα_lo.1])
    (by linarith [hα_up.2, hα_lo.2, Real.pi_pos])]
  exact ⟨dist p c, ⟨dist_nonneg, hpR⟩, θ + ψ, ⟨by linarith, by linarith⟩, hp_polar⟩

private lemma mem_sector_of_proj_ge {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex ℝ K)
    {c p p₀ : EuclideanSpace ℝ (Fin 2)} (hc : c ∈ K) (hp : p ∈ K) {R θ d h_lo h_up : ℝ}
    (hpR : dist p c ≤ R) (hd : 0 < d) (hh_lo : 0 < h_lo) (hh_up : 0 < h_up)
    (hp₀ : p₀ - c = d • unitDir θ)
    (hbnd : ∀ y : ℝ, p₀ + y • unitDir (θ + Real.pi / 2) ∈ K → -h_lo ≤ y ∧ y ≤ h_up)
    (hxi : d ≤ ⟪p - c, unitDir θ⟫_ℝ) :
    p ∈ annularSector c 0 R (θ + (Real.arctan (h_up / d) - Real.arctan (h_lo / d)) / 2)
      (Real.arctan (h_up / d) + Real.arctan (h_lo / d)) := by
  set ξ := ⟪p - c, unitDir θ⟫_ℝ; set η := ⟪p - c, unitDir (θ + Real.pi / 2)⟫_ℝ
  have hξ : 0 < ξ := lt_of_lt_of_le hd hxi
  set lam := d / ξ
  have hlam0 : 0 < lam := div_pos hd hξ
  have hlam1 : lam ≤ 1 := (div_le_one hξ).mpr hxi
  have hq_eq : (1 - lam) • c + lam • p = p₀ + (lam * η) • unitDir (θ + Real.pi / 2) := by
    rw [show (1 - lam) • c + lam • p = c + lam • (p - c) by module,
      basis_expansion_unitDir θ (p - c), smul_add, smul_smul, smul_smul,
      div_mul_cancel₀ d hξ.ne', ← hp₀]; module
  obtain ⟨hlo_le, hup_ge⟩ := hbnd (lam * η) (hq_eq ▸ hK hc hp (by linarith) hlam0.le (by ring))
  have hlam_eta : (lam * η) * ξ = d * η := by simp only [lam]; field_simp
  exact mem_annularSector_of_perp_bounds hpR hd hh_lo hh_up hξ
    (by linarith [mul_le_mul_of_nonneg_right hlo_le hξ.le])
    (by linarith [mul_le_mul_of_nonneg_right hup_ge hξ.le])
end PlanarHelpers

section ChordExitBounds

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
  (hΩ_bdd : Bornology.IsBounded Ω) {x x_star : EuclideanSpace ℝ (Fin 2)}
  (hx : x ∈ Ω) (hx_star : x_star ∈ Ω)
  {N : ℕ} {s : Fin N → EuclideanSpace ℝ (Fin 2)} {i : Fin N} (hsi : s i = x)
  (hle : ∀ j : Fin N, dist x_star x ≤ dist x_star (s j))
  (hlt : ∀ j : Fin N, j < i → dist x_star x < dist x_star (s j))
  {r' : ℝ} (hr' : r' ∈ Set.Ioo (0 : ℝ) 1)
include hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr'

private lemma chordRay_pos_and_mem_closure {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1) :
    let p₀ := r' • x + (1 - r') • x_star
    0 < sSup {h : ℝ | 0 ≤ h ∧ p₀ + h • w ∈ Metric.domainVoronoiCell Ω s i} ∧
      p₀ + sSup {h : ℝ | 0 ≤ h ∧ p₀ + h • w ∈ Metric.domainVoronoiCell Ω s i} • w ∈
        closure (Metric.domainVoronoiCell Ω s i) := by
  intro p₀
  have hp₀_int : p₀ ∈ interior (Metric.domainVoronoiCell Ω s i) :=
    (show p₀ = (1 - (1 - r')) • x + (1 - r') • x_star by simp only [p₀]; module) ▸
      Metric.openSegment_subset_interior_domainVoronoiCell hΩ_open hΩ_conv hx hx_star hsi
        hle hlt ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
  have hbdd := chordSet_bddAbove_of_bounded
    (hΩ_bdd.subset (Metric.domainVoronoiCell_subset_domain Ω s i)) p₀ w hw
  let S : Set ℝ := {h : ℝ | 0 ≤ h ∧ p₀ + h • w ∈ Metric.domainVoronoiCell Ω s i}
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀_int)
  have hhalf : δ / 2 ∈ S := ⟨by positivity, hδ_ball (Metric.mem_ball.mpr (by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), hw,
      mul_one]; linarith))⟩
  have hSne : S.Nonempty := ⟨0, le_rfl, by simpa using interior_subset hp₀_int⟩
  have hcont : Continuous (fun h : ℝ ↦ p₀ + h • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have himg : (fun h : ℝ ↦ p₀ + h • w) '' S ⊆ Metric.domainVoronoiCell Ω s i :=
    fun _ ⟨_, hh, h⟩ ↦ h ▸ hh.2
  exact ⟨lt_of_lt_of_le (by positivity) (le_csSup hbdd hhalf),
    closure_mono himg (image_closure_subset_closure_image hcont
      (Set.mem_image_of_mem _ (csSup_mem_closure hSne hbdd)))⟩

/-- `chordUpperHeight Ω x x_star s i r'` is strictly positive. -/
theorem chordUpperHeight_pos : 0 < chordUpperHeight Ω x x_star s i r' := by
  exact (chordRay_pos_and_mem_closure hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr'
    (norm_unitDir _)).1

/-- `chordLowerHeight Ω x x_star s i r'` is strictly positive. -/
theorem chordLowerHeight_pos : 0 < chordLowerHeight Ω x x_star s i r' := by
  simpa only [chordLowerHeight_def, smul_neg, ← sub_eq_add_neg] using
    (chordRay_pos_and_mem_closure hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr'
      (w := -unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0) + Real.pi / 2))
      (by rw [norm_neg, norm_unitDir])).1

/-- The upper chord exit point lies in `closure (Metric.domainVoronoiCell Ω s i)`. -/
theorem chordUpperPoint_mem_closure :
    chordUpperPoint Ω x x_star s i r' ∈ closure (Metric.domainVoronoiCell Ω s i) := by
  exact (chordRay_pos_and_mem_closure hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr'
    (norm_unitDir _)).2

/-- The lower chord exit point lies in `closure (Metric.domainVoronoiCell Ω s i)`. -/
theorem chordLowerPoint_mem_closure :
    chordLowerPoint Ω x x_star s i r' ∈ closure (Metric.domainVoronoiCell Ω s i) := by
  simpa only [chordLowerPoint_def, chordLowerHeight_def, smul_neg, ← sub_eq_add_neg] using
    (chordRay_pos_and_mem_closure hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr'
      (w := -unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0) + Real.pi / 2))
      (by rw [norm_neg, norm_unitDir])).2

private lemma chord_perp_bounds_of_mem_closure {y : ℝ}
    (hy_mem : (r' • x + (1 - r') • x_star) +
      y • unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0) + Real.pi / 2) ∈
      closure (Metric.domainVoronoiCell Ω s i)) :
    -chordLowerHeight Ω x x_star s i r' ≤ y ∧ y ≤ chordUpperHeight Ω x x_star s i r' := by
  set u_perp := unitDir (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0) + Real.pi / 2)
  set p₀ := r' • x + (1 - r') • x_star
  set C := Metric.domainVoronoiCell Ω s i
  have hp₀_int : p₀ ∈ interior C :=
    (show p₀ = (1 - (1 - r')) • x + (1 - r') • x_star by simp only [p₀]; module) ▸
      Metric.openSegment_subset_interior_domainVoronoiCell hΩ_open hΩ_conv hx hx_star hsi
        hle hlt ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
  have hC_conv := Metric.convex_domainVoronoiCell hΩ_conv s i
  have hC_bdd := hΩ_bdd.subset (Metric.domainVoronoiCell_subset_domain Ω s i)
  have hh_up := chordUpperHeight_pos hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr'
  have hh_lo := chordLowerHeight_pos hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr'
  by_cases hy0 : 0 ≤ y
  · exact ⟨by linarith, ray_le_sSup_of_mem_closure hC_conv hp₀_int
      (chordSet_bddAbove_of_bounded hC_bdd p₀ u_perp (norm_unitDir _)) hy0 hy_mem⟩
  · refine ⟨?_, by linarith⟩
    have hset_eq : {h : ℝ | 0 ≤ h ∧ p₀ + h • (-u_perp) ∈ C} =
        {h : ℝ | 0 ≤ h ∧ p₀ - h • u_perp ∈ C} := by
      ext h; simp only [Set.mem_ofPred_eq, smul_neg, sub_eq_add_neg]
    have hle_lo : -y ≤ chordLowerHeight Ω x x_star s i r' := by
      rw [chordLowerHeight_def, ← hset_eq]
      exact ray_le_sSup_of_mem_closure hC_conv hp₀_int
        (chordSet_bddAbove_of_bounded hC_bdd p₀ (-u_perp) (by rw [norm_neg, norm_unitDir]))
        (by linarith) (by simpa [smul_neg, neg_smul] using hy_mem)
    linarith

end ChordExitBounds

section SectorBounds

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
  (hΩ_bdd : Bornology.IsBounded Ω) {x x_star : EuclideanSpace ℝ (Fin 2)}
  (hx : x ∈ Ω) (hx_star : x_star ∈ Ω)
  {N : ℕ} {s : Fin N → EuclideanSpace ℝ (Fin 2)} {i : Fin N} (hsi : s i = x)
  (hdist : 0 < dist x x_star) (hle : ∀ j : Fin N, dist x_star x ≤ dist x_star (s j))
  (hlt : ∀ j : Fin N, j < i → dist x_star x < dist x_star (s j))
  {r' : ℝ} (hr' : r' ∈ Set.Ioo (0 : ℝ) 1)
include hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'

/-- `sourceUpperAngle Ω x x_star s i r' ∈ (0, π / 2)`. -/
theorem sourceUpperAngle_mem_Ioo :
    sourceUpperAngle Ω x x_star s i r' ∈ Set.Ioo 0 (Real.pi / 2) := by
  exact arctan_mem_Ioo_of_pos (div_pos
    (chordUpperHeight_pos hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr')
    (mul_pos hdist hr'.1))

/-- `sourceLowerAngle Ω x x_star s i r' ∈ (0, π / 2)`. -/
theorem sourceLowerAngle_mem_Ioo :
    sourceLowerAngle Ω x x_star s i r' ∈ Set.Ioo 0 (Real.pi / 2) := by
  exact arctan_mem_Ioo_of_pos (div_pos
    (chordLowerHeight_pos hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr')
    (mul_pos hdist hr'.1))

/-- `sensorUpperAngle Ω x x_star s i r' ∈ (0, π / 2)`. -/
theorem sensorUpperAngle_mem_Ioo :
    sensorUpperAngle Ω x x_star s i r' ∈ Set.Ioo 0 (Real.pi / 2) := by
  exact arctan_mem_Ioo_of_pos (div_pos
    (chordUpperHeight_pos hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr')
    (mul_pos hdist (by linarith [hr'.2])))

/-- `sensorLowerAngle Ω x x_star s i r' ∈ (0, π / 2)`. -/
theorem sensorLowerAngle_mem_Ioo :
    sensorLowerAngle Ω x x_star s i r' ∈ Set.Ioo 0 (Real.pi / 2) := by
  exact arctan_mem_Ioo_of_pos (div_pos
    (chordLowerHeight_pos hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr')
    (mul_pos hdist (by linarith [hr'.2])))

/-- `sourceSectorAngle Ω x x_star s i r' ∈ (0, π)`. -/
theorem sourceSectorAngle_mem_Ioo :
    sourceSectorAngle Ω x x_star s i r' ∈ Set.Ioo 0 Real.pi := by
  have hu := sourceUpperAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  have hl := sourceLowerAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  rw [sourceSectorAngle_def]; exact ⟨by linarith [hu.1, hl.1], by linarith [hu.2, hl.2]⟩

/-- `sensorSectorAngle Ω x x_star s i r' ∈ (0, π)`. -/
theorem sensorSectorAngle_mem_Ioo :
    sensorSectorAngle Ω x x_star s i r' ∈ Set.Ioo 0 Real.pi := by
  have hu := sensorUpperAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  have hl := sensorLowerAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  rw [sensorSectorAngle_def]; exact ⟨by linarith [hu.1, hl.1], by linarith [hu.2, hl.2]⟩

/-- **Disk-sector lower bound**: the disk sector at `x_star` of radius `dist x x_star * r'` and
aperture `sourceSectorAngle` lies in `closedBall x_star (m * r') ∩ closure V_i(Ω, s)`. -/
theorem annularSector_subset_closedBall_inter_closure_domainVoronoiCell :
    annularSector x_star 0 (dist x x_star * r')
      (Real.arctan2 (x 1 - x_star 1) (x 0 - x_star 0) +
        (sourceLowerAngle Ω x x_star s i r' - sourceUpperAngle Ω x x_star s i r') / 2)
      (sourceSectorAngle Ω x x_star s i r') ⊆
      Metric.closedBall x_star (dist x x_star * r') ∩
        closure (Metric.domainVoronoiCell Ω s i) := by
  set m := dist x x_star; set h_up := chordUpperHeight Ω x x_star s i r'
  set h_lo := chordLowerHeight Ω x x_star s i r'
  set θ₀ := Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0)
  set θ₁ := Real.arctan2 (x 1 - x_star 1) (x 0 - x_star 0)
  set u := unitDir θ₀; set u_perp := unitDir (θ₀ + Real.pi / 2)
  have hh_up_pos := chordUpperHeight_pos hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr'
  have hh_lo_pos := chordLowerHeight_pos hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr'
  have hα_u := sourceUpperAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  have hα_l := sourceLowerAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  have hθ_mem := sourceSectorAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  intro p hp
  refine ⟨annularSector_subset_closedBall _ _ _ _ _ hp, ?_⟩
  obtain ⟨ρ, hρ, φ, hφ, rfl⟩ := (mem_annularSector_iff_polar le_rfl hθ_mem.1.le
    (by linarith [hθ_mem.2, Real.pi_pos])).mp hp
  set ψ := φ - θ₁
  have hdef := sourceSectorAngle_def Ω x x_star s i r'
  have hψ_lo : -sourceUpperAngle Ω x x_star s i r' ≤ ψ := by linarith [hφ.1]
  have hψ_hi : ψ ≤ sourceLowerAngle Ω x x_star s i r' := by linarith [hφ.2]
  have hψ_Ioo : ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hα_u.2], by linarith [hα_l.2]⟩
  have hcos_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ_Ioo
  have htan_lo : -(h_up / (m * r')) ≤ Real.tan ψ := by
    have htan_u : Real.tan (-sourceUpperAngle Ω x x_star s i r') = -(h_up / (m * r')) := by
      rw [Real.tan_neg, sourceUpperAngle_def, Real.tan_arctan]
    exact htan_u ▸ Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [hα_u.2], by linarith [hα_u.1, Real.pi_pos]⟩ hψ_Ioo hψ_lo
  have htan_hi : Real.tan ψ ≤ h_lo / (m * r') := by
    have htan_l : Real.tan (sourceLowerAngle Ω x x_star s i r') = h_lo / (m * r') := by
      rw [sourceLowerAngle_def, Real.tan_arctan]
    exact htan_l ▸ Real.strictMonoOn_tan.monotoneOn
      hψ_Ioo ⟨by linarith [hα_l.1, Real.pi_pos], hα_l.2⟩ hψ_hi
  have hmr_pos : 0 < m * r' := mul_pos hdist hr'.1
  have hhsum_ne : h_up + h_lo ≠ 0 := by linarith
  have hdenom_pos : 0 < m * r' * (h_up + h_lo) := mul_pos hmr_pos (by linarith)
  set a : ℝ := 1 - ρ * Real.cos ψ / (m * r')
  set b : ℝ := (ρ * Real.cos ψ * h_lo - ρ * Real.sin ψ * (m * r')) / (m * r' * (h_up + h_lo))
  set c : ℝ := (ρ * Real.cos ψ * h_up + ρ * Real.sin ψ * (m * r')) / (m * r' * (h_up + h_lo))
  have ha_nn : 0 ≤ a := sub_nonneg.mpr ((div_le_one hmr_pos).mpr
    ((mul_le_mul hρ.2 (Real.cos_le_one ψ) hcos_pos.le hmr_pos.le).trans_eq (mul_one _)))
  rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcos_pos hmr_pos] at htan_hi
  rw [Real.tan_eq_sin_div_cos, ← neg_div, div_le_div_iff₀ hmr_pos hcos_pos] at htan_lo
  have hb_nn : 0 ≤ b := div_nonneg (by nlinarith [hρ.1, htan_hi]) hdenom_pos.le
  have hc_nn : 0 ≤ c := div_nonneg (by nlinarith [hρ.1, htan_lo]) hdenom_pos.le
  have habc : a + b + c = 1 := by
    simp only [a, b, c]; field_simp [hdist.ne', hr'.1.ne', hhsum_ne]; ring
  have hp₀_sub : (r' • x + (1 - r') • x_star) - x_star = -(m * r') • u := by
    rw [show (r' • x + (1 - r') • x_star) - x_star = -(r' • (x_star - x)) by module,
      sub_eq_dist_smul_unitDir x x_star, smul_smul, mul_comm r' m, neg_smul]
  have hp_eq : x_star + ρ • unitDir φ = a • x_star + b • chordUpperPoint Ω x x_star s i r' +
      c • chordLowerPoint Ω x x_star s i r' := by
    have hunit : unitDir φ = -(Real.cos ψ • u) - Real.sin ψ • u_perp := by
      rw [show φ = θ₁ + ψ by ring]; exact unitDir_rev_add_eq_neg_smul_sub_smul hdist ψ
    have hqup : chordUpperPoint Ω x x_star s i r' - x_star =
        -(m * r') • u + h_up • u_perp := by
      rw [chordUpperPoint_def, add_sub_right_comm, hp₀_sub]
    have hqlo : chordLowerPoint Ω x x_star s i r' - x_star =
        -(m * r') • u - h_lo • u_perp := by
      rw [chordLowerPoint_def, sub_right_comm, hp₀_sub]
    have hsum : a • x_star + b • chordUpperPoint Ω x x_star s i r' +
        c • chordLowerPoint Ω x x_star s i r' - (a + b + c) • x_star =
        b • (chordUpperPoint Ω x x_star s i r' - x_star) +
          c • (chordLowerPoint Ω x x_star s i r' - x_star) := by module
    rw [habc, one_smul, hqup, hqlo] at hsum; rw [eq_comm, ← sub_eq_iff_eq_add', hsum, hunit]
    have hu_c : -(b * (m * r')) - c * (m * r') = -(ρ * Real.cos ψ) := by
      simp only [b, c]; field_simp [hdist.ne', hr'.1.ne', hhsum_ne]; ring
    have hup_c : b * h_up - c * h_lo = -(ρ * Real.sin ψ) := by
      simp only [b, c]; field_simp [hdist.ne', hr'.1.ne', hhsum_ne]; ring
    calc b • (-(m * r') • u + h_up • u_perp) + c • (-(m * r') • u - h_lo • u_perp)
        = (-(b * (m * r')) - c * (m * r')) • u + (b * h_up - c * h_lo) • u_perp := by module
      _ = ρ • (-(Real.cos ψ • u) - Real.sin ψ • u_perp) := by rw [hu_c, hup_c]; module
  exact hp_eq ▸ convex_combo_three_mem (Metric.convex_domainVoronoiCell hΩ_conv s i).closure
    (endpoints_mem_closure_domainVoronoiCell hΩ_open hΩ_conv hx hx_star hsi hle hlt).2
    (chordUpperPoint_mem_closure hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr')
    (chordLowerPoint_mem_closure hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr')
    ha_nn hb_nn hc_nn habc

/-- **Sub-radius disk-sector lower bound**: for any `ρ_sub ≤ dist x x_star * r'`, the disk sector
at `x_star` of outer radius `ρ_sub` lies in `closedBall x_star ρ_sub ∩ closure V_i(Ω, s)`. -/
theorem annularSector_subradius_subset_closedBall_inter_closure_domainVoronoiCell
    {ρ_sub : ℝ} (hρ : ρ_sub ≤ dist x x_star * r') :
    annularSector x_star 0 ρ_sub
      (Real.arctan2 (x 1 - x_star 1) (x 0 - x_star 0) +
        (sourceLowerAngle Ω x x_star s i r' - sourceUpperAngle Ω x x_star s i r') / 2)
      (sourceSectorAngle Ω x x_star s i r') ⊆
      Metric.closedBall x_star ρ_sub ∩ closure (Metric.domainVoronoiCell Ω s i) := by
  intro p hp
  exact ⟨annularSector_subset_closedBall _ _ _ _ _ hp,
    (annularSector_subset_closedBall_inter_closure_domainVoronoiCell
      hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
      (annularSector_mono_outerRadius _ _ _ _ hρ hp)).2⟩

/-- **Area lower bound on `closedBall x_star (dist x x_star * r') ∩ domainVoronoiCell Ω s i`**. -/
theorem sourceSectorAngle_mul_sq_le_measureReal :
    (sourceSectorAngle Ω x x_star s i r' / 2) * (dist x x_star * r') ^ 2 ≤
      volume.real
        (Metric.closedBall x_star (dist x x_star * r') ∩ Metric.domainVoronoiCell Ω s i) := by
  have hθ := sourceSectorAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  have hsub := annularSector_subset_closedBall_inter_closure_domainVoronoiCell
    hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  have hfin : volume (Metric.closedBall x_star (dist x x_star * r') ∩
      closure (Metric.domainVoronoiCell Ω s i)) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
      (measure_mono Set.inter_subset_left)
  have harea_eq : volume.real (Metric.closedBall x_star (dist x x_star * r') ∩
      closure (Metric.domainVoronoiCell Ω s i)) =
      volume.real
        (Metric.closedBall x_star (dist x x_star * r') ∩ Metric.domainVoronoiCell Ω s i) := by
    simp only [measureReal_def,
      volume_closedBall_inter_closure_eq (Metric.convex_domainVoronoiCell hΩ_conv s i)]
  rw [← measureReal_annularSector_zero x_star (mul_nonneg dist_nonneg hr'.1.le) hθ.1.le
    (by linarith [hθ.2, Real.pi_pos]), ← harea_eq]
  exact measureReal_mono hsub hfin

/-- **Voronoi cell sector-union cover**: when `Metric.diam Ω ≤ R`, the domain Voronoi cell lies in
the union of the radius-`R` sensor and source sectors. -/
theorem domainVoronoiCell_subset_union_annularSector {R : ℝ} (hΩ_diam : Metric.diam Ω ≤ R) :
    Metric.domainVoronoiCell Ω s i ⊆
      annularSector x 0 R
        (Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0) +
          (sensorUpperAngle Ω x x_star s i r' - sensorLowerAngle Ω x x_star s i r') / 2)
        (sensorSectorAngle Ω x x_star s i r') ∪
      annularSector x_star 0 R
        (Real.arctan2 (x 1 - x_star 1) (x 0 - x_star 0) +
          (sourceLowerAngle Ω x x_star s i r' - sourceUpperAngle Ω x x_star s i r') / 2)
        (sourceSectorAngle Ω x x_star s i r') := by
  set m := dist x x_star; set h_up := chordUpperHeight Ω x x_star s i r'
  set h_lo := chordLowerHeight Ω x x_star s i r'
  set θ₀ := Real.arctan2 (x_star 1 - x 1) (x_star 0 - x 0)
  set θ₁ := Real.arctan2 (x 1 - x_star 1) (x 0 - x_star 0)
  set p₀ := r' • x + (1 - r') • x_star; set K := closure (Metric.domainVoronoiCell Ω s i)
  have hh_up := chordUpperHeight_pos hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr'
  have hh_lo := chordLowerHeight_pos hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr'
  have hK_conv : Convex ℝ K := (Metric.convex_domainVoronoiCell hΩ_conv s i).closure
  obtain ⟨hx_K, hx_star_K⟩ :=
    endpoints_mem_closure_domainVoronoiCell hΩ_open hΩ_conv hx hx_star hsi hle hlt
  intro p hp
  have hpΩ : p ∈ Ω := (Metric.mem_domainVoronoiCell_iff.mp hp).1
  have hp_K : p ∈ K := subset_closure hp
  by_cases hxi : m * (1 - r') ≤ ⟪p - x, unitDir θ₀⟫_ℝ
  · refine Or.inl (mem_sector_of_proj_ge (p₀ := p₀) hK_conv hx_K hp_K
      ((Metric.dist_le_diam_of_mem hΩ_bdd hpΩ hx).trans hΩ_diam)
      (mul_pos hdist (by linarith [hr'.2])) hh_lo hh_up ?_ ?_ hxi)
    · rw [show p₀ - x = (1 - r') • (x_star - x) by simp only [p₀]; module,
        sub_eq_dist_smul_unitDir x x_star, smul_smul, mul_comm]
    · exact fun _ hy ↦ chord_perp_bounds_of_mem_closure
        hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr' hy
  · refine Or.inr ?_
    have hp₀_xs : p₀ - x_star = (m * r') • unitDir θ₁ := by
      rw [show p₀ - x_star = -(r' • (x_star - x)) by simp only [p₀]; module,
        sub_eq_dist_smul_unitDir x x_star, unitDir_arctan2_rev hdist, smul_smul, mul_comm,
        smul_neg]
    have hxi' : m * r' ≤ ⟪p - x_star, unitDir θ₁⟫_ℝ := by
      rw [show p - x_star = (p - x) - (x_star - x) by module, sub_eq_dist_smul_unitDir x x_star,
        unitDir_arctan2_rev hdist, inner_neg_right, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_unitDir]; linarith
    have hperp_rev : unitDir (θ₁ + Real.pi / 2) = -unitDir (θ₀ + Real.pi / 2) := by
      rw [← rot90_unitDir_eq, unitDir_arctan2_rev hdist, rot90_neg, rot90_unitDir_eq]
    have hsec := mem_sector_of_proj_ge (p₀ := p₀) hK_conv hx_star_K hp_K
      ((Metric.dist_le_diam_of_mem hΩ_bdd hpΩ hx_star).trans hΩ_diam)
      (mul_pos hdist hr'.1) hh_up hh_lo hp₀_xs (fun y hy ↦ by
        rw [hperp_rev, smul_neg, ← neg_smul] at hy
        obtain ⟨h1, h2⟩ := chord_perp_bounds_of_mem_closure
          hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hle hlt hr' hy
        exact ⟨by linarith, by linarith⟩) hxi'
    convert hsec using 2
    · rw [sourceUpperAngle_def, sourceLowerAngle_def]
    · rw [sourceSectorAngle_def, sourceUpperAngle_def, sourceLowerAngle_def, add_comm]

/-- **Voronoi cell area upper bound**: when `Metric.diam Ω ≤ R` (`0 ≤ R`),
`volume.real (Metric.domainVoronoiCell Ω s i) ≤
(R ^ 2 / 2) * (sensorSectorAngle + sourceSectorAngle)`. -/
theorem measureReal_domainVoronoiCell_le {R : ℝ} (hR0 : 0 ≤ R) (hΩ_diam : Metric.diam Ω ≤ R) :
    volume.real (Metric.domainVoronoiCell Ω s i) ≤ (R ^ 2 / 2) *
      (sensorSectorAngle Ω x x_star s i r' + sourceSectorAngle Ω x x_star s i r') := by
  have hθ_sn := sensorSectorAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  have hθ_sr := sourceSectorAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  have hsub := domainVoronoiCell_subset_union_annularSector
    hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr' hΩ_diam
  have hmono := (measureReal_mono (μ := volume) hsub (((isCompact_annularSector _ _ _ _ _).union
    (isCompact_annularSector _ _ _ _ _)).measure_lt_top.ne)).trans (measureReal_union_le _ _)
  rw [measureReal_annularSector_zero x hR0 hθ_sn.1.le (by linarith [hθ_sn.2, Real.pi_pos]),
    measureReal_annularSector_zero x_star hR0 hθ_sr.1.le (by linarith [hθ_sr.2, Real.pi_pos])]
      at hmono
  linarith

end SectorBounds

section ConcreteWitness

/-- Open disk of radius `2` centered at the origin in `ℝ²` for the concrete witness. -/
noncomputable def diskWitnessDomain : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2

theorem diskWitnessDomain_def : diskWitnessDomain = Metric.ball 0 2 := by rfl

@[simp, grind =]
theorem mem_diskWitnessDomain_iff {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ diskWitnessDomain ↔ ‖q‖ < 2 := by simp [diskWitnessDomain_def]

/-- Two-site configuration `![planarPoint (-3) 0, planarPoint 0 0]` in `ℝ²`. -/
noncomputable def diskWitnessSites : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![planarPoint (-3) 0, planarPoint 0 0]

theorem diskWitnessSites_def :
    diskWitnessSites = ![planarPoint (-3) 0, planarPoint 0 0] := by rfl

@[simp, grind =]
theorem diskWitnessSites_zero : diskWitnessSites 0 = planarPoint (-3) 0 := by rfl

@[simp, grind =]
theorem diskWitnessSites_one : diskWitnessSites 1 = planarPoint 0 0 := by rfl

private lemma dist_planarPoint_sq (a b c d : ℝ) :
    dist (planarPoint a b) (planarPoint c d) ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  simp [dist_sq_eq]

private lemma diskWitness_raySet_eq (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    {h : ℝ | 0 ≤ h ∧ planarPoint (1 / 2) 0 + (sgn * h) • planarPoint 0 1 ∈
      Metric.domainVoronoiCell diskWitnessDomain diskWitnessSites 1} =
      Set.Ico 0 (Real.sqrt 15 / 2) := by
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) = planarPoint 0 0 :=
    planar_ext_voronoi (by simp) (by simp)
  have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  ext h
  have hpt : planarPoint (1 / 2) 0 + (sgn * h) • planarPoint 0 1 =
      planarPoint (1 / 2) (sgn * h) := planar_ext_voronoi (by simp) (by simp)
  rw [Set.mem_ofPred_eq, hpt, Metric.mem_domainVoronoiCell_dist_iff, diskWitnessDomain_def,
    diskWitnessSites_def, Metric.mem_ball, hzero, Set.mem_Ico]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, show ∀ j : Fin 2, j < 1 ↔ j = 0 by decide,
    ← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← sq_lt_sq₀ dist_nonneg dist_nonneg,
    ← sq_le_sq₀ dist_nonneg dist_nonneg, dist_planarPoint_sq,
    show (sgn * h - 0) ^ 2 = h ^ 2 by rw [sub_zero, mul_pow, hsgn, one_mul]]
  exact ⟨fun ⟨hh0, hlt4, _, _⟩ ↦ ⟨hh0, by nlinarith [Real.sqrt_nonneg 15]⟩,
    fun ⟨hh0, _⟩ ↦ ⟨hh0, by nlinarith [Real.sqrt_nonneg 15], ⟨by linarith, le_rfl⟩,
      fun _ ↦ by linarith, fun hc ↦ absurd hc (by decide)⟩⟩

private lemma diskWitness_chordHeight_eq :
    chordUpperHeight diskWitnessDomain (planarPoint 0 0) (planarPoint 1 0)
        diskWitnessSites 1 (1 / 2) = Real.sqrt 15 / 2 ∧
      chordLowerHeight diskWitnessDomain (planarPoint 0 0) (planarPoint 1 0)
        diskWitnessSites 1 (1 / 2) = Real.sqrt 15 / 2 := by
  have hatan0 : Real.arctan2 ((planarPoint 1 0) 1 - (planarPoint 0 0) 1)
      ((planarPoint 1 0) 0 - (planarPoint 0 0) 0) = 0 := by simp [Real.arctan2_of_pos zero_lt_one]
  have hu_perp : unitDir (0 + Real.pi / 2) = planarPoint 0 1 := by
    rw [zero_add, unitDir_pi_div_two]
  have hp₀ : (1 / 2 : ℝ) • planarPoint 0 0 + (1 - (1 / 2 : ℝ)) • planarPoint 1 0 =
      planarPoint (1 / 2) 0 := by (apply planar_ext_voronoi <;> simp); norm_num
  have hup := diskWitness_raySet_eq 1 (by norm_num)
  have hlo := diskWitness_raySet_eq (-1) (by norm_num)
  simp only [one_mul, neg_one_mul, neg_smul, ← sub_eq_add_neg] at hup hlo
  rw [chordUpperHeight_def, chordLowerHeight_def]; simp only [hatan0, hu_perp, hp₀]
  rw [hup, hlo, csSup_Ico (by positivity : (0 : ℝ) < Real.sqrt 15 / 2)]; exact ⟨rfl, rfl⟩

/-- On the concrete 2D disk witness, `chordUpperHeight = √15 / 2`. -/
theorem diskWitness_chordUpperHeight :
    chordUpperHeight diskWitnessDomain (planarPoint 0 0) (planarPoint 1 0)
      diskWitnessSites 1 (1 / 2) = Real.sqrt 15 / 2 := by exact diskWitness_chordHeight_eq.1

/-- On the concrete 2D disk witness, `chordLowerHeight = √15 / 2`. -/
theorem diskWitness_chordLowerHeight :
    chordLowerHeight diskWitnessDomain (planarPoint 0 0) (planarPoint 1 0)
      diskWitnessSites 1 (1 / 2) = Real.sqrt 15 / 2 := by exact diskWitness_chordHeight_eq.2

private lemma diskWitness_dist_eq_one : dist (planarPoint 0 0) (planarPoint 1 0) = 1 := by
  rw [← Real.sqrt_sq dist_nonneg, dist_planarPoint_sq]; norm_num

private lemma diskWitness_setup :
    IsOpen diskWitnessDomain ∧ Convex ℝ diskWitnessDomain ∧
      Bornology.IsBounded diskWitnessDomain ∧
      planarPoint 0 0 ∈ diskWitnessDomain ∧ planarPoint 1 0 ∈ diskWitnessDomain ∧
      (∀ j : Fin 2, dist (planarPoint 1 0) (planarPoint 0 0) ≤
        dist (planarPoint 1 0) (diskWitnessSites j)) ∧
      (∀ j : Fin 2, j < 1 → dist (planarPoint 1 0) (planarPoint 0 0) <
        dist (planarPoint 1 0) (diskWitnessSites j)) ∧
      Metric.diam diskWitnessDomain ≤ 4 := by
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) = planarPoint 0 0 :=
    planar_ext_voronoi (by simp) (by simp)
  refine ⟨diskWitnessDomain_def ▸ Metric.isOpen_ball, diskWitnessDomain_def ▸ convex_ball 0 2,
    diskWitnessDomain_def ▸ Metric.isBounded_ball, ?_, ?_, ?_, ?_, ?_⟩
  · rw [diskWitnessDomain_def, mem_ball, hzero, dist_self]; norm_num
  · rw [diskWitnessDomain_def, mem_ball, hzero, dist_comm, diskWitness_dist_eq_one]; norm_num
  · rw [Fin.forall_fin_two]; simp only [diskWitnessSites_def, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨by rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_planarPoint_sq, dist_planarPoint_sq]
              norm_num, le_rfl⟩
  · intro j hj; obtain rfl : j = 0 := by omega
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg]
    simp only [diskWitnessSites_def, Matrix.cons_val_zero, dist_planarPoint_sq]; norm_num
  · rw [diskWitnessDomain_def]
    exact (diam_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (by norm_num)).trans (by norm_num)

/-- On the concrete 2D disk witness, `sourceSectorAngle = 2 * Real.arctan (√15)`. -/
theorem diskWitness_sourceSectorAngle :
    sourceSectorAngle diskWitnessDomain (planarPoint 0 0) (planarPoint 1 0)
      diskWitnessSites 1 (1 / 2) = 2 * Real.arctan (Real.sqrt 15) := by
  rw [sourceSectorAngle_def, sourceUpperAngle_def, sourceLowerAngle_def,
    diskWitness_chordUpperHeight, diskWitness_chordLowerHeight, diskWitness_dist_eq_one]; ring_nf

/-- On the concrete 2D disk witness, `sensorSectorAngle = 2 * Real.arctan (√15)`. -/
theorem diskWitness_sensorSectorAngle :
    sensorSectorAngle diskWitnessDomain (planarPoint 0 0) (planarPoint 1 0)
      diskWitnessSites 1 (1 / 2) = 2 * Real.arctan (Real.sqrt 15) := by
  rw [sensorSectorAngle_def, sensorUpperAngle_def, sensorLowerAngle_def,
    diskWitness_chordUpperHeight, diskWitness_chordLowerHeight, diskWitness_dist_eq_one]; ring_nf

/-- Concrete 2D disk witness verifying the disk-sector area lower bound. -/
theorem diskWitness_lower_area_bound :
    Real.arctan (Real.sqrt 15) / 4 ≤
      volume.real (Metric.closedBall (planarPoint 1 0) (1 / 2) ∩
        Metric.domainVoronoiCell diskWitnessDomain diskWitnessSites 1) := by
  obtain ⟨hopen, hconv, hbdd, hx, hx_star, hle, hlt, _⟩ := diskWitness_setup
  have hbound := sourceSectorAngle_mul_sq_le_measureReal hopen hconv hbdd hx hx_star
    (by simp [diskWitnessSites_def]) (by rw [diskWitness_dist_eq_one]; exact zero_lt_one) hle hlt
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
  rw [diskWitness_dist_eq_one, diskWitness_sourceSectorAngle] at hbound; linarith

/-- Concrete 2D disk witness verifying the Voronoi cell area upper bound. -/
theorem diskWitness_upper_area_bound :
    volume.real (Metric.domainVoronoiCell diskWitnessDomain diskWitnessSites 1) ≤
      32 * Real.arctan (Real.sqrt 15) := by
  obtain ⟨hopen, hconv, hbdd, hx, hx_star, hle, hlt, hdiam⟩ := diskWitness_setup
  have hbound := measureReal_domainVoronoiCell_le hopen hconv hbdd hx hx_star
    (by simp [diskWitnessSites_def]) (by rw [diskWitness_dist_eq_one]; exact zero_lt_one) hle hlt
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) (by norm_num : (0 : ℝ) ≤ 4) hdiam
  rw [diskWitness_sensorSectorAngle, diskWitness_sourceSectorAngle] at hbound; linarith

end ConcreteWitness

end EuclideanGeometry

end
