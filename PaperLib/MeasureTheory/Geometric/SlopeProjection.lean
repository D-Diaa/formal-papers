module

public import PaperLib.MeasureTheory.Geometric.MarstrandProjection
public import PaperLib.MeasureTheory.Geometric.ProductDimension
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import PaperLib.Topology.MetricSpace.SeparatedSet

/-!
# Marstrand Slope Projections and Scale-Separated Subsets

This module provides three geometric measure theory tools on `ℝ` under standard Lean axioms:

1. Marstrand's projection dimension lower bound for planar sumsets $A + t B$ for Lebesgue-almost
   every slope $t \in \mathbb{R}$, bridged from the Grassmannian Marstrand projection theorem and
   the product Hausdorff dimension lower bound.
2. Extraction of large scale-separated finite subsets from bounded subsets of `ℝ` whose Hausdorff
   dimension strictly exceeds a given exponent.
3. Extraction of separated covering centers from a closed-ball cover of a set containing a
   well-separated finite subset.

## Main declarations

- `PaperLib.MeasureTheory.ae_dimH_add_smul_ge`: for measurable nonempty sets
  $A, B \subseteq \mathbb{R}$, $\min(1, \dim_{\mathrm{H}} A + \dim_{\mathrm{H}} B) \le
  \dim_{\mathrm{H}}(A + t B)$ for Lebesgue-almost every $t \in \mathbb{R}$.
- `PaperLib.MeasureTheory.eventually_exists_separated_card_ge_of_lt_dimH`: for a bounded set
  $F \subseteq \mathbb{R}$ with $0 \le s' < s'' < \dim_{\mathrm{H}} F$ and $C > 0$, all
  sufficiently small scales $\delta > 0$ admit a $C\delta$-separated finite subset $P \subseteq F$
  with $|P| \ge \delta^{-s'}$.
- `PaperLib.MeasureTheory.exists_separated_centers_of_subset_iUnion_closedBall`: if a family of
  closed $r$-balls covers $F$ and $P \subseteq F$ is $(D + 2r)$-separated, then there are $|P|$
  centers from the cover that are $D$-separated.
-/

public section

open MeasureTheory
open scoped Pointwise ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Helper lemmas for Marstrand slope projections -/

private lemma le_dimH_of_hausdorffMeasure_pos {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : Set X} {d : ℝ≥0} (hd : 0 < μH[(d : ℝ)] s) : (d : ℝ≥0∞) ≤ dimH s := by
  by_contra hlt
  push Not at hlt
  have hzero : μH[(d : ℝ)] s = 0 := hausdorffMeasure_of_dimH_lt hlt
  exact hd.ne' hzero

private lemma ae_volume_of_ae_stdGaussianMatrixMeasure {n k : ℕ}
    {p : Matrix (Fin n) (Fin k) ℝ → Prop}
    (hp : ∀ᵐ G ∂stdGaussianMatrixMeasure n k, p G) :
    ∀ᵐ G : Matrix (Fin n) (Fin k) ℝ ∂volume, p G := by
  rw [stdGaussianMatrixMeasure_eq_withDensity] at hp
  rw [ae_iff] at hp ⊢
  obtain ⟨S, hSsub, hSmeas, hSzero⟩ := exists_measurable_superset_of_null hp
  have hvolS : (volume : Measure (Matrix (Fin n) (Fin k) ℝ)) S = 0 := by
    rw [withDensity_apply _ hSmeas] at hSzero
    have hpos : ∀ G : Matrix (Fin n) (Fin k) ℝ,
        ENNReal.ofReal ((2 * Real.pi) ^ (-((n * k : ℕ) : ℝ) / 2) *
          Real.exp (-(∑ i : Fin n, ∑ j : Fin k, (G i j) ^ 2) / 2)) ≠ 0 := by
      intro G
      refine (ENNReal.ofReal_pos.mpr ?_).ne'
      positivity
    have hmeas_g : Measurable fun G : Matrix (Fin n) (Fin k) ℝ ↦
        ENNReal.ofReal ((2 * Real.pi) ^ (-((n * k : ℕ) : ℝ) / 2) *
          Real.exp (-(∑ i : Fin n, ∑ j : Fin k, (G i j) ^ 2) / 2)) := by
      fun_prop
    have hae := (setLIntegral_eq_zero_iff hSmeas hmeas_g).mp hSzero
    have hnot : ∀ᵐ G : Matrix (Fin n) (Fin k) ℝ ∂volume, G ∉ S := by
      filter_upwards [hae] with G hG hGS
      exact hpos G (hG hGS)
    simpa [ae_iff] using hnot
  exact measure_mono_null hSsub hvolS

private def pairToMat : ℝ × ℝ ≃ᵐ Matrix (Fin 2) (Fin 1) ℝ :=
  (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans
    ((MeasurableEquiv.piCongrRight fun _ : Fin 2 ↦
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm).trans
      (Matrix.ofMeasurableEquiv (Fin 2) (Fin 1) ℝ))

private lemma measurePreserving_pairToMat :
    MeasurePreserving pairToMat (volume.prod volume) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
      (volume.prod volume) volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : Fin 2 ↦
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm) volume volume := by
    change MeasurePreserving
      (fun (f : Fin 2 → ℝ) (i : Fin 2) ↦ (MeasurableEquiv.funUnique (Fin 1) ℝ).symm (f i))
      volume volume
    exact volume_preserving_pi fun _ : Fin 2 ↦ (volume_preserving_funUnique (Fin 1) ℝ).symm
  have h3 : MeasurePreserving (Matrix.ofMeasurableEquiv (Fin 2) (Fin 1) ℝ) volume volume :=
    Matrix.volume_preserving_ofMeasurableEquiv (Fin 2) (Fin 1) ℝ
  exact h3.comp (h2.comp h1)

private lemma pairToMat_apply (p : ℝ × ℝ) (i : Fin 2) (j : Fin 1) :
    pairToMat p i j = if i = 0 then p.1 else p.2 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma range_mulVec_pairToMat {a b : ℝ} :
    LinearMap.range ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearMap ∘ₗ
      (pairToMat (a, b)).mulVecLin) =
    Submodule.span ℝ ({WithLp.toLp 2 ![a, b]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c 0, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, pairToMat_apply, mul_comm]
  · rintro ⟨r, rfl⟩
    refine ⟨fun _ ↦ r, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, pairToMat_apply, mul_comm]

private lemma starProjection_span_singleton_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : v ≠ 0) (x : E) :
    (Submodule.span ℝ ({v} : Set E)).starProjection x = (inner ℝ v x / ‖v‖ ^ 2) • v := by
  set K := Submodule.span ℝ ({v} : Set E)
  have hmem : (inner ℝ v x / ‖v‖ ^ 2) • v ∈ K :=
    Submodule.smul_mem K _ (Submodule.subset_span (Set.mem_singleton v))
  have horth : x - (inner ℝ v x / ‖v‖ ^ 2) • v ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
    have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    rw [inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp [hv2]
    ring
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun u hu ↦ ?_
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal K _).mp horth u hu

private lemma starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K₁ K₂ : Submodule ℝ E} [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (h : K₁ = K₂) : K₁.starProjection = K₂.starProjection := by
  subst h
  rfl

private lemma dimH_image_rangeProjOrStd_pairToMat {A B : Set ℝ} {a b : ℝ} (ha : a ≠ 0) :
    let E : Set (EuclideanSpace ℝ (Fin 2)) :=
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm '' Set.univ.pi ![A, B]
    dimH ((rangeProjOrStd 2 1 (by decide) (pairToMat (a, b))).1 '' E) =
      dimH (A + (b / a) • B) := by
  intro E
  set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
  have hv : v ≠ 0 := by
    intro h0
    have h00 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h0
    exact ha (by simpa [v] using h00)
  have hrange : LinearMap.range ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearMap ∘ₗ
      (pairToMat (a, b)).mulVecLin) = Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))) :=
    range_mulVec_pairToMat
  have hfinrank : Module.finrank ℝ
      (LinearMap.range ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearMap ∘ₗ
        (pairToMat (a, b)).mulVecLin)) = 1 := by
    rw [hrange, finrank_span_singleton hv]
  have hproj : (rangeProjOrStd 2 1 (by decide) (pairToMat (a, b))).1 =
      (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2)))).starProjection := by
    rw [coe_rangeProjOrStd_of_finrank_eq (by decide) hfinrank]
    exact starProjection_congr hrange
  set φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ ((a / ‖v‖ ^ 2) * z) • v
  have himg : (rangeProjOrStd 2 1 (by decide) (pairToMat (a, b))).1 '' E =
      φ '' (A + (b / a) • B) := by
    rw [hproj]
    ext q
    simp only [Set.mem_image, E, Set.mem_univ_pi, Set.mem_add, Set.mem_smul_set]
    constructor
    · rintro ⟨p, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨f 0 + (b / a) * f 1, ⟨f 0, hf 0, (b / a) * f 1, ⟨f 1, hf 1, rfl⟩, rfl⟩, ?_⟩
      rw [starProjection_span_singleton_apply hv]
      have hinner : inner ℝ v ((WithLp.equiv 2 (Fin 2 → ℝ)).symm f) =
          a * (f 0 + (b / a) * f 1) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two, v]
        field_simp [ha]
      simp only [φ, hinner]
      congr 1
      ring
    · rintro ⟨z, ⟨u, hu, _, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u, w], ⟨![u, w], ?_, rfl⟩, ?_⟩
      · intro i
        fin_cases i
        · exact hu
        · exact hw
      · rw [starProjection_span_singleton_apply hv]
        have hinner : inner ℝ v ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u, w]) =
            a * (u + (b / a) * w) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Fin.sum_univ_two, v]
          field_simp [ha]
        simp only [φ, hinner]
        congr 1
        ring
  rw [himg]
  set c : ℝ := |a| / ‖v‖
  have hc_pos : 0 < c := div_pos (abs_pos.mpr ha) (norm_pos_iff.mpr hv)
  have hdist : ∀ z₁ z₂ : ℝ, dist (φ z₁) (φ z₂) = c * dist z₁ z₂ := by
    intro z₁ z₂
    rw [dist_eq_norm, Real.dist_eq]
    have hsub : φ z₁ - φ z₂ = ((a / ‖v‖ ^ 2) * (z₁ - z₂)) • v := by
      simp only [φ, ← sub_smul]
      congr 1
      ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_norm]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    simp only [c]
    field_simp [hv_pos.ne']
  have hlip : LipschitzWith (⟨c, hc_pos.le⟩ : ℝ≥0) φ := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [hdist]
    rfl
  have hanti : AntilipschitzWith (⟨c⁻¹, inv_nonneg.mpr hc_pos.le⟩ : ℝ≥0) φ := by
    refine AntilipschitzWith.of_le_mul_dist fun z₁ z₂ ↦ ?_
    rw [hdist]
    change dist z₁ z₂ ≤ c⁻¹ * (c * dist z₁ z₂)
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
  have hge : dimH (A + (b / a) • B) ≤ dimH (φ '' (A + (b / a) • B)) := by
    simpa [Set.preimage_image_eq _ hanti.injective] using
      hanti.dimH_preimage_le (φ '' (A + (b / a) • B))
  exact le_antisymm (hlip.dimH_image_le _) hge

private lemma quasiMeasurePreserving_mul_left_real {a : ℝ} (ha : a ≠ 0) :
    QuasiMeasurePreserving (fun t : ℝ ↦ a * t) volume volume := by
  refine ⟨(measurable_const_mul a).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply (measurable_const_mul a) hs, Real.volume_preimage_mul_left ha, h0, mul_zero]

private lemma ediam_ball_le_two_mul {x : ℝ} {s : ℝ} :
    Metric.ediam (Metric.ball x s) ≤ ENNReal.ofReal (2 * s) := by
  refine Metric.ediam_le_of_forall_dist_le fun y hy z hz ↦ ?_
  have hy' : dist y x ≤ s := (Metric.mem_ball.mp hy).le
  have hz' : dist z x ≤ s := (Metric.mem_ball.mp hz).le
  calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
    _ = dist y x + dist z x := by rw [dist_comm x z]
    _ ≤ s + s := add_le_add hy' hz'
    _ = 2 * s := by ring

/-! ### Main theorems -/

/-- Marstrand's projection dimension lower bound for planar sumsets: for measurable nonempty sets
`A, B ⊆ ℝ`, we have `min 1 (dimH A + dimH B) ≤ dimH (A + t • B)` for Lebesgue-almost every
`t : ℝ`. -/
theorem ae_dimH_add_smul_ge {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ∀ᵐ t : ℝ ∂volume, min 1 (dimH A + dimH B) ≤ dimH (A + (t • B)) := by
  let E : Set (EuclideanSpace ℝ (Fin 2)) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm '' Set.univ.pi ![A, B]
  have hE_eq : E = (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' Set.univ.pi ![A, B] := by
    ext p
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, E]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hp
      exact ⟨p.ofLp, hp, rfl⟩
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    refine MeasurableSet.preimage ?_ (EuclideanSpace.equiv (Fin 2) ℝ).continuous.measurable
    refine MeasurableSet.univ_pi fun i ↦ ?_
    fin_cases i
    · exact hA
    · exact hB
  have hdim_sum : dimH A + dimH B ≤ dimH E := by
    have hne : ∀ k : Fin 2, (![A, B] k).Nonempty := by
      intro k
      fin_cases k
      · exact hAne
      · exact hBne
    have h := sum_dimH_le_dimH_piLp (E := ![A, B]) hne
    simpa [Fin.sum_univ_two, E] using h
  have hgrass : ∀ᵐ P ∂grassmannianMeasure 2 1 (by decide),
      min 1 (dimH A + dimH B) ≤ dimH (P.1 '' E) := by
    rcases le_or_gt (dimH E) 1 with hle | hlt
    · filter_upwards [ae_dimH_image_proj_eq (m := 1) (n := 2) (by decide) hE_meas
        (by simpa using hle)] with P hP
      rw [hP]
      exact (min_le_right _ _).trans hdim_sum
    · filter_upwards [ae_hausdorffMeasure_image_proj_pos (m := 1) (n := 2) (by decide) hE_meas
        (by simpa using hlt)] with P hP
      have h1 : (1 : ℝ≥0∞) ≤ dimH (P.1 '' E) := by
        simpa using le_dimH_of_hausdorffMeasure_pos (d := 1) (by simpa using hP)
      exact (min_le_left _ _).trans h1
  have hgauss : ∀ᵐ G ∂stdGaussianMatrixMeasure 2 1,
      min 1 (dimH A + dimH B) ≤ dimH ((rangeProjOrStd 2 1 (by decide) G).1 '' E) := by
    have hmap := map_rangeProjOrStd_stdGaussianMatrixMeasure_eq_grassmannianMeasure 2 1 (by decide)
    rw [← hmap] at hgrass
    exact ae_of_ae_map (measurable_rangeProjOrStd 2 1 (by decide)).aemeasurable hgrass
  have hvol_mat : ∀ᵐ G : Matrix (Fin 2) (Fin 1) ℝ ∂volume,
      min 1 (dimH A + dimH B) ≤ dimH ((rangeProjOrStd 2 1 (by decide) G).1 '' E) :=
    ae_volume_of_ae_stdGaussianMatrixMeasure hgauss
  have hprod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      min 1 (dimH A + dimH B) ≤ dimH ((rangeProjOrStd 2 1 (by decide) (pairToMat p)).1 '' E) :=
    measurePreserving_pairToMat.quasiMeasurePreserving.ae hvol_mat
  have hfubini : ∀ᵐ a : ℝ ∂volume, ∀ᵐ b : ℝ ∂volume,
      min 1 (dimH A + dimH B) ≤
        dimH ((rangeProjOrStd 2 1 (by decide) (pairToMat (a, b))).1 '' E) :=
    Measure.ae_ae_of_ae_prod hprod
  have hne0 : ∀ᵐ a : ℝ ∂volume, a ≠ 0 := by
    rw [ae_iff]
    simp
  obtain ⟨a₀, ha₀, hb⟩ := (hne0.and hfubini).exists
  have hb' : ∀ᵐ b : ℝ ∂volume, min 1 (dimH A + dimH B) ≤ dimH (A + (b / a₀) • B) := by
    filter_upwards [hb] with b hbp
    rwa [dimH_image_rangeProjOrStd_pairToMat ha₀] at hbp
  filter_upwards [(quasiMeasurePreserving_mul_left_real ha₀).ae hb'] with t ht
  rwa [mul_div_cancel_left₀ t ha₀] at ht

/-- Lower bound on the cardinality of scale-separated finite subsets of a bounded set `F ⊆ ℝ`
from a strict lower bound on its Hausdorff dimension. -/
theorem eventually_exists_separated_card_ge_of_lt_dimH
    {F : Set ℝ} (hFbdd : Bornology.IsBounded F)
    {s' s'' : ℝ} (hs' : 0 ≤ s') (hss : s' < s'') (hdim : ENNReal.ofReal s'' < dimH F)
    {C : ℝ} (hC : 0 < C) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
      ∃ P : Finset ℝ, (P : Set ℝ) ⊆ F ∧
        (∀ x ∈ P, ∀ y ∈ P, x ≠ y → C * δ < dist x y) ∧
        δ ^ (-s') ≤ (P.card : ℝ) := by
  by_contra hcontra
  push Not at hcontra
  set t : ℝ := (s' + s'') / 2 with ht_def
  have hs't : s' < t := by linarith [ht_def]
  have hts'' : t < s'' := by linarith [ht_def]
  have ht0 : 0 < t := lt_of_le_of_lt hs' hs't
  have hts'_pos : 0 < t - s' := sub_pos.mpr hs't
  have hμ_le : μH[t] F ≤ ENNReal.ofReal ((4 * C) ^ t) := by
    rw [Measure.hausdorffMeasure_apply]
    refine iSup₂_le fun r hr ↦ ?_
    set r' : ℝ := if r = ⊤ then 1 else r.toReal with hr'_def
    have hr'_pos : 0 < r' := by
      rw [hr'_def]
      split_ifs with htop
      · exact zero_lt_one
      · exact ENNReal.toReal_pos hr.ne' htop
    have hr'_le : ENNReal.ofReal r' ≤ r := by
      rw [hr'_def]
      split_ifs with htop
      · simp [htop]
      · simp [ENNReal.ofReal_toReal htop]
    set δ₀ : ℝ := min 1 (r' / (4 * C))
    have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (div_pos hr'_pos (by positivity))
    obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hnoP⟩ := hcontra δ₀ hδ₀_pos
    have hδ_lt_one : δ < 1 := lt_of_lt_of_le hδ_lt (min_le_left _ _)
    have h4Cδ_lt_r' : 4 * C * δ < r' := by
      have h1 : δ < r' / (4 * C) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
      rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * C), mul_comm] at h1
    set s : ℝ := 2 * C * δ
    have hs_pos : 0 < s := by positivity
    obtain ⟨B, hBF, hBsep, hFcov, _⟩ := Metric.exists_maximal_isSeparatedBy (C := F) hs_pos
    have hB_tb : TotallyBounded B := by
      obtain ⟨R, hFR⟩ := hFbdd.subset_closedBall (0 : ℝ)
      exact (isCompact_closedBall (0 : ℝ) R).totallyBounded.subset (hBF.trans hFR)
    have hB_fin : B.Finite := by
      obtain ⟨T, hTfin, hBcovT⟩ := Metric.totallyBounded_iff.mp hB_tb (C * δ) (by positivity)
      classical
      have hsub : B ⊆ ⋃ a ∈ T, B ∩ Metric.ball a (C * δ) := by
        intro x hx
        obtain ⟨a, haT, hxa⟩ := Set.mem_iUnion₂.mp (hBcovT hx)
        exact Set.mem_iUnion₂.mpr ⟨a, haT, hx, hxa⟩
      refine (hTfin.biUnion fun a _ ↦ ?_).subset hsub
      refine Set.Subsingleton.finite fun x hx y hy ↦ ?_
      by_contra hxy
      have hdist_ge : 2 * C * δ ≤ dist x y := hBsep hx.1 hy.1 hxy
      have hdist_lt : dist x y < 2 * C * δ := by
        calc dist x y ≤ dist x a + dist a y := dist_triangle x a y
          _ = dist x a + dist y a := by rw [dist_comm a y]
          _ < C * δ + C * δ := add_lt_add hx.2 hy.2
          _ = 2 * C * δ := by ring
      linarith
    set P : Finset ℝ := hB_fin.toFinset
    have hP_coe : (P : Set ℝ) = B := hB_fin.coe_toFinset
    have hP_sub : (P : Set ℝ) ⊆ F := hP_coe ▸ hBF
    have hP_sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → C * δ < dist x y := by
      intro x hx y hy hxy
      have hxB : x ∈ B := hP_coe ▸ hx
      have hyB : y ∈ B := hP_coe ▸ hy
      have hge : 2 * C * δ ≤ dist x y := hBsep hxB hyB hxy
      linarith [mul_pos hC hδ_pos]
    have hP_card : (P.card : ℝ) < δ ^ (-s') := hnoP P hP_sub hP_sep
    classical
    let e := P.equivFin.symm
    let u : ℕ → Set ℝ := fun n ↦
      if h : n < P.card then Metric.ball (e ⟨n, h⟩ : ℝ) s else ∅
    have hu_cov : F ⊆ ⋃ n : ℕ, u n := by
      intro x hx
      obtain ⟨b, hbB, hxb⟩ := Set.mem_iUnion₂.mp (hFcov hx)
      have hbP : b ∈ P := hB_fin.mem_toFinset.mpr hbB
      refine Set.mem_iUnion.mpr ⟨(P.equivFin ⟨b, hbP⟩).val, ?_⟩
      have hlt : (P.equivFin ⟨b, hbP⟩).val < P.card := (P.equivFin ⟨b, hbP⟩).isLt
      simp only [u, hlt, ↓reduceDIte, e, Fin.eta, Equiv.symm_apply_apply]
      exact hxb
    have hu_diam : ∀ n : ℕ, Metric.ediam (u n) ≤ r := by
      intro n
      by_cases h : n < P.card
      · simp only [u, h, ↓reduceDIte]
        calc Metric.ediam (Metric.ball (e ⟨n, h⟩ : ℝ) s)
            ≤ ENNReal.ofReal (2 * s) := ediam_ball_le_two_mul
          _ = ENNReal.ofReal (4 * C * δ) := by congr 1; simp [s]; ring
          _ ≤ ENNReal.ofReal r' := ENNReal.ofReal_le_ofReal h4Cδ_lt_r'.le
          _ ≤ r := hr'_le
      · simp [u, h]
    refine (iInf₂_le u hu_cov).trans ((iInf_le _ hu_diam).trans ?_)
    have htsum_eq : (∑' n : ℕ, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ t) =
        ∑ n ∈ Finset.range P.card, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ t := by
      refine tsum_eq_sum fun n hn ↦ ?_
      have hge : ¬ n < P.card := by simpa [Finset.mem_range] using hn
      simp [u, hge]
    rw [htsum_eq]
    have hterm : ∀ n ∈ Finset.range P.card,
        (⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ t) ≤ ENNReal.ofReal ((4 * C * δ) ^ t) := by
      intro n hn
      have hlt : n < P.card := Finset.mem_range.mp hn
      refine iSup_le fun _ ↦ ?_
      simp only [u, hlt, ↓reduceDIte]
      calc Metric.ediam (Metric.ball (e ⟨n, hlt⟩ : ℝ) s) ^ t
          ≤ (ENNReal.ofReal (2 * s)) ^ t := by
            gcongr
            exact ediam_ball_le_two_mul
        _ = ENNReal.ofReal ((4 * C * δ) ^ t) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) ht0.le]
            congr 2
            simp [s]
            ring
    calc ∑ n ∈ Finset.range P.card, ⨆ _ : (u n).Nonempty, Metric.ediam (u n) ^ t
        ≤ ∑ _n ∈ Finset.range P.card, ENNReal.ofReal ((4 * C * δ) ^ t) :=
          Finset.sum_le_sum hterm
      _ = (P.card : ℝ≥0∞) * ENNReal.ofReal ((4 * C * δ) ^ t) := by simp
      _ = ENNReal.ofReal ((P.card : ℝ) * (4 * C * δ) ^ t) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((4 * C) ^ t) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (P.card : ℝ) * (4 * C * δ) ^ t ≤ δ ^ (-s') * (4 * C * δ) ^ t :=
            mul_le_mul_of_nonneg_right hP_card.le (by positivity)
          have h2 : δ ^ (-s') * (4 * C * δ) ^ t = (4 * C) ^ t * δ ^ (t - s') := by
            rw [Real.mul_rpow (by positivity) hδ_pos.le]
            calc δ ^ (-s') * ((4 * C) ^ t * δ ^ t)
                = (4 * C) ^ t * (δ ^ (-s') * δ ^ t) := by ring
              _ = (4 * C) ^ t * δ ^ (-s' + t) := by rw [← Real.rpow_add hδ_pos]
              _ = (4 * C) ^ t * δ ^ (t - s') := by ring_nf
          have h3 : δ ^ (t - s') ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_lt_one.le hts'_pos.le
          calc (P.card : ℝ) * (4 * C * δ) ^ t
              ≤ (4 * C) ^ t * δ ^ (t - s') := h2 ▸ h1
            _ ≤ (4 * C) ^ t * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = (4 * C) ^ t := mul_one _
  let tNN : ℝ≥0 := ⟨t, ht0.le⟩
  have hμ_ne_top : μH[(tNN : ℝ)] F ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hμ_le
  have hdim_le : dimH F ≤ (tNN : ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top hμ_ne_top
  have hcoe_t : (tNN : ℝ≥0∞) = ENNReal.ofReal t := by
    rw [ENNReal.ofReal_eq_coe_nnreal ht0.le]
    rfl
  rw [hcoe_t] at hdim_le
  have ht_lt_s'' : ENNReal.ofReal t < ENNReal.ofReal s'' :=
    (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht0 hts'')).mpr hts''
  exact not_lt_of_ge hdim_le (lt_trans ht_lt_s'' hdim)

/-- Extracting separated centers from a closed-ball cover of a set containing a well-separated
finite subset. -/
theorem exists_separated_centers_of_subset_iUnion_closedBall
    {ι : Type*} {F : Set ℝ} {c : ι → ℝ} {r : ℝ}
    (hcov : F ⊆ ⋃ i : ι, Metric.closedBall (c i) r)
    {P : Finset ℝ} (hPF : (P : Set ℝ) ⊆ F)
    {D : ℝ} (hD : 0 ≤ D)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → D + 2 * r < dist x y) :
    ∃ W : Finset ι, W.card = P.card ∧
      ∀ i ∈ W, ∀ j ∈ W, i ≠ j → D < dist (c i) (c j) := by
  classical
  have hchoose : ∀ x : P, ∃ i : ι, x.1 ∈ Metric.closedBall (c i) r := fun x ↦
    Set.mem_iUnion.mp (hcov (hPF x.2))
  choose f hf using hchoose
  refine ⟨P.attach.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y hxy
      by_contra hne
      have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
      have hdist := hsep x.1 x.2 y.1 y.2 hne'
      have hx : dist x.1 (c (f x)) ≤ r := Metric.mem_closedBall.mp (hf x)
      have hy : dist y.1 (c (f y)) ≤ r := Metric.mem_closedBall.mp (hf y)
      rw [hxy] at hx
      have htri : dist x.1 y.1 ≤ r + r := by
        calc dist x.1 y.1 ≤ dist x.1 (c (f y)) + dist (c (f y)) y.1 := dist_triangle _ _ _
          _ = dist x.1 (c (f y)) + dist y.1 (c (f y)) := by rw [dist_comm (c (f y)) y.1]
          _ ≤ r + r := add_le_add hx hy
      linarith
  · intro i hi j hj hij
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hj
    have hne : x.1 ≠ y.1 := fun h ↦ hij (congrArg f (Subtype.ext h))
    have hdist := hsep x.1 x.2 y.1 y.2 hne
    have hx : dist x.1 (c (f x)) ≤ r := Metric.mem_closedBall.mp (hf x)
    have hy : dist y.1 (c (f y)) ≤ r := Metric.mem_closedBall.mp (hf y)
    have htri : dist x.1 y.1 ≤ dist x.1 (c (f x)) + dist (c (f x)) (c (f y)) +
        dist (c (f y)) y.1 := by
      calc dist x.1 y.1 ≤ dist x.1 (c (f y)) + dist (c (f y)) y.1 := dist_triangle _ _ _
        _ ≤ (dist x.1 (c (f x)) + dist (c (f x)) (c (f y))) + dist (c (f y)) y.1 := by
          gcongr
          exact dist_triangle _ _ _
    rw [dist_comm (c (f y)) y.1] at htri
    linarith

end PaperLib.MeasureTheory
