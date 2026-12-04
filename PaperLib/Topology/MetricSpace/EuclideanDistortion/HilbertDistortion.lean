module

public import PaperLib.Topology.MetricSpace.EuclideanDistortion.LinialLondonRabinovich
public import PaperLib.Topology.MetricSpace.LipschitzDistortion
public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# Hilbertian Bi-Lipschitz Distortion of Pseudometric Spaces

This module defines the canonical Hilbertian bi-Lipschitz distortion invariant
`Metric.hilbertDistortion X ∈ [1, ∞]` of a pseudometric space `(X, d)` as the infimum of
`Metric.semimetricDistortion dist dist f` over all real Hilbert spaces `H` in the universe of `X`
and all maps `f : X → H`, and develops its structural calculus:

1. **Exact bridge with `Metric.lipschitzDistortion`**
   (`Metric.semimetricDistortion_dist_le_lipschitzDistortion`,
   `Metric.semimetricDistortion_dist_eq_lipschitzDistortion`,
   `Metric.hilbertDistortion_eq_iInf_lipschitzDistortion`): coincidence of scale-invariant
   semimetric distortion and ratio-of-Lipschitz-constants distortion on nontrivial metric spaces.
2. **Universe-independent Hilbert upper bounds and orthonormal projection**
   (`Metric.hilbertDistortion_le_semimetricDistortion`,
   `Metric.hilbertDistortion_le_lipschitzDistortion`,
   `Metric.hilbertDistortion_le_of_hasSemimetricDistortion`,
   `Metric.hilbertDistortion_le_of_isBiLipschitzDistortion`): any embedding `f : X → H` into a real
   Hilbert space `H : Type v` in an arbitrary universe `v` upper-bounds
   `Metric.hilbertDistortion X` via Kolmogorov Gram-kernel realization, and finite subsets project
   isometrically into `EuclideanSpace ℝ (Fin s.card)` via `stdOrthonormalBasis`.
3. **Invariance under Hilbert spaces, scaling, and isometric embeddings**
   (`Metric.hilbertDistortion_hilbertSpace`, `Metric.hilbertDistortion_le_of_dist_eq_mul`,
   `Metric.hilbertDistortion_isometry`, `Metric.hilbertDistortion_subtype_le`,
   `Metric.hilbertDistortion_eq_of_isometryEquiv`, `Metric.hilbertDistortion_scaledMetric`,
   `Metric.hilbertDistortion_scaledMetric_zero`).
4. **Wells–Williams finite determination and attainment**
   (`Metric.hilbertDistortion_eq_iSup_finset`,
   `Metric.hilbertDistortion_eq_iSup_finset_infFiniteEuclideanDistortion`,
   `Metric.hilbertDistortion_eq_infEuclideanDistortion_of_finite`,
   `Metric.hilbertDistortion_eq_infFiniteEuclideanDistortion_of_fintype`,
   `Metric.hilbertDistortion_le_ofReal_iff_exists_hilbert`,
   `Metric.hasSemimetricDistortion_toReal_hilbertDistortion`): reduction of the Hilbertian
   distortion of any metric space to the supremum over its finite subsets, equivalence with
   `Metric.infEuclideanDistortion` and `Metric.infFiniteEuclideanDistortion` on finite metric
   spaces, and exact attainment of the distortion infimum.
5. **Product space distortion and approximate nearest-neighbor pullback**
   (`Metric.hilbertDistortion_prodL2`, `Metric.approxNearestNeighbor_pullback`,
   `Metric.exists_hilbert_approxNearestNeighbor_pullback`): exact formula
   $c_2(X \oplus_2 Y) = \max\{c_2(X), c_2(Y)\}$ across universes via Hilbert direct sums
   `WithLp 2 (H₁ × H₂)` and multiplicative distortion transfer for approximate nearest neighbors.
6. **Concrete positive and negative witnesses** (`Metric.hilbertDistortion_real`,
   `Metric.hilbertDistortion_euclideanSpace`, `Metric.semimetricDistortion_planarStretch`,
   `Metric.semimetricDistortion_zero_real`).
-/

public section

open Filter Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Metric

universe u v

private lemma ennreal_le_of_forall_real_pos {a b : ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ENNReal.ofReal ε) : a ≤ b :=
  ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
    simpa only [ENNReal.ofReal_coe_nnreal] using h ε (NNReal.coe_pos.mpr hε)

/-! ### Definition and Basic Properties of Hilbertian Distortion -/

section HilbertDistortionDefs

/-- The Hilbertian bi-Lipschitz distortion $c_2(X) \in [1, \infty]$ of a pseudometric space
`(X, d)`, defined as the infimum of `Metric.semimetricDistortion dist dist f` over all real
Hilbert spaces `H` in the universe of `X` and all maps `f : X → H`. -/
@[expose] noncomputable def hilbertDistortion (X : Type u) [PseudoMetricSpace X] : ℝ≥0∞ :=
  ⨅ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (f : X → H), semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) f

/-- Definitional unfolding of `Metric.hilbertDistortion`. -/
theorem hilbertDistortion_def (X : Type u) [PseudoMetricSpace X] :
    hilbertDistortion X =
      ⨅ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (f : X → H),
        semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) f := by rfl

/-- Every pseudometric space has Hilbertian distortion at least `1`. -/
theorem one_le_hilbertDistortion (X : Type u) [PseudoMetricSpace X] :
    1 ≤ hilbertDistortion X :=
  le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun f ↦
    one_le_semimetricDistortion _ _ f

/-- Every subsingleton pseudometric space has Hilbertian distortion `1`. -/
@[simp]
theorem hilbertDistortion_of_subsingleton (X : Type u) [PseudoMetricSpace X] [Subsingleton X] :
    hilbertDistortion X = 1 := by
  refine le_antisymm ?_ (one_le_hilbertDistortion X)
  let f : X → PUnit.{u + 1} := fun _ ↦ PUnit.unit
  have hf : HasSemimetricDistortion (dist : X → X → ℝ) (dist : PUnit.{u + 1} → PUnit.{u + 1} → ℝ)
      1 f :=
    HasSemimetricDistortion.of_subsingleton (fun _ ↦ dist_self _) (fun _ ↦ dist_self _) 1 f
  have hle : semimetricDistortion (dist : X → X → ℝ) (dist : PUnit.{u + 1} → PUnit.{u + 1} → ℝ)
      f ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using semimetricDistortion_le_ofReal le_rfl hf
  refine le_trans ?_ hle
  refine iInf_le_of_le PUnit.{u + 1} ?_
  refine iInf_le_of_le (inferInstance : NormedAddCommGroup PUnit.{u + 1}) ?_
  refine iInf_le_of_le (inferInstance : InnerProductSpace ℝ PUnit.{u + 1}) ?_
  refine iInf_le_of_le (inferInstance : CompleteSpace PUnit.{u + 1}) ?_
  exact iInf_le _ f

end HilbertDistortionDefs

/-! ### Exact Bridge with `Metric.lipschitzDistortion` -/

section LipschitzDistortionBridge

/-- On arbitrary pseudometric spaces, `Metric.semimetricDistortion dist dist f` is bounded above by
`Metric.lipschitzDistortion f`. -/
theorem semimetricDistortion_dist_le_lipschitzDistortion {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) :
    semimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) f ≤ lipschitzDistortion f := by
  by_cases htop : lipschitzDistortion f = ⊤
  · simp [htop]
  · obtain ⟨hf, hα⟩ := lipschitzDistortion_ne_top_iff.mp htop
    set D : ℝ := lipschitzSeminorm f / lowerLipschitzConst f
    have hD1 : 1 ≤ D := (one_le_div hα).mpr (lowerLipschitzConst_le_lipschitzSeminorm hf)
    have hdist : HasSemimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) D f := by
      rw [hasSemimetricDistortion_iff]
      refine ⟨lowerLipschitzConst f, hα, fun x y ↦
        ⟨mul_dist_le_dist_of_lowerLipschitzConst f x y, ?_⟩⟩
      have hmul : lowerLipschitzConst f * D = lipschitzSeminorm f := mul_div_cancel₀ _ hα.ne'
      rw [hmul]
      exact dist_le_lipschitzSeminorm_mul_dist hf x y
    rw [lipschitzDistortion_of_pos hf hα]
    exact semimetricDistortion_le_ofReal hD1 hdist

/-- On a nontrivial metric space, `Metric.semimetricDistortion dist dist f` coincides with
`Metric.lipschitzDistortion f`. -/
theorem semimetricDistortion_dist_eq_lipschitzDistortion {M Y : Type*}
    [MetricSpace M] [Nontrivial M] [PseudoMetricSpace Y] (f : M → Y) :
    semimetricDistortion (dist : M → M → ℝ) (dist : Y → Y → ℝ) f = lipschitzDistortion f := by
  refine le_antisymm (semimetricDistortion_dist_le_lipschitzDistortion f) ?_
  by_cases htop : semimetricDistortion (dist : M → M → ℝ) (dist : Y → Y → ℝ) f = ⊤
  · simp [htop]
  · set D : ℝ := (semimetricDistortion (dist : M → M → ℝ) (dist : Y → Y → ℝ) f).toReal
    have hD1 : 1 ≤ D := by
      simpa only [D, ENNReal.toReal_one] using
        ENNReal.toReal_mono htop (one_le_semimetricDistortion _ _ f)
    have hofReal : ENNReal.ofReal D =
        semimetricDistortion (dist : M → M → ℝ) (dist : Y → Y → ℝ) f :=
      ENNReal.ofReal_toReal htop
    have hbl : IsBiLipschitzDistortion D f :=
      (semimetricDistortion_dist_le_ofReal_iff hD1).mp hofReal.ge
    rw [← hofReal]
    exact lipschitzDistortion_le_ofReal_iff_isBiLipschitzDistortion.mpr hbl

/-- On a nontrivial metric space `X`, `Metric.hilbertDistortion X` equals the infimum of
`Metric.lipschitzDistortion f` over all real Hilbert spaces `H : Type u` and maps `f : X → H`. -/
theorem hilbertDistortion_eq_iInf_lipschitzDistortion (X : Type u)
    [MetricSpace X] [Nontrivial X] :
    hilbertDistortion X =
      ⨅ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (f : X → H), lipschitzDistortion f := by
  simp only [hilbertDistortion_def, semimetricDistortion_dist_eq_lipschitzDistortion]

end LipschitzDistortionBridge

/-! ### Arbitrary-Universe Hilbert Upper Bounds and Finite Orthonormal Projection -/

section ArbitraryUniverseBounds

private lemma posSemidef_inner_kernel {X : Type u} {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : X → H) :
    Matrix.PosSemidef (fun x y : X ↦ ⟪f x, f y⟫_ℝ) := by
  rw [TauCeti.posSemidef_iff_finite_sum.{0, u, 0}]
  refine ⟨fun x y ↦ by simp only [star_trivial, real_inner_comm], fun {ι : Type} _ w c ↦ ?_⟩
  have hsum : (∑ i : ι, ∑ j : ι, star (c i) * ⟪f (w i), f (w j)⟫_ℝ * c j) =
      ‖∑ i : ι, c i • f (w i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [star_trivial, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact sq_nonneg _

private lemma exists_same_universe_hilbert_dist_eq {X : Type u} {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : X → H) :
    ∃ (H' : Type u) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℝ H') (_ : CompleteSpace H')
      (g : X → H'), ∀ x y : X, dist (g x) (g y) = dist (f x) (f y) := by
  have hK := posSemidef_inner_kernel f
  refine ⟨hK.KolmogorovSpace, inferInstance, inferInstance, inferInstance,
    hK.kolmogorovFeature, fun x y ↦ ?_⟩
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm, dist_eq_norm, hK.norm_kolmogorovFeature_sub_sq x y,
    ← real_inner_self_eq_norm_sq, real_inner_sub_sub_self]
  simp only [RCLike.re_to_real]

private lemma exists_euclidean_dist_eq_via_stdOrthonormalBasis {ι : Type*} [Fintype ι]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (φ : ι → H) :
    ∃ ψ : ι → EuclideanSpace ℝ (Fin (Fintype.card ι)),
      ∀ i j : ι, dist (ψ i) (ψ j) = dist (φ i) (φ j) := by
  classical
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range φ)
  have : Module.Finite ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  let b : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
  have hfin : Module.finrank ℝ W ≤ Fintype.card ι := by
    refine (finrank_span_le_card (Set.range φ)).trans ?_
    have heq : (Set.range φ).toFinset = Finset.univ.image φ := by
      ext x; simp
    rw [heq]
    exact Finset.card_image_le.trans (by simp)
  let emb : Fin (Module.finrank ℝ W) ↪ Fin (Fintype.card ι) := Fin.castLEEmb hfin
  let toW : ι → W := fun i ↦ ⟨φ i, Submodule.subset_span ⟨i, rfl⟩⟩
  let ψ : ι → EuclideanSpace ℝ (Fin (Fintype.card ι)) := fun i ↦
    WithLp.toLp 2 fun k : Fin (Fintype.card ι) ↦
      if hk : k.1 < Module.finrank ℝ W then b.repr (toW i) ⟨k.1, hk⟩ else 0
  refine ⟨ψ, fun i j ↦ ?_⟩
  have hrepr : dist (b.repr (toW i)) (b.repr (toW j)) = dist (φ i) (φ j) :=
    b.repr.isometry.dist_eq (toW i) (toW j)
  rw [← hrepr]
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hsum : (∑ k : Fin (Fintype.card ι), ((ψ i - ψ j).ofLp k) ^ 2) =
      ∑ r : Fin (Module.finrank ℝ W), ((b.repr (toW i) - b.repr (toW j)).ofLp r) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) fun k _ hk ↦ ?_,
      Finset.sum_map]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [ψ, emb, Fin.castLEEmb_apply, Fin.val_castLE, PiLp.sub_apply, r.2, ↓reduceDIte]
    · have hk' : ¬ k.1 < Module.finrank ℝ W := fun hlt ↦
        hk (Finset.mem_map.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [ψ, hk']
  exact hsum

/-- Any map `f : X → H` into a real inner product space `H : Type v` in an arbitrary universe `v`
upper-bounds `Metric.hilbertDistortion X` by `Metric.semimetricDistortion dist dist f`. -/
theorem hilbertDistortion_le_semimetricDistortion {X : Type u} [PseudoMetricSpace X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : X → H) :
    hilbertDistortion X ≤ semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) f := by
  obtain ⟨H', _, _, _, g, hg⟩ := exists_same_universe_hilbert_dist_eq f
  have hdist : semimetricDistortion (dist : X → X → ℝ) (dist : H' → H' → ℝ) g =
      semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) f := by
    simp only [semimetricDistortion_def, hasSemimetricDistortion_def, hg]
  rw [← hdist]
  exact iInf_le_of_le H' <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le _ g

/-- Any map `f : X → H` into a real inner product space `H : Type v` in an arbitrary universe `v`
upper-bounds `Metric.hilbertDistortion X` by `Metric.lipschitzDistortion f`. -/
theorem hilbertDistortion_le_lipschitzDistortion {X : Type u} [PseudoMetricSpace X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : X → H) :
    hilbertDistortion X ≤ lipschitzDistortion f :=
  (hilbertDistortion_le_semimetricDistortion f).trans
    (semimetricDistortion_dist_le_lipschitzDistortion f)

/-- If `1 ≤ C` and `f : X → H` has semimetric distortion at most `C` into a real inner product
space `H : Type v` in any universe `v`, then `Metric.hilbertDistortion X ≤ ENNReal.ofReal C`. -/
theorem hilbertDistortion_le_of_hasSemimetricDistortion {X : Type u} [PseudoMetricSpace X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : ℝ} (hC : 1 ≤ C) {f : X → H}
    (hf : HasSemimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) C f) :
    hilbertDistortion X ≤ ENNReal.ofReal C :=
  (hilbertDistortion_le_semimetricDistortion f).trans (semimetricDistortion_le_ofReal hC hf)

/-- If `1 ≤ C` and `f : X → H` has bi-Lipschitz distortion at most `C` into a real inner product
space `H : Type v` in any universe `v`, then `Metric.hilbertDistortion X ≤ ENNReal.ofReal C`. -/
theorem hilbertDistortion_le_of_isBiLipschitzDistortion {X : Type u} [PseudoMetricSpace X]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : ℝ} (hC : 1 ≤ C) {f : X → H} (hf : IsBiLipschitzDistortion C f) :
    hilbertDistortion X ≤ ENNReal.ofReal C :=
  hilbertDistortion_le_of_hasSemimetricDistortion hC (hasSemimetricDistortion_dist_iff.mpr hf)

end ArbitraryUniverseBounds

/-! ### Hilbert Spaces, Scaling, and Isometric Embeddings -/

section HilbertAndIsometries

/-- Every real inner product space has Hilbertian distortion `1`. -/
@[simp]
theorem hilbertDistortion_hilbertSpace (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    hilbertDistortion H = 1 := by
  refine le_antisymm ?_ (one_le_hilbertDistortion H)
  simpa only [ENNReal.ofReal_one] using
    hilbertDistortion_le_of_isBiLipschitzDistortion (f := (id : H → H)) le_rfl
      isBiLipschitzDistortion_id

/-- Monotonicity of `Metric.hilbertDistortion` under positive-factor similarities
`dist (f x₁) (f x₂) = c * dist x₁ x₂` (`c > 0`) across arbitrary universes. -/
theorem hilbertDistortion_le_of_dist_eq_mul {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x₁ x₂ : X, dist (f x₁) (f x₂) = c * dist x₁ x₂) :
    hilbertDistortion X ≤ hilbertDistortion Y := by
  refine le_iInf fun H ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun g ↦ ?_
  refine (hilbertDistortion_le_semimetricDistortion (g ∘ f)).trans ?_
  rw [semimetricDistortion_def, semimetricDistortion_def]
  refine le_sInf ?_
  rintro _ ⟨C, hC1, rfl, hgf⟩
  obtain ⟨s, hs, hg⟩ := hasSemimetricDistortion_iff.mp hgf
  refine sInf_le ⟨C, hC1, rfl, hasSemimetricDistortion_iff.mpr ⟨s * c, mul_pos hs hc, ?_⟩⟩
  intro x₁ x₂
  obtain ⟨hlo, hhi⟩ := hg (f x₁) (f x₂)
  rw [hf x₁ x₂] at hlo hhi
  refine ⟨?_, ?_⟩
  · calc s * c * dist x₁ x₂ = s * (c * dist x₁ x₂) := mul_assoc s c (dist x₁ x₂)
      _ ≤ dist ((g ∘ f) x₁) ((g ∘ f) x₂) := hlo
  · calc dist ((g ∘ f) x₁) ((g ∘ f) x₂) ≤ s * C * (c * dist x₁ x₂) := hhi
      _ = s * c * C * dist x₁ x₂ := by ring

/-- Monotonicity of `Metric.hilbertDistortion` under isometric maps across universes. -/
theorem hilbertDistortion_isometry {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) :
    hilbertDistortion X ≤ hilbertDistortion Y :=
  hilbertDistortion_le_of_dist_eq_mul (f := f) zero_lt_one fun x₁ x₂ ↦ by
    rw [hf.dist_eq, one_mul]

/-- Subspace monotonicity of `Metric.hilbertDistortion`. -/
theorem hilbertDistortion_subtype_le {X : Type u} [PseudoMetricSpace X] (p : X → Prop) :
    hilbertDistortion (Subtype p) ≤ hilbertDistortion X :=
  hilbertDistortion_isometry isometry_subtype_coe

/-- Isometric equivalences preserve `Metric.hilbertDistortion` across universes. -/
theorem hilbertDistortion_eq_of_isometryEquiv {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    hilbertDistortion X = hilbertDistortion Y :=
  le_antisymm (hilbertDistortion_isometry e.isometry)
    (hilbertDistortion_isometry e.symm.isometry)

/-- Positive metric rescaling preserves `Metric.hilbertDistortion`. -/
@[simp]
theorem hilbertDistortion_scaledMetric (r : ℝ≥0) [NeZero r] (X : Type u) [PseudoMetricSpace X] :
    hilbertDistortion (ScaledMetric r X) = hilbertDistortion X := by
  have hr : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne r))
  refine le_antisymm ?_ ?_
  · refine hilbertDistortion_le_of_dist_eq_mul (f := ScaledMetric.equivVal r X)
      (inv_pos.mpr hr) fun p₁ p₂ ↦ ?_
    rw [ScaledMetric.equivVal_apply, ScaledMetric.equivVal_apply, ScaledMetric.dist_eq,
      inv_mul_cancel_left₀ hr.ne']
  · exact hilbertDistortion_le_of_dist_eq_mul (f := ScaledMetric.ofVal r) hr fun x₁ x₂ ↦
      ScaledMetric.dist_mk x₁ x₂

/-- Zero metric rescaling collapses all distances to zero and gives Hilbertian distortion `1`. -/
@[simp]
theorem hilbertDistortion_scaledMetric_zero (X : Type u) [PseudoMetricSpace X] :
    hilbertDistortion (ScaledMetric 0 X) = 1 := by
  refine le_antisymm ?_ (one_le_hilbertDistortion _)
  let f : ScaledMetric 0 X → PUnit.{u + 1} := fun _ ↦ PUnit.unit
  have hf : HasSemimetricDistortion (dist : ScaledMetric 0 X → ScaledMetric 0 X → ℝ)
      (dist : PUnit.{u + 1} → PUnit.{u + 1} → ℝ) 1 f :=
    hasSemimetricDistortion_iff.mpr ⟨1, zero_lt_one, fun p₁ p₂ ↦ by simp [ScaledMetric.dist_eq]⟩
  simpa only [ENNReal.ofReal_one] using hilbertDistortion_le_of_hasSemimetricDistortion le_rfl hf

end HilbertAndIsometries

/-! ### Wells–Williams Finite Determination and Attainment -/

section WellsWilliamsFiniteDetermination

private lemma isSemimetric_dist_aux (X : Type*) [MetricSpace X] :
    IsSemimetric (dist : X → X → ℝ) :=
  isSemimetric_iff.mpr ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, fun _ _ ↦ dist_comm _ _⟩

private lemma exists_finset_euclidean_of_hilbertDistortion_lt {X : Type u} [MetricSpace X]
    {B : ℝ} (hB : 1 ≤ B) (hS : ∀ s : Finset X, hilbertDistortion s < ENNReal.ofReal B)
    (s : Finset X) :
    ∃ φ : s → EuclideanSpace ℝ (Fin s.card),
      HasSemimetricDistortion (fun a b : s ↦ dist a.1 b.1) dist B φ := by
  have hlt := hS s
  rw [hilbertDistortion_def] at hlt
  obtain ⟨H, hlt⟩ := iInf_lt_iff.mp hlt
  obtain ⟨_, hlt⟩ := iInf_lt_iff.mp hlt
  obtain ⟨_, hlt⟩ := iInf_lt_iff.mp hlt
  obtain ⟨_, hlt⟩ := iInf_lt_iff.mp hlt
  obtain ⟨Φ, hΦ_lt⟩ := iInf_lt_iff.mp hlt
  have hΦ : HasSemimetricDistortion (dist : s → s → ℝ) (dist : H → H → ℝ) B Φ :=
    hasSemimetricDistortion_of_semimetricDistortion_le (fun _ _ ↦ dist_nonneg)
      (fun _ _ ↦ dist_nonneg) hB hΦ_lt.le
  obtain ⟨r, hr, hres⟩ := hasSemimetricDistortion_iff.mp hΦ
  obtain ⟨ψ, hψ⟩ := exists_euclidean_dist_eq_via_stdOrthonormalBasis Φ
  let ec : Fin s.card ≃ Fin (Fintype.card s) := finCongr (Fintype.card_coe s).symm
  let φ : s → EuclideanSpace ℝ (Fin s.card) := fun a ↦
    WithLp.toLp 2 fun k ↦ (ψ a).ofLp (ec k)
  refine ⟨φ, hasSemimetricDistortion_iff.mpr ⟨r, hr, fun a b ↦ ?_⟩⟩
  have hdist : dist (φ a) (φ b) = dist (ψ a) (ψ b) := by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← ec.sum_comp]
    rfl
  rw [hdist, hψ a b]
  exact hres a b

/-- **Wells–Williams finite determination of Hilbertian distortion**: for every metric space `X`,
`Metric.hilbertDistortion X` equals the supremum of `Metric.hilbertDistortion s` over all finite
subsets `s : Finset X`. -/
theorem hilbertDistortion_eq_iSup_finset (X : Type u) [MetricSpace X] :
    hilbertDistortion X = ⨆ s : Finset X, hilbertDistortion s := by
  refine le_antisymm ?_ (iSup_le fun s ↦ hilbertDistortion_subtype_le fun x ↦ x ∈ s)
  set S : ℝ≥0∞ := ⨆ s : Finset X, hilbertDistortion s
  by_cases htop : S = ⊤
  · simp [htop]
  · set C : ℝ := S.toReal
    have h1S : (1 : ℝ≥0∞) ≤ S :=
      (one_le_hilbertDistortion (∅ : Finset X)).trans
        (le_iSup (fun s : Finset X ↦ hilbertDistortion s) ∅)
    have hC1 : 1 ≤ C := by
      simpa only [C, ENNReal.toReal_one] using ENNReal.toReal_mono htop h1S
    have hofReal : ENNReal.ofReal C = S := ENNReal.ofReal_toReal htop
    refine ennreal_le_of_forall_real_pos fun ε hε ↦ ?_
    have hS_lt : ∀ s : Finset X, hilbertDistortion s < ENNReal.ofReal (C + ε) := fun s ↦
      ((le_iSup (fun t : Finset X ↦ hilbertDistortion t) s).trans hofReal.ge).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_add_of_pos_right C hε))
    have hex : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (Φ : X → H),
        HasSemimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) (C + ε) Φ :=
      ((isSemimetric_dist_aux X).exists_hilbert_hasSemimetricDistortion_iff_forall_finset
        (by linarith)).mpr (exists_finset_euclidean_of_hilbertDistortion_lt (by linarith) hS_lt)
    obtain ⟨H, _, _, _, Φ, hΦ⟩ := hex
    rw [← hofReal, ← ENNReal.ofReal_add (zero_le_one.trans hC1) hε.le]
    exact hilbertDistortion_le_of_hasSemimetricDistortion (by linarith) hΦ

/-- On a finite metric space `X`, `Metric.hilbertDistortion X` coincides with the
$\ell^2(\mathbb{N})$ distortion `Metric.infEuclideanDistortion dist`. -/
theorem hilbertDistortion_eq_infEuclideanDistortion_of_finite (X : Type u)
    [MetricSpace X] [Finite X] :
    hilbertDistortion X = infEuclideanDistortion (dist : X → X → ℝ) := by
  have := Fintype.ofFinite X
  refine le_antisymm ?_ ?_
  · rw [infEuclideanDistortion_def, infSemimetricDistortion_def]
    exact le_iInf fun f ↦ hilbertDistortion_le_semimetricDistortion f
  · by_cases htop : hilbertDistortion X = ⊤
    · simp [htop]
    · set C : ℝ := (hilbertDistortion X).toReal
      have hC1 : 1 ≤ C := by
        simpa only [C, ENNReal.toReal_one] using
          ENNReal.toReal_mono htop (one_le_hilbertDistortion X)
      have hofReal : ENNReal.ofReal C = hilbertDistortion X := ENNReal.ofReal_toReal htop
      rw [← hofReal]
      refine ennreal_le_of_forall_real_pos fun ε hε ↦ ?_
      have hlt : hilbertDistortion X < ENNReal.ofReal (C + ε) :=
        hofReal ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_add_of_pos_right C hε)
      rw [hilbertDistortion_def] at hlt
      obtain ⟨H, hlt⟩ := iInf_lt_iff.mp hlt
      obtain ⟨hH1, hlt⟩ := iInf_lt_iff.mp hlt
      obtain ⟨hH2, hlt⟩ := iInf_lt_iff.mp hlt
      obtain ⟨hH3, hlt⟩ := iInf_lt_iff.mp hlt
      obtain ⟨Φ, hΦ_lt⟩ := iInf_lt_iff.mp hlt
      have hΦ : HasSemimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) (C + ε) Φ :=
        hasSemimetricDistortion_of_semimetricDistortion_le (fun _ _ ↦ dist_nonneg)
          (fun _ _ ↦ dist_nonneg) (by linarith) hΦ_lt.le
      have hex_lp2 : ∃ Ψ : X → lp (fun _ : ℕ ↦ ℝ) 2,
          HasSemimetricDistortion (dist : X → X → ℝ) dist (C + ε) Ψ := by
        rw [(isSemimetric_dist_aux X).exists_lp2_hasSemimetricDistortion_iff_exists_euclidean
              (by linarith),
            ← (isSemimetric_dist_aux X).exists_hilbert_hasSemimetricDistortion_iff_exists_euclidean
              (by linarith)]
        exact ⟨H, hH1, hH2, hH3, Φ, hΦ⟩
      obtain ⟨Ψ, hΨ⟩ := hex_lp2
      rw [← ENNReal.ofReal_add (zero_le_one.trans hC1) hε.le, infEuclideanDistortion_def]
      exact infSemimetricDistortion_le_of_hasSemimetricDistortion (by linarith) hΨ

/-- On a `Fintype` metric space `X`, `Metric.hilbertDistortion X` equals the finite-dimensional
Euclidean distortion `Metric.infFiniteEuclideanDistortion dist (Fintype.card X)`. -/
theorem hilbertDistortion_eq_infFiniteEuclideanDistortion_of_fintype (X : Type u)
    [MetricSpace X] [Fintype X] :
    hilbertDistortion X = infFiniteEuclideanDistortion (dist : X → X → ℝ) (Fintype.card X) :=
  (hilbertDistortion_eq_infEuclideanDistortion_of_finite X).trans
    (isSemimetric_dist_aux X).infEuclideanDistortion_eq_infFiniteEuclideanDistortion

/-- Finite-subset supremum formula in terms of finite-dimensional Euclidean distortion
`Metric.infFiniteEuclideanDistortion`. -/
theorem hilbertDistortion_eq_iSup_finset_infFiniteEuclideanDistortion
    (X : Type u) [MetricSpace X] :
    hilbertDistortion X =
      ⨆ s : Finset X, infFiniteEuclideanDistortion (fun a b : s ↦ dist a.1 b.1) s.card := by
  rw [hilbertDistortion_eq_iSup_finset]
  refine iSup_congr fun s ↦ ?_
  rw [← Fintype.card_coe s]
  exact hilbertDistortion_eq_infFiniteEuclideanDistortion_of_fintype s

/-- Attainment characterization of `Metric.hilbertDistortion`: for a metric space `X` and `1 ≤ C`,
`hilbertDistortion X ≤ ENNReal.ofReal C` if and only if there exist a real Hilbert space
`H : Type u` and `f : X → H` with semimetric distortion at most `C`. -/
theorem hilbertDistortion_le_ofReal_iff_exists_hilbert (X : Type u) [MetricSpace X]
    {C : ℝ} (hC : 1 ≤ C) :
    hilbertDistortion X ≤ ENNReal.ofReal C ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (f : X → H), HasSemimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) C f := by
  refine ⟨fun hle ↦ ?_, fun ⟨_, _, _, _, _, hf⟩ ↦
    hilbertDistortion_le_of_hasSemimetricDistortion hC hf⟩
  rw [(isSemimetric_dist_aux X).exists_hilbert_hasSemimetricDistortion_iff_forall_finset hC]
  intro s
  have hs_le : infEuclideanDistortion (dist : s → s → ℝ) ≤ ENNReal.ofReal C := by
    rw [← hilbertDistortion_eq_infEuclideanDistortion_of_finite s]
    exact (hilbertDistortion_subtype_le fun x ↦ x ∈ s).trans hle
  obtain ⟨φ, hφ⟩ :=
    ((isSemimetric_dist_aux s).infEuclideanDistortion_le_ofReal_iff_forall_finset hC).mp hs_le
      Finset.univ
  let e : s ≃ (Finset.univ : Finset s) :=
    ⟨fun a ↦ ⟨a, Finset.mem_univ a⟩, fun a ↦ a.1, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let ec : Fin (Finset.univ : Finset s).card ≃ Fin s.card := finCongr (by simp)
  let ψ : s → EuclideanSpace ℝ (Fin s.card) := fun a ↦
    WithLp.toLp 2 fun k ↦ (φ (e a)).ofLp (ec.symm k)
  obtain ⟨r, hr, hbounds⟩ := hasSemimetricDistortion_iff.mp hφ
  refine ⟨ψ, hasSemimetricDistortion_iff.mpr ⟨r, hr, fun a b ↦ ?_⟩⟩
  have hdist : dist (ψ a) (ψ b) = dist (φ (e a)) (φ (e b)) := by
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← ec.symm.sum_comp]
    rfl
  rw [hdist]
  exact hbounds (e a) (e b)

/-- Whenever a metric space `X` has finite Hilbertian distortion (`hilbertDistortion X ≠ ⊤`), the
infimum `(hilbertDistortion X).toReal` is attained by some Hilbert space embedding. -/
theorem hasSemimetricDistortion_toReal_hilbertDistortion (X : Type u) [MetricSpace X]
    (hne : hilbertDistortion X ≠ ⊤) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (f : X → H),
      HasSemimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ)
        (hilbertDistortion X).toReal f := by
  have h1 : 1 ≤ (hilbertDistortion X).toReal := by
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono hne (one_le_hilbertDistortion X)
  exact (hilbertDistortion_le_ofReal_iff_exists_hilbert X h1).mp
    (ENNReal.ofReal_toReal hne).ge

end WellsWilliamsFiniteDetermination

/-! ### Product Space Distortion and Approximate Nearest-Neighbor Pullback -/

section ProductAndANN

private lemma dist_sq_prodL2_hilbert {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    (u v : WithLp 2 (H₁ × H₂)) :
    dist u v ^ 2 = dist u.ofLp.1 v.ofLp.1 ^ 2 + dist u.ofLp.2 v.ofLp.2 ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- **Hilbertian distortion of $\ell^2$-product spaces**: for nonempty pseudometric spaces
`X : Type u` and `Y : Type v`, the Hilbertian distortion of `Metric.ProdL2 X Y` equals
`max (hilbertDistortion X) (hilbertDistortion Y)`. -/
theorem hilbertDistortion_prodL2 (X : Type u) (Y : Type v)
    [PseudoMetricSpace X] [Nonempty X] [PseudoMetricSpace Y] [Nonempty Y] :
    hilbertDistortion (ProdL2 X Y) = max (hilbertDistortion X) (hilbertDistortion Y) := by
  refine le_antisymm ?_ ?_
  · set M : ℝ≥0∞ := max (hilbertDistortion X) (hilbertDistortion Y)
    by_cases htop : M = ⊤
    · simp [htop]
    · set C : ℝ := M.toReal
      have h1M : (1 : ℝ≥0∞) ≤ M := (one_le_hilbertDistortion X).trans (le_max_left _ _)
      have hC1 : 1 ≤ C := by
        simpa only [C, ENNReal.toReal_one] using ENNReal.toReal_mono htop h1M
      have hofReal : ENNReal.ofReal C = M := ENNReal.ofReal_toReal htop
      refine ennreal_le_of_forall_real_pos fun ε hε ↦ ?_
      have hltX : hilbertDistortion X < ENNReal.ofReal (C + ε) :=
        ((le_max_left _ _).trans hofReal.ge).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_add_of_pos_right C hε))
      have hltY : hilbertDistortion Y < ENNReal.ofReal (C + ε) :=
        ((le_max_right _ _).trans hofReal.ge).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_add_of_pos_right C hε))
      rw [hilbertDistortion_def] at hltX hltY
      obtain ⟨H₁, hltX⟩ := iInf_lt_iff.mp hltX
      obtain ⟨_, hltX⟩ := iInf_lt_iff.mp hltX
      obtain ⟨_, hltX⟩ := iInf_lt_iff.mp hltX
      obtain ⟨_, hltX⟩ := iInf_lt_iff.mp hltX
      obtain ⟨f₁, hf₁_lt⟩ := iInf_lt_iff.mp hltX
      obtain ⟨H₂, hltY⟩ := iInf_lt_iff.mp hltY
      obtain ⟨_, hltY⟩ := iInf_lt_iff.mp hltY
      obtain ⟨_, hltY⟩ := iInf_lt_iff.mp hltY
      obtain ⟨_, hltY⟩ := iInf_lt_iff.mp hltY
      obtain ⟨f₂, hf₂_lt⟩ := iInf_lt_iff.mp hltY
      have hf₁ : HasSemimetricDistortion (dist : X → X → ℝ) (dist : H₁ → H₁ → ℝ) (C + ε) f₁ :=
        hasSemimetricDistortion_of_semimetricDistortion_le (fun _ _ ↦ dist_nonneg)
          (fun _ _ ↦ dist_nonneg) (by linarith) hf₁_lt.le
      have hf₂ : HasSemimetricDistortion (dist : Y → Y → ℝ) (dist : H₂ → H₂ → ℝ) (C + ε) f₂ :=
        hasSemimetricDistortion_of_semimetricDistortion_le (fun _ _ ↦ dist_nonneg)
          (fun _ _ ↦ dist_nonneg) (by linarith) hf₂_lt.le
      obtain ⟨g₁, hg₁⟩ := (hasSemimetricDistortion_dist_iff.mp hf₁).exists_normalized
      obtain ⟨g₂, hg₂⟩ := (hasSemimetricDistortion_dist_iff.mp hf₂).exists_normalized
      let g : ProdL2 X Y → WithLp 2 (H₁ × H₂) := fun p ↦ WithLp.toLp 2 (g₁ p.fst, g₂ p.snd)
      have hg : HasSemimetricDistortion (dist : ProdL2 X Y → ProdL2 X Y → ℝ)
          (dist : WithLp 2 (H₁ × H₂) → WithLp 2 (H₁ × H₂) → ℝ) (C + ε) g := by
        rw [hasSemimetricDistortion_iff]
        refine ⟨1, zero_lt_one, fun p q ↦ ⟨?_, ?_⟩⟩
        · rw [one_mul]
          refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
          rw [ProdL2.dist_sq_eq, dist_sq_prodL2_hilbert]
          exact add_le_add
            ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hg₁ p.fst q.fst).1)
            ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hg₂ p.snd q.snd).1)
        · rw [one_mul]
          refine (sq_le_sq₀ dist_nonneg (mul_nonneg (by linarith) dist_nonneg)).mp ?_
          rw [dist_sq_prodL2_hilbert, mul_pow, ProdL2.dist_sq_eq, mul_add]
          have h1 : dist (g p).ofLp.1 (g q).ofLp.1 ^ 2 ≤ (C + ε) ^ 2 * dist p.fst q.fst ^ 2 := by
            rw [← mul_pow]
            exact (sq_le_sq₀ dist_nonneg (mul_nonneg (by linarith) dist_nonneg)).mpr
              (hg₁ p.fst q.fst).2
          have h2 : dist (g p).ofLp.2 (g q).ofLp.2 ^ 2 ≤ (C + ε) ^ 2 * dist p.snd q.snd ^ 2 := by
            rw [← mul_pow]
            exact (sq_le_sq₀ dist_nonneg (mul_nonneg (by linarith) dist_nonneg)).mpr
              (hg₂ p.snd q.snd).2
          exact add_le_add h1 h2
      rw [← hofReal, ← ENNReal.ofReal_add (zero_le_one.trans hC1) hε.le]
      exact hilbertDistortion_le_of_hasSemimetricDistortion (by linarith) hg
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    refine max_le ?_ ?_
    · refine hilbertDistortion_isometry (f := fun x : X ↦ (⟨x, y₀⟩ : ProdL2 X Y)) ?_
      refine Isometry.of_dist_eq fun x₁ x₂ ↦ ?_
      simp [ProdL2.dist_eq]
    · refine hilbertDistortion_isometry (f := fun y : Y ↦ (⟨x₀, y⟩ : ProdL2 X Y)) ?_
      refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
      simp [ProdL2.dist_eq]

/-- **Approximate nearest-neighbor pullback**: if `f : X → Y` has bi-Lipschitz distortion at most
`D` and `p ∈ S` is an `α`-approximate nearest neighbor (`0 ≤ α`) to `f q` among `f '' S`, then `p`
is a `(D * α)`-approximate nearest neighbor to `q` in `S`. -/
theorem approxNearestNeighbor_pullback {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {D α : ℝ} {f : X → Y} (hf : IsBiLipschitzDistortion D f) (hα : 0 ≤ α)
    {S : Set X} {q p : X}
    (hann : p ∈ S ∧ ∀ z ∈ S, dist (f q) (f p) ≤ α * dist (f q) (f z)) :
    p ∈ S ∧ ∀ z ∈ S, dist q p ≤ (D * α) * dist q z := by
  obtain ⟨c, hc, hdist⟩ := isBiLipschitzDistortion_iff.mp hf
  refine ⟨hann.1, fun z hz ↦ ?_⟩
  have h1 : c * dist q p ≤ dist (f q) (f p) := (hdist q p).1
  have h2 : dist (f q) (f p) ≤ α * dist (f q) (f z) := hann.2 z hz
  have h3 : α * dist (f q) (f z) ≤ α * (D * c * dist q z) :=
    mul_le_mul_of_nonneg_left (hdist q z).2 hα
  have h4 : c * dist q p ≤ c * (D * α * dist q z) := by
    calc c * dist q p ≤ α * (D * c * dist q z) := h1.trans (h2.trans h3)
      _ = c * (D * α * dist q z) := by ring
  exact le_of_mul_le_mul_left h4 hc

/-- Existence of a Hilbertian approximate nearest-neighbor pullback whenever
`Metric.hilbertDistortion X < ENNReal.ofReal D` (`1 ≤ D`). -/
theorem exists_hilbert_approxNearestNeighbor_pullback (X : Type u) [PseudoMetricSpace X]
    {D : ℝ} (hD : 1 ≤ D) (hlt : hilbertDistortion X < ENNReal.ofReal D) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (f : X → H), ∀ {α : ℝ} (_ : 0 ≤ α) {S : Set X} {q p : X},
        (p ∈ S ∧ ∀ z ∈ S, dist (f q) (f p) ≤ α * dist (f q) (f z)) →
        p ∈ S ∧ ∀ z ∈ S, dist q p ≤ (D * α) * dist q z := by
  rw [hilbertDistortion_def] at hlt
  obtain ⟨H, hlt⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hH1, hlt⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hH2, hlt⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hH3, hlt⟩ := iInf_lt_iff.mp hlt
  obtain ⟨f, hf_lt⟩ := iInf_lt_iff.mp hlt
  have hf : IsBiLipschitzDistortion D f :=
    (semimetricDistortion_dist_le_ofReal_iff hD).mp hf_lt.le
  exact ⟨H, hH1, hH2, hH3, f, fun {α} hα {S q p} hann ↦ approxNearestNeighbor_pullback hf hα hann⟩

end ProductAndANN

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `ℝ` has Hilbertian distortion `1`. -/
theorem hilbertDistortion_real : hilbertDistortion ℝ = 1 :=
  hilbertDistortion_hilbertSpace ℝ

/-- Positive witness: `EuclideanSpace ℝ (Fin n)` has Hilbertian distortion `1`. -/
theorem hilbertDistortion_euclideanSpace (n : ℕ) :
    hilbertDistortion (EuclideanSpace ℝ (Fin n)) = 1 :=
  hilbertDistortion_hilbertSpace (EuclideanSpace ℝ (Fin n))

/-- Finite-distortion witness: `Metric.planarStretch` on `EuclideanSpace ℝ (Fin 2)` has
semimetric distortion `2`. -/
theorem semimetricDistortion_planarStretch :
    semimetricDistortion (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) planarStretch = 2 :=
  (semimetricDistortion_dist_eq_lipschitzDistortion planarStretch).trans
    lipschitzDistortion_planarStretch

/-- Negative witness: `0 : ℝ → ℝ` has semimetric distortion `⊤`. -/
theorem semimetricDistortion_zero_real :
    semimetricDistortion (dist : ℝ → ℝ → ℝ) (dist : ℝ → ℝ → ℝ) (0 : ℝ → ℝ) = ⊤ :=
  (semimetricDistortion_dist_eq_lipschitzDistortion (0 : ℝ → ℝ)).trans
    lipschitzDistortion_zero_real.2

end Witnesses

end Metric
