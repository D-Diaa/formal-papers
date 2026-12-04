module

public import PaperLib.Topology.Coarse.GeometricallySlowlyOscillating
public import PaperLib.Topology.Coarse.MetricNet
public import PaperLib.Topology.Maps.Proper
public import TauCeti.Topology.MetricSpace.Length

/-!
# Quasi-Geodesic Boundary: Discrete Subsets, Metrizability, Geodesic Rays, and QI Invariance

Develops the structural, metrizability, geodesic-ray, and quasi-isometric invariance theory of the
quasi-geodesic compactification `Metric.QuasiGeodesicCompactification` and boundary
`Metric.quasiGeodesicBoundary`:

1. **Discrete subset theorem**: geometrically slowly oscillating functions on a closed metric net
   `Y ⊆ X` extend to `X`, identifying `QuasiGeodesicCompactification ↥Y` with the closure of
   `qgUnit '' Y` and inducing `quasiGeodesicBoundary ↥Y ≃ₜ quasiGeodesicBoundary X` on proper
   spaces.
2. **Inverse-limit representation and metrizability**: on discrete proper
   `(k, k)`-integrally quasi-geodesic spaces, `quasiGeodesicBoundary X` is a continuous image of a
   countable inverse limit of finite discrete segment spaces, hence compact metrizable and
   exhausted by `Metric.qgRayLimit` of `(k, k)`-rays from any basepoint; via maximal
   `1`-separated nets, this transfers to `SecondCountableTopology` and `MetrizableSpace` for both
   `quasiGeodesicBoundary X` and `QuasiGeodesicCompactification X` on arbitrary proper integrally
   quasi-geodesic spaces, as well as ray surjectivity (`k + 2` bound) and isometric geodesic ray
   realization on proper geodesic spaces.
3. **Quasi-isometric functoriality and invariance**: continuous quasi-isometric embeddings induce
   continuous boundary maps `Metric.qgBoundaryMap` invariant under bounded perturbation, and any
   quasi-isometry `Metric.IsQuasiIsometric X Y` between proper metric spaces induces a boundary
   homeomorphism `Metric.qgBoundaryHomeomorphOfQuasiIsometry`.
-/

public section

open Filter Function Set TopologicalSpace WeakDual
open scoped BoundedContinuousFunction ENNReal NNReal Topology

universe u v w

namespace Metric

/-! ### 1. Discrete subset theorem on closed metric nets -/

section DiscreteSubsetLemma

private lemma dist_qgCone_outside {X : Type*} [PseudoMetricSpace X] {x₀ : X} {k : ℝ}
    (hk : 1 ≤ k) {g : ℕ → X} {B : Set X} (hB : Bornology.IsBounded B) :
    ∃ m₀ ≥ 1, ∀ m ≥ m₀, ∀ z ∈ qgCone x₀ k k g m, z ∉ B := by
  obtain ⟨R, hBR⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hB
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (k * (max R 0 + k + 1) + 1)
  have hm₀1 : 1 ≤ m₀ := Nat.one_le_cast.mp (by nlinarith [le_max_right R 0] : (1 : ℝ) ≤ m₀)
  refine ⟨m₀, hm₀1, fun m hm z hz hzB ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := (mem_qgCone_iff).mp hz
  have hp_mem := (mem_qgThread_iff).mp hp
  have hfan := (mem_qgFan_iff).mp hp_mem.1
  have h1p := hfan.1.one_le_len
  have hlo := hfan.1.le_dist le_rfl h1p h1p le_rfl
  rw [hfan.2, Nat.cast_one, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr h1p))] at hlo
  have hmp : (m₀ : ℝ) - 1 ≤ (p.1 : ℝ) - 1 := by
    exact_mod_cast Nat.sub_le_sub_right (hm.trans hp_mem.2.1) 1
  have hkpos : 0 < k := zero_lt_one.trans_le hk
  have hmul : k⁻¹ * (k * (max R 0 + k + 1)) < k⁻¹ * ((m₀ : ℝ) - 1) :=
    mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hkpos)
  rw [← mul_assoc, inv_mul_cancel₀ hkpos.ne', one_mul] at hmul
  have hle := mul_le_mul_of_nonneg_left hmp (inv_nonneg.mpr hkpos.le)
  have hball : dist x₀ (p.2 p.1) ≤ R := by rw [dist_comm]; exact Metric.mem_closedBall.mp (hBR hzB)
  linarith [le_max_left R 0]

private lemma isIntegralQuasiGeodesicOn_comp_net {X : Type*} [PseudoMetricSpace X]
    {Y : Set X} {q Q C : ℝ} {D : Set ℕ} {g : ℕ → X} {p : X → ↥Y}
    (hg : IsIntegralQuasiGeodesicOn q Q D g) (hC : 0 ≤ C)
    (hp : ∀ x : X, dist x (p x).1 ≤ C) :
    IsIntegralQuasiGeodesicOn (q + 2 * C) (Q + 2 * C) D (p ∘ g) := by
  rw [isIntegralQuasiGeodesicOn_iff]
  have hqle : q ≤ q + 2 * C := by linarith
  refine ⟨hg.one_le.trans hqle, add_nonneg hg.nonneg (by positivity), fun i hi j hj ↦ ?_⟩
  have hlo := hg.le_dist hi hj; have hhi := hg.dist_le hi hj
  have hinv := mul_le_mul_of_nonneg_right (inv_anti₀ hg.pos hqle) (abs_nonneg ((i : ℝ) - j))
  have hmul2 := mul_le_mul_of_nonneg_right hqle (abs_nonneg ((i : ℝ) - j))
  have h1 := dist_triangle4 (p (g i)).1 (g i) (g j) (p (g j)).1
  have h2 := dist_triangle4 (g i) (p (g i)).1 (p (g j)).1 (g j)
  have hpi := hp (g i); have hpj := hp (g j)
  rw [dist_comm (p (g i)).1 (g i)] at h1; rw [dist_comm (p (g j)).1 (g j)] at h2
  rw [Function.comp_apply, Function.comp_apply, Subtype.dist_eq]
  exact ⟨by linarith, by linarith⟩

private lemma exists_r_of_isNet {X : Type*} [PseudoMetricSpace X] {Y : Set X}
    (hY : IsNet Y) : ∃ r : ℝ, 0 < r ∧ ∀ x : X, ∃ y ∈ Y, dist x y < r := by
  obtain ⟨r, hr, hcov⟩ := isNet_iff_exists_thickening_eq_univ.mp hY
  exact ⟨r, hr, fun x ↦ Metric.mem_thickening_iff.mp (hcov.symm.subset (Set.mem_univ x))⟩

/-- **Discrete subset extension theorem**: every geometrically slowly oscillating function on a
closed metric `r`-net `Y ⊆ X` extends to a geometrically slowly oscillating function on `X`. -/
theorem IsGeometricallySlowlyOscillating.exists_restrict_eq_of_isClosed_net
    {X : Type*} [MetricSpace X] {Y : Set X} (hY_closed : IsClosed Y)
    {r : ℝ} (hr : 0 < r) (hY_net : ∀ x : X, ∃ y ∈ Y, dist x y < r)
    (f : qgStarSubalgebra ↥Y) :
    ∃ g : qgStarSubalgebra X, ∀ y : ↥Y, (g : X →ᵇ ℂ) y = (f : ↥Y →ᵇ ℂ) y := by
  classical
  let _ := CoarseSpace.ofPseudoMetricSpace X
  let _ := CoarseSpace.ofPseudoMetricSpace ↥Y
  have hf_gso := mem_qgStarSubalgebra_iff.mp f.2
  have hf_cone := (isGeometricallySlowlyOscillating_iff.mp hf_gso).2
  obtain ⟨g₀, hg₀_eq⟩ := CoarseSpace.exists_isHigsonFunction_restrict_eq_of_isClosed_net
    hY_closed hr hY_net ⟨(f : ↥Y →ᵇ ℂ), (isGeometricallySlowlyOscillating_iff.mp hf_gso).1⟩
  let p : X → ↥Y := fun x ↦ ⟨Classical.choose (hY_net x), (Classical.choose_spec (hY_net x)).1⟩
  have hp_le : ∀ x : X, dist x (p x).1 ≤ r := fun x ↦ (Classical.choose_spec (hY_net x)).2.le
  have hg_cone : HasVanishingConeVariation ((g₀ : X →ᵇ ℂ) : X → ℂ) := by
    rw [hasVanishingConeVariation_iff]
    intro ε hε k hk x₀ γ hγ hγ1
    have hE : @CoarseSpace.IsControlled X (CoarseSpace.ofPseudoMetricSpace X)
        {w : X × X | dist w.1 w.2 ≤ r} :=
      CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨r, hr.le, fun _ h ↦ h⟩
    obtain ⟨B, hB, hgB⟩ :=
      (CoarseSpace.hasVanishingVariation_iff_notMem_or.mp g₀.2) hE (ε / 3) (by positivity)
    obtain ⟨m₀, hm₀, hout⟩ :=
      dist_qgCone_outside hk ((CoarseSpace.isBounded_ofPseudoMetricSpace_iff).mp hB)
        (x₀ := x₀) (g := γ)
    let k' : ℝ := k + 2 * r
    have hk' : 1 ≤ k' := hk.trans (by linarith)
    have hray' : IsIntegralQuasiGeodesicRay k' k' (p ∘ γ) := isIntegralQuasiGeodesicRay_iff.mpr
      (isIntegralQuasiGeodesicOn_comp_net hγ.isIntegralQuasiGeodesicOn hr.le hp_le)
    obtain ⟨m₁, _, hosc⟩ := (hasVanishingConeVariation_iff.mp hf_cone)
      (ε / 3) (by positivity) k' hk' (p x₀) (p ∘ γ) hray' (by simp [hγ1])
    have hp_cone : ∀ z ∈ qgCone x₀ k k γ (max m₀ m₁), p z ∈ qgCone (p x₀) k' k' (p ∘ γ) m₁ := by
      intro z hz
      obtain ⟨q, hq, rfl⟩ := (mem_qgCone_iff).mp hz
      have hq' := (mem_qgThread_iff).mp (qgThread_antitone x₀ k k γ (le_max_right m₀ m₁) hq)
      have hfan := (mem_qgFan_iff).mp hq'.1
      have hseg_p : IsIntegralQuasiGeodesicSeg k' k' q.1 (p ∘ q.2) :=
        isIntegralQuasiGeodesicSeg_iff.mpr ⟨hfan.1.one_le_len,
          isIntegralQuasiGeodesicOn_comp_net hfan.1.isIntegralQuasiGeodesicOn hr.le hp_le⟩
      refine (mem_qgCone_iff).mpr ⟨(q.1, p ∘ q.2), (mem_qgThread_iff).mpr
        ⟨(mem_qgFan_iff).mpr ⟨hseg_p, by simp [hfan.2]⟩,
        hq'.2.1, fun i hi him ↦ by simp [hq'.2.2 i hi him]⟩, rfl⟩
    refine ⟨max m₀ m₁, hm₀.trans (le_max_left m₀ m₁), fun x hx y hy ↦ ?_⟩
    have hdx : dist ((g₀ : X →ᵇ ℂ) x) ((f : ↥Y →ᵇ ℂ) (p x)) < ε / 3 := by
      rw [← hg₀_eq (p x)]; exact hgB (hp_le x) (Or.inl (hout _ (le_max_left m₀ m₁) x hx))
    have hdy : dist ((f : ↥Y →ᵇ ℂ) (p y)) ((g₀ : X →ᵇ ℂ) y) < ε / 3 := by
      rw [dist_comm, ← hg₀_eq (p y)]; exact hgB (hp_le y) (Or.inl (hout _ (le_max_left m₀ m₁) y hy))
    have hdp := hosc (p x) (hp_cone x hx) (p y) (hp_cone y hy)
    linarith [dist_triangle4 ((g₀ : X →ᵇ ℂ) x) ((f : ↥Y →ᵇ ℂ) (p x))
      ((f : ↥Y →ᵇ ℂ) (p y)) ((g₀ : X →ᵇ ℂ) y)]
  exact ⟨⟨(g₀ : X →ᵇ ℂ),
    mem_qgStarSubalgebra_iff.mpr (isGeometricallySlowlyOscillating_iff.mpr ⟨g₀.2, hg_cone⟩)⟩,
    hg₀_eq⟩

private lemma isClosedNet_pullback_mem {X : Type u} [MetricSpace X] {Y : Set X} :
    ∀ g ∈ qgStarSubalgebra X,
      (g : X →ᵇ ℂ).compContinuous ⟨Subtype.val, continuous_subtype_val⟩ ∈ qgStarSubalgebra ↥Y :=
  fun _ hg ↦ mem_qgStarSubalgebra_iff.mpr
    (IsGeometricallySlowlyOscillating.comp_isQuasiIsometricEmbedding
      ⟨Subtype.val, continuous_subtype_val⟩
      isometry_subtype_coe.isQuasiIsometricEmbedding (mem_qgStarSubalgebra_iff.mp hg))

private lemma isClosedNet_pullback_surjective {X : Type u} [MetricSpace X] {Y : Set X}
    (hY_closed : IsClosed Y) (hY_net : IsNet Y) :
    Function.Surjective (TopologicalSpace.gelfandPullbackStarAlgHom
      (qgStarSubalgebra ↥Y) (qgStarSubalgebra X)
      ⟨Subtype.val, continuous_subtype_val⟩ isClosedNet_pullback_mem) := fun f ↦ by
  obtain ⟨r, hr, hnet⟩ := exists_r_of_isNet hY_net
  obtain ⟨g, hg⟩ :=
    IsGeometricallySlowlyOscillating.exists_restrict_eq_of_isClosed_net hY_closed hr hnet f
  exact ⟨g, Subtype.ext (BoundedContinuousFunction.ext fun y ↦
    (TopologicalSpace.gelfandPullbackStarAlgHom_apply_apply _ _
      ⟨Subtype.val, continuous_subtype_val⟩ isClosedNet_pullback_mem g y).trans (hg y))⟩

/-- **Compactification closure homeomorphism**: for any closed metric net `Y ⊆ X`,
`QuasiGeodesicCompactification ↥Y` is canonically homeomorphic to `closure (qgUnit '' Y)` inside
`QuasiGeodesicCompactification X`. -/
noncomputable def qgCompactificationClosureHomeomorphOfIsClosedNet
    {X : Type u} [MetricSpace X] {Y : Set X} (hY_closed : IsClosed Y) (hY_net : IsNet Y) :
    QuasiGeodesicCompactification ↥Y ≃ₜ ↥(closure (qgUnit '' Y)) :=
  (TopologicalSpace.gelfandCompactificationClosureHomeomorph
    (qgStarSubalgebra ↥Y) (qgStarSubalgebra X) ⟨Subtype.val, continuous_subtype_val⟩
    isClosedNet_pullback_mem (isClosedNet_pullback_surjective hY_closed hY_net)).trans
    (Homeomorph.setCongr (by rw [← qgUnit_def X]; congr 2; ext x; simp))

@[simp, grind =]
theorem coe_qgCompactificationClosureHomeomorphOfIsClosedNet_apply
    {X : Type u} [MetricSpace X] {Y : Set X} (hY_closed : IsClosed Y) (hY_net : IsNet Y)
    (ω : QuasiGeodesicCompactification ↥Y) :
    (qgCompactificationClosureHomeomorphOfIsClosedNet hY_closed hY_net ω :
        QuasiGeodesicCompactification X) =
      qgCompactificationMap ⟨Subtype.val, continuous_subtype_val⟩
        isometry_subtype_coe.isQuasiIsometricEmbedding ω := by
  rw [qgCompactificationMap_def]
  exact TopologicalSpace.coe_gelfandCompactificationClosureHomeomorph_apply
    (qgStarSubalgebra ↥Y) (qgStarSubalgebra X) ⟨Subtype.val, continuous_subtype_val⟩
    isClosedNet_pullback_mem (isClosedNet_pullback_surjective hY_closed hY_net) ω

theorem qgCompactificationClosureHomeomorphOfIsClosedNet_def
    {X : Type u} [MetricSpace X] {Y : Set X} (hY_closed : IsClosed Y) (hY_net : IsNet Y)
    (ω : QuasiGeodesicCompactification ↥Y) :
    (qgCompactificationClosureHomeomorphOfIsClosedNet hY_closed hY_net ω :
        QuasiGeodesicCompactification X) =
      qgCompactificationMap ⟨Subtype.val, continuous_subtype_val⟩
        isometry_subtype_coe.isQuasiIsometricEmbedding ω :=
  coe_qgCompactificationClosureHomeomorphOfIsClosedNet_apply hY_closed hY_net ω

theorem qgCompactificationClosureHomeomorphOfIsClosedNet_qgUnit
    {X : Type u} [MetricSpace X] {Y : Set X} (hY_closed : IsClosed Y) (hY_net : IsNet Y)
    (y : ↥Y) :
    (qgCompactificationClosureHomeomorphOfIsClosedNet hY_closed hY_net (qgUnit y) :
        QuasiGeodesicCompactification X) = qgUnit (y : X) := by
  simp

/-- **Boundary localization**: on a proper metric space `X`, the quasi-geodesic boundary
`quasiGeodesicBoundary X` is contained in the closure of `qgUnit '' Y` for any metric net
`Y ⊆ X`. -/
theorem quasiGeodesicBoundary_subset_closure_of_isClosed_net
    {X : Type u} [MetricSpace X] [ProperSpace X] {Y : Set X} (hY_net : IsNet Y) :
    quasiGeodesicBoundary X ⊆ closure (qgUnit '' Y) := by
  intro ω hω; by_contra hnot
  obtain ⟨g₀, hg₀_cl, hg₀_ω, -⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_closure isClosed_singleton (Set.disjoint_singleton_right.mpr hnot)
  let g : C(QuasiGeodesicCompactification X, ℂ) :=
    ⟨fun ξ ↦ (g₀ ξ : ℂ), Complex.continuous_ofReal.comp g₀.continuous⟩
  let f : qgStarSubalgebra X := (qgExtension (X := X)).symm g
  have hf_ext : qgExtension f = g := (qgExtension (X := X)).apply_symm_apply g
  have hf_Y : ∀ y ∈ Y, (f : X →ᵇ ℂ) y = 0 := fun y hy ↦ by
    have hgy : g (qgUnit y) = 0 := by
      change (g₀ (qgUnit y) : ℂ) = 0
      rw [hg₀_cl (subset_closure ⟨y, hy, rfl⟩), Pi.zero_apply, Complex.ofReal_zero]
    rw [← qgExtension_qgUnit, hf_ext, hgy]
  obtain ⟨r, hr, hnet⟩ := exists_r_of_isNet hY_net
  have hf_van : @CoarseSpace.VanishesAtCoarseInfinity X ℂ _
      (CoarseSpace.ofPseudoMetricSpace X) _ (f : X →ᵇ ℂ) := by
    let _ := CoarseSpace.ofPseudoMetricSpace X
    rw [CoarseSpace.vanishesAtCoarseInfinity_iff_forall_pos]
    intro ε hε
    have hE : @CoarseSpace.IsControlled X (CoarseSpace.ofPseudoMetricSpace X)
        {p : X × X | dist p.1 p.2 ≤ r} :=
      CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨r, hr.le, fun _ h ↦ h⟩
    have hf_hig := (isGeometricallySlowlyOscillating_iff.mp (mem_qgStarSubalgebra_iff.mp f.2)).1
    obtain ⟨K, hK, hfK⟩ := (CoarseSpace.hasVanishingVariation_iff_notMem_or.mp hf_hig) hE ε hε
    refine ⟨K, hK, fun x hxK ↦ ?_⟩
    obtain ⟨y, hyY, hxy⟩ := hnet x
    have hdist : dist ((f : X →ᵇ ℂ) x) ((f : X →ᵇ ℂ) y) < ε :=
      hfK (hxy.le : (x, y) ∈ {p : X × X | dist p.1 p.2 ≤ r}) (Or.inl hxK)
    rwa [hf_Y y hyY, dist_zero_right] at hdist
  have hzero := (vanishesAtCoarseInfinity_iff_eq_zero_on_quasiGeodesicBoundary f).mp hf_van ω hω
  have hone : g ω = 1 := by
    change (g₀ ω : ℂ) = 1
    rw [hg₀_ω (Set.mem_singleton ω), Pi.one_apply, Complex.ofReal_one]
  exact one_ne_zero (hone.symm.trans (hf_ext ▸ hzero))

/-- **Discrete subset boundary homeomorphism**: for any closed metric net `Y ⊆ X` in a proper
metric space `X`, `quasiGeodesicBoundary ↥Y ≃ₜ quasiGeodesicBoundary X`. -/
noncomputable def qgBoundaryHomeomorphOfIsClosedNet
    {X : Type u} [MetricSpace X] [ProperSpace X] {Y : Set X}
    (hY_closed : IsClosed Y) (hY_net : IsNet Y) :
    quasiGeodesicBoundary ↥Y ≃ₜ quasiGeodesicBoundary X :=
  have : ProperSpace ↥Y := ProperSpace.of_isClosed hY_closed
  have : CompactSpace (quasiGeodesicBoundary ↥Y) :=
    isCompact_iff_compactSpace.mp isCompact_quasiGeodesicBoundary
  let φ : C(↥Y, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let hφ : IsQuasiIsometricEmbedding 1 0 φ := isometry_subtype_coe.isQuasiIsometricEmbedding
  let toFun : quasiGeodesicBoundary ↥Y → quasiGeodesicBoundary X := fun ω ↦
    ⟨qgCompactificationMap φ hφ ω.1, qgCompactificationMap_mapsTo_quasiGeodesicBoundary φ hφ ω.2⟩
  have hcont : Continuous toFun :=
    ((qgCompactificationMap φ hφ).continuous.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective toFun := fun ω₁ ω₂ hEq ↦ by
    let e := qgCompactificationClosureHomeomorphOfIsClosedNet hY_closed hY_net
    have hval : (e ω₁.1 : QuasiGeodesicCompactification X) =
        (e ω₂.1 : QuasiGeodesicCompactification X) := by
      rw [coe_qgCompactificationClosureHomeomorphOfIsClosedNet_apply,
        coe_qgCompactificationClosureHomeomorphOfIsClosedNet_apply]
      exact congrArg Subtype.val hEq
    exact Subtype.ext (e.injective (Subtype.ext hval))
  have hsurj : Function.Surjective toFun := fun ⟨ω, hω⟩ ↦ by
    let e := qgCompactificationClosureHomeomorphOfIsClosedNet hY_closed hY_net
    have hcl := quasiGeodesicBoundary_subset_closure_of_isClosed_net hY_net hω
    let η : QuasiGeodesicCompactification ↥Y := e.symm ⟨ω, hcl⟩
    have hΦη : qgCompactificationMap φ hφ η = ω := by
      have he := congrArg Subtype.val (e.apply_symm_apply ⟨ω, hcl⟩)
      rwa [coe_qgCompactificationClosureHomeomorphOfIsClosedNet_apply] at he
    have hη_bd : η ∈ quasiGeodesicBoundary ↥Y := by
      rw [mem_quasiGeodesicBoundary_iff]; rintro ⟨y, hy⟩
      rw [← hy, qgCompactificationMap_qgUnit] at hΦη
      exact (mem_quasiGeodesicBoundary_iff.mp hω) ⟨y.1, hΦη⟩
    exact ⟨⟨η, hη_bd⟩, Subtype.ext hΦη⟩
  hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFun ⟨hinj, hsurj⟩)

theorem qgBoundaryHomeomorphOfIsClosedNet_def
    {X : Type u} [MetricSpace X] [ProperSpace X] {Y : Set X}
    (hY_closed : IsClosed Y) (hY_net : IsNet Y) (ω : quasiGeodesicBoundary ↥Y) :
    (qgBoundaryHomeomorphOfIsClosedNet hY_closed hY_net ω : QuasiGeodesicCompactification X) =
      qgCompactificationMap ⟨Subtype.val, continuous_subtype_val⟩
        isometry_subtype_coe.isQuasiIsometricEmbedding ω.1 := by
  rfl

@[simp, grind =]
theorem coe_qgBoundaryHomeomorphOfIsClosedNet_apply
    {X : Type u} [MetricSpace X] [ProperSpace X] {Y : Set X}
    (hY_closed : IsClosed Y) (hY_net : IsNet Y) (ω : quasiGeodesicBoundary ↥Y) :
    (qgBoundaryHomeomorphOfIsClosedNet hY_closed hY_net ω : QuasiGeodesicCompactification X) =
      qgCompactificationMap ⟨Subtype.val, continuous_subtype_val⟩
        isometry_subtype_coe.isQuasiIsometricEmbedding ω.1 := by
  rfl

end DiscreteSubsetLemma

/-! ### 2. Covariant inverse limit, metrizability, and geodesic ray realization -/

section MetrizabilityAndRays

section DiscreteProperInverseLimit

private structure QGSegment {X : Type u} [PseudoMetricSpace X] (x₀ : X) (k : ℝ) (n : ℕ) :
    Type u where
  toFun : Fin (n + 1) → X
  map_zero' : toFun 0 = x₀
  qg' : ∀ i j : Fin (n + 1),
    k⁻¹ * |(i : ℝ) - (j : ℝ)| - k ≤ dist (toFun i) (toFun j) ∧
      dist (toFun i) (toFun j) ≤ k * |(i : ℝ) - (j : ℝ)| + k

private instance instTopologicalSpaceQGSegment {X : Type u} [PseudoMetricSpace X]
    (x₀ : X) (k : ℝ) (n : ℕ) : TopologicalSpace (QGSegment x₀ k n) := ⊥

private instance instDiscreteTopologyQGSegment {X : Type u} [PseudoMetricSpace X]
    (x₀ : X) (k : ℝ) (n : ℕ) : DiscreteTopology (QGSegment x₀ k n) := ⟨rfl⟩

private lemma finite_qgSegment {X : Type u} [MetricSpace X] [ProperSpace X] [DiscreteTopology X]
    {x₀ : X} {k : ℝ} (hk : 1 ≤ k) (n : ℕ) : Finite (QGSegment x₀ k n) := by
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have : Finite ↥(Metric.closedBall x₀ (k * (n : ℝ) + k)) :=
    (isCompact_closedBall x₀ (k * (n : ℝ) + k)).finite_of_discrete.to_subtype
  let f : QGSegment x₀ k n → (Fin (n + 1) → ↥(Metric.closedBall x₀ (k * (n : ℝ) + k))) :=
    fun s i ↦ ⟨s.toFun i, by
      have hhi := (s.qg' 0 i).2
      rw [s.map_zero', Fin.val_zero, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (i : ℕ))] at hhi
      have hi_le : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.2
      rw [Metric.mem_closedBall, dist_comm]
      exact hhi.trans (by nlinarith)⟩
  refine Finite.of_injective f fun s₁ s₂ hEq ↦ ?_
  cases s₁; cases s₂; congr 1; funext i; exact congrArg (fun g ↦ (g i).1) hEq

private def qgSegmentBond {X : Type u} [PseudoMetricSpace X] (x₀ : X) (k : ℝ)
    ⦃m n : ℕ⦄ (h : m ≤ n) (s : QGSegment x₀ k n) : QGSegment x₀ k m where
  toFun i := s.toFun ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ h)⟩
  map_zero' := s.map_zero'
  qg' i j := s.qg' ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ h)⟩
    ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ h)⟩

private def qgThreadRay {X : Type u} [PseudoMetricSpace X] {x₀ : X} {k : ℝ}
    (t : Topology.DirectedInverseLimit (QGSegment x₀ k) (qgSegmentBond x₀ k)) (i : ℕ) : X :=
  (t.1 (i - 1)).toFun ⟨i - 1, Nat.lt_succ_self (i - 1)⟩

private lemma qgThreadRay_eq_coord {X : Type u} [PseudoMetricSpace X] {x₀ : X} {k : ℝ}
    (t : Topology.DirectedInverseLimit (QGSegment x₀ k) (qgSegmentBond x₀ k))
    {i m : ℕ} (hm : i - 1 ≤ m) :
    qgThreadRay t i = (t.1 m).toFun ⟨i - 1, Nat.lt_succ_iff.mpr hm⟩ :=
  (congrArg (fun s : QGSegment x₀ k (i - 1) ↦ s.toFun ⟨i - 1, Nat.lt_succ_self (i - 1)⟩)
    (t.bond hm)).symm

private lemma qgThreadRay_one {X : Type u} [PseudoMetricSpace X] {x₀ : X} {k : ℝ}
    (t : Topology.DirectedInverseLimit (QGSegment x₀ k) (qgSegmentBond x₀ k)) :
    qgThreadRay t 1 = x₀ := by
  simpa [qgThreadRay] using (t.1 0).map_zero'

private lemma qgThreadRay_isIntegralQuasiGeodesicRay {X : Type u} [PseudoMetricSpace X]
    {x₀ : X} {k : ℝ} (hk : 1 ≤ k)
    (t : Topology.DirectedInverseLimit (QGSegment x₀ k) (qgSegmentBond x₀ k)) :
    IsIntegralQuasiGeodesicRay k k (qgThreadRay t) := by
  rw [isIntegralQuasiGeodesicRay_iff, isIntegralQuasiGeodesicOn_iff]
  refine ⟨hk, zero_le_one.trans hk, fun i hi j hj ↦ ?_⟩
  have him : i - 1 ≤ max (i - 1) (j - 1) := le_max_left _ _
  have hjm : j - 1 ≤ max (i - 1) (j - 1) := le_max_right _ _
  rw [qgThreadRay_eq_coord t him, qgThreadRay_eq_coord t hjm]
  have hseg := (t.1 _).qg' ⟨i - 1, Nat.lt_succ_iff.mpr him⟩ ⟨j - 1, Nat.lt_succ_iff.mpr hjm⟩
  have hcast : |((i - 1 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ)| = |(i : ℝ) - (j : ℝ)| := by
    rw [Nat.cast_sub hi, Nat.cast_sub hj]; ring_nf
  simpa [hcast] using hseg

private def qgThreadFromRay {X : Type u} [PseudoMetricSpace X] {x₀ : X} {k : ℝ}
    (g : ℕ → X) (hg : IsIntegralQuasiGeodesicRay k k g) (hg1 : g 1 = x₀) :
    Topology.DirectedInverseLimit (QGSegment x₀ k) (qgSegmentBond x₀ k) :=
  ⟨fun _ ↦
    { toFun := fun i ↦ g (i.1 + 1)
      map_zero' := by simpa using hg1
      qg' := fun i j ↦ by
        have hlo := hg.le_dist (i := i.1 + 1) (by omega) (j := j.1 + 1) (by omega)
        have hhi := hg.dist_le (i := i.1 + 1) (by omega) (j := j.1 + 1) (by omega)
        have hcast : |((i.1 + 1 : ℕ) : ℝ) - ((j.1 + 1 : ℕ) : ℝ)| = |(i : ℝ) - (j : ℝ)| := by
          push_cast; ring_nf
        rw [hcast] at hlo hhi; exact ⟨hlo, hhi⟩ }, fun _ _ _ ↦ rfl⟩

private lemma qgThreadRay_qgThreadFromRay {X : Type u} [PseudoMetricSpace X] {x₀ : X} {k : ℝ}
    (g : ℕ → X) (hg : IsIntegralQuasiGeodesicRay k k g) (hg1 : g 1 = x₀)
    {i : ℕ} (hi : 1 ≤ i) :
    qgThreadRay (qgThreadFromRay g hg hg1) i = g i := by
  change g (i - 1 + 1) = g i; rw [Nat.sub_add_cancel hi]

private noncomputable def qgInverseLimitMap {X : Type u} [MetricSpace X]
    {x₀ : X} {k : ℝ} (hk : 1 ≤ k) :
    C(Topology.DirectedInverseLimit (QGSegment x₀ k) (qgSegmentBond x₀ k),
      quasiGeodesicBoundary X) where
  toFun t :=
    ⟨qgRayLimit (qgThreadRay_isIntegralQuasiGeodesicRay hk t),
      qgRayLimit_mem_quasiGeodesicBoundary _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine WeakDual.continuous_of_continuous_eval fun f ↦ continuous_iff_continuousAt.mpr fun t ↦ ?_
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hf_cone := (isGeometricallySlowlyOscillating_iff.mp (mem_qgStarSubalgebra_iff.mp f.2)).2
    obtain ⟨m, hm1, hosc⟩ := (hasVanishingConeVariation_iff.mp hf_cone) (ε / 3) (by positivity)
      k hk x₀ (qgThreadRay t) (qgThreadRay_isIntegralQuasiGeodesicRay hk t) (qgThreadRay_one t)
    let U : Set (Topology.DirectedInverseLimit (QGSegment x₀ k) (qgSegmentBond x₀ k)) :=
      {s | s.1 (m - 1) = t.1 (m - 1)}
    have hU_open : IsOpen U :=
      (isOpen_discrete {t.1 (m - 1)}).preimage (Topology.DirectedInverseLimit.continuous_proj _)
    refine mem_of_superset (hU_open.mem_nhds rfl) fun s hsU ↦ ?_
    have hcone_dist : ∀ u : Topology.DirectedInverseLimit (QGSegment x₀ k) (qgSegmentBond x₀ k),
        (∀ j ≥ m, qgThreadRay u j ∈ qgCone x₀ k k (qgThreadRay t) m) →
        dist (qgRayLimit (qgThreadRay_isIntegralQuasiGeodesicRay hk u) f)
          ((f : X →ᵇ ℂ) (qgThreadRay t m)) ≤ ε / 3 := fun u hu ↦ by
      have htend :=
        (tendsto_eval_qgRayLimit (qgThreadRay_isIntegralQuasiGeodesicRay hk u) f).dist
          (tendsto_const_nhds (x := (f : X →ᵇ ℂ) (qgThreadRay t m)))
      rw [qgExtension_apply] at htend
      refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨m, fun j hj ↦ ?_⟩)
      exact (hosc _ (hu j hj) _ ((qgThreadRay_isIntegralQuasiGeodesicRay hk t).mem_qgCone
        (qgThreadRay_one t) hm1 le_rfl)).le
    have hs_cone : ∀ j ≥ m, qgThreadRay s j ∈ qgCone x₀ k k (qgThreadRay t) m := fun j hj ↦ by
      have hseg :=
        (qgThreadRay_isIntegralQuasiGeodesicRay hk s).isIntegralQuasiGeodesicSeg (hm1.trans hj)
      have heq_m : ∀ i : ℕ, 1 ≤ i → i ≤ m → qgThreadRay s i = qgThreadRay t i := fun i _ him ↦ by
        have hi_le : i - 1 ≤ m - 1 := Nat.sub_le_sub_right him 1
        rw [qgThreadRay_eq_coord s hi_le, qgThreadRay_eq_coord t hi_le, hsU]
      exact (mem_qgCone_iff).mpr ⟨(j, qgThreadRay s), (mem_qgThread_iff).mpr
        ⟨(mem_qgFan_iff).mpr ⟨hseg, qgThreadRay_one s⟩, hj, heq_m⟩, rfl⟩
    have hlim_s := hcone_dist s hs_cone
    have hlim_t : dist ((f : X →ᵇ ℂ) (qgThreadRay t m))
        (qgRayLimit (qgThreadRay_isIntegralQuasiGeodesicRay hk t) f) ≤ ε / 3 := by
      rw [dist_comm]
      exact hcone_dist t fun j hj ↦
        (qgThreadRay_isIntegralQuasiGeodesicRay hk t).mem_qgCone (qgThreadRay_one t) hm1 hj
    change dist (qgRayLimit (qgThreadRay_isIntegralQuasiGeodesicRay hk s) f)
      (qgRayLimit (qgThreadRay_isIntegralQuasiGeodesicRay hk t) f) < ε
    linarith [dist_triangle (qgRayLimit (qgThreadRay_isIntegralQuasiGeodesicRay hk s) f)
      ((f : X →ᵇ ℂ) (qgThreadRay t m))
      (qgRayLimit (qgThreadRay_isIntegralQuasiGeodesicRay hk t) f)]

private lemma surjective_qgInverseLimitMap {X : Type u} [MetricSpace X] [ProperSpace X]
    [DiscreteTopology X] {x₀ : X} {k : ℝ} (hX : IsIntegrallyQuasiGeodesicWith k k X) :
    Function.Surjective (qgInverseLimitMap (X := X) (x₀ := x₀) hX.one_le) := by
  classical
  have : ∀ n, Finite (QGSegment x₀ k n) := fun n ↦ finite_qgSegment hX.one_le n
  have : ∀ n, CompactSpace (QGSegment x₀ k n) := fun _ ↦ Finite.compactSpace
  have : CompactSpace (Topology.DirectedInverseLimit (QGSegment x₀ k) (qgSegmentBond x₀ k)) :=
    Topology.compactSpace_directedInverseLimit fun _ _ _ ↦ continuous_of_discreteTopology
  let Φ := qgInverseLimitMap (X := X) (x₀ := x₀) hX.one_le
  let K : Set (QuasiGeodesicCompactification X) := Subtype.val '' Set.range Φ
  have hK_closed : IsClosed K :=
    ((isCompact_range Φ.continuous).image continuous_subtype_val).isClosed
  rintro ⟨p, hp⟩; by_contra hnot
  have hpK : p ∉ K := fun ⟨_, ⟨t, ht⟩, hω⟩ ↦
    hnot ⟨t, Subtype.ext ((congrArg Subtype.val ht).trans hω)⟩
  obtain ⟨g₀, hg₀_K, hg₀_p, -⟩ := exists_continuous_zero_one_of_isClosed
    hK_closed isClosed_singleton (Set.disjoint_singleton_right.mpr hpK)
  let g : C(QuasiGeodesicCompactification X, ℂ) :=
    ⟨fun ξ ↦ (g₀ ξ : ℂ), Complex.continuous_ofReal.comp g₀.continuous⟩
  let f : qgStarSubalgebra X := (qgExtension (X := X)).symm g
  have hf_ext : qgExtension f = g := (qgExtension (X := X)).apply_symm_apply g
  have hnot_van : ¬ @CoarseSpace.VanishesAtCoarseInfinity X ℂ _
      (CoarseSpace.ofPseudoMetricSpace X) _ (f : X →ᵇ ℂ) := fun hvan ↦ by
    have h0 := (vanishesAtCoarseInfinity_iff_eq_zero_on_quasiGeodesicBoundary f).mp hvan p hp
    rw [hf_ext] at h0
    have h1 : g p = 1 := by
      change (g₀ p : ℂ) = 1
      rw [hg₀_p (Set.mem_singleton p), Pi.one_apply, Complex.ofReal_one]
    exact one_ne_zero (h1.symm.trans h0)
  let _ := CoarseSpace.ofPseudoMetricSpace X
  rw [CoarseSpace.vanishesAtCoarseInfinity_iff_forall_pos] at hnot_van
  push Not at hnot_van
  obtain ⟨ε, hε, hx_bad⟩ := hnot_van
  have hbad : ∀ n : ℕ, ∃ x : X,
      x ∉ Metric.closedBall x₀ (n : ℝ) ∧ ε ≤ ‖(f : X →ᵇ ℂ) x‖ := fun n ↦
    hx_bad (Metric.closedBall x₀ (n : ℝ))
      ((CoarseSpace.isBounded_ofPseudoMetricSpace_iff).mpr Metric.isBounded_closedBall)
  choose x hx_out hx_norm using hbad
  have hx_tend : Tendsto (fun n ↦ dist x₀ (x n)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ let ⟨N, hN⟩ := exists_nat_gt B; ⟨N, fun n hn ↦ by
      have hgt : (n : ℝ) < dist (x n) x₀ :=
        not_le.mp fun h ↦ hx_out n (Metric.mem_closedBall.mpr h)
      rw [dist_comm] at hgt
      exact (hN.le.trans (Nat.cast_le.mpr hn)).trans hgt.le⟩
  choose len gseq hgseq hstart hend using fun n ↦ hX.exists_seg x₀ (x n)
  obtain ⟨γ, φ, -, hγ1, hγ, hbd, -⟩ :=
    sequenceVsRayLemma_discrete_proper hx_tend hgseq hstart hend
  let tγ := qgThreadFromRay γ hγ hγ1
  have hlim_eq : qgRayLimit (qgThreadRay_isIntegralQuasiGeodesicRay hX.one_le tγ) =
      qgRayLimit hγ := qgRayLimit_eq_of_dist_le (M := 0) _ _ fun n hn ↦ by
    rw [qgThreadRay_qgThreadFromRay γ hγ hγ1 hn, dist_self]
  have hgp_zero : g (qgRayLimit hγ) = 0 := by
    change (g₀ (qgRayLimit hγ) : ℂ) = 0
    rw [hg₀_K ⟨Φ tγ, ⟨tγ, rfl⟩, hlim_eq⟩, Pi.zero_apply, Complex.ofReal_zero]
  have htend_unit : Tendsto (fun n ↦ qgUnit (x (φ n))) atTop (𝓝 (qgRayLimit hγ)) := by
    simpa only [hend] using (hbd 1 zero_lt_one).tendsto_qgRayLimit hγ
  have htend_f : Tendsto (fun n ↦ (f : X →ᵇ ℂ) (x (φ n))) atTop (𝓝 0) := by
    have hc := (g.continuous.tendsto (qgRayLimit hγ)).comp htend_unit
    rw [hgp_zero] at hc
    refine hc.congr fun n ↦ ?_
    change g (qgUnit (x (φ n))) = (f : X →ᵇ ℂ) (x (φ n))
    rw [← hf_ext, qgExtension_qgUnit]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_f ε hε
  have hle := hx_norm (φ N)
  have hlt : ‖(f : X →ᵇ ℂ) (x (φ N))‖ < ε := by simpa [dist_zero_right] using hN N le_rfl
  linarith

/-- On a discrete proper `(k, k)`-integrally quasi-geodesic metric space,
`quasiGeodesicBoundary X` is second-countable. -/
theorem secondCountableTopology_quasiGeodesicBoundary_of_discrete_proper
    {X : Type u} [MetricSpace X] [ProperSpace X] [DiscreteTopology X]
    {k : ℝ} (hX : IsIntegrallyQuasiGeodesicWith k k X) :
    SecondCountableTopology (quasiGeodesicBoundary X) := by
  by_cases hXne : Nonempty X
  · obtain ⟨x₀⟩ := hXne
    have : ∀ n, Finite (QGSegment x₀ k n) := fun n ↦ finite_qgSegment hX.one_le n
    have : ∀ n, CompactSpace (QGSegment x₀ k n) := fun _ ↦ Finite.compactSpace
    have : ∀ n, SecondCountableTopology (QGSegment x₀ k n) := fun _ ↦ inferInstance
    have : CompactSpace (Topology.DirectedInverseLimit (QGSegment x₀ k) (qgSegmentBond x₀ k)) :=
      Topology.compactSpace_directedInverseLimit fun _ _ _ ↦ continuous_of_discreteTopology
    have : SecondCountableTopology
        (Topology.DirectedInverseLimit (QGSegment x₀ k) (qgSegmentBond x₀ k)) :=
      Topology.DirectedInverseLimit.instSecondCountableTopology_nat
    exact TopologicalSpace.secondCountableTopology_of_continuous_surjective
      (qgInverseLimitMap (X := X) (x₀ := x₀) hX.one_le).continuous
      (surjective_qgInverseLimitMap (x₀ := x₀) hX)
  · rw [not_nonempty_iff] at hXne
    have : IsEmpty (quasiGeodesicBoundary X) := isEmpty_quasiGeodesicBoundary_of_compactSpace
    exact inferInstance

/-- On a discrete proper `(k, k)`-integrally quasi-geodesic metric space,
`quasiGeodesicBoundary X` is metrizable. -/
theorem metrizableSpace_quasiGeodesicBoundary_of_discrete_proper
    {X : Type u} [MetricSpace X] [ProperSpace X] [DiscreteTopology X]
    {k : ℝ} (hX : IsIntegrallyQuasiGeodesicWith k k X) :
    MetrizableSpace (quasiGeodesicBoundary X) :=
  have : CompactSpace (quasiGeodesicBoundary X) :=
    isCompact_iff_compactSpace.mp isCompact_quasiGeodesicBoundary
  have : SecondCountableTopology (quasiGeodesicBoundary X) :=
    secondCountableTopology_quasiGeodesicBoundary_of_discrete_proper hX
  TopologicalSpace.metrizableSpace_of_continuous_surjective continuous_id Function.surjective_id

/-- **Discrete proper ray surjectivity**: on a discrete proper `(k, k)`-integrally quasi-geodesic
metric space `X`, every point of `quasiGeodesicBoundary X` is `Metric.qgRayLimit` of an integral
`(k, k)`-quasi-geodesic ray starting at any prescribed basepoint `x₀ : X`. -/
theorem qgRayLimit_surjective_of_discrete_proper
    {X : Type u} [MetricSpace X] [ProperSpace X] [DiscreteTopology X]
    {k : ℝ} (hX : IsIntegrallyQuasiGeodesicWith k k X) (x₀ : X) :
    ∀ p ∈ quasiGeodesicBoundary X,
      ∃ (g : ℕ → X) (hg : IsIntegralQuasiGeodesicRay k k g), g 1 = x₀ ∧ qgRayLimit hg = p := by
  intro p hp
  obtain ⟨t, ht⟩ := surjective_qgInverseLimitMap (x₀ := x₀) hX ⟨p, hp⟩
  exact ⟨qgThreadRay t, qgThreadRay_isIntegralQuasiGeodesicRay hX.one_le t,
    qgThreadRay_one t, congrArg Subtype.val ht⟩

end DiscreteProperInverseLimit

section GeneralMetrizability

private lemma isClosed_of_isSeparatedBy {X : Type*} [MetricSpace X]
    {s : ℝ} (hs : 0 < s) {Y : Set X} (hY : IsSeparatedBy s Y) : IsClosed Y := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hxY
  by_cases hhit : ∃ y ∈ Y, dist x y < s / 2
  · obtain ⟨y, hyY, hxy⟩ := hhit
    have hxy_pos : 0 < dist x y := dist_pos.mpr fun (h : x = y) ↦ hxY (h ▸ hyY)
    refine ⟨min (s / 2) (dist x y), lt_min (half_pos hs) hxy_pos, fun z hz hzY ↦ ?_⟩
    rw [Metric.mem_ball] at hz
    have hzx : dist z x < s / 2 := hz.trans_le (min_le_left _ _)
    have hzx_lt : dist z x < dist x y := hz.trans_le (min_le_right _ _)
    have hzy_eq : z = y := by
      by_contra hne
      linarith [hY hzY hyY hne, dist_triangle z x y]
    rw [hzy_eq, dist_comm y x] at hzx_lt
    exact (lt_irrefl _) hzx_lt
  · push Not at hhit
    exact ⟨s / 2, half_pos hs, fun z hz hzY ↦ (hhit z hzY).not_gt (by rwa [dist_comm])⟩

private lemma discreteTopology_of_isSeparatedBy {X : Type*} [MetricSpace X]
    {s : ℝ} (hs : 0 < s) {Y : Set X} (hY : IsSeparatedBy s Y) : DiscreteTopology ↥Y := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro y
  have hset : ({y} : Set ↥Y) = Subtype.val ⁻¹' Metric.ball y.1 s := by
    ext z; simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball]
    refine ⟨fun h ↦ by subst h; simpa using hs, fun hdist ↦ ?_⟩
    by_contra hne
    linarith [hY z.2 y.2 (fun h ↦ hne (Subtype.ext h))]
  rw [hset]; exact Metric.isOpen_ball.preimage continuous_subtype_val

private lemma isNet_of_univ_subset_iUnion_ball {X : Type*} [PseudoMetricSpace X] {Y : Set X}
    {r : ℝ} (hr : 0 < r) (hcov : Set.univ ⊆ ⋃ y ∈ Y, Metric.ball y r) : IsNet Y :=
  isNet_iff_exists_thickening_eq_univ.mpr ⟨r, hr, Set.eq_univ_iff_forall.mpr fun x ↦
    let ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    Metric.mem_thickening_iff.mpr ⟨y, hy, hxy⟩⟩

private lemma isIntegrallyQuasiGeodesicWith_net {X : Type*} [MetricSpace X]
    {k : ℝ} (hX : IsIntegrallyQuasiGeodesicWith k k X) {Y : Set X}
    (hcov : ∀ x : X, ∃ y ∈ Y, dist x y < 1) :
    IsIntegrallyQuasiGeodesicWith (k + 2) (k + 2) ↥Y := by
  classical
  rw [isIntegrallyQuasiGeodesicWith_iff]
  refine ⟨hX.one_le.trans (by linarith), by linarith [hX.one_le], fun y₁ y₂ ↦ ?_⟩
  obtain ⟨n, g, hg, hg1, hgn⟩ := hX.exists_seg y₁.1 y₂.1
  let g' : ℕ → ↥Y := fun i ↦ if i = 1 then y₁ else if i = n then y₂
    else ⟨Classical.choose (hcov (g i)), (Classical.choose_spec (hcov (g i))).1⟩
  have hdist1 : ∀ i, dist (g' i).1 (g i) ≤ 1 := fun i ↦ by
    dsimp only [g']; split_ifs with h1 hn
    · rw [h1, hg1, dist_self]; exact zero_le_one
    · rw [hn, hgn, dist_self]; exact zero_le_one
    · rw [dist_comm]; exact (Classical.choose_spec (hcov (g i))).2.le
  have hseg' : IsIntegralQuasiGeodesicSeg (k + 2) (k + 2) n g' := by
    rw [isIntegralQuasiGeodesicSeg_iff, isIntegralQuasiGeodesicOn_iff]
    refine ⟨hg.one_le_len, hX.one_le.trans (by linarith), by linarith [hX.one_le],
      fun i hi j hj ↦ ?_⟩
    have hlo := hg.le_dist hi.1 hi.2 hj.1 hj.2; have hhi := hg.dist_le hi.1 hi.2 hj.1 hj.2
    have hmul1 := mul_le_mul_of_nonneg_right
      (inv_anti₀ (zero_lt_one.trans_le hX.one_le) (by linarith : k ≤ k + 2))
      (abs_nonneg ((i : ℝ) - j))
    have hmul2 := mul_le_mul_of_nonneg_right (by linarith : k ≤ k + 2) (abs_nonneg ((i : ℝ) - j))
    have h1 := dist_triangle4 (g' i).1 (g i) (g j) (g' j).1
    have h2 := dist_triangle4 (g i) (g' i).1 (g' j).1 (g j)
    rw [dist_comm (g j) (g' j).1] at h1; rw [dist_comm (g i) (g' i).1] at h2
    have hi_le := hdist1 i; have hj_le := hdist1 j
    rw [Subtype.dist_eq]; exact ⟨by linarith, by linarith⟩
  refine ⟨n, g', hseg', by simp [g'], ?_⟩
  by_cases hn1 : n = 1
  · simp only [g', hn1, ↓reduceIte]; exact Subtype.ext (by rw [← hg1, ← hn1, hgn])
  · simp only [g', hn1, ↓reduceIte]

private lemma qgCompactificationMap_subtype_qgRayLimit {X : Type u} [MetricSpace X]
    {Y : Set X} {q Q : ℝ} {g : ℕ → ↥Y} (hg : IsIntegralQuasiGeodesicRay q Q g) :
    qgCompactificationMap ⟨Subtype.val, continuous_subtype_val⟩
        isometry_subtype_coe.isQuasiIsometricEmbedding (qgRayLimit hg) =
      qgRayLimit (hg.comp_isQuasiIsometricEmbedding
        isometry_subtype_coe.isQuasiIsometricEmbedding) := by
  refine eq_qgRayLimit_of_tendsto_qgUnit _ ?_
  have hc := ((qgCompactificationMap ⟨Subtype.val, continuous_subtype_val⟩
    isometry_subtype_coe.isQuasiIsometricEmbedding).continuous.tendsto (qgRayLimit hg)).comp
      (tendsto_qgUnit_qgRayLimit hg)
  simpa only [Function.comp_def, ContinuousMap.coe_mk, qgCompactificationMap_qgUnit] using hc

/-- On any proper integrally quasi-geodesic metric space, `quasiGeodesicBoundary X` is
second-countable. -/
theorem secondCountableTopology_quasiGeodesicBoundary
    {X : Type u} [MetricSpace X] [ProperSpace X] (hX : IsIntegrallyQuasiGeodesic X) :
    SecondCountableTopology (quasiGeodesicBoundary X) := by
  obtain ⟨q, Q, hqQ⟩ := isIntegrallyQuasiGeodesic_iff.mp hX
  let k : ℝ := max q Q
  obtain ⟨Y, -, hY_sep, hY_cov, -⟩ :=
    exists_maximal_isSeparatedBy (C := (Set.univ : Set X)) zero_lt_one
  have hY_closed : IsClosed Y := isClosed_of_isSeparatedBy zero_lt_one hY_sep
  have : ProperSpace ↥Y := ProperSpace.of_isClosed hY_closed
  have : DiscreteTopology ↥Y := discreteTopology_of_isSeparatedBy zero_lt_one hY_sep
  have hY_qg := isIntegrallyQuasiGeodesicWith_net (hqQ.mono (le_max_left q Q) (le_max_right q Q))
    fun x ↦ let ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hY_cov (Set.mem_univ x)); ⟨y, hy, hxy⟩
  have : SecondCountableTopology (quasiGeodesicBoundary ↥Y) :=
    secondCountableTopology_quasiGeodesicBoundary_of_discrete_proper hY_qg
  exact (qgBoundaryHomeomorphOfIsClosedNet hY_closed
    (isNet_of_univ_subset_iUnion_ball zero_lt_one hY_cov)).symm.isEmbedding.secondCountableTopology

/-- On any proper integrally quasi-geodesic metric space, `quasiGeodesicBoundary X` is
metrizable. -/
theorem metrizableSpace_quasiGeodesicBoundary
    {X : Type u} [MetricSpace X] [ProperSpace X] (hX : IsIntegrallyQuasiGeodesic X) :
    MetrizableSpace (quasiGeodesicBoundary X) :=
  have : CompactSpace (quasiGeodesicBoundary X) :=
    isCompact_iff_compactSpace.mp isCompact_quasiGeodesicBoundary
  have : SecondCountableTopology (quasiGeodesicBoundary X) :=
    secondCountableTopology_quasiGeodesicBoundary hX
  TopologicalSpace.metrizableSpace_of_continuous_surjective continuous_id Function.surjective_id

/-- **Metrizability of the quasi-geodesic compactification**: on any proper integrally
quasi-geodesic metric space, `QuasiGeodesicCompactification X` is metrizable. -/
theorem metrizableSpace_quasiGeodesicCompactification
    {X : Type u} [MetricSpace X] [ProperSpace X] (hX : IsIntegrallyQuasiGeodesic X) :
    MetrizableSpace (QuasiGeodesicCompactification X) := by
  have : SecondCountableTopology (quasiGeodesicBoundary X) :=
    secondCountableTopology_quasiGeodesicBoundary hX
  have hrem : compactificationRemainder (qgUnit (X := X)) = quasiGeodesicBoundary X := by
    rw [qgUnit_def, ← TopologicalSpace.gelfandRemainder_def, ← quasiGeodesicBoundary_def]
  have : SecondCountableTopology (compactificationRemainder (qgUnit (X := X))) :=
    (Homeomorph.setCongr hrem).isEmbedding.secondCountableTopology
  exact (isHausdorffCompactification_qgUnit (X := X)).metrizableSpace_of_remainder

/-- On any proper integrally quasi-geodesic metric space, `QuasiGeodesicCompactification X` is
second-countable. -/
theorem secondCountableTopology_quasiGeodesicCompactification
    {X : Type u} [MetricSpace X] [ProperSpace X] (hX : IsIntegrallyQuasiGeodesic X) :
    SecondCountableTopology (QuasiGeodesicCompactification X) :=
  have : MetrizableSpace (QuasiGeodesicCompactification X) :=
    metrizableSpace_quasiGeodesicCompactification hX
  inferInstance

/-- **Ray realization with explicit `(k + 2, k + 2)` bound**: on a proper `(k, k)`-integrally
quasi-geodesic metric space `X`, every point `p ∈ quasiGeodesicBoundary X` is `Metric.qgRayLimit`
of an integral `(k + 2, k + 2)`-quasi-geodesic ray starting at any basepoint `x₀ : X`. -/
theorem exists_isIntegralQuasiGeodesicRay_qgRayLimit_of_with
    {X : Type u} [MetricSpace X] [ProperSpace X] {k : ℝ}
    (hX : IsIntegrallyQuasiGeodesicWith k k X) (x₀ : X) :
    ∀ p ∈ quasiGeodesicBoundary X,
      ∃ (g : ℕ → X) (hg : IsIntegralQuasiGeodesicRay (k + 2) (k + 2) g),
        g 1 = x₀ ∧ qgRayLimit hg = p := by
  intro p hp
  obtain ⟨Y, hx₀Y, -, hY_sep, hY_cov⟩ := exists_superset_maximal_isSeparatedBy
    (A := {x₀}) (C := Set.univ) zero_lt_one (Set.subset_univ {x₀}) IsSeparatedBy.singleton
  have hY_closed : IsClosed Y := isClosed_of_isSeparatedBy zero_lt_one hY_sep
  have : ProperSpace ↥Y := ProperSpace.of_isClosed hY_closed
  have : DiscreteTopology ↥Y := discreteTopology_of_isSeparatedBy zero_lt_one hY_sep
  have hY_qg := isIntegrallyQuasiGeodesicWith_net hX fun x ↦
    let ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hY_cov (Set.mem_univ x)); ⟨y, hy, hxy⟩
  let e := qgBoundaryHomeomorphOfIsClosedNet hY_closed
    (isNet_of_univ_subset_iUnion_ball zero_lt_one hY_cov)
  obtain ⟨gY, hgY, hgY1, hlimY⟩ := qgRayLimit_surjective_of_discrete_proper hY_qg
    ⟨x₀, hx₀Y (Set.mem_singleton x₀)⟩ (e.symm ⟨p, hp⟩).1 (e.symm ⟨p, hp⟩).2
  have hg : IsIntegralQuasiGeodesicRay (k + 2) (k + 2) (Subtype.val ∘ gY) := by
    have h := hgY.comp_isQuasiIsometricEmbedding isometry_subtype_coe.isQuasiIsometricEmbedding
    rwa [one_mul, add_zero] at h
  refine ⟨Subtype.val ∘ gY, hg, congrArg Subtype.val hgY1, ?_⟩
  have hp_eq := congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)
  rw [coe_qgBoundaryHomeomorphOfIsClosedNet_apply, ← hlimY] at hp_eq
  exact (qgRayLimit_eq_of_dist_le (M := 0) hg _ fun _ _ ↦ by simp).trans
    ((qgCompactificationMap_subtype_qgRayLimit hgY).symm.trans hp_eq)

/-- **Ray realization**: on any proper integrally quasi-geodesic metric space `X`, every point
`p ∈ quasiGeodesicBoundary X` is `Metric.qgRayLimit` of an integral quasi-geodesic ray starting
at any basepoint `x₀ : X`. -/
theorem exists_isIntegralQuasiGeodesicRay_qgRayLimit
    {X : Type u} [MetricSpace X] [ProperSpace X] (hX : IsIntegrallyQuasiGeodesic X) (x₀ : X) :
    ∀ p ∈ quasiGeodesicBoundary X,
      ∃ (q Q : ℝ) (g : ℕ → X) (hg : IsIntegralQuasiGeodesicRay q Q g),
        g 1 = x₀ ∧ qgRayLimit hg = p := by
  intro p hp
  obtain ⟨q, Q, hqQ⟩ := isIntegrallyQuasiGeodesic_iff.mp hX
  obtain ⟨g, hg, hg1, hlim⟩ := exists_isIntegralQuasiGeodesicRay_qgRayLimit_of_with
    (hqQ.mono (le_max_left q Q) (le_max_right q Q)) x₀ p hp
  exact ⟨max q Q + 2, max q Q + 2, g, hg, hg1, hlim⟩

/-- **Geodesic ray realization (`PointsViaGeodesicRays`)**: on any proper geodesic metric space
`X`, every point `p ∈ quasiGeodesicBoundary X` is the limit `Metric.qgRayLimit` of an isometric
geodesic ray `γ : ℝ → X` starting at any prescribed basepoint `γ 0 = x₀`. -/
theorem exists_isGeodesicRay_qgRayLimit
    {X : Type u} [MetricSpace X] [ProperSpace X] [TauCeti.IsGeodesicSpace X] (x₀ : X) :
    ∀ p ∈ quasiGeodesicBoundary X,
      ∃ (γ : ℝ → X) (hγ : IsGeodesicRay γ),
        γ 0 = x₀ ∧ qgRayLimit hγ.isIntegralQuasiGeodesicRay = p := by
  intro p hp
  have : MetrizableSpace (QuasiGeodesicCompactification X) :=
    metrizableSpace_quasiGeodesicCompactification
      isGeodesicSpace_isIntegrallyQuasiGeodesicWith_one_one.isIntegrallyQuasiGeodesic
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
    ((denseRange_qgUnit X).closure_range ▸ Set.mem_univ p)
  choose x hx using hu_mem
  have hx_lim : Tendsto (fun n ↦ qgUnit (x n)) atTop (𝓝 p) := by simpa only [hx] using hu_lim
  have hx_dist : Tendsto (fun n ↦ dist x₀ (x n)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun R ↦ ?_
    have hK_closed : IsClosed (qgUnit '' Metric.closedBall x₀ R) :=
      ((isCompact_closedBall x₀ R).image (continuous_qgUnit X)).isClosed
    have hpK : p ∉ qgUnit '' Metric.closedBall x₀ R := by
      rintro ⟨z, -, hz⟩; exact (mem_quasiGeodesicBoundary_iff.mp hp) ⟨z, hz⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_lim (hK_closed.isOpen_compl.mem_nhds hpK))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hgt : R < dist (x n) x₀ :=
      not_le.mp fun h ↦ hN n hn ⟨x n, Metric.mem_closedBall.mpr h, rfl⟩
    rw [dist_comm] at hgt; exact hgt.le
  obtain ⟨γ, φ, _, _, hφ_strict, hγ0, hγ, -, -, hlen_end, -, hbd⟩ :=
    exists_isGeodesicRay_boundedlyApproached hx_dist
  have hlim_ray : Tendsto (fun n ↦ qgUnit (x (φ n))) atTop
      (𝓝 (qgRayLimit hγ.isIntegralQuasiGeodesicRay)) := by
    simpa only [hlen_end] using hbd.tendsto_qgRayLimit hγ.isIntegralQuasiGeodesicRay
  exact ⟨γ, hγ, hγ0, tendsto_nhds_unique hlim_ray (hx_lim.comp hφ_strict.tendsto_atTop)⟩

end GeneralMetrizability

end MetrizabilityAndRays

/-! ### 3. Quasi-isometric functoriality and invariance on boundaries -/

section QuasiIsometricInvariance

/-- Continuous map `C(quasiGeodesicBoundary X, quasiGeodesicBoundary Y)` induced by a continuous
quasi-isometric embedding `φ : C(X, Y)` between proper metric spaces. -/
noncomputable def qgBoundaryMap {X : Type u} {Y : Type v}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {L C : ℝ} (φ : C(X, Y)) (hφ : IsQuasiIsometricEmbedding L C φ) :
    C(quasiGeodesicBoundary X, quasiGeodesicBoundary Y) where
  toFun ω :=
    ⟨qgCompactificationMap φ hφ ω.1, qgCompactificationMap_mapsTo_quasiGeodesicBoundary φ hφ ω.2⟩
  continuous_toFun :=
    ((qgCompactificationMap φ hφ).continuous.comp continuous_subtype_val).subtype_mk _

theorem qgBoundaryMap_def {X : Type u} {Y : Type v}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {L C : ℝ} (φ : C(X, Y)) (hφ : IsQuasiIsometricEmbedding L C φ)
    (ω : quasiGeodesicBoundary X) :
    (qgBoundaryMap φ hφ ω : QuasiGeodesicCompactification Y) =
      qgCompactificationMap φ hφ ω.1 := by
  rfl

@[simp, grind =]
theorem coe_qgBoundaryMap_apply {X : Type u} {Y : Type v}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {L C : ℝ} (φ : C(X, Y)) (hφ : IsQuasiIsometricEmbedding L C φ)
    (ω : quasiGeodesicBoundary X) :
    (qgBoundaryMap φ hφ ω : QuasiGeodesicCompactification Y) =
      qgCompactificationMap φ hφ ω.1 := by
  rfl

@[simp]
theorem qgBoundaryMap_id {X : Type u} [MetricSpace X] [ProperSpace X] :
    qgBoundaryMap (ContinuousMap.id X) isometry_id.isQuasiIsometricEmbedding =
      ContinuousMap.id (quasiGeodesicBoundary X) := by
  ext ω f
  change qgCompactificationMap (ContinuousMap.id X) isometry_id.isQuasiIsometricEmbedding ω.1 f =
    ω.1 f
  rw [qgCompactificationMap_id, ContinuousMap.id_apply]

theorem qgBoundaryMap_comp {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    [MetricSpace Z] [ProperSpace Z] {L₁ C₁ L₂ C₂ : ℝ}
    (φ : C(X, Y)) (hφ : IsQuasiIsometricEmbedding L₁ C₁ φ)
    (ψ : C(Y, Z)) (hψ : IsQuasiIsometricEmbedding L₂ C₂ ψ) :
    qgBoundaryMap (ψ.comp φ) (hψ.comp hφ) =
      (qgBoundaryMap ψ hψ).comp (qgBoundaryMap φ hφ) := by
  ext ω f
  change qgCompactificationMap (ψ.comp φ) (hψ.comp hφ) ω.1 f =
    qgCompactificationMap ψ hψ (qgCompactificationMap φ hφ ω.1) f
  rw [qgCompactificationMap_comp, ContinuousMap.comp_apply]

theorem qgBoundaryMap_qgRayLimit {X : Type u} {Y : Type v}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {L C q Q : ℝ} (φ : C(X, Y)) (hφ : IsQuasiIsometricEmbedding L C φ)
    {g : ℕ → X} (hg : IsIntegralQuasiGeodesicRay q Q g) :
    (qgBoundaryMap φ hφ ⟨qgRayLimit hg, qgRayLimit_mem_quasiGeodesicBoundary hg⟩ :
        QuasiGeodesicCompactification Y) =
      qgRayLimit (hg.comp_isQuasiIsometricEmbedding hφ) := by
  rw [coe_qgBoundaryMap_apply]
  change qgCompactificationMap φ hφ (qgRayLimit hg) = _
  refine eq_qgRayLimit_of_tendsto_qgUnit (hg.comp_isQuasiIsometricEmbedding hφ) ?_
  have hc := ((qgCompactificationMap φ hφ).continuous.tendsto (qgRayLimit hg)).comp
    (tendsto_qgUnit_qgRayLimit hg)
  simpa only [Function.comp_def, qgCompactificationMap_qgUnit] using hc

private lemma isCoarselyProper_of_isQuasiIsometricEmbedding {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {L C : ℝ} {φ : X → Y}
    (hφ : IsQuasiIsometricEmbedding L C φ) :
    @CoarseSpace.IsCoarselyProper X Y (CoarseSpace.ofPseudoMetricSpace X)
      (CoarseSpace.ofPseudoMetricSpace Y) φ := by
  intro B hB
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    obtain ⟨R, hBR⟩ := (Metric.isBounded_iff_subset_closedBall (φ x₀)).mp
      ((CoarseSpace.isBounded_ofPseudoMetricSpace_iff).mp hB)
    refine (CoarseSpace.isBounded_ofPseudoMetricSpace_iff).mpr
      ((Metric.isBounded_iff_subset_closedBall x₀).mpr ⟨L * (max R 0 + C), fun x hx ↦ ?_⟩)
    have h1 : dist (φ x) (φ x₀) ≤ R := Metric.mem_closedBall.mp (hBR hx)
    have h2 := hφ.le_dist x x₀
    rw [dist_comm x x₀] at h2
    have h3 : L⁻¹ * dist x₀ x ≤ max R 0 + C := by linarith [le_max_left R 0]
    have h4 := mul_le_mul_of_nonneg_left h3 hφ.pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hφ.pos.ne', one_mul] at h4
    exact Metric.mem_closedBall.mpr (by rwa [dist_comm])
  · rw [not_nonempty_iff] at hX
    rw [Set.eq_empty_of_isEmpty (φ ⁻¹' B)]
    exact @CoarseSpace.isBounded_empty X (CoarseSpace.ofPseudoMetricSpace X)

/-- Continuous quasi-isometric embeddings within bounded uniform distance induce identical maps
on `quasiGeodesicBoundary X`. -/
theorem qgCompactificationMap_eqOn_quasiGeodesicBoundary_of_dist_le
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X] [MetricSpace Y]
    {L₁ C₁ L₂ C₂ D : ℝ} (φ : C(X, Y)) (hφ : IsQuasiIsometricEmbedding L₁ C₁ φ)
    (ψ : C(X, Y)) (hψ : IsQuasiIsometricEmbedding L₂ C₂ ψ)
    (hdist : ∀ x : X, dist (φ x) (ψ x) ≤ D) :
    Set.EqOn (qgCompactificationMap φ hφ) (qgCompactificationMap ψ hψ)
      (quasiGeodesicBoundary X) := by
  intro ω hω; ext f
  let _ := CoarseSpace.ofPseudoMetricSpace X
  let _ := CoarseSpace.ofPseudoMetricSpace Y
  have hclose : @CoarseSpace.IsCoarselyClose X Y (CoarseSpace.ofPseudoMetricSpace Y) φ ψ :=
    CoarseSpace.isCoarselyClose_ofPseudoMetricSpace_iff.mpr
      ⟨max D 0, le_max_right D 0, fun x ↦ (hdist x).trans (le_max_left D 0)⟩
  have hf_hig := (isGeometricallySlowlyOscillating_iff.mp (mem_qgStarSubalgebra_iff.mp f.2)).1
  have hvan := CoarseSpace.vanishesAtCoarseInfinity_sub_comp_of_isCoarselyClose
    φ.continuous ψ.continuous (isCoarselyProper_of_isQuasiIsometricEmbedding hφ) hclose hf_hig
  have hsub_coe :
      ((qgPullbackStarAlgHom φ hφ f - qgPullbackStarAlgHom ψ hψ f :
          qgStarSubalgebra X) : X →ᵇ ℂ) =
        (f : Y →ᵇ ℂ).compContinuous ⟨⇑φ, φ.continuous⟩ -
          (f : Y →ᵇ ℂ).compContinuous ⟨⇑ψ, ψ.continuous⟩ := by
    ext x; simp [qgPullbackStarAlgHom_def]
  rw [← hsub_coe] at hvan
  have hzero := (vanishesAtCoarseInfinity_iff_eq_zero_on_quasiGeodesicBoundary
    (qgPullbackStarAlgHom φ hφ f - qgPullbackStarAlgHom ψ hψ f)).mp hvan ω hω
  rw [qgExtension_apply, map_sub, sub_eq_zero] at hzero
  simpa only [qgCompactificationMap_apply_apply] using hzero

/-- Coarsely close continuous quasi-isometric embeddings induce identical boundary maps
`Metric.qgBoundaryMap`. -/
theorem qgBoundaryMap_eq_of_dist_le {X : Type u} {Y : Type v}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {L₁ C₁ L₂ C₂ D : ℝ} (φ : C(X, Y)) (hφ : IsQuasiIsometricEmbedding L₁ C₁ φ)
    (ψ : C(X, Y)) (hψ : IsQuasiIsometricEmbedding L₂ C₂ ψ)
    (hdist : ∀ x : X, dist (φ x) (ψ x) ≤ D) :
    qgBoundaryMap φ hφ = qgBoundaryMap ψ hψ :=
  ContinuousMap.ext fun ω ↦
    Subtype.ext (qgCompactificationMap_eqOn_quasiGeodesicBoundary_of_dist_le φ hφ ψ hψ hdist ω.2)

private lemma exists_closed_net_discretize_qi {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y]
    {L C : ℝ} {f : X → Y} (hf : IsQuasiIsometry L C f)
    {X₀ : Set X} (hX₀_cov : ∀ x : X, ∃ x₀ ∈ X₀, dist x x₀ < 1)
    {Y₀ : Set Y} (hY₀_cov : ∀ y : Y, ∃ y₀ ∈ Y₀, dist y y₀ < 1) :
    ∃ (f₀ : ↥X₀ → ↥Y₀),
      IsQuasiIsometry L (L + 2 * C + 2) f₀ ∧ ∀ x₀ : ↥X₀, dist (f₀ x₀).1 (f x₀.1) ≤ 1 := by
  classical
  let f₀ : ↥X₀ → ↥Y₀ :=
    fun x₀ ↦ ⟨Classical.choose (hY₀_cov (f x₀.1)), (Classical.choose_spec (hY₀_cov (f x₀.1))).1⟩
  have hf₀_dist : ∀ x₀ : ↥X₀, dist (f₀ x₀).1 (f x₀.1) ≤ 1 := fun x₀ ↦ by
    rw [dist_comm]; exact (Classical.choose_spec (hY₀_cov (f x₀.1))).2.le
  have hL1 := hf.1.one_le; have hC0 := hf.1.nonneg
  refine ⟨f₀, ⟨⟨hL1, by positivity, fun x₁ x₂ ↦ ?_⟩, fun y₀ ↦ ?_⟩, hf₀_dist⟩
  · have hlo := hf.1.le_dist x₁.1 x₂.1; have hhi := hf.1.dist_le x₁.1 x₂.1
    have h1 := dist_triangle4 (f₀ x₁).1 (f x₁.1) (f x₂.1) (f₀ x₂).1
    have h2 := dist_triangle4 (f x₁.1) (f₀ x₁).1 (f₀ x₂).1 (f x₂.1)
    rw [dist_comm (f x₂.1) (f₀ x₂).1] at h1; rw [dist_comm (f x₁.1) (f₀ x₁).1] at h2
    have hd1 := hf₀_dist x₁; have hd2 := hf₀_dist x₂
    simp only [Subtype.dist_eq]; exact ⟨by linarith, by linarith⟩
  · obtain ⟨x, hx⟩ := hf.exists_dist_le y₀.1
    obtain ⟨x₀, hx₀, hxx₀⟩ := hX₀_cov x
    refine ⟨⟨x₀, hx₀⟩, ?_⟩
    have htri := dist_triangle4 (f₀ ⟨x₀, hx₀⟩).1 (f x₀) (f x) y₀.1
    have hfx := hf.1.dist_le x₀ x
    have hxx₀' : dist x₀ x ≤ 1 := by rw [dist_comm]; exact hxx₀.le
    have hmul := mul_le_mul_of_nonneg_left hxx₀' hf.1.pos.le
    simp only [Subtype.dist_eq]; linarith [hf₀_dist ⟨x₀, hx₀⟩]

private noncomputable def chosenOneNet (X : Type u) [MetricSpace X] : Set X :=
  (exists_maximal_isSeparatedBy (C := (Set.univ : Set X)) zero_lt_one).choose

private lemma chosenOneNet_spec (X : Type u) [MetricSpace X] :
    IsSeparatedBy 1 (chosenOneNet X) ∧ Set.univ ⊆ ⋃ x ∈ chosenOneNet X, Metric.ball x 1 :=
  let h := (exists_maximal_isSeparatedBy (C := (Set.univ : Set X)) zero_lt_one).choose_spec
  ⟨h.2.1, h.2.2.1⟩

private lemma chosenOneNet_isClosed (X : Type u) [MetricSpace X] : IsClosed (chosenOneNet X) :=
  isClosed_of_isSeparatedBy zero_lt_one (chosenOneNet_spec X).1

private lemma chosenOneNet_isNet (X : Type u) [MetricSpace X] : IsNet (chosenOneNet X) :=
  isNet_of_univ_subset_iUnion_ball zero_lt_one (chosenOneNet_spec X).2

private lemma chosenOneNet_forall_dist_lt (X : Type u) [MetricSpace X] (x : X) :
    ∃ x₀ ∈ chosenOneNet X, dist x x₀ < 1 :=
  let ⟨x₀, hx₀, hxx₀⟩ := Set.mem_iUnion₂.mp ((chosenOneNet_spec X).2 (Set.mem_univ x))
  ⟨x₀, hx₀, hxx₀⟩

private noncomputable def chosenDiscreteQI {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y]
    {L C : ℝ} {f : X → Y} (hf : IsQuasiIsometry L C f) :
    ↥(chosenOneNet X) → ↥(chosenOneNet Y) :=
  (exists_closed_net_discretize_qi hf
    (chosenOneNet_forall_dist_lt X) (chosenOneNet_forall_dist_lt Y)).choose

private lemma chosenDiscreteQI_spec {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y]
    {L C : ℝ} {f : X → Y} (hf : IsQuasiIsometry L C f) :
    IsQuasiIsometry L (L + 2 * C + 2) (chosenDiscreteQI hf) ∧
      ∀ x₀ : ↥(chosenOneNet X), dist (chosenDiscreteQI hf x₀).1 (f x₀.1) ≤ 1 :=
  (exists_closed_net_discretize_qi hf
    (chosenOneNet_forall_dist_lt X) (chosenOneNet_forall_dist_lt Y)).choose_spec

private noncomputable def chosenBoundaryEquiv {X : Type u} {Y : Type v}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]
    {L C : ℝ} {f : X → Y} (hf : IsQuasiIsometry L C f) :
    quasiGeodesicBoundary ↥(chosenOneNet X) ≃ₜ quasiGeodesicBoundary ↥(chosenOneNet Y) :=
  have : ProperSpace ↥(chosenOneNet X) := ProperSpace.of_isClosed (chosenOneNet_isClosed X)
  have : DiscreteTopology ↥(chosenOneNet X) :=
    discreteTopology_of_isSeparatedBy zero_lt_one (chosenOneNet_spec X).1
  have : ProperSpace ↥(chosenOneNet Y) := ProperSpace.of_isClosed (chosenOneNet_isClosed Y)
  have : DiscreteTopology ↥(chosenOneNet Y) :=
    discreteTopology_of_isSeparatedBy zero_lt_one (chosenOneNet_spec Y).1
  let hf₀ := (chosenDiscreteQI_spec hf).1
  let hg₀_ex := hf₀.exists_quasiInverse
  have hg₀ := hg₀_ex.choose_spec.1
  let φ : C(↥(chosenOneNet X), ↥(chosenOneNet Y)) :=
    ⟨chosenDiscreteQI hf, continuous_of_discreteTopology⟩
  let ψ : C(↥(chosenOneNet Y), ↥(chosenOneNet X)) :=
    ⟨hg₀_ex.choose, continuous_of_discreteTopology⟩
  let fBdry := qgBoundaryMap φ hf₀.isQuasiIsometricEmbedding
  let gBdry := qgBoundaryMap ψ hg₀.isQuasiIsometricEmbedding
  have hgf_eq : gBdry.comp fBdry = ContinuousMap.id _ := by
    dsimp only [fBdry, gBdry]; rw [← qgBoundaryMap_comp]
    exact (qgBoundaryMap_eq_of_dist_le (ψ.comp φ) (hg₀.1.comp hf₀.1)
      (ContinuousMap.id _) isometry_id.isQuasiIsometricEmbedding
      hg₀_ex.choose_spec.2.2).trans qgBoundaryMap_id
  have hfg_eq : fBdry.comp gBdry = ContinuousMap.id _ := by
    dsimp only [fBdry, gBdry]; rw [← qgBoundaryMap_comp]
    exact (qgBoundaryMap_eq_of_dist_le (φ.comp ψ) (hf₀.1.comp hg₀.1)
      (ContinuousMap.id _) isometry_id.isQuasiIsometricEmbedding
      hg₀_ex.choose_spec.2.1).trans qgBoundaryMap_id
  { toFun := fBdry
    invFun := gBdry
    left_inv := fun ω ↦ DFunLike.congr_fun hgf_eq ω
    right_inv := fun ω ↦ DFunLike.congr_fun hfg_eq ω
    continuous_toFun := fBdry.continuous
    continuous_invFun := gBdry.continuous }

/-- **Quasi-isometry boundary homeomorphism (explicit map)**: any `(L, C)`-quasi-isometry
`f : X → Y` between proper metric spaces induces a canonical homeomorphism
`quasiGeodesicBoundary X ≃ₜ quasiGeodesicBoundary Y`. -/
noncomputable def IsQuasiIsometry.qgBoundaryHomeomorph
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X]
    [MetricSpace Y] [ProperSpace Y] {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometry L C f) :
    quasiGeodesicBoundary X ≃ₜ quasiGeodesicBoundary Y :=
  (qgBoundaryHomeomorphOfIsClosedNet
    (chosenOneNet_isClosed X) (chosenOneNet_isNet X)).symm.trans
    ((chosenBoundaryEquiv hf).trans
      (qgBoundaryHomeomorphOfIsClosedNet (chosenOneNet_isClosed Y) (chosenOneNet_isNet Y)))

@[simp, grind =]
theorem IsQuasiIsometry.qgBoundaryHomeomorph_qgRayLimit
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X]
    [MetricSpace Y] [ProperSpace Y] {L C q Q : ℝ} {f : X → Y}
    (hf : IsQuasiIsometry L C f) {g : ℕ → X} (hg : IsIntegralQuasiGeodesicRay q Q g) :
    (hf.qgBoundaryHomeomorph ⟨qgRayLimit hg, qgRayLimit_mem_quasiGeodesicBoundary hg⟩ :
        QuasiGeodesicCompactification Y) =
      qgRayLimit (hg.comp_isQuasiIsometricEmbedding hf.isQuasiIsometricEmbedding) := by
  classical
  have : ProperSpace ↥(chosenOneNet X) := ProperSpace.of_isClosed (chosenOneNet_isClosed X)
  have : ProperSpace ↥(chosenOneNet Y) := ProperSpace.of_isClosed (chosenOneNet_isClosed Y)
  have : DiscreteTopology ↥(chosenOneNet X) :=
    discreteTopology_of_isSeparatedBy zero_lt_one (chosenOneNet_spec X).1
  let pX : X → ↥(chosenOneNet X) := fun x ↦
    ⟨Classical.choose (chosenOneNet_forall_dist_lt X x),
      (Classical.choose_spec (chosenOneNet_forall_dist_lt X x)).1⟩
  let g₀ : ℕ → ↥(chosenOneNet X) := pX ∘ g
  have hpX_dist : ∀ x : X, dist x (pX x).1 ≤ 1 :=
    fun x ↦ (Classical.choose_spec (chosenOneNet_forall_dist_lt X x)).2.le
  have hg₀_ray : IsIntegralQuasiGeodesicRay (q + 2) (Q + 2) g₀ := by
    have h := isIntegralQuasiGeodesicOn_comp_net hg.isIntegralQuasiGeodesicOn zero_le_one hpX_dist
    rw [mul_one] at h; exact isIntegralQuasiGeodesicRay_iff.mpr h
  let eX := qgBoundaryHomeomorphOfIsClosedNet (chosenOneNet_isClosed X) (chosenOneNet_isNet X)
  let eY := qgBoundaryHomeomorphOfIsClosedNet (chosenOneNet_isClosed Y) (chosenOneNet_isNet Y)
  have heX_val :
      eX ⟨qgRayLimit hg₀_ray, qgRayLimit_mem_quasiGeodesicBoundary hg₀_ray⟩ =
        ⟨qgRayLimit hg, qgRayLimit_mem_quasiGeodesicBoundary hg⟩ := by
    apply Subtype.ext
    rw [coe_qgBoundaryHomeomorphOfIsClosedNet_apply,
      qgCompactificationMap_subtype_qgRayLimit hg₀_ray]
    exact qgRayLimit_eq_of_dist_le (M := 1) _ _ fun n _ ↦ by
      dsimp only [Function.comp_apply, g₀]; rw [dist_comm]; exact hpX_dist (g n)
  have hcomp :
      hf.qgBoundaryHomeomorph ⟨qgRayLimit hg, qgRayLimit_mem_quasiGeodesicBoundary hg⟩ =
        eY (chosenBoundaryEquiv hf
          ⟨qgRayLimit hg₀_ray, qgRayLimit_mem_quasiGeodesicBoundary hg₀_ray⟩) := by
    change eY (chosenBoundaryEquiv hf
      (eX.symm ⟨qgRayLimit hg, qgRayLimit_mem_quasiGeodesicBoundary hg⟩)) = _
    rw [eX.symm_apply_eq.mpr heX_val.symm]
  have hchosen :
      chosenBoundaryEquiv hf ⟨qgRayLimit hg₀_ray, qgRayLimit_mem_quasiGeodesicBoundary hg₀_ray⟩ =
        qgBoundaryMap ⟨chosenDiscreteQI hf, continuous_of_discreteTopology⟩
          (chosenDiscreteQI_spec hf).1.isQuasiIsometricEmbedding
          ⟨qgRayLimit hg₀_ray, qgRayLimit_mem_quasiGeodesicBoundary hg₀_ray⟩ := rfl
  rw [hcomp, hchosen, coe_qgBoundaryHomeomorphOfIsClosedNet_apply]
  have hf₀_ray := hg₀_ray.comp_isQuasiIsometricEmbedding
    (chosenDiscreteQI_spec hf).1.isQuasiIsometricEmbedding
  have hsub_eq :
      qgBoundaryMap ⟨chosenDiscreteQI hf, continuous_of_discreteTopology⟩
        (chosenDiscreteQI_spec hf).1.isQuasiIsometricEmbedding
        ⟨qgRayLimit hg₀_ray, qgRayLimit_mem_quasiGeodesicBoundary hg₀_ray⟩ =
        ⟨qgRayLimit hf₀_ray, qgRayLimit_mem_quasiGeodesicBoundary hf₀_ray⟩ :=
    Subtype.ext (qgBoundaryMap_qgRayLimit ⟨chosenDiscreteQI hf, continuous_of_discreteTopology⟩
      (chosenDiscreteQI_spec hf).1.isQuasiIsometricEmbedding hg₀_ray)
  rw [hsub_eq, qgCompactificationMap_subtype_qgRayLimit hf₀_ray]
  refine qgRayLimit_eq_of_dist_le (M := 1 + L * 1 + C) _ _ fun n _ ↦ ?_
  change dist (chosenDiscreteQI hf (pX (g n))).1 (f (g n)) ≤ 1 + L * 1 + C
  have h1 := (chosenDiscreteQI_spec hf).2 (pX (g n))
  have h2 := hf.1.dist_le (pX (g n)).1 (g n)
  have hdist_gn : dist (pX (g n)).1 (g n) ≤ 1 := by rw [dist_comm]; exact hpX_dist (g n)
  have h3 := mul_le_mul_of_nonneg_left hdist_gn hf.1.pos.le
  linarith [dist_triangle (chosenDiscreteQI hf (pX (g n))).1 (f (pX (g n)).1) (f (g n))]

/-- **Quasi-isometry invariance of the quasi-geodesic boundary (`QGBdAreHomeo`)**:
quasi-isometric proper metric spaces have homeomorphic quasi-geodesic boundaries. -/
noncomputable def qgBoundaryHomeomorphOfQuasiIsometry
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X]
    [MetricSpace Y] [ProperSpace Y] (hXY : IsQuasiIsometric X Y) :
    quasiGeodesicBoundary X ≃ₜ quasiGeodesicBoundary Y :=
  hXY.choose_spec.choose_spec.choose_spec.qgBoundaryHomeomorph

theorem qgBoundaryHomeomorphOfQuasiIsometry_def
    {X : Type u} {Y : Type v} [MetricSpace X] [ProperSpace X]
    [MetricSpace Y] [ProperSpace Y] (hXY : IsQuasiIsometric X Y) :
    qgBoundaryHomeomorphOfQuasiIsometry hXY =
      hXY.choose_spec.choose_spec.choose_spec.qgBoundaryHomeomorph := by
  rfl

end QuasiIsometricInvariance

/-! ### 4. Concrete metrizability, geodesic ray, and QI-homeomorphism witnesses -/

section Witnesses

/-- Positive metrizability witness: `QuasiGeodesicCompactification ℝ` is metrizable. -/
theorem metrizableSpace_quasiGeodesicCompactification_real :
    MetrizableSpace (QuasiGeodesicCompactification ℝ) :=
  metrizableSpace_quasiGeodesicCompactification
    isGeodesicSpace_isIntegrallyQuasiGeodesicWith_one_one.isIntegrallyQuasiGeodesic

/-- Positive geodesic-ray witness: every point of `quasiGeodesicBoundary ℝ` is realized by an
isometric geodesic ray from `0`. -/
theorem exists_isGeodesicRay_qgRayLimit_real (p : quasiGeodesicBoundary ℝ) :
    ∃ (γ : ℝ → ℝ) (hγ : IsGeodesicRay γ),
      γ 0 = 0 ∧ qgRayLimit hγ.isIntegralQuasiGeodesicRay = p.1 :=
  exists_isGeodesicRay_qgRayLimit (0 : ℝ) p.1 p.2

/-- Positive QI-invariance witness: `quasiGeodesicBoundary ℤ` is homeomorphic to
`quasiGeodesicBoundary ℝ`, hence nontrivial. -/
theorem nontrivial_quasiGeodesicBoundary_int : Nontrivial (quasiGeodesicBoundary ℤ) := by
  have := quasiGeodesicBoundary_real_nontrivial
  exact (qgBoundaryHomeomorphOfQuasiIsometry isQuasiIsometric_int_real).symm.injective.nontrivial

end Witnesses

end Metric
