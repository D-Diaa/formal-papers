module

public import PaperLib.Topology.FixedPoint.EquivariantRetract.Defs
public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient
public import TauCeti.Geometry.Lie.Subgroup.CartanChart

import PaperLib.Topology.FixedPoint.EquivariantRetract.Extension
import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric
import PaperLib.Topology.Algebra.OrbitSpaceCompact.ProperProjection
import Mathlib.Topology.Compactness.Paracompact
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Homotopy.HurewiczFibration.LocallyTrivial

/-!
# Equivariant Retracts for Normed $G$-Spaces and Compact Lie Quotients

Haar-averaged equivariant extension for normed $G$-spaces, Cartan local product homeomorphisms
for closed subgroups of Lie groups, Palais' theorem that compact Lie groups and Lie quotients
$G / N$ are $G$-ANRs, $G$-equivariant homotopy lifting for Lie quotient maps and tower
transitions, local connectivity of $G$-ANRs, and `Circle` / `CantorGroup` witnesses.

## Main definitions

No new type or predicate definitions; this module proves extension, local product, $G$-ANR,
homotopy-lifting, and local-connectivity theorems for `PaperLib.TopologicalSpace.IsEquivariantANR`,
`PaperLib.TopologicalSpace.IsEquivariantAE`, and `PaperLib.TopologicalSpace.IsEquivariantAR`.

## Main results

- `PaperLib.TopologicalSpace.exists_extension_of_continuousSMul_normedSpace`,
  `PaperLib.TopologicalSpace.isEquivariantAE_of_continuousSMul_normedSpace`,
  `PaperLib.TopologicalSpace.isEquivariantAR_of_continuousSMul_normedSpace`: Haar-averaged
  equivariant Dugundji extension for complete real normed $G$-spaces.
- `PaperLib.TopologicalSpace.exists_open_mul_lieExp_homeomorph`,
  `PaperLib.TopologicalSpace.exists_open_lieExp_mul_homeomorph`: Cartan local exponential product
  homeomorphisms for closed subgroups of finite-dimensional smooth real Lie groups.
- `PaperLib.TopologicalSpace.IsEquivariantANR.of_compactLieGroup_hom`,
  `PaperLib.TopologicalSpace.IsEquivariantANR.of_isLieQuotientKernel`,
  `PaperLib.TopologicalSpace.IsEquivariantANR.of_compact_isFiniteDimRealLieGroup`: Palais' theorem
  that compact Lie groups and compact Lie quotients $G / N$ are $G$-ANR spaces.
- `PaperLib.EquivariantHomotopy.exists_lift_quotientMk`,
  `PaperLib.EquivariantHomotopy.exists_lift_towerTransitionMap`: $G$-equivariant homotopy lifting
  for Lie quotient projections and tower transition maps.
- `PaperLib.TopologicalSpace.IsEquivariantANR.locallyConnectedSpace`,
  `PaperLib.TopologicalSpace.isEquivariantANR_circle_self`,
  `PaperLib.TopologicalSpace.not_locallyConnectedSpace_cantorGroup`,
  `PaperLib.TopologicalSpace.not_isEquivariantANR_cantorGroup_self`: local connectivity of
  $G$-ANRs and concrete `Circle` / `CantorGroup` witnesses.

## References

- Richard S. Palais, *The classification of $G$-spaces*, Memoirs of the American Mathematical
  Society, No. 36 (1960).
- James Dugundji, *An extension of Tietze's theorem*, Pacific Journal of Mathematics 1 (1951),
  353–367.
- Tammo tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics 8, Walter de
  Gruyter, Berlin (1987).
- John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, New York (2012).
-/

public section

open Filter Metric MulAction OptimalTransport Set TopologicalGroup
open _root_.TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise Topology

noncomputable section

universe u v w

/-! ### 1. Haar-Averaged Equivariant Extension for Normed $G$-Spaces -/

namespace PaperLib.TopologicalSpace

section HaarExtension

variable {G : Type v} {E : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [DistribMulAction G E] [SMulCommClass ℝ G E] [ContinuousSMul G E]

/-- **Haar-averaged equivariant extension**: for compact `G`, complete normed linear `G`-space
`E`, and metrizable `G`-space `Z`, any continuous equivariant map on a closed `G`-invariant
subset `A ⊆ Z` extends globally and equivariantly to `Z`. -/
theorem exists_extension_of_continuousSMul_normedSpace {Z : Type w} [TopologicalSpace Z]
    [MetrizableSpace Z] [MulAction G Z] [ContinuousSMul G Z] {A : SubMulAction G Z}
    (hA : IsClosed (A : Set Z)) (f : EquivariantMap G A E) :
    ∃ F : EquivariantMap G Z E, ∀ a : A, F a.1 = f a := by
  obtain ⟨F₀, hF₀, -⟩ := dugundji_extension_space hA f.toContinuousMap
  let _ : MeasurableSpace G := borel G; have _ : BorelSpace G := ⟨rfl⟩
  let φ : Z → C(G, E) := fun z ↦ ⟨fun g ↦ g⁻¹ • F₀ (g • z),
    continuous_inv.smul (F₀.continuous.comp (continuous_id.smul continuous_const))⟩
  let F_fun : Z → E := fun z ↦ TauCeti.haarAverage G (𝕜 := ℝ) (φ z)
  have hF_cont : Continuous F_fun := continuous_iff_continuousAt.mpr fun z₀ ↦ by
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    let W : Set (G × Z) := {p | dist (p.1⁻¹ • F₀ (p.1 • p.2)) (p.1⁻¹ • F₀ (p.1 • z₀)) < ε / 2}
    have hW_open : IsOpen W := isOpen_lt
      ((continuous_fst.inv.smul (F₀.continuous.comp (continuous_fst.smul continuous_snd))).dist
        (continuous_fst.inv.smul (F₀.continuous.comp (continuous_fst.smul continuous_const))))
      continuous_const
    have hsub : (Set.univ : Set G) ×ˢ ({z₀} : Set Z) ⊆ W := by
      rintro ⟨g, _⟩ ⟨-, rfl⟩; simpa [W] using half_pos hε
    obtain ⟨_, V, -, hV_open, hU_univ, hz₀_V, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hW_open hsub
    filter_upwards [hV_open.mem_nhds (hz₀_V rfl)] with z hz
    have hφ_le : ‖φ z - φ z₀‖ ≤ ε / 2 := (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun g ↦
      by rw [ContinuousMap.sub_apply, ← dist_eq_norm]; exact (@hUV (g, z) ⟨hU_univ ⟨⟩, hz⟩).le
    have hdist : dist (F_fun z) (F_fun z₀) ≤ ‖φ z - φ z₀‖ := by
      rw [dist_eq_norm]; simpa only [F_fun, ← map_sub] using
        TauCeti.norm_haarAverage_apply_le G (𝕜 := ℝ) (φ z - φ z₀)
    exact (hdist.trans hφ_le).trans_lt (half_lt_self hε)
  have hF_smul : ∀ (h : G) (z : Z), F_fun (h • z) = h • F_fun z := fun h z ↦ by
    let Lh : E →L[ℝ] E :=
      { toFun := fun v ↦ h • v, map_add' := smul_add h
        map_smul' := fun r v ↦ (smul_comm r h v).symm, cont := continuous_const_smul h }
    have hφ_eq : φ (h • z) = ((Lh : C(E, E)).comp (φ z)).comp (ContinuousMap.mulRight h) := by
      ext g; change g⁻¹ • F₀ (g • (h • z)) = h • ((g * h)⁻¹ • F₀ ((g * h) • z))
      rw [mul_smul, ← mul_smul h (g * h)⁻¹ _, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    calc
      F_fun (h • z) = TauCeti.haarAverage G (𝕜 := ℝ)
          (((Lh : C(E, E)).comp (φ z)).comp (ContinuousMap.mulRight h)) := by
            dsimp only [F_fun]; rw [hφ_eq]
      _ = TauCeti.haarAverage G (𝕜 := ℝ) ((Lh : C(E, E)).comp (φ z)) :=
          TauCeti.haarAverage_comp_mulRight G (𝕜 := ℝ) _ h
      _ = h • F_fun z := ContinuousLinearMap.haarAverage_comp_comm G Lh (φ z)
  refine ⟨⟨⟨F_fun, hF_cont⟩, hF_smul⟩, fun a ↦ ?_⟩
  have hφ_const : φ a.1 = ContinuousMap.const G (f a) := ContinuousMap.ext fun g ↦ by
    have h1 : F₀ ((g • a).1) = f (g • a) := congrArg (fun ψ : C(A, E) ↦ ψ (g • a)) hF₀
    change g⁻¹ • F₀ ((g • a).1) = f a; rw [h1, f.map_smul, inv_smul_smul]
  change F_fun a.1 = f a; dsimp only [F_fun]; rw [hφ_const, TauCeti.haarAverage_const]

/-- Every complete real normed space with a continuous linear `G`-action is a `G`-AE space. -/
theorem isEquivariantAE_of_continuousSMul_normedSpace : IsEquivariantAE G E :=
  ⟨inferInstance, fun _ _ _ _ _ _ hA f ↦ exists_extension_of_continuousSMul_normedSpace hA f⟩

/-- Every complete real normed space with a continuous linear `G`-action is a `G`-AR space. -/
theorem isEquivariantAR_of_continuousSMul_normedSpace : IsEquivariantAR G E :=
  isEquivariantAR_of_metrizableSpace_of_ae isEquivariantAE_of_continuousSMul_normedSpace

end HaarExtension

/-! ### 2. Cartan Local Product Homeomorphisms -/

section CartanProduct

/-- **Cartan local product homeomorphism (`m * exp z`)**: for a closed subgroup `M ≤ L`, there
exist a Lie complement `q`, an open `0`-neighborhood `B ⊆ q`, and an open neighborhood `W ⊇ M` in
`L` with `(m, z) ↦ m * lieExp z` a homeomorphism `M × B ≃ₜ W`. -/
theorem exists_open_mul_lieExp_homeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L]
    [LieGroup 𝓘(ℝ, E) ∞ L] {M : Subgroup L} (hM : IsClosed (M : Set L)) :
    let _ : T2Space L := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
    let _ : ContMDiffMul 𝓘(ℝ, E) 1 L := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
    let _ : BoundarylessManifold 𝓘(ℝ, E) L := ContMDiffMul.boundarylessManifold
    ∃ (q : Submodule ℝ (LeftInvariantDerivation 𝓘(ℝ, E) L))
      (B : Opens q) (W : Opens L) (e : M × B ≃ₜ W),
      IsCompl (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) M).toSubmodule q ∧
      (0 : q) ∈ B ∧ (M : Set L) ⊆ (W : Set L) ∧
      ∀ (m : M) (z : B),
        (e (m, z) : L) = (m : L) * lieExp (I := 𝓘(ℝ, E)) (z.1 : _) := by
  let _ : T2Space L := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  let _ : ContMDiffMul 𝓘(ℝ, E) 1 L := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
  let _ : BoundarylessManifold 𝓘(ℝ, E) L := ContMDiffMul.boundarylessManifold
  dsimp only; let _ : IsTopologicalGroup L := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let expL : LeftInvariantDerivation 𝓘(ℝ, E) L → L := lieExp (I := 𝓘(ℝ, E))
  let p := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) M).toSubmodule
  obtain ⟨q, ε, hpq, hε, hsep, hf⟩ :=
    TauCeti.Lie.exists_complement_data_of_isClosed_subgroup (I := 𝓘(ℝ, E)) hM
  let Φ := hf.localInverse.toOpenPartialHomeomorph
  have hΦ_src : Φ.source = _ := hf.localInverse.toOpenPartialHomeomorph_source
  have hΦ_tgt : Φ.target = _ := hf.localInverse.toOpenPartialHomeomorph_target
  have hΦ_coe : ∀ x : L, Φ x = hf.localInverse x :=
    congrFun hf.localInverse.toFun'_toOpenPartialHomeomorph
  have hΦ_1 : Φ 1 = 0 := by
    rw [hΦ_coe]; simpa only [Submodule.lieExpMulLieExp_zero] using
      hf.localInverse_left_inv (x' := (0 : p × q)) hf.localInverse_mem_target
  have htgt_nhds : Φ.target ∈ 𝓝 (0 : p × q) :=
    Φ.open_target.mem_nhds (hΦ_tgt ▸ hf.localInverse_mem_target)
  rw [nhds_prod_eq] at htgt_nhds
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := Filter.mem_prod_iff.mp htgt_nhds
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨r₂₀, hr₂₀, hr₂₀_sub⟩ := Metric.mem_nhds_iff.mp hU₂
  let r₂ : ℝ := min r₂₀ ε; have hr₂ : 0 < r₂ := lt_min hr₂₀ hε
  have hball_tgt : (ball (0 : p) r₁ ×ˢ ball (0 : q) r₂) ⊆ Φ.target := fun ⟨_, _⟩ ⟨ha, hb⟩ ↦
    hU_sub ⟨hr₁_sub ha, hr₂₀_sub (ball_subset_ball (min_le_left _ _) hb)⟩
  let S₀ : Set L := Φ.source ∩ Φ ⁻¹' (ball (0 : p) r₁ ×ˢ ball (0 : q) r₂)
  have hS₀_open : IsOpen S₀ :=
    Φ.continuousOn.isOpen_inter_preimage Φ.open_source (isOpen_ball.prod isOpen_ball)
  have h1_S₀ : (1 : L) ∈ S₀ :=
    ⟨by rw [hΦ_src]; simpa only [Submodule.lieExpMulLieExp_zero] using hf.localInverse_mem_source,
      by rw [Set.mem_preimage, hΦ_1]; exact ⟨mem_ball_self hr₁, mem_ball_self hr₂⟩⟩
  have hexp_cont : Continuous (fun z : q ↦ expL z.1) :=
    (contMDiff_lieExp (I := 𝓘(ℝ, E)) (G := L)).continuous.comp continuous_subtype_val
  have hpre_nhds :
      ((fun pq : q × q ↦ expL pq.1.1 * (expL pq.2.1)⁻¹) ⁻¹' S₀) ∈ 𝓝 ((0 : q), (0 : q)) :=
    ((hexp_cont.comp continuous_fst).mul (hexp_cont.comp continuous_snd).inv).continuousAt
      |>.preimage_mem_nhds (by simpa [S₀] using hS₀_open.mem_nhds h1_S₀)
  rw [nhds_prod_eq] at hpre_nhds
  obtain ⟨V₀, hV₀, hV₀_sub⟩ := Filter.mem_prod_same_iff.mp hpre_nhds
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hV₀
  let δ : ℝ := min δ₀ r₂
  have hpair_S₀ : ∀ z₁ z₂ : q, z₁ ∈ ball (0 : q) δ → z₂ ∈ ball (0 : q) δ →
      expL z₁.1 * (expL z₂.1)⁻¹ ∈ S₀ := fun z₁ z₂ hz₁ hz₂ ↦
    @hV₀_sub (z₁, z₂) ⟨hδ₀_sub (ball_subset_ball (min_le_left _ _) hz₁),
      hδ₀_sub (ball_subset_ball (min_le_left _ _) hz₂)⟩
  let B : Opens q := ⟨ball (0 : q) δ, isOpen_ball⟩
  have h0B : (0 : q) ∈ B := mem_ball_self (lt_min hδ₀ hr₂)
  let μ : M × B → L := fun ⟨m, z⟩ ↦ (m : L) * expL z.1.1
  have hμ_inj : Function.Injective μ := by
    rintro ⟨m₁, z₁⟩ ⟨m₂, z₂⟩ heq
    let w : L := (m₁ : L)⁻¹ * (m₂ : L)
    have hw_eq : w = expL z₁.1.1 * (expL z₂.1.1)⁻¹ := by
      dsimp only [μ] at heq
      have h1 : expL z₁.1.1 = w * expL z₂.1.1 := by
        simpa [w, mul_assoc] using congrArg ((m₁ : L)⁻¹ * ·) heq
      exact eq_mul_inv_iff_mul_eq.mpr h1.symm
    have hw_S₀ : w ∈ S₀ := hw_eq ▸ hpair_S₀ z₁.1 z₂.1 z₁.2 z₂.2
    have hw_prod : expL (Φ w).1.1 * expL (Φ w).2.1 = w := by
      simpa only [hΦ_coe, Submodule.lieExpMulLieExp_apply] using
        hf.localInverse_right_inv (hΦ_src ▸ hw_S₀.1)
    have hΦ2_M : expL (Φ w).2.1 ∈ M := eq_inv_mul_of_mul_eq hw_prod ▸ M.mul_mem
      (M.inv_mem (TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hM (Φ w).1.2))
      (M.mul_mem (M.inv_mem m₁.2) m₂.2)
    have hΦ2_zero : (Φ w).2 = 0 := Subtype.ext <| (hsep _ (Φ w).2.2 <| by
      simpa only [mem_ball, dist_zero_right, Submodule.norm_coe] using
        ball_subset_ball (min_le_right _ _) hw_S₀.2.2).mp hΦ2_M
    have hw_exp : w = expL (Φ w).1.1 := by
      rw [hΦ2_zero, Submodule.coe_zero, show expL 0 = 1 from lieExp_zero, mul_one] at hw_prod
      exact hw_prod.symm
    have hprod_eq : Submodule.lieExpMulLieExp p q ((Φ w).1, z₂.1) =
        Submodule.lieExpMulLieExp p q (0, z₁.1) := by
      rw [Submodule.lieExpMulLieExp_apply, Submodule.lieExpMulLieExp_apply, Submodule.coe_zero,
        lieExp_zero, one_mul]; dsimp only [expL] at hw_exp hw_eq
      rw [← hw_exp]; exact eq_mul_inv_iff_mul_eq.mp hw_eq
    have heq_pair := congrArg hf.localInverse hprod_eq
    rw [hf.localInverse_left_inv (hΦ_tgt ▸ hball_tgt
        ⟨hw_S₀.2.1, ball_subset_ball (min_le_right _ _) (show z₂.1 ∈ ball (0 : q) δ from z₂.2)⟩),
      hf.localInverse_left_inv (hΦ_tgt ▸ hball_tgt ⟨mem_ball_self hr₁,
        ball_subset_ball (min_le_right _ _) (show z₁.1 ∈ ball (0 : q) δ from z₁.2)⟩)] at heq_pair
    have hw_one : w = 1 := by
      rw [hw_exp, congrArg Prod.fst heq_pair, Submodule.coe_zero]; simp [expL]
    exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp hw_one))
      (Subtype.ext (congrArg Prod.snd heq_pair).symm)
  have hμ_open : IsOpenMap μ := fun U hU ↦ isOpen_iff_mem_nhds.mpr <| by
    rintro y ⟨⟨m₀, z₀⟩, hmzU, rfl⟩
    obtain ⟨V_M, V_B, hVM_open, hVB_open, hm₀_V, hz₀_V, hV_sub⟩ :=
      isOpen_prod_iff.mp hU m₀ z₀ hmzU
    obtain ⟨V_L, hVL_open, hVL_eq⟩ := isOpen_induced_iff.mp hVM_open
    have hm₀_VL : (m₀ : L) ∈ V_L := by rwa [← hVL_eq] at hm₀_V
    have hpre_p : (fun x : p ↦ (m₀ : L) * expL x.1) ⁻¹' V_L ∈ 𝓝 (0 : p) :=
      (continuous_const.mul ((contMDiff_lieExp (I := 𝓘(ℝ, E)) (G := L)).continuous.comp
        continuous_subtype_val)).continuousAt.preimage_mem_nhds
        (by simpa [expL] using hVL_open.mem_nhds hm₀_VL)
    obtain ⟨r₁', hr₁', hr₁'_sub⟩ := Metric.mem_nhds_iff.mp hpre_p
    let O : Set L := Φ.source ∩ Φ ⁻¹' (ball (0 : p) (min r₁' r₁) ×ˢ (Subtype.val '' V_B))
    have hO_open : IsOpen O := Φ.continuousOn.isOpen_inter_preimage Φ.open_source
      (isOpen_ball.prod (B.isOpen.isOpenMap_subtype_val V_B hVB_open))
    have hz₀_Φ : Φ (expL z₀.1.1) = (0, z₀.1) := by
      rw [hΦ_coe]; simpa only [Submodule.lieExpMulLieExp_apply, Submodule.coe_zero, lieExp_zero,
        one_mul] using hf.localInverse_left_inv (x' := ((0 : p), z₀.1))
        (hΦ_tgt ▸ hball_tgt ⟨mem_ball_self hr₁,
          ball_subset_ball (min_le_right _ _) (show z₀.1 ∈ ball (0 : q) δ from z₀.2)⟩)
    have hz₀_O : expL z₀.1.1 ∈ O :=
      ⟨(by simpa [expL] using hpair_S₀ z₀.1 0 z₀.2 h0B : expL z₀.1.1 ∈ S₀).1,
        by rw [Set.mem_preimage, hz₀_Φ]; exact ⟨mem_ball_self (lt_min hr₁' hr₁), z₀, hz₀_V, rfl⟩⟩
    refine Filter.mem_of_superset
      (((Homeomorph.mulLeft (m₀ : L)).isOpenMap O hO_open).mem_nhds ⟨_, hz₀_O, rfl⟩) ?_
    rintro _ ⟨x, hxO, rfl⟩
    have hx_prod : expL (Φ x).1.1 * expL (Φ x).2.1 = x := by
      simpa only [hΦ_coe, Submodule.lieExpMulLieExp_apply] using
        hf.localInverse_right_inv (hΦ_src ▸ hxO.1)
    have hm₁_M : (m₀ : L) * expL (Φ x).1.1 ∈ M :=
      M.mul_mem m₀.2 (TauCeti.Lie.lieExp_mem_of_mem_lieSubalgebraOfSubgroup hM (Φ x).1.2)
    obtain ⟨z₁, hz₁_VB, hz₁_eq⟩ := hxO.2.2
    refine ⟨(⟨_, hm₁_M⟩, z₁), hV_sub ⟨by
      rw [← hVL_eq]; exact hr₁'_sub (ball_subset_ball (min_le_left _ _) hxO.2.1), hz₁_VB⟩, ?_⟩
    change (m₀ : L) * expL (Φ x).1.1 * expL z₁.1.1 = (m₀ : L) * x
    rw [mul_assoc, hz₁_eq, hx_prod]
  let W : Opens L := ⟨Set.range μ, hμ_open.isOpen_range⟩
  have hbij : Function.Bijective (fun p : M × B ↦ (⟨μ p, Set.mem_range_self p⟩ : W)) :=
    ⟨fun _ _ h ↦ hμ_inj (congrArg Subtype.val h), fun ⟨_, p, rfl⟩ ↦ ⟨p, rfl⟩⟩
  have hopen_to : IsOpenMap (fun p : M × B ↦ (⟨μ p, Set.mem_range_self p⟩ : W)) := fun U hU ↦ by
    rw [isOpen_induced_iff]; refine ⟨μ '' U, hμ_open U hU, ?_⟩; ext ⟨_, p, rfl⟩
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ ⟨q, hq, Subtype.ext hqp⟩,
      fun ⟨q, hq, hqp⟩ ↦ ⟨q, hq, congrArg Subtype.val hqp⟩⟩
  refine ⟨q, B, W,
    { toEquiv := Equiv.ofBijective _ hbij
      continuous_toFun := ((continuous_subtype_val.comp continuous_fst).mul
        (hexp_cont.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      continuous_invFun := (Equiv.ofBijective _ hbij).continuous_symm_iff.mpr hopen_to },
    hpq, h0B, fun m hm ↦ ⟨(⟨m, hm⟩, ⟨0, h0B⟩), by simp [μ, expL]⟩, fun _ _ ↦ rfl⟩

/-- **Cartan local product homeomorphism (`exp z * m`)**: for a closed subgroup `M ≤ L`, there
exist a Lie complement `q`, an open `0`-neighborhood `B ⊆ q`, and an open neighborhood `W ⊇ M` in
`L` with `(z, m) ↦ lieExp z * m` a homeomorphism `B × M ≃ₜ W`. -/
theorem exists_open_lieExp_mul_homeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L]
    [LieGroup 𝓘(ℝ, E) ∞ L] {M : Subgroup L} (hM : IsClosed (M : Set L)) :
    let _ : T2Space L := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
    let _ : ContMDiffMul 𝓘(ℝ, E) 1 L := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
    let _ : BoundarylessManifold 𝓘(ℝ, E) L := ContMDiffMul.boundarylessManifold
    ∃ (q : Submodule ℝ (LeftInvariantDerivation 𝓘(ℝ, E) L))
      (B : Opens q) (W : Opens L) (e : B × M ≃ₜ W),
      IsCompl (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) M).toSubmodule q ∧
      (0 : q) ∈ B ∧ (M : Set L) ⊆ (W : Set L) ∧
      ∀ (z : B) (m : M),
        (e (z, m) : L) = lieExp (I := 𝓘(ℝ, E)) (z.1 : _) * (m : L) := by
  let _ : T2Space L := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  let _ : ContMDiffMul 𝓘(ℝ, E) 1 L := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
  let _ : BoundarylessManifold 𝓘(ℝ, E) L := ContMDiffMul.boundarylessManifold
  dsimp only; let _ : IsTopologicalGroup L := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨q, B₀, W₀, e₀, hpq, h0B₀, hMW₀, he₀⟩ :=
    exists_open_mul_lieExp_homeomorph (E := E) (L := L) hM
  let B : Opens q := ⟨(- ·) ⁻¹' (B₀ : Set q), B₀.isOpen.preimage continuous_neg⟩
  let W : Opens L := ⟨Inv.inv ⁻¹' (W₀ : Set L), W₀.isOpen.preimage continuous_inv⟩
  let eB : B ≃ₜ B₀ := ⟨⟨fun z ↦ ⟨-z.1, z.2⟩, fun z ↦ ⟨-z.1, by simp [B]⟩,
    fun _ ↦ Subtype.ext (neg_neg _), fun _ ↦ Subtype.ext (neg_neg _)⟩,
    continuous_subtype_val.neg.subtype_mk fun z ↦ z.2,
    continuous_subtype_val.neg.subtype_mk fun z ↦ by simp [B]⟩
  let eM : M ≃ₜ M := ⟨⟨fun m ↦ ⟨(m : L)⁻¹, M.inv_mem m.2⟩, fun m ↦ ⟨(m : L)⁻¹, M.inv_mem m.2⟩,
    fun _ ↦ Subtype.ext (inv_inv _), fun _ ↦ Subtype.ext (inv_inv _)⟩,
    continuous_subtype_val.inv.subtype_mk _, continuous_subtype_val.inv.subtype_mk _⟩
  let eW : W₀ ≃ₜ W := ⟨⟨fun w ↦ ⟨(w : L)⁻¹, by simp [W]⟩, fun w ↦ ⟨(w : L)⁻¹, w.2⟩,
    fun _ ↦ Subtype.ext (inv_inv _), fun _ ↦ Subtype.ext (inv_inv _)⟩,
    continuous_subtype_val.inv.subtype_mk fun w ↦ by simp [W],
    continuous_subtype_val.inv.subtype_mk fun w ↦ w.2⟩
  refine ⟨q, B, W, (((Homeomorph.prodComm B M).trans (eM.prodCongr eB)).trans e₀).trans eW,
    hpq, by simp [B, h0B₀], fun m hm ↦ hMW₀ (M.inv_mem hm), fun z m ↦ ?_⟩
  change ((e₀ (eM m, eB z) : W₀) : L)⁻¹ = lieExp (I := 𝓘(ℝ, E)) z.1.1 * (m : L)
  rw [he₀ (eM m) (eB z)]; simp [eM, eB, mul_inv_rev]

end CartanProduct

/-! ### 3. Palais' Theorem: Compact Lie Groups with Homomorphic Actions are $G$-ANRs -/

private lemma isEquivariantANR_of_isClosedEmbedding_units {G : Type v} {L : Type u} {R : Type*}
    [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [Group L] [TopologicalSpace L] [MulAction G L] {φ : G →* L} (hφ : Continuous φ)
    (hsmul : ∀ (g : G) (x : L), g • x = φ g * x)
    [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
    (Φ : L →* Rˣ) (hΦ_cont : Continuous Φ) (hΦ_emb : IsClosedEmbedding Φ) :
    IsEquivariantANR G L := by
  let M : Subgroup Rˣ := Φ.range; have _ : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  have hM_closed : IsClosed (M : Set Rˣ) := hΦ_emb.isClosed_range
  obtain ⟨q, B, W, e_MB, _, h0B, hMW, he_MB⟩ :=
    exists_open_mul_lieExp_homeomorph (E := R) (L := Rˣ) hM_closed
  let _ : ContMDiffMul 𝓘(ℝ, R) 1 Rˣ := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
  let _ : BoundarylessManifold 𝓘(ℝ, R) Rˣ := ContMDiffMul.boundarylessManifold
  let expR : LeftInvariantDerivation 𝓘(ℝ, R) Rˣ → Rˣ := lieExp (I := 𝓘(ℝ, R))
  obtain ⟨instG, hsmul_R⟩ : ∃ inst : DistribMulAction G R, ∀ (g : G) (r : R),
      @SMul.smul G R inst.toSMul g r = (Φ (φ g) : R) * r :=
    ⟨{ smul := fun g r ↦ (Φ (φ g) : R) * r
       one_smul := fun r ↦ by
         change (Φ (φ 1) : R) * r = r; rw [map_one, map_one, Units.val_one, one_mul]
       mul_smul := fun g₁ g₂ r ↦ by
         change (Φ (φ (g₁ * g₂)) : R) * r = (Φ (φ g₁) : R) * ((Φ (φ g₂) : R) * r)
         rw [map_mul, map_mul, Units.val_mul, mul_assoc]
       smul_zero := fun _ ↦ mul_zero _, smul_add := fun _ _ _ ↦ mul_add _ _ _ }, fun _ _ ↦ rfl⟩
  let _ : DistribMulAction G R := instG
  have hsmul_R : ∀ (g : G) (r : R), g • r = (Φ (φ g) : R) * r := hsmul_R
  have _ : SMulCommClass ℝ G R :=
    ⟨fun c g r ↦ by rw [hsmul_R, hsmul_R]; exact (mul_smul_comm c (Φ (φ g) : R) r).symm⟩
  have _ : ContinuousSMul G R :=
    ⟨(((Units.continuous_val.comp (hΦ_cont.comp hφ)).comp continuous_fst).mul
      continuous_snd).congr fun p ↦ (hsmul_R p.1 p.2).symm⟩
  have hR_ANR : IsEquivariantANR G R :=
    (isEquivariantAR_of_continuousSMul_normedSpace (G := G) (E := R)).isEquivariantANR
  let U_R : SubMulAction G R := ⟨Units.val '' (W : Set Rˣ), by
    rintro g _ ⟨w, hwW, rfl⟩; obtain ⟨⟨m, z⟩, hmz⟩ := e_MB.surjective ⟨w, hwW⟩
    have hw_eq : w = (m : Rˣ) * expR z.1 := by
      simpa [expR, ← he_MB m z] using congrArg Subtype.val hmz.symm
    let m' : M := ⟨Φ (φ g) * (m : Rˣ), M.mul_mem ⟨φ g, rfl⟩ m.2⟩
    refine ⟨(e_MB (m', z) : Rˣ), (e_MB (m', z)).2, ?_⟩; rw [he_MB m' z, hsmul_R]
    change (((Φ (φ g) * (m : Rˣ)) * expR z.1 : Rˣ) : R) = (Φ (φ g) : R) * (w : R)
    rw [hw_eq, mul_assoc]; rfl⟩
  have hUR_ANR : IsEquivariantANR G U_R :=
    IsOpen.isEquivariantANR_subMulAction hR_ANR (Units.isOpenEmbedding_val.isOpenMap _ W.isOpen)
  let e_LM : L ≃ₜ M := hΦ_emb.isEmbedding.toHomeomorph
  have hrange_W : Set.range (fun w : W ↦ (w.1 : R)) = (U_R : Set R) := by
    ext r; constructor
    · rintro ⟨⟨w, hw⟩, h⟩; exact ⟨w, hw, h⟩
    · rintro ⟨w, hw, h⟩; exact ⟨⟨w, hw⟩, h⟩
  let e_W : W ≃ₜ U_R :=
    ((Units.isOpenEmbedding_val.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph).trans
      (Homeomorph.setCongr hrange_W)
  let i : EquivariantMap G L U_R := ⟨⟨fun l ↦ ⟨(Φ l : R), Φ l, hMW ⟨l, rfl⟩, rfl⟩,
    (Units.continuous_val.comp hΦ_cont).subtype_mk _⟩, fun g l ↦ Subtype.ext <| by
    change (Φ (g • l) : R) = g • (Φ l : R); rw [hsmul_R, hsmul, map_mul]; rfl⟩
  let r : EquivariantMap G U_R L :=
    ⟨⟨fun u ↦ e_LM.symm (e_MB.symm (e_W.symm u)).1, e_LM.symm.continuous.comp
      (continuous_fst.comp (e_MB.symm.continuous.comp e_W.symm.continuous))⟩, fun g u ↦ by
    let mz : M × B := e_MB.symm (e_W.symm u)
    have hu_eq : (u : R) = (((mz.1 : Rˣ) * expR mz.2.1 : Rˣ) : R) := by
      rw [← congrArg Subtype.val (e_W.apply_symm_apply u)]; change ((e_W.symm u).1 : R) = _
      rw [← congrArg Subtype.val (e_MB.apply_symm_apply (e_W.symm u)), he_MB mz.1 mz.2]
    let m' : M := ⟨Φ (φ g) * (mz.1 : Rˣ), M.mul_mem ⟨φ g, rfl⟩ mz.1.2⟩
    have hgu_eq : e_W.symm (g • u) = e_MB (m', mz.2) := by
      apply e_W.injective; rw [e_W.apply_symm_apply]; apply Subtype.ext
      change (g • (u : R)) = ((e_MB (m', mz.2) : Rˣ) : R); rw [hsmul_R, hu_eq, he_MB m' mz.2]
      change (Φ (φ g) : R) * (((mz.1 : Rˣ) * expR mz.2.1 : Rˣ) : R) =
        (((Φ (φ g) * (mz.1 : Rˣ)) * expR mz.2.1 : Rˣ) : R); simp [mul_assoc]
    have hfst : (e_MB.symm (e_W.symm (g • u))).1 = m' := by rw [hgu_eq, e_MB.symm_apply_apply]
    change e_LM.symm (e_MB.symm (e_W.symm (g • u))).1 = g • e_LM.symm mz.1
    rw [hfst, hsmul]; apply e_LM.injective; rw [e_LM.apply_symm_apply]; apply Subtype.ext
    have he_mz : Φ (e_LM.symm mz.1) = (mz.1 : Rˣ) :=
      congrArg Subtype.val (e_LM.apply_symm_apply mz.1)
    change (m' : Rˣ) = Φ (φ g * e_LM.symm mz.1); rw [map_mul, he_mz]⟩
  refine hUR_ANR.of_equivariantRetract ⟨i, r, EquivariantMap.ext fun l ↦ ?_⟩
  change e_LM.symm (e_MB.symm (e_W.symm (i l))).1 = l
  have hW_eq : e_W.symm (i l) = e_MB (e_LM l, ⟨0, h0B⟩) := by
    apply e_W.injective; rw [e_W.apply_symm_apply]; apply Subtype.ext
    change (Φ l : R) = ((e_MB (e_LM l, ⟨0, h0B⟩) : Rˣ) : R); rw [he_MB]
    change (Φ l : R) = (((e_LM l : Rˣ) * lieExp (I := 𝓘(ℝ, R)) (0 : _) : Rˣ) : R)
    rw [lieExp_zero, mul_one]; rfl
  rw [hW_eq, e_MB.symm_apply_apply, e_LM.symm_apply_apply]

/-- **Palais' theorem for compact Lie groups**: every compact finite-dimensional real Lie group
`L` acted on by compact `G` via left multiplication along continuous `φ : G →* L` is a `G`-ANR. -/
theorem IsEquivariantANR.of_compactLieGroup_hom {G : Type v} {L : Type u} [Group G]
    [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [Group L] [TopologicalSpace L]
    [CompactSpace L] (hL : IsFiniteDimRealLieGroup L) [MulAction G L] (φ : G →* L)
    (hφ : Continuous φ) (hsmul : ∀ (g : G) (x : L), g • x = φ g * x) :
    IsEquivariantANR G L := by
  have _ : T2Space L := hL.t2Space; have _ : IsTopologicalGroup L := hL.isTopologicalGroup
  obtain ⟨U, hU, htriv⟩ := hL.hasNoSmallSubgroups
  obtain ⟨V, hVU, hV_open, h1V⟩ := mem_nhds_iff.mp hU
  have hcov : ∀ l ∈ Vᶜ, ∃ (n : ℕ) (π : ContRepresentation ℝ L (EuclideanSpace ℝ (Fin n))),
      Continuous π ∧ π l ≠ 1 := fun l hl ↦ by
    obtain ⟨n, π, hπ, hneq⟩ :=
      TauCeti.exists_contRepresentation_apply_ne (𝕜 := ℝ) l 1 fun h1 ↦ hl (h1 ▸ h1V)
    exact ⟨n, π, hπ, by simpa [map_one] using hneq⟩
  choose dim rep hrep_cont hrep_ne using hcov
  obtain ⟨s, hs⟩ := hV_open.isClosed_compl.isCompact.elim_finite_subcover
    (fun l : ↥(Vᶜ : Set L) ↦ {x : L | rep l.1 l.2 x ≠ 1})
    (fun l ↦ isClosed_singleton.isOpen_compl.preimage (hrep_cont l.1 l.2))
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hrep_ne x hx⟩)
  let rp := fun i : s ↦ rep i.1.1 i.1.2
  let R : Type u := ∀ i : s,
    (EuclideanSpace ℝ (Fin (dim i.1.1 i.1.2)) →L[ℝ] EuclideanSpace ℝ (Fin (dim i.1.1 i.1.2)))
  let Φ : L →* Rˣ :=
    { toFun := fun l ↦
        { val := fun i ↦ rp i l, inv := fun i ↦ rp i l⁻¹
          val_inv := funext fun i ↦ by change rp i l * rp i l⁻¹ = 1; simp [← map_mul]
          inv_val := funext fun i ↦ by change rp i l⁻¹ * rp i l = 1; simp [← map_mul] }
      map_one' := Units.ext <| funext fun i ↦ map_one (rp i)
      map_mul' := fun x y ↦ Units.ext <| funext fun i ↦ map_mul (rp i) x y }
  have hΦ_cont : Continuous Φ := Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr <|
    continuous_pi fun i ↦ hrep_cont i.1.1 i.1.2
  have hker_U : (Φ.ker : Set L) ⊆ U := fun l hl ↦ hVU <| by
    by_contra hlV; obtain ⟨i, hi, hli⟩ := Set.mem_iUnion₂.mp (hs hlV)
    exact hli (congrFun (congrArg Units.val hl) ⟨i, hi⟩)
  exact isEquivariantANR_of_isClosedEmbedding_units (R := R) hφ hsmul Φ hΦ_cont
    (hΦ_cont.isClosedEmbedding ((MonoidHom.ker_eq_bot_iff Φ).mp (htriv Φ.ker hker_U)))

/-- Every finite-dimensional real Lie quotient `G ⧸ N` of compact `G` is a `G`-ANR space. -/
theorem IsEquivariantANR.of_isLieQuotientKernel {G : Type v} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] {N : Subgroup G} (hN : N.IsLieQuotientKernel) :
    IsEquivariantANR G (G ⧸ N) :=
  have _ : N.Normal := hN.normal
  IsEquivariantANR.of_compactLieGroup_hom hN.isFiniteDimRealLieGroup (QuotientGroup.mk' N)
    QuotientGroup.continuous_mk fun _ q ↦ Quotient.inductionOn' q fun _ ↦ rfl

/-- Every compact finite-dimensional real Lie group `G` is a `G`-ANR under left translation. -/
theorem IsEquivariantANR.of_compact_isFiniteDimRealLieGroup {G : Type v} [Group G]
    [TopologicalSpace G] [CompactSpace G] (hG : IsFiniteDimRealLieGroup G) :
    IsEquivariantANR G G :=
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  IsEquivariantANR.of_compactLieGroup_hom hG (MonoidHom.id G) continuous_id fun _ _ ↦ rfl

end PaperLib.TopologicalSpace

/-! ### 4. Equivariant Homotopy Lifting for Lie Quotient Maps and Tower Transitions -/

namespace PaperLib.EquivariantHomotopy

private lemma exists_trivialization_quotientMk {L : Type u} [Group L] [TopologicalSpace L]
    (hL : IsFiniteDimRealLieGroup L) (N : Subgroup L) (hN : IsClosed (N : Set L))
    (b₀ : L ⧸ N) :
    ∃ e : Bundle.Trivialization N (QuotientGroup.mk : L → L ⧸ N), b₀ ∈ e.baseSet := by
  have _ : IsTopologicalGroup L := hL.isTopologicalGroup
  obtain ⟨hT2, d, cs, hLie⟩ := hL; let _ := hT2; let _ := cs; have _ : LieGroup (𝓡 d) ∞ L := hLie
  let _ : ContMDiffMul (𝓡 d) 1 L := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
  let _ : BoundarylessManifold (𝓡 d) L := ContMDiffMul.boundarylessManifold
  let expL : LeftInvariantDerivation (𝓡 d) L → L := lieExp (I := 𝓡 d)
  obtain ⟨q, B, W, e₀, _, _, hNW, he₀⟩ :=
    PaperLib.TopologicalSpace.exists_open_lieExp_mul_homeomorph
      (E := EuclideanSpace ℝ (Fin d)) (L := L) hN
  have h_decomp : ∀ w ∈ (W : Set L), ∃ (z : B) (m : N), w = expL z.1 * (m : L) := fun w hw ↦
    let ⟨⟨z, m⟩, h⟩ := e₀.surjective ⟨w, hw⟩
    ⟨z, m, by simpa [expL, ← he₀ z m] using congrArg Subtype.val h.symm⟩
  obtain ⟨l₀, rfl⟩ := QuotientGroup.mk_surjective b₀
  let W₀ : Set L := (l₀ * ·) '' (W : Set L)
  have hW₀_sat : ∀ x ∈ W₀, ∀ n ∈ N, x * n ∈ W₀ := by
    rintro _ ⟨w, hwW, rfl⟩ n hn; obtain ⟨z, m, hw_eq⟩ := h_decomp w hwW
    refine ⟨(e₀ (z, m * ⟨n, hn⟩) : L), (e₀ (z, m * ⟨n, hn⟩)).2, ?_⟩
    rw [he₀ z (m * ⟨n, hn⟩), mul_assoc, hw_eq, mul_assoc]; rfl
  let baseSet : Set (L ⧸ N) := QuotientGroup.mk '' W₀
  have hbase_open : IsOpen baseSet :=
    QuotientGroup.isOpenMap_coe _ ((Homeomorph.mulLeft l₀).isOpenMap _ W.isOpen)
  have hsrc_eq : (QuotientGroup.mk : L → L ⧸ N) ⁻¹' baseSet = W₀ := by
    ext x; refine ⟨fun ⟨y, hyW₀, hyx⟩ ↦ ?_, fun hxW₀ ↦ ⟨x, hxW₀, rfl⟩⟩
    exact (mul_inv_cancel_left y x).symm ▸ hW₀_sat y hyW₀ (y⁻¹ * x) (QuotientGroup.eq.mp hyx)
  let ψ : B → L ⧸ N := fun z ↦ QuotientGroup.mk (l₀ * expL z.1.1)
  have hψ_cont : Continuous ψ := QuotientGroup.continuous_mk.comp (continuous_const.mul
    ((contMDiff_lieExp (I := 𝓡 d) (G := L)).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)))
  have hψ_inj : Function.Injective ψ := fun z₁ z₂ hz ↦ by
    have hn : (expL z₁.1.1)⁻¹ * expL z₂.1.1 ∈ N := by
      simpa [mul_inv_rev, mul_assoc] using QuotientGroup.eq.mp hz
    have he_eq : e₀ (z₁, ⟨_, hn⟩) = e₀ (z₂, 1) :=
      Subtype.ext <| by rw [he₀ z₁ ⟨_, hn⟩, he₀ z₂ 1]; simp [expL]
    exact congrArg Prod.fst (e₀.injective he_eq)
  have hψ_range : Set.range ψ = baseSet := by
    ext b; refine ⟨fun ⟨z, hz⟩ ↦ ⟨l₀ * (e₀ (z, 1) : L), ⟨_, (e₀ (z, 1)).2, rfl⟩, ?_⟩, ?_⟩
    · rw [← hz, he₀ z 1]; simp [ψ, expL]
    · rintro ⟨_, ⟨w, hwW, rfl⟩, rfl⟩; obtain ⟨z, m, hw_eq⟩ := h_decomp w hwW
      exact ⟨z, QuotientGroup.eq.mpr (by simp [hw_eq, mul_assoc, m.2])⟩
  have hψ_open : IsOpenMap ψ := fun U hU ↦ by
    have himg : ψ '' U = QuotientGroup.mk ''
        ((l₀ * ·) '' (Subtype.val '' (e₀ '' (U ×ˢ Set.univ)))) := by
      ext b; constructor
      · rintro ⟨z, hzU, rfl⟩
        refine ⟨l₀ * (e₀ (z, 1) : L),
          ⟨_, ⟨e₀ (z, 1), ⟨(z, 1), ⟨hzU, trivial⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        rw [he₀ z 1]; simp [ψ, expL]
      · rintro ⟨_, ⟨_, ⟨_, ⟨⟨z, m⟩, ⟨hzU, _⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        refine ⟨z, hzU, QuotientGroup.eq.mpr ?_⟩; rw [he₀ z m]; simp [expL, mul_assoc, m.2]
    rw [himg]; exact QuotientGroup.isOpenMap_coe _ ((Homeomorph.mulLeft l₀).isOpenMap _
      (W.isOpen.isOpenMap_subtype_val _ (e₀.isOpenMap _ (hU.prod isOpen_univ))))
  let eB_base : B ≃ₜ baseSet := ((IsOpenEmbedding.of_continuous_injective_isOpenMap
    hψ_cont hψ_inj hψ_open).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hψ_range)
  let eW₀ : W₀ ≃ₜ W :=
    ⟨⟨fun x ↦ ⟨l₀⁻¹ * x.1, by obtain ⟨w, hw, hx⟩ := x.2; simpa [← hx] using hw⟩,
      fun w ↦ ⟨l₀ * w.1, ⟨w.1, w.2, rfl⟩⟩, fun _ ↦ Subtype.ext (mul_inv_cancel_left _ _),
      fun _ ↦ Subtype.ext (inv_mul_cancel_left _ _)⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk fun x ↦ by
      obtain ⟨w, hw, hx⟩ := x.2; simpa [← hx] using hw,
    (continuous_const.mul continuous_subtype_val).subtype_mk fun w ↦ ⟨w.1, w.2, rfl⟩⟩
  let e_triv : W₀ ≃ₜ (baseSet × N) :=
    (eW₀.trans e₀.symm).trans (eB_base.prodCongr (Homeomorph.refl N))
  have hproj : ∀ x : W₀, ((e_triv x).1 : L ⧸ N) = QuotientGroup.mk x.1 := fun x ↦ by
    obtain ⟨w, hw, hxw⟩ := x.2; obtain ⟨z, m, hw_eq⟩ := h_decomp w hw
    have heW₀ : eW₀ x = e₀ (z, m) := Subtype.ext <| by
      change l₀⁻¹ * x.1 = (e₀ (z, m) : L); rw [← hxw, inv_mul_cancel_left, he₀ z m]; exact hw_eq
    rw [show (e_triv x).1 = eB_base z by simp [e_triv, heW₀]]; change ψ z = QuotientGroup.mk x.1
    rw [← hxw, hw_eq]; exact QuotientGroup.eq.mpr (by simp [mul_assoc, m.2])
  classical
  let toFun : L → (L ⧸ N) × N := fun x ↦
    if hx : x ∈ W₀ then ((e_triv ⟨x, hx⟩).1.1, (e_triv ⟨x, hx⟩).2) else (QuotientGroup.mk x, 1)
  let invFun : (L ⧸ N) × N → L := fun p ↦
    if hp : p.1 ∈ baseSet then (e_triv.symm (⟨p.1, hp⟩, p.2)).1 else l₀
  refine ⟨{
    toFun := toFun, invFun := invFun, source := W₀, target := baseSet ×ˢ Set.univ
    map_source' := fun x hx ↦ ⟨by simp only [toFun, hx, ↓reduceDIte]; exact (e_triv ⟨x, hx⟩).1.2,
      trivial⟩
    map_target' := fun p hp ↦ by
      simp only [invFun, hp.1, ↓reduceDIte]; exact (e_triv.symm (⟨p.1, hp.1⟩, p.2)).2
    left_inv' := fun x hx ↦ by
      simp only [toFun, hx, ↓reduceDIte, invFun, (e_triv ⟨x, hx⟩).1.2]
      exact congrArg Subtype.val (e_triv.symm_apply_apply ⟨x, hx⟩)
    right_inv' := fun ⟨p₁, p₂⟩ hp ↦ by
      simp only [invFun, hp.1, ↓reduceDIte, toFun, (e_triv.symm (⟨p₁, hp.1⟩, p₂)).2,
        Subtype.coe_eta, Prod.mk.injEq]
      have h := e_triv.apply_symm_apply (⟨p₁, hp.1⟩, p₂)
      exact ⟨congrArg (fun q ↦ (q.1 : L ⧸ N)) h, congrArg Prod.snd h⟩
    open_source := (Homeomorph.mulLeft l₀).isOpenMap _ W.isOpen
    open_target := hbase_open.prod isOpen_univ
    continuousOn_toFun := continuousOn_iff_continuous_domRestrict.mpr <|
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd |>.comp
        e_triv.continuous).congr fun x ↦ by dsimp only [toFun]; simp [x.2]
    continuousOn_invFun := continuousOn_iff_continuous_domRestrict.mpr <|
      (continuous_subtype_val.comp (e_triv.symm.continuous.comp
        (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun p ↦ p.2.1)).prodMk
          (continuous_snd.comp continuous_subtype_val)))).congr fun p ↦ by
        dsimp only [invFun]; simp [p.2.1]
    baseSet := baseSet, open_baseSet := hbase_open, source_eq := hsrc_eq.symm, target_eq := rfl
    proj_toFun := fun x hx ↦ by
      change (toFun x).1 = QuotientGroup.mk x; have hx' : x ∈ W₀ := hsrc_eq ▸ hx
      simp only [toFun, hx', ↓reduceDIte]; exact hproj ⟨x, hx'⟩ },
    ⟨l₀, ⟨1, hNW N.one_mem, mul_one l₀⟩, rfl⟩⟩

/-- **Equivariant homotopy lifting for Lie quotient projections**: if `G` acts on a compact
finite-dimensional smooth real Lie group `L` via left multiplication along `φ : G →* L` and
`N ◁ L` is a closed normal subgroup, then any `G`-equivariant homotopy in `L ⧸ N` starting at
`π ∘ f₀` lifts to a `G`-equivariant homotopy in `L` starting at `f₀`. -/
theorem exists_lift_quotientMk {G : Type v} {L : Type u} {X : Type w} [Group G]
    [Group L] [TopologicalSpace L] [CompactSpace L] (hL : IsFiniteDimRealLieGroup L)
    [MulAction G L] (φ : G →* L) (hsmul : ∀ (g : G) (x : L), g • x = φ g * x)
    (N : Subgroup L) [N.Normal]
    (hN : IsClosed (N : Set L)) [MulAction G (L ⧸ N)] [TopologicalSpace X] [MulAction G X]
    (f₀ : EquivariantMap G X L) (g₁ : EquivariantMap G X (L ⧸ N))
    (π : EquivariantMap G L (L ⧸ N)) (hπ : ∀ x : L, π x = QuotientGroup.mk x)
    (H : EquivariantHomotopy (π.comp f₀) g₁) :
    ∃ (f₁ : EquivariantMap G X L) (Htilde : EquivariantHomotopy f₀ f₁),
      π.comp f₁ = g₁ ∧ ∀ (t : unitInterval) (x : X), π (Htilde (t, x)) = H (t, x) := by
  have _ : IsTopologicalGroup L := hL.isTopologicalGroup; have _ : T2Space L := hL.t2Space
  have _ : CompactSpace (L ⧸ N) := Quotient.compactSpace
  have _ : NormalSpace (L ⧸ N) := T4Space.toNormalSpace
  have _ : ParacompactSpace (L ⧸ N) := paracompact_of_compact
  let A := _root_.MulAction.orbitRel.Quotient G X
  have hHLP : TauCeti.HasHomotopyLiftingProperty (QuotientGroup.mk : L → L ⧸ N) A :=
    TauCeti.hasHomotopyLiftingProperty_of_exists_trivialization
      (exists_trivialization_quotientMk hL N hN) A
  have hq_smul : ∀ (g : G) (q : L ⧸ N), g • q = QuotientGroup.mk (φ g) * q := fun g q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    conv_lhs => rw [← hπ x, ← π.map_smul, hπ, hsmul, QuotientGroup.mk_mul]
  let Kbar : C(unitInterval × A, L ⧸ N) :=
    ⟨fun ⟨t, a⟩ ↦ Quotient.liftOn' a (fun x ↦ (H (0, x))⁻¹ * H (t, x)) fun x y ⟨g, h⟩ ↦ by
        subst h; rw [H.map_smul 0 g y, H.map_smul t g y, hq_smul, hq_smul, mul_inv_rev, mul_assoc,
          inv_mul_cancel_left],
      isQuotientMap_quot_mk.continuous_lift_prod_right
        ((H.continuous.comp (continuous_const.prodMk continuous_snd)).inv.mul H.continuous)⟩
  obtain ⟨Kbar_tilde, hK_lift, hK_zero⟩ := hHLP (ContinuousMap.const A (1 : L)) Kbar fun a ↦
    Quotient.inductionOn' a fun x ↦ by change (H (0, x))⁻¹ * H (0, x) = QuotientGroup.mk 1; simp
  let Htilde_fun : unitInterval × X → L := fun p ↦
    f₀ p.2 * Kbar_tilde (p.1, Quotient.mk (orbitRel G X) p.2)
  have hHtilde_cont : Continuous Htilde_fun := (f₀.continuous.comp continuous_snd).mul
    (Kbar_tilde.continuous.comp (continuous_fst.prodMk (continuous_quot_mk.comp continuous_snd)))
  have hHtilde_smul : ∀ (t : unitInterval) (g : G) (x : X),
      Htilde_fun (t, g • x) = g • Htilde_fun (t, x) := fun t g x ↦ by
    dsimp only [Htilde_fun]; rw [f₀.map_smul, hsmul, hsmul, mul_assoc,
      (Quotient.sound ⟨g, rfl⟩ : Quotient.mk (orbitRel G X) (g • x) = _)]
  let f₁ : EquivariantMap G X L := ⟨⟨fun x ↦ Htilde_fun (1, x),
    hHtilde_cont.comp (continuous_const.prodMk continuous_id)⟩, fun g x ↦ hHtilde_smul 1 g x⟩
  let Htilde : EquivariantHomotopy f₀ f₁ := ⟨⟨⟨Htilde_fun, hHtilde_cont⟩, fun x ↦ by
    change f₀ x * Kbar_tilde (0, Quotient.mk (orbitRel G X) x) = f₀ x; simp [hK_zero],
    fun _ ↦ rfl⟩, hHtilde_smul⟩
  have h_lift : ∀ (t : unitInterval) (x : X), π (Htilde (t, x)) = H (t, x) := fun t x ↦ by
    have hK : QuotientGroup.mk (Kbar_tilde (t, Quotient.mk (orbitRel G X) x)) =
        (H (0, x))⁻¹ * H (t, x) := congrFun hK_lift (t, Quotient.mk (orbitRel G X) x)
    change π (f₀ x * Kbar_tilde (t, Quotient.mk (orbitRel G X) x)) = H (t, x)
    rw [hπ, QuotientGroup.mk_mul, hK, ← hπ (f₀ x),
      show π (f₀ x) = H (0, x) from (H.apply_zero x).symm, mul_inv_cancel_left]
  exact ⟨f₁, Htilde, EquivariantMap.ext fun x ↦ by simpa using (h_lift 1 x).trans (H.apply_one x),
    h_lift⟩

/-- **Equivariant homotopy lifting for Lie tower transitions**: along a quotient transition map
`p₂₁ : G ⧸ N₂ → G ⧸ N₁` between quotients of a compact topological group `G` (`N₂ ≤ N₁`, `N₁`
closed, `N₂` a Lie quotient kernel), every `G`-equivariant homotopy in `G ⧸ N₁` starting at
`p₂₁ ∘ f₀` lifts to a `G`-equivariant homotopy in `G ⧸ N₂` starting at `f₀`. -/
theorem exists_lift_towerTransitionMap {G : Type v} {X : Type w} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] (N₁ N₂ : Subgroup G) [N₁.Normal] [N₂.Normal]
    (h₁₂ : N₂ ≤ N₁) (hN₁ : IsClosed (N₁ : Set G)) (hN₂ : N₂.IsLieQuotientKernel)
    [TopologicalSpace X] [MulAction G X] (p₂₁ : EquivariantMap G (G ⧸ N₂) (G ⧸ N₁))
    (hp₂₁ : ∀ q : G ⧸ N₂,
      p₂₁ q = QuotientGroup.map N₂ N₁ (MonoidHom.id G) ((Subgroup.comap_id N₁).symm ▸ h₁₂) q)
    (f₀ : EquivariantMap G X (G ⧸ N₂)) (g₁ : EquivariantMap G X (G ⧸ N₁))
    (H : EquivariantHomotopy (p₂₁.comp f₀) g₁) :
    ∃ (f₁ : EquivariantMap G X (G ⧸ N₂)) (Htilde : EquivariantHomotopy f₀ f₁),
      p₂₁.comp f₁ = g₁ ∧ ∀ (t : unitInterval) (x : X), p₂₁ (Htilde (t, x)) = H (t, x) := by
  let L := G ⧸ N₂; have _ : CompactSpace L := Quotient.compactSpace
  let φ : G →* L := QuotientGroup.mk' N₂
  let N : Subgroup L := N₁.map φ
  have _ : N.Normal := Subgroup.Normal.map ‹_› φ QuotientGroup.mk_surjective
  have hpre_eq : φ ⁻¹' (N : Set L) = (N₁ : Set G) := by
    ext g; refine ⟨fun ⟨x, hx, hxq⟩ ↦ ?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
    simpa using N₁.mul_mem hx (h₁₂ (QuotientGroup.eq.mp hxq))
  have hN_closed : IsClosed (N : Set L) :=
    (QuotientGroup.isQuotientMap_mk N₂).isClosed_preimage.mp (hpre_eq ▸ hN₁)
  let _ : MulAction G (L ⧸ N) := MulAction.compHom (L ⧸ N) φ
  let η : L ⧸ N →* G ⧸ N₁ := QuotientGroup.lift N
    (QuotientGroup.map N₂ N₁ (MonoidHom.id G) ((Subgroup.comap_id N₁).symm ▸ h₁₂)) <| by
    rintro _ ⟨x, hx, rfl⟩; exact (QuotientGroup.eq_one_iff x).mpr hx
  have hη_bij : Function.Bijective η :=
    ⟨(injective_iff_map_eq_one η).mpr fun u hu ↦ by
      obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective u
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [QuotientGroup.eq_one_iff]; exact ⟨g, (QuotientGroup.eq_one_iff g).mp hu, rfl⟩,
    fun u ↦ let ⟨g, hg⟩ := QuotientGroup.mk_surjective u; ⟨QuotientGroup.mk (φ g), hg ▸ rfl⟩⟩
  have hη_cont : Continuous η := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    ((QuotientGroup.isQuotientMap_mk N₂).continuous_iff.mpr QuotientGroup.continuous_mk)
  let eG : EquivariantHomeomorph G (L ⧸ N) (G ⧸ N₁) :=
    { toHomeomorph := hη_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective η hη_bij)
      map_smul' := fun g u ↦ by
        obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective u
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; rfl }
  let π : EquivariantMap G L (L ⧸ N) := ⟨⟨QuotientGroup.mk, QuotientGroup.continuous_mk⟩,
    fun g q ↦ by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; rfl⟩
  have heG_comp : eG.toEquivariantMap.comp π = p₂₁ := EquivariantMap.ext fun q ↦ (hp₂₁ q).symm
  have h_start : π.comp f₀ = eG.symm.toEquivariantMap.comp (p₂₁.comp f₀) := by
    rw [← EquivariantMap.comp_assoc, ← heG_comp, ← EquivariantMap.comp_assoc,
      eG.symm_toEquivariantMap_comp, EquivariantMap.id_comp]
  let H' : EquivariantHomotopy (π.comp f₀) (eG.symm.toEquivariantMap.comp g₁) :=
    { toHomotopy := (H.compLeft eG.symm.toEquivariantMap).toHomotopy.cast
        (congrArg EquivariantMap.toContinuousMap h_start.symm) rfl
      prop' := fun t g x ↦ (H.compLeft eG.symm.toEquivariantMap).map_smul t g x }
  obtain ⟨f₁, Htilde, hf₁, hlift⟩ := exists_lift_quotientMk hN₂.isFiniteDimRealLieGroup φ
    (fun _ q ↦ Quotient.inductionOn' q fun _ ↦ rfl) N hN_closed f₀ _ π (fun _ ↦ rfl) H'
  refine ⟨f₁, Htilde, ?_, fun t x ↦ (hp₂₁ (Htilde (t, x))).trans
    ((congrArg eG (hlift t x)).trans (eG.apply_symm_apply (H (t, x))))⟩
  rw [← heG_comp, EquivariantMap.comp_assoc, hf₁, ← EquivariantMap.comp_assoc,
    eG.toEquivariantMap_comp_symm, EquivariantMap.id_comp]

end PaperLib.EquivariantHomotopy

/-! ### 5. Local Connectivity of $G$-ANRs and Concrete Compact Group Witnesses -/

namespace PaperLib.TopologicalSpace

/-- Every $G$-ANR space for a compact topological group `G` is locally connected. -/
theorem IsEquivariantANR.locallyConnectedSpace {G : Type v} {Y : Type u} [Group G]
    [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [TopologicalSpace Y]
    [MulAction G Y] (hY : IsEquivariantANR G Y) : LocallyConnectedSpace Y := by
  have : ContinuousSMul G Y := hY.continuousSMul; have : MetrizableSpace Y := hY.metrizableSpace
  rcases isEmpty_or_nonempty Y with _ | ⟨⟨y₀⟩⟩
  · exact @DiscreteTopology.toLocallyConnectedSpace Y _ Subsingleton.discreteTopology
  · let mY₀ : MetricSpace Y := metrizableSpaceMetric Y
    let mY : MetricSpace Y := @PaperLib.MulAction.supDistMetricSpace G Y _ _ _ mY₀ _ ‹_›
    have hIsoY : @IsIsometricSMul G Y mY.toPseudoEMetricSpace _ :=
      @PaperLib.MulAction.isIsometricSMul_supDist G Y _ _ _ mY₀.toPseudoMetricSpace _ ‹_›
    let _ : MetricSpace (PaperLib.TopologicalSpace.FixedBasepoint Y) :=
      @PaperLib.TopologicalSpace.FixedBasepoint.orbitMetricSpace Y mY G _ _ _ _ ‹_› y₀
    have hOfIso : @Isometry Y (PaperLib.TopologicalSpace.FixedBasepoint Y)
        mY.toPseudoEMetricSpace inferInstance
        PaperLib.TopologicalSpace.FixedBasepoint.of :=
      @PaperLib.TopologicalSpace.FixedBasepoint.isometry_of_orbitMetricSpace Y mY G _ _ _ _ ‹_› y₀
    have hOfCont : Continuous
        (PaperLib.TopologicalSpace.FixedBasepoint.of :
          Y → PaperLib.TopologicalSpace.FixedBasepoint Y) :=
      @Isometry.continuous _ _ mY.toPseudoEMetricSpace inferInstance _ hOfIso
    let E := PaperLib.MulAction.RightShiftSpace G
      (ZeroMassSignedMeasure (PaperLib.TopologicalSpace.FixedBasepoint Y))
    let emb : Y → E :=
      @PaperLib.MulAction.RightShiftSpace.embed G Y _ _ mY _ ‹_› inferInstance hOfCont
    have hemb_cl : IsClosedEmbedding emb :=
      @PaperLib.MulAction.RightShiftSpace.isClosedEmbedding_embed
        G Y _ _ _ mY _ ‹_› hIsoY inferInstance hOfIso
        (@PaperLib.TopologicalSpace.FixedBasepoint.isClosed_range_of_orbitMetricSpace
          Y mY G _ _ _ _ ‹_› y₀)
    obtain ⟨U, hU_open, _, r, hr⟩ := hY.2.2 (Z := E) (e := ⟨⟨emb, hemb_cl.continuous⟩,
      @PaperLib.MulAction.RightShiftSpace.embed_smul G Y _ _ _ mY _ ‹_› inferInstance hOfCont⟩)
      hemb_cl
    have _ : LocallyConnectedSpace E := locallyConnectedSpace_of_connected_bases
      (fun x r ↦ Metric.ball x r) (fun _ r ↦ 0 < r) (fun _ ↦ Metric.nhds_basis_ball)
      fun x r _ ↦ (convex_ball x r).isPreconnected
    have _ : LocallyConnectedSpace U := hU_open.locallyConnectedSpace
    exact (IsQuotientMap.of_inverse (hemb_cl.continuous.subtype_mk _)
      r.continuous hr).isCoinducing.locallyConnectedSpace

/-- Positive witness: `Circle` is a `Circle`-ANR space under left multiplication. -/
theorem isEquivariantANR_circle_self : IsEquivariantANR Circle Circle :=
  IsEquivariantANR.of_compact_isFiniteDimRealLieGroup isFiniteDimRealLieGroup_circle

/-- Negative witness: `CantorGroup` is not locally connected. -/
theorem not_locallyConnectedSpace_cantorGroup : ¬ LocallyConnectedSpace CantorGroup := by
  intro _; have htd := isLocallyProfinite_cantorGroup.totallyDisconnectedSpace
  have : DiscreteTopology CantorGroup := discreteTopology_iff_isOpen_singleton.mpr fun x ↦
    (totallyDisconnectedSpace_iff_connectedComponent_singleton.mp htd x) ▸
      isOpen_connectedComponent
  have hfin : Finite CantorGroup := finite_of_compact_of_discrete
  have _ : Infinite CantorGroup := Infinite.of_injective
    (fun n k : ℕ ↦ if k = n then (⟨-1, Or.inr rfl⟩ : circleOrderTwoSubgroup) else 1)
    fun m n hmn ↦ by
      by_contra hne; have hval := congrArg (fun f : CantorGroup ↦ ((f m : Circle) : ℂ)) hmn
      simp [hne] at hval; norm_num at hval
  exact Infinite.not_finite hfin

/-- Negative witness: `CantorGroup` is not a `CantorGroup`-ANR space. -/
theorem not_isEquivariantANR_cantorGroup_self : ¬ IsEquivariantANR CantorGroup CantorGroup :=
  fun h ↦ not_locallyConnectedSpace_cantorGroup h.locallyConnectedSpace

end PaperLib.TopologicalSpace

end
