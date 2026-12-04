module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistCollar
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistUniqueness
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistRibbon
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistArcRemoval
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistCollarCrossing

import PaperLib.Topology.SurfaceMappingClass.PantsGeodesic
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistActionBridge

/-!
# Dehn Twist Action, Relative Non-Separation, and Common Dual Curves

This module re-exports the twist-collar (`TwistCollar`), collar-uniqueness (`TwistUniqueness`),
one-crossing ribbon swap / orientation-reversal (`TwistRibbon`), arc-removal (`TwistArcRemoval`),
and collar-crossing (`TwistCollarCrossing`) infrastructure on `HyperbolicSurface g hg` (`2 ≤ g`),
and proves the relative non-separation and common dual curve theorems:

- `TopologicalSpace.isNonSeparatingRel_of_inter_eq_one`: if `K = ⋃ γ ∈ F, geodesicSet hg γ`
  has connected complement and `α, β` are disjoint from `K` with
  `(geodesicSet hg α ∩ geodesicSet hg β).ncard = 1`, then `(geodesicSet hg α ∪ K)ᶜ` is connected.
- `TopologicalSpace.exists_common_dual_of_disjoint_of_connected`: given disjoint essential curve
  classes `α, β` disjoint from a finite family `F` such that `(geodesicSet hg α ∪ K)ᶜ` and
  `(geodesicSet hg β ∪ K)ᶜ` are connected, there exists a non-separating essential curve class `ζ`
  disjoint from every curve in `F` and meeting both `geodesicSet hg α` and `geodesicSet hg β` in
  exactly one point.
- `TopologicalSpace.exists_common_dual_of_disjoint_nonSeparating`: unconditional specialization
  (`F = ∅`).
-/

@[expose] public section

open Filter Topology UpperHalfPlane TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise unitInterval OnePoint

namespace TopologicalSpace

section CommonDual

/-- Every canonical closed geodesic `geodesicSet hg α` on `HyperbolicSurface g hg` is closed. -/
theorem isClosed_geodesicSet {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) :
    IsClosed (geodesicSet hg α) := by
  obtain ⟨e⟩ := (geodesicSet_isEssential hg α).1
  have himg : (Subtype.val ∘ e) '' (Set.univ : Set Circle) = geodesicSet hg α := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (e u).2,
      fun hx ↦ ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩
  exact (himg ▸ isCompact_univ.image (continuous_subtype_val.comp e.continuous)).isClosed

/-- **Relative non-separation from a 1-crossing dual**: if `K = ⋃ γ ∈ F, geodesicSet hg γ` has
connected complement and `α, β` are disjoint from every `γ ∈ F` with
`(geodesicSet hg α ∩ geodesicSet hg β).ncard = 1`, then `(geodesicSet hg α ∪ K)ᶜ` is connected. -/
theorem isNonSeparatingRel_of_inter_eq_one {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    (hK_conn : IsConnected ((⋃ γ ∈ F, geodesicSet hg γ)ᶜ))
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hα_disj : ∀ γ ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg γ))
    (hβ_disj : ∀ γ ∈ F, Disjoint (geodesicSet hg β) (geodesicSet hg γ))
    (hcard : (geodesicSet hg α ∩ geodesicSet hg β).ncard = 1) :
    IsConnected ((geodesicSet hg α ∪ ⋃ γ ∈ F, geodesicSet hg γ)ᶜ) :=
  isNonSeparatingRel_of_inter_eq_one_closed hg
    (F.finite_toSet.isClosed_biUnion fun γ _ ↦ isClosed_geodesicSet hg γ) hK_conn
    (Set.disjoint_iUnion₂_right.mpr hα_disj)
    (Set.disjoint_iUnion₂_right.mpr hβ_disj) hcard

/-- **Common dual curve existence (avoiding a finite curve system)**: given disjoint essential curve
classes `α, β` on `HyperbolicSurface g hg` (`2 ≤ g`) disjoint from a finite family `F` of
essential curves such that `(geodesicSet hg α ∪ K)ᶜ` and `(geodesicSet hg β ∪ K)ᶜ` are connected
(where `K = ⋃ γ ∈ F, geodesicSet hg γ`), there exists a non-separating essential curve class `ζ`
disjoint from every curve in `F` and intersecting both `geodesicSet hg α` and `geodesicSet hg β`
in exactly one point. -/
theorem exists_common_dual_of_disjoint_of_connected {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hαβ : Disjoint (geodesicSet hg α) (geodesicSet hg β))
    (hαF : ∀ γ ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg γ))
    (hβF : ∀ γ ∈ F, Disjoint (geodesicSet hg β) (geodesicSet hg γ))
    (hconn_α : IsConnected ((geodesicSet hg α ∪ ⋃ γ ∈ F, geodesicSet hg γ)ᶜ))
    (hconn_β : IsConnected ((geodesicSet hg β ∪ ⋃ γ ∈ F, geodesicSet hg γ)ᶜ)) :
    ∃ ζ : EssentialCurveClass (HyperbolicSurface g hg),
      IsNonSeparatingCurve hg ζ ∧
      (∀ γ ∈ F, Disjoint (geodesicSet hg ζ) (geodesicSet hg γ)) ∧
      (geodesicSet hg ζ ∩ geodesicSet hg α).ncard = 1 ∧
      (geodesicSet hg ζ ∩ geodesicSet hg β).ncard = 1 := by
  have : LocallyPathConnectedSpace (HyperbolicSurface g hg) :=
    locallyPathConnectedSpace_hyperbolicSurface hg
  set K : Set (HyperbolicSurface g hg) := ⋃ γ ∈ F, geodesicSet hg γ
  set A : Set (HyperbolicSurface g hg) := geodesicSet hg α
  set B : Set (HyperbolicSurface g hg) := geodesicSet hg β
  have hA_closed : IsClosed A := isClosed_geodesicSet hg α
  have hB_closed : IsClosed B := isClosed_geodesicSet hg β
  have hK_closed : IsClosed K := F.finite_toSet.isClosed_biUnion fun γ _ ↦ isClosed_geodesicSet hg γ
  have hKA_disj : Disjoint A K := Set.disjoint_iUnion₂_right.mpr hαF
  have hKB_disj : Disjoint B K := Set.disjoint_iUnion₂_right.mpr hβF
  set U_A : Set (HyperbolicSurface g hg) := (A ∪ K)ᶜ
  set U_B : Set (HyperbolicSurface g hg) := (B ∪ K)ᶜ
  set U_AB : Set (HyperbolicSurface g hg) := (K ∪ A ∪ B)ᶜ
  have hUA_open : IsOpen U_A := (hA_closed.union hK_closed).isOpen_compl
  have hUB_open : IsOpen U_B := (hB_closed.union hK_closed).isOpen_compl
  have hUAB_open : IsOpen U_AB := ((hK_closed.union hA_closed).union hB_closed).isOpen_compl
  have hUAB_eq_A : U_AB = U_A \ B := by
    ext x; simp only [U_AB, U_A, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_union]; tauto
  have hUAB_eq_B : U_AB = U_B \ A := by
    ext x; simp only [U_AB, U_B, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_union]; tauto
  -- Step 1: Build disjoint open geodesic collars `eA` around `A` and `eB` around `B` avoiding `K`.
  set rA := geodesicRep hg α
  set rB := geodesicRep hg β
  set covA := annularCoverHomeo hg rA.γ rA.mem rA.ne_one
  set projA := annularCoverProj hg rA.γ rA.mem rA.ne_one
  set covB := annularCoverHomeo hg rB.γ rB.mem rB.ne_one
  set projB := annularCoverProj hg rB.γ rB.mem rB.ne_one
  obtain ⟨δA₀, hδA₀, hφA₀_oe, hφA₀_disj, hφA₀_core⟩ :=
    exists_geodesicCollar_disjoint_openEmbedding hg α (hB_closed.union hK_closed)
      (Set.disjoint_union_right.mpr ⟨hαβ, hKA_disj⟩)
  let φA₀ : Circle × Set.Ioo (-δA₀) δA₀ → HyperbolicSurface g hg :=
    fun q ↦ projA (covA.symm (q.1, q.2.1))
  set δA : ℝ := δA₀ / 2
  have hδA : 0 < δA := half_pos hδA₀
  have hδA_lt : δA < δA₀ := half_lt_self hδA₀
  let CA : Set (HyperbolicSurface g hg) :=
    φA₀ '' (Set.univ ×ˢ {r : Set.Ioo (-δA₀) δA₀ | -δA ≤ r.1 ∧ r.1 ≤ δA})
  have hCA_closed : IsClosed CA := by
    have hI_comp : IsCompact {r : Set.Ioo (-δA₀) δA₀ | -δA ≤ r.1 ∧ r.1 ≤ δA} := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have himg : Subtype.val '' {r : Set.Ioo (-δA₀) δA₀ | -δA ≤ r.1 ∧ r.1 ≤ δA} =
          Set.Icc (-δA) δA := by
        ext y; exact ⟨fun ⟨_, hr, h⟩ ↦ h ▸ hr,
          fun ⟨h1, h2⟩ ↦ ⟨⟨y, by linarith, by linarith⟩, ⟨h1, h2⟩, rfl⟩⟩
      rw [himg]; exact isCompact_Icc
    exact ((isCompact_univ.prod hI_comp).image hφA₀_oe.continuous).isClosed
  have hB_disj_CA : Disjoint B CA := Set.disjoint_left.mpr fun _ hxB ⟨q, _, hq⟩ ↦
    Set.disjoint_left.mp hφA₀_disj ⟨q, hq⟩ (Or.inl hxB)
  obtain ⟨δB, hδB, heB_oe, heB_disj, heB_core⟩ :=
    exists_geodesicCollar_disjoint_openEmbedding hg β ((hA_closed.union hK_closed).union hCA_closed)
      (Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨hαβ.symm, hKB_disj⟩, hB_disj_CA⟩)
  let eB : Circle × Set.Ioo (-δB) δB → HyperbolicSurface g hg :=
    fun q ↦ projB (covB.symm (q.1, q.2.1))
  let eA : Circle × Set.Ioo (-δA) δA → HyperbolicSurface g hg :=
    fun q ↦ projA (covA.symm (q.1, q.2.1))
  change φA₀ '' (Set.univ ×ˢ {(⟨0, neg_lt_zero.mpr hδA₀, hδA₀⟩ : Set.Ioo (-δA₀) δA₀)}) =
    A at hφA₀_core
  change eB '' (Set.univ ×ˢ {(⟨0, neg_lt_zero.mpr hδB, hδB⟩ : Set.Ioo (-δB) δB)}) = B at heB_core
  have heA_oe : Topology.IsOpenEmbedding eA :=
    hφA₀_oe.comp (isOpenEmbedding_prod_Ioo_shrink hδA_lt)
  have heA_core : eA '' (Set.univ ×ˢ {(⟨0, neg_lt_zero.mpr hδA, hδA⟩ : Set.Ioo (-δA) δA)}) = A := by
    rw [← hφA₀_core]; ext x; constructor
    · rintro ⟨⟨u, r⟩, ⟨-, hr⟩, rfl⟩
      exact ⟨(u, ⟨0, neg_lt_zero.mpr hδA₀, hδA₀⟩), ⟨trivial, rfl⟩, by
        dsimp only [eA, φA₀]; rw [show r.1 = 0 from congrArg Subtype.val hr]⟩
    · rintro ⟨⟨u, r⟩, ⟨-, hr⟩, rfl⟩
      exact ⟨(u, ⟨0, neg_lt_zero.mpr hδA, hδA⟩), ⟨trivial, rfl⟩, by
        dsimp only [eA, φA₀]; rw [show r.1 = 0 from congrArg Subtype.val hr]⟩
  have heA_sub_CA : Set.range eA ⊆ CA := fun _ ⟨⟨u, r⟩, hEq⟩ ↦
    hEq ▸ ⟨(u, ⟨r.1, by linarith [r.2.1, hδA_lt], by linarith [r.2.2, hδA_lt]⟩),
      ⟨trivial, r.2.1.le, r.2.2.le⟩, rfl⟩
  have hdisj_eAB : Disjoint (Set.range eA) (Set.range eB) :=
    Set.disjoint_left.mpr fun _ hxA hxB ↦
      Set.disjoint_left.mp heB_disj hxB (Or.inr (heA_sub_CA hxA))
  have heA_sub_UB : Set.range eA ⊆ U_B := fun _ ⟨⟨u, r⟩, hq⟩ hBK ↦
    Set.disjoint_left.mp hφA₀_disj
      ⟨(u, ⟨r.1, by linarith [r.2.1, hδA_lt], by linarith [r.2.2, hδA_lt]⟩), hq⟩ hBK
  have heB_sub_UA : Set.range eB ⊆ U_A := fun _ hxB hAK ↦
    Set.disjoint_left.mp heB_disj hxB (Or.inl hAK)
  have heA_UAB : ∀ (u : Circle) (r : Set.Ioo (-δA) δA), r.1 ≠ 0 → eA (u, r) ∈ U_AB := by
    intro u r hr; rw [hUAB_eq_B]
    refine ⟨heA_sub_UB ⟨(u, r), rfl⟩, fun hA ↦ ?_⟩
    rw [← heA_core] at hA; obtain ⟨⟨_, r'⟩, ⟨-, hr'⟩, heq⟩ := hA
    have hrr := congrArg (fun p : Circle × Set.Ioo (-δA) δA ↦ p.2.1) (heA_oe.injective heq)
    exact hr (by rw [← hrr, hr'])
  have heB_UAB : ∀ (u : Circle) (r : Set.Ioo (-δB) δB), r.1 ≠ 0 → eB (u, r) ∈ U_AB := by
    intro u r hr; rw [hUAB_eq_A]
    refine ⟨heB_sub_UA ⟨(u, r), rfl⟩, fun hB ↦ ?_⟩
    rw [← heB_core] at hB; obtain ⟨⟨_, r'⟩, ⟨-, hr'⟩, heq⟩ := hB
    have hrr := congrArg (fun p : Circle × Set.Ioo (-δB) δB ↦ p.2.1) (heB_oe.injective heq)
    exact hr (by rw [← hrr, hr'])
  let pA : HyperbolicSurface g hg := eA (1, ⟨0, neg_lt_zero.mpr hδA, hδA⟩)
  let pB : HyperbolicSurface g hg := eB (1, ⟨0, neg_lt_zero.mpr hδB, hδB⟩)
  have hpA_A : pA ∈ A := by
    rw [← heA_core]; exact ⟨(1, ⟨0, neg_lt_zero.mpr hδA, hδA⟩), ⟨trivial, rfl⟩, rfl⟩
  have hpB_B : pB ∈ B := by
    rw [← heB_core]; exact ⟨(1, ⟨0, neg_lt_zero.mpr hδB, hδB⟩), ⟨trivial, rfl⟩, rfl⟩
  have hpc_of_conn : ∀ {W : Set (HyperbolicSurface g hg)}, IsOpen W → IsConnected W →
      IsPathConnected W := fun hWo hWc ↦ (hWo.isConnected_iff_isPathConnected).mp hWc
  -- Step 2: Build two internally disjoint injective bridges `P₁ : Path pA pB`, `P₂ : Path pB pA`.
  let aPos : HyperbolicSurface g hg := eA (1, ⟨δA / 2, by linarith, by linarith⟩)
  let aNeg : HyperbolicSurface g hg := eA (1, ⟨-(δA / 2), by linarith, by linarith⟩)
  have haPos_U : aPos ∈ U_AB := heA_UAB 1 _ (half_pos hδA).ne'
  have haNeg_U : aNeg ∈ U_AB := heA_UAB 1 _ (neg_lt_zero.mpr (half_pos hδA)).ne
  have hUAB_dA : Disjoint U_AB
      (eA '' (Set.univ ×ˢ {(⟨0, neg_lt_zero.mpr hδA, hδA⟩ : Set.Ioo (-δA) δA)})) := by
    rw [heA_core, hUAB_eq_B]; exact Set.disjoint_left.mpr fun _ hx hA ↦ hx.2 hA
  have hUAB_dB : Disjoint U_AB
      (eB '' (Set.univ ×ˢ {(⟨0, neg_lt_zero.mpr hδB, hδB⟩ : Set.Ioo (-δB) δB)})) := by
    rw [heB_core, hUAB_eq_A]; exact Set.disjoint_left.mpr fun _ hx hB ↦ hx.2 hB
  have hbridges : ∃ (sB rA₁ rA₂ rB₁ rB₂ : ℝ),
      (sB = 1 ∨ sB = -1) ∧
      rA₁ ∈ Set.Ioc 0 (δA / 2) ∧ rA₂ ∈ Set.Ioc 0 (δA / 2) ∧
      rB₁ ∈ Set.Ioc 0 (δB / 2) ∧ rB₂ ∈ Set.Ioc 0 (δB / 2) ∧
      ∃ (P₁ : Path pA pB) (P₂ : Path pB pA),
        Function.Injective P₁ ∧ Function.Injective P₂ ∧
        (∀ t ∈ Set.Ioo (0 : I) 1, P₁ t ∈ U_AB) ∧
        (∀ t ∈ Set.Ioo (0 : I) 1, P₂ t ∈ U_AB) ∧
        Set.range P₁ ∩ Set.range P₂ = {pA, pB} ∧
        (∀ t : I, (t : ℝ) ≤ 1 / 4 → P₁ t = projA (covA.symm (1, 4 * (t : ℝ) * rA₁))) ∧
        (∀ t : I, 1 / 2 ≤ (t : ℝ) →
          P₁ t = projB (covB.symm (1, sB * (2 * (1 - (t : ℝ)) * rB₁)))) ∧
        (∀ t : I, (t : ℝ) ≤ 1 / 4 →
          P₂ t = projB (covB.symm (1, (-sB) * (4 * (t : ℝ) * rB₂)))) ∧
        (∀ t : I, 1 / 2 ≤ (t : ℝ) →
          P₂ t = projA (covA.symm (1, -(2 * (1 - (t : ℝ)) * rA₂)))) := by
    by_cases hsame : aNeg ∈ connectedComponentIn U_AB aPos
    · -- Case 1: `aPos` and `aNeg` lie in the same component of `U_AB`, hence `U_AB` is connected.
      have hUAB_conn : IsConnected U_AB := by
        refine ⟨⟨aPos, haPos_U⟩, ?_⟩
        have heq : U_AB = connectedComponentIn U_AB aPos := by
          refine Set.Subset.antisymm (fun z hz ↦ ?_) (connectedComponentIn_subset _ _)
          have hside := exists_side_mem_connectedComponentIn_of_collar hg hUB_open hconn_β
            hA_closed hδA heA_oe heA_sub_UB heA_core (hUAB_eq_B ▸ hz)
          rw [← hUAB_eq_B] at hside
          rcases hside with h1 | h2
          · rw [← connectedComponentIn_eq h1]; exact mem_connectedComponentIn hz
          · have hcomp1 : connectedComponentIn U_AB z = connectedComponentIn U_AB aNeg :=
              connectedComponentIn_eq h2
            have hcomp2 : connectedComponentIn U_AB aPos = connectedComponentIn U_AB aNeg :=
              connectedComponentIn_eq hsame
            rw [hcomp2, ← hcomp1]; exact mem_connectedComponentIn hz
        rw [heq]; exact isPreconnected_connectedComponentIn
      obtain ⟨rA₁, rB₁, hrA₁, hrB₁, P₁, hP₁_inj, hP₁_U, hP₁_init, hP₁_fin,
          M, hM_comp, hM_U, hP₁_mid⟩ :=
        exists_trimmed_radial_bridge hδA hδB heA_oe heB_oe hdisj_eAB (Or.inl rfl) (Or.inr rfl)
          (hpc_of_conn hUAB_open hUAB_conn) hUAB_dA hUAB_dB
          (fun r hr ↦ heA_UAB 1 _ (by simp [hr.1.ne']))
          (fun r hr ↦ heB_UAB 1 _ (by simp [hr.1.ne']))
      have hP₁_init' : ∀ (t : I) (ht : (t : ℝ) ≤ 1 / 4),
          P₁ t = eA (1, ⟨4 * (t : ℝ) * rA₁,
            by constructor <;> nlinarith [t.2.1, ht, hrA₁.1, hrA₁.2]⟩) := fun t ht ↦ by
        simpa [one_mul] using hP₁_init t ht
      have hP₁_fin' : ∀ (t : I) (ht : 1 / 2 ≤ (t : ℝ)),
          P₁ t = eB (1, ⟨-(2 * (1 - (t : ℝ)) * rB₁),
            by constructor <;> nlinarith [t.2.2, ht, hrB₁.1, hrB₁.2]⟩) := fun t ht ↦ by
        simpa [neg_one_mul] using hP₁_fin t ht
      obtain ⟨hV_conn, εA, εB, hεA_pos, hεA_lt, hεB_pos, hεB_lt, hstubA, hstubB⟩ :=
        isConnected_sdiff_bridge_in_open hg hUAB_open hUAB_conn hδA hδB hrA₁ hrB₁
          heA_oe heB_oe hdisj_eAB heA_UAB heB_UAB
          (fun h ↦ (hUAB_eq_B ▸ h).2 hpA_A) (fun h ↦ (hUAB_eq_A ▸ h).2 hpB_B)
          hP₁_inj hP₁_U hP₁_init' hP₁_fin' hM_comp
          (hUAB_dA.mono_left hM_U) (hUAB_dB.mono_left hM_U) hP₁_mid
      have hV_open : IsOpen (U_AB \ Set.range P₁) :=
        hUAB_open.sdiff (isCompact_range P₁.continuous).isClosed
      have hεA_lt_δA : εA < δA := by linarith [hrA₁.2, hεA_lt]
      have hεB_lt_δB : εB < δB := by linarith [hrB₁.2, hεB_lt]
      let eA' : Circle × Set.Ioo (-εA) εA → HyperbolicSurface g hg :=
        fun q ↦ projA (covA.symm (q.1, q.2.1))
      let eB' : Circle × Set.Ioo (-εB) εB → HyperbolicSurface g hg :=
        fun q ↦ projB (covB.symm (q.1, q.2.1))
      have heA'_oe : Topology.IsOpenEmbedding eA' :=
        heA_oe.comp (isOpenEmbedding_prod_Ioo_shrink hεA_lt_δA)
      have heB'_oe : Topology.IsOpenEmbedding eB' :=
        heB_oe.comp (isOpenEmbedding_prod_Ioo_shrink hεB_lt_δB)
      have hdisj_e' : Disjoint (Set.range eB') (Set.range eA') :=
        Set.disjoint_left.mpr fun _ ⟨qB, hqB⟩ ⟨qA, hqA⟩ ↦
          Set.disjoint_left.mp hdisj_eAB
            ⟨(qA.1, ⟨qA.2.1, by linarith [qA.2.2.1, hεA_lt_δA],
              by linarith [qA.2.2.2, hεA_lt_δA]⟩), hqA⟩
            ⟨(qB.1, ⟨qB.2.1, by linarith [qB.2.2.1, hεB_lt_δB],
              by linarith [qB.2.2.2, hεB_lt_δB]⟩), hqB⟩
      have hV_dB' : Disjoint (U_AB \ Set.range P₁)
          (eB' '' (Set.univ ×ˢ {(⟨0, neg_lt_zero.mpr hεB_pos, hεB_pos⟩ : Set.Ioo (-εB) εB)})) := by
        rw [Set.disjoint_left]
        rintro _ hx ⟨⟨u, r⟩, ⟨-, hr⟩, hEq⟩
        refine Set.disjoint_left.mp hUAB_dB hx.1
          ⟨(u, ⟨0, neg_lt_zero.mpr hδB, hδB⟩), ⟨trivial, rfl⟩, ?_⟩
        rw [← hEq]; dsimp only [eB, eB']; rw [show r.1 = 0 from congrArg Subtype.val hr]
      have hV_dA' : Disjoint (U_AB \ Set.range P₁)
          (eA' '' (Set.univ ×ˢ {(⟨0, neg_lt_zero.mpr hεA_pos, hεA_pos⟩ : Set.Ioo (-εA) εA)})) := by
        rw [Set.disjoint_left]
        rintro _ hx ⟨⟨u, r⟩, ⟨-, hr⟩, hEq⟩
        refine Set.disjoint_left.mp hUAB_dA hx.1
          ⟨(u, ⟨0, neg_lt_zero.mpr hδA, hδA⟩), ⟨trivial, rfl⟩, ?_⟩
        rw [← hEq]; dsimp only [eA, eA']; rw [show r.1 = 0 from congrArg Subtype.val hr]
      obtain ⟨rB₂, rA₂, hrB₂, hrA₂, P₂, hP₂_inj, hP₂_V, hP₂_init, hP₂_fin, -⟩ :=
        exists_trimmed_radial_bridge hεB_pos hεA_pos heB'_oe heA'_oe hdisj_e'
          (Or.inl rfl) (Or.inr rfl) (hpc_of_conn hV_open hV_conn) hV_dB' hV_dA'
          (fun r hr ↦ by
            simpa [one_mul, eB', eB] using hstubB r ⟨hr.1, hr.2.trans (half_le_self hεB_pos.le)⟩)
          (fun r hr ↦ by
            simpa [neg_one_mul, eA', eA] using
              hstubA r ⟨hr.1, hr.2.trans (half_le_self hεA_pos.le)⟩)
      refine ⟨-1, rA₁, rA₂, rB₁, rB₂, Or.inr rfl, hrA₁,
        ⟨hrA₂.1, by linarith [hrA₂.2, hεA_lt_δA]⟩, hrB₁,
        ⟨hrB₂.1, by linarith [hrB₂.2, hεB_lt_δB]⟩,
        P₁, P₂, hP₁_inj, hP₂_inj, hP₁_U, fun t ht ↦ (hP₂_V t ht).1, ?_, ?_, ?_, ?_, ?_⟩
      · ext x; constructor
        · rintro ⟨hx1, ⟨t, rfl⟩⟩
          by_cases ht0 : (t : ℝ) = 0
          · have hteq : t = 0 := Subtype.ext ht0
            rw [hteq, P₂.source]; exact Or.inr rfl
          · by_cases ht1 : (t : ℝ) = 1
            · have hteq : t = 1 := Subtype.ext ht1
              rw [hteq, P₂.target]; exact Or.inl rfl
            · have ht_Ioo : t ∈ Set.Ioo (0 : I) 1 :=
                ⟨Subtype.coe_lt_coe.mp (lt_of_le_of_ne t.2.1 (Ne.symm ht0)),
                 Subtype.coe_lt_coe.mp (lt_of_le_of_ne t.2.2 ht1)⟩
              exact False.elim ((hP₂_V t ht_Ioo).2 hx1)
        · rintro (rfl | rfl)
          · exact ⟨P₁.source_mem_range, P₂.target_mem_range⟩
          · exact ⟨P₁.target_mem_range, P₂.source_mem_range⟩
      · intro t ht; simpa [eA] using hP₁_init' t ht
      · intro t ht; simpa [eB, neg_one_mul] using hP₁_fin' t ht
      · intro t ht; simpa [eB', one_mul] using hP₂_init t ht
      · intro t ht; simpa [eA', neg_one_mul] using hP₂_fin t ht
    · -- Case 2: `aPos` and `aNeg` lie in distinct open components `WPos`, `WNeg` of `U_AB`.
      let WPos : Set (HyperbolicSurface g hg) := connectedComponentIn U_AB aPos
      let WNeg : Set (HyperbolicSurface g hg) := connectedComponentIn U_AB aNeg
      have hWPos_pc : IsPathConnected WPos := by
        change IsPathConnected (connectedComponentIn U_AB aPos)
        rw [connectedComponentIn_eq_pathComponentIn_of_isOpen hUAB_open haPos_U]
        exact isPathConnected_pathComponentIn haPos_U
      have hWNeg_pc : IsPathConnected WNeg := by
        change IsPathConnected (connectedComponentIn U_AB aNeg)
        rw [connectedComponentIn_eq_pathComponentIn_of_isOpen hUAB_open haNeg_U]
        exact isPathConnected_pathComponentIn haNeg_U
      have hW_disj : Disjoint WPos WNeg := Set.disjoint_left.mpr fun _ hzPos hzNeg ↦
        hsame ((connectedComponentIn_eq hzPos) ▸ (connectedComponentIn_eq hzNeg) ▸
          mem_connectedComponentIn haNeg_U)
      have hWPos_b := exists_side_mem_connectedComponentIn_of_collar hg hUA_open hconn_α
        hB_closed hδB heB_oe heB_sub_UA heB_core (hUAB_eq_A ▸ haPos_U)
      have hWNeg_b := exists_side_mem_connectedComponentIn_of_collar hg hUA_open hconn_α
        hB_closed hδB heB_oe heB_sub_UA heB_core (hUAB_eq_A ▸ haNeg_U)
      rw [← hUAB_eq_A] at hWPos_b hWNeg_b
      have hsB_ex : ∃ (sB : ℝ) (hs : sB = 1 ∨ sB = -1),
          eB (1, ⟨sB * (δB / 2), by rcases hs with rfl | rfl <;> constructor <;> linarith⟩) ∈ WPos ∧
          eB (1, ⟨(-sB) * (δB / 2),
            by rcases hs with rfl | rfl <;> constructor <;> linarith⟩) ∈ WNeg := by
        rcases hWPos_b with h1 | h1
        · refine ⟨1, Or.inl rfl, by simpa using h1, ?_⟩
          rcases hWNeg_b with h2 | h2
          · exact False.elim (Set.disjoint_left.mp hW_disj h1 h2)
          · simpa using h2
        · refine ⟨-1, Or.inr rfl, by simpa using h1, ?_⟩
          rcases hWNeg_b with h2 | h2
          · simpa using h2
          · exact False.elim (Set.disjoint_left.mp hW_disj h1 h2)
      obtain ⟨sB, hsB, hbPos_WPos, hbNeg_WNeg⟩ := hsB_ex
      have hstub_in : ∀ {δ s : ℝ} (hδ : 0 < δ) (hs : s = 1 ∨ s = -1)
          {e : Circle × Set.Ioo (-δ) δ → HyperbolicSurface g hg} (he : Topology.IsOpenEmbedding e)
          (heU : ∀ (u : Circle) (r : Set.Ioo (-δ) δ), r.1 ≠ 0 → e (u, r) ∈ U_AB)
          {z : HyperbolicSurface g hg}
          (hend : e (1, ⟨s * (δ / 2), by rcases hs with rfl | rfl <;> constructor <;> linarith⟩) ∈
            connectedComponentIn U_AB z),
          ∀ (r : ℝ) (hr : r ∈ Set.Ioc 0 (δ / 2)),
            e (1, ⟨s * r, by rcases hs with rfl | rfl <;> constructor <;> linarith [hr.1, hr.2]⟩) ∈
              connectedComponentIn U_AB z := by
        intro δ s hδ hs e he heU z hend r hr
        have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
        let f : Set.Ioc (0 : ℝ) (δ / 2) → HyperbolicSurface g hg := fun q ↦
          e (1, ⟨s * q.1, by rcases hs with rfl | rfl <;> constructor <;> linarith [q.2.1, q.2.2]⟩)
        have hf_cont : Continuous f := he.continuous.comp <| continuous_const.prodMk <|
          continuous_induced_rng.mpr (continuous_const.mul continuous_subtype_val)
        have hf_conn : IsPreconnected (Set.range f) := by
          have : IsPreconnected (Set.univ : Set (Set.Ioc (0 : ℝ) (δ / 2))) := by
            rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Set.image_univ,
              Subtype.range_coe]
            exact isPreconnected_Ioc
          simpa [Set.image_univ] using this.image f hf_cont.continuousOn
        have hf_sub : Set.range f ⊆ U_AB := by
          rintro _ ⟨q, rfl⟩
          exact heU 1 _ (mul_ne_zero hs_ne q.2.1.ne')
        have hend' : f ⟨δ / 2, half_pos hδ, le_rfl⟩ ∈ connectedComponentIn U_AB z := by
          simpa [f] using hend
        have hmem := hf_conn.subset_connectedComponentIn
          ⟨⟨δ / 2, half_pos hδ, le_rfl⟩, rfl⟩ hf_sub ⟨⟨r, hr⟩, rfl⟩
        exact (connectedComponentIn_eq hend').superset hmem
      have haPos_mem : eA (1, ⟨1 * (δA / 2), by linarith, by linarith⟩) ∈ WPos := by
        simpa [one_mul] using mem_connectedComponentIn haPos_U
      have haNeg_mem : eA (1, ⟨(-1) * (δA / 2), by linarith, by linarith⟩) ∈ WNeg := by
        simpa [neg_one_mul] using mem_connectedComponentIn haNeg_U
      obtain ⟨rA₁, rB₁, hrA₁, hrB₁, P₁, hP₁_inj, hP₁_WPos, hP₁_init, hP₁_fin, -⟩ :=
        exists_trimmed_radial_bridge hδA hδB heA_oe heB_oe hdisj_eAB (Or.inl rfl) hsB
          hWPos_pc (hUAB_dA.mono_left (connectedComponentIn_subset _ _))
          (hUAB_dB.mono_left (connectedComponentIn_subset _ _))
          (hstub_in hδA (Or.inl rfl) heA_oe heA_UAB haPos_mem)
          (hstub_in hδB hsB heB_oe heB_UAB hbPos_WPos)
      have hnsB : -sB = 1 ∨ -sB = -1 := by
        rcases hsB with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl (by norm_num)]
      obtain ⟨rB₂, rA₂, hrB₂, hrA₂, P₂, hP₂_inj, hP₂_WNeg, hP₂_init, hP₂_fin, -⟩ :=
        exists_trimmed_radial_bridge hδB hδA heB_oe heA_oe hdisj_eAB.symm hnsB (Or.inr rfl)
          hWNeg_pc (hUAB_dB.mono_left (connectedComponentIn_subset _ _))
          (hUAB_dA.mono_left (connectedComponentIn_subset _ _))
          (hstub_in hδB hnsB heB_oe heB_UAB hbNeg_WNeg)
          (hstub_in hδA (Or.inr rfl) heA_oe heA_UAB haNeg_mem)
      refine ⟨sB, rA₁, rA₂, rB₁, rB₂, hsB, hrA₁, hrA₂, hrB₁, hrB₂,
        P₁, P₂, hP₁_inj, hP₂_inj,
        fun t ht ↦ connectedComponentIn_subset _ _ (hP₁_WPos t ht),
        fun t ht ↦ connectedComponentIn_subset _ _ (hP₂_WNeg t ht), ?_, ?_, ?_, ?_, ?_⟩
      · ext x; constructor
        · rintro ⟨⟨t₁, rfl⟩, ⟨t₂, ht₂⟩⟩
          by_cases h0 : (t₁ : ℝ) = 0
          · have hteq : t₁ = 0 := Subtype.ext h0
            rw [hteq, P₁.source]; exact Or.inl rfl
          · by_cases h1 : (t₁ : ℝ) = 1
            · have hteq : t₁ = 1 := Subtype.ext h1
              rw [hteq, P₁.target]; exact Or.inr rfl
            · have ht₁_Ioo : t₁ ∈ Set.Ioo (0 : I) 1 :=
                ⟨Subtype.coe_lt_coe.mp (lt_of_le_of_ne t₁.2.1 (Ne.symm h0)),
                 Subtype.coe_lt_coe.mp (lt_of_le_of_ne t₁.2.2 h1)⟩
              have hP1 : P₁ t₁ ∈ WPos := hP₁_WPos t₁ ht₁_Ioo
              by_cases h20 : (t₂ : ℝ) = 0
              · have hteq : t₂ = 0 := Subtype.ext h20
                rw [hteq, P₂.source] at ht₂
                exact False.elim (Set.disjoint_left.mp hUAB_dB
                  (connectedComponentIn_subset _ _ hP1)
                  (ht₂ ▸ ⟨(1, ⟨0, neg_lt_zero.mpr hδB, hδB⟩), ⟨trivial, rfl⟩, rfl⟩))
              · by_cases h21 : (t₂ : ℝ) = 1
                · have hteq : t₂ = 1 := Subtype.ext h21
                  rw [hteq, P₂.target] at ht₂
                  exact False.elim (Set.disjoint_left.mp hUAB_dA
                    (connectedComponentIn_subset _ _ hP1)
                    (ht₂ ▸ ⟨(1, ⟨0, neg_lt_zero.mpr hδA, hδA⟩), ⟨trivial, rfl⟩, rfl⟩))
                · have ht₂_Ioo : t₂ ∈ Set.Ioo (0 : I) 1 :=
                    ⟨Subtype.coe_lt_coe.mp (lt_of_le_of_ne t₂.2.1 (Ne.symm h20)),
                     Subtype.coe_lt_coe.mp (lt_of_le_of_ne t₂.2.2 h21)⟩
                  exact False.elim (Set.disjoint_left.mp hW_disj hP1 (ht₂ ▸ hP₂_WNeg t₂ ht₂_Ioo))
        · rintro (rfl | rfl)
          · exact ⟨P₁.source_mem_range, P₂.target_mem_range⟩
          · exact ⟨P₁.target_mem_range, P₂.source_mem_range⟩
      · intro t ht; simpa [eA, one_mul] using hP₁_init t ht
      · intro t ht; simpa [eB] using hP₁_fin t ht
      · intro t ht; simpa [eB] using hP₂_init t ht
      · intro t ht; simpa [eA, neg_one_mul] using hP₂_fin t ht
  obtain ⟨sB, rA₁, rA₂, rB₁, rB₂, hsB, hrA₁, hrA₂, hrB₁, hrB₂,
    P₁, P₂, hP₁_inj, hP₂_inj, hP₁_U, hP₂_U, hP₁₂_inter,
    hP₁_init, hP₁_fin, hP₂_init, hP₂_fin⟩ := hbridges
  -- Step 3: Glue `P₁` and `P₂` into an injective loop `f : C(Circle, HyperbolicSurface g hg)`.
  let f : C(Circle, HyperbolicSurface g hg) := loopToCircle (P₁.trans P₂)
  have hf_inj : Function.Injective f :=
    injective_loopToCircle_of_paths hP₁_inj hP₂_inj hP₁₂_inter
  have hf_range : Set.range f ⊆ U_AB ∪ {pA, pB} := by
    rw [range_loopToCircle]
    rintro _ ⟨t, rfl⟩
    rw [Path.trans_apply]; split_ifs with ht
    · set u : I := ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩
      by_cases hu0 : (u : ℝ) = 0
      · have hueq : u = 0 := Subtype.ext hu0
        rw [hueq, P₁.source]; exact Or.inr (Or.inl rfl)
      · by_cases hu1 : (u : ℝ) = 1
        · have hueq : u = 1 := Subtype.ext hu1
          rw [hueq, P₁.target]; exact Or.inr (Or.inr rfl)
        · exact Or.inl (hP₁_U u
            ⟨Subtype.coe_lt_coe.mp (lt_of_le_of_ne u.2.1 (Ne.symm hu0)),
             Subtype.coe_lt_coe.mp (lt_of_le_of_ne u.2.2 hu1)⟩)
    · set u : I := ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.2.2]⟩⟩
      by_cases hu0 : (u : ℝ) = 0
      · have hueq : u = 0 := Subtype.ext hu0
        rw [hueq, P₂.source]; exact Or.inr (Or.inr rfl)
      · by_cases hu1 : (u : ℝ) = 1
        · have hueq : u = 1 := Subtype.ext hu1
          rw [hueq, P₂.target]; exact Or.inr (Or.inl rfl)
        · exact Or.inl (hP₂_U u
            ⟨Subtype.coe_lt_coe.mp (lt_of_le_of_ne u.2.1 (Ne.symm hu0)),
             Subtype.coe_lt_coe.mp (lt_of_le_of_ne u.2.2 hu1)⟩)
  have hf_1 : f 1 = pA := by
    have h0 := loopToCircle_apply_exp_of_mem_Icc (P₁.trans P₂)
      (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc 0 1)
    rw [show (2 * Real.pi * (0 : ℝ) : ℝ) = 0 by ring, Circle.exp_zero] at h0
    exact h0.trans (P₁.trans P₂).source
  have hf_pi : f (Circle.exp Real.pi) = pB := by
    have h12 := loopToCircle_apply_exp_of_mem_Icc (P₁.trans P₂)
      (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    rw [show (2 * Real.pi * (1 / 2) : ℝ) = Real.pi by ring] at h12
    change f (Circle.exp Real.pi) = pB
    rw [h12, Path.trans_apply, dite_eq_left (le_refl _)]
    have h1 : (⟨2 * (1 / 2 : ℝ), by norm_num⟩ : I) = 1 := Subtype.ext (by norm_num)
    exact (congrArg P₁ h1).trans P₁.target
  have hf_inter_A : Set.range f ∩ A = {f 1} := by
    ext x; constructor
    · rintro ⟨hx_rg, hxA⟩
      rcases hf_range hx_rg with hxU | (rfl | rfl)
      · exact False.elim ((hUAB_eq_B ▸ hxU).2 hxA)
      · exact hf_1.symm
      · exact False.elim (Set.disjoint_left.mp hαβ hxA hpB_B)
    · rintro rfl; exact ⟨⟨1, rfl⟩, hf_1 ▸ hpA_A⟩
  have hf_inter_B : Set.range f ∩ B = {f (Circle.exp Real.pi)} := by
    ext x; constructor
    · rintro ⟨hx_rg, hxB⟩
      rcases hf_range hx_rg with hxU | (rfl | rfl)
      · exact False.elim ((hUAB_eq_A ▸ hxU).2 hxB)
      · exact False.elim (Set.disjoint_left.mp hαβ hpA_A hxB)
      · exact hf_pi.symm
    · rintro rfl; exact ⟨⟨Circle.exp Real.pi, rfl⟩, hf_pi ▸ hpB_B⟩
  -- Step 4: Apply `exists_essential_and_inter_eq_one_of_collar_crossing` at `α` and `β`.
  obtain ⟨h_ess, -, hcard_α⟩ :=
    exists_essential_and_inter_eq_one_of_collar_crossing hg α hδA
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1 / 2)
      heA_oe hf_inj (u₀ := 1) true hf_inter_A
      (fun t ht ↦ by
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, by linarith [ht.2]⟩
        have hval : f (1 * Circle.exp (2 * Real.pi * t)) =
            projA (covA.symm (1, 4 * (2 * t) * rA₁)) := by
          rw [one_mul, loopToCircle_apply_exp_of_mem_Icc (P₁.trans P₂) ht_Icc,
            Path.trans_apply, dite_eq_left (by linarith [ht.2])]
          exact hP₁_init _ (by change 2 * t ≤ 1 / 4; linarith [ht.2])
        obtain ⟨hrA₁_pos, hrA₁_le⟩ := hrA₁
        have hpos : 0 < 4 * (2 * t) * rA₁ := mul_pos (by linarith [ht.1]) hrA₁_pos
        have hlt : 4 * (2 * t) * rA₁ < δA := by
          have h1 : 4 * (2 * t) * rA₁ < 1 * rA₁ :=
            mul_lt_mul_of_pos_right (by linarith [ht.2]) hrA₁_pos
          linarith [hrA₁_le]
        rw [hval]
        exact ⟨(1, ⟨4 * (2 * t) * rA₁, ⟨by linarith, hlt⟩⟩), ⟨trivial, hpos⟩, rfl⟩)
      (fun t ht ↦ by
        have ht1_Icc : t + 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hexp : 1 * Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * (t + 1)) := by
          rw [one_mul]; exact circleExp2Pi_eq_iff.mpr ⟨-1, by push_cast; ring⟩
        have hval : f (1 * Circle.exp (2 * Real.pi * t)) =
            projA (covA.symm (1, -(2 * (1 - (2 * (t + 1) - 1)) * rA₂))) := by
          rw [hexp, loopToCircle_apply_exp_of_mem_Icc (P₁.trans P₂) ht1_Icc,
            Path.trans_apply, dite_eq_right (by linarith [ht.1])]
          exact hP₂_fin _ (by change 1 / 2 ≤ 2 * (t + 1) - 1; linarith [ht.1])
        obtain ⟨hrA₂_pos, hrA₂_le⟩ := hrA₂
        have hneg : -(2 * (1 - (2 * (t + 1) - 1)) * rA₂) < 0 := by
          have hmul : 0 < 2 * (1 - (2 * (t + 1) - 1)) * rA₂ :=
            mul_pos (by linarith [ht.2]) hrA₂_pos
          linarith
        have hgt : -δA < -(2 * (1 - (2 * (t + 1) - 1)) * rA₂) := by
          have h1 : 2 * (1 - (2 * (t + 1) - 1)) * rA₂ < 1 * rA₂ :=
            mul_lt_mul_of_pos_right (by linarith [ht.1]) hrA₂_pos
          linarith [hrA₂_le]
        rw [hval]
        exact ⟨(1, ⟨-(2 * (1 - (2 * (t + 1) - 1)) * rA₂), ⟨hgt, by linarith⟩⟩),
          ⟨trivial, hneg⟩, rfl⟩)
  set ζ : EssentialCurveClass (HyperbolicSurface g hg) := EssentialCurveClass.mk (Set.range f) h_ess
  have hcard_β : (geodesicSet hg ζ ∩ B).ncard = 1 := by
    obtain ⟨hrB₂_pos, hrB₂_le⟩ := hrB₂
    obtain ⟨hrB₁_pos, hrB₁_le⟩ := hrB₁
    have hsideB : ∀ {posB : Bool} (hsB_eq : sB = if posB then -1 else 1),
        (geodesicSet hg ζ ∩ B).ncard = 1 := by
      intro posB hsB_eq
      subst hsB_eq
      obtain ⟨h_ess_β, -, hcard_β'⟩ :=
        exists_essential_and_inter_eq_one_of_collar_crossing hg β hδB
          (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1 / 2)
          heB_oe hf_inj (u₀ := Circle.exp Real.pi) posB hf_inter_B
          (fun s hs ↦ by
            have hexp : Circle.exp Real.pi * Circle.exp (2 * Real.pi * s) =
                Circle.exp (2 * Real.pi * (1 / 2 + s)) := by
              rw [← Circle.exp_add]; congr 1; ring
            have hmem : 1 / 2 + s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
            have hnot : ¬ (↑(⟨1 / 2 + s, hmem⟩ : I) : ℝ) ≤ 1 / 2 := by
              change ¬ (1 / 2 + s : ℝ) ≤ 1 / 2; linarith [hs.1]
            have hval : f (Circle.exp Real.pi * Circle.exp (2 * Real.pi * s)) =
                projB (covB.symm (1,
                  (-(if posB then (-1 : ℝ) else 1)) * (4 * (2 * (1 / 2 + s) - 1) * rB₂))) := by
              rw [hexp, loopToCircle_apply_exp_of_mem_Icc (P₁.trans P₂) hmem, Path.trans_apply,
                dite_eq_right hnot]
              exact hP₂_init _ (by change 2 * (1 / 2 + s) - 1 ≤ 1 / 4; linarith [hs.2])
            have hlin : 4 * (2 * (1 / 2 + s) - 1) * rB₂ = 8 * s * rB₂ := by ring
            have hpos_mul : 0 < 8 * s * rB₂ := mul_pos (by linarith [hs.1]) hrB₂_pos
            have hlt : 8 * s * rB₂ < δB := by
              have h1 : 8 * s * rB₂ < 1 * rB₂ :=
                mul_lt_mul_of_pos_right (by linarith [hs.2] : 8 * s < 1) hrB₂_pos
              linarith
            cases posB
            · refine ⟨(1, ⟨-(8 * s * rB₂),
                  ⟨by linarith [hpos_mul, hlt], by linarith [hpos_mul, hδB]⟩⟩),
                ⟨trivial, show (-(8 * s * rB₂) : ℝ) < 0 by linarith [hpos_mul]⟩, ?_⟩
              rw [hval, hlin]
              simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
              rfl
            · refine ⟨(1, ⟨8 * s * rB₂, ⟨by linarith [hpos_mul, hδB], hlt⟩⟩),
                ⟨trivial, show (0 : ℝ) < 8 * s * rB₂ by exact hpos_mul⟩, ?_⟩
              rw [hval, hlin]
              simp only [↓reduceIte, neg_neg, one_mul]
              rfl)
          (fun s hs ↦ by
            have hexp : Circle.exp Real.pi * Circle.exp (2 * Real.pi * s) =
                Circle.exp (2 * Real.pi * (1 / 2 + s)) := by
              rw [← Circle.exp_add]; congr 1; ring
            have hmem : 1 / 2 + s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
            have hle : (↑(⟨1 / 2 + s, hmem⟩ : I) : ℝ) ≤ 1 / 2 := by
              change (1 / 2 + s : ℝ) ≤ 1 / 2; linarith [hs.2]
            have hval : f (Circle.exp Real.pi * Circle.exp (2 * Real.pi * s)) =
                projB (covB.symm (1,
                  (if posB then (-1 : ℝ) else 1) * (2 * (1 - 2 * (1 / 2 + s)) * rB₁))) := by
              rw [hexp, loopToCircle_apply_exp_of_mem_Icc (P₁.trans P₂) hmem, Path.trans_apply,
                dite_eq_left hle]
              exact hP₁_fin _ (by change 1 / 2 ≤ 2 * (1 / 2 + s); linarith [hs.1])
            have hlin : 2 * (1 - 2 * (1 / 2 + s)) * rB₁ = -4 * s * rB₁ := by ring
            have hpos : 0 < -4 * s * rB₁ := mul_pos (by linarith [hs.2]) hrB₁_pos
            have hlt : -4 * s * rB₁ < δB := by
              have h1 : -4 * s * rB₁ < 1 * rB₁ :=
                mul_lt_mul_of_pos_right (by linarith [hs.1] : -4 * s < 1) hrB₁_pos
              linarith
            cases posB
            · refine ⟨(1, ⟨-4 * s * rB₁, ⟨by linarith [hpos, hδB], hlt⟩⟩),
                ⟨trivial, show (0 : ℝ) < -4 * s * rB₁ by exact hpos⟩, ?_⟩
              rw [hval, hlin]
              simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
              rfl
            · refine ⟨(1, ⟨4 * s * rB₁, ⟨by linarith [hlt], by linarith [hpos, hδB]⟩⟩),
                ⟨trivial, show (4 * s * rB₁ : ℝ) < 0 by linarith [hpos]⟩, ?_⟩
              rw [hval, hlin]
              simp only [↓reduceIte, neg_mul, one_mul, neg_neg]
              rfl)
      have hmk_eq : EssentialCurveClass.mk (Set.range f) h_ess_β = ζ := by
        rw [EssentialCurveClass.mk_eq_mk_iff]; exact IsAmbientlyIsotopicSet.refl _
      simpa [hmk_eq] using hcard_β'
    rcases hsB with h1 | hm1
    · exact hsideB (posB := false) h1
    · exact hsideB (posB := true) hm1
  -- Step 5: Conclude `IsNonSeparatingCurve hg ζ` and disjointness from every `γ ∈ F`.
  refine ⟨ζ, isNonSeparatingCurve_of_inter_eq_one hg (β := α) hcard_α, ?_, hcard_α, hcard_β⟩
  intro γ hγ
  have hζ_ne_γ : ζ ≠ γ := by
    intro hEq
    have hdisj := hαF γ hγ
    rw [← hEq] at hdisj
    rw [hdisj.symm.inter_eq, Set.ncard_empty] at hcard_α
    omega
  have hf_disj_γ : Set.range f ∩ geodesicSet hg γ = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx_rg hxγ
    have hxK : x ∈ K := Set.mem_biUnion hγ hxγ
    rcases hf_range hx_rg with hxU | (rfl | rfl)
    · exact hxU (Or.inl (Or.inl hxK))
    · exact Set.disjoint_left.mp hKA_disj hpA_A hxK
    · exact Set.disjoint_left.mp hKB_disj hpB_B hxK
  have henc0 : (geodesicSet hg ζ ∩ geodesicSet hg γ).encard = 0 := by
    refine le_antisymm ?_ bot_le
    calc (geodesicSet hg ζ ∩ geodesicSet hg γ).encard
        = geomIntersectionNum ζ γ := (geomIntersectionNum_eq_encard_geodesicSet hg hζ_ne_γ).symm
      _ ≤ (Set.range f ∩ geodesicSet hg γ).encard :=
          geomIntersectionNum_le_encard rfl (mk_geodesicSet hg γ)
      _ = 0 := by rw [hf_disj_γ, Set.encard_empty]
  exact Set.disjoint_iff_inter_eq_empty.mpr (Set.encard_eq_zero.mp henc0)

/-- **Common dual curve existence (unconditional)**: any two disjoint non-separating essential
curve classes `α, β` on `HyperbolicSurface g hg` (`2 ≤ g`) admit a common dual non-separating
essential curve class `ζ` intersecting both `geodesicSet hg α` and `geodesicSet hg β` in exactly
one point. -/
theorem exists_common_dual_of_disjoint_nonSeparating {g : ℕ} (hg : 2 ≤ g)
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hα : IsNonSeparatingCurve hg α) (hβ : IsNonSeparatingCurve hg β)
    (hdisj : Disjoint (geodesicSet hg α) (geodesicSet hg β)) :
    ∃ ζ : EssentialCurveClass (HyperbolicSurface g hg),
      IsNonSeparatingCurve hg ζ ∧
      (geodesicSet hg ζ ∩ geodesicSet hg α).ncard = 1 ∧
      (geodesicSet hg ζ ∩ geodesicSet hg β).ncard = 1 := by
  have hUα : IsConnected (geodesicSet hg α ∪ ⋃ γ ∈ (∅ : Finset _), geodesicSet hg γ)ᶜ := by
    simpa only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.union_empty] using
      (isNonSeparatingCurve_def hg α).mp hα
  have hUβ : IsConnected (geodesicSet hg β ∪ ⋃ γ ∈ (∅ : Finset _), geodesicSet hg γ)ᶜ := by
    simpa only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.union_empty] using
      (isNonSeparatingCurve_def hg β).mp hβ
  obtain ⟨ζ, hζ, -, hA, hB⟩ := exists_common_dual_of_disjoint_of_connected hg ∅ hdisj
    (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
    (fun _ h ↦ False.elim (Finset.notMem_empty _ h)) hUα hUβ
  exact ⟨ζ, hζ, hA, hB⟩

end CommonDual

end TopologicalSpace
