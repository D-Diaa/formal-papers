module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Polytope.MinkowskiDecomposable
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality

import PaperLib.Geometry.Convex.SupportFunction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# McMullen's Minkowski Indecomposability Criterion, Ridge Connectivity, and Polytope Free Sums

Strong face chains (`IsStrongFaceChain`), strongly connected face families
(`IsStronglyConnectedFaceFamily`), facet-touching families (`FaceFamilyTouches`), McMullen's
Minkowski indecomposability criterion
(`isMinkowskiIndecomposable_of_stronglyConnected_touching_facets`), strong ridge connectivity of
the facet family of any polytope of affine dimension at least $3$
(`isStronglyConnectedFaceFamily_facets_of_three_le_affineDim`), Minkowski indecomposability from
indecomposable facets and for simplicial polytopes of dimension at least $3$, and Minkowski
indecomposability of polytope free sums (`polytopeFreeSum`,
`isMinkowskiIndecomposable_polytopeFreeSum`).

All results in this module are proved under standard Lean axioms.

## Main declarations

- `Convex.IsStrongFaceChain`, `Convex.IsStronglyConnectedFaceFamily`, `Convex.FaceFamilyTouches`
- `Convex.isMinkowskiIndecomposable_of_stronglyConnected_touching_facets`,
  `Convex.isMinkowskiIndecomposable_of_stronglyConnected_touching_facets_of_one_le_affineDim`
- `Convex.isStronglyConnectedFaceFamily_facets_of_three_le_affineDim`,
  `Convex.isMinkowskiIndecomposable_of_forall_isFacet_isMinkowskiIndecomposable`,
  `Convex.IsSimplicialPolytope.isMinkowskiIndecomposable_of_three_le_affineDim`
- `Convex.polytopeFreeSum`, `Convex.affineDim_polytopeFreeSum`,
  `Convex.isMinkowskiIndecomposable_of_isFacet_polytopeFreeSum`,
  `Convex.isMinkowskiIndecomposable_polytopeFreeSum`,
  `Convex.isMinkowskiIndecomposable_polytopeFreeSum_of_neg_eq`
-/

public section

open Set Filter Topology
open scoped Pointwise

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Strong face chains, strongly connected face families, and facet-touching -/

section StrongChains
section Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A list of subsets $L = [F_0, \dots, F_m]$ is a **strong face chain** if every consecutive pair
intersects in affine dimension at least $1$: $\dim_{\mathrm{aff}}(F_i \cap F_{i+1}) \ge 1$. -/
def IsStrongFaceChain (L : List (Set E)) : Prop :=
  L.IsChain fun F G ↦ 1 ≤ affineDim (F ∩ G)

theorem isStrongFaceChain_def (L : List (Set E)) :
    IsStrongFaceChain L = L.IsChain (fun F G ↦ 1 ≤ affineDim (F ∩ G)) := by rfl

@[simp, grind =] theorem isStrongFaceChain_iff {L : List (Set E)} :
    IsStrongFaceChain L ↔ L.IsChain (fun F G ↦ 1 ≤ affineDim (F ∩ G)) := by rfl

theorem IsStrongFaceChain.nil : IsStrongFaceChain ([] : List (Set E)) := List.IsChain.nil

theorem IsStrongFaceChain.singleton (F : Set E) : IsStrongFaceChain [F] :=
  List.isChain_singleton F

theorem isStrongFaceChain_cons_cons {F G : Set E} {L : List (Set E)} :
    IsStrongFaceChain (F :: G :: L) ↔ 1 ≤ affineDim (F ∩ G) ∧ IsStrongFaceChain (G :: L) :=
  List.isChain_cons_cons

theorem IsStrongFaceChain.append_overlap {L₁ L₂ L₃ : List (Set E)}
    (h₁ : IsStrongFaceChain (L₁ ++ L₂)) (h₂ : IsStrongFaceChain (L₂ ++ L₃)) (hn : L₂ ≠ []) :
    IsStrongFaceChain (L₁ ++ L₂ ++ L₃) := List.IsChain.append_overlap h₁ h₂ hn

theorem IsStrongFaceChain.reverse {L : List (Set E)} (hL : IsStrongFaceChain L) :
    IsStrongFaceChain L.reverse := by
  rw [isStrongFaceChain_iff, List.isChain_reverse]
  exact hL.imp fun F G h ↦ by rwa [inter_comm]
end Module

section Topological
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A family $\mathcal{F}$ of nonempty faces of $P$ is **strongly connected** if any two members
of $\mathcal{F}$ can be joined by a nonempty `IsStrongFaceChain` in $\mathcal{F}$. -/
def IsStronglyConnectedFaceFamily (P : Set E) (ℱ : Set (Set E)) : Prop :=
  (∀ F ∈ ℱ, IsFace P F ∧ F.Nonempty) ∧
    ∀ F ∈ ℱ, ∀ G ∈ ℱ, ∃ L : List (Set E),
      L ≠ [] ∧ (∀ H ∈ L, H ∈ ℱ) ∧ IsStrongFaceChain L ∧
        L.head? = some F ∧ L.getLast? = some G

theorem isStronglyConnectedFaceFamily_def (P : Set E) (ℱ : Set (Set E)) :
    IsStronglyConnectedFaceFamily P ℱ = ((∀ F ∈ ℱ, IsFace P F ∧ F.Nonempty) ∧
      ∀ F ∈ ℱ, ∀ G ∈ ℱ, ∃ L : List (Set E),
        L ≠ [] ∧ (∀ H ∈ L, H ∈ ℱ) ∧ IsStrongFaceChain L ∧
          L.head? = some F ∧ L.getLast? = some G) := by rfl

@[simp, grind =] theorem isStronglyConnectedFaceFamily_iff {P : Set E} {ℱ : Set (Set E)} :
    IsStronglyConnectedFaceFamily P ℱ ↔ (∀ F ∈ ℱ, IsFace P F ∧ F.Nonempty) ∧
      ∀ F ∈ ℱ, ∀ G ∈ ℱ, ∃ L : List (Set E),
        L ≠ [] ∧ (∀ H ∈ L, H ∈ ℱ) ∧ IsStrongFaceChain L ∧
          L.head? = some F ∧ L.getLast? = some G := by rfl
end Topological

/-- A family of sets $\mathcal{F}$ **touches** $H$ if $(\bigcup_{F \in \mathcal{F}} F) \cap H$ is
nonempty. -/
def FaceFamilyTouches {E : Type*} (ℱ : Set (Set E)) (H : Set E) : Prop :=
  ((⋃ F ∈ ℱ, F) ∩ H).Nonempty

theorem faceFamilyTouches_def {E : Type*} (ℱ : Set (Set E)) (H : Set E) :
    FaceFamilyTouches ℱ H = ((⋃ F ∈ ℱ, F) ∩ H).Nonempty := by rfl

@[simp, grind =] theorem faceFamilyTouches_iff {E : Type*} {ℱ : Set (Set E)} {H : Set E} :
    FaceFamilyTouches ℱ H ↔ ((⋃ F ∈ ℱ, F) ∩ H).Nonempty := by rfl

theorem faceFamilyTouches_iff_exists {E : Type*} {ℱ : Set (Set E)} {H : Set E} :
    FaceFamilyTouches ℱ H ↔ ∃ F ∈ ℱ, (F ∩ H).Nonempty := by
  simp only [faceFamilyTouches_iff, Set.Nonempty, mem_inter_iff, mem_iUnion]
  exact ⟨fun ⟨x, ⟨F, hF, hxF⟩, hxH⟩ ↦ ⟨F, hF, x, hxF, hxH⟩,
    fun ⟨F, hF, x, hxF, hxH⟩ ↦ ⟨x, ⟨F, hF, hxF⟩, hxH⟩⟩
end StrongChains

/-! ### 2. McMullen's Minkowski indecomposability criterion -/

section McMullenCriterion
private lemma singleton_add_eq_vadd {F : Type*} [AddCommGroup F] (v : F) (S : Set F) :
    ({v} : Set F) + S = v +ᵥ S := Set.ext fun x ↦ by
  simp only [Set.mem_add, mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨u, hu, y, hy, h⟩ ↦ ⟨y, hy, mem_singleton_iff.mp hu ▸ h⟩,
    fun ⟨y, hy, h⟩ ↦ ⟨v, mem_singleton v, y, hy, h⟩⟩

private lemma vadd_add_vadd {F : Type*} [AddCommGroup F] (u v : F) (A B : Set F) :
    (u +ᵥ A) + (v +ᵥ B) = (u + v) +ᵥ (A + B) := by
  rw [← singleton_add_eq_vadd, ← singleton_add_eq_vadd, ← singleton_add_eq_vadd,
    add_add_add_comm, Set.singleton_add_singleton]

private lemma zero_set_eq_singleton {F : Type*} [Zero F] : (0 : Set F) = {0} := by
  ext x; simp [Set.mem_zero]

private lemma isPolytope_vadd {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) {P : Set E}
    (hP : IsPolytope P) : IsPolytope (v +ᵥ P) :=
  singleton_add_eq_vadd v P ▸ (isPolytope_singleton v).add hP

private lemma nonempty_of_one_le_affineDim {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (h : 1 ≤ affineDim S) : S.Nonempty := by
  by_contra h0; rw [not_nonempty_iff_eq_empty] at h0; rw [h0, affineDim_empty] at h; omega

section NormedHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma eq_zero_of_ray_mem_isBounded {P : Set E} (hb : Bornology.IsBounded P) {x₀ v : E}
    (hray : ∀ t : ℝ, 0 < t → x₀ + t • v ∈ P) : v = 0 := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp hb
  by_contra hv0; have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := (max R 0 + ‖x₀‖ + 1) / ‖v‖; have htp : 0 < t := div_pos (by positivity) hvp
  have hbd : ‖x₀ + t • v‖ ≤ R := by simpa [dist_zero_right] using hR (hray t htp)
  have htri : ‖t • v‖ ≤ ‖x₀ + t • v‖ + ‖x₀‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (x₀ + t • v) x₀
  have htv : ‖t • v‖ = max R 0 + ‖x₀‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg htp.le, div_mul_cancel₀ _ hvp.ne']
  linarith [le_max_left R 0]

private lemma supportFace_add (K L : ConvexBody E) (f : StrongDual ℝ E) :
    (K + L).supportFace f = K.supportFace f + L.supportFace f := by
  ext z; rw [ConvexBody.mem_supportFace, ← SetLike.mem_coe, ConvexBody.coe_add, Set.mem_add,
    ConvexBody.supportFun_add, Set.mem_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hx, y, hy, rfl⟩, hfz⟩; rw [SetLike.mem_coe] at hx hy; rw [map_add] at hfz
    have hfx := K.apply_le_supportFun f hx; have hfy := L.apply_le_supportFun f hy
    exact ⟨x, ConvexBody.mem_supportFace.mpr ⟨hx, by linarith⟩,
      y, ConvexBody.mem_supportFace.mpr ⟨hy, by linarith⟩, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨hxK, hfx⟩ := ConvexBody.mem_supportFace.mp hx
    obtain ⟨hyL, hfy⟩ := ConvexBody.mem_supportFace.mp hy
    exact ⟨⟨x, hxK, y, hyL, rfl⟩, by rw [map_add, hfx, hfy]⟩

private lemma supportFace_add_dual_eq_inter {K : ConvexBody E} {f g : StrongDual ℝ E}
    (hne : (K.supportFace f ∩ K.supportFace g).Nonempty) :
    K.supportFace (f + g) = K.supportFace f ∩ K.supportFace g := by
  obtain ⟨x₀, hx₀f, hx₀g⟩ := hne; rw [ConvexBody.mem_supportFace] at hx₀f hx₀g
  have hsup : K.supportFun (f + g) = K.supportFun f + K.supportFun g :=
    le_antisymm (K.supportFun_add_le f g)
      (by simpa [hx₀f.2, hx₀g.2] using K.apply_le_supportFun (f + g) hx₀f.1)
  ext x; rw [ConvexBody.mem_supportFace, mem_inter_iff, ConvexBody.mem_supportFace,
    ConvexBody.mem_supportFace, add_apply, hsup]
  refine ⟨fun ⟨hx, _⟩ ↦ ?_, fun ⟨⟨hx, _⟩, ⟨_, _⟩⟩ ↦ ⟨hx, by linarith⟩⟩
  have hfx := K.apply_le_supportFun f hx; have hgx := K.apply_le_supportFun g hx
  exact ⟨⟨hx, by linarith⟩, ⟨hx, by linarith⟩⟩

private lemma exists_supportFace_of_isFace {K : ConvexBody E} {F : Set E}
    (hF : IsFace (K : Set E) F) (hFne : F.Nonempty) :
    ∃ f : StrongDual ℝ E, F = K.supportFace f := by
  obtain ⟨f, rfl⟩ := hF hFne; obtain ⟨x₀, hx₀, hmax₀⟩ := hFne
  have hsup : K.supportFun f = f x₀ :=
    le_antisymm (K.supportFun_le_iff.mpr hmax₀) (K.apply_le_supportFun f hx₀)
  refine ⟨f, Set.ext fun x ↦ ?_⟩
  simp only [mem_ofPred_eq, ConvexBody.mem_supportFace, SetLike.mem_coe, hsup]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, le_antisymm (hmax₀ x hx) (h x₀ hx₀)⟩,
    fun ⟨hx, heq⟩ ↦ ⟨hx, fun y hy ↦ heq ▸ hmax₀ y hy⟩⟩

private lemma supportFace_vadd_smul {K : ConvexBody E} {f g : StrongDual ℝ E}
    (t : E) {r : ℝ} (hr : 0 ≤ r) (hne : (K.supportFace f ∩ K.supportFace g).Nonempty)
    (KA : ConvexBody E) (hKA : (KA : Set E) = t +ᵥ r • K.supportFace f) :
    KA.supportFace g = t +ᵥ r • (K.supportFace f ∩ K.supportFace g) := by
  obtain ⟨d₀, hd₀f, hd₀g⟩ := hne; have hd₀g' := ConvexBody.mem_supportFace.mp hd₀g
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hKA_sing : (KA : Set E) = {t} := by
      rw [hKA, zero_smul_set (⟨d₀, hd₀f⟩ : (K.supportFace f).Nonempty),
        zero_set_eq_singleton, vadd_set_singleton, vadd_eq_add, add_zero]
    have hRHS : t +ᵥ (0 : ℝ) • (K.supportFace f ∩ K.supportFace g) = {t} := by
      rw [zero_smul_set (⟨d₀, hd₀f, hd₀g⟩ : (K.supportFace f ∩ K.supportFace g).Nonempty),
        zero_set_eq_singleton, vadd_set_singleton, vadd_eq_add, add_zero]
    rw [hRHS]; refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr ?_)
    · exact hKA_sing ▸ SetLike.mem_coe.mpr (ConvexBody.mem_supportFace.mp hx).1
    · obtain ⟨z, hz⟩ := KA.nonempty_supportFace g
      have hzt : z = t :=
        mem_singleton_iff.mp (hKA_sing ▸ SetLike.mem_coe.mpr (ConvexBody.mem_supportFace.mp hz).1)
      rwa [hzt] at hz
  · have hsup : KA.supportFun g = g t + r * K.supportFun g := by
      refine le_antisymm (KA.supportFun_le_iff.mpr fun z hz ↦ ?_) ?_
      · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ : z ∈ t +ᵥ r • K.supportFace f :=
          hKA ▸ SetLike.mem_coe.mpr hz
        have hgx := K.apply_le_supportFun g (ConvexBody.mem_supportFace.mp hx).1
        simp only [vadd_eq_add, map_add, map_smul, smul_eq_mul]; nlinarith
      · have hmem : t + r • d₀ ∈ KA := SetLike.mem_coe.mp (hKA ▸ ⟨r • d₀, ⟨d₀, hd₀f, rfl⟩, rfl⟩)
        simpa [map_add, map_smul, smul_eq_mul, hd₀g'.2] using KA.apply_le_supportFun g hmem
    ext z; rw [ConvexBody.mem_supportFace, ← SetLike.mem_coe, hKA, hsup]; refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, ⟨x, hxf, rfl⟩, rfl⟩, hgz⟩
      simp only [vadd_eq_add, map_add, map_smul, smul_eq_mul] at hgz
      have hgx : g x = K.supportFun g := mul_left_cancel₀ hr_pos.ne' (by linarith)
      exact ⟨r • x, ⟨x, ⟨hxf,
        ConvexBody.mem_supportFace.mpr ⟨(ConvexBody.mem_supportFace.mp hxf).1, hgx⟩⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, ⟨hxf, hxg⟩, rfl⟩, rfl⟩
      exact ⟨⟨r • x, ⟨x, hxf, rfl⟩, rfl⟩, by
        simp [vadd_eq_add, map_add, map_smul, smul_eq_mul, (ConvexBody.mem_supportFace.mp hxg).2]⟩

private lemma homothety_eq_of_edge_step {P Q R : Set E} (hP : IsPolytope P) (hsum : P = Q + R)
    {F₁ F₂ : Set E} {f₁ f₂ : StrongDual ℝ E} {t₁ t₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (KP : ConvexBody E) (hKP : (KP : Set E) = P) (KQ : ConvexBody E) (hKQ : (KQ : Set E) = Q)
    (KR : ConvexBody E) (hKR : (KR : Set E) = R) (hF₁ : F₁ = KP.supportFace f₁)
    (hQ₁ : KQ.supportFace f₁ = t₁ +ᵥ r₁ • F₁) (hF₂ : F₂ = KP.supportFace f₂)
    (hQ₂ : KQ.supportFace f₂ = t₂ +ᵥ r₂ • F₂) (hdim : 1 ≤ affineDim (F₁ ∩ F₂)) :
    r₁ = r₂ ∧ t₁ = t₂ := by
  subst hF₁; subst hF₂; have hDne := nonempty_of_one_le_affineDim hdim
  have hKsum : KP = KQ + KR :=
    SetLike.coe_injective (by rw [ConvexBody.coe_add, hKP, hKQ, hKR, hsum])
  have hD_supp := supportFace_add_dual_eq_inter hDne
  obtain ⟨z₀, hz₀⟩ := hD_supp.symm ▸ hDne
  obtain ⟨q₀, hq₀, r₀, hr₀, hqr₀⟩ := (hKsum ▸ supportFace_add KQ KR (f₁ + f₂)) ▸ hz₀
  have hq₀_12 : q₀ ∈ KQ.supportFace f₁ ∩ KQ.supportFace f₂ := by
    have hz₁ : q₀ + r₀ ∈ KP.supportFace f₁ := (hD_supp ▸ hqr₀ ▸ hz₀).1
    have hz₂ : q₀ + r₀ ∈ KP.supportFace f₂ := (hD_supp ▸ hqr₀ ▸ hz₀).2
    rw [hKsum, supportFace_add] at hz₁ hz₂
    obtain ⟨q₁, hq₁, r₁', hr₁', heq₁⟩ := hz₁; obtain ⟨q₂, hq₂, r₂', hr₂', heq₂⟩ := hz₂
    have hq₀K := (ConvexBody.mem_supportFace.mp hq₀).1
    have hr₀K := (ConvexBody.mem_supportFace.mp hr₀).1
    have hf₁_sum : f₁ q₀ + f₁ r₀ = KQ.supportFun f₁ + KR.supportFun f₁ := by
      rw [← map_add, ← heq₁, map_add, (ConvexBody.mem_supportFace.mp hq₁).2,
        (ConvexBody.mem_supportFace.mp hr₁').2]
    have hf₂_sum : f₂ q₀ + f₂ r₀ = KQ.supportFun f₂ + KR.supportFun f₂ := by
      rw [← map_add, ← heq₂, map_add, (ConvexBody.mem_supportFace.mp hq₂).2,
        (ConvexBody.mem_supportFace.mp hr₂').2]
    exact ⟨ConvexBody.mem_supportFace.mpr ⟨hq₀K,
        by linarith [KQ.apply_le_supportFun f₁ hq₀K, KR.apply_le_supportFun f₁ hr₀K]⟩,
      ConvexBody.mem_supportFace.mpr ⟨hq₀K,
        by linarith [KQ.apply_le_supportFun f₂ hq₀K, KR.apply_le_supportFun f₂ hr₀K]⟩⟩
  have hBody_inter {f g : StrongDual ℝ E} (hne : (KQ.supportFace f ∩ KQ.supportFace g).Nonempty) :
      (KQ.supportFaceBody f).supportFace g = KQ.supportFace f ∩ KQ.supportFace g := by
    obtain ⟨q', hq'f, hq'g⟩ := hne
    have hq'B : q' ∈ KQ.supportFaceBody f :=
      ConvexBody.mem_supportFaceBody.mpr (ConvexBody.mem_supportFace.mp hq'f)
    have hsup : (KQ.supportFaceBody f).supportFun g = KQ.supportFun g := le_antisymm
      ((KQ.supportFaceBody f).supportFun_le_iff.mpr fun x hx ↦
        KQ.apply_le_supportFun g (ConvexBody.mem_supportFaceBody.mp hx).1)
      (by simpa [(ConvexBody.mem_supportFace.mp hq'g).2] using
        (KQ.supportFaceBody f).apply_le_supportFun g hq'B)
    ext x; rw [ConvexBody.mem_supportFace, ConvexBody.mem_supportFaceBody, mem_inter_iff,
      ConvexBody.mem_supportFace, ConvexBody.mem_supportFace, hsup]
    exact ⟨fun ⟨⟨hxK, hxf⟩, hxg⟩ ↦ ⟨⟨hxK, hxf⟩, hxK, hxg⟩,
      fun ⟨⟨hxK, hxf⟩, _, hxg⟩ ↦ ⟨⟨hxK, hxf⟩, hxg⟩⟩
  have h₁_eq := supportFace_vadd_smul t₁ hr₁ hDne (KQ.supportFaceBody f₁)
    ((KQ.coe_supportFaceBody f₁).trans hQ₁)
  have h₂_eq := supportFace_vadd_smul t₂ hr₂ (inter_comm (KP.supportFace f₁) _ ▸ hDne)
    (KQ.supportFaceBody f₂) ((KQ.coe_supportFaceBody f₂).trans hQ₂)
  rw [hBody_inter ⟨q₀, hq₀_12⟩] at h₁_eq
  rw [hBody_inter ⟨q₀, hq₀_12.2, hq₀_12.1⟩, inter_comm (KQ.supportFace f₂),
    inter_comm (KP.supportFace f₂)] at h₂_eq
  have hD_poly : IsPolytope (KP.supportFace f₁ ∩ KP.supportFace f₂) :=
    hP.of_isFace ((hKP ▸ KP.isExposed_supportFace f₁).inter (hKP ▸ KP.isExposed_supportFace f₂))
  exact eq_and_eq_of_vadd_smul_eq hD_poly hdim hr₁ hr₂ (h₁_eq.symm.trans h₂_eq)
end NormedHelpers

section FiniteDimCriterion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma mem_of_forall_isFacet_le {P : Set E} (hP : IsPolytope P) (hPne : P.Nonempty)
    {x : E} (hxA : x ∈ affineSpan ℝ P) (hle : ∀ H : Set E, IsFacet P H → ∀ l : StrongDual ℝ E,
      H = {y ∈ P | ∀ z ∈ P, l z ≤ l y} → ∀ w ∈ H, l x ≤ l w) : x ∈ P := by
  by_contra hxnotP
  obtain ⟨p₀, hp₀int⟩ := hPne.intrinsicInterior hP.convex
  have hp₀P : p₀ ∈ P := intrinsicInterior_subset hp₀int
  let f : ℝ → E := fun t ↦ AffineMap.lineMap p₀ x t
  have hf_cont : Continuous f := by change Continuous fun t : ℝ ↦ t • (x - p₀) + p₀; fun_prop
  have hfA (t : ℝ) : f t ∈ affineSpan ℝ P :=
    AffineMap.lineMap_mem t (subset_affineSpan ℝ P hp₀P) hxA
  obtain ⟨t₀, ht₀S, ht₀max⟩ := (isCompact_Icc.inter_right
    (hP.isCompact.isClosed.preimage hf_cont)).exists_isGreatest
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [f] using hp₀P⟩
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀S.1.2 fun h1 ↦ hxnotP (by simpa [f, h1] using ht₀S.2)
  have hstep (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (hsint : f s ∈ intrinsicInterior ℝ P) :
      s < t₀ := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hsint
    have htend : Tendsto f (𝓝[>] s) (𝓝 (f s)) :=
      (hf_cont.continuousAt (x := s)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi s))
    obtain ⟨t, ⟨htgt, htlt1⟩, htU⟩ := (Filter.Eventually.and
      (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi s))
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs1))) (htend.eventually hsint.2)).exists
    exact lt_of_lt_of_le htgt (ht₀max ⟨⟨(hs0.trans_lt htgt).le, htlt1.le⟩, htU (hfA t)⟩)
  have ht₀_pos : 0 < t₀ := hstep 0 le_rfl zero_lt_one (by simpa [f] using hp₀int)
  let q : E := f t₀; have hqP : q ∈ P := ht₀S.2
  have hMneP : minimalFace P q ≠ P := fun hMP ↦ (hstep t₀ ht₀_pos.le ht₀_lt1
    ((eq_minimalFace_iff_mem_intrinsicInterior hP (isFace_self P) hqP).mp hMP.symm)).false
  obtain ⟨H, hH, hMH⟩ :=
    exists_isFacet_superset hP (isFace_minimalFace hP hqP) (minimalFace_nonempty P q) hMneP
  obtain ⟨l, hlH⟩ := hH.isFace hH.nonempty; have hqH : q ∈ H := hMH (mem_minimalFace P q)
  have hxle : l x ≤ l q := hle H hH l hlH q hqH
  have hp₀_lt : l p₀ < l q := lt_of_le_of_ne ((hlH ▸ hqH).2 p₀ hp₀P) fun heq ↦ hH.ne
    (hH.isFace.eq_of_mem_intrinsicInterior
      (hlH.symm ▸ ⟨hp₀P, fun z hz ↦ heq.symm ▸ (hlH ▸ hqH).2 z hz⟩) hp₀int)
  have hq_lin : l q = (1 - t₀) * l p₀ + t₀ * l x := by
    rw [show q = (1 - t₀) • p₀ + t₀ • x from AffineMap.lineMap_apply_module p₀ x t₀,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  nlinarith

private lemma subset_smul_of_forall_isFacet_le {P₀ A : Set E} (hP₀ : IsPolytope P₀)
    (h0P₀ : (0 : E) ∈ P₀) (hAP₀ : A ⊆ P₀) {s : ℝ} (hs : 0 ≤ s)
    (hle : ∀ H₀ : Set E, IsFacet P₀ H₀ → ∀ l : StrongDual ℝ E,
      H₀ = {y ∈ P₀ | ∀ z ∈ P₀, l z ≤ l y} → ∀ w₀ ∈ H₀, ∀ a ∈ A, l a ≤ s * l w₀) :
    A ⊆ s • P₀ := fun a ha ↦ by
  have hsmul_aff (c : ℝ) : c • a ∈ affineSpan ℝ P₀ := by
    simpa [AffineMap.lineMap_apply_module] using
      AffineMap.lineMap_mem c (subset_affineSpan ℝ P₀ h0P₀) (subset_affineSpan ℝ P₀ (hAP₀ ha))
  rcases hs.eq_or_lt with rfl | hs_pos
  · have hray : ∀ u : ℝ, 0 < u → (0 : E) + u • a ∈ P₀ := fun u _ ↦ by
      rw [zero_add]; exact mem_of_forall_isFacet_le hP₀ ⟨0, h0P₀⟩ (hsmul_aff u)
        fun H₀ hH₀ l hlH₀ w₀ hw₀ ↦ by
          have hla := hle H₀ hH₀ l hlH₀ w₀ hw₀ a ha
          have h0w : 0 ≤ l w₀ := by have h := (hlH₀ ▸ hw₀).2 0 h0P₀; rwa [map_zero] at h
          rw [map_smul, smul_eq_mul]; nlinarith
    exact (eq_zero_of_ray_mem_isBounded hP₀.isCompact.isBounded hray) ▸ ⟨0, h0P₀, smul_zero 0⟩
  · refine ⟨s⁻¹ • a, mem_of_forall_isFacet_le hP₀ ⟨0, h0P₀⟩ (hsmul_aff s⁻¹)
      fun H₀ hH₀ l hlH₀ w₀ hw₀ ↦ ?_, smul_inv_smul₀ hs_pos.ne' a⟩
    rw [map_smul, smul_eq_mul]; exact (inv_mul_le_iff₀ hs_pos).mpr (hle H₀ hH₀ l hlH₀ w₀ hw₀ a ha)

/-- **McMullen's Minkowski indecomposability criterion**: if a nonempty convex polytope $P$ admits
a nonempty strongly connected family $\mathcal{F}$ of Minkowski indecomposable faces that touches
every facet of $P$, then $P$ is Minkowski indecomposable. -/
theorem isMinkowskiIndecomposable_of_stronglyConnected_touching_facets
    {P : Set E} (hP : IsPolytope P) (hPne : P.Nonempty) {ℱ : Set (Set E)}
    (hℱne : ℱ.Nonempty) (hℱconn : IsStronglyConnectedFaceFamily P ℱ)
    (hℱind : ∀ F ∈ ℱ, IsMinkowskiIndecomposable F)
    (hℱtouch : ∀ H : Set E, IsFacet P H → FaceFamilyTouches ℱ H) :
    IsMinkowskiIndecomposable P := by
  refine isMinkowskiIndecomposable_iff_forall.mpr ⟨hP, fun Q R hQ hR hsum ↦ ?_⟩
  obtain ⟨_, q_i, hq_i, r_i, hr_i, -⟩ := (hsum ▸ hPne : (Q + R).Nonempty)
  let KP : ConvexBody E := ⟨P, hP.convex, hP.isCompact, hPne⟩
  let KQ : ConvexBody E := ⟨Q, hQ.convex, hQ.isCompact, ⟨q_i, hq_i⟩⟩
  let KR : ConvexBody E := ⟨R, hR.convex, hR.isCompact, ⟨r_i, hr_i⟩⟩
  have hKsum : KP = KQ + KR := SetLike.coe_injective (by rw [ConvexBody.coe_add]; exact hsum)
  have hex_param (F : Set E) (hF : F ∈ ℱ) :
      ∃ (f : StrongDual ℝ E) (t : E) (r : ℝ), r ∈ Icc (0 : ℝ) 1 ∧ F = KP.supportFace f ∧
        KQ.supportFace f = t +ᵥ r • F ∧ KR.supportFace f = (-t) +ᵥ (1 - r) • F := by
    obtain ⟨hFface, hFne⟩ := hℱconn.1 F hF
    obtain ⟨f, hfF⟩ := exists_supportFace_of_isFace (K := KP) hFface hFne
    have hfsum : F = KQ.supportFace f + KR.supportFace f :=
      hfF.trans ((congrArg (fun C ↦ C.supportFace f) hKsum).trans (supportFace_add KQ KR f))
    obtain ⟨t, r, hr, hQF, hRF⟩ := (hℱind F hF).exists_nonneg_homothety_of_eq_add hFne
      (hQ.of_isFace (KQ.isExposed_supportFace f)) (hR.of_isFace (KR.isExposed_supportFace f))
      hfsum
    exact ⟨f, t, r, hr, hfF, hQF, hRF⟩
  choose fF tF rF hrF hfF hQF hRF using fun F : ℱ ↦ hex_param F.1 F.2
  obtain ⟨F₀, hF₀⟩ := hℱne
  let t : E := tF ⟨F₀, hF₀⟩; let r : ℝ := rF ⟨F₀, hF₀⟩; have hr := hrF ⟨F₀, hF₀⟩
  have hchain : ∀ L : List (Set E), IsStrongFaceChain L → (∀ H ∈ L, H ∈ ℱ) →
      ∀ (F G : Set E) (hF : F ∈ ℱ) (hG : G ∈ ℱ), L.head? = some F → L.getLast? = some G →
        rF ⟨F, hF⟩ = rF ⟨G, hG⟩ ∧ tF ⟨F, hF⟩ = tF ⟨G, hG⟩ := by
    intro L; induction L with
    | nil => intro _ _ _ _ _ _ hh _; simp at hh
    | cons A L' ih =>
      rcases L' with _ | ⟨B, L''⟩
      · intro _ _ F G hF hG hh hl
        simp only [List.head?_cons, Option.some.injEq] at hh
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        subst hh; subst hl; exact ⟨rfl, rfl⟩
      · intro hch hmem F G hF hG hh hl
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        have hB : B ∈ ℱ := hmem B (List.mem_cons_of_mem A List.mem_cons_self)
        obtain ⟨hAB_dim, hch'⟩ := isStrongFaceChain_cons_cons.mp hch
        have hstep := homothety_eq_of_edge_step hP hsum (hrF ⟨A, hF⟩).1 (hrF ⟨B, hB⟩).1
          KP rfl KQ rfl KR rfl (hfF ⟨A, hF⟩) (hQF ⟨A, hF⟩) (hfF ⟨B, hB⟩) (hQF ⟨B, hB⟩) hAB_dim
        have hrest := ih hch' (fun H hH ↦ hmem H (List.mem_cons_of_mem A hH))
          B G hB hG rfl (by simpa using hl)
        exact ⟨hstep.1.trans hrest.1, hstep.2.trans hrest.2⟩
  have hmem_QR : ∀ F ∈ ℱ, ∀ p ∈ F, t + r • p ∈ Q ∧ -t + (1 - r) • p ∈ R := fun F hF p hp ↦ by
    obtain ⟨L, _, hLℱ, hLch, hh, hl⟩ := hℱconn.2 F₀ hF₀ F hF
    obtain ⟨hr_eq, ht_eq⟩ := hchain L hLch hLℱ F₀ F hF₀ hF hh hl
    have hq_mem : t + r • p ∈ KQ.supportFace (fF ⟨F, hF⟩) := by
      rw [hQF ⟨F, hF⟩, ← hr_eq, ← ht_eq]; exact ⟨r • p, ⟨p, hp, rfl⟩, rfl⟩
    have hr_mem : -t + (1 - r) • p ∈ KR.supportFace (fF ⟨F, hF⟩) := by
      rw [hRF ⟨F, hF⟩, ← hr_eq, ← ht_eq]; exact ⟨(1 - r) • p, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨(ConvexBody.mem_supportFace.mp hq_mem).1, (ConvexBody.mem_supportFace.mp hr_mem).1⟩
  obtain ⟨x₀, hx₀F₀⟩ := (hℱconn.1 F₀ hF₀).2
  have hx₀P : x₀ ∈ P := (hℱconn.1 F₀ hF₀).1.subset hx₀F₀
  obtain ⟨hx₀Q, hx₀R⟩ := hmem_QR F₀ hF₀ x₀ hx₀F₀
  let P₀ : Set E := (-x₀) +ᵥ P; let Q₀ : Set E := (-(t + r • x₀)) +ᵥ Q
  let R₀ : Set E := (-(-t + (1 - r) • x₀)) +ᵥ R
  have hP₀_poly : IsPolytope P₀ := isPolytope_vadd (-x₀) hP
  have hQ₀_poly : IsPolytope Q₀ := isPolytope_vadd (-(t + r • x₀)) hQ
  have hR₀_poly : IsPolytope R₀ := isPolytope_vadd (-(-t + (1 - r) • x₀)) hR
  have h0P₀ : (0 : E) ∈ P₀ := ⟨x₀, hx₀P, neg_add_cancel x₀⟩
  have h0Q₀ : (0 : E) ∈ Q₀ := ⟨t + r • x₀, hx₀Q, neg_add_cancel _⟩
  have h0R₀ : (0 : E) ∈ R₀ := ⟨-t + (1 - r) • x₀, hx₀R, neg_add_cancel _⟩
  have hsum₀ : P₀ = Q₀ + R₀ := by
    rw [show Q₀ + R₀ = (-(t + r • x₀) + -(-t + (1 - r) • x₀)) +ᵥ (Q + R) from
      vadd_add_vadd _ _ Q R, show -(t + r • x₀) + -(-t + (1 - r) • x₀) = -x₀ by
        rw [sub_smul, one_smul]; abel, ← hsum]
  let KP₀ : ConvexBody E := ⟨P₀, hP₀_poly.convex, hP₀_poly.isCompact, ⟨0, h0P₀⟩⟩
  let KQ₀ : ConvexBody E := ⟨Q₀, hQ₀_poly.convex, hQ₀_poly.isCompact, ⟨0, h0Q₀⟩⟩
  let KR₀ : ConvexBody E := ⟨R₀, hR₀_poly.convex, hR₀_poly.isCompact, ⟨0, h0R₀⟩⟩
  have hKsum₀ : KP₀ = KQ₀ + KR₀ :=
    SetLike.coe_injective (by rw [ConvexBody.coe_add]; exact hsum₀)
  have hfacet_bound (H₀ : Set E) (hH₀ : IsFacet P₀ H₀) (l : StrongDual ℝ E)
      (hlH₀ : H₀ = {y ∈ P₀ | ∀ z ∈ P₀, l z ≤ l y}) (w₀ : E) (hw₀ : w₀ ∈ H₀) :
      KQ₀.supportFun l = r * l w₀ ∧ KR₀.supportFun l = (1 - r) * l w₀ := by
    have hH_facet : IsFacet P (x₀ +ᵥ H₀) :=
      (show x₀ +ᵥ P₀ = P by simp [P₀, vadd_vadd]) ▸ (isFacet_vadd x₀ P₀ H₀).mpr hH₀
    obtain ⟨F, hF, p, hpF, p₀, hp₀H₀, rfl⟩ :=
      faceFamilyTouches_iff_exists.mp (hℱtouch (x₀ +ᵥ H₀) hH_facet)
    have hp₀_eq : l p₀ = l w₀ :=
      le_antisymm ((hlH₀ ▸ hw₀).2 p₀ (hlH₀ ▸ hp₀H₀).1) ((hlH₀ ▸ hp₀H₀).2 w₀ (hlH₀ ▸ hw₀).1)
    have hsupP₀ : KP₀.supportFun l = l w₀ :=
      le_antisymm (KP₀.supportFun_le_iff.mpr (hlH₀ ▸ hw₀).2)
        (KP₀.apply_le_supportFun l (hlH₀ ▸ hw₀).1)
    obtain ⟨hpQ, hpR⟩ := hmem_QR F hF (x₀ + p₀) hpF
    have hrp₀Q₀ : r • p₀ ∈ KQ₀ := SetLike.mem_coe.mp ⟨t + r • (x₀ + p₀), hpQ, by
      simp only [vadd_eq_add, smul_add]; abel⟩
    have h1rp₀R₀ : (1 - r) • p₀ ∈ KR₀ := SetLike.mem_coe.mp ⟨-t + (1 - r) • (x₀ + p₀), hpR, by
      simp only [vadd_eq_add, smul_add]; abel⟩
    have hleQ : r * l w₀ ≤ KQ₀.supportFun l := by
      simpa [map_smul, smul_eq_mul, hp₀_eq] using KQ₀.apply_le_supportFun l hrp₀Q₀
    have hleR : (1 - r) * l w₀ ≤ KR₀.supportFun l := by
      simpa [map_smul, smul_eq_mul, hp₀_eq] using KR₀.apply_le_supportFun l h1rp₀R₀
    have hadd_sup : KQ₀.supportFun l + KR₀.supportFun l = l w₀ := by
      rw [← ConvexBody.supportFun_add, ← hKsum₀, hsupP₀]
    exact ⟨by linarith, by linarith⟩
  have hQ₀_sub : Q₀ ⊆ r • P₀ := subset_smul_of_forall_isFacet_le hP₀_poly h0P₀
    (fun q hq ↦ hsum₀ ▸ ⟨q, hq, 0, h0R₀, add_zero q⟩) hr.1
    fun H₀ hH₀ l hlH₀ w₀ hw₀ q hq ↦
      (hfacet_bound H₀ hH₀ l hlH₀ w₀ hw₀).1 ▸ KQ₀.apply_le_supportFun l hq
  have hR₀_sub : R₀ ⊆ (1 - r) • P₀ := subset_smul_of_forall_isFacet_le hP₀_poly h0P₀
    (fun u hu ↦ hsum₀ ▸ ⟨0, h0Q₀, u, hu, zero_add u⟩) (sub_nonneg.mpr hr.2)
    fun H₀ hH₀ l hlH₀ w₀ hw₀ u hu ↦
      (hfacet_bound H₀ hH₀ l hlH₀ w₀ hw₀).2 ▸ KR₀.apply_le_supportFun l hu
  have hrP₀_sum : r • P₀ + (1 - r) • P₀ = Q₀ + R₀ := by
    rw [← Convex.add_smul hP₀_poly.convex hr.1 (sub_nonneg.mpr hr.2), add_sub_cancel, one_smul,
      hsum₀]
  obtain ⟨hQ₀_eq, hR₀_eq⟩ := eq_of_subset_of_add_eq_add
    hQ₀_poly.convex hQ₀_poly.isCompact ⟨0, h0Q₀⟩ hR₀_poly.convex hR₀_poly.isCompact ⟨0, h0R₀⟩
    (hP₀_poly.convex.smul r) (hP₀_poly.isCompact.smul r)
    (hP₀_poly.convex.smul (1 - r)) (hP₀_poly.isCompact.smul (1 - r))
    hQ₀_sub hR₀_sub hrP₀_sum.symm
  rcases hr.1.eq_or_lt with hr0 | hr_pos
  · right; rw [← isHomotheticSet_vadd_left (-(-t + (1 - r) • x₀)), ← isHomotheticSet_vadd_right
      (-x₀)]
    change IsHomotheticSet R₀ P₀
    rw [hR₀_eq, isHomotheticSet_smul_left_of_pos (by linarith : 0 < 1 - r)]
    exact isHomotheticSet_refl P₀
  · left; rw [← isHomotheticSet_vadd_left (-(t + r • x₀)), ← isHomotheticSet_vadd_right (-x₀)]
    change IsHomotheticSet Q₀ P₀
    rw [hQ₀_eq, isHomotheticSet_smul_left_of_pos hr_pos]; exact isHomotheticSet_refl P₀

/-- Specialization of McMullen's criterion to polytopes of affine dimension at least $1$, where
every polytope has at least one facet and therefore `FaceFamilyTouches` automatically witnesses
that $\mathcal{F}$ is nonempty. -/
theorem isMinkowskiIndecomposable_of_stronglyConnected_touching_facets_of_one_le_affineDim
    {P : Set E} (hP : IsPolytope P) (hdim : 1 ≤ affineDim P) {ℱ : Set (Set E)}
    (hℱconn : IsStronglyConnectedFaceFamily P ℱ)
    (hℱind : ∀ F ∈ ℱ, IsMinkowskiIndecomposable F)
    (hℱtouch : ∀ H : Set E, IsFacet P H → FaceFamilyTouches ℱ H) :
    IsMinkowskiIndecomposable P := by
  have hPne := nonempty_of_one_le_affineDim hdim
  obtain ⟨v, hv⟩ : (P.extremePoints ℝ).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h
    have hPempty : P = ∅ := by rw [hP.convexHull_extremePoints, h, convexHull_empty]
    exact not_nonempty_empty (hPempty ▸ hPne)
  have hneP : minimalFace P v ≠ P := fun heq ↦ by
    have h0 : affineDim P = 0 := by
      rw [← heq, (minimalFace_eq_singleton_iff hP hv.1).mpr hv, affineDim_singleton]
    omega
  obtain ⟨H, hH, -⟩ :=
    exists_isFacet_superset hP (isFace_minimalFace hP hv.1) (minimalFace_nonempty P v) hneP
  obtain ⟨F, hF, -⟩ := faceFamilyTouches_iff_exists.mp (hℱtouch H hH)
  exact isMinkowskiIndecomposable_of_stronglyConnected_touching_facets hP hPne ⟨F, hF⟩
    hℱconn hℱind hℱtouch
end FiniteDimCriterion
end McMullenCriterion

/-! ### 3. Strong ridge connectivity of facets and simplicial polytopes -/

section RidgeConnectivity

private lemma vectorSpan_image_linearMap {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (S : Set V) :
    vectorSpan ℝ (f '' S) = (vectorSpan ℝ S).map f := by
  rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]; congr 1; ext w
  simp only [mem_image, Set.mem_vsub]; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x -ᵥ y, ⟨x, hx, y, hy, rfl⟩, by simp [vsub_eq_sub]⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, by simp [vsub_eq_sub]⟩

private lemma affineDim_image_injective_linearMap {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {f : V →ₗ[ℝ] W} (hf : Function.Injective f) (S : Set V) :
    affineDim (f '' S) = affineDim S := by
  let g : ↥(vectorSpan ℝ S) →ₗ[ℝ] W := f.comp (vectorSpan ℝ S).subtype
  have hsp : vectorSpan ℝ (f '' S) = LinearMap.range g := by
    rw [vectorSpan_image_linearMap]; ext w; simp [g]
  rw [affineDim_def, affineDim_def, hsp,
    LinearMap.finrank_range_of_inj fun u v h ↦ Subtype.ext (hf h)]

private lemma isFace_of_isFace_subset {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {P A B : Set V} (hA : IsFace P A) (hAB : A ⊆ B) (hBP : B ⊆ P) :
    IsFace B A := fun hAne ↦ by
  obtain ⟨l, hlA⟩ := hA hAne; obtain ⟨x₀, hx₀A⟩ := hAne; refine ⟨l, Set.ext fun x ↦ ?_⟩
  simp only [mem_ofPred_eq]
  exact ⟨fun hxA ↦ ⟨hAB hxA, fun y hyB ↦ (hlA ▸ hxA).2 y (hBP hyB)⟩,
    fun ⟨hxB, hmax⟩ ↦ hlA.symm ▸ ⟨hBP hxB, fun y hyP ↦
      ((hlA ▸ hx₀A).2 y hyP).trans (hmax x₀ (hAB hx₀A))⟩⟩

private lemma affineDim_lt_of_isFace_ssubset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {F G : Set V} (hFconv : Convex ℝ F) (hFne : F.Nonempty)
    (hFG : IsFace G F) (hss : F ⊂ G) : affineDim F < affineDim G := by
  rw [affineDim_def, affineDim_def]
  exact TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior hFconv hFne hss.subset
    (disjoint_left.mpr fun p hpF hpG ↦
      hss.ne (hFG.eq_of_mem_intrinsicInterior (intrinsicInterior_subset hpF) hpG))

private lemma finrank_le_affineDim_of_interior_nonempty {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Set V}
    (hne : (interior S).Nonempty) : Module.finrank ℝ V ≤ affineDim S := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hle := affineDim_mono ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball)
  rwa [affineDim_closedBall_eq_finrank _ (half_pos hε)] at hle

private lemma exists_isEdge_gt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Q : Set V} (hQ : IsPolytope Q) {v : V}
    (hv : v ∈ Q.extremePoints ℝ) (c : StrongDual ℝ V) (hex : ∃ x ∈ Q, c v < c x) :
    ∃ (Ee : Set V) (w : V), IsEdge Q Ee ∧ v ∈ Ee ∧ w ∈ Q.extremePoints ℝ ∩ Ee ∧ c v < c w := by
  classical
  let S : Set (Set V) := {F : Set V | IsFace Q F ∧ v ∈ F ∧ ∃ x ∈ F, c v < c x}
  have hS_fin : S.Finite := hQ.finite_faces.subset fun _ h ↦ h.1
  obtain ⟨F, hFS, hFmin⟩ := hS_fin.toFinset.exists_min_image affineDim
    ⟨Q, hS_fin.mem_toFinset.mpr ⟨isFace_self Q, hv.1, hex⟩⟩
  obtain ⟨hF, hvF, x₁, hx₁F, hcx₁⟩ := hS_fin.mem_toFinset.mp hFS
  have hF_poly : IsPolytope F := hQ.of_isFace hF
  have hvF_ext : v ∈ F.extremePoints ℝ := hF.extremePoints_eq ▸ ⟨hv, hvF⟩
  have hdim1 : 1 ≤ affineDim F := by
    by_contra h0; have h0' : affineDim F = 0 := by omega
    exact hcx₁.ne (congrArg c ((affineDim_eq_zero_iff_subsingleton.mp h0') hvF hx₁F))
  have hdim_eq : affineDim F = 1 := by
    by_contra hne1
    let φ : vectorSpan ℝ F →ₗ[ℝ] ℝ := c.toLinearMap.comp (vectorSpan ℝ F).subtype
    obtain ⟨u₀, hu₀_ker, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := φ) (by
        rw [Module.finrank_self, ← affineDim_def]; omega))
    have hu₀V_ne : (u₀ : V) ≠ 0 := fun h ↦ hu₀_ne (Subtype.ext h)
    have hcu₀ : c (u₀ : V) = 0 := LinearMap.mem_ker.mp hu₀_ker
    have hu₀_dir : (u₀ : V) ∈ (affineSpan ℝ F).direction := by
      rw [direction_affineSpan]; exact u₀.2
    let ℬ : Set (Set V) := {H : Set V | IsFace F H ∧ v ∉ H}
    have hℬ_fin : ℬ.Finite := hF_poly.finite_faces.subset fun _ h ↦ h.1
    let Ubad : Set V := ⋃ H ∈ ℬ, H
    have hU_closed : IsClosed Ubad :=
      hℬ_fin.isClosed_biUnion fun H hH ↦ (hF_poly.of_isFace hH.1).isCompact.isClosed
    have hv_notU : v ∉ Ubad := by
      simp only [Ubad, mem_iUnion, exists_prop, not_exists, not_and]
      exact fun _ hH hvH ↦ hH.2 hvH
    obtain ⟨δ, hδ_pos, hballU⟩ := Metric.isOpen_iff.mp hU_closed.isOpen_compl v hv_notU
    let τ : ℝ := (δ / 2) / ‖(u₀ : V)‖
    have hτ_pos : 0 < τ := div_pos (half_pos hδ_pos) (norm_pos_iff.mpr hu₀V_ne)
    have hnot_both : ¬ (v + τ • (u₀ : V) ∈ F ∧ v - τ • (u₀ : V) ∈ F) := fun ⟨h1, h2⟩ ↦ by
      have hseg : v ∈ openSegment ℝ (v + τ • (u₀ : V)) (v - τ • (u₀ : V)) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [smul_add, smul_sub]; module⟩
      have heq := (mem_extremePoints_iff_left.mp hvF_ext).2 _ h1 _ h2 hseg
      exact smul_ne_zero hτ_pos.ne' hu₀V_ne (by simpa using congrArg (fun q ↦ q - v) heq)
    let w : V := if v + τ • (u₀ : V) ∈ F then -(u₀ : V) else (u₀ : V)
    have hw_norm : ‖w‖ = ‖(u₀ : V)‖ := by dsimp [w]; split_ifs <;> simp
    have hcw : c w = 0 := by dsimp [w]; split_ifs <;> simp [hcu₀]
    have hw_dir : w ∈ (affineSpan ℝ F).direction := by
      dsimp [w]; split_ifs
      · exact Submodule.neg_mem _ hu₀_dir
      · exact hu₀_dir
    have hvτw_notF : v + τ • w ∉ F := by
      dsimp [w]; split_ifs with h1
      · rw [smul_neg, ← sub_eq_add_neg]; exact fun h2 ↦ hnot_both ⟨h1, h2⟩
      · exact h1
    obtain ⟨r₀, hr₀_pos, hballF⟩ :=
      Metric.isOpen_iff.mp hF_poly.isCompact.isClosed.isOpen_compl (v + τ • w) hvτw_notF
    let D : ℝ := ‖x₁ - v‖ + 1; have hD_pos : 0 < D := by positivity
    let m : ℝ := min (δ / 4) (r₀ / 2)
    have hm_pos : 0 < m := lt_min (by positivity) (by positivity)
    let ε : ℝ := min (1 / 2) (m / D)
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hm_pos hD_pos)
    have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let y : V := (1 - ε) • v + ε • x₁
    have hyF : y ∈ F :=
      hF_poly.convex hvF hx₁F (sub_nonneg.mpr hε_lt1.le) hε_pos.le (sub_add_cancel 1 ε)
    have hcy : c v < c y := by simp only [y, map_add, map_smul, smul_eq_mul]; nlinarith
    have hyv_norm : ‖y - v‖ < m := by
      rw [show y - v = ε • (x₁ - v) by dsimp [y]; module, norm_smul,
        Real.norm_of_nonneg hε_pos.le]
      have hle := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (m / D)) (norm_nonneg (x₁ - v))
      have hlt : (m / D) * ‖x₁ - v‖ < (m / D) * D :=
        mul_lt_mul_of_pos_left (by dsimp [D]; linarith) (div_pos hm_pos hD_pos)
      exact hle.trans_lt (by rwa [div_mul_cancel₀ m hD_pos.ne'] at hlt)
    have hyτw_notF : y + τ • w ∉ F := hballF <| Metric.mem_ball.mpr <| by
      rw [dist_eq_norm, show (y + τ • w) - (v + τ • w) = y - v by abel]
      exact hyv_norm.trans ((min_le_right _ _).trans_lt (half_lt_self hr₀_pos))
    let g : ℝ → V := fun t ↦ y + t • w; have hg_cont : Continuous g := by fun_prop
    obtain ⟨t₀, ht₀S, ht₀max⟩ := (isCompact_Icc.inter_right
      (hF_poly.isCompact.isClosed.preimage hg_cont)).exists_isGreatest
      ⟨0, ⟨le_rfl, hτ_pos.le⟩, by simpa [g] using hyF⟩
    have ht₀_lt : t₀ < τ :=
      lt_of_le_of_ne ht₀S.1.2 fun h ↦ hyτw_notF (by simpa [g, h] using ht₀S.2)
    let z : V := g t₀; have hzF : z ∈ F := ht₀S.2
    have hz_not_int : z ∉ intrinsicInterior ℝ F := fun hz_int ↦ by
      have hev := (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hz_int
        hw_dir).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      obtain ⟨η, ⟨hη_pos, hη_lt⟩, hηF⟩ := (Filter.Eventually.and
        (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
          (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr ht₀_lt)))) hev).exists
      have hmem : t₀ + η ∈ Icc (0 : ℝ) τ ∩ g ⁻¹' F := ⟨⟨by linarith [ht₀S.1.1], by linarith⟩,
        by simpa [g, z, add_smul, add_assoc] using hηF⟩
      linarith [ht₀max hmem]
    let H : Set V := minimalFace F z
    have hHF : IsFace F H := isFace_minimalFace hF_poly hzF
    have hzH : z ∈ H := mem_minimalFace F z
    have hHneF : H ≠ F := fun heq ↦ hz_not_int
      ((eq_minimalFace_iff_mem_intrinsicInterior hF_poly (isFace_self F) hzF).mp heq.symm)
    have hvH : v ∈ H := by
      by_contra hvnotH
      have hdist : dist z v < δ := by
        rw [dist_eq_norm, show z - v = (y - v) + t₀ • w by dsimp [z, g]; abel]
        have ht₀w : ‖t₀ • w‖ ≤ δ / 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht₀S.1.1, hw_norm]
          exact (mul_le_mul_of_nonneg_right ht₀_lt.le (norm_nonneg _)).trans_eq
            (div_mul_cancel₀ (δ / 2) (norm_pos_iff.mpr hu₀V_ne).ne')
        have hyv_d : ‖y - v‖ < δ / 2 := hyv_norm.trans ((min_le_left _ _).trans_lt (by linarith))
        linarith [norm_add_le (y - v) (t₀ • w)]
      exact hballU (Metric.mem_ball.mpr hdist) (mem_biUnion (show H ∈ ℬ from ⟨hHF, hvnotH⟩) hzH)
    have hcz : c v < c z := by
      have hzy : c z = c y := by simp [z, g, map_add, map_smul, hcw]
      linarith
    have hlt_dim := affineDim_lt_of_isFace_ssubset (hF_poly.of_isFace hHF).convex ⟨v, hvH⟩ hHF
      (ssubset_of_subset_of_ne hHF.subset hHneF)
    exact (hlt_dim.trans_le
      (hFmin H (hS_fin.mem_toFinset.mpr ⟨hF.trans hQ hHF, hvH, z, hzH, hcz⟩))).false
  have hex_w : ∃ w ∈ Q.extremePoints ℝ ∩ F, c v < c w := by
    by_contra! hle
    have hsub : F ⊆ {u : V | c u ≤ c v} := by
      rw [hF.eq_convexHull_extremePoints hQ]
      refine convexHull_min (fun u hu ↦ hle u hu) fun a ha b hb α β hα hβ hαβ ↦ ?_
      simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at ha hb ⊢
      calc α * c a + β * c b ≤ α * c v + β * c v :=
            add_le_add (mul_le_mul_of_nonneg_left ha hα) (mul_le_mul_of_nonneg_left hb hβ)
        _ = c v := by rw [← add_mul, hαβ, one_mul]
    exact (hcx₁.trans_le (hsub hx₁F)).false
  obtain ⟨w, hw, hcw⟩ := hex_w
  exact ⟨F, w, isEdge_iff.mpr ⟨hF, ⟨v, hvF⟩, hdim_eq⟩, hvF, hw, hcw⟩

private lemma isStronglyConnectedFaceFamily_facets_euclidean {d : ℕ} (hd : 3 ≤ d)
    {P' : Set (EuclideanSpace ℝ (Fin d))} (hP' : IsPolytope P')
    (h0P' : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P') :
    IsStronglyConnectedFaceFamily P' {H' | IsFacet P' H'} := by
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h ↦ by
      have := congrArg (fun f : EuclideanSpace ℝ (Fin d) ↦ f ⟨0, by omega⟩) h; simp at this⟩
  obtain ⟨hQ, h0Q, hQQ⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP' h0P'
  let Q : Set (EuclideanSpace ℝ (Fin d)) := InnerProductSpace.oneSidedPolar P'
  have hdimQ : affineDim Q = d := le_antisymm
    ((affineDim_def Q).trans_le ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin))
    (by have h := finrank_le_affineDim_of_interior_nonempty ⟨0, h0Q⟩
        rwa [finrank_euclideanSpace_fin] at h)
  have hridge_dim {Ee : Set (EuclideanSpace ℝ (Fin d))} {v w : EuclideanSpace ℝ (Fin d)}
      (hEe : IsEdge Q Ee) (hvE : v ∈ Ee) (hwE : w ∈ Ee) :
      1 ≤ affineDim (dualFace P' {v} ∩ dualFace P' {w}) := by
    rw [isEdge_iff] at hEe
    obtain ⟨G₂, hEG₂, hG₂⟩ := exists_isKFace_succ_of_isKFace hQ hEe (by rw [hdimQ]; omega)
    have hG₂_neQ : G₂ ≠ Q := fun heq ↦ by have := hG₂.2.2; rw [heq, hdimQ] at this; omega
    obtain ⟨Gf, hGf, hG₂Gf⟩ := exists_isFacet_superset hQ hG₂.1 hG₂.2.1 hG₂_neQ
    obtain ⟨p₀, -, hp₀⟩ := exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hQ h0Q hGf
    change dualFace (InnerProductSpace.oneSidedPolar Q) Gf = {p₀} at hp₀; rw [hQQ] at hp₀
    have hG₂_ne : (dualFace P' G₂).Nonempty :=
      ⟨p₀, dualFace_antitone P' hG₂Gf (hp₀.symm ▸ mem_singleton p₀)⟩
    have hEG₂_ne : Ee ≠ G₂ := fun heq ↦ by
      have h1 := hEe.2.2; have h2 := hG₂.2.2; rw [heq] at h1; omega
    have hdual_ne : dualFace P' G₂ ≠ dualFace P' Ee := fun heq ↦ hEG₂_ne (by
      have h1 := dualFace_dualFace_of_zero_mem_interior hQ h0Q hG₂.1
      have h2 := dualFace_dualFace_of_zero_mem_interior hQ h0Q hEe.1
      change dualFace Q (dualFace (InnerProductSpace.oneSidedPolar Q) G₂) = G₂ at h1
      change dualFace Q (dualFace (InnerProductSpace.oneSidedPolar Q) Ee) = Ee at h2
      rw [hQQ, heq] at h1; rw [hQQ] at h2; exact h2.symm.trans h1)
    have hFE : IsFace P' (dualFace P' Ee) := hQQ ▸ isFace_dualFace_of_isPolytope hQ hEe.1
    have hFG₂ : IsFace P' (dualFace P' G₂) := hQQ ▸ isFace_dualFace_of_isPolytope hQ hG₂.1
    have hsub : dualFace P' G₂ ⊆ dualFace P' Ee := dualFace_antitone P' hEG₂
    have hpos : 0 < affineDim (dualFace P' Ee) := (Nat.zero_le _).trans_lt
      (affineDim_lt_of_isFace_ssubset (hP'.of_isFace hFG₂).convex hG₂_ne
        (isFace_of_isFace_subset hFG₂ hsub hFE.subset) (ssubset_of_subset_of_ne hsub hdual_ne))
    exact Nat.succ_le_of_lt (hpos.trans_le (affineDim_mono (subset_inter
      (dualFace_antitone P' (singleton_subset_iff.mpr hvE))
      (dualFace_antitone P' (singleton_subset_iff.mpr hwE)))))
  have hfacet_dual {H' : Set (EuclideanSpace ℝ (Fin d))} (hH' : IsFacet P' H') :
      ∃ v ∈ Q.extremePoints ℝ, H' = dualFace P' {v} := by
    obtain ⟨v, hv, hv_eq⟩ :=
      exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP' h0P' hH'
    have h := dualFace_dualFace_of_zero_mem_interior hP' h0P' hH'.isFace
    change dualFace P' (dualFace Q H') = H' at h; rw [hv_eq] at h; exact ⟨v, hv, h.symm⟩
  refine ⟨fun H' hH' ↦ ⟨hH'.isFace, hH'.nonempty⟩, fun H₁' hH₁' H₂' hH₂' ↦ ?_⟩
  obtain ⟨v₁, hv₁, hH₁'_eq⟩ := hfacet_dual hH₁'; obtain ⟨v₂, hv₂, hH₂'_eq⟩ := hfacet_dual hH₂'
  have hv₂_face : IsFace Q {v₂} :=
    (minimalFace_eq_singleton_iff hQ hv₂.1).mpr hv₂ ▸ isFace_minimalFace hQ hv₂.1
  obtain ⟨c, hc_v₂⟩ := hv₂_face ⟨v₂, mem_singleton v₂⟩
  have hcv₂_max {y : EuclideanSpace ℝ (Fin d)} (hyQ : y ∈ Q) (hne : y ≠ v₂) : c y < c v₂ :=
    lt_of_le_of_ne ((hc_v₂ ▸ mem_singleton v₂).2 y hyQ) fun heq ↦ hne <|
      mem_singleton_iff.mp (hc_v₂.symm ▸ ⟨hyQ, fun z hz ↦ heq.symm ▸
        (hc_v₂ ▸ mem_singleton v₂).2 z hz⟩)
  let Vfin : Finset (EuclideanSpace ℝ (Fin d)) := hQ.extremePoints_finite.toFinset
  have hwalk : ∀ n : ℕ, ∀ v ∈ Q.extremePoints ℝ,
      (Vfin.filter fun u ↦ c v < c u).card = n →
      ∃ L : List (Set (EuclideanSpace ℝ (Fin d))), L ≠ [] ∧ (∀ G' ∈ L, IsFacet P' G') ∧
        IsStrongFaceChain L ∧ L.head? = some (dualFace P' {v}) ∧
        L.getLast? = some (dualFace P' {v₂}) := by
    intro n; refine Nat.strongRecOn n fun k ih v hv hk ↦ ?_
    have hv_facet : IsFacet P' (dualFace P' {v}) :=
      hQQ ▸ isFacet_dualFace_singleton_of_mem_extremePoints hQ h0Q hv
    by_cases hvv₂ : v = v₂
    · subst hvv₂; exact ⟨[dualFace P' {v}], List.cons_ne_nil _ _,
        fun G' hG' ↦ (List.mem_singleton.mp hG') ▸ hv_facet,
        IsStrongFaceChain.singleton _, rfl, rfl⟩
    · obtain ⟨Ee, w, hEe, hvE, ⟨hw_ext, hwE⟩, hcvw⟩ :=
        exists_isEdge_gt hQ hv c ⟨v₂, hv₂.1, hcv₂_max hv.1 hvv₂⟩
      have hcard_lt : (Vfin.filter fun u ↦ c w < c u).card < k := by
        rw [← hk]; refine Finset.card_lt_card ⟨fun u hu ↦ ?_, fun hsub ↦ ?_⟩
        · rw [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hcvw.trans hu.2⟩
        · exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
            ⟨hQ.extremePoints_finite.mem_toFinset.mpr hw_ext, hcvw⟩))).2.false
      obtain ⟨Lw, hLw_ne, hLw_f, hLw_ch, hLw_h, hLw_l⟩ := ih _ hcard_lt w hw_ext rfl
      rcases Lw with _ | ⟨A, Lw'⟩
      · exact absurd rfl hLw_ne
      · simp only [List.head?_cons, Option.some.injEq] at hLw_h; subst hLw_h
        refine ⟨dualFace P' {v} :: dualFace P' {w} :: Lw', List.cons_ne_nil _ _,
          fun G' hG' ↦ (List.mem_cons.mp hG').elim (fun h ↦ h ▸ hv_facet) (hLw_f G'),
          isStrongFaceChain_cons_cons.mpr ⟨hridge_dim hEe hvE hwE, hLw_ch⟩,
          rfl, by simpa using hLw_l⟩
  obtain ⟨L, hLne, hLf, hLch, hLh, hLl⟩ := hwalk _ v₁ hv₁ rfl
  exact ⟨L, hLne, hLf, hLch, hH₁'_eq ▸ hLh, hH₂'_eq ▸ hLl⟩

section AmbientRidge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In any finite-dimensional real normed space, the family of all facets of a convex polytope $P$
of affine dimension at least $3$ is strongly connected along ridges ($\dim_{\mathrm{aff}} \ge 1$).
-/
theorem isStronglyConnectedFaceFamily_facets_of_three_le_affineDim {P : Set E}
    (hP : IsPolytope P) (hd : 3 ≤ affineDim P) :
    IsStronglyConnectedFaceFamily P {H | IsFacet P H} := by
  obtain ⟨c, hc_int⟩ :=
    (nonempty_of_one_le_affineDim (by omega : 1 ≤ affineDim P)).intrinsicInterior hP.convex
  have hcP : c ∈ P := intrinsicInterior_subset hc_int
  let W : Submodule ℝ E := (affineSpan ℝ P).direction; let d : ℕ := affineDim P
  let φ : W ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := LinearEquiv.ofFinrankEq W _
    (by rw [finrank_euclideanSpace_fin, ← affineDim_eq_finrank_direction_affineSpan])
  obtain ⟨q, hWq⟩ := W.exists_isCompl; let π : E →ₗ[ℝ] W := W.projectionOnto q hWq
  let SW : Set W := {v : W | c + (v : E) ∈ P}
  have hSW_eq : SW = π '' ((-c) +ᵥ P) := by
    ext v; simp only [SW, mem_ofPred_eq, mem_image, mem_vadd_set, vadd_eq_add]
    refine ⟨fun hv ↦ ⟨(v : E), ⟨c + (v : E), hv, by abel⟩,
      Submodule.projectionOnto_apply_left hWq v⟩, fun ⟨_, ⟨p, hp, rfl⟩, hπ⟩ ↦ ?_⟩
    have hpW : -c + p ∈ W := by
      rw [show -c + p = p -ᵥ c by rw [vsub_eq_sub]; abel]
      exact AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ P hp) (subset_affineSpan ℝ P hcP)
    have hv_eq : v = ⟨-c + p, hpW⟩ := hπ ▸ Submodule.projectionOnto_apply_left hWq ⟨-c + p, hpW⟩
    simpa [hv_eq] using hp
  let P' : Set (EuclideanSpace ℝ (Fin d)) := φ.toLinearMap '' SW
  have hP'_poly : IsPolytope P' := by
    rw [show P' = φ.toLinearMap '' (π '' ((-c) +ᵥ P)) by rw [← hSW_eq]]
    exact ((isPolytope_vadd (-c) hP).image_linearMap π).image_linearMap φ.toLinearMap
  have hP'_pre : P' = φ.symm ⁻¹' SW := by
    ext y; simp only [P', mem_image, LinearEquiv.coe_toLinearMap, mem_preimage]
    exact ⟨fun ⟨v, hv, hy⟩ ↦ hy ▸ (φ.symm_apply_apply v).symm ▸ hv,
      fun hy ↦ ⟨φ.symm y, hy, φ.apply_symm_apply y⟩⟩
  have h0P' : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P' := by
    rw [mem_interior_iff_mem_nhds, hP'_pre]
    have hc0 : ContinuousAt φ.symm (0 : EuclideanSpace ℝ (Fin d)) :=
      (LinearMap.continuous_of_finiteDimensional φ.symm.toLinearMap).continuousAt
    exact hc0.preimage_mem_nhds (by
      simpa [SW] using TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hc_int)
  let L_emb : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E := W.subtype.comp φ.symm.toLinearMap
  have hL_inj : Function.Injective L_emb := W.subtype_injective.comp φ.symm.injective
  let ψ : EuclideanSpace ℝ (Fin d) → E := fun y ↦ c + L_emb y
  have hψ_inj : Function.Injective ψ := fun y₁ y₂ h ↦ hL_inj (add_left_cancel h)
  have hψP' : ψ '' P' = P := by
    ext p; simp only [ψ, L_emb, hP'_pre, mem_image, mem_preimage, SW, mem_ofPred_eq,
      LinearMap.coe_comp, Submodule.coe_subtype, LinearEquiv.coe_coe, Function.comp_apply]
    refine ⟨fun ⟨y, hy, hp⟩ ↦ hp ▸ hy, fun hp ↦ ?_⟩
    have hpW : p - c ∈ W :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hp) (subset_affineSpan ℝ P hcP)
    exact ⟨φ ⟨p - c, hpW⟩, by simpa [φ.symm_apply_apply] using hp, by simp [φ.symm_apply_apply]⟩
  have hdim_ψ (A' : Set (EuclideanSpace ℝ (Fin d))) : affineDim (ψ '' A') = affineDim A' := by
    have hvadd : (-c) +ᵥ (ψ '' A') = L_emb '' A' := by
      ext z; simp only [ψ, mem_vadd_set, mem_image, vadd_eq_add]
      exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hz⟩ ↦ ⟨y, hy, by rw [← hz]; abel⟩,
        fun ⟨y, hy, hz⟩ ↦ ⟨c + L_emb y, ⟨y, hy, rfl⟩, by rw [← hz]; abel⟩⟩
    rw [affineDim_def, ← vectorSpan_vadd ℝ (ψ '' A') (-c), hvadd, ← affineDim_def,
      affineDim_image_injective_linearMap hL_inj]
  have hface_iff {A' : Set (EuclideanSpace ℝ (Fin d))} (hA'P' : A' ⊆ P') :
      IsFace P (ψ '' A') ↔ IsFace P' A' := by
    constructor
    · intro hFA hA'ne; obtain ⟨y₀, hy₀⟩ := hA'ne; obtain ⟨l, hl⟩ := hFA ⟨ψ y₀, y₀, hy₀, rfl⟩
      let l' : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
        l.comp (LinearMap.toContinuousLinearMap L_emb)
      have hl_apply (z : EuclideanSpace ℝ (Fin d)) : l (ψ z) = l c + l' z := by
        simp [ψ, l', map_add]
      refine ⟨l', Set.ext fun y ↦ ?_⟩; simp only [mem_ofPred_eq]
      refine ⟨fun hyA' ↦ ⟨hA'P' hyA', fun z hzP' ↦ ?_⟩, fun ⟨hyP', hmax⟩ ↦ ?_⟩
      · have hyψ : ψ y ∈ ψ '' A' := ⟨y, hyA', rfl⟩; rw [hl] at hyψ
        have h := hyψ.2 (ψ z) (hψP' ▸ ⟨z, hzP', rfl⟩); rw [hl_apply, hl_apply] at h; linarith
      · obtain ⟨y', hy'A', heq⟩ : ψ y ∈ ψ '' A' := hl.symm ▸ ⟨hψP' ▸ ⟨y, hyP', rfl⟩, fun p hp ↦ by
          obtain ⟨z, hzP', rfl⟩ := hψP' ▸ hp; rw [hl_apply, hl_apply]; linarith [hmax z hzP']⟩
        exact hψ_inj heq ▸ hy'A'
    · intro hFA' hψne; obtain ⟨_, y₀, hy₀, rfl⟩ := hψne; obtain ⟨l', hl'⟩ := hFA' ⟨y₀, hy₀⟩
      let l : StrongDual ℝ E := l'.comp (LinearMap.toContinuousLinearMap (φ.toLinearMap.comp π))
      have hl_apply (z : EuclideanSpace ℝ (Fin d)) : l (ψ z) = l c + l' z := by
        have hπL : (φ.toLinearMap.comp π) (L_emb z) = z := by
          change φ (π (φ.symm z : E)) = z
          rw [Submodule.projectionOnto_apply_left hWq, φ.apply_symm_apply]
        change l' ((φ.toLinearMap.comp π) (c + L_emb z)) = l' ((φ.toLinearMap.comp π) c) + l' z
        rw [map_add, hπL, map_add]
      refine ⟨l, Set.ext fun p ↦ ?_⟩; simp only [mem_ofPred_eq]; constructor
      · rintro ⟨y, hyA', rfl⟩; refine ⟨hψP' ▸ ⟨y, hA'P' hyA', rfl⟩, fun q hqP ↦ ?_⟩
        obtain ⟨z, hzP', rfl⟩ := hψP' ▸ hqP
        have h := (hl' ▸ hyA').2 z hzP'; rw [hl_apply, hl_apply]; linarith
      · rintro ⟨hpP, hmax⟩; obtain ⟨y, hyP', rfl⟩ := hψP' ▸ hpP
        refine ⟨y, hl'.symm ▸ ⟨hyP', fun z hzP' ↦ ?_⟩, rfl⟩
        have h := hmax (ψ z) (hψP' ▸ ⟨z, hzP', rfl⟩); rw [hl_apply, hl_apply] at h; linarith
  have hfacet_iff {A' : Set (EuclideanSpace ℝ (Fin d))} (hA'P' : A' ⊆ P') :
      IsFacet P (ψ '' A') ↔ IsFacet P' A' := by
    rw [isFacet_iff, isFacet_iff, hface_iff hA'P', hdim_ψ A', ← hψP', hdim_ψ P']
    exact and_congr_right fun _ ↦ ⟨fun ⟨hne, hneP, hd'⟩ ↦
      ⟨by obtain ⟨_, y, hy, -⟩ := hne; exact ⟨y, hy⟩, fun h ↦ hneP (congrArg (ψ '' ·) h), hd'⟩,
      fun ⟨hne, hneP', hd'⟩ ↦ ⟨hne.image ψ, fun h ↦ hneP' (hψ_inj.image_injective h), hd'⟩⟩
  have hpre {H : Set E} (hHP : H ⊆ P) : ψ '' (ψ ⁻¹' H) = H ∧ ψ ⁻¹' H ⊆ P' :=
    ⟨Subset.antisymm (image_preimage_subset ψ H) fun p hp ↦ by
      obtain ⟨y, _, rfl⟩ : p ∈ ψ '' P' := hψP' ▸ hHP hp; exact ⟨y, hp, rfl⟩,
    fun y hy ↦ by obtain ⟨z, hz, heq⟩ : ψ y ∈ ψ '' P' := hψP' ▸ hHP hy; exact hψ_inj heq ▸ hz⟩
  have hconn' := isStronglyConnectedFaceFamily_facets_euclidean hd hP'_poly h0P'
  refine ⟨fun H hH ↦ ⟨hH.isFace, hH.nonempty⟩, fun H₁ hH₁ H₂ hH₂ ↦ ?_⟩
  obtain ⟨hH₁'_img, hH₁'_sub⟩ := hpre hH₁.isFace.subset
  obtain ⟨hH₂'_img, hH₂'_sub⟩ := hpre hH₂.isFace.subset
  obtain ⟨L', hL'ne, hL'f, hL'ch, hL'h, hL'l⟩ := hconn'.2 (ψ ⁻¹' H₁)
    ((hfacet_iff hH₁'_sub).mp (hH₁'_img.symm ▸ hH₁)) (ψ ⁻¹' H₂)
    ((hfacet_iff hH₂'_sub).mp (hH₂'_img.symm ▸ hH₂))
  refine ⟨L'.map (fun G' ↦ ψ '' G'), List.map_eq_nil_iff.not.mpr hL'ne, ?_, ?_, ?_, ?_⟩
  · intro G hG; obtain ⟨G', hG'L, rfl⟩ := List.mem_map.mp hG
    exact (hfacet_iff (hL'f G' hG'L).isFace.subset).mpr (hL'f G' hG'L)
  · rw [isStrongFaceChain_iff, List.isChain_map]
    exact hL'ch.imp fun A' B' h ↦ by rwa [← image_inter hψ_inj, hdim_ψ]
  · rw [List.head?_map, hL'h]; exact congrArg Option.some hH₁'_img
  · rw [List.getLast?_map, hL'l]; exact congrArg Option.some hH₂'_img

/-- Every convex polytope $P$ of affine dimension at least $3$ whose facets are all Minkowski
indecomposable is itself Minkowski indecomposable. -/
theorem isMinkowskiIndecomposable_of_forall_isFacet_isMinkowskiIndecomposable {P : Set E}
    (hP : IsPolytope P) (hd : 3 ≤ affineDim P)
    (hfacets : ∀ H : Set E, IsFacet P H → IsMinkowskiIndecomposable H) :
    IsMinkowskiIndecomposable P :=
  isMinkowskiIndecomposable_of_stronglyConnected_touching_facets_of_one_le_affineDim hP
    (by omega) (isStronglyConnectedFaceFamily_facets_of_three_le_affineDim hP hd) hfacets
    fun H hH ↦ faceFamilyTouches_iff_exists.mpr ⟨H, hH, by rw [inter_self]; exact hH.nonempty⟩

/-- Every simplicial polytope of affine dimension at least $3$ is Minkowski indecomposable. -/
theorem IsSimplicialPolytope.isMinkowskiIndecomposable_of_three_le_affineDim {P : Set E}
    (hP : IsSimplicialPolytope P) (hd : 3 ≤ affineDim P) :
    IsMinkowskiIndecomposable P :=
  isMinkowskiIndecomposable_of_forall_isFacet_isMinkowskiIndecomposable hP.isPolytope hd
    fun H hH ↦ by
      obtain ⟨s, hs⟩ := (isSimplicialPolytope_iff.mp hP).2 H hH
      exact hs ▸ isMinkowskiIndecomposable_closedSimplex s
end AmbientRidge
end RidgeConnectivity

/-! ### 4. Polytope free sums and Minkowski indecomposability -/

section PolytopeFreeSum
section ModuleFreeSum
variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]

/-- The **polytope free sum** (direct convex sum) $P_1 \oplus P_2 \subseteq E_1 \times E_2$,
defined as $\mathrm{conv}((P_1 \times \{0\}) \cup (\{0\} \times P_2))$. -/
def polytopeFreeSum (P₁ : Set E₁) (P₂ : Set E₂) : Set (E₁ × E₂) :=
  convexHull ℝ ((fun x ↦ (x, (0 : E₂))) '' P₁ ∪ (fun y ↦ ((0 : E₁), y)) '' P₂)

theorem polytopeFreeSum_def (P₁ : Set E₁) (P₂ : Set E₂) :
    polytopeFreeSum P₁ P₂ =
      convexHull ℝ ((fun x ↦ (x, (0 : E₂))) '' P₁ ∪ (fun y ↦ ((0 : E₁), y)) '' P₂) := by rfl

private def joinToFreeSumLinearMap : (E₁ × E₂ × ℝ) →ₗ[ℝ] (E₁ × E₂) :=
  (LinearMap.fst ℝ E₁ (E₂ × ℝ)).prod
    ((LinearMap.fst ℝ E₂ ℝ).comp (LinearMap.snd ℝ E₁ (E₂ × ℝ)))

private lemma polytopeFreeSum_eq_image_polytopeJoin (P₁ : Set E₁) (P₂ : Set E₂) :
    polytopeFreeSum P₁ P₂ = joinToFreeSumLinearMap '' polytopeJoin P₁ P₂ := by
  rw [polytopeFreeSum_def, polytopeJoin_def, LinearMap.image_convexHull, image_union,
    ← image_comp, ← image_comp]; rfl

theorem IsPolytope.polytopeFreeSum {P₁ : Set E₁} {P₂ : Set E₂} (h₁ : IsPolytope P₁)
    (h₂ : IsPolytope P₂) : IsPolytope (Convex.polytopeFreeSum P₁ P₂) := by
  rw [polytopeFreeSum_eq_image_polytopeJoin]
  exact (h₁.polytopeJoin h₂).image_linearMap joinToFreeSumLinearMap

theorem mem_polytopeFreeSum_iff_of_convex {P₁ : Set E₁} {P₂ : Set E₂}
    (h₁ : Convex ℝ P₁) (h₁ne : P₁.Nonempty) (h₂ : Convex ℝ P₂) (h₂ne : P₂.Nonempty)
    {z : E₁ × E₂} : z ∈ polytopeFreeSum P₁ P₂ ↔
      ∃ s ∈ Icc (0 : ℝ) 1, z.1 ∈ (1 - s) • P₁ ∧ z.2 ∈ s • P₂ := by
  rw [polytopeFreeSum_eq_image_polytopeJoin, mem_image]; constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨s, hs, -, hp1, hp2⟩ := (mem_polytopeJoin_iff_of_convex h₁ h₁ne h₂ h₂ne).mp hp
    exact ⟨s, hs, hp1, hp2⟩
  · rintro ⟨s, hs, hz1, hz2⟩
    exact ⟨(z.1, z.2, s), (mem_polytopeJoin_iff_of_convex h₁ h₁ne h₂ h₂ne).mpr
      ⟨s, hs, rfl, hz1, hz2⟩, rfl⟩

theorem affineDim_polytopeFreeSum [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {P₁ : Set E₁} {P₂ : Set E₂} (h0₁ : (0 : E₁) ∈ P₁) (h0₂ : (0 : E₂) ∈ P₂) :
    affineDim (polytopeFreeSum P₁ P₂) = affineDim P₁ + affineDim P₂ := by
  let U : Set (E₁ × E₂) := (fun x ↦ (x, (0 : E₂))) '' P₁ ∪ (fun y ↦ ((0 : E₁), y)) '' P₂
  have hspan_eq : vectorSpan ℝ (polytopeFreeSum P₁ P₂) =
      (vectorSpan ℝ P₁).prod (vectorSpan ℝ P₂) := by
    rw [polytopeFreeSum_def, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
      have h1 {z : E₁ × E₂} (hz : z ∈ U) : z.1 ∈ P₁ ∧ z.2 ∈ P₂ :=
        hz.elim (fun ⟨x, hx, heq⟩ ↦ heq ▸ ⟨hx, h0₂⟩) (fun ⟨y, hy, heq⟩ ↦ heq ▸ ⟨h0₁, hy⟩)
      exact ⟨vsub_mem_vectorSpan ℝ (h1 ha).1 (h1 hb).1, vsub_mem_vectorSpan ℝ (h1 ha).2 (h1 hb).2⟩
    · rintro ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩
      have hinl : (vectorSpan ℝ P₁).map (LinearMap.inl ℝ E₁ E₂) ≤ vectorSpan ℝ U := by
        rw [← vectorSpan_image_linearMap]
        exact vectorSpan_mono ℝ (fun _ ⟨x, hx, heq⟩ ↦ heq ▸ Or.inl ⟨x, hx, rfl⟩)
      have hinr : (vectorSpan ℝ P₂).map (LinearMap.inr ℝ E₁ E₂) ≤ vectorSpan ℝ U := by
        rw [← vectorSpan_image_linearMap]
        exact vectorSpan_mono ℝ (fun _ ⟨y, hy, heq⟩ ↦ heq ▸ Or.inr ⟨y, hy, rfl⟩)
      simpa using Submodule.add_mem (vectorSpan ℝ U) (hinl ⟨v₁, hv₁, rfl⟩) (hinr ⟨v₂, hv₂, rfl⟩)
  let e : ↥((vectorSpan ℝ P₁).prod (vectorSpan ℝ P₂)) ≃ₗ[ℝ]
      ↥(vectorSpan ℝ P₁) × ↥(vectorSpan ℝ P₂) :=
    { toFun := fun z ↦ (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      invFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [affineDim_def, affineDim_def, affineDim_def, hspan_eq, e.finrank_eq, Module.finrank_prod]
end ModuleFreeSum

section NormedFreeSum
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]

private lemma dual_zero_of_le_zero_of_mem_intrinsicInterior {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {P : Set V} (h0 : (0 : V) ∈ intrinsicInterior ℝ P)
    (f : StrongDual ℝ V) (hle : ∀ x ∈ P, f x ≤ 0) {x : V} (hx : x ∈ P) : f x = 0 := by
  have hg : ∀ x' ∈ P, 0 ≤ (-f.toLinearMap).toAffineMap x' := fun x' hx' ↦ by
    have := hle x' hx'; change 0 ≤ -f x'; linarith
  have h := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg h0 (by simp) hx
  change -f x = 0 at h; linarith

private lemma proper_supportFace_affineDim_lt {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (C : ConvexBody V) (h0C : (0 : V) ∈ (C : Set V))
    (f : StrongDual ℝ V) {M : ℝ} (hM : 0 < M) (hf : C.supportFun f = M) {g : V →ₗ[ℝ] W}
    (hg : Function.Injective g) {H : Set W} (hsub : H ⊆ g '' C.supportFace f) :
    affineDim H < affineDim (C : Set V) := by
  have hne : C.supportFace f ≠ (C : Set V) := fun heq ↦ by
    have h := (ConvexBody.mem_supportFace.mp (heq ▸ h0C)).2; rw [map_zero, hf] at h; linarith
  exact ((affineDim_mono hsub).trans_eq (affineDim_image_injective_linearMap hg _)).trans_lt
    (affineDim_lt_of_isFace_ssubset (C.convex_supportFace f) (C.nonempty_supportFace f)
      (C.isExposed_supportFace f)
      (ssubset_of_subset_of_ne (C.isExposed_supportFace f).subset hne))

/-- Every facet of the free sum $P_1 \oplus P_2$ of two polytopes of affine dimension at least $1$
containing $0$ in their intrinsic interiors is Minkowski indecomposable. -/
theorem isMinkowskiIndecomposable_of_isFacet_polytopeFreeSum
    {P₁ : Set E₁} {P₂ : Set E₂} (h₁ : IsPolytope P₁) (h₂ : IsPolytope P₂)
    (h0₁ : (0 : E₁) ∈ intrinsicInterior ℝ P₁) (h0₂ : (0 : E₂) ∈ intrinsicInterior ℝ P₂)
    (hd₁ : 1 ≤ affineDim P₁) (hd₂ : 1 ≤ affineDim P₂)
    {H : Set (E₁ × E₂)} (hH : IsFacet (polytopeFreeSum P₁ P₂) H) :
    IsMinkowskiIndecomposable H := by
  let K : Set (E₁ × E₂) := polytopeFreeSum P₁ P₂
  have hp₀₁ : (0 : E₁) ∈ P₁ := intrinsicInterior_subset h0₁
  have hp₀₂ : (0 : E₂) ∈ P₂ := intrinsicInterior_subset h0₂
  have hmemK {z : E₁ × E₂} :
      z ∈ K ↔ ∃ s ∈ Icc (0 : ℝ) 1, z.1 ∈ (1 - s) • P₁ ∧ z.2 ∈ s • P₂ :=
    mem_polytopeFreeSum_iff_of_convex h₁.convex ⟨0, hp₀₁⟩ h₂.convex ⟨0, hp₀₂⟩
  have h0K : (0 : E₁ × E₂) ∈ K :=
    hmemK.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨0, hp₀₁, smul_zero _⟩, ⟨0, hp₀₂, smul_zero _⟩⟩
  obtain ⟨l, hlH⟩ := hH.isFace hH.nonempty; obtain ⟨z₀, hz₀⟩ := hH.nonempty
  let M : ℝ := l z₀
  let l₁ : StrongDual ℝ E₁ := l.comp (ContinuousLinearMap.inl ℝ E₁ E₂)
  let l₂ : StrongDual ℝ E₂ := l.comp (ContinuousLinearMap.inr ℝ E₁ E₂)
  have hl_split (z : E₁ × E₂) : l z = l₁ z.1 + l₂ z.2 := by
    conv_lhs => rw [show z = (z.1, 0) + (0, z.2) by ext <;> simp]
    rw [map_add]; rfl
  have hinlK {x : E₁} (hx : x ∈ P₁) : (x, (0 : E₂)) ∈ K :=
    hmemK.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨x, hx, by simp⟩, ⟨0, hp₀₂, smul_zero _⟩⟩
  have hinrK {y : E₂} (hy : y ∈ P₂) : ((0 : E₁), y) ∈ K :=
    hmemK.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, ⟨0, hp₀₁, by simp⟩, ⟨y, hy, one_smul _ _⟩⟩
  have hl₁_le (x : E₁) (hx : x ∈ P₁) : l₁ x ≤ M := by
    have h := (hlH ▸ hz₀).2 (x, 0) (hinlK hx)
    change l (x, 0) ≤ M at h; rwa [hl_split, map_zero, add_zero] at h
  have hl₂_le (y : E₂) (hy : y ∈ P₂) : l₂ y ≤ M := by
    have h := (hlH ▸ hz₀).2 (0, y) (hinrK hy)
    change l (0, y) ≤ M at h; rwa [hl_split, map_zero, zero_add] at h
  have hM_pos : 0 < M := by
    have h0M : 0 ≤ M := by have h := (hlH ▸ hz₀).2 0 h0K; rwa [map_zero] at h
    refine lt_of_le_of_ne h0M fun hM0 ↦ hH.ne (Subset.antisymm hH.isFace.subset fun z hzK ↦ ?_)
    have hlz0 (w : E₁ × E₂) (hw : w ∈ K) : l w = 0 := by
      obtain ⟨s, -, ⟨x, hx, hx_eq⟩, ⟨y, hy, hy_eq⟩⟩ := hmemK.mp hw
      rw [hl_split, ← hx_eq, ← hy_eq, map_smul, map_smul,
        dual_zero_of_le_zero_of_mem_intrinsicInterior h0₁ l₁ (fun u hu ↦ hM0 ▸ hl₁_le u hu) hx,
        dual_zero_of_le_zero_of_mem_intrinsicInterior h0₂ l₂ (fun v hv ↦ hM0 ▸ hl₂_le v hv) hy,
        smul_zero, smul_zero, add_zero]
    exact hlH.symm ▸ ⟨hzK, fun w hw ↦ by rw [hlz0 w hw, hlz0 z hzK]⟩
  let C₁ : ConvexBody E₁ := ⟨P₁, h₁.convex, h₁.isCompact, ⟨0, hp₀₁⟩⟩
  let C₂ : ConvexBody E₂ := ⟨P₂, h₂.convex, h₂.isCompact, ⟨0, hp₀₂⟩⟩
  let F₁ : Set E₁ := C₁.supportFace l₁; let F₂ : Set E₂ := C₂.supportFace l₂
  have hM₁_le : C₁.supportFun l₁ ≤ M := C₁.supportFun_le_iff.mpr hl₁_le
  have hM₂_le : C₂.supportFun l₂ ≤ M := C₂.supportFun_le_iff.mpr hl₂_le
  have hdimH : affineDim H + 1 = affineDim P₁ + affineDim P₂ :=
    hH.2.2.2.trans (affineDim_polytopeFreeSum hp₀₁ hp₀₂)
  have hM₁_eq : C₁.supportFun l₁ = M := le_antisymm hM₁_le (le_of_not_gt fun hlt ↦ by
    have hM₂_eq : C₂.supportFun l₂ = M := le_antisymm hM₂_le (by
      obtain ⟨s, hs, ⟨x, hx, hx_eq⟩, ⟨y, hy, hy_eq⟩⟩ := hmemK.mp (hlH ▸ hz₀).1
      have h0 : M = (1 - s) * l₁ x + s * l₂ y := by
        change l z₀ = _
        rw [hl_split, ← hx_eq, ← hy_eq, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left ((C₁.apply_le_supportFun l₁ hx).trans hlt.le)
        (sub_nonneg.mpr hs.2)
      have h2 := mul_le_mul_of_nonneg_left (C₂.apply_le_supportFun l₂ hy) hs.1
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · linarith [C₁.apply_le_supportFun l₁ hx]
      · exact le_of_not_gt fun hlt₂ ↦ by nlinarith [mul_lt_mul_of_pos_left hlt₂ hs_pos])
    have hH_sub : H ⊆ (LinearMap.inr ℝ E₁ E₂) '' F₂ := fun z hz ↦ by
      have hz' := hz; rw [hlH] at hz'
      have hzl' : l z = M := le_antisymm ((hlH ▸ hz₀).2 z hz'.1) (hz'.2 z₀ (hlH ▸ hz₀).1)
      obtain ⟨s, hs, ⟨x, hx, hx_eq⟩, ⟨y, hy, hy_eq⟩⟩ := hmemK.mp hz'.1
      have hcomb : M = (1 - s) * l₁ x + s * l₂ y := by
        rw [← hzl', hl_split, ← hx_eq, ← hy_eq, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hx_b := C₁.apply_le_supportFun l₁ hx; have hy_b := C₂.apply_le_supportFun l₂ hy
      have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      have hs1 : s = 1 := by nlinarith [hs.1]
      have hly : l₂ y = C₂.supportFun l₂ := by nlinarith
      subst hs1; simp only [sub_self, zero_smul, one_smul] at hx_eq hy_eq
      exact ⟨y, ConvexBody.mem_supportFace.mpr ⟨hy, hly⟩, Prod.ext hx_eq hy_eq⟩
    have hlt_dim : affineDim H < affineDim P₂ := proper_supportFace_affineDim_lt C₂ hp₀₂ l₂
      hM_pos hM₂_eq (fun _ _ h ↦ (Prod.mk.inj h).2) hH_sub
    omega)
  have hM₂_eq : C₂.supportFun l₂ = M := le_antisymm hM₂_le (le_of_not_gt fun hlt ↦ by
    have hH_sub : H ⊆ (LinearMap.inl ℝ E₁ E₂) '' F₁ := fun z hz ↦ by
      have hz' := hz; rw [hlH] at hz'
      have hzl' : l z = M := le_antisymm ((hlH ▸ hz₀).2 z hz'.1) (hz'.2 z₀ (hlH ▸ hz₀).1)
      obtain ⟨s, hs, ⟨x, hx, hx_eq⟩, ⟨y, hy, hy_eq⟩⟩ := hmemK.mp hz'.1
      have hcomb : M = (1 - s) * l₁ x + s * l₂ y := by
        rw [← hzl', hl_split, ← hx_eq, ← hy_eq, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hx_b := C₁.apply_le_supportFun l₁ hx; have hy_b := C₂.apply_le_supportFun l₂ hy
      have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      have hs0 : s = 0 := by nlinarith [hs.1]
      have hlx : l₁ x = C₁.supportFun l₁ := by nlinarith
      subst hs0; simp only [sub_zero, one_smul, zero_smul] at hx_eq hy_eq
      exact ⟨x, ConvexBody.mem_supportFace.mpr ⟨hx, hlx⟩, Prod.ext hx_eq hy_eq⟩
    have hlt_dim : affineDim H < affineDim P₁ := proper_supportFace_affineDim_lt C₁ hp₀₁ l₁
      hM_pos hM₁_eq (fun _ _ h ↦ (Prod.mk.inj h).1) hH_sub
    omega)
  obtain ⟨p₁, hp₁⟩ := C₁.nonempty_supportFace l₁; obtain ⟨p₂, hp₂⟩ := C₂.nonempty_supportFace l₂
  have hF₁_poly : IsPolytope F₁ := h₁.of_isFace (C₁.isExposed_supportFace l₁)
  have hF₂_poly : IsPolytope F₂ := h₂.of_isFace (C₂.isExposed_supportFace l₂)
  let Φ : (E₁ × E₂) →ₗ[ℝ] (E₁ × E₂ × ℝ) := (LinearMap.fst ℝ E₁ E₂).prod
    ((LinearMap.snd ℝ E₁ E₂).prod ((M⁻¹ • l₂.toLinearMap).comp (LinearMap.snd ℝ E₁ E₂)))
  have hΦH : Φ '' H = polytopeJoin F₁ F₂ := by
    ext q; rw [mem_image,
      mem_polytopeJoin_iff_of_convex hF₁_poly.convex ⟨p₁, hp₁⟩ hF₂_poly.convex ⟨p₂, hp₂⟩]
    constructor
    · rintro ⟨z, hz, rfl⟩; have hz' := hz; rw [hlH] at hz'
      have hzl' : l z = M := le_antisymm ((hlH ▸ hz₀).2 z hz'.1) (hz'.2 z₀ (hlH ▸ hz₀).1)
      obtain ⟨s, hs, ⟨x, hx, hx_eq⟩, ⟨y, hy, hy_eq⟩⟩ := hmemK.mp hz'.1; dsimp only at hx_eq hy_eq
      have hcomb : M = (1 - s) * l₁ x + s * l₂ y := by
        rw [← hzl', hl_split, ← hx_eq, ← hy_eq, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hx_b := C₁.apply_le_supportFun l₁ hx; have hy_b := C₂.apply_le_supportFun l₂ hy
      let x' : E₁ := if s = 1 then p₁ else x; let y' : E₂ := if s = 0 then p₂ else y
      have hx'F : x' ∈ F₁ := by
        dsimp [x']; split_ifs with hs1
        · exact hp₁
        · have hs_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
          exact ConvexBody.mem_supportFace.mpr ⟨hx, by nlinarith [hs.1]⟩
      have hy'F : y' ∈ F₂ := by
        dsimp [y']; split_ifs with hs0
        · exact hp₂
        · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          exact ConvexBody.mem_supportFace.mpr ⟨hy, by nlinarith [sub_nonneg.mpr hs.2]⟩
      have hx'_eq : (1 - s) • x' = z.1 := by
        dsimp [x']; split_ifs with hs1 <;> simp [hs1, ← hx_eq]
      have hy'_eq : s • y' = z.2 := by dsimp [y']; split_ifs with hs0 <;> simp [hs0, ← hy_eq]
      have hs_val : M⁻¹ * l₂ z.2 = s := by
        rw [← hy'_eq, map_smul, smul_eq_mul, (ConvexBody.mem_supportFace.mp hy'F).2, hM₂_eq,
          mul_comm s M, inv_mul_cancel_left₀ hM_pos.ne']
      exact ⟨s, hs, hs_val, ⟨x', hx'F, hx'_eq⟩, ⟨y', hy'F, hy'_eq⟩⟩
    · rintro ⟨s, hs, hs_eq, ⟨x, hxF₁, hx_eq⟩, ⟨y, hyF₂, hy_eq⟩⟩; dsimp only at hx_eq hy_eq
      let z : E₁ × E₂ := (q.1, q.2.1)
      have hzK : z ∈ K := hmemK.mpr ⟨s, hs,
        ⟨x, (ConvexBody.mem_supportFace.mp hxF₁).1, hx_eq⟩,
        ⟨y, (ConvexBody.mem_supportFace.mp hyF₂).1, hy_eq⟩⟩
      have hlz : l z = M := by
        rw [hl_split, show z.1 = (1 - s) • x from hx_eq.symm,
          show z.2 = s • y from hy_eq.symm, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          (ConvexBody.mem_supportFace.mp hxF₁).2, hM₁_eq,
          (ConvexBody.mem_supportFace.mp hyF₂).2, hM₂_eq]; ring
      refine ⟨z, hlH.symm ▸ ⟨hzK, fun w hwK ↦ by rw [hlz]; exact (hlH ▸ hz₀).2 w hwK⟩,
        Prod.ext rfl (Prod.ext rfl ?_)⟩
      change M⁻¹ * l₂ q.2.1 = q.2.2
      rw [← hy_eq, map_smul, smul_eq_mul, (ConvexBody.mem_supportFace.mp hyF₂).2, hM₂_eq,
        mul_comm s M, inv_mul_cancel_left₀ hM_pos.ne', hs_eq]
  have hjoin_ind : IsMinkowskiIndecomposable (Φ '' H) :=
    hΦH.symm ▸ isMinkowskiIndecomposable_polytopeJoin hF₁_poly ⟨p₁, hp₁⟩ hF₂_poly ⟨p₂, hp₂⟩
  refine isMinkowskiIndecomposable_iff_forall.mpr ⟨(h₁.polytopeFreeSum h₂).of_isFace hH.isFace,
    fun Q R hQ hR hsum ↦ ?_⟩
  have hΦ_sum : Φ '' H = Φ '' Q + Φ '' R := by
    rw [hsum]; ext p; simp only [Set.mem_add, mem_image]; constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨Φ a, ⟨a, ha, rfl⟩, Φ b, ⟨b, hb, rfl⟩, (map_add Φ a b).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add Φ a b⟩
  have hret_set (S : Set (E₁ × E₂)) : joinToFreeSumLinearMap '' (Φ '' S) = S := by
    rw [← image_comp]; exact image_id' _
  rcases hjoin_ind.isHomotheticSet_or_isHomotheticSet (hQ.image_linearMap Φ)
      (hR.image_linearMap Φ) hΦ_sum with hhomQ | hhomR
  · left; have h := hhomQ.image_affineMap joinToFreeSumLinearMap.toAffineMap
    rwa [LinearMap.coe_toAffineMap, hret_set, hret_set] at h
  · right; have h := hhomR.image_affineMap joinToFreeSumLinearMap.toAffineMap
    rwa [LinearMap.coe_toAffineMap, hret_set, hret_set] at h

/-- **Minkowski indecomposability of polytope free sums**: if $P_1, P_2$ are convex polytopes of
affine dimensions $d_1, d_2 \ge 1$ with $d_1 + d_2 \ge 3$ and $0$ lies in the intrinsic interior
of each $P_i$, then $P_1 \oplus P_2$ is Minkowski indecomposable. -/
theorem isMinkowskiIndecomposable_polytopeFreeSum
    {P₁ : Set E₁} {P₂ : Set E₂} (h₁ : IsPolytope P₁) (h₂ : IsPolytope P₂)
    (h0₁ : (0 : E₁) ∈ intrinsicInterior ℝ P₁) (h0₂ : (0 : E₂) ∈ intrinsicInterior ℝ P₂)
    (hd₁ : 1 ≤ affineDim P₁) (hd₂ : 1 ≤ affineDim P₂)
    (hd : 3 ≤ affineDim P₁ + affineDim P₂) :
    IsMinkowskiIndecomposable (polytopeFreeSum P₁ P₂) :=
  isMinkowskiIndecomposable_of_forall_isFacet_isMinkowskiIndecomposable (h₁.polytopeFreeSum h₂)
    (by rwa [affineDim_polytopeFreeSum (intrinsicInterior_subset h0₁)
      (intrinsicInterior_subset h0₂)])
    fun _ hH ↦ isMinkowskiIndecomposable_of_isFacet_polytopeFreeSum h₁ h₂ h0₁ h0₂ hd₁ hd₂ hH

private lemma zero_mem_intrinsicInterior_of_neg_eq {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {P : Set V} (hP : IsPolytope P)
    (hPne : P.Nonempty) (hsym : -P = P) : (0 : V) ∈ intrinsicInterior ℝ P := by
  obtain ⟨p₀, hp₀int⟩ := hPne.intrinsicInterior hP.convex
  have hp₀P : p₀ ∈ P := intrinsicInterior_subset hp₀int
  have hnp₀P : -p₀ ∈ P := hsym ▸ neg_mem_neg.mpr hp₀P
  have hcomb : (1 - (1 / 2 : ℝ)) • p₀ + (1 / 2 : ℝ) • (-p₀) = (0 : V) := by module
  have h0P : (0 : V) ∈ P := hcomb ▸ hP.convex hp₀P hnp₀P (by norm_num) (by norm_num) (by norm_num)
  have hp₀M : p₀ ∈ minimalFace P 0 :=
    (isFace_minimalFace hP h0P).mem_left_of_open_combo (t := 1 / 2) hp₀P hnp₀P
      ⟨by norm_num, by norm_num⟩ (hcomb.symm ▸ mem_minimalFace P 0)
  exact (eq_minimalFace_iff_mem_intrinsicInterior hP (isFace_self P) h0P).mp
    ((isFace_minimalFace hP h0P).eq_of_mem_intrinsicInterior hp₀M hp₀int).symm

/-- Centrally symmetric specialization: if $P_1, P_2$ are centrally symmetric convex polytopes
($-P_i = P_i$) of affine dimensions $d_1, d_2 \ge 1$ with $d_1 + d_2 \ge 3$, then $P_1 \oplus P_2$
is Minkowski indecomposable. -/
theorem isMinkowskiIndecomposable_polytopeFreeSum_of_neg_eq
    {P₁ : Set E₁} {P₂ : Set E₂} (h₁ : IsPolytope P₁) (h₂ : IsPolytope P₂)
    (hsym₁ : -P₁ = P₁) (hsym₂ : -P₂ = P₂) (hd₁ : 1 ≤ affineDim P₁) (hd₂ : 1 ≤ affineDim P₂)
    (hd : 3 ≤ affineDim P₁ + affineDim P₂) :
    IsMinkowskiIndecomposable (polytopeFreeSum P₁ P₂) :=
  isMinkowskiIndecomposable_polytopeFreeSum h₁ h₂
    (zero_mem_intrinsicInterior_of_neg_eq h₁ (nonempty_of_one_le_affineDim hd₁) hsym₁)
    (zero_mem_intrinsicInterior_of_neg_eq h₂ (nonempty_of_one_le_affineDim hd₂) hsym₂) hd₁ hd₂ hd
end NormedFreeSum
end PolytopeFreeSum

/-! ### 5. Concrete benchmarks -/

section Benchmarks

/-- Non-trivial benchmark in $\mathbb{R} \times (\mathbb{R} \times \mathbb{R})$: although the
square $[-1, 1]^2$ is Minkowski decomposable, its free sum with $[-1, 1]$ (a square bipyramid) is
Minkowski indecomposable. -/
theorem isMinkowskiIndecomposable_squareBipyramid :
    IsMinkowskiIndecomposable
      (polytopeFreeSum (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
  have hI : IsPolytope (Icc (-1 : ℝ) 1) := by
    rw [← segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]; exact isPolytope_segment (-1) 1
  have hS_eq : Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 =
      (LinearMap.inl ℝ ℝ ℝ) '' Icc (-1 : ℝ) 1 + (LinearMap.inr ℝ ℝ ℝ) '' Icc (-1 : ℝ) 1 := by
    ext ⟨x, y⟩; simp only [mem_prod, Set.mem_add, mem_image, LinearMap.inl_apply,
      LinearMap.inr_apply]
    refine ⟨fun ⟨hx, hy⟩ ↦ ⟨(x, 0), ⟨x, hx, rfl⟩, (0, y), ⟨y, hy, rfl⟩, by simp⟩, ?_⟩
    rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp [ha, hb]
  have hS : IsPolytope (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := hS_eq ▸
    (hI.image_linearMap (LinearMap.inl ℝ ℝ ℝ)).add (hI.image_linearMap (LinearMap.inr ℝ ℝ ℝ))
  have hsymI : -(Icc (-1 : ℝ) 1) = Icc (-1 : ℝ) 1 := by
    ext x; simp only [Set.mem_neg]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hsymS : -(Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    ext ⟨x, y⟩; simp only [Set.mem_neg, mem_prod, Prod.neg_mk]
    exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hdI : 1 ≤ affineDim (Icc (-1 : ℝ) 1) := by
    have hnot : ¬ (Icc (-1 : ℝ) 1).Subsingleton := fun h ↦ by
      have heq := h (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
        (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num); norm_num at heq
    have := mt affineDim_eq_zero_iff_subsingleton.mp hnot; omega
  have hdS : 2 ≤ affineDim (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by norm_num
    have h10 : ((1 : ℝ), (0 : ℝ)) ∈ vectorSpan ℝ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
      simpa using vsub_mem_vectorSpan ℝ
        (show ((1 : ℝ), (0 : ℝ)) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 by norm_num) h00
    have h01 : ((0 : ℝ), (1 : ℝ)) ∈ vectorSpan ℝ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
      simpa using vsub_mem_vectorSpan ℝ
        (show ((0 : ℝ), (1 : ℝ)) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 by norm_num) h00
    have htop : vectorSpan ℝ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) = ⊤ :=
      eq_top_iff.mpr fun ⟨a, b⟩ _ ↦ by
        simpa using Submodule.add_mem _ (Submodule.smul_mem _ a h10) (Submodule.smul_mem _ b h01)
    rw [affineDim_def, htop, finrank_top, Module.finrank_prod, Module.finrank_self]
  exact isMinkowskiIndecomposable_polytopeFreeSum_of_neg_eq hI hS hsymI hsymS hdI (by omega)
    (by omega)

/-- The facet family of the $3$-dimensional full simplex `TauCeti.fullSimplex 3` in
`EuclideanSpace ℝ (Fin 3)` is strongly ridge-connected. -/
theorem isStronglyConnectedFaceFamily_facets_fullSimplex_three :
    IsStronglyConnectedFaceFamily (TauCeti.fullSimplex 3)
      {H | IsFacet (TauCeti.fullSimplex 3) H} :=
  isStronglyConnectedFaceFamily_facets_of_three_le_affineDim
    (IsSimplex.isPolytope (by simpa using isSimplex_stdEuclideanSimplex 3))
    (by
      have h := finrank_le_affineDim_of_interior_nonempty
        (TauCeti.nonempty_interior_fullSimplex 3)
      rwa [finrank_euclideanSpace_fin] at h)
end Benchmarks

end Convex
