module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.Homothetic

import PaperLib.Geometry.Convex.SupportFunction
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Minkowski Decomposability of Convex Polytopes, Polytope Joins, and Simplex Rigidity

Minkowski decomposable and indecomposable convex polytopes (`IsMinkowskiDecomposable`,
`IsMinkowskiIndecomposable`), affine invariance, inclusion-sum cancellation
(`eq_of_subset_of_add_eq_add`), weak-homothety summand rigidity
(`IsMinkowskiIndecomposable.exists_nonneg_homothety_of_eq_add`) and parameter uniqueness
(`eq_and_eq_of_vadd_smul_eq`), McMullen's polytope join theorem (`polytopeJoin`,
`isMinkowskiIndecomposable_polytopeJoin`), and simplex/segment indecomposability.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `Convex.IsMinkowskiDecomposable`, `Convex.IsMinkowskiIndecomposable`
- `Convex.isMinkowskiDecomposable_image_affineEquiv_iff`,
  `Convex.isMinkowskiIndecomposable_image_affineEquiv_iff`
- `Convex.eq_of_subset_of_add_eq_add`, `Convex.eq_and_eq_of_vadd_smul_eq`,
  `Convex.IsMinkowskiIndecomposable.exists_nonneg_homothety_of_eq_add`
- `Convex.polytopeJoin`, `Convex.isMinkowskiIndecomposable_polytopeJoin`,
  `Convex.isMinkowskiIndecomposable_closedSimplex`, `Convex.IsSimplex.isMinkowskiIndecomposable`
-/

public section
open Set
open scoped Pointwise

namespace Convex
open _root_.PaperLib.Convex

private lemma singleton_add_eq_vadd {F : Type*} [AddCommGroup F] (v : F) (S : Set F) :
    ({v} : Set F) + S = v +ᵥ S := Set.ext fun x ↦ by
  simp only [mem_add, mem_singleton_iff, mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨_, rfl, y, hy, h⟩ ↦ ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ ↦ ⟨v, rfl, y, hy, h⟩⟩

private lemma vadd_add_vadd {F : Type*} [AddCommGroup F] (u v : F) (A B : Set F) :
    (u +ᵥ A) + (v +ᵥ B) = (u + v) +ᵥ (A + B) := by
  rw [← singleton_add_eq_vadd, ← singleton_add_eq_vadd, ← singleton_add_eq_vadd,
    add_add_add_comm, Set.singleton_add_singleton]

private lemma zero_set_eq_singleton {F : Type*} [Zero F] : (0 : Set F) = {0} := by
  ext x; simp [Set.mem_zero]

private lemma isPolytope_vadd {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) {P : Set E}
    (hP : IsPolytope P) : IsPolytope (v +ᵥ P) :=
  singleton_add_eq_vadd v P ▸ (isPolytope_singleton v).add hP

/-! ### 1. Minkowski decomposability and indecomposability -/

section Basic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset $P \subseteq E$ is **Minkowski decomposable** if $P$ is a convex polytope admitting
a Minkowski sum $P = Q + R$ of polytopes neither positively homothetic to $P$. -/
def IsMinkowskiDecomposable (P : Set E) : Prop :=
  IsPolytope P ∧ ∃ Q R : Set E,
    IsPolytope Q ∧ IsPolytope R ∧ P = Q + R ∧ ¬ IsHomotheticSet Q P ∧ ¬ IsHomotheticSet R P

theorem isMinkowskiDecomposable_def (P : Set E) :
    IsMinkowskiDecomposable P = (IsPolytope P ∧ ∃ Q R : Set E,
      IsPolytope Q ∧ IsPolytope R ∧ P = Q + R ∧
        ¬ IsHomotheticSet Q P ∧ ¬ IsHomotheticSet R P) := by rfl

@[simp, grind =] theorem isMinkowskiDecomposable_iff {P : Set E} :
    IsMinkowskiDecomposable P ↔ IsPolytope P ∧ ∃ Q R : Set E,
      IsPolytope Q ∧ IsPolytope R ∧ P = Q + R ∧
        ¬ IsHomotheticSet Q P ∧ ¬ IsHomotheticSet R P := by rfl

theorem IsMinkowskiDecomposable.isPolytope {P : Set E} (hP : IsMinkowskiDecomposable P) :
    IsPolytope P := hP.1

/-- A subset $P \subseteq E$ is **Minkowski indecomposable** if $P$ is a convex polytope that is
not Minkowski decomposable. -/
def IsMinkowskiIndecomposable (P : Set E) : Prop := IsPolytope P ∧ ¬ IsMinkowskiDecomposable P

theorem isMinkowskiIndecomposable_def (P : Set E) :
    IsMinkowskiIndecomposable P = (IsPolytope P ∧ ¬ IsMinkowskiDecomposable P) := by rfl

@[simp, grind =] theorem isMinkowskiIndecomposable_iff {P : Set E} :
    IsMinkowskiIndecomposable P ↔ IsPolytope P ∧ ¬ IsMinkowskiDecomposable P := by rfl

theorem IsMinkowskiIndecomposable.isPolytope {P : Set E} (hP : IsMinkowskiIndecomposable P) :
    IsPolytope P := hP.1

theorem IsMinkowskiDecomposable.not_isMinkowskiIndecomposable {P : Set E}
    (hP : IsMinkowskiDecomposable P) : ¬ IsMinkowskiIndecomposable P := fun h ↦ h.2 hP

theorem IsMinkowskiIndecomposable.not_isMinkowskiDecomposable {P : Set E}
    (hP : IsMinkowskiIndecomposable P) : ¬ IsMinkowskiDecomposable P := hP.2

theorem IsPolytope.isMinkowskiDecomposable_or_isMinkowskiIndecomposable {P : Set E}
    (hP : IsPolytope P) : IsMinkowskiDecomposable P ∨ IsMinkowskiIndecomposable P := by
  by_cases h : IsMinkowskiDecomposable P <;> [exact Or.inl h; exact Or.inr ⟨hP, h⟩]

/-- Universal summand characterization of `Convex.IsMinkowskiIndecomposable`. -/
theorem isMinkowskiIndecomposable_iff_forall {P : Set E} :
    IsMinkowskiIndecomposable P ↔ IsPolytope P ∧ ∀ Q R : Set E,
      IsPolytope Q → IsPolytope R → P = Q + R → IsHomotheticSet Q P ∨ IsHomotheticSet R P := by
  rw [isMinkowskiIndecomposable_iff, isMinkowskiDecomposable_iff]
  refine and_congr_right fun hP ↦ ?_; push Not
  exact ⟨fun h Q R hQ hR hsum ↦ by
      by_cases hQP : IsHomotheticSet Q P
      · exact Or.inl hQP
      · exact Or.inr (h hP Q R hQ hR hsum hQP),
    fun h _ Q R hQ hR hsum hQP ↦ (h Q R hQ hR hsum).resolve_left hQP⟩

theorem IsMinkowskiIndecomposable.isHomotheticSet_or_isHomotheticSet {P Q R : Set E}
    (hP : IsMinkowskiIndecomposable P) (hQ : IsPolytope Q) (hR : IsPolytope R)
    (hsum : P = Q + R) : IsHomotheticSet Q P ∨ IsHomotheticSet R P :=
  (isMinkowskiIndecomposable_iff_forall.mp hP).2 Q R hQ hR hsum
end Basic

/-! ### 2. Affine, linear, isometric, and homothety invariance -/

section Invariance
section Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma affineEquiv_image_eq {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ᵃ[ℝ] F) (S : Set E) : e '' S = e 0 +ᵥ (e.linear '' S) := Set.ext fun y ↦ by
  have he (x : E) : e x = e 0 + e.linear x := by
    simpa [vadd_eq_add, add_comm] using e.toAffineMap.map_vadd 0 x
  simp only [mem_image, mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨s, hs, hsy⟩ ↦ ⟨e.linear s, ⟨s, hs, rfl⟩, (he s).symm.trans hsy⟩,
    fun ⟨_, ⟨s, hs, rfl⟩, hsy⟩ ↦ ⟨s, hs, (he s).trans hsy⟩⟩

private lemma isMinkowskiDecomposable_vadd_of {P : Set E} (hP : IsMinkowskiDecomposable P)
    (v : E) : IsMinkowskiDecomposable (v +ᵥ P) := by
  obtain ⟨hPp, Q, R, hQ, hR, hsum, hQP, hRP⟩ := isMinkowskiDecomposable_iff.mp hP
  refine isMinkowskiDecomposable_iff.mpr ⟨isPolytope_vadd v hPp, v +ᵥ Q, R, isPolytope_vadd v hQ,
    hR, by rw [hsum, ← zero_vadd E R, vadd_add_vadd, add_zero, zero_vadd],
    fun h ↦ hQP ((isHomotheticSet_vadd_right v Q P).mp ((isHomotheticSet_vadd_left v Q _).mp h)),
    fun h ↦ hRP ((isHomotheticSet_vadd_right v R P).mp h)⟩

private lemma isMinkowskiDecomposable_image_affineEquiv_of {F : Type*} [AddCommGroup F]
    [Module ℝ F] {P : Set E} (hP : IsMinkowskiDecomposable P) (e : E ≃ᵃ[ℝ] F) :
    IsMinkowskiDecomposable (e '' P) := by
  obtain ⟨hPp, Q, R, hQ, hR, hsum, hQP, hRP⟩ := isMinkowskiDecomposable_iff.mp hP
  rw [affineEquiv_image_eq]
  refine isMinkowskiDecomposable_vadd_of (isMinkowskiDecomposable_iff.mpr
    ⟨hPp.image_linearMap e.linear.toLinearMap, e.linear '' Q, e.linear '' R,
      hQ.image_linearMap e.linear.toLinearMap, hR.image_linearMap e.linear.toLinearMap,
      by rw [hsum]; exact Set.image_add e.linear,
      fun h ↦ hQP ((isHomotheticSet_image_affineEquiv e.linear.toAffineEquiv Q P).mp h),
      fun h ↦ hRP ((isHomotheticSet_image_affineEquiv e.linear.toAffineEquiv R P).mp h)⟩) (e 0)

theorem isMinkowskiDecomposable_image_affineEquiv_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ᵃ[ℝ] F) (P : Set E) : IsMinkowskiDecomposable (e '' P) ↔ IsMinkowskiDecomposable P :=
  ⟨fun h ↦ (show (e.symm : F → E) '' (e '' P) = P by ext; simp) ▸
      isMinkowskiDecomposable_image_affineEquiv_of h e.symm,
    fun h ↦ isMinkowskiDecomposable_image_affineEquiv_of h e⟩

theorem isMinkowskiIndecomposable_image_affineEquiv_iff {F : Type*} [AddCommGroup F]
    [Module ℝ F] (e : E ≃ᵃ[ℝ] F) (P : Set E) :
    IsMinkowskiIndecomposable (e '' P) ↔ IsMinkowskiIndecomposable P :=
  ⟨fun h ↦ ⟨(show (e.symm : F → E) '' (e '' P) = P by ext; simp) ▸ affineEquiv_image_eq e.symm _ ▸
      isPolytope_vadd (e.symm 0) (h.1.image_linearMap e.symm.linear.toLinearMap),
      fun hd ↦ h.2 ((isMinkowskiDecomposable_image_affineEquiv_iff e P).mpr hd)⟩,
    fun h ↦ ⟨affineEquiv_image_eq e P ▸
      isPolytope_vadd (e 0) (h.1.image_linearMap e.linear.toLinearMap),
      fun hd ↦ h.2 ((isMinkowskiDecomposable_image_affineEquiv_iff e P).mp hd)⟩⟩

theorem isMinkowskiDecomposable_image_linearEquiv_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (P : Set E) : IsMinkowskiDecomposable (e '' P) ↔ IsMinkowskiDecomposable P :=
  isMinkowskiDecomposable_image_affineEquiv_iff e.toAffineEquiv P

theorem isMinkowskiIndecomposable_image_linearEquiv_iff {F : Type*} [AddCommGroup F]
    [Module ℝ F] (e : E ≃ₗ[ℝ] F) (P : Set E) :
    IsMinkowskiIndecomposable (e '' P) ↔ IsMinkowskiIndecomposable P :=
  isMinkowskiIndecomposable_image_affineEquiv_iff e.toAffineEquiv P

theorem isMinkowskiDecomposable_vadd_iff (v : E) (P : Set E) :
    IsMinkowskiDecomposable (v +ᵥ P) ↔ IsMinkowskiDecomposable P :=
  ⟨fun h ↦ (neg_vadd_vadd v P) ▸ isMinkowskiDecomposable_vadd_of h (-v),
    fun h ↦ isMinkowskiDecomposable_vadd_of h v⟩

theorem isMinkowskiIndecomposable_vadd_iff (v : E) (P : Set E) :
    IsMinkowskiIndecomposable (v +ᵥ P) ↔ IsMinkowskiIndecomposable P :=
  ⟨fun h ↦ ⟨(neg_vadd_vadd v P) ▸ isPolytope_vadd (-v) h.1,
      fun hd ↦ h.2 ((isMinkowskiDecomposable_vadd_iff v P).mpr hd)⟩,
    fun h ↦ ⟨isPolytope_vadd v h.1, fun hd ↦ h.2 ((isMinkowskiDecomposable_vadd_iff v P).mp hd)⟩⟩

theorem isMinkowskiDecomposable_smul_iff_of_ne_zero {r : ℝ} (hr : r ≠ 0) (P : Set E) :
    IsMinkowskiDecomposable (r • P) ↔ IsMinkowskiDecomposable P :=
  isMinkowskiDecomposable_image_linearEquiv_iff (LinearEquiv.smulOfNeZero ℝ E r hr) P

theorem isMinkowskiIndecomposable_smul_iff_of_ne_zero {r : ℝ} (hr : r ≠ 0) (P : Set E) :
    IsMinkowskiIndecomposable (r • P) ↔ IsMinkowskiIndecomposable P :=
  isMinkowskiIndecomposable_image_linearEquiv_iff (LinearEquiv.smulOfNeZero ℝ E r hr) P

theorem isMinkowskiDecomposable_neg_iff (P : Set E) :
    IsMinkowskiDecomposable (-P) ↔ IsMinkowskiDecomposable P := by
  simpa using isMinkowskiDecomposable_smul_iff_of_ne_zero (r := -1) (by norm_num) P

theorem isMinkowskiIndecomposable_neg_iff (P : Set E) :
    IsMinkowskiIndecomposable (-P) ↔ IsMinkowskiIndecomposable P := by
  simpa using isMinkowskiIndecomposable_smul_iff_of_ne_zero (r := -1) (by norm_num) P

theorem IsHomotheticSet.isMinkowskiDecomposable_iff {P Q : Set E} (hPQ : IsHomotheticSet P Q) :
    IsMinkowskiDecomposable P ↔ IsMinkowskiDecomposable Q := by
  obtain ⟨v, r, hr, rfl⟩ := isHomotheticSet_iff.mp hPQ
  rw [isMinkowskiDecomposable_vadd_iff, isMinkowskiDecomposable_smul_iff_of_ne_zero hr.ne']

theorem IsHomotheticSet.isMinkowskiIndecomposable_iff {P Q : Set E}
    (hPQ : IsHomotheticSet P Q) : IsMinkowskiIndecomposable P ↔ IsMinkowskiIndecomposable Q := by
  obtain ⟨v, r, hr, rfl⟩ := isHomotheticSet_iff.mp hPQ
  rw [isMinkowskiIndecomposable_vadd_iff, isMinkowskiIndecomposable_smul_iff_of_ne_zero hr.ne']
end Module

section Seminormed
variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]
theorem isMinkowskiDecomposable_image_linearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] F) (P : Set E) :
    IsMinkowskiDecomposable (e '' P) ↔ IsMinkowskiDecomposable P :=
  isMinkowskiDecomposable_image_linearEquiv_iff e.toLinearEquiv P

theorem isMinkowskiIndecomposable_image_linearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] F) (P : Set E) :
    IsMinkowskiIndecomposable (e '' P) ↔ IsMinkowskiIndecomposable P :=
  isMinkowskiIndecomposable_image_linearEquiv_iff e.toLinearEquiv P
end Seminormed
end Invariance

/-! ### 3. Minkowski cancellation and weak-homothety summand rigidity -/

section Rigidity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def ptBody (v : E) : ConvexBody E :=
  ⟨{v}, convex_singleton v, isCompact_singleton, singleton_nonempty v⟩

private lemma ptBody_coe (v : E) : ((ptBody v : ConvexBody E) : Set E) = {v} := rfl

private lemma ptBody_supportFun (v : E) (f : StrongDual ℝ E) : (ptBody v).supportFun f = f v := by
  rw [ConvexBody.supportFun_def, ptBody_coe, image_singleton, csSup_singleton]

private lemma ptBody_width (v : E) (f : StrongDual ℝ E) : (ptBody v).width f = 0 := by
  rw [ConvexBody.width_def, ptBody_supportFun, ptBody_supportFun, neg_apply, add_neg_cancel]

private lemma exists_width_pos_of_ne {K : ConvexBody E} {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    (hxy : x ≠ y) : ∃ φ : StrongDual ℝ E, 0 < K.width φ := by
  obtain ⟨φ, _, hφ⟩ := exists_dual_vector'' (𝕜 := ℝ) (x - y)
  have hpos : 0 < φ (x - y) := hφ ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hsub : φ (x - y) = φ x + (-φ) y := by rw [map_sub, neg_apply, sub_eq_add_neg]
  refine ⟨φ, ?_⟩; rw [ConvexBody.width_def]
  linarith [K.apply_le_supportFun φ hx, K.apply_le_supportFun (-φ) hy]

/-- Inclusion-sum cancellation for nonempty compact convex sets: if $Q \subseteq A$,
$R \subseteq B$, and $Q + R = A + B$, then $Q = A$ and $R = B$. -/
theorem eq_of_subset_of_add_eq_add {Q R A B : Set E}
    (hQ_conv : Convex ℝ Q) (hQ_cpt : IsCompact Q) (hQ_ne : Q.Nonempty)
    (hR_conv : Convex ℝ R) (hR_cpt : IsCompact R) (hR_ne : R.Nonempty)
    (hA_conv : Convex ℝ A) (hA_cpt : IsCompact A) (hB_conv : Convex ℝ B) (hB_cpt : IsCompact B)
    (hQA : Q ⊆ A) (hRB : R ⊆ B) (hsum : Q + R = A + B) : Q = A ∧ R = B := by
  let KQ : ConvexBody E := ⟨Q, hQ_conv, hQ_cpt, hQ_ne⟩
  let KR : ConvexBody E := ⟨R, hR_conv, hR_cpt, hR_ne⟩
  let KA : ConvexBody E := ⟨A, hA_conv, hA_cpt, hQ_ne.mono hQA⟩
  let KB : ConvexBody E := ⟨B, hB_conv, hB_cpt, hR_ne.mono hRB⟩
  have hbody_sum : KQ + KR = KA + KB := SetLike.coe_injective
    (by rw [ConvexBody.coe_add, ConvexBody.coe_add]; exact hsum)
  have hleA := ConvexBody.coe_subset_iff_forall_supportFun_le.mp (show (KQ : Set E) ⊆ KA from hQA)
  have hleB := ConvexBody.coe_subset_iff_forall_supportFun_le.mp (show (KR : Set E) ⊆ KB from hRB)
  have hfun (f : StrongDual ℝ E) :
      KQ.supportFun f = KA.supportFun f ∧ KR.supportFun f = KB.supportFun f := by
    have hadd : KQ.supportFun f + KR.supportFun f = KA.supportFun f + KB.supportFun f := by
      simpa only [ConvexBody.supportFun_add] using congrArg (fun C ↦ C.supportFun f) hbody_sum
    exact ⟨by linarith [hleA f, hleB f], by linarith [hleA f, hleB f]⟩
  exact ⟨congrArg SetLike.coe (ConvexBody.eq_iff_supportFun_eq.mpr (funext fun f ↦ (hfun f).1)),
    congrArg SetLike.coe (ConvexBody.eq_iff_supportFun_eq.mpr (funext fun f ↦ (hfun f).2))⟩

private lemma exists_nonneg_homothety_of_left {F A B : Set E}
    (hFp : IsPolytope F) (hFne : F.Nonempty) (hB : IsPolytope B) (hBne : B.Nonempty)
    (hsum : F = A + B) (hAF : IsHomotheticSet A F) :
    ∃ (t : E) (r : ℝ), r ∈ Icc (0 : ℝ) 1 ∧ A = t +ᵥ r • F ∧ B = (-t) +ᵥ (1 - r) • F := by
  obtain ⟨t, r, hr_pos, hAeq⟩ := isHomotheticSet_iff.mp hAF.symm; obtain ⟨x₀, hx₀⟩ := hFne
  rcases eq_singleton_or_nontrivial hx₀ with hsing | ⟨x, hx, y, hy, hxy⟩
  · subst hsing; let a₀ : E := t + r • x₀
    have hA_sing : A = {a₀} := by rw [hAeq, smul_set_singleton, vadd_set_singleton, vadd_eq_add]
    obtain ⟨b₀, hb₀⟩ := hBne
    have hmem₀ : a₀ + b₀ = x₀ :=
      mem_singleton_iff.mp (hsum ▸ hA_sing ▸ add_mem_add (mem_singleton a₀) hb₀)
    have hB_sing : B = {x₀ - a₀} := Subset.antisymm
      (fun b hb ↦ mem_singleton_iff.mpr (eq_sub_of_add_eq'
        (mem_singleton_iff.mp (hsum ▸ hA_sing ▸ add_mem_add (mem_singleton a₀) hb))))
      (singleton_subset_iff.mpr ((eq_sub_of_add_eq' hmem₀) ▸ hb₀))
    exact ⟨a₀ - x₀, 1, ⟨zero_le_one, le_rfl⟩,
      by rw [one_smul, vadd_set_singleton, vadd_eq_add, sub_add_cancel, hA_sing],
      by rw [sub_self, zero_smul_set (singleton_nonempty x₀), zero_set_eq_singleton,
        vadd_set_singleton, vadd_eq_add, neg_sub, add_zero, hB_sing]⟩
  · let KF : ConvexBody E := ⟨F, hFp.convex, hFp.isCompact, ⟨x₀, hx₀⟩⟩
    let KB : ConvexBody E := ⟨B, hB.convex, hB.isCompact, hBne⟩
    have hKsum : KF = (ptBody t + r • KF) + KB := SetLike.coe_injective (by
      rw [ConvexBody.coe_add, ConvexBody.coe_add, ptBody_coe, ConvexBody.coe_smul]
      change F = ({t} + r • F) + B; rw [singleton_add_eq_vadd, ← hAeq]; exact hsum)
    obtain ⟨φ, hφ_pos⟩ := exists_width_pos_of_ne (K := KF) hx hy hxy
    have hw_eq : KF.width φ = r * KF.width φ + KB.width φ := by
      simpa only [ConvexBody.width_add, ptBody_width, zero_add,
        ConvexBody.width_smul_of_nonneg hr_pos.le] using congrArg (fun C ↦ C.width φ) hKsum
    have hr_le : r ≤ 1 := by nlinarith [KB.width_nonneg φ]
    let KB' : ConvexBody E := ptBody (-t) + (1 - r) • KF
    have hKB_eq : KB = KB' := ConvexBody.eq_iff_supportFun_eq.mpr (funext fun f ↦ by
      have hf := congrArg (fun C ↦ C.supportFun f) hKsum
      simp only [ConvexBody.supportFun_add, ptBody_supportFun,
        ConvexBody.supportFun_smul_eq_mul_of_nonneg hr_pos.le] at hf
      simp only [KB', ConvexBody.supportFun_add, ptBody_supportFun, map_neg,
        ConvexBody.supportFun_smul_eq_mul_of_nonneg (sub_nonneg.mpr hr_le)]; linarith)
    have hcoe := congrArg SetLike.coe hKB_eq
    rw [ConvexBody.coe_add, ptBody_coe, ConvexBody.coe_smul] at hcoe
    exact ⟨t, r, ⟨hr_pos.le, hr_le⟩, hAeq, hcoe.trans (singleton_add_eq_vadd (-t) ((1 - r) • F))⟩

/-- Weak-homothety summand rigidity: if a nonempty Minkowski indecomposable polytope $F$
decomposes as $F = A + B$ for polytopes $A, B$, then $A = t + r F$ and $B = -t + (1 - r) F$ for
some $t \in E$ and $r \in [0, 1]$. -/
theorem IsMinkowskiIndecomposable.exists_nonneg_homothety_of_eq_add {F A B : Set E}
    (hF : IsMinkowskiIndecomposable F) (hFne : F.Nonempty) (hA : IsPolytope A)
    (hB : IsPolytope B) (hsum : F = A + B) :
    ∃ (t : E) (r : ℝ), r ∈ Icc (0 : ℝ) 1 ∧ A = t +ᵥ r • F ∧ B = (-t) +ᵥ (1 - r) • F := by
  obtain ⟨_, a₀, ha₀, b₀, hb₀, -⟩ := (hsum ▸ hFne : (A + B).Nonempty)
  rcases hF.isHomotheticSet_or_isHomotheticSet hA hB hsum with hAF | hBF
  · exact exists_nonneg_homothety_of_left hF.isPolytope hFne hB ⟨b₀, hb₀⟩ hsum hAF
  · obtain ⟨t, r, ⟨hr0, hr1⟩, hBeq, hAeq⟩ := exists_nonneg_homothety_of_left hF.isPolytope hFne
      hA ⟨a₀, ha₀⟩ (hsum.trans (add_comm A B)) hBF
    exact ⟨-t, 1 - r, ⟨sub_nonneg.mpr hr1, by linarith⟩, hAeq,
      by simpa only [neg_neg, sub_sub_cancel] using hBeq⟩

/-- Uniqueness of $(r, t)$ for non-negative homotheties of a polytope $G$ with
$\dim_{\mathrm{aff}} G \ge 1$: if $r_1, r_2 \ge 0$ and $t_1 + r_1 G = t_2 + r_2 G$, then
$r_1 = r_2$ and $t_1 = t_2$. -/
theorem eq_and_eq_of_vadd_smul_eq {G : Set E} {t₁ t₂ : E} {r₁ r₂ : ℝ}
    (hG : IsPolytope G) (hdim : 1 ≤ affineDim G) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (heq : t₁ +ᵥ r₁ • G = t₂ +ᵥ r₂ • G) : r₁ = r₂ ∧ t₁ = t₂ := by
  have hGne : G.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, affineDim_empty] at hdim; omega
  obtain ⟨x₀, hx₀⟩ := hGne
  rcases eq_singleton_or_nontrivial hx₀ with hsing | ⟨x, hx, y, hy, hxy⟩
  · rw [hsing, affineDim_singleton] at hdim; omega
  let KG : ConvexBody E := ⟨G, hG.convex, hG.isCompact, ⟨x₀, hx₀⟩⟩
  have hKeq : ptBody t₁ + r₁ • KG = ptBody t₂ + r₂ • KG := SetLike.coe_injective (by
    rw [ConvexBody.coe_add, ConvexBody.coe_add, ptBody_coe, ptBody_coe,
      ConvexBody.coe_smul, ConvexBody.coe_smul]
    change ({t₁} : Set E) + r₁ • G = {t₂} + r₂ • G
    rwa [singleton_add_eq_vadd, singleton_add_eq_vadd])
  obtain ⟨φ, hφ_pos⟩ := exists_width_pos_of_ne (K := KG) hx hy hxy
  have hr : r₁ = r₂ := by
    have hw := congrArg (fun C ↦ C.width φ) hKeq
    simp only [ConvexBody.width_add, ptBody_width, zero_add,
      ConvexBody.width_smul_of_nonneg hr₁, ConvexBody.width_smul_of_nonneg hr₂] at hw
    exact mul_right_cancel₀ hφ_pos.ne' hw
  subst hr; exact ⟨rfl, singleton_eq_singleton_iff.mp
    (congrArg SetLike.coe (ConvexBody.add_right_cancel_iff.mp hKeq))⟩
end Rigidity

/-! ### 4. Polytope join and McMullen's join indecomposability theorem -/

section PolytopeJoin
private lemma convexHull_union_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B : Set E) : convexHull ℝ (A ∪ convexHull ℝ B) = convexHull ℝ (A ∪ B) :=
  Subset.antisymm
    (convexHull_min (union_subset ((subset_convexHull ℝ (A ∪ B)).trans' subset_union_left)
      (convexHull_mono subset_union_right)) (convex_convexHull ℝ (A ∪ B)))
    (convexHull_mono (union_subset_union_right A (subset_convexHull ℝ B)))

private lemma combo_mem_smul_of_convex {F : Type*} [AddCommGroup F] [Module ℝ F]
    {P : Set F} (hP : Convex ℝ P) {u v : F} {r₁ r₂ a b : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u ∈ r₁ • P) (hv : v ∈ r₂ • P) : a • u + b • v ∈ (a * r₁ + b * r₂) • P := by
  obtain ⟨x₁, hx₁, rfl⟩ := hu; obtain ⟨x₂, hx₂, rfl⟩ := hv
  rw [hP.add_smul (mul_nonneg ha hr₁) (mul_nonneg hb hr₂)]
  exact add_mem_add ⟨x₁, hx₁, mul_smul a r₁ x₁⟩ ⟨x₂, hx₂, mul_smul b r₂ x₂⟩

section Module
variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]

/-- The **polytope join** of $P_1 \subseteq E_1$ and $P_2 \subseteq E_2$ in
$E_1 \times E_2 \times \mathbb{R}$, defined as the convex hull of
$(P_1 \times \{0\} \times \{0\}) \cup (\{0\} \times P_2 \times \{1\})$. -/
def polytopeJoin (P₁ : Set E₁) (P₂ : Set E₂) : Set (E₁ × E₂ × ℝ) :=
  convexHull ℝ ((fun x ↦ (x, (0 : E₂), (0 : ℝ))) '' P₁ ∪
    (fun y ↦ ((0 : E₁), y, (1 : ℝ))) '' P₂)

theorem polytopeJoin_def (P₁ : Set E₁) (P₂ : Set E₂) :
    polytopeJoin P₁ P₂ = convexHull ℝ ((fun x ↦ (x, (0 : E₂), (0 : ℝ))) '' P₁ ∪
      (fun y ↦ ((0 : E₁), y, (1 : ℝ))) '' P₂) := by rfl

private def joinInlAffine : E₁ →ᵃ[ℝ] E₁ × E₂ × ℝ := (LinearMap.inl ℝ E₁ (E₂ × ℝ)).toAffineMap

private def joinInrAffine : E₂ →ᵃ[ℝ] E₁ × E₂ × ℝ where
  toFun y := (0, y, 1)
  linear := (LinearMap.inr ℝ E₁ (E₂ × ℝ)).comp (LinearMap.inl ℝ E₂ ℝ)
  map_vadd' _ _ := by ext <;> simp [vadd_eq_add]

/-- The polytope join of two convex polytopes is a convex polytope. -/
theorem IsPolytope.polytopeJoin {P₁ : Set E₁} {P₂ : Set E₂}
    (h₁ : IsPolytope P₁) (h₂ : IsPolytope P₂) : IsPolytope (Convex.polytopeJoin P₁ P₂) := by
  classical
  obtain ⟨S₁, rfl⟩ := isPolytope_iff.mp h₁; obtain ⟨S₂, rfl⟩ := isPolytope_iff.mp h₂
  let i₁ : E₁ →ᵃ[ℝ] E₁ × E₂ × ℝ := joinInlAffine; let i₂ : E₂ →ᵃ[ℝ] E₁ × E₂ × ℝ := joinInrAffine
  have hi₁ : (fun x : E₁ ↦ (x, (0 : E₂), (0 : ℝ))) '' convexHull ℝ (S₁ : Set E₁) =
      convexHull ℝ (i₁ '' (S₁ : Set E₁)) := i₁.image_convexHull _
  have hi₂ : (fun y : E₂ ↦ ((0 : E₁), y, (1 : ℝ))) '' convexHull ℝ (S₂ : Set E₂) =
      convexHull ℝ (i₂ '' (S₂ : Set E₂)) := i₂.image_convexHull _
  refine isPolytope_iff.mpr ⟨S₁.image i₁ ∪ S₂.image i₂, ?_⟩
  rw [polytopeJoin_def, hi₁, hi₂, union_comm, convexHull_union_convexHull, union_comm,
    convexHull_union_convexHull, Finset.coe_union, Finset.coe_image, Finset.coe_image]

/-- Explicit horizontal-slice characterization of `Convex.polytopeJoin` for nonempty convex sets
$P_1 \subseteq E_1$ and $P_2 \subseteq E_2$. -/
theorem mem_polytopeJoin_iff_of_convex {P₁ : Set E₁} {P₂ : Set E₂}
    (h₁ : Convex ℝ P₁) (h₁ne : P₁.Nonempty) (h₂ : Convex ℝ P₂) (h₂ne : P₂.Nonempty)
    {z : E₁ × E₂ × ℝ} : z ∈ polytopeJoin P₁ P₂ ↔
      ∃ s ∈ Icc (0 : ℝ) 1, z.2.2 = s ∧ z.1 ∈ (1 - s) • P₁ ∧ z.2.1 ∈ s • P₂ := by
  let M : Set (E₁ × E₂ × ℝ) :=
    {w | ∃ s ∈ Icc (0 : ℝ) 1, w.2.2 = s ∧ w.1 ∈ (1 - s) • P₁ ∧ w.2.1 ∈ s • P₂}
  suffices hEq : polytopeJoin P₁ P₂ = M by rw [hEq]; rfl
  obtain ⟨x₀, hx₀⟩ := h₁ne; obtain ⟨y₀, hy₀⟩ := h₂ne
  have hsub1 : (fun x ↦ (x, (0 : E₂), (0 : ℝ))) '' P₁ ∪
      (fun y ↦ ((0 : E₁), y, (1 : ℝ))) '' P₂ ⊆ M := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl, ⟨x, hx, by simp⟩, ⟨y₀, hy₀, by simp⟩⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl, ⟨x₀, hx₀, by simp⟩, ⟨y, hy, by simp⟩⟩
  have hconvM : Convex ℝ M := by
    rintro ⟨u₁, u₂, s⟩ ⟨_, ⟨hs0, hs1⟩, rfl, hux, huy⟩
      ⟨v₁, v₂, t⟩ ⟨_, ⟨ht0, ht1⟩, rfl, hvx, hvy⟩ a b ha hb hab
    dsimp only at hs0 hs1 hux huy ht0 ht1 hvx hvy
    refine ⟨a * s + b * t, ⟨by positivity, by nlinarith⟩, rfl, ?_,
      combo_mem_smul_of_convex h₂ hs0 ht0 ha hb huy hvy⟩
    have h1c : 1 - (a * s + b * t) = a * (1 - s) + b * (1 - t) := by linear_combination -hab
    change a • u₁ + b • v₁ ∈ (1 - (a * s + b * t)) • P₁; rw [h1c]
    exact combo_mem_smul_of_convex h₁ (sub_nonneg.mpr hs1) (sub_nonneg.mpr ht1) ha hb hux hvx
  refine Subset.antisymm (convexHull_min hsub1 hconvM) ?_
  rintro ⟨w₁, w₂, s⟩ ⟨_, ⟨hs0, hs1⟩, rfl, ⟨x, hx, hwx⟩, ⟨y, hy, hwy⟩⟩
  have hKconv : Convex ℝ (polytopeJoin P₁ P₂) := convex_convexHull ℝ _
  have hcomb := hKconv (subset_convexHull ℝ _ (Or.inl ⟨x, hx, rfl⟩))
    (subset_convexHull ℝ _ (Or.inr ⟨y, hy, rfl⟩)) (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
  have heq : (1 - s) • (x, (0 : E₂), (0 : ℝ)) + s • ((0 : E₁), y, (1 : ℝ)) = (w₁, w₂, s) := by
    ext <;> simp [hwx, hwy]
  rwa [heq] at hcomb

private lemma summand_subset_polytopeJoin {P₁ : Set E₁} {P₂ : Set E₂}
    (h₁ : Convex ℝ P₁) (h₁ne : P₁.Nonempty) (h₂ : Convex ℝ P₂) (h₂ne : P₂.Nonempty)
    {A B : Set (E₁ × E₂ × ℝ)} (hsum : polytopeJoin P₁ P₂ = A + B)
    {a_min a_max b_min b_max : E₁ × E₂ × ℝ}
    (ha_min : a_min ∈ A) (ha_lo : ∀ a ∈ A, a_min.2.2 ≤ a.2.2)
    (ha_max : a_max ∈ A) (ha_hi : ∀ a ∈ A, a.2.2 ≤ a_max.2.2)
    (hb_min : b_min ∈ B) (hb_lo : ∀ b ∈ B, b_min.2.2 ≤ b.2.2)
    (hb_max : b_max ∈ B) (hb_hi : ∀ b ∈ B, b.2.2 ≤ b_max.2.2) :
    a_min.2.2 + b_min.2.2 = 0 ∧ a_max.2.2 + b_max.2.2 = 1 ∧
      b_min.2.1 = -a_min.2.1 ∧ b_max.1 = -a_max.1 ∧
      A ⊆ (a_max.1, a_min.2.1, a_min.2.2) +ᵥ (a_max.2.2 - a_min.2.2) • polytopeJoin P₁ P₂ := by
  obtain ⟨x₀, hx₀⟩ := h₁ne; obtain ⟨y₀, hy₀⟩ := h₂ne
  have hx₀K : (x₀, (0 : E₂), (0 : ℝ)) ∈ polytopeJoin P₁ P₂ :=
    subset_convexHull ℝ _ (Or.inl ⟨x₀, hx₀, rfl⟩)
  have hy₀K : ((0 : E₁), y₀, (1 : ℝ)) ∈ polytopeJoin P₁ P₂ :=
    subset_convexHull ℝ _ (Or.inr ⟨y₀, hy₀, rfl⟩)
  have hmem (z : E₁ × E₂ × ℝ) (hz : z ∈ A + B) :=
    (mem_polytopeJoin_iff_of_convex h₁ ⟨x₀, hx₀⟩ h₂ ⟨y₀, hy₀⟩).mp (hsum.symm ▸ hz)
  have hmin_sum : a_min.2.2 + b_min.2.2 = 0 := by
    obtain ⟨s, ⟨hs0, _⟩, hs_eq, -⟩ := hmem _ (add_mem_add ha_min hb_min)
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Set.mem_add.mp (hsum ▸ hx₀K)
    have h3 : a₀.2.2 + b₀.2.2 = 0 := by simpa using congrArg (fun z ↦ z.2.2) hab₀
    change a_min.2.2 + b_min.2.2 = s at hs_eq; linarith [ha_lo a₀ ha₀, hb_lo b₀ hb₀]
  have hmax_sum : a_max.2.2 + b_max.2.2 = 1 := by
    obtain ⟨s, ⟨_, hs1⟩, hs_eq, -⟩ := hmem _ (add_mem_add ha_max hb_max)
    obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := Set.mem_add.mp (hsum ▸ hy₀K)
    have h3 : a₁.2.2 + b₁.2.2 = 1 := by simpa using congrArg (fun z ↦ z.2.2) hab₁
    change a_max.2.2 + b_max.2.2 = s at hs_eq; linarith [ha_hi a₁ ha₁, hb_hi b₁ hb₁]
  have hb_min_2 : b_min.2.1 = -a_min.2.1 := by
    obtain ⟨s, _, hs_eq, _, h2⟩ := hmem _ (add_mem_add ha_min hb_min)
    have hs0 : s = 0 := by change a_min.2.2 + b_min.2.2 = s at hs_eq; linarith
    rw [hs0, zero_smul_set ⟨y₀, hy₀⟩, Set.mem_zero] at h2; exact eq_neg_of_add_eq_zero_right h2
  have hb_max_1 : b_max.1 = -a_max.1 := by
    obtain ⟨s, _, hs_eq, h1, _⟩ := hmem _ (add_mem_add ha_max hb_max)
    have hs1 : 1 - s = 0 := by change a_max.2.2 + b_max.2.2 = s at hs_eq; linarith
    rw [hs1, zero_smul_set ⟨x₀, hx₀⟩, Set.mem_zero] at h1; exact eq_neg_of_add_eq_zero_right h1
  refine ⟨hmin_sum, hmax_sum, hb_min_2, hb_max_1, fun a ha ↦ ?_⟩
  let u : E₁ × E₂ × ℝ := (a_max.1, a_min.2.1, a_min.2.2); let c : ℝ := a_max.2.2 - a_min.2.2
  have ha1 : a.1 - u.1 ∈ (a_max.2.2 - a.2.2) • P₁ := by
    obtain ⟨s, _, hs, h1, _⟩ := hmem _ (add_mem_add ha hb_max)
    have hs' : 1 - s = a_max.2.2 - a.2.2 := by change a.2.2 + b_max.2.2 = s at hs; linarith
    change a.1 + b_max.1 ∈ _ at h1; rwa [hs', hb_max_1, ← sub_eq_add_neg] at h1
  have ha2 : a.2.1 - u.2.1 ∈ (a.2.2 - a_min.2.2) • P₂ := by
    obtain ⟨s, _, hs, _, h2⟩ := hmem _ (add_mem_add ha hb_min)
    have hs' : s = a.2.2 - a_min.2.2 := by change a.2.2 + b_min.2.2 = s at hs; linarith
    change a.2.1 + b_min.2.1 ∈ _ at h2; rwa [hs', hb_min_2, ← sub_eq_add_neg] at h2
  rcases (show 0 ≤ c from sub_nonneg.mpr (ha_lo a_max ha_max)).eq_or_lt with hc0 | hc_pos
  · have ht : a.2.2 - a_min.2.2 = 0 := by linarith [ha_lo a ha, ha_hi a ha]
    have ht' : a_max.2.2 - a.2.2 = 0 := by linarith
    rw [ht', zero_smul_set ⟨x₀, hx₀⟩, Set.mem_zero] at ha1
    rw [ht, zero_smul_set ⟨y₀, hy₀⟩, Set.mem_zero] at ha2
    have hau : a = u :=
      Prod.ext (sub_eq_zero.mp ha1) (Prod.ext (sub_eq_zero.mp ha2) (sub_eq_zero.mp ht))
    change a ∈ u +ᵥ c • polytopeJoin P₁ P₂
    rw [← hc0, zero_smul_set ⟨(x₀, 0, 0), hx₀K⟩, zero_set_eq_singleton, vadd_set_singleton,
      vadd_eq_add, add_zero, hau]; exact mem_singleton u
  · let s : ℝ := (a.2.2 - a_min.2.2) / c; let z : E₁ × E₂ × ℝ := c⁻¹ • (a - u)
    have hz : z ∈ polytopeJoin P₁ P₂ := by
      refine (mem_polytopeJoin_iff_of_convex h₁ ⟨x₀, hx₀⟩ h₂ ⟨y₀, hy₀⟩).mpr
        ⟨s, ⟨div_nonneg (sub_nonneg.mpr (ha_lo a ha)) hc_pos.le,
          (div_le_one hc_pos).mpr (sub_le_sub_right (ha_hi a ha) _)⟩,
          by simp [z, u, s, div_eq_inv_mul], ?_, ?_⟩
      · obtain ⟨p₁, hp₁, hp₁_eq⟩ := ha1; dsimp only at hp₁_eq
        have h1s : 1 - s = c⁻¹ * (a_max.2.2 - a.2.2) := by
          rw [show 1 - s = (c - (a.2.2 - a_min.2.2)) / c from one_sub_div hc_pos.ne',
            div_eq_inv_mul]; dsimp [c]; ring
        refine ⟨p₁, hp₁, ?_⟩; dsimp only [z]; rw [h1s, mul_smul, hp₁_eq]; rfl
      · obtain ⟨p₂, hp₂, hp₂_eq⟩ := ha2; dsimp only at hp₂_eq
        refine ⟨p₂, hp₂, ?_⟩; dsimp only [z]
        rw [show s = c⁻¹ * (a.2.2 - a_min.2.2) from div_eq_inv_mul _ _, mul_smul, hp₂_eq]; rfl
    refine ⟨c • z, ⟨z, hz, rfl⟩, ?_⟩; dsimp only [z]; change u + c • (c⁻¹ • (a - u)) = a
    rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul, add_sub_cancel]
end Module

section Normed
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- McMullen's join indecomposability theorem: the polytope join of any two nonempty convex
polytopes $P_1 \subseteq E_1$ and $P_2 \subseteq E_2$ is Minkowski indecomposable. -/
theorem isMinkowskiIndecomposable_polytopeJoin {P₁ : Set E₁} {P₂ : Set E₂}
    (h₁ : IsPolytope P₁) (h₁ne : P₁.Nonempty) (h₂ : IsPolytope P₂) (h₂ne : P₂.Nonempty) :
    IsMinkowskiIndecomposable (polytopeJoin P₁ P₂) := by
  have hK_poly : IsPolytope (polytopeJoin P₁ P₂) := h₁.polytopeJoin h₂; obtain ⟨x₀, hx₀⟩ := h₁ne
  have hKne : (polytopeJoin P₁ P₂).Nonempty :=
    ⟨(x₀, 0, 0), subset_convexHull ℝ _ (Or.inl ⟨x₀, hx₀, rfl⟩)⟩
  refine isMinkowskiIndecomposable_iff_forall.mpr ⟨hK_poly, fun Q R hQ hR hsum ↦ ?_⟩
  obtain ⟨_, q_i, hq_i, r_i, hr_i, -⟩ := (hsum ▸ hKne : (Q + R).Nonempty)
  have hcont : Continuous fun z : E₁ × E₂ × ℝ ↦ z.2.2 := continuous_snd.comp continuous_snd
  obtain ⟨q_min, hq_min, hq_lo⟩ := hQ.isCompact.exists_isMinOn ⟨q_i, hq_i⟩ hcont.continuousOn
  obtain ⟨q_max, hq_max, hq_hi⟩ := hQ.isCompact.exists_isMaxOn ⟨q_i, hq_i⟩ hcont.continuousOn
  obtain ⟨r_min, hr_min, hr_lo⟩ := hR.isCompact.exists_isMinOn ⟨r_i, hr_i⟩ hcont.continuousOn
  obtain ⟨r_max, hr_max, hr_hi⟩ := hR.isCompact.exists_isMaxOn ⟨r_i, hr_i⟩ hcont.continuousOn
  obtain ⟨hmin_sum, hmax_sum, hr_min_2, hr_max_1, hQ_sub⟩ := summand_subset_polytopeJoin
    h₁.convex ⟨x₀, hx₀⟩ h₂.convex h₂ne hsum hq_min hq_lo hq_max hq_hi hr_min hr_lo hr_max hr_hi
  obtain ⟨-, -, -, -, hR_sub⟩ := summand_subset_polytopeJoin h₁.convex ⟨x₀, hx₀⟩ h₂.convex h₂ne
    (hsum.trans (add_comm Q R)) hr_min hr_lo hr_max hr_hi hq_min hq_lo hq_max hq_hi
  let u : E₁ × E₂ × ℝ := (q_max.1, q_min.2.1, q_min.2.2)
  let lam : ℝ := q_max.2.2 - q_min.2.2; let mu : ℝ := r_max.2.2 - r_min.2.2
  have hlam : 0 ≤ lam := sub_nonneg.mpr (hq_lo hq_max)
  have hmu : 0 ≤ mu := sub_nonneg.mpr (hr_lo hr_max)
  have hlam_mu : lam + mu = 1 := by dsimp [lam, mu]; linarith
  rw [show (r_max.1, r_min.2.1, r_min.2.2) = -u from
    Prod.ext hr_max_1 (Prod.ext hr_min_2 (eq_neg_of_add_eq_zero_right hmin_sum))] at hR_sub
  have hAB_set : (u +ᵥ lam • polytopeJoin P₁ P₂) + ((-u) +ᵥ mu • polytopeJoin P₁ P₂) =
      polytopeJoin P₁ P₂ := by
    rw [vadd_add_vadd, add_neg_cancel, zero_vadd, ← hK_poly.convex.add_smul hlam hmu, hlam_mu,
      one_smul]
  have hvadd (v : E₁ × E₂ × ℝ) (c : ℝ) :=
    isPolytope_vadd v (hK_poly.image_linearMap (c • LinearMap.id))
  obtain ⟨hQ_eq, hR_eq⟩ := eq_of_subset_of_add_eq_add
    hQ.convex hQ.isCompact ⟨q_i, hq_i⟩ hR.convex hR.isCompact ⟨r_i, hr_i⟩
    (hvadd u lam).convex (hvadd u lam).isCompact
    (hvadd (-u) mu).convex (hvadd (-u) mu).isCompact hQ_sub hR_sub (hsum.symm.trans hAB_set.symm)
  by_cases hlam_pos : 0 < lam
  · exact Or.inl (isHomotheticSet_iff.mpr ⟨u, lam, hlam_pos, hQ_eq⟩).symm
  · exact Or.inr (isHomotheticSet_iff.mpr ⟨-u, mu, by linarith, hR_eq⟩).symm
end Normed
end PolytopeJoin

/-! ### 5. Indecomposability of simplices, segments, and concrete benchmarks -/

section SimplicesAndBenchmarks
theorem isMinkowskiIndecomposable_empty {E : Type*} [AddCommGroup E] [Module ℝ E] :
    IsMinkowskiIndecomposable (∅ : Set E) := by
  refine isMinkowskiIndecomposable_iff_forall.mpr ⟨isPolytope_empty, fun Q R _ _ hsum ↦ ?_⟩
  rcases eq_empty_or_nonempty Q with rfl | ⟨q, hq⟩
  · exact Or.inl (isHomotheticSet_refl ∅)
  · rcases eq_empty_or_nonempty R with rfl | ⟨r, hr⟩
    · exact Or.inr (isHomotheticSet_refl ∅)
    · exact False.elim (notMem_empty (q + r) (hsum ▸ add_mem_add hq hr))

theorem isMinkowskiIndecomposable_singleton {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    IsMinkowskiIndecomposable ({x} : Set E) := by
  refine isMinkowskiIndecomposable_iff_forall.mpr ⟨isPolytope_singleton x, fun Q R _ _ hsum ↦ ?_⟩
  obtain ⟨q₀, hq₀, r₀, hr₀, hqr₀⟩ := Set.mem_add.mp (hsum ▸ mem_singleton x)
  have hQ : Q = (q₀ - x) +ᵥ (1 : ℝ) • ({x} : Set E) := by
    rw [one_smul, vadd_set_singleton, vadd_eq_add, sub_add_cancel]
    exact Subset.antisymm (fun q hq ↦ mem_singleton_iff.mpr
      (add_right_cancel ((mem_singleton_iff.mp (hsum ▸ add_mem_add hq hr₀)).trans hqr₀.symm)))
      (singleton_subset_iff.mpr hq₀)
  exact Or.inl (isHomotheticSet_iff.mpr ⟨q₀ - x, 1, one_pos, hQ⟩).symm

private def stdCoordSimplex (k : ℕ) : Set (Fin k → ℝ) :=
  convexHull ℝ (insert 0 (Set.range fun i : Fin k ↦ Pi.single i (1 : ℝ)))

private lemma isPolytope_stdCoordSimplex (k : ℕ) : IsPolytope (stdCoordSimplex k) := by
  classical
  let S : Finset (Fin k → ℝ) := insert 0 (Finset.univ.image fun i : Fin k ↦ Pi.single i (1 : ℝ))
  exact isPolytope_iff.mpr ⟨S, by rw [stdCoordSimplex]; congr 1; ext x; simp [S]⟩

private def joinToCoordLinearEquiv (k : ℕ) :
    ((Fin 0 → ℝ) × (Fin k → ℝ) × ℝ) ≃ₗ[ℝ] (Fin (k + 1) → ℝ) where
  toFun p := Fin.cons (p.2.2 - ∑ j : Fin k, p.2.1 j) p.2.1
  map_add' p q := by
    ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
    simp only [Fin.cons_zero, Pi.add_apply, Prod.snd_add, Prod.fst_add, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
    simp only [Fin.cons_zero, Pi.smul_apply, Prod.smul_snd, Prod.smul_fst, smul_eq_mul,
      RingHom.id_apply, ← Finset.mul_sum]; ring
  invFun z := (0, Fin.tail z, z 0 + ∑ j : Fin k, z j.succ)
  left_inv p := Prod.ext (Subsingleton.elim _ _)
    (Prod.ext rfl (by simp only [Fin.cons_zero, Fin.cons_succ]; ring))
  right_inv z := by ext i; exact Fin.cases (by simp [Fin.tail]) (fun _ ↦ rfl) i

private lemma isMinkowskiIndecomposable_stdCoordSimplex :
    ∀ k : ℕ, IsMinkowskiIndecomposable (stdCoordSimplex k)
  | 0 => by
    have h0 : stdCoordSimplex 0 = {(0 : Fin 0 → ℝ)} := by
      rw [stdCoordSimplex, show Set.range (fun i : Fin 0 ↦ Pi.single i (1 : ℝ)) = ∅ from
        eq_empty_of_forall_notMem fun _ ⟨i, _⟩ ↦ i.elim0, insert_empty_eq, convexHull_singleton]
    exact h0 ▸ isMinkowskiIndecomposable_singleton 0
  | k + 1 => by
    have hjoin := isMinkowskiIndecomposable_polytopeJoin
      (isPolytope_singleton (0 : Fin 0 → ℝ)) (singleton_nonempty 0)
      (isPolytope_stdCoordSimplex k) ⟨0, subset_convexHull ℝ _ (mem_insert 0 _)⟩
    let φ := joinToCoordLinearEquiv k
    let i₂ : (Fin k → ℝ) →ᵃ[ℝ] (Fin 0 → ℝ) × (Fin k → ℝ) × ℝ := joinInrAffine
    have h0 : φ ((0 : Fin 0 → ℝ), (0 : Fin k → ℝ), (1 : ℝ)) = Pi.single 0 1 := by
      ext m; exact Fin.cases (by simp [φ, joinToCoordLinearEquiv])
        (fun _ ↦ by simp [φ, joinToCoordLinearEquiv]) m
    have hs (j : Fin k) : φ ((0 : Fin 0 → ℝ), Pi.single j 1, (1 : ℝ)) = Pi.single j.succ 1 := by
      ext m; exact Fin.cases (by simp [φ, joinToCoordLinearEquiv])
        (fun _ ↦ by simp [φ, joinToCoordLinearEquiv, Pi.single_apply]) m
    have himg : φ '' polytopeJoin ({(0 : Fin 0 → ℝ)} : Set (Fin 0 → ℝ)) (stdCoordSimplex k) =
        stdCoordSimplex (k + 1) := by
      have h1 : (fun y : Fin k → ℝ ↦ ((0 : Fin 0 → ℝ), y, (1 : ℝ))) '' stdCoordSimplex k =
          convexHull ℝ (i₂ '' insert 0 (Set.range fun j : Fin k ↦ Pi.single j (1 : ℝ))) :=
        i₂.image_convexHull _
      have hφ := φ.toLinearMap.image_convexHull
        ({((0 : Fin 0 → ℝ), (0 : Fin k → ℝ), (0 : ℝ))} ∪
          i₂ '' insert 0 (Set.range fun j : Fin k ↦ Pi.single j (1 : ℝ)))
      rw [polytopeJoin_def, image_singleton, h1, convexHull_union_convexHull]
      change (φ.toLinearMap : _ → _) '' _ = _; rw [hφ, stdCoordSimplex]; congr 1; ext z
      simp only [LinearEquiv.coe_coe, mem_image, mem_union, mem_singleton_iff, mem_insert_iff,
        Set.mem_range]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with ⟨w, rfl | ⟨y, rfl | ⟨j, rfl⟩, rfl⟩, rfl⟩
        · exact Or.inl (map_zero φ)
        · exact Or.inr ⟨0, h0.symm⟩
        · exact Or.inr ⟨j.succ, (hs j).symm⟩
      · rcases h with rfl | ⟨m, rfl⟩
        · exact ⟨(0, 0, 0), Or.inl rfl, map_zero φ⟩
        · exact Fin.cases ⟨i₂ 0, Or.inr ⟨0, Or.inl rfl, rfl⟩, h0⟩
            (fun j ↦ ⟨i₂ (Pi.single j 1), Or.inr ⟨Pi.single j 1, Or.inr ⟨j, rfl⟩, rfl⟩, hs j⟩) m
    exact himg ▸ (isMinkowskiIndecomposable_image_linearEquiv_iff φ _).mpr hjoin

private lemma isMinkowskiIndecomposable_image_subtype {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) {S : Set W} (hS : IsMinkowskiIndecomposable S) :
    IsMinkowskiIndecomposable (W.subtype '' S) := by
  rcases eq_empty_or_nonempty S with rfl | hSne
  · rw [image_empty]; exact isMinkowskiIndecomposable_empty
  obtain ⟨W', hW'⟩ := W.exists_isCompl; let p : E →ₗ[ℝ] W := W.projectionOnto W' hW'
  have hp (w : W) : p (W.subtype w) = w := Submodule.projectionOnto_apply_left hW' w
  refine isMinkowskiIndecomposable_iff_forall.mpr
    ⟨hS.isPolytope.image_linearMap W.subtype, fun Q R hQ hR hsum ↦ ?_⟩
  obtain ⟨_, q₀, hq₀, r₀, hr₀, -⟩ := (hsum ▸ hSne.image W.subtype : (Q + R).Nonempty)
  obtain ⟨w₀, _, hw₀⟩ := (hsum.symm ▸ add_mem_add hq₀ hr₀ : q₀ + r₀ ∈ W.subtype '' S)
  change (w₀ : E) = q₀ + r₀ at hw₀
  let Q₀ : Set E := (-q₀) +ᵥ Q; let R₀ : Set E := (-r₀) +ᵥ R
  have hQR₀ : Q₀ + R₀ = (-(q₀ + r₀)) +ᵥ (W.subtype '' S) := by
    dsimp only [Q₀, R₀]; rw [vadd_add_vadd, show -q₀ + -r₀ = -(q₀ + r₀) by abel, hsum]
  have hsum₀ : (W.subtype : W → E) '' ((-w₀) +ᵥ S) = Q₀ + R₀ := by
    rw [hQR₀]; ext x; simp only [Submodule.coe_subtype, mem_image, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, h⟩ ↦ ⟨s, ⟨s, hs, rfl⟩, by
        simpa only [Submodule.coe_add, Submodule.coe_neg, hw₀] using h⟩,
      fun ⟨_, ⟨s, hs, rfl⟩, h⟩ ↦ ⟨-w₀ + s, ⟨s, hs, rfl⟩, by
        simpa only [Submodule.coe_add, Submodule.coe_neg, hw₀] using h⟩⟩
  have hsec {T : Set E} (hTW : T ⊆ (W : Set E)) : (W.subtype : W → E) '' (p '' T) = T := by
    ext x; simp only [mem_image, Submodule.coe_subtype]
    refine ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ?_, fun hx ↦ ⟨p x, ⟨x, hx, rfl⟩, ?_⟩⟩
    · have hy' : (p y : E) = y := congrArg Subtype.val (hp ⟨y, hTW hy⟩); rwa [← h, hy']
    · exact congrArg Subtype.val (hp ⟨x, hTW hx⟩)
  have hQ₀W : Q₀ ⊆ (W : Set E) := fun q hq ↦ by
    obtain ⟨w, _, hw⟩ := hsum₀.symm ▸ add_mem_add hq (⟨r₀, hr₀, neg_add_cancel r₀⟩ : (0 : E) ∈ R₀)
    rw [add_zero] at hw; exact hw ▸ w.2
  have hR₀W : R₀ ⊆ (W : Set E) := fun r hr ↦ by
    obtain ⟨w, _, hw⟩ := hsum₀.symm ▸ add_mem_add (⟨q₀, hq₀, neg_add_cancel q₀⟩ : (0 : E) ∈ Q₀) hr
    rw [zero_add] at hw; exact hw ▸ w.2
  have hsumW : (-w₀) +ᵥ S = p '' Q₀ + p '' R₀ := by
    have himg := congrArg (fun T ↦ (p : E → W) '' T) hsum₀
    rwa [← image_comp, show (p : E → W) ∘ W.subtype = id from funext hp, image_id,
      Set.image_add p] at himg
  have hpush {T : Set E} (hTW : T ⊆ (W : Set E))
      (h : IsHomotheticSet (p '' T) ((-w₀) +ᵥ S)) :
      IsHomotheticSet T (-(q₀ + r₀) +ᵥ (W.subtype '' S)) := by
    have h' := h.image_affineMap W.subtype.toAffineMap
    change IsHomotheticSet ((W.subtype : W → E) '' (p '' T)) _ at h'
    rwa [hsec hTW, show W.subtype.toAffineMap '' ((-w₀) +ᵥ S) = _ from hsum₀.trans hQR₀] at h'
  rcases ((isMinkowskiIndecomposable_vadd_iff (-w₀) S).mpr hS).isHomotheticSet_or_isHomotheticSet
    ((isPolytope_vadd (-q₀) hQ).image_linearMap p)
    ((isPolytope_vadd (-r₀) hR).image_linearMap p) hsumW with h1 | h2
  · exact Or.inl ((isHomotheticSet_vadd_right _ Q _).mp
      ((isHomotheticSet_vadd_left (-q₀) Q _).mp (hpush hQ₀W h1)))
  · exact Or.inr ((isHomotheticSet_vadd_right _ R _).mp
      ((isHomotheticSet_vadd_left (-r₀) R _).mp (hpush hR₀W h2)))

/-- Every closed $k$-simplex `s.closedSimplex` in a real vector space is Minkowski
indecomposable. -/
theorem isMinkowskiIndecomposable_closedSimplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {k : ℕ} (s : Affine.Simplex ℝ E k) : IsMinkowskiIndecomposable s.closedSimplex := by
  let v : Fin k → E := fun j ↦ s.points j.succ - s.points 0
  have hlin : LinearIndependent ℝ v :=
    ((affineIndependent_iff_linearIndependent_vsub ℝ s.points 0).mp s.independent).comp
      (fun j : Fin k ↦ ⟨j.succ, Fin.succ_ne_zero j⟩)
      fun _ _ h ↦ Fin.succ_injective _ (Subtype.ext_iff.mp h)
  let L : (Fin k → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ v
  let e : (Fin k → ℝ) ≃ₗ[ℝ] LinearMap.range L :=
    LinearEquiv.ofInjective L hlin.fintypeLinearCombination_injective
  have hSE := isMinkowskiIndecomposable_image_subtype (LinearMap.range L)
    ((isMinkowskiIndecomposable_image_linearEquiv_iff e _).mpr
      (isMinkowskiIndecomposable_stdCoordSimplex k))
  have hcomp : ((LinearMap.range L).subtype : LinearMap.range L → E) ''
      ((e : (Fin k → ℝ) → LinearMap.range L) '' stdCoordSimplex k) = L '' stdCoordSimplex k := by
    rw [← image_comp]; rfl
  have himg_eq : L '' stdCoordSimplex k = (-s.points 0) +ᵥ s.closedSimplex := by
    rw [stdCoordSimplex, L.image_convexHull, Affine.Simplex.closedSimplex_def, ← convexHull_vadd]
    congr 1; ext x
    simp only [mem_image, mem_insert_iff, Set.mem_range, mem_vadd_set, vadd_eq_add]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
      · exact ⟨s.points 0, ⟨0, rfl⟩, by simp⟩
      · exact ⟨s.points j.succ, ⟨j.succ, rfl⟩, by simp [L, v]; abel⟩
    · rcases h with ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Fin.cases ⟨0, Or.inl rfl, by simp⟩
        (fun j ↦ ⟨Pi.single j 1, Or.inr ⟨j, rfl⟩, by simp [L, v]; abel⟩) i
  rwa [hcomp, himg_eq, isMinkowskiIndecomposable_vadd_iff] at hSE

theorem IsSimplex.isMinkowskiIndecomposable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : IsSimplex K) : IsMinkowskiIndecomposable K := by
  obtain ⟨_, s, rfl⟩ := isSimplex_iff.mp hK; exact isMinkowskiIndecomposable_closedSimplex s

theorem isMinkowskiIndecomposable_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y : E) : IsMinkowskiIndecomposable (segment ℝ x y) := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [segment_same]; exact isMinkowskiIndecomposable_singleton x
  · let s : Affine.Simplex ℝ E 1 := ⟨![x, y], affineIndependent_of_ne ℝ hxy⟩
    have hs : s.closedSimplex = segment ℝ x y := by
      rw [Affine.Simplex.closedSimplex_def,
        show Set.range s.points = {x, y} by simp [s, Matrix.range_cons, Matrix.range_empty,
          Set.pair_comm], convexHull_pair]
    exact hs ▸ isMinkowskiIndecomposable_closedSimplex s

theorem isMinkowskiIndecomposable_fullSimplex (n : ℕ) :
    IsMinkowskiIndecomposable (TauCeti.fullSimplex n) :=
  IsSimplex.isMinkowskiIndecomposable
    (Affine.Simplex.stdEuclideanSimplex_closedSimplex n ▸ isSimplex_stdEuclideanSimplex n)

/-- The planar unit square $[0, 1] \times [0, 1] \subseteq \mathbb{R} \times \mathbb{R}$ is
Minkowski decomposable as the sum of its horizontal and vertical unit edges. -/
theorem isMinkowskiDecomposable_unitSquare :
    IsMinkowskiDecomposable (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  let Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}
  let R : Set (ℝ × ℝ) := {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1
  have hQ_poly : IsPolytope Q := (show LinearMap.inl ℝ ℝ ℝ '' segment ℝ (0 : ℝ) 1 = Q by
    rw [segment_eq_Icc zero_le_one]; ext ⟨a, b⟩; simp [Q, eq_comm]) ▸
    (isPolytope_segment 0 1).image_linearMap _
  have hR_poly : IsPolytope R := (show LinearMap.inr ℝ ℝ ℝ '' segment ℝ (0 : ℝ) 1 = R by
    rw [segment_eq_Icc zero_le_one]; ext ⟨a, b⟩; simp [R, eq_comm, and_comm]) ▸
    (isPolytope_segment 0 1).image_linearMap _
  have hsum : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 = Q + R := Set.ext fun ⟨a, b⟩ ↦ by
    simp only [Q, R, mem_prod, mem_add, mem_singleton_iff, Prod.exists, Prod.mk_add_mk,
      Prod.mk_inj]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨a, 0, ⟨ha, rfl⟩, 0, b, ⟨rfl, hb⟩, add_zero a, zero_add b⟩,
      fun ⟨a₁, _, ⟨ha₁, rfl⟩, _, b₂, ⟨rfl, hb₂⟩, ha, hb⟩ ↦ by
        rw [add_zero] at ha; rw [zero_add] at hb; exact ⟨ha ▸ ha₁, hb ▸ hb₂⟩⟩
  refine isMinkowskiDecomposable_iff.mpr
    ⟨hsum ▸ hQ_poly.add hR_poly, Q, R, hQ_poly, hR_poly, hsum, ?_, ?_⟩
  · rintro ⟨v, r, _, hP_eq⟩
    obtain ⟨_, ⟨⟨_, _⟩, ⟨_, rfl⟩, rfl⟩, h1⟩ :=
      (hP_eq ▸ ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩ : ((0 : ℝ), (0 : ℝ)) ∈ v +ᵥ r • Q)
    obtain ⟨_, ⟨⟨_, _⟩, ⟨_, rfl⟩, rfl⟩, h2⟩ :=
      (hP_eq ▸ ⟨⟨le_rfl, zero_le_one⟩, zero_le_one, le_rfl⟩ : ((0 : ℝ), (1 : ℝ)) ∈ v +ᵥ r • Q)
    linarith [show v.2 = 0 by simpa [vadd_eq_add] using congrArg Prod.snd h1,
      show v.2 = 1 by simpa [vadd_eq_add] using congrArg Prod.snd h2]
  · rintro ⟨v, r, _, hP_eq⟩
    obtain ⟨_, ⟨⟨_, _⟩, ⟨rfl, _⟩, rfl⟩, h1⟩ :=
      (hP_eq ▸ ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩ : ((0 : ℝ), (0 : ℝ)) ∈ v +ᵥ r • R)
    obtain ⟨_, ⟨⟨_, _⟩, ⟨rfl, _⟩, rfl⟩, h2⟩ :=
      (hP_eq ▸ ⟨⟨zero_le_one, le_rfl⟩, le_rfl, zero_le_one⟩ : ((1 : ℝ), (0 : ℝ)) ∈ v +ᵥ r • R)
    linarith [show v.1 = 0 by simpa [vadd_eq_add] using congrArg Prod.fst h1,
      show v.1 = 1 by simpa [vadd_eq_add] using congrArg Prod.fst h2]
end SimplicesAndBenchmarks

end Convex
