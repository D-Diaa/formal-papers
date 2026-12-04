module

public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Ryll--Nardzewski Fixed-Point Theorem and Invariant-Complement Decomposition

This module proves the Ryll--Nardzewski fixed-point theorem for isometric affine group actions on
weakly compact convex subsets of real normed spaces (via the Namioka--Asplund Baire-category and
weak-slice proof), deduces the bounded-orbit fixed-point theorem on reflexive real normed spaces,
and develops the contragredient linear isometric representation and canonical invariant-complement
decomposition for linear isometric group representations on reflexive spaces.

## Main declarations

* `NormedSpace.ryllNardzewski_fixedPoint`: every isometric affine group action preserving a
  nonempty weakly compact convex subset of a real normed space has a common fixed point in the set.
* `NormedSpace.exists_fixedPoint_mem_closure_convexHull_orbit_of_reflexive`,
  `NormedSpace.exists_fixedPoint_of_bounded_orbit_reflexive`: bounded-orbit fixed-point theorems
  for isometric affine group actions on reflexive real normed spaces.
* `NormedSpace.dualLinearIsometryRep`: the contragredient linear isometric representation
  `G →* (StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ E)` associated with `π : G →* (E ≃ₗᵢ[ℝ] E)`.
* `NormedSpace.invariantSubmodule`, `NormedSpace.complementSubmodule`: the closed `G`-invariant
  subspace of fixed vectors and its canonical preannihilator complement, together with the
  Hahn--Banach characterization `NormedSpace.complementSubmodule_eq_closure_span_sub`.
* `NormedSpace.isCompl_invariantSubmodule_complementSubmodule`: canonical direct-sum decomposition
  `IsCompl (invariantSubmodule π) (complementSubmodule π)` on reflexive real normed spaces.
* `NormedSpace.invariantProj`: the canonical continuous `G`-equivariant linear projection onto
  `invariantSubmodule π` with kernel `complementSubmodule π` and operator norm at most `1`.
* `NormedSpace.signLinearIsometryRep` and concrete non-vacuity witnesses on `ℝ`.
-/

public section

open Bornology Function Metric Set Topology

namespace NormedSpace

/-! ### Private auxiliary lemmas for the Namioka--Asplund proof -/

section Auxiliary

private lemma isCompact_convexJoin_real {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
    {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (convexJoin ℝ A B) := by
  let f : ℝ × (X × X) → X := fun p ↦ (1 - p.1) • p.2.1 + p.1 • p.2.2
  have hEq : convexJoin ℝ A B = f '' ((Icc (0 : ℝ) 1) ×ˢ (A ×ˢ B)) := by
    ext z
    constructor
    · intro hz
      rcases mem_convexJoin.mp hz with ⟨a, ha, b, hb, s, t, hs, ht, hst, rfl⟩
      refine ⟨(t, a, b), ⟨⟨ht, by linarith⟩, ha, hb⟩, ?_⟩
      simp only [f, show (1 : ℝ) - t = s by linarith]
    · rintro ⟨⟨t, a, b⟩, ⟨⟨ht0, ht1⟩, ha, hb⟩, rfl⟩
      exact mem_convexJoin.mpr ⟨a, ha, b, hb, 1 - t, t, by linarith, ht0, by ring, rfl⟩
  rw [hEq]
  exact (isCompact_Icc.prod (hA.prod hB)).image (by fun_prop)

private lemma isCompact_convexHull_biUnion_of_isCompact_convex {ι X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul ℝ X]
    (s : Finset ι) {A : ι → Set X}
    (hcomp : ∀ i ∈ s, IsCompact (A i)) (hconv : ∀ i ∈ s, Convex ℝ (A i)) :
    IsCompact (convexHull ℝ (⋃ i ∈ s, A i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t _ ih =>
    have hcomp_t : IsCompact (convexHull ℝ (⋃ i ∈ t, A i)) :=
      ih (fun i hi ↦ hcomp i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi))
    have hEq : (⋃ i ∈ insert a t, A i) = A a ∪ ⋃ i ∈ t, A i := by ext x; simp [Finset.mem_insert]
    rw [hEq]
    rcases (A a).eq_empty_or_nonempty with hAa | hAa
    · simpa [hAa] using hcomp_t
    · rcases (⋃ i ∈ t, A i).eq_empty_or_nonempty with hU | hU
      · rw [hU, union_empty, (hconv a (Finset.mem_insert_self a t)).convexHull_eq]
        exact hcomp a (Finset.mem_insert_self a t)
      · rw [← convexHull_convexHull_union_right,
          (hconv a (Finset.mem_insert_self a t)).convexHull_union (convex_convexHull ℝ _)
            hAa hU.convexHull]
        exact isCompact_convexJoin_real (hcomp a (Finset.mem_insert_self a t)) hcomp_t

private lemma mem_of_mem_extremePoints_convexHull_biUnion {ι X : Type*}
    [AddCommGroup X] [Module ℝ X] {C : Set X} (hC : Convex ℝ C) {e : X}
    (he : e ∈ C.extremePoints ℝ) (s : Finset ι) {A : ι → Set X}
    (hconv : ∀ i ∈ s, Convex ℝ (A i)) (hsub : ∀ i ∈ s, A i ⊆ C)
    (heU : e ∈ convexHull ℝ (⋃ i ∈ s, A i)) :
    ∃ i ∈ s, e ∈ A i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at heU
  | @insert a t _ ih =>
    have hEq : (⋃ i ∈ insert a t, A i) = A a ∪ ⋃ i ∈ t, A i := by ext x; simp [Finset.mem_insert]
    rw [hEq] at heU
    rcases (A a).eq_empty_or_nonempty with hAa | hAa
    · rw [hAa, empty_union] at heU
      obtain ⟨i, hi, hei⟩ := ih (fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi)) heU
      exact ⟨i, Finset.mem_insert_of_mem hi, hei⟩
    · rcases (⋃ i ∈ t, A i).eq_empty_or_nonempty with hU | hU
      · rw [hU, union_empty, (hconv a (Finset.mem_insert_self a t)).convexHull_eq] at heU
        exact ⟨a, Finset.mem_insert_self a t, heU⟩
      · rw [← convexHull_convexHull_union_right,
          (hconv a (Finset.mem_insert_self a t)).convexHull_union (convex_convexHull ℝ _)
            hAa hU.convexHull] at heU
        rcases mem_convexJoin.mp heU with ⟨x, hx, y, hy, p, q, hp, hq, hpq, hxy⟩
        rcases eq_or_lt_of_le hp with rfl | hp_pos
        · rw [show q = 1 by linarith, zero_smul, zero_add, one_smul] at hxy; subst hxy
          obtain ⟨i, hi, hei⟩ := ih (fun i hi ↦ hconv i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi)) hy
          exact ⟨i, Finset.mem_insert_of_mem hi, hei⟩
        · rcases eq_or_lt_of_le hq with rfl | hq_pos
          · rw [show p = 1 by linarith, zero_smul, add_zero, one_smul] at hxy
            exact ⟨a, Finset.mem_insert_self a t, hxy ▸ hx⟩
          · have hyC : y ∈ C :=
              convexHull_min (iUnion₂_subset fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi)) hC hy
            have hopen : e ∈ openSegment ℝ x y := ⟨p, q, hp_pos, hq_pos, hpq, hxy⟩
            have hxe := (mem_extremePoints.mp he).2 x (hsub a (Finset.mem_insert_self a t) hx)
              y hyC hopen
            have hex : e = x := by rw [← hxy, hxe.1.trans hxe.2.symm, ← add_smul, hpq, one_smul]
            exact ⟨a, Finset.mem_insert_self a t, hex ▸ hx⟩

/-- Milman's converse to the Krein--Milman theorem. -/
private lemma extremePoints_closure_convexHull_subset {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [T2Space X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] {K : Set X} (hK : IsCompact K)
    (hC : IsCompact (closure (convexHull ℝ K))) :
    (closure (convexHull ℝ K)).extremePoints ℝ ⊆ K := by
  classical
  intro e he
  by_contra heK
  choose f hf using fun k : K ↦
    geometric_hahn_banach_point_point (x := k.1) (y := e) (fun h ↦ heK (h ▸ k.2))
  let W : K → Set X := fun k ↦ {z : X | f k z < (f k k.1 + f k e) / 2}
  have hK_cov : K ⊆ ⋃ k : K, W k := fun k hk ↦
    mem_iUnion.mpr ⟨⟨k, hk⟩, by change f ⟨k, hk⟩ k < _; linarith [hf ⟨k, hk⟩]⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover W
    (fun k ↦ isOpen_lt (f k).continuous continuous_const) hK_cov
  let A : K → Set X := fun k ↦
    closure (convexHull ℝ (K ∩ {z : X | f k z ≤ (f k k.1 + f k e) / 2}))
  have hA_sub : ∀ k : K, A k ⊆ closure (convexHull ℝ K) := fun k ↦
    closure_mono (convexHull_mono inter_subset_left)
  have hA_conv : ∀ k : K, Convex ℝ (A k) := fun k ↦ (convex_convexHull ℝ _).closure
  have hU_comp : IsCompact (convexHull ℝ (⋃ k ∈ s, A k)) :=
    isCompact_convexHull_biUnion_of_isCompact_convex s
      (fun k _ ↦ hC.of_isClosed_subset isClosed_closure (hA_sub k)) (fun k _ ↦ hA_conv k)
  have hK_sub_U : K ⊆ ⋃ k ∈ s, A k := by
    intro x hx
    obtain ⟨k, hks, hxk⟩ := mem_iUnion₂.mp (hs hx)
    have hlt : f k x < (f k k.1 + f k e) / 2 := hxk
    exact mem_iUnion₂.mpr ⟨k, hks, subset_closure (subset_convexHull ℝ _ ⟨hx, hlt.le⟩)⟩
  have heU : e ∈ convexHull ℝ (⋃ k ∈ s, A k) :=
    closure_minimal (convexHull_mono hK_sub_U) hU_comp.isClosed (extremePoints_subset he)
  obtain ⟨k, _, hek⟩ := mem_of_mem_extremePoints_convexHull_biUnion
    (convex_convexHull ℝ K).closure he s (fun k _ ↦ hA_conv k) (fun k _ ↦ hA_sub k) heU
  have hAk_sub : A k ⊆ {z : X | f k z ≤ (f k k.1 + f k e) / 2} :=
    closure_minimal (convexHull_min inter_subset_right (convex_halfSpace_le (f k).isLinear _))
      (isClosed_le (f k).continuous continuous_const)
  have hle : f k e ≤ (f k k.1 + f k e) / 2 := hAk_sub hek
  linarith [hf k]

private lemma isClosed_toWeakSpace_of_isClosed_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs_cl : IsClosed s) (hs_conv : Convex ℝ s) :
    IsClosed (toWeakSpace ℝ E '' s) := by
  rw [← hs_cl.closure_eq, hs_conv.toWeakSpace_closure ℝ]
  exact isClosed_closure

private lemma isBounded_of_isCompact_toWeakSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsCompact (toWeakSpace ℝ E '' K)) :
    IsBounded K := by
  have hpt : ∀ φ : StrongDual ℝ E, ∃ C : ℝ, ∀ x : K,
      ‖inclusionInDoubleDual ℝ E x.1 φ‖ ≤ C := by
    intro φ
    have hcomp : IsCompact ((fun y : WeakSpace ℝ E ↦ φ ((toWeakSpace ℝ E).symm y)) ''
        (toWeakSpace ℝ E '' K)) :=
      hK.image (WeakBilin.eval_continuous (topDualPairing ℝ E).flip φ)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
    exact ⟨C, fun x ↦ hC (φ x.1) ⟨toWeakSpace ℝ E x.1, mem_image_of_mem _ x.2, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun x : K ↦ inclusionInDoubleDual ℝ E x.1) hpt
  rw [isBounded_iff_forall_norm_le]
  exact ⟨C, fun x hx ↦ by rw [← (inclusionInDoubleDualLi ℝ (E := E)).norm_map x]; exact hC ⟨x, hx⟩⟩

private lemma continuous_weak_affineIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : E ≃ᵃⁱ[ℝ] E) :
    Continuous (fun y : WeakSpace ℝ E ↦ toWeakSpace ℝ E (T ((toWeakSpace ℝ E).symm y))) := by
  refine WeakBilin.continuous_of_continuous_eval _ fun φ ↦ ?_
  let L : E →L[ℝ] E := T.linearIsometryEquiv.toLinearIsometry.toContinuousLinearMap
  have hEq : (fun y : WeakSpace ℝ E ↦
      (topDualPairing ℝ E).flip (toWeakSpace ℝ E (T ((toWeakSpace ℝ E).symm y))) φ) =
      (fun y : WeakSpace ℝ E ↦ (topDualPairing ℝ E).flip y (φ.comp L) + φ (T 0)) := by
    funext y
    change φ (T ((toWeakSpace ℝ E).symm y)) =
      φ (T.linearIsometryEquiv ((toWeakSpace ℝ E).symm y)) + φ (T 0)
    have hT : T ((toWeakSpace ℝ E).symm y) =
        T.linearIsometryEquiv ((toWeakSpace ℝ E).symm y) + T 0 := by
      simpa only [vadd_eq_add, add_zero] using T.map_vadd 0 ((toWeakSpace ℝ E).symm y)
    rw [hT, map_add]
  rw [hEq]
  exact (WeakBilin.eval_continuous (topDualPairing ℝ E).flip (φ.comp L)).add continuous_const

private lemma isClosed_of_isCompact_toWeakSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsCompact (toWeakSpace ℝ E '' K)) :
    IsClosed K := by
  have hpre : K = (toWeakSpaceCLM ℝ E) ⁻¹' (toWeakSpace ℝ E '' K) := by
    ext x; simp [toWeakSpaceCLM_eq_toWeakSpace]
  rw [hpre]
  exact hK.isClosed.preimage (toWeakSpaceCLM ℝ E).continuous

private lemma orbit_closure_convexHull_invariant {H E : Type*} [Group H] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ρ : H →* (E ≃ᵃⁱ[ℝ] E)) (x₀ : E) :
    ∀ h : H, ∀ x ∈ closure (convexHull ℝ (range fun k : H ↦ ρ k x₀)),
      ρ h x ∈ closure (convexHull ℝ (range fun k : H ↦ ρ k x₀)) := by
  intro h x hx
  have hOrb : ρ h '' (range fun k : H ↦ ρ k x₀) = range fun k : H ↦ ρ k x₀ := by
    ext y
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨h * k, by simp [map_mul]⟩
    · rintro ⟨k, rfl⟩
      refine ⟨ρ (h⁻¹ * k) x₀, ⟨h⁻¹ * k, rfl⟩, ?_⟩
      change (ρ h * ρ (h⁻¹ * k)) x₀ = ρ k x₀
      rw [← map_mul, mul_inv_cancel_left]
  have hcl : ρ h '' closure (convexHull ℝ (range fun k : H ↦ ρ k x₀)) =
      closure (convexHull ℝ (range fun k : H ↦ ρ k x₀)) := by
    have h1 := (ρ h).toHomeomorph.image_closure (convexHull ℝ (range fun k : H ↦ ρ k x₀))
    have h2 := (ρ h).toAffineEquiv.toAffineMap.image_convexHull (range fun k : H ↦ ρ k x₀)
    simp only [AffineIsometryEquiv.coe_toHomeomorph, AffineEquiv.coe_toAffineMap,
      AffineIsometryEquiv.coe_toAffineEquiv] at h1 h2
    rw [h1, h2, hOrb]
  exact hcl ▸ mem_image_of_mem (ρ h) hx

private lemma countable_subgroup_closure_finset {G : Type*} [Group G] (F : Finset G) :
    Countable (Subgroup.closure (F : Set G)) := by
  let eval : List (F ⊕ F) → Subgroup.closure (F : Set G) := fun l ↦
    (l.map (Sum.elim
      (fun x : F ↦ (⟨x.1, Subgroup.subset_closure x.2⟩ : Subgroup.closure (F : Set G)))
      (fun x : F ↦ (⟨x.1, Subgroup.subset_closure x.2⟩ : Subgroup.closure (F : Set G))⁻¹))).prod
  have hsurj : Surjective eval := by
    rintro ⟨g, hg⟩
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact ⟨[Sum.inl ⟨x, hx⟩], by simp [eval]⟩
    | one => exact ⟨[], Subtype.ext rfl⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨lx, hlx⟩ := ihx; obtain ⟨ly, hly⟩ := ihy
      refine ⟨lx ++ ly, ?_⟩
      simp only [eval, List.map_append, List.prod_append] at hlx hly ⊢
      rw [hlx, hly]; rfl
    | inv x _ ihx =>
      obtain ⟨lx, hlx⟩ := ihx
      let rev : List (F ⊕ F) → List (F ⊕ F) := fun l ↦ (l.map (Sum.elim Sum.inr Sum.inl)).reverse
      have hrev : ∀ l : List (F ⊕ F), eval (rev l) = (eval l)⁻¹ := by
        intro l
        induction l with
        | nil => simp [rev, eval]
        | cons a tl ihtl =>
          simp only [rev, List.map_cons, List.reverse_cons, eval, List.map_append,
            List.prod_append, List.prod_cons, mul_inv_rev] at ihtl ⊢
          rw [ihtl]; cases a <;> simp
      exact ⟨rev lx, by rw [hrev, hlx]; rfl⟩
  exact hsurj.countable

private lemma exists_weak_open_ball_of_isSeparable_baire {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Dw : Set (WeakSpace ℝ E)} (hDw_comp : IsCompact Dw)
    (hDw_ne : Dw.Nonempty) (hD_sep : TopologicalSpace.IsSeparable ((toWeakSpace ℝ E) ⁻¹' Dw))
    {r : ℝ} (hr : 0 < r) :
    ∃ (a : E) (U : Set (WeakSpace ℝ E)),
      IsOpen U ∧ (U ∩ Dw).Nonempty ∧ U ∩ Dw ⊆ toWeakSpace ℝ E '' closedBall a r := by
  let D : Set E := (toWeakSpace ℝ E) ⁻¹' Dw
  obtain ⟨S, -, hS_count, hS_dense⟩ := hD_sep.exists_countable_dense_subset
  have hS_ne : S.Nonempty := by
    by_contra hS_emp; rw [not_nonempty_iff_eq_empty] at hS_emp
    obtain ⟨w, hw⟩ := hDw_ne
    have := hS_dense (show (toWeakSpace ℝ E).symm w ∈ D by simpa [D] using hw)
    simp [hS_emp] at this
  obtain ⟨a, ha⟩ := hS_count.exists_eq_range hS_ne
  have hD_cov : D ⊆ ⋃ n : ℕ, closedBall (a n) r := fun z hz ↦ by
    obtain ⟨y, ⟨n, rfl⟩, hy_ball⟩ := Metric.mem_closure_iff.mp (ha ▸ hS_dense hz) r hr
    exact mem_iUnion.mpr ⟨n, by simpa [mem_closedBall, dist_comm] using hy_ball.le⟩
  have : CompactSpace Dw := isCompact_iff_compactSpace.mp hDw_comp
  have : BaireSpace Dw := BaireSpace.of_t2Space_locallyCompactSpace
  let F : ℕ → Set Dw := fun n ↦ ((↑) : Dw → WeakSpace ℝ E) ⁻¹'
    (toWeakSpace ℝ E '' closedBall (a n) r)
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦
    (isClosed_toWeakSpace_of_isClosed_convex isClosed_closedBall
      (convex_closedBall (a n) r)).preimage continuous_subtype_val
  have hF_univ : ⋃ n : ℕ, F n = univ := by
    ext ⟨w, hw⟩
    simp only [mem_iUnion, mem_univ, iff_true]
    have hmem : (toWeakSpace ℝ E).symm w ∈ D := by simpa [D] using hw
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hD_cov hmem)
    exact ⟨n, (toWeakSpace ℝ E).symm w, hn, (toWeakSpace ℝ E).apply_symm_apply w⟩
  have hnot_all_nd : ¬ ∀ n : ℕ, IsNowhereDense (F n) := fun hall ↦ by
    have hemp := interior_iUnion_eq_empty_of_isClosed_nat hF_closed hall
    rw [hF_univ, interior_univ] at hemp
    obtain ⟨w, hw⟩ := hDw_ne
    have hne : (univ : Set Dw).Nonempty := ⟨⟨w, hw⟩, trivial⟩
    rw [hemp] at hne
    exact hne.ne_empty rfl
  push Not at hnot_all_nd
  obtain ⟨n, hn⟩ := hnot_all_nd
  rw [IsNowhereDense, (hF_closed n).closure_eq] at hn
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := F n))
  refine ⟨a n, U, hU_open, ?_, ?_⟩
  · obtain ⟨⟨w, hw⟩, hwin⟩ := nonempty_iff_ne_empty.mpr hn
    have hwU : (⟨w, hw⟩ : Dw) ∈ ((↑) : Dw → WeakSpace ℝ E) ⁻¹' U := hU_eq.symm ▸ hwin
    exact ⟨w, hwU, hw⟩
  · rintro w ⟨hwU, hwDw⟩
    have hmem : (⟨w, hwDw⟩ : Dw) ∈ interior (F n) := hU_eq ▸ hwU
    exact interior_subset (s := F n) hmem

private lemma exists_minimal_weaklyCompact_convex_invariant {H E : Type*} [Group H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K₀ : Set E} (hK₀_ne : K₀.Nonempty)
    (hK₀_conv : Convex ℝ K₀) (hK₀_comp : IsCompact (toWeakSpace ℝ E '' K₀))
    (ρ : H →* (E ≃ᵃⁱ[ℝ] E)) (hK₀_inv : ∀ h : H, ∀ x ∈ K₀, ρ h x ∈ K₀) :
    ∃ C, Minimal (fun C : Set E ↦ C ⊆ K₀ ∧ C.Nonempty ∧ Convex ℝ C ∧
      IsCompact (toWeakSpace ℝ E '' C) ∧ ∀ h : H, ∀ x ∈ C, ρ h x ∈ C) C := by
  let ℱ : Set (Set E) := {C | C ⊆ K₀ ∧ C.Nonempty ∧ Convex ℝ C ∧
    IsCompact (toWeakSpace ℝ E '' C) ∧ ∀ h : H, ∀ x ∈ C, ρ h x ∈ C}
  refine zorn_superset ℱ fun 𝒞 h𝒞_sub h𝒞_chain ↦ ?_
  rcases 𝒞.eq_empty_or_nonempty with rfl | h𝒞_ne
  · exact ⟨K₀, ⟨Subset.rfl, hK₀_ne, hK₀_conv, hK₀_comp, hK₀_inv⟩, fun _ h ↦ h.elim⟩
  · refine ⟨⋂₀ 𝒞, ⟨?_, ?_, convex_sInter fun C hC ↦ (h𝒞_sub hC).2.2.1, ?_,
        fun h x hx C hC ↦ (h𝒞_sub hC).2.2.2.2 h x (hx C hC)⟩,
      fun C hC ↦ sInter_subset_of_mem hC⟩
    · obtain ⟨C₁, hC₁⟩ := h𝒞_ne
      exact (sInter_subset_of_mem hC₁).trans (h𝒞_sub hC₁).1
    · have : Nonempty 𝒞 := h𝒞_ne.to_subtype
      have hne_w : (⋂ C : 𝒞, toWeakSpace ℝ E '' C.1).Nonempty := by
        refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
          (fun C : 𝒞 ↦ toWeakSpace ℝ E '' C.1) (fun C₁ C₂ ↦ ?_)
          (fun C ↦ (h𝒞_sub C.2).2.1.image _) (fun C ↦ (h𝒞_sub C.2).2.2.2.1)
          (fun C ↦ (h𝒞_sub C.2).2.2.2.1.isClosed)
        rcases h𝒞_chain.total C₁.2 C₂.2 with h12 | h21
        · exact ⟨C₁, Subset.rfl, image_mono h12⟩
        · exact ⟨C₂, image_mono h21, Subset.rfl⟩
      obtain ⟨w, hw⟩ := hne_w
      refine ⟨(toWeakSpace ℝ E).symm w, fun C hC ↦ ?_⟩
      obtain ⟨z, hzC, hzw⟩ := mem_iInter.mp hw ⟨C, hC⟩
      simpa [← hzw] using hzC
    · have hcl : IsClosed (toWeakSpace ℝ E '' ⋂₀ 𝒞) := by
        have hEq : toWeakSpace ℝ E '' ⋂₀ 𝒞 = ⋂ C ∈ 𝒞, toWeakSpace ℝ E '' C := by
          ext w; simp only [mem_image, mem_sInter, mem_iInter]
          exact ⟨fun ⟨x, hx, hxw⟩ C hC ↦ ⟨x, hx C hC, hxw⟩,
            fun h ↦ ⟨(toWeakSpace ℝ E).symm w, fun C hC ↦ by
              obtain ⟨x, hxC, hxw⟩ := h C hC; simpa [← hxw] using hxC,
              (toWeakSpace ℝ E).apply_symm_apply w⟩⟩
        rw [hEq]
        exact isClosed_biInter fun C hC ↦ (h𝒞_sub hC).2.2.2.1.isClosed
      obtain ⟨C₁, hC₁⟩ := h𝒞_ne
      exact hK₀_comp.of_isClosed_subset hcl
        (image_mono ((sInter_subset_of_mem hC₁).trans (h𝒞_sub hC₁).1))

/-- Quantitative slice estimate: if a weakly compact set `C` decomposes weakly as
`convexJoin ℝ C₁w C₂w` where `C₁w` is a proper compact convex subset and `C₂w` lies in a norm ball
of radius `d / 4`, then `C` admits a weak slice of norm diameter strictly less than `d`. -/
private lemma exists_weak_slice_of_convexJoin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC_comp : IsCompact (toWeakSpace ℝ E '' C))
    {C₁w C₂w : Set (WeakSpace ℝ E)} (hC₁w_sub : C₁w ⊆ toWeakSpace ℝ E '' C)
    (hC₂w_sub : C₂w ⊆ toWeakSpace ℝ E '' C) (hC₁w_comp : IsCompact C₁w)
    (hC₁w_conv : Convex ℝ C₁w) (hC₁w_ne : C₁w.Nonempty)
    (hCw_eq_join : toWeakSpace ℝ E '' C = convexJoin ℝ C₁w C₂w)
    {a : E} {d : ℝ} (hd_pos : 0 < d)
    (hC₂w_ball : C₂w ⊆ toWeakSpace ℝ E '' closedBall a (d / 4))
    {e : WeakSpace ℝ E} (heCw : e ∈ toWeakSpace ℝ E '' C) (heC₁w : e ∉ C₁w) :
    ∃ (φ : StrongDual ℝ E) (zmax : E) (ε : ℝ),
      zmax ∈ C ∧ 0 < ε ∧ (∀ z ∈ C, φ z ≤ φ zmax) ∧
      ∀ u ∈ C, ∀ v ∈ C, φ zmax - ε < φ u → φ zmax - ε < φ v → dist u v < d := by
  have : LocallyConvexSpace ℝ (WeakSpace ℝ E) :=
    WeakBilin.locallyConvexSpace (B := (topDualPairing ℝ E).flip)
  obtain ⟨φw, r, hφC₁, hr_lt⟩ :=
    geometric_hahn_banach_closed_point hC₁w_conv hC₁w_comp.isClosed heC₁w
  let φ : StrongDual ℝ E := φw.comp (toWeakSpaceCLM ℝ E)
  obtain ⟨_, ⟨zmax, hzmaxC, rfl⟩, hmax⟩ :=
    hC_comp.exists_isMaxOn ⟨e, heCw⟩ φw.continuous.continuousOn
  obtain ⟨z₁_w, hz₁_w, hmax₁⟩ := hC₁w_comp.exists_isMaxOn hC₁w_ne φw.continuous.continuousOn
  set M : ℝ := φ zmax; set M₁ : ℝ := φw z₁_w; set δ : ℝ := M - M₁
  have hδ_pos : 0 < δ := by
    have h1 : M₁ < r := hφC₁ z₁_w hz₁_w
    have h2 : φw e ≤ M := hmax heCw
    linarith
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (isBounded_of_isCompact_toWeakSpace hC_comp)
  set R : ℝ := max (2 * B) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_diam : ∀ u ∈ C, ∀ v ∈ C, dist u v ≤ R := fun u hu v hv ↦ by
    calc dist u v = ‖u - v‖ := dist_eq_norm u v
      _ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
      _ ≤ 2 * B := by linarith [hB u hu, hB v hv]
      _ ≤ R := le_max_left _ _
  set ε : ℝ := d * δ / (8 * R)
  refine ⟨φ, zmax, ε, hzmaxC, by positivity, fun z hz ↦ hmax (mem_image_of_mem _ hz), ?_⟩
  have hnear : ∀ u ∈ C, M - ε < φ u → ∃ u₂ ∈ closedBall a (d / 4), dist u u₂ < d / 4 := by
    intro u huC huS
    have huCw : toWeakSpace ℝ E u ∈ convexJoin ℝ C₁w C₂w :=
      hCw_eq_join ▸ mem_image_of_mem _ huC
    rcases mem_convexJoin.mp huCw with ⟨w₁, hw₁, w₂, hw₂, s, t, hs, ht, hst, hwu⟩
    let u₁ : E := (toWeakSpace ℝ E).symm w₁
    let u₂ : E := (toWeakSpace ℝ E).symm w₂
    have hu₁C : u₁ ∈ C := by
      obtain ⟨z, hzC, hzw⟩ := hC₁w_sub hw₁
      have hzEq : z = u₁ := (toWeakSpace ℝ E).eq_symm_apply.mpr hzw
      exact hzEq ▸ hzC
    have hu₂C : u₂ ∈ C := by
      obtain ⟨z, hzC, hzw⟩ := hC₂w_sub hw₂
      have hzEq : z = u₂ := (toWeakSpace ℝ E).eq_symm_apply.mpr hzw
      exact hzEq ▸ hzC
    have hu₂_ball : u₂ ∈ closedBall a (d / 4) := by
      obtain ⟨z, hz, hzw⟩ := hC₂w_ball hw₂
      have hzEq : z = u₂ := (toWeakSpace ℝ E).eq_symm_apply.mpr hzw
      exact hzEq ▸ hz
    have hu_comb : u = s • u₁ + t • u₂ := by
      apply (toWeakSpace ℝ E).injective
      rw [map_add, map_smul, map_smul, (toWeakSpace ℝ E).apply_symm_apply,
        (toWeakSpace ℝ E).apply_symm_apply]
      exact hwu.symm
    have hφu₁ : φ u₁ ≤ M₁ := by
      change φw (toWeakSpace ℝ E ((toWeakSpace ℝ E).symm w₁)) ≤ M₁
      rw [(toWeakSpace ℝ E).apply_symm_apply]
      exact hmax₁ hw₁
    have hφu_le : φ u ≤ s * M₁ + t * M := by
      rw [hu_comb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hφu₁ hs)
        (mul_le_mul_of_nonneg_left (hmax (mem_image_of_mem _ hu₂C)) ht)
    have hs_lt : s * δ < ε := by
      have hEq : s * M₁ + t * M = M - s * δ := by
        rw [show t = 1 - s by linarith]; simp only [δ]; ring
      linarith
    have hdist_u : dist u u₂ = s * dist u₁ u₂ := by
      rw [dist_eq_norm, dist_eq_norm, hu_comb,
        show s • u₁ + t • u₂ - u₂ = s • (u₁ - u₂) by
          rw [show t = 1 - s by linarith, sub_smul, one_smul, smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg hs]
    refine ⟨u₂, hu₂_ball, ?_⟩
    calc dist u u₂ = s * dist u₁ u₂ := hdist_u
      _ ≤ s * R := mul_le_mul_of_nonneg_left (hC_diam u₁ hu₁C u₂ hu₂C) hs
      _ < (ε / δ) * R := mul_lt_mul_of_pos_right ((lt_div_iff₀ hδ_pos).mpr hs_lt) hR_pos
      _ = d / 8 := by simp only [ε]; field_simp [hδ_pos.ne', hR_pos.ne']
      _ < d / 4 := by linarith
  intro u huC v hvC huS hvS
  obtain ⟨u₂, hu₂, hdu⟩ := hnear u huC huS
  obtain ⟨v₂, hv₂, hdv⟩ := hnear v hvC hvS
  have hduv₂ : dist u₂ v₂ ≤ d / 2 := by
    linarith [dist_triangle_right u₂ v₂ a, mem_closedBall.mp hu₂, mem_closedBall.mp hv₂]
  linarith [dist_triangle u u₂ v, dist_triangle u₂ v₂ v, dist_comm v₂ v]

/-- Core Namioka--Asplund slice lemma: any nonempty norm-separable weakly compact convex set `C`
admits, for every `d > 0`, a weak slice of diameter strictly less than `d`. -/
private lemma exists_weak_slice_small_diam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    (hC_comp : IsCompact (toWeakSpace ℝ E '' C)) (hC_sep : TopologicalSpace.IsSeparable C)
    {d : ℝ} (hd_pos : 0 < d) :
    ∃ (φ : StrongDual ℝ E) (zmax : E) (ε : ℝ),
      zmax ∈ C ∧ 0 < ε ∧ (∀ z ∈ C, φ z ≤ φ zmax) ∧
      ∀ u ∈ C, ∀ v ∈ C, φ zmax - ε < φ u → φ zmax - ε < φ v → dist u v < d := by
  have : LocallyConvexSpace ℝ (WeakSpace ℝ E) :=
    WeakBilin.locallyConvexSpace (B := (topDualPairing ℝ E).flip)
  let Cw : Set (WeakSpace ℝ E) := toWeakSpace ℝ E '' C
  have hCw_comp : IsCompact Cw := hC_comp
  have hCw_conv : Convex ℝ Cw := hC_conv.linear_image (toWeakSpace ℝ E).toLinearMap
  have hCw_ne : Cw.Nonempty := hC_ne.image _
  let Dw : Set (WeakSpace ℝ E) := closure (Cw.extremePoints ℝ)
  have hDw_sub : Dw ⊆ Cw := closure_minimal extremePoints_subset hCw_comp.isClosed
  have hDw_comp : IsCompact Dw := hCw_comp.of_isClosed_subset isClosed_closure hDw_sub
  have hDw_ne : Dw.Nonempty := (hCw_comp.extremePoints_nonempty hCw_ne).closure
  have hD_sub_C : (toWeakSpace ℝ E) ⁻¹' Dw ⊆ C := fun z hz ↦ by
    obtain ⟨w, hwC, hzw⟩ := hDw_sub hz; exact (toWeakSpace ℝ E).injective hzw ▸ hwC
  obtain ⟨a, U, hU_open, hUDw_ne, hUDw_sub⟩ :=
    exists_weak_open_ball_of_isSeparable_baire hDw_comp hDw_ne (hC_sep.mono hD_sub_C)
      (by linarith : 0 < d / 4)
  have hball_cl : IsClosed (toWeakSpace ℝ E '' closedBall a (d / 4)) :=
    isClosed_toWeakSpace_of_isClosed_convex isClosed_closedBall (convex_closedBall a (d / 4))
  have hball_conv : Convex ℝ (toWeakSpace ℝ E '' closedBall a (d / 4)) :=
    (convex_closedBall a (d / 4)).linear_image (toWeakSpace ℝ E).toLinearMap
  rcases (Dw \ U).eq_empty_or_nonempty with hdiff_emp | hdiff_ne
  · have hDw_ball : Dw ⊆ toWeakSpace ℝ E '' closedBall a (d / 4) := fun w hw ↦
      hUDw_sub ⟨by by_contra hwU; exact (hdiff_emp ▸ ⟨hw, hwU⟩ : w ∈ (∅ : Set _)), hw⟩
    have hCw_ball : Cw ⊆ toWeakSpace ℝ E '' closedBall a (d / 4) := by
      rw [← closure_convexHull_extremePoints hCw_comp hCw_conv]
      exact closure_minimal (convexHull_min (subset_closure.trans hDw_ball) hball_conv) hball_cl
    obtain ⟨z₀, hz₀⟩ := hC_ne
    refine ⟨0, z₀, 1, hz₀, zero_lt_one, fun _ _ ↦ le_rfl, fun u hu v hv _ _ ↦ ?_⟩
    obtain ⟨u', hu', huEq⟩ := hCw_ball (mem_image_of_mem _ hu)
    obtain ⟨v', hv', hvEq⟩ := hCw_ball (mem_image_of_mem _ hv)
    have hub : u ∈ closedBall a (d / 4) := (toWeakSpace ℝ E).injective huEq ▸ hu'
    have hvb : v ∈ closedBall a (d / 4) := (toWeakSpace ℝ E).injective hvEq ▸ hv'
    linarith [dist_triangle_right u v a, mem_closedBall.mp hub, mem_closedBall.mp hvb]
  · let C₁w : Set (WeakSpace ℝ E) := closure (convexHull ℝ (Dw \ U))
    let C₂w : Set (WeakSpace ℝ E) := closure (convexHull ℝ (Dw ∩ U))
    have hC₁w_sub : C₁w ⊆ Cw :=
      closure_minimal (convexHull_min (sdiff_subset.trans hDw_sub) hCw_conv) hCw_comp.isClosed
    have hC₂w_sub : C₂w ⊆ Cw :=
      closure_minimal (convexHull_min (inter_subset_left.trans hDw_sub) hCw_conv) hCw_comp.isClosed
    have hC₁w_comp : IsCompact C₁w := hCw_comp.of_isClosed_subset isClosed_closure hC₁w_sub
    have hC₂w_comp : IsCompact C₂w := hCw_comp.of_isClosed_subset isClosed_closure hC₂w_sub
    have hC₁w_conv : Convex ℝ C₁w := (convex_convexHull ℝ _).closure
    have hC₂w_conv : Convex ℝ C₂w := (convex_convexHull ℝ _).closure
    have hC₁w_ne : C₁w.Nonempty := hdiff_ne.convexHull.closure
    have hC₂w_ne : C₂w.Nonempty := (inter_comm U Dw ▸ hUDw_ne).convexHull.closure
    have hCw_eq_join : Cw = convexJoin ℝ C₁w C₂w := by
      refine Subset.antisymm ?_ ?_
      · rw [← closure_convexHull_extremePoints hCw_comp hCw_conv]
        refine closure_minimal (convexHull_min ?_ (hC₁w_conv.convexJoin hC₂w_conv))
          (isCompact_convexJoin_real hC₁w_comp hC₂w_comp).isClosed
        intro w hw
        by_cases hwU : w ∈ U
        · exact subset_convexJoin_right hC₁w_ne
            (subset_closure (subset_convexHull ℝ _ ⟨subset_closure hw, hwU⟩))
        · exact subset_convexJoin_left hC₂w_ne
            (subset_closure (subset_convexHull ℝ _ ⟨subset_closure hw, hwU⟩))
      · rw [← hC₁w_conv.convexHull_union hC₂w_conv hC₁w_ne hC₂w_ne]
        exact convexHull_min (union_subset hC₁w_sub hC₂w_sub) hCw_conv
    have hC₂w_ball : C₂w ⊆ toWeakSpace ℝ E '' closedBall a (d / 4) :=
      closure_minimal (convexHull_min (fun _ ⟨hwDw, hwU⟩ ↦ hUDw_sub ⟨hwU, hwDw⟩) hball_conv)
        hball_cl
    obtain ⟨w₀, hw₀U, hw₀Dw⟩ := hUDw_ne
    obtain ⟨e, heU, heExt⟩ := mem_closure_iff.mp hw₀Dw U hU_open hw₀U
    have heC₁w : e ∉ C₁w := fun heC₁ ↦ by
      have heExt₁ : e ∈ C₁w.extremePoints ℝ := mem_extremePoints.mpr
        ⟨heC₁, fun u hu v hv huv ↦
          (mem_extremePoints.mp heExt).2 u (hC₁w_sub hu) v (hC₁w_sub hv) huv⟩
      have hDw_diff_comp : IsCompact (Dw \ U) :=
        hDw_comp.of_isClosed_subset (hDw_comp.isClosed.inter hU_open.isClosed_compl) sdiff_subset
      exact (extremePoints_closure_convexHull_subset hDw_diff_comp hC₁w_comp heExt₁).2 heU
    exact exists_weak_slice_of_convexJoin hC_comp hC₁w_sub hC₂w_sub hC₁w_comp hC₁w_conv hC₁w_ne
      hCw_eq_join hd_pos hC₂w_ball (extremePoints_subset heExt) heC₁w

/-- Namioka--Asplund proof of the Ryll--Nardzewski fixed-point theorem for a countable group `H`. -/
private lemma ryllNardzewski_countable {H E : Type*} [Group H] [Countable H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK_ne : K.Nonempty)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact (toWeakSpace ℝ E '' K))
    (ρ : H →* (E ≃ᵃⁱ[ℝ] E)) (hK_inv : ∀ h : H, ∀ x ∈ K, ρ h x ∈ K) :
    ∃ x ∈ K, ∀ h : H, ρ h x = x := by
  obtain ⟨x₀, hx₀⟩ := hK_ne
  let S₀ : Set E := range fun h : H ↦ ρ h x₀
  let K₀ : Set E := closure (convexHull ℝ S₀)
  have hK₀_sub : K₀ ⊆ K := closure_minimal
    (convexHull_min (by rintro _ ⟨h, rfl⟩; exact hK_inv h x₀ hx₀) hK_conv)
    (isClosed_of_isCompact_toWeakSpace hK_comp)
  have hK₀_ne : K₀.Nonempty := ⟨x₀, subset_closure (subset_convexHull ℝ S₀ ⟨1, by simp⟩)⟩
  have hK₀_conv : Convex ℝ K₀ := (convex_convexHull ℝ S₀).closure
  have hK₀_comp : IsCompact (toWeakSpace ℝ E '' K₀) := hK_comp.of_isClosed_subset
    (isClosed_toWeakSpace_of_isClosed_convex isClosed_closure hK₀_conv) (image_mono hK₀_sub)
  have hK₀_sep : TopologicalSpace.IsSeparable K₀ :=
    (countable_range _).isSeparable.span.closure.mono
      (closure_mono (convexHull_min Submodule.subset_span (Submodule.span ℝ S₀).convex))
  obtain ⟨C, hC_min⟩ := exists_minimal_weaklyCompact_convex_invariant hK₀_ne hK₀_conv hK₀_comp
    ρ (orbit_closure_convexHull_invariant ρ x₀)
  obtain ⟨hC_sub, ⟨x, hxC⟩, hC_conv, hC_comp, hC_inv⟩ := hC_min.prop
  suffices hsing : ∀ y ∈ C, y = x by
    exact ⟨x, hK₀_sub (hC_sub hxC), fun h ↦ hsing (ρ h x) (hC_inv h x hxC)⟩
  intro y hyC
  by_contra hyx
  set d : ℝ := dist x y
  obtain ⟨φ, zmax, ε, hzmaxC, hε_pos, hM_ge, hslice_diam⟩ :=
    exists_weak_slice_small_diam ⟨x, hxC⟩ hC_conv hC_comp (hK₀_sep.mono hC_sub)
      (dist_pos.mpr (Ne.symm hyx))
  let m : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hmC : m ∈ C := hC_conv hxC hyC (by norm_num) (by norm_num) (by norm_num)
  let C' : Set E := closure (convexHull ℝ (range fun h : H ↦ ρ h m))
  have hC'_sub_C : C' ⊆ C := closure_minimal
    (convexHull_min (by rintro _ ⟨h, rfl⟩; exact hC_inv h m hmC) hC_conv)
    (isClosed_of_isCompact_toWeakSpace hC_comp)
  have hC'_eq : C' = C := hC_min.eq_of_le
    ⟨hC'_sub_C.trans hC_sub, ⟨m, subset_closure (subset_convexHull ℝ _ ⟨1, by simp⟩)⟩,
      (convex_convexHull ℝ _).closure,
      hC_comp.of_isClosed_subset
        (isClosed_toWeakSpace_of_isClosed_convex isClosed_closure (convex_convexHull ℝ _).closure)
        (image_mono hC'_sub_C),
      orbit_closure_convexHull_invariant ρ m⟩
    hC'_sub_C
  have hex_h : ∃ h : H, φ zmax - ε / 2 < φ (ρ h m) := by
    by_contra hno; push Not at hno
    have hsub_half : C' ⊆ {z : E | φ z ≤ φ zmax - ε / 2} :=
      closure_minimal (convexHull_min (by rintro _ ⟨h, rfl⟩; exact hno h)
        (convex_halfSpace_le φ.isLinear _)) (isClosed_le φ.continuous continuous_const)
    have hle : φ zmax ≤ φ zmax - ε / 2 := hsub_half (hC'_eq.symm ▸ hzmaxC)
    linarith
  obtain ⟨h, hh⟩ := hex_h
  have hρm : ρ h m = (1 / 2 : ℝ) • ρ h x + (1 / 2 : ℝ) • ρ h y := by
    have h1 : m = AffineMap.lineMap x y (1 / 2 : ℝ) := by
      rw [AffineMap.lineMap_apply_module]; norm_num [m]
    rw [h1]
    change (ρ h).toAffineEquiv.toAffineMap (AffineMap.lineMap x y (1 / 2 : ℝ)) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    simp only [AffineEquiv.coe_toAffineMap, AffineIsometryEquiv.coe_toAffineEquiv]
    norm_num
  have hφm : φ (ρ h m) = (1 / 2 : ℝ) * φ (ρ h x) + (1 / 2 : ℝ) * φ (ρ h y) := by
    rw [hρm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hlt : dist (ρ h x) (ρ h y) < d := hslice_diam
    (ρ h x) (hC_inv h x hxC) (ρ h y) (hC_inv h y hyC)
    (by linarith [hM_ge (ρ h y) (hC_inv h y hyC)])
    (by linarith [hM_ge (ρ h x) (hC_inv h x hxC)])
  rw [(ρ h).dist_map x y] at hlt
  exact lt_irrefl d hlt

end Auxiliary

/-! ### Ryll--Nardzewski fixed-point theorem and reflexive bounded-orbit corollaries -/

section RyllNardzewski

/-- **Ryll--Nardzewski fixed-point theorem**: every isometric affine group action preserving a
nonempty weakly compact convex subset `K` of a real normed space has a common fixed point in `K`. -/
theorem ryllNardzewski_fixedPoint
    {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact (toWeakSpace ℝ E '' K))
    (ρ : G →* (E ≃ᵃⁱ[ℝ] E)) (hK_inv : ∀ g : G, ∀ x ∈ K, ρ g x ∈ K) :
    ∃ x ∈ K, ∀ g : G, ρ g x = x := by
  let FixW : G → Set (WeakSpace ℝ E) := fun g ↦
    {y : WeakSpace ℝ E | toWeakSpace ℝ E (ρ g ((toWeakSpace ℝ E).symm y)) = y}
  have hFixW_closed : ∀ g : G, IsClosed (FixW g) := fun g ↦
    isClosed_eq (continuous_weak_affineIsometryEquiv (ρ g)) continuous_id
  have hfin : ∀ F : Finset G, ((toWeakSpace ℝ E '' K) ∩ ⋂ g ∈ F, FixW g).Nonempty := by
    intro F
    let H : Subgroup G := Subgroup.closure (F : Set G)
    have : Countable H := countable_subgroup_closure_finset F
    obtain ⟨x, hxK, hxFix⟩ := ryllNardzewski_countable hK_ne hK_conv hK_comp (ρ.comp H.subtype)
      (fun h y hy ↦ hK_inv h.1 y hy)
    refine ⟨toWeakSpace ℝ E x, mem_image_of_mem _ hxK, mem_iInter₂.mpr fun g hg ↦ ?_⟩
    change toWeakSpace ℝ E (ρ g ((toWeakSpace ℝ E).symm (toWeakSpace ℝ E x))) = toWeakSpace ℝ E x
    rw [(toWeakSpace ℝ E).symm_apply_apply]
    exact congrArg (toWeakSpace ℝ E) (hxFix ⟨g, Subgroup.subset_closure hg⟩)
  have hne : ((toWeakSpace ℝ E '' K) ∩ ⋂ g : G, FixW g).Nonempty := by
    by_contra hemp
    have hcov : toWeakSpace ℝ E '' K ⊆ ⋃ g : G, (FixW g)ᶜ := by
      intro w hw
      by_contra hnot
      rw [mem_iUnion] at hnot; push Not at hnot
      exact hemp ⟨w, hw, mem_iInter.mpr fun g ↦ not_not.mp (hnot g)⟩
    obtain ⟨F, hF⟩ := hK_comp.elim_finite_subcover (fun g ↦ (FixW g)ᶜ)
      (fun g ↦ (hFixW_closed g).isOpen_compl) hcov
    obtain ⟨w, hwK, hwF⟩ := hfin F
    obtain ⟨g, hgF, hgw⟩ := mem_iUnion₂.mp (hF hwK)
    exact hgw (mem_iInter₂.mp hwF g hgF)
  obtain ⟨_, ⟨x, hxK, rfl⟩, hwFix⟩ := hne
  refine ⟨x, hxK, fun g ↦ ?_⟩
  have hwg := mem_iInter.mp hwFix g
  simp only [FixW, Set.mem_ofPred_eq, LinearEquiv.symm_apply_apply] at hwg
  exact (toWeakSpace ℝ E).injective hwg

/-- In a reflexive real normed space, any isometric affine group action with a bounded orbit has a
common fixed point in the norm-closed convex hull of that orbit. -/
theorem exists_fixedPoint_mem_closure_convexHull_orbit_of_reflexive
    {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (inclusionInDoubleDual ℝ E))
    (ρ : G →* (E ≃ᵃⁱ[ℝ] E)) {x₀ : E}
    (hbd : IsBounded (range fun g : G ↦ ρ g x₀)) :
    ∃ c ∈ closure (convexHull ℝ (range fun g : G ↦ ρ g x₀)), ∀ g : G, ρ g c = c := by
  let S : Set E := range fun g : G ↦ ρ g x₀
  let K : Set E := closure (convexHull ℝ S)
  have hK_ne : K.Nonempty := ⟨x₀, subset_closure (subset_convexHull ℝ S ⟨1, by simp⟩)⟩
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ S).closure
  have hK_bd : IsBounded K := by
    obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hbd
    exact isBounded_closedBall.subset <|
      closure_minimal (convexHull_min (fun y hy ↦ by simpa [mem_closedBall_zero_iff] using hr y hy)
        (convex_closedBall 0 r)) isClosed_closedBall
  have hK_comp : IsCompact (toWeakSpace ℝ E '' K) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hE
      isClosed_closure hK_conv hK_bd
  exact ryllNardzewski_fixedPoint hK_ne hK_conv hK_comp ρ
    (orbit_closure_convexHull_invariant ρ x₀)

/-- In a reflexive real normed space, any isometric affine group action with a bounded orbit has a
common fixed point. -/
theorem exists_fixedPoint_of_bounded_orbit_reflexive
    {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (inclusionInDoubleDual ℝ E))
    (ρ : G →* (E ≃ᵃⁱ[ℝ] E))
    (hbd : ∃ x₀ : E, IsBounded (range fun g : G ↦ ρ g x₀)) :
    ∃ c : E, ∀ g : G, ρ g c = c := by
  obtain ⟨x₀, hx₀⟩ := hbd
  obtain ⟨c, -, hc⟩ := exists_fixedPoint_mem_closure_convexHull_orbit_of_reflexive hE ρ hx₀
  exact ⟨c, hc⟩

end RyllNardzewski

/-! ### Contragredient representation and invariant-complement decomposition -/

section LinearIsometryRep

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def dualLinearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) :
    StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ E where
  toFun φ := φ.comp T.symm.toLinearIsometry.toContinuousLinearMap
  invFun φ := φ.comp T.toLinearIsometry.toContinuousLinearMap
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl
  left_inv _ := by ext v; simp
  right_inv _ := by ext v; simp
  norm_map' φ := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun v ↦ by
      simpa [T.symm.norm_map v] using φ.le_opNorm (T.symm v))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
      simpa [T.norm_map v] using
        (φ.comp T.symm.toLinearIsometry.toContinuousLinearMap).le_opNorm (T v))

/-- The contragredient linear isometric representation on the continuous dual `StrongDual ℝ E`
associated with `π : G →* (E ≃ₗᵢ[ℝ] E)`, given by `(dualLinearIsometryRep π g φ) v = φ (π g⁻¹ v)`.
-/
noncomputable def dualLinearIsometryRep (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    G →* (StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ E) where
  toFun g := dualLinearIsometryEquiv (π g)
  map_one' := by ext φ v; simp only [map_one]; rfl
  map_mul' g h := by ext φ v; simp only [map_mul]; rfl

theorem dualLinearIsometryRep_def (π : G →* (E ≃ₗᵢ[ℝ] E)) (g : G) (φ : StrongDual ℝ E) :
    dualLinearIsometryRep π g φ = φ.comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap := by
  ext v
  change φ ((π g).symm v) = φ (π g⁻¹ v)
  rw [map_inv]; rfl

@[simp, grind =]
theorem dualLinearIsometryRep_apply (π : G →* (E ≃ₗᵢ[ℝ] E)) (g : G) (φ : StrongDual ℝ E) (v : E) :
    dualLinearIsometryRep π g φ v = φ (π g⁻¹ v) := by
  rw [dualLinearIsometryRep_def]; rfl

@[simp]
theorem dualLinearIsometryRep_symm_apply (π : G →* (E ≃ₗᵢ[ℝ] E)) (g : G) (φ : StrongDual ℝ E)
    (v : E) : (dualLinearIsometryRep π g).symm φ v = φ (π g v) := by
  rfl

/-- The closed submodule of `G`-invariant vectors for `π : G →* (E ≃ₗᵢ[ℝ] E)`. -/
def invariantSubmodule (π : G →* (E ≃ₗᵢ[ℝ] E)) : Submodule ℝ E where
  carrier := {v : E | ∀ g : G, π g v = v}
  add_mem' {u v} hu hv g := by rw [map_add, hu g, hv g]
  zero_mem' g := map_zero (π g)
  smul_mem' c {v} hv g := by rw [map_smul, hv g]

theorem invariantSubmodule_def (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    (invariantSubmodule π : Set E) = {v : E | ∀ g : G, π g v = v} := by rfl

@[simp, grind =]
theorem mem_invariantSubmodule_iff (π : G →* (E ≃ₗᵢ[ℝ] E)) {v : E} :
    v ∈ invariantSubmodule π ↔ ∀ g : G, π g v = v := by rfl

/-- The invariant submodule of a linear isometric representation is norm-closed. -/
theorem isClosed_invariantSubmodule (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    IsClosed (invariantSubmodule π : Set E) := by
  have hEq : (invariantSubmodule π : Set E) = ⋂ g : G, {v : E | π g v = v} := by
    ext v; simp [invariantSubmodule_def]
  rw [hEq]
  exact isClosed_iInter fun g ↦ isClosed_eq (π g).continuous continuous_id

/-- The canonical preannihilator complement submodule of `π : G →* (E ≃ₗᵢ[ℝ] E)`, consisting of all
vectors annihilated by every `G`-invariant continuous linear functional. -/
def complementSubmodule (π : G →* (E ≃ₗᵢ[ℝ] E)) : Submodule ℝ E where
  carrier := {v : E | ∀ φ ∈ invariantSubmodule (dualLinearIsometryRep π), φ v = 0}
  add_mem' {u v} hu hv φ hφ := by rw [map_add, hu φ hφ, hv φ hφ, add_zero]
  zero_mem' φ _ := map_zero φ
  smul_mem' c {v} hv φ hφ := by rw [map_smul, hv φ hφ, smul_zero]

theorem complementSubmodule_def (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    (complementSubmodule π : Set E) =
      {v : E | ∀ φ ∈ invariantSubmodule (dualLinearIsometryRep π), φ v = 0} := by rfl

@[simp, grind =]
theorem mem_complementSubmodule_iff (π : G →* (E ≃ₗᵢ[ℝ] E)) {v : E} :
    v ∈ complementSubmodule π ↔
      ∀ φ ∈ invariantSubmodule (dualLinearIsometryRep π), φ v = 0 := by rfl

/-- The canonical complement submodule of a linear isometric representation is norm-closed. -/
theorem isClosed_complementSubmodule (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    IsClosed (complementSubmodule π : Set E) := by
  have hEq : (complementSubmodule π : Set E) =
      ⋂ φ : invariantSubmodule (dualLinearIsometryRep π), {v : E | (φ : StrongDual ℝ E) v = 0} := by
    ext v; simp [complementSubmodule_def]
  rw [hEq]
  exact isClosed_iInter fun φ ↦ isClosed_eq φ.1.continuous continuous_const

/-- The canonical complement submodule is `G`-invariant. -/
theorem map_mem_complementSubmodule (π : G →* (E ≃ₗᵢ[ℝ] E)) {v : E}
    (hv : v ∈ complementSubmodule π) (g : G) : π g v ∈ complementSubmodule π := by
  intro φ hφ
  have hval : φ (π g v) = φ v := by
    simpa [dualLinearIsometryRep_apply] using
      congrArg (fun ψ : StrongDual ℝ E ↦ ψ v) ((mem_invariantSubmodule_iff _).mp hφ g⁻¹)
  rw [hval]
  exact hv φ hφ

/-- Every coboundary `π g w - w` belongs to `complementSubmodule π`. -/
theorem sub_mem_complementSubmodule (π : G →* (E ≃ₗᵢ[ℝ] E)) (g : G) (w : E) :
    π g w - w ∈ complementSubmodule π := by
  intro φ hφ
  have hval : φ (π g w) = φ w := by
    simpa [dualLinearIsometryRep_apply] using
      congrArg (fun ψ : StrongDual ℝ E ↦ ψ w) ((mem_invariantSubmodule_iff _).mp hφ g⁻¹)
  rw [map_sub, hval, sub_self]

/-- Hahn--Banach characterization of `complementSubmodule π` as the norm-closed linear span of all
coboundaries `π g w - w`. -/
theorem complementSubmodule_eq_closure_span_sub (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    complementSubmodule π =
      (Submodule.span ℝ {v : E | ∃ (g : G) (w : E), v = π g w - w}).topologicalClosure := by
  set M : Submodule ℝ E :=
    (Submodule.span ℝ {v : E | ∃ (g : G) (w : E), v = π g w - w}).topologicalClosure
  refine le_antisymm ?_ ?_
  · intro v hv
    by_contra hvM
    obtain ⟨φ, r, hφM, hr_lt⟩ := geometric_hahn_banach_closed_point M.convex
      (Submodule.isClosed_topologicalClosure _) hvM
    have hφ_zero : ∀ x ∈ M, φ x = 0 := by
      intro x hx; by_contra hne
      have hlt := hφM _ (M.smul_mem ((r + 1) / φ x) hx)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
      linarith
    have hφ_inv : φ ∈ invariantSubmodule (dualLinearIsometryRep π) := fun g ↦ by
      ext w
      rw [dualLinearIsometryRep_apply]
      have hz := hφ_zero _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g⁻¹, w, rfl⟩))
      rw [map_sub] at hz; linarith
    have h0 : φ 0 < r := hφM 0 M.zero_mem
    rw [map_zero] at h0
    linarith [hv φ hφ_inv]
  · refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_complementSubmodule π)
    rw [Submodule.span_le]
    rintro _ ⟨g, w, rfl⟩
    exact sub_mem_complementSubmodule π g w

private lemma exists_invariant_mem_closure_convexHull_orbit
    (hE : Surjective (inclusionInDoubleDual ℝ E)) (π : G →* (E ≃ₗᵢ[ℝ] E)) (v : E) :
    ∃ c ∈ invariantSubmodule π, v - c ∈ complementSubmodule π ∧ ‖c‖ ≤ ‖v‖ := by
  let ρ : G →* (E ≃ᵃⁱ[ℝ] E) :=
    { toFun := fun g ↦ (π g).toAffineIsometryEquiv
      map_one' := by ext x; simp
      map_mul' := fun g h ↦ by ext x; simp [map_mul] }
  have hbd : IsBounded (range fun g : G ↦ ρ g v) :=
    isBounded_iff_forall_norm_le.mpr ⟨‖v‖, by rintro _ ⟨g, rfl⟩; exact le_of_eq ((π g).norm_map v)⟩
  obtain ⟨c, hc_mem, hc_fix⟩ :=
    exists_fixedPoint_mem_closure_convexHull_orbit_of_reflexive hE ρ hbd
  refine ⟨c, hc_fix, ?_, ?_⟩
  · intro φ hφ
    have hsub : closure (convexHull ℝ (range fun g : G ↦ ρ g v)) ⊆ {w : E | φ w = φ v} := by
      have hconv : Convex ℝ {w : E | φ w = φ v} := fun x hx y hy a b _ _ hab ↦ by
        change φ (a • x + b • y) = φ v
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy, ← add_mul, hab, one_mul]
      refine closure_minimal (convexHull_min ?_ hconv) (isClosed_eq φ.continuous continuous_const)
      rintro _ ⟨g, rfl⟩
      simpa [ρ, dualLinearIsometryRep_apply] using
        congrArg (fun ψ : StrongDual ℝ E ↦ ψ v) ((mem_invariantSubmodule_iff _).mp hφ g⁻¹)
    rw [map_sub, hsub hc_mem, sub_self]
  · have hsub : closure (convexHull ℝ (range fun g : G ↦ ρ g v)) ⊆ closedBall (0 : E) ‖v‖ := by
      refine closure_minimal (convexHull_min ?_ (convex_closedBall 0 ‖v‖)) isClosed_closedBall
      rintro _ ⟨g, rfl⟩
      simp [ρ]
    simpa [mem_closedBall_zero_iff] using hsub hc_mem

/-- For any linear isometric group representation `π` on a reflexive real normed space, the
invariant submodule `invariantSubmodule π` and the canonical complement `complementSubmodule π`
are complementary closed subspaces (`IsCompl`). -/
theorem isCompl_invariantSubmodule_complementSubmodule
    (hE : Surjective (inclusionInDoubleDual ℝ E)) (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    IsCompl (invariantSubmodule π) (complementSubmodule π) := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro v ⟨hv_inv, hv_compl⟩
    by_contra hv0
    obtain ⟨φ₀, -, hφ₀v⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv0)
    have hφ₀v' : φ₀ v = ‖v‖ := by simpa using hφ₀v
    have hE_dual : Surjective (inclusionInDoubleDual ℝ (StrongDual ℝ E)) :=
      TauCeti.surjective_inclusionInDoubleDual_strongDual hE
    let ρDual : G →* (StrongDual ℝ E ≃ᵃⁱ[ℝ] StrongDual ℝ E) :=
      { toFun := fun g ↦ (dualLinearIsometryRep π g).toAffineIsometryEquiv
        map_one' := by ext ψ x; simp
        map_mul' := fun g h ↦ by ext ψ x; simp [map_mul] }
    have hbd : IsBounded (range fun g : G ↦ ρDual g φ₀) :=
      isBounded_iff_forall_norm_le.mpr
        ⟨‖φ₀‖, by rintro _ ⟨g, rfl⟩; exact le_of_eq ((dualLinearIsometryRep π g).norm_map φ₀)⟩
    obtain ⟨φ, hφ_mem, hφ_fix⟩ :=
      exists_fixedPoint_mem_closure_convexHull_orbit_of_reflexive hE_dual ρDual hbd
    have hsub : closure (convexHull ℝ (range fun g : G ↦ ρDual g φ₀)) ⊆
        {ψ : StrongDual ℝ E | ψ v = ‖v‖} := by
      have hconv : Convex ℝ {ψ : StrongDual ℝ E | ψ v = ‖v‖} := fun ψ₁ h₁ ψ₂ h₂ a b _ _ hab ↦ by
        change (a • ψ₁ + b • ψ₂) v = ‖v‖
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [h₁, h₂, ← add_mul, hab, one_mul]
      refine closure_minimal (convexHull_min ?_ hconv)
        (isClosed_eq (inclusionInDoubleDual ℝ E v).continuous continuous_const)
      rintro _ ⟨g, rfl⟩
      change dualLinearIsometryRep π g φ₀ v = ‖v‖
      rw [dualLinearIsometryRep_apply, hv_inv g⁻¹, hφ₀v']
    exact hv0 (norm_eq_zero.mp ((hsub hφ_mem).symm.trans (hv_compl φ hφ_fix)))
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    obtain ⟨c, hc_inv, hvc_compl, -⟩ := exists_invariant_mem_closure_convexHull_orbit hE π v
    rw [show v = c + (v - c) by abel]
    exact Submodule.add_mem_sup hc_inv hvc_compl

/-- The canonical continuous `G`-equivariant linear projection onto `invariantSubmodule π` along
`complementSubmodule π` for a linear isometric group representation on a reflexive real normed
space. -/
noncomputable def invariantProj
    (hE : Surjective (inclusionInDoubleDual ℝ E)) (π : G →* (E ≃ₗᵢ[ℝ] E)) : E →L[ℝ] E :=
  have : CompleteSpace E := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hE
  (invariantSubmodule π).projectionL (complementSubmodule π)
    (Submodule.IsCompl.isTopCompl_of_isClosed
      (isCompl_invariantSubmodule_complementSubmodule hE π)
      (isClosed_invariantSubmodule π) (isClosed_complementSubmodule π))

theorem invariantProj_def (hE : Surjective (inclusionInDoubleDual ℝ E)) (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    (invariantProj hE π : E →ₗ[ℝ] E) =
      (invariantSubmodule π).projection (complementSubmodule π)
        (isCompl_invariantSubmodule_complementSubmodule hE π) := by rfl

theorem invariantProj_mem_invariantSubmodule (hE : Surjective (inclusionInDoubleDual ℝ E))
    (π : G →* (E ≃ₗᵢ[ℝ] E)) (v : E) : invariantProj hE π v ∈ invariantSubmodule π := by
  have : CompleteSpace E := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hE
  exact Submodule.projectionL_apply_mem _ v

theorem sub_invariantProj_mem_complementSubmodule (hE : Surjective (inclusionInDoubleDual ℝ E))
    (π : G →* (E ≃ₗᵢ[ℝ] E)) (v : E) : v - invariantProj hE π v ∈ complementSubmodule π := by
  have : CompleteSpace E := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hE
  let hTop := Submodule.IsCompl.isTopCompl_of_isClosed
    (isCompl_invariantSubmodule_complementSubmodule hE π)
    (isClosed_invariantSubmodule π) (isClosed_complementSubmodule π)
  change v - (invariantSubmodule π).projectionL (complementSubmodule π) hTop v ∈ _
  rw [← Submodule.projectionL_eq_self_sub_projectionL hTop v]
  exact Submodule.projectionL_apply_mem hTop.symm v

@[simp]
theorem invariantProj_apply_of_mem_invariantSubmodule (hE : Surjective (inclusionInDoubleDual ℝ E))
    (π : G →* (E ≃ₗᵢ[ℝ] E)) {v : E} (hv : v ∈ invariantSubmodule π) :
    invariantProj hE π v = v := by
  have : CompleteSpace E := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hE
  exact Submodule.projectionL_apply_left _ ⟨v, hv⟩

@[simp]
theorem invariantProj_apply_of_mem_complementSubmodule (hE : Surjective (inclusionInDoubleDual ℝ E))
    (π : G →* (E ≃ₗᵢ[ℝ] E)) {v : E} (hv : v ∈ complementSubmodule π) :
    invariantProj hE π v = 0 := by
  have : CompleteSpace E := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hE
  exact Submodule.projectionL_apply_eq_zero_of_mem_right _ hv

/-- `invariantProj` is idempotent on `E`. -/
theorem invariantProj_idem (hE : Surjective (inclusionInDoubleDual ℝ E))
    (π : G →* (E ≃ₗᵢ[ℝ] E)) (v : E) :
    invariantProj hE π (invariantProj hE π v) = invariantProj hE π v :=
  invariantProj_apply_of_mem_invariantSubmodule hE π (invariantProj_mem_invariantSubmodule hE π v)

theorem range_invariantProj (hE : Surjective (inclusionInDoubleDual ℝ E))
    (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    LinearMap.range (invariantProj hE π : E →ₗ[ℝ] E) = invariantSubmodule π := by
  have : CompleteSpace E := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hE
  exact Submodule.range_projectionL _

theorem ker_invariantProj (hE : Surjective (inclusionInDoubleDual ℝ E))
    (π : G →* (E ≃ₗᵢ[ℝ] E)) :
    LinearMap.ker (invariantProj hE π : E →ₗ[ℝ] E) = complementSubmodule π := by
  have : CompleteSpace E := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hE
  exact Submodule.ker_projectionL _

@[simp]
theorem invariantProj_map (hE : Surjective (inclusionInDoubleDual ℝ E))
    (π : G →* (E ≃ₗᵢ[ℝ] E)) (g : G) (v : E) :
    invariantProj hE π (π g v) = invariantProj hE π v := by
  have hzero : invariantProj hE π (π g v - v) = 0 :=
    invariantProj_apply_of_mem_complementSubmodule hE π (sub_mem_complementSubmodule π g v)
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

@[simp]
theorem map_invariantProj (hE : Surjective (inclusionInDoubleDual ℝ E))
    (π : G →* (E ≃ₗᵢ[ℝ] E)) (g : G) (v : E) :
    π g (invariantProj hE π v) = invariantProj hE π v :=
  invariantProj_mem_invariantSubmodule hE π v g

theorem invariantProj_apply_norm_le (hE : Surjective (inclusionInDoubleDual ℝ E))
    (π : G →* (E ≃ₗᵢ[ℝ] E)) (v : E) : ‖invariantProj hE π v‖ ≤ ‖v‖ := by
  obtain ⟨c, hc_inv, hvc_compl, hc_norm⟩ := exists_invariant_mem_closure_convexHull_orbit hE π v
  have hproj : invariantProj hE π v = c := by
    conv_lhs => rw [show v = c + (v - c) by abel]
    rw [map_add, invariantProj_apply_of_mem_invariantSubmodule hE π hc_inv,
      invariantProj_apply_of_mem_complementSubmodule hE π hvc_compl, add_zero]
  rwa [hproj]

/-- The canonical invariant projection is contractive (operator norm at most `1`). -/
theorem norm_invariantProj_le_one (hE : Surjective (inclusionInDoubleDual ℝ E))
    (π : G →* (E ≃ₗᵢ[ℝ] E)) : ‖invariantProj hE π‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa using invariantProj_apply_norm_le hE π v

end LinearIsometryRep

/-! ### Non-degenerate witnesses on `ℝ` -/

section Witnesses

/-- The sign linear isometric representation of `ℤˣ` on `ℝ`, acting by multiplication by `±1`. -/
def signLinearIsometryRep : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ) where
  toFun u :=
    { toFun := fun x ↦ ((u : ℤ) : ℝ) * x
      invFun := fun x ↦ ((u : ℤ) : ℝ) * x
      map_add' := fun x y ↦ by ring
      map_smul' := fun c x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun x ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
      right_inv := fun x ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
      norm_map' := fun x ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> simp }
  map_one' := by ext x; simp
  map_mul' u v := by
    ext x
    change (((u * v : ℤˣ) : ℤ) : ℝ) * x = ((u : ℤ) : ℝ) * (((v : ℤ) : ℝ) * x)
    push_cast; ring

theorem signLinearIsometryRep_def (u : ℤˣ) (x : ℝ) :
    signLinearIsometryRep u x = ((u : ℤ) : ℝ) * x := by rfl

@[simp, grind =]
theorem signLinearIsometryRep_apply (u : ℤˣ) (x : ℝ) :
    signLinearIsometryRep u x = ((u : ℤ) : ℝ) * x := by rfl

/-- For the trivial representation of `ℤˣ` on `ℝ`, the invariant submodule is all of `ℝ`. -/
theorem invariantSubmodule_trivial_real :
    invariantSubmodule (1 : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ)) = ⊤ := by ext x; simp

/-- For the trivial representation of `ℤˣ` on `ℝ`, the complement submodule is `{0}`. -/
theorem complementSubmodule_trivial_real :
    complementSubmodule (1 : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ)) = ⊥ := by
  have hcompl := isCompl_invariantSubmodule_complementSubmodule
    (TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional (𝕜 := ℝ) (E := ℝ))
    (1 : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ))
  rw [invariantSubmodule_trivial_real] at hcompl
  simpa using hcompl.inf_eq_bot

/-- For the trivial representation of `ℤˣ` on `ℝ`, the canonical invariant projection is the
identity map, witnessing sharpness `‖invariantProj‖ = 1` of `norm_invariantProj_le_one`. -/
theorem invariantProj_trivial_real :
    invariantProj
      (TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional (𝕜 := ℝ) (E := ℝ))
      (1 : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ)) = ContinuousLinearMap.id ℝ ℝ :=
  ContinuousLinearMap.ext fun x ↦ invariantProj_apply_of_mem_invariantSubmodule _ _ (by simp)

/-- For the sign representation of `ℤˣ` on `ℝ`, the invariant submodule is `{0}`. -/
theorem invariantSubmodule_signLinearIsometryRep :
    invariantSubmodule signLinearIsometryRep = ⊥ := by
  ext x
  simp only [mem_invariantSubmodule_iff, Submodule.mem_bot]
  refine ⟨fun hx ↦ ?_, fun hx g ↦ by simp [hx]⟩
  have hneg := hx (-1)
  simp only [signLinearIsometryRep_apply, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one, neg_mul, one_mul] at hneg
  linarith

/-- For the sign representation of `ℤˣ` on `ℝ`, the complement submodule is all of `ℝ`. -/
theorem complementSubmodule_signLinearIsometryRep :
    complementSubmodule signLinearIsometryRep = ⊤ := by
  have hcompl := isCompl_invariantSubmodule_complementSubmodule
    (TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional (𝕜 := ℝ) (E := ℝ))
    signLinearIsometryRep
  rw [invariantSubmodule_signLinearIsometryRep] at hcompl
  simpa using hcompl.sup_eq_top

/-- For the sign representation of `ℤˣ` on `ℝ`, the canonical invariant projection is `0`. -/
theorem invariantProj_signLinearIsometryRep :
    invariantProj
      (TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional (𝕜 := ℝ) (E := ℝ))
      signLinearIsometryRep = 0 :=
  ContinuousLinearMap.ext fun x ↦ invariantProj_apply_of_mem_complementSubmodule _ _
    (by rw [complementSubmodule_signLinearIsometryRep]; trivial)

/-- Non-vacuity witness on the `[Nontrivial]` Banach space `ℝ`: the trivial and sign
representations of `ℤˣ` realize both extreme invariant-complement decompositions and witness
sharpness of `norm_invariantProj_le_one`. -/
theorem exists_nontrivial_ryllNardzewski_witness :
    let hR := TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional (𝕜 := ℝ) (E := ℝ)
    (1 : ℝ) ∈ invariantSubmodule (1 : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ)) ∧
    (1 : ℝ) ∉ complementSubmodule (1 : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ)) ∧
    (1 : ℝ) ∉ invariantSubmodule signLinearIsometryRep ∧
    (1 : ℝ) ∈ complementSubmodule signLinearIsometryRep ∧
    ‖invariantProj hR (1 : ℤˣ →* (ℝ ≃ₗᵢ[ℝ] ℝ))‖ = 1 ∧
    ‖invariantProj hR signLinearIsometryRep‖ = 0 := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [complementSubmodule_trivial_real]; simp
  · rw [invariantSubmodule_signLinearIsometryRep]; simp
  · rw [complementSubmodule_signLinearIsometryRep]; trivial
  · rw [invariantProj_trivial_real, ContinuousLinearMap.norm_id]
  · rw [invariantProj_signLinearIsometryRep, norm_zero]

end Witnesses

end NormedSpace
