module

public import PaperLib.Geometry.PlanarCurve.NConvexTiling

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Circle.Degree

/-!
# Convex-Arc Injectivity Under Finite Self-Intersections and `n`-Convex Closure

Topological and geometric properties of `n`-convex planar curves in
`EuclideanSpace ℝ (Fin 2)` extending `PaperLib.Geometry.PlanarCurve.NConvexTiling`:

1. **Closure properties of `IsNConvexCurve`**: restriction to closed subintervals
   (`Geometry.IsNConvexCurve.mono_Icc`), parameter reversal `t ↦ a + b - t`
   (`Geometry.IsNConvexCurve.reverse`), and postcomposition with invertible affine equivalences
   (`Geometry.IsNConvexCurve.comp_affineEquiv`).
2. **Injectivity from finite self-intersections**: `Geometry.HasFiniteSelfIntersections`,
   affine-line containment for empty-interior planar convex sets
   (`Geometry.frontier_subset_span_of_interior_empty`), and open-interval injectivity of any
   continuous convex curve arc having only finitely many interior self-intersection pairs
   (`Geometry.injOn_Ioo_of_isConvexCurveArc_of_hasFiniteSelfIntersections`).
3. **Partition additivity and `n`-convex rectifiability**: subdivision additivity of
   `curveLength` along strictly increasing partitions (`Geometry.curveLength_domRestrict_partition`)
   and rectifiability of any `n`-convex planar curve with finitely many self-intersections
   (`Geometry.isRectifiableCurve_domRestrict_of_isNConvexCurve_of_hasFiniteSelfIntersections`).

## Main declarations

* `Geometry.IsNConvexCurve.mono_Icc`, `Geometry.IsNConvexCurve.reverse`,
  `Geometry.IsNConvexCurve.comp_affineEquiv`
* `Geometry.HasFiniteSelfIntersections`, `Geometry.HasFiniteSelfIntersections.mono_Ioo`,
  `Geometry.HasFiniteSelfIntersections.comp_injective`,
  `Geometry.hasFiniteSelfIntersections_of_injOn`
* `Geometry.frontier_subset_span_of_interior_empty`,
  `Geometry.injOn_Ioo_of_isConvexCurveArc_of_hasFiniteSelfIntersections`
* `Geometry.Icc_eq_iUnion_partition`, `Geometry.curveLength_domRestrict_partition`,
  `Geometry.curveLength_domRestrict_affine_segment`,
  `Geometry.isRectifiableCurve_domRestrict_of_isNConvexCurve_of_hasFiniteSelfIntersections`
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace unitInterval

namespace Geometry

/-! ### Part 1: `IsNConvexCurve` Closure Properties -/

section NConvexExtensions

/-- Restricting an `n`-convex curve on `[a, b]` to `[u, v] ⊆ [a, b]` (`u < v`) yields an
`n`-convex curve on `[u, v]`. -/
theorem IsNConvexCurve.mono_Icc {n : ℕ} {a b u v : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsNConvexCurve n a b β) (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) :
    IsNConvexCurve n u v β := by
  classical
  rw [isNConvexCurve_iff] at h; rcases h with ⟨_, hcont, t, ht_mono, ht0, htn, harc⟩
  let c : Fin (n + 1) → ℝ := fun i ↦ max u (min v (t i))
  have hc0 : c 0 = u := by dsimp [c]; rw [ht0, min_eq_right (hau.trans huv.le), max_eq_left hau]
  have hcn : c (Fin.last n) = v := by dsimp [c]; rw [htn, min_eq_left hvb, max_eq_right huv.le]
  let P := Finset.univ.image c
  have hu_mem : u ∈ P := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hc0⟩
  have hv_mem : v ∈ P := Finset.mem_image.mpr ⟨Fin.last n, Finset.mem_univ _, hcn⟩
  have hP_sub : ∀ x ∈ P, x ∈ Icc u v := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨le_max_left _ _, max_le huv.le (min_le_left _ _)⟩
  have hcard_ge : 2 ≤ P.card := (Finset.card_pair huv.ne).symm ▸ Finset.card_le_card fun x hx ↦
    (Finset.mem_insert.mp hx).elim (· ▸ hu_mem) fun hx' ↦ (Finset.mem_singleton.mp hx') ▸ hv_mem
  have hcard_le : P.card ≤ n + 1 := (Finset.card_image_le).trans (by simp)
  set m := P.card - 1; have hm_eq : P.card = m + 1 := by omega
  have hm_le : m ≤ n := by change P.card - 1 ≤ n; omega
  let τ : Fin (m + 1) → ℝ := fun k ↦ P.orderEmbOfFin hm_eq k
  have hτ_mono : StrictMono τ := (P.orderEmbOfFin hm_eq).strictMono
  have hτ_range : range τ = (P : Set ℝ) := P.range_orderEmbOfFin hm_eq
  have hτ0 : τ 0 = u := by
    obtain ⟨k, hk⟩ : u ∈ range τ := hτ_range.symm ▸ Finset.mem_coe.mpr hu_mem
    exact le_antisymm (hk ▸ hτ_mono.monotone (Fin.zero_le k))
      (hP_sub _ (P.orderEmbOfFin_mem hm_eq 0)).1
  have hτm : τ (Fin.last m) = v := by
    obtain ⟨k, hk⟩ : v ∈ range τ := hτ_range.symm ▸ Finset.mem_coe.mpr hv_mem
    exact le_antisymm (hP_sub _ (P.orderEmbOfFin_mem hm_eq (Fin.last m))).2
      (hk ▸ hτ_mono.monotone (Fin.le_last k))
  refine IsNConvexCurve.mono_nat hm_le ?_; rw [isNConvexCurve_iff]
  refine ⟨huv, hcont.mono (Icc_subset_Icc hau hvb), τ, hτ_mono, hτ0, hτm, fun j ↦ ?_⟩
  have hj_lt := hτ_mono j.castSucc_lt_succ
  have hj_le_v := (hP_sub _ (P.orderEmbOfFin_mem hm_eq j.succ)).2
  have hu_le_j := (hP_sub _ (P.orderEmbOfFin_mem hm_eq j.castSucc)).1
  let S := Finset.univ.filter fun i : Fin (n + 1) ↦ c i ≤ τ j.castSucc
  have h0S : (0 : Fin (n + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0 ▸ hu_le_j⟩
  let i₀ := S.max' ⟨0, h0S⟩
  have hi₀_le : c i₀ ≤ τ j.castSucc := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
  have hi₀_lt : i₀ < Fin.last n :=
    lt_of_le_of_ne (Fin.le_last i₀) fun heq ↦ by rw [heq, hcn] at hi₀_le; linarith
  let k : Fin n := ⟨i₀.1, by have := Fin.lt_last_iff_ne_last.mp hi₀_lt; omega⟩
  have hk_succ_gt : τ j.castSucc < c k.succ := by
    by_contra hle; push Not at hle
    exact (Fin.mk_lt_mk.mpr (by simp [k] : i₀.1 < k.succ.1)).not_ge
      (S.le_max' k.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
  have hk_succ_ge : τ j.succ ≤ c k.succ := by
    obtain ⟨r, hr⟩ : c k.succ ∈ range τ :=
      hτ_range.symm ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem c (Finset.mem_univ _))
    have hjr := hτ_mono.lt_iff_lt.mp (hr.symm ▸ hk_succ_gt)
    have hjr_succ : j.succ ≤ r := by
      change j.1 + 1 ≤ r.1; have : j.castSucc.1 < r.1 := hjr; rw [Fin.val_castSucc] at this; omega
    exact hr ▸ hτ_mono.monotone hjr_succ
  have ht_lo : t k.castSucc ≤ τ j.castSucc := by
    rw [show k.castSucc = i₀ from Fin.ext rfl]; dsimp only [c] at hi₀_le
    have hmin_lt := (le_max_right u _).trans_lt (hi₀_le.trans_lt (hj_lt.trans_le hj_le_v))
    have ht_lt_v : t i₀ < v := by
      by_contra hge; push Not at hge; rw [min_eq_left hge] at hmin_lt; exact lt_irrefl _ hmin_lt
    rw [min_eq_right ht_lt_v.le] at hi₀_le; exact (le_max_right u _).trans hi₀_le
  have ht_hi : τ j.succ ≤ t k.succ := by
    dsimp only [c] at hk_succ_ge; have hu_lt := hu_le_j.trans_lt (hj_lt.trans_le hk_succ_ge)
    have hmin_gt : u < min v (t k.succ) := by
      by_contra hle; push Not at hle; rw [max_eq_left hle] at hu_lt; exact lt_irrefl _ hu_lt
    rw [max_eq_right hmin_gt.le] at hk_succ_ge; exact hk_succ_ge.trans (min_le_right _ _)
  exact (harc k).mono (Set.image_mono (Icc_subset_Icc ht_lo ht_hi))

/-- Reversing the time parameter `t ↦ a + b - t` preserves `n`-convexity on `[a, b]`. -/
theorem IsNConvexCurve.reverse {n : ℕ} {a b : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsNConvexCurve n a b β) : IsNConvexCurve n a b (fun t ↦ β (a + b - t)) := by
  rw [isNConvexCurve_iff] at h ⊢; rcases h with ⟨hab, hcont, t, ht_mono, ht0, htn, harc⟩
  let t' : Fin (n + 1) → ℝ := fun i ↦ a + b - t (Fin.rev i)
  refine ⟨hab, hcont.comp (continuous_const.sub continuous_id).continuousOn fun _ hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩, t',
    fun _ _ hij ↦ by dsimp [t']; linarith [ht_mono (Fin.rev_lt_rev.mpr hij)],
    by dsimp [t']; rw [Fin.rev_zero, htn]; ring, by dsimp [t']; rw [Fin.rev_last, ht0]; ring,
    fun j ↦ ?_⟩
  let j' := Fin.rev j
  have hrc : Fin.rev j.castSucc = j'.succ := by ext; simp [j', Fin.val_castSucc]; omega
  have hrs : Fin.rev j.succ = j'.castSucc := by ext; simp [j', Fin.val_castSucc]
  have himg : (fun x ↦ β (a + b - x)) '' Icc (t' j.castSucc) (t' j.succ) =
      β '' Icc (t j'.castSucc) (t j'.succ) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨a + b - x, ⟨by have h1 := hx.2; dsimp [t'] at h1; rw [hrs] at h1; linarith,
        by have h2 := hx.1; dsimp [t'] at h2; rw [hrc] at h2; linarith⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨a + b - x, ⟨by dsimp [t']; rw [hrc]; linarith [hx.2],
        by dsimp [t']; rw [hrs]; linarith [hx.1]⟩, by ring_nf⟩
  rw [himg]; exact harc j'

/-- Postcomposing an `n`-convex curve with an invertible affine equivalence preserves
`n`-convexity. -/
theorem IsNConvexCurve.comp_affineEquiv
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    {n : ℕ} {a b : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)} (h : IsNConvexCurve n a b β) :
    IsNConvexCurve n a b (fun t ↦ e (β t)) := by
  rw [isNConvexCurve_iff] at h ⊢; rcases h with ⟨hab, hcont, t, ht_mono, ht0, htn, harc⟩
  have he_cont : Continuous (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
    rw [show (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
        fun x ↦ e.linear.toContinuousLinearEquiv x + e 0 from funext fun x ↦ by
      have hmap := (e.map_vadd 0 x).symm
      change e x = e.linear.toContinuousLinearEquiv x + e 0
      simpa [vadd_eq_add, add_comm] using hmap.symm]
    exact e.linear.toContinuousLinearEquiv.continuous.add continuous_const
  refine ⟨hab, he_cont.comp_continuousOn hcont, t, ht_mono, ht0, htn, fun j ↦ ?_⟩
  rw [← Set.image_image (fun x ↦ e x) β (Icc (t j.castSucc) (t j.succ))]
  exact (harc j).comp_affineEquiv e

end NConvexExtensions

/-! ### Part 2: Convex-Arc Injectivity from Finite Self-Intersections -/

section SelfIntersections

/-- A curve `β : ℝ → EuclideanSpace ℝ (Fin 2)` has *finitely many self-intersections* on `(a, b)`
if `{(t₁, t₂) | a < t₁ < t₂ < b ∧ β t₁ = β t₂}` is finite. -/
def HasFiniteSelfIntersections (a b : ℝ) (β : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ({p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a b ∧ p.1 < p.2 ∧ β p.1 = β p.2}).Finite

theorem hasFiniteSelfIntersections_def (a b : ℝ) (β : ℝ → EuclideanSpace ℝ (Fin 2)) :
    HasFiniteSelfIntersections a b β =
      ({p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a b ∧ p.1 < p.2 ∧ β p.1 = β p.2}).Finite := by
  rfl

@[simp, grind =] theorem hasFiniteSelfIntersections_iff
    {a b : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)} :
    HasFiniteSelfIntersections a b β ↔
      ({p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a b ∧ p.1 < p.2 ∧ β p.1 = β p.2}).Finite := by
  rfl

/-- Having finitely many self-intersections restricts to any subinterval `[u, v] ⊆ [a, b]`. -/
theorem HasFiniteSelfIntersections.mono_Ioo {a b u v : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : HasFiniteSelfIntersections a b β) (hau : a ≤ u) (hvb : v ≤ b) :
    HasFiniteSelfIntersections u v β := by
  rw [hasFiniteSelfIntersections_iff] at h ⊢
  exact h.subset fun _ hp ↦ ⟨Ioo_subset_Ioo hau hvb hp.1, Ioo_subset_Ioo hau hvb hp.2.1, hp.2.2⟩

/-- Postcomposition with an injective map preserves `HasFiniteSelfIntersections`. -/
theorem HasFiniteSelfIntersections.comp_injective {a b : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : Function.Injective f) (h : HasFiniteSelfIntersections a b β) :
    HasFiniteSelfIntersections a b (fun t ↦ f (β t)) := by
  rw [hasFiniteSelfIntersections_iff] at h ⊢
  exact h.subset fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, hf hp.2.2.2⟩

/-- Every curve injective on `(a, b)` has finitely many self-intersections on `(a, b)`. -/
theorem hasFiniteSelfIntersections_of_injOn {a b : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hinj : InjOn β (Ioo a b)) : HasFiniteSelfIntersections a b β := by
  have hempty :
      {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a b ∧ p.1 < p.2 ∧ β p.1 = β p.2} = ∅ := by
    ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun h1 h2 h12 heq ↦ h12.ne (hinj h1 h2 heq)
  rw [hasFiniteSelfIntersections_iff, hempty]; exact Set.finite_empty

private lemma ivt_Ioo_local {f : ℝ → ℝ} {a b x y d : ℝ} (hcont : ContinuousOn f (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y)
    (hd : (f x < d ∧ d < f y) ∨ (f y < d ∧ d < f x)) : ∃ r ∈ Ioo x y, f r = d := by
  have open_mem {r} (hr : r ∈ Icc x y) (hn1 : f r ≠ f x) (hn2 : f r ≠ f y) : r ∈ Ioo x y :=
    ⟨lt_of_le_of_ne hr.1 (by rintro rfl; exact hn1 rfl),
      lt_of_le_of_ne hr.2 (by rintro rfl; exact hn2 rfl)⟩
  rcases hd with ⟨hxd, hdy⟩ | ⟨hyd, hdx⟩
  · obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hxy.le
      (hcont.mono (Icc_subset_Icc hx.1 hy.2)) ⟨hxd.le, hdy.le⟩
    exact ⟨r, open_mem hr (by linarith) (by linarith), hfr⟩
  · obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' hxy.le
      (hcont.mono (Icc_subset_Icc hx.1 hy.2)) ⟨hyd.le, hdx.le⟩
    exact ⟨r, open_mem hr (by linarith) (by linarith), hfr⟩

private lemma injOn_Ioo_of_continuousOn_real {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hfin : ({p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a b ∧ p.1 < p.2 ∧ f p.1 = f p.2}).Finite) :
    InjOn f (Ioo a b) := by
  classical
  by_contra hnot; simp only [InjOn, not_forall] at hnot
  obtain ⟨u, hu, v, hv, huv_eq, huv_ne⟩ := hnot
  wlog huv : u < v generalizing u v
  · exact this v hv u hu huv_eq.symm (Ne.symm huv_ne)
      (lt_of_le_of_ne (not_lt.mp huv) (Ne.symm huv_ne))
  by_cases hconst : ∀ s ∈ Ioo u v, f s = f u
  · have hsub : (fun s : ℝ ↦ (u, s)) '' Ioo u v ⊆
        {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a b ∧ p.1 < p.2 ∧ f p.1 = f p.2} := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨hu, Ioo_subset_Ioo hu.1.le hv.2.le hs, hs.1, (hconst s hs).symm⟩
    exact ((Ioo_infinite huv).image fun _ _ _ _ hxy ↦ (Prod.ext_iff.mp hxy).2) (hfin.subset hsub)
  · push Not at hconst; obtain ⟨w, hw, hfw⟩ := hconst
    wlog hlt : f w < f u generalizing f
    · exact this hcont.neg (hfin.subset fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, neg_inj.mp hp.2.2.2⟩)
        (by simp [huv_eq]) (fun heq ↦ hfw (neg_inj.mp heq))
        (neg_lt_neg (lt_of_le_of_ne (not_lt.mp hlt) hfw.symm))
    have hpair (y : ℝ) (hy : y ∈ Ioo (f w) (f u)) :
        ∃ t₁ ∈ Ioo u w, ∃ t₂ ∈ Ioo w v, f t₁ = y ∧ f t₂ = y := by
      obtain ⟨t₁, ht₁, hft₁⟩ := ivt_Ioo_local hcont (Ioo_subset_Icc_self hu)
        (Ioo_subset_Icc_self (Ioo_subset_Ioo hu.1.le hv.2.le hw)) hw.1 (Or.inr ⟨hy.1, hy.2⟩)
      obtain ⟨t₂, ht₂, hft₂⟩ := ivt_Ioo_local hcont
        (Ioo_subset_Icc_self (Ioo_subset_Ioo hu.1.le hv.2.le hw))
        (Ioo_subset_Icc_self hv) hw.2 (Or.inl ⟨hy.1, huv_eq ▸ hy.2⟩)
      exact ⟨t₁, ht₁, t₂, ht₂, hft₁, hft₂⟩
    choose! t₁ ht₁ t₂ ht₂ hft₁ hft₂ using hpair
    let Φ : ℝ → ℝ × ℝ := fun y ↦ (t₁ y, t₂ y)
    have hsub : Φ '' Ioo (f w) (f u) ⊆
        {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a b ∧ p.1 < p.2 ∧ f p.1 = f p.2} := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨hu.1.trans (ht₁ y hy).1, (ht₁ y hy).2.trans (hw.2.trans hv.2)⟩,
        ⟨(hu.1.trans hw.1).trans (ht₂ y hy).1, (ht₂ y hy).2.trans hv.2⟩,
        (ht₁ y hy).2.trans (ht₂ y hy).1, (hft₁ y hy).trans (hft₂ y hy).symm⟩
    have hΦ_inj : InjOn Φ (Ioo (f w) (f u)) := fun y₁ hy₁ y₂ hy₂ heq ↦ by
      have h1 : t₁ y₁ = t₁ y₂ := congrArg Prod.fst heq
      rw [← hft₁ y₁ hy₁, ← hft₁ y₂ hy₂, h1]
    exact ((Ioo_infinite hlt).image hΦ_inj) (hfin.subset hsub)

private lemma exists_nhds_image_of_continuousOn_injOn {f : ℝ → ℝ} {c s d : ℝ}
    (hcs : c < s) (hsd : s < d) (hcont : ContinuousOn f (Icc c d)) (hinj : InjOn f (Ioo c d)) :
    ∃ ε > 0, Ioo (f s - ε) (f s + ε) ⊆ f '' Ioo c d := by
  let u := (c + s) / 2; let v := (s + d) / 2
  have hu_mem : u ∈ Ioo c d := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hs_mem : s ∈ Ioo c d := ⟨hcs, hsd⟩
  have hv_mem : v ∈ Ioo c d := ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  have hus : u < s := by dsimp [u]; linarith
  have hsv : s < v := by dsimp [v]; linarith
  have hnot_peak (g : ℝ → ℝ) (hg : ContinuousOn g (Icc c d)) (hgi : InjOn g (Ioo c d)) :
      ¬ (g u < g s ∧ g v < g s) := by
    rintro ⟨h1, h2⟩; let y := (max (g u) (g v) + g s) / 2
    obtain ⟨r₁, hr₁, hgr₁⟩ := ivt_Ioo_local hg (Ioo_subset_Icc_self hu_mem)
      (Ioo_subset_Icc_self hs_mem) hus (d := y) (Or.inl ⟨by
        dsimp [y]; linarith [le_max_left (g u) (g v)], by dsimp [y]; linarith [max_lt h1 h2]⟩)
    obtain ⟨r₂, hr₂, hgr₂⟩ := ivt_Ioo_local hg (Ioo_subset_Icc_self hs_mem)
      (Ioo_subset_Icc_self hv_mem) hsv (d := y) (Or.inr ⟨by
        dsimp [y]; linarith [le_max_right (g u) (g v)], by dsimp [y]; linarith [max_lt h1 h2]⟩)
    exact (hr₁.2.trans hr₂.1).ne (hgi (Ioo_subset_Ioo hu_mem.1.le hs_mem.2.le hr₁)
      (Ioo_subset_Ioo hs_mem.1.le hv_mem.2.le hr₂) (hgr₁.trans hgr₂.symm))
  have hne_us : f u ≠ f s := fun h ↦ hus.ne (hinj hu_mem hs_mem h)
  have hne_sv : f s ≠ f v := fun h ↦ hsv.ne (hinj hs_mem hv_mem h)
  have hmono_triple : (f u < f s ∧ f s < f v) ∨ (f v < f s ∧ f s < f u) := by
    rcases lt_or_gt_of_ne hne_us with h1 | h1 <;> rcases lt_or_gt_of_ne hne_sv with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact False.elim (hnot_peak f hcont hinj ⟨h1, h2⟩)
    · exact False.elim (hnot_peak (-f) hcont.neg (fun x hx y hy h ↦ hinj hx hy (neg_inj.mp h))
        ⟨neg_lt_neg h1, neg_lt_neg h2⟩)
    · exact Or.inr ⟨h2, h1⟩
  wlog hinc : f u < f s ∧ f s < f v generalizing f
  · obtain ⟨ε, hε, hsub⟩ := this hcont.neg (fun x hx y hy h ↦ hinj hx hy (neg_inj.mp h))
      (fun h ↦ hne_us (neg_inj.mp h)) (fun h ↦ hne_sv (neg_inj.mp h))
      (Or.inl ⟨neg_lt_neg (hmono_triple.resolve_left hinc).2,
        neg_lt_neg (hmono_triple.resolve_left hinc).1⟩)
      ⟨neg_lt_neg (hmono_triple.resolve_left hinc).2,
        neg_lt_neg (hmono_triple.resolve_left hinc).1⟩
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    obtain ⟨r, hr, hfr⟩ := hsub (a := -y)
      ⟨by change -f s - ε < -y; linarith [hy.2], by change -y < -f s + ε; linarith [hy.1]⟩
    exact ⟨r, hr, by change -f r = -y at hfr; linarith⟩
  refine ⟨min (f s - f u) (f v - f s), lt_min (sub_pos.mpr hinc.1) (sub_pos.mpr hinc.2),
    fun y hy ↦ ?_⟩
  have hy_lo : f u < y := by linarith [hy.1, min_le_left (f s - f u) (f v - f s)]
  have hy_hi : y < f v := by linarith [hy.2, min_le_right (f s - f u) (f v - f s)]
  rcases lt_trichotomy y (f s) with hlt | rfl | hgt
  · obtain ⟨r, hr, hfr⟩ := ivt_Ioo_local hcont (Ioo_subset_Icc_self hu_mem)
      (Ioo_subset_Icc_self hs_mem) hus (Or.inl ⟨hy_lo, hlt⟩)
    exact ⟨r, Ioo_subset_Ioo hu_mem.1.le hs_mem.2.le hr, hfr⟩
  · exact ⟨s, hs_mem, rfl⟩
  · obtain ⟨r, hr, hfr⟩ := ivt_Ioo_local hcont (Ioo_subset_Icc_self hs_mem)
      (Ioo_subset_Icc_self hv_mem) hsv (Or.inl ⟨hgt, hy_hi⟩)
    exact ⟨r, Ioo_subset_Ioo hs_mem.1.le hv_mem.2.le hr, hfr⟩

/-- If a nonempty convex subset `K` of `EuclideanSpace ℝ (Fin 2)` has empty interior, then
`frontier K` is contained in a single affine line `x₀ + ℝ ∙ w` (`w ≠ 0`). -/
theorem frontier_subset_span_of_interior_empty
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex ℝ K) (hK_empty : interior K = ∅)
    (hK_ne : K.Nonempty) :
    ∃ x₀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 ∧
      ∀ y ∈ frontier K, y - x₀ ∈ Submodule.span ℝ {w} := by
  obtain ⟨p₀, hp₀⟩ := hK_ne
  suffices hline : ∃ x₀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧ ∀ y ∈ K, ∃ r : ℝ, y = x₀ + r • u by
    obtain ⟨x₀, w, hw, h⟩ := hline
    have hfr := frontier_subset_closure.trans <| closure_minimal (fun y hy ↦ by
      obtain ⟨r, rfl⟩ := h y hy
      exact Submodule.mem_span_singleton.mpr ⟨r, (add_sub_cancel_left x₀ (r • w)).symm⟩)
      ((Submodule.span ℝ {w}).isClosed_of_finiteDimensional.preimage
        (continuous_id.sub (continuous_const (y := x₀))))
    exact ⟨x₀, w, hw, fun y hy ↦ hfr hy⟩
  by_cases hsub : ∀ p₁ ∈ K, p₁ = p₀
  · exact ⟨p₀, !₂[1, 0], fun h ↦ by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h,
      fun y hy ↦ ⟨0, by simp [hsub y hy]⟩⟩
  · push Not at hsub; obtain ⟨p₁, hp₁, hp₁_ne⟩ := hsub
    set u := p₁ - p₀; have hu_ne : u ≠ 0 := sub_ne_zero.mpr hp₁_ne
    by_cases hline : ∀ p₂ ∈ K, ∃ r : ℝ, p₂ = p₀ + r • u
    · exact ⟨p₀, u, hu_ne, hline⟩
    · push Not at hline; obtain ⟨p₂, hp₂, hp₂_not⟩ := hline; set v := p₂ - p₀
      let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun z ↦ z 0 • u + z 1 • v
          map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul]; abel
          map_smul' := fun c x ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
      have hL_inj : Function.Injective L := by
        rw [injective_iff_map_eq_zero]; intro z hz; have hsum : z 0 • u + z 1 • v = 0 := hz
        by_cases hz1 : z 1 = 0
        · rw [hz1, zero_smul, add_zero] at hsum
          have hz0 := (smul_eq_zero.mp hsum).resolve_right hu_ne
          ext i; fin_cases i <;> simpa using ‹_›
        · exfalso; apply hp₂_not (-z 0 / z 1); exact eq_add_of_sub_eq' <| by
            calc v = (z 1)⁻¹ • (z 1 • v) := (inv_smul_smul₀ hz1 v).symm
              _ = (z 1)⁻¹ • (-(z 0 • u)) := by rw [eq_neg_of_add_eq_zero_right hsum]
              _ = (-z 0 / z 1) • u := by rw [smul_neg, smul_smul, neg_div, neg_smul]; ring_nf
      let e := ((LinearEquiv.ofBijective L ⟨hL_inj,
        LinearMap.injective_iff_surjective.mp hL_inj⟩).toContinuousLinearEquiv).toHomeomorph.trans
        (Homeomorph.addLeft p₀)
      let T : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1}
      have hT_sub : e '' T ⊆ K := by
        rintro _ ⟨z, hz, rfl⟩; have hne1 : 1 - z 1 ≠ 0 := by linarith [hz.1, hz.2.2]
        have hconv1 := @hK p₀ hp₀ p₁ hp₁ ((1 - z 0 - z 1) / (1 - z 1)) (z 0 / (1 - z 1))
          (div_nonneg (by linarith [hz.2.2]) (by linarith [hz.1, hz.2.2]))
          (div_nonneg hz.1.le (by linarith [hz.1, hz.2.2])) (by field_simp [hne1]; ring)
        have hconv2 := @hK _ hconv1 p₂ hp₂ (1 - z 1) (z 1)
          (by linarith [hz.1, hz.2.2]) hz.2.1.le (sub_add_cancel _ _)
        rwa [show e z = (1 - z 1) • (((1 - z 0 - z 1) / (1 - z 1)) • p₀ +
            (z 0 / (1 - z 1)) • p₁) + z 1 • p₂ by
          change p₀ + (z 0 • (p₁ - p₀) + z 1 • (p₂ - p₀)) = _
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne1,
            mul_div_cancel₀ _ hne1]; module]
      have hT_open : IsOpen T :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
          ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).inter
            (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.add
              (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous) continuous_const))
      have hne_int : e !₂[(1 / 4 : ℝ), 1 / 4] ∈ interior K :=
        interior_maximal hT_sub (e.isOpenMap T hT_open) ⟨!₂[1 / 4, 1 / 4], by
          simp only [T, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num, rfl⟩
      rw [hK_empty] at hne_int; exact hne_int.elim

private lemma exists_angleLift_on_Icc {a b : ℝ} (hab : a < b)
    {β : ℝ → EuclideanSpace ℝ (Fin 2)} (hcont : ContinuousOn β (Icc a b))
    {q₀ : EuclideanSpace ℝ (Fin 2)} (hne : ∀ t ∈ Icc a b, β t ≠ q₀) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ t ∈ Icc a b, (Circle.exp (θ t) : ℂ) =
      (‖β t - q₀‖⁻¹ : ℝ) • (↑(β t 0 - q₀ 0) + ↑(β t 1 - q₀ 1) * Complex.I)) := by
  let toC : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦ ↑(p 0 - q₀ 0) + ↑(p 1 - q₀ 1) * Complex.I
  have htoC_cont : Continuous toC :=
    (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.sub
      continuous_const)).add ((Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.sub continuous_const)).mul continuous_const)
  have htoC_norm (p : EuclideanSpace ℝ (Fin 2)) : ‖toC p‖ = ‖p - q₀‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, Fin.sum_univ_two]; simp [toC, PiLp.sub_apply]; ring
  have htoC_ne {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ q₀) : toC p ≠ 0 := by
    rw [← norm_ne_zero_iff, htoC_norm, norm_ne_zero_iff]; exact sub_ne_zero.mpr hp
  let param : I → ℝ := fun s ↦ a + (s : ℝ) * (b - a)
  have hparam_mem (s : I) : param s ∈ Icc a b :=
    ⟨by dsimp [param]; nlinarith [s.2.1, hab], by dsimp [param]; nlinarith [s.2.2, hab]⟩
  let unitC : I → Circle := fun s ↦ ⟨(‖toC (β (param s))‖⁻¹ : ℝ) • toC (β (param s)), by
    refine mem_sphere_zero_iff_norm.mpr ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr (htoC_ne (hne _ (hparam_mem s)))⟩
  have hunitC_cont : Continuous unitC := Continuous.subtype_mk (by
    have hβp := htoC_cont.comp (hcont.comp_continuous
      (continuous_const.add (continuous_subtype_val.mul continuous_const)) hparam_mem)
    exact (hβp.norm.inv₀ fun s ↦ norm_ne_zero_iff.mpr (htoC_ne (hne _ (hparam_mem s)))).smul hβp) _
  obtain ⟨Θ, hΘ⟩ := Circle.exists_lift (⟨⟨unitC, hunitC_cont⟩, rfl, rfl⟩ : Path (unitC 0) (unitC 1))
  refine ⟨fun t ↦ Θ (Set.projIcc 0 1 zero_le_one ((t - a) / (b - a))),
    Θ.continuous.comp (continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)),
    fun t ht ↦ ?_⟩
  have hs_mem : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ht.1)
    (sub_pos.mpr hab).le, div_le_one_of_le₀ (sub_le_sub_right ht.2 a) (sub_pos.mpr hab).le⟩
  have hpt : param (Set.projIcc 0 1 zero_le_one ((t - a) / (b - a))) = t := by
    dsimp [param]; rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hs_mem)]
    field_simp [(sub_pos.mpr hab).ne']; ring
  have hlift : (Circle.exp (Θ (Set.projIcc 0 1 zero_le_one ((t - a) / (b - a)))) : ℂ) =
      (unitC (Set.projIcc 0 1 zero_le_one ((t - a) / (b - a))) : ℂ) :=
    congrArg (fun z : Circle ↦ (z : ℂ)) (hΘ _)
  dsimp [unitC] at hlift; rwa [hpt, htoC_norm] at hlift

private lemma radial_inj_of_convex_frontier {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex ℝ K) {q₀ : EuclideanSpace ℝ (Fin 2)} (hq₀ : q₀ ∈ interior K)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (hp₁ : p₁ ∈ frontier K) (hp₂ : p₂ ∈ frontier K)
    (hdir : ‖p₁ - q₀‖⁻¹ • (p₁ - q₀) = ‖p₂ - q₀‖⁻¹ • (p₂ - q₀)) : p₁ = p₂ := by
  have h_not_lt {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier K) (hy : y ∈ frontier K)
      (hxy : ‖x - q₀‖⁻¹ • (x - q₀) = ‖y - q₀‖⁻¹ • (y - q₀)) : ¬ ‖x - q₀‖ < ‖y - q₀‖ := by
    intro hlt
    have hr1 : 0 < ‖x - q₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hx.2 (h ▸ hq₀))
    have hr2 : 0 < ‖y - q₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy.2 (h ▸ hq₀))
    have hvec := congrArg (‖x - q₀‖ • ·) hxy
    rw [smul_smul, mul_inv_cancel₀ hr1.ne', one_smul, smul_smul] at hvec
    have hcomb : x = (1 - ‖x - q₀‖ / ‖y - q₀‖) • q₀ + (‖x - q₀‖ / ‖y - q₀‖) • y := by
      calc x = q₀ + (x - q₀) := by abel
        _ = q₀ + (‖x - q₀‖ / ‖y - q₀‖) • (y - q₀) := by nth_rw 1 [hvec]; rw [div_eq_mul_inv]
        _ = _ := by rw [smul_sub, sub_smul, one_smul]; abel
    exact hx.2 (hcomb ▸ hK.combo_interior_closure_mem_interior hq₀ hy.1
      (sub_pos.mpr ((div_lt_one hr2).mpr hlt)) (div_pos hr1 hr2).le (sub_add_cancel _ _))
  have heq := le_antisymm (not_lt.mp (h_not_lt hp₂ hp₁ hdir.symm))
    (not_lt.mp (h_not_lt hp₁ hp₂ hdir))
  have hr1 : 0 < ‖p₁ - q₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hp₁.2 (h ▸ hq₀))
  have hvec := congrArg (‖p₁ - q₀‖ • ·) hdir
  rw [smul_smul, mul_inv_cancel₀ hr1.ne', one_smul, heq, smul_smul,
    mul_inv_cancel₀ (heq ▸ hr1.ne'), one_smul] at hvec; exact sub_left_inj.mp hvec

/-- A continuous convex curve arc with finitely many self-intersections on `(a, b)` is injective
on `(a, b)`. -/
theorem injOn_Ioo_of_isConvexCurveArc_of_hasFiniteSelfIntersections {a b : ℝ}
    {β : ℝ → EuclideanSpace ℝ (Fin 2)} (hab : a < b) (hcont : ContinuousOn β (Icc a b))
    (harc : IsConvexCurveArc (β '' Icc a b)) (hfin : HasFiniteSelfIntersections a b β) :
    InjOn β (Ioo a b) := by
  classical
  rw [hasFiniteSelfIntersections_iff] at hfin
  rw [isConvexCurveArc_iff] at harc; obtain ⟨K, hK, hsub⟩ := harc
  by_cases hKint : (interior K).Nonempty
  · obtain ⟨q₀, hq₀⟩ := hKint
    obtain ⟨θ, hθ_cont, hθ_exp⟩ :=
      exists_angleLift_on_Icc hab hcont fun t ht heq ↦ (hsub ⟨t, ht, rfl⟩).2 (heq ▸ hq₀)
    have hrad_inj : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
        Circle.exp (θ t₁) = Circle.exp (θ t₂) → β t₁ = β t₂ := fun t₁ ht₁ t₂ ht₂ hexp ↦ by
      have hexp' := congrArg Subtype.val hexp; rw [hθ_exp t₁ ht₁, hθ_exp t₂ ht₂] at hexp'
      have hdir : ‖β t₁ - q₀‖⁻¹ • (β t₁ - q₀) = ‖β t₂ - q₀‖⁻¹ • (β t₂ - q₀) := by
        have hre := congrArg Complex.re hexp'; have him := congrArg Complex.im hexp'
        simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, sub_self,
          add_zero, Complex.add_im, mul_one, zero_add] at hre him
        ext i; fin_cases i
        · simpa [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using hre
        · simpa [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using him
      exact radial_inj_of_convex_frontier hK hq₀ (hsub ⟨t₁, ht₁, rfl⟩) (hsub ⟨t₂, ht₂, rfl⟩) hdir
    by_contra hnot; simp only [InjOn, not_forall] at hnot
    obtain ⟨s₁, hs₁, s₂, hs₂, hs_eq, hs_ne⟩ := hnot
    wlog hs12 : s₁ < s₂ generalizing s₁ s₂
    · exact this s₂ hs₂ s₁ hs₁ hs_eq.symm (Ne.symm hs_ne)
        (lt_of_le_of_ne (not_lt.mp hs12) (Ne.symm hs_ne))
    have hexp_s : Circle.exp (θ s₁) = Circle.exp (θ s₂) := Subtype.ext <| by
      rw [hθ_exp s₁ (Ioo_subset_Icc_self hs₁), hθ_exp s₂ (Ioo_subset_Icc_self hs₂), hs_eq]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hexp_s.symm
    let δ := min (min (s₁ - a) (b - s₂)) ((s₂ - s₁) / 3) / 2
    have hδ_pos : 0 < δ := by
      have h1 := sub_pos.mpr hs₁.1; have h2 := sub_pos.mpr hs₂.2
      have h3 : 0 < (s₂ - s₁) / 3 := div_pos (sub_pos.mpr hs12) (by norm_num); positivity
    have hδ_sep : s₁ + δ < s₂ - δ := by
      have : δ ≤ (s₂ - s₁) / 6 :=
        (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans_eq (by ring); linarith
    have hδ_sa : δ ≤ (s₁ - a) / 2 :=
      div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    have hδ_bs : δ ≤ (b - s₂) / 2 :=
      div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    have hI1_sub : Icc (s₁ - δ) (s₁ + δ) ⊆ Ioo a b := fun _ ht ↦
      ⟨by linarith [hs₁.1, ht.1, hδ_sa], by linarith [hs₂.2, ht.2, hδ_sep, hδ_pos, hδ_bs]⟩
    have hI2_sub : Icc (s₂ - δ) (s₂ + δ) ⊆ Ioo a b := fun _ ht ↦
      ⟨by linarith [hs₁.1, ht.1, hδ_sep, hδ_pos, hδ_sa], by linarith [hs₂.2, ht.2, hδ_bs]⟩
    have hinj_sub {c d : ℝ} (hsub_I : Icc c d ⊆ Ioo a b) : InjOn θ (Ioo c d) :=
      injOn_Ioo_of_continuousOn_real hθ_cont.continuousOn <| hfin.subset fun _ hp ↦
        ⟨hsub_I (Ioo_subset_Icc_self hp.1), hsub_I (Ioo_subset_Icc_self hp.2.1), hp.2.2.1,
          hrad_inj _ (Ioo_subset_Icc_self (hsub_I (Ioo_subset_Icc_self hp.1)))
            _ (Ioo_subset_Icc_self (hsub_I (Ioo_subset_Icc_self hp.2.1))) (by rw [hp.2.2.2])⟩
    let g : ℝ → ℝ := fun t ↦ θ t + k * (2 * Real.pi)
    obtain ⟨ε₁, hε₁, hsub1⟩ := exists_nhds_image_of_continuousOn_injOn
      (by linarith : s₁ - δ < s₁) (by linarith : s₁ < s₁ + δ)
      (hθ_cont.continuousOn.add continuousOn_const : ContinuousOn g (Icc (s₁ - δ) (s₁ + δ)))
      (fun _ hx _ hy hxy ↦ hinj_sub hI1_sub hx hy (add_right_cancel hxy))
    obtain ⟨ε₂, hε₂, hsub2⟩ := exists_nhds_image_of_continuousOn_injOn
      (by linarith : s₂ - δ < s₂) (by linarith : s₂ < s₂ + δ)
      hθ_cont.continuousOn (hinj_sub hI2_sub)
    let ε := min ε₁ ε₂
    have hsub1' : Ioo (g s₁ - ε₁) (g s₁ + ε₁) ⊆ g '' Ioo (s₁ - δ) (s₁ + δ) := hsub1
    have hpair (y : ℝ) (hy : y ∈ Ioo (θ s₂ - ε) (θ s₂ + ε)) :
        ∃ t₁ ∈ Ioo (s₁ - δ) (s₁ + δ), ∃ t₂ ∈ Ioo (s₂ - δ) (s₂ + δ), g t₁ = y ∧ θ t₂ = y := by
      have hgs1 : g s₁ = θ s₂ := hk.symm
      obtain ⟨t₁, ht₁, hgt₁⟩ := @hsub1' y ⟨by rw [hgs1]; linarith [hy.1, min_le_left ε₁ ε₂],
        by rw [hgs1]; linarith [hy.2, min_le_left ε₁ ε₂]⟩
      obtain ⟨t₂, ht₂, hθt₂⟩ := @hsub2 y
        ⟨by linarith [hy.1, min_le_right ε₁ ε₂], by linarith [hy.2, min_le_right ε₁ ε₂]⟩
      exact ⟨t₁, ht₁, t₂, ht₂, hgt₁, hθt₂⟩
    choose! t₁ ht₁ t₂ ht₂ hgt₁ hθt₂ using hpair
    let Φ : ℝ → ℝ × ℝ := fun y ↦ (t₁ y, t₂ y)
    have hsub_Φ : Φ '' Ioo (θ s₂ - ε) (θ s₂ + ε) ⊆
        {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a b ∧ p.1 < p.2 ∧ β p.1 = β p.2} := by
      rintro _ ⟨y, hy, rfl⟩
      have ht1_ab := hI1_sub (Ioo_subset_Icc_self (ht₁ y hy))
      have ht2_ab := hI2_sub (Ioo_subset_Icc_self (ht₂ y hy))
      exact ⟨ht1_ab, ht2_ab, (ht₁ y hy).2.trans (hδ_sep.trans (ht₂ y hy).1),
        hrad_inj _ (Ioo_subset_Icc_self ht1_ab) _ (Ioo_subset_Icc_self ht2_ab)
          (Circle.exp_eq_exp.mpr ⟨-k, by
            have h1 : θ (t₁ y) + k * (2 * Real.pi) = θ (t₂ y) :=
              (hgt₁ y hy).trans (hθt₂ y hy).symm
            push_cast; linarith⟩)⟩
    have hΦ_inj : InjOn Φ (Ioo (θ s₂ - ε) (θ s₂ + ε)) := fun y₁ hy₁ y₂ hy₂ heq ↦ by
      have h1 : t₁ y₁ = t₁ y₂ := congrArg Prod.fst heq
      rw [← hgt₁ y₁ hy₁, ← hgt₁ y₂ hy₂, h1]
    exact ((Ioo_infinite (by linarith [lt_min hε₁ hε₂] : θ s₂ - ε < θ s₂ + ε)).image hΦ_inj)
      (hfin.subset hsub_Φ)
  · rw [not_nonempty_iff_eq_empty] at hKint
    have hK_ne : K.Nonempty := by
      have hba : β a ∈ frontier K := hsub ⟨a, left_mem_Icc.mpr hab.le, rfl⟩
      by_contra hKe; rw [not_nonempty_iff_eq_empty.mp hKe, frontier_empty] at hba; exact hba
    obtain ⟨x₀, w, hw_ne, hspan⟩ := frontier_subset_span_of_interior_empty hK hKint hK_ne
    let r : ℝ → ℝ := fun t ↦ ⟪β t - x₀, w⟫ / ‖w‖ ^ 2
    have hr_eq : ∀ t ∈ Icc a b, β t = x₀ + r t • w := fun t ht ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan _ (hsub ⟨t, ht, rfl⟩))
      have hbc : β t = x₀ + c • w := eq_add_of_sub_eq' hc.symm
      have hrc : r t = c := by
        dsimp [r]; rw [hbc, add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq,
          mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne))]
      rwa [hrc]
    have hr_cont : ContinuousOn r (Icc a b) :=
      show ContinuousOn (fun t ↦ ⟪β t - x₀, w⟫ / ‖w‖ ^ 2) (Icc a b) from
        ((hcont.sub continuousOn_const).inner continuousOn_const).div_const _
    have hr_inj := injOn_Ioo_of_continuousOn_real hr_cont
      (hfin.subset fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, by
        rw [hr_eq p.1 (Ioo_subset_Icc_self hp.1), hr_eq p.2 (Ioo_subset_Icc_self hp.2.1),
          hp.2.2.2]⟩)
    intro t₁ ht₁ t₂ ht₂ heq; apply hr_inj ht₁ ht₂; dsimp [r]; rw [heq]

end SelfIntersections

/-! ### Part 3: Partition Additivity and `n`-Convex Rectifiability -/

section Rectifiability

/-- Any closed interval `[τ 0, τ (Fin.last m)]` (`1 ≤ m`) equals the union of the subintervals
`[τ j.castSucc, τ j.succ]` along a strictly increasing partition `τ : Fin (m + 1) → ℝ`. -/
theorem Icc_eq_iUnion_partition {m : ℕ} (hm : 1 ≤ m) {τ : Fin (m + 1) → ℝ}
    (hτ_mono : StrictMono τ) :
    Icc (τ 0) (τ (Fin.last m)) = ⋃ j : Fin m, Icc (τ j.castSucc) (τ j.succ) := by
  ext x; constructor
  · rintro ⟨hx0, hxm⟩; rw [mem_iUnion]
    rcases eq_or_lt_of_le hxm with rfl | hx_lt
    · let j : Fin m := ⟨m - 1, by omega⟩
      exact ⟨j, hτ_mono.monotone (Fin.le_last j.castSucc),
        (show j.succ = Fin.last m from Fin.ext (by simp [j]; omega)) ▸ le_rfl⟩
    · let S := Finset.univ.filter fun i : Fin (m + 1) ↦ τ i ≤ x
      have h0S : (0 : Fin (m + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩
      let i₀ := S.max' ⟨0, h0S⟩
      have hi₀_le : τ i₀ ≤ x := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
      have hi₀_lt : i₀ < Fin.last m :=
        lt_of_le_of_ne (Fin.le_last i₀) fun heq ↦ by rw [heq] at hi₀_le; linarith
      let j : Fin m := ⟨i₀.1, by have := Fin.lt_last_iff_ne_last.mp hi₀_lt; omega⟩
      have hj_succ : x < τ j.succ := by
        by_contra hle; push Not at hle
        exact (Fin.mk_lt_mk.mpr (by simp [j] : i₀.1 < j.succ.1)).not_ge
          (S.le_max' j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
      exact ⟨j, (show j.castSucc = i₀ from Fin.ext rfl) ▸ hi₀_le, hj_succ.le⟩
  · intro hx; rw [mem_iUnion] at hx; obtain ⟨j, hj1, hj2⟩ := hx
    exact ⟨(hτ_mono.monotone (Fin.zero_le _)).trans hj1,
      hj2.trans (hτ_mono.monotone (Fin.le_last _))⟩

/-- Subdivision additivity of `curveLength` along a strictly increasing partition of
`[τ 0, τ (Fin.last m)]`. -/
theorem curveLength_domRestrict_partition {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X)
    {m : ℕ} {τ : Fin (m + 1) → ℝ} (hτ_mono : StrictMono τ) :
    curveLength ((Icc (τ 0) (τ (Fin.last m))).domRestrict γ) =
      ∑ j : Fin m, curveLength ((Icc (τ j.castSucc) (τ j.succ)).domRestrict γ) := by
  simp_rw [curveLength_domRestrict]
  let τ' : ℕ → ℝ := fun k ↦ if h : k < m + 1 then τ ⟨k, h⟩ else τ (Fin.last m)
  have hτ'_mono : Monotone τ' := fun i j hij ↦ by
    dsimp [τ']; split_ifs with hi hj hj
    · exact hτ_mono.monotone (Fin.mk_le_mk.mpr hij)
    · exact hτ_mono.monotone (Fin.le_last _)
    · omega
    · exact le_rfl
  have hτ'0 : τ' 0 = τ 0 := by dsimp only [τ']; split_ifs <;> [rfl; omega]
  have hτ'm : τ' m = τ (Fin.last m) := by dsimp only [τ']; split_ifs <;> [rfl; omega]
  have hτ'j (j : Fin m) : τ' j.1 = τ j.castSucc := by dsimp only [τ']; split_ifs <;> [rfl; omega]
  have hτ'js (j : Fin m) : τ' (j.1 + 1) = τ j.succ := by
    dsimp only [τ']; split_ifs <;> [rfl; omega]
  rw [← hτ'0, ← hτ'm, ← eVariationOn.sum' γ hτ'_mono, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hτ'j j, hτ'js j]

/-- Exact curve length `(v - u) * ‖w‖` of any curve agreeing on `[u, v]` (`u ≤ v`) with the affine
segment `t ↦ p + (t - u) • w`. -/
theorem curveLength_domRestrict_affine_segment {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : ℝ} (huv : u ≤ v) (γ : ℝ → E) (p w : E)
    (hγ : ∀ t ∈ Icc u v, γ t = p + (t - u) • w) :
    curveLength ((Icc u v).domRestrict γ) = ENNReal.ofReal ((v - u) * ‖w‖) := by
  rw [curveLength_domRestrict]; refine le_antisymm ?_ ?_
  · rw [eVariationOn]; refine iSup_le fun ⟨m, s, hs_mono, hs_mem⟩ ↦ ?_
    calc ∑ i ∈ Finset.range m, edist (γ (s (i + 1))) (γ (s i))
        = ∑ i ∈ Finset.range m, ENNReal.ofReal ((s (i + 1) - s i) * ‖w‖) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [edist_dist, dist_eq_norm, hγ _ (hs_mem (i + 1)), hγ _ (hs_mem i),
              show (p + (s (i + 1) - u) • w) - (p + (s i - u) • w) = (s (i + 1) - s i) • w by
                module, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr (hs_mono (Nat.le_succ i)))]
      _ = ENNReal.ofReal (∑ i ∈ Finset.range m, (s (i + 1) - s i) * ‖w‖) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            mul_nonneg (sub_nonneg.mpr (hs_mono (Nat.le_succ i))) (norm_nonneg w)).symm
      _ = ENNReal.ofReal ((s m - s 0) * ‖w‖) := by
          rw [← Finset.sum_mul, Finset.sum_range_sub (fun k ↦ s k)]
      _ ≤ ENNReal.ofReal ((v - u) * ‖w‖) := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by linarith [(hs_mem 0).1, (hs_mem m).2]) (norm_nonneg w))
  · have hed := eVariationOn.edist_le γ (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
    rw [edist_dist, dist_eq_norm, hγ u (left_mem_Icc.mpr huv), hγ v (right_mem_Icc.mpr huv),
      sub_self, zero_smul, add_zero] at hed
    rwa [show p - (p + (v - u) • w) = -((v - u) • w) by module, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at hed

/-- Every `n`-convex planar curve with finitely many self-intersections has rectifiable domain
restriction to `[a, b]`. -/
theorem isRectifiableCurve_domRestrict_of_isNConvexCurve_of_hasFiniteSelfIntersections
    {n : ℕ} {a b : ℝ} {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsNConvexCurve n a b β) (hfin : HasFiniteSelfIntersections a b β) :
    IsRectifiableCurve ((Icc a b).domRestrict β) := by
  rw [isNConvexCurve_iff] at h; rcases h with ⟨_, hcont, t, ht_mono, ht0, htn, harc⟩
  rw [isRectifiableCurve_iff, ← ht0, ← htn, curveLength_domRestrict_partition β ht_mono]
  refine ENNReal.sum_lt_top.mpr fun j _ ↦ ?_
  have hj_sub : Icc (t j.castSucc) (t j.succ) ⊆ Icc a b := Icc_subset_Icc
    (ht0 ▸ ht_mono.monotone (Fin.zero_le _)) (htn ▸ ht_mono.monotone (Fin.le_last _))
  have hinj_j := injOn_Ioo_of_isConvexCurveArc_of_hasFiniteSelfIntersections
    (ht_mono j.castSucc_lt_succ) (hcont.mono hj_sub) (harc j) (hfin.mono_Ioo
      (ht0 ▸ ht_mono.monotone (Fin.zero_le _)) (htn ▸ ht_mono.monotone (Fin.le_last _)))
  have hrect_j := isRectifiableCurve_domRestrict_of_isConvexCurveArc (ht_mono j.castSucc_lt_succ)
    (hcont.mono hj_sub) hinj_j (harc j)
  rwa [isRectifiableCurve_iff] at hrect_j

end Rectifiability

end Geometry

end
