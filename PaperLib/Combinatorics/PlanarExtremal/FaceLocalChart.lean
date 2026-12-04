module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarFaces
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import TauCeti.Topology.ClusterSet
import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import PaperLib.Topology.Path.Arc
import PaperLib.Topology.Path.ArcConnected
import PaperLib.Topology.Path.FirstHit
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Convex.ClusterSet
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.FilledHull
import TauCeti.Topology.JordanCurve.Path

/-!
# Topological Face Foundations and Unified Local Circle Charts for Planar Drawings

Foundational topological properties of faces in finite topological planar drawings `(H, ν, γ)` in
`ℂ`, proved under standard Lean axioms:

1. `SimpleGraph.isConnected_planarDrawingSet`: connectedness of the drawing trace.
2. `SimpleGraph.isSimplyConnected_faceSet`: simple connectedness of bounded faces.
3. `SimpleGraph.IsPlanarDrawing.exists_local_circle_chart_of_mem_edgeInterior`: unified local
   Schoenflies circle-arc chart around any edge interior point (bridge or non-bridge).
4. `SimpleGraph.IsPlanarDrawing.edgeInterior_subset_frontier_of_inter_nonempty`,
   `SimpleGraph.IsPlanarDrawing.locallyConnectedSpace_frontier_faceSet`, and
   `SimpleGraph.IsPlanarDrawing.exists_local_face_sides_of_mem_edgeInterior`: frontier
   completeness, local connectedness of face frontiers, and one- and two-sided preconnected
   approach.
-/

public section

open Set Function Metric
open scoped unitInterval Topology

namespace SimpleGraph

variable {V : Type*}

/-! ### 1. Connectedness of the drawing trace and simple connectedness of bounded faces -/

private lemma joinedIn_planarDrawingSet_of_walk {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} {u v : V} (w : H.Walk u v) :
    JoinedIn (planarDrawingSet H ν γ) (ν u) (ν v) := by
  induction w with
  | nil => exact JoinedIn.refl (mem_planarDrawingSet_iff.mpr (Or.inl ⟨_, rfl⟩))
  | @cons a b _ hab _ ih =>
    have hstep : JoinedIn (planarDrawingSet H ν γ) (ν a) (ν b) :=
      ⟨γ hab, fun t ↦ mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, mem_range_self t⟩)⟩
    exact hstep.trans ih

/-- The planar trace `planarDrawingSet H ν γ` of a connected graph is connected. -/
theorem isConnected_planarDrawingSet {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hConn : H.Connected) :
    IsConnected (planarDrawingSet H ν γ) := by
  obtain ⟨v₀⟩ := hConn.nonempty
  refine IsPathConnected.isConnected
    ⟨ν v₀, mem_planarDrawingSet_iff.mpr (Or.inl ⟨v₀, rfl⟩), fun y hy ↦ ?_⟩
  rcases mem_planarDrawingSet_iff.mp hy with ⟨v, rfl⟩ | ⟨a, b, hab, t, rfl⟩
  · obtain ⟨w⟩ := hConn v₀ v; exact joinedIn_planarDrawingSet_of_walk w
  · obtain ⟨w⟩ := hConn v₀ a
    exact (joinedIn_planarDrawingSet_of_walk w).trans
      ⟨((γ hab).subpath 0 t).cast (γ hab).source.symm rfl, fun _ ↦
        mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, mem_range_self _⟩)⟩

private lemma isConnected_faceSet {D : Set ℂ} (f : ConnectedComponents ↥Dᶜ) :
    IsConnected (faceSet D f) := by
  obtain ⟨x, hx, _, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f
  rw [hfeq]; exact isConnected_connectedComponentIn_iff.mpr hx

private lemma faceSet_disjoint_of_ne {D : Set ℂ} {f₁ f₂ : ConnectedComponents ↥Dᶜ}
    (hne : f₁ ≠ f₂) : Disjoint (faceSet D f₁) (faceSet D f₂) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  obtain ⟨x₁, hx₁, rfl, h1⟩ := exists_faceSet_eq_connectedComponentIn f₁
  obtain ⟨x₂, hx₂, rfl, h2⟩ := exists_faceSet_eq_connectedComponentIn f₂
  rw [h1] at hz₁; rw [h2] at hz₂
  exact hne ((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hx₁ hx₂).mpr
    ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm))

/-- Every bounded face of a finite connected continuous graph drawing in `ℂ` is simply
connected. -/
theorem isSimplyConnected_faceSet [Finite V] {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hConn : H.Connected)
    (f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ)
    (hbdd : Bornology.IsBounded (faceSet (planarDrawingSet H ν γ) f)) :
    IsSimplyConnected (faceSet (planarDrawingSet H ν γ) f) := by
  let D := planarDrawingSet H ν γ; let Ω := faceSet D f
  have hD_closed : IsClosed D := isCompact_planarDrawingSet.isClosed
  have hD_conn : IsConnected D := isConnected_planarDrawingSet hConn
  have hΩc_unbdd : ¬ Bornology.IsBounded Ωᶜ := fun hbc ↦ by
    obtain ⟨R, hR⟩ := (by rw [← union_compl_self Ω]; exact hbdd.union hbc :
      Bornology.IsBounded (univ : Set ℂ)).subset_closedBall (0 : ℂ)
    have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) R := hR (mem_univ _)
    simp only [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [le_max_right R 0] : 0 < max R 0 + 1)] at hmem
    linarith [le_max_left R 0]
  have hΩc_pre : IsPreconnected Ωᶜ := by
    obtain ⟨z₀, hz₀D⟩ := hD_conn.nonempty
    let 𝒞 : Set (Set ℂ) := {D} ∪ {S | ∃ f' : ConnectedComponents ↥Dᶜ, f' ≠ f ∧ S = D ∪ faceSet D f'}
    have hcover : ⋃₀ 𝒞 = Ωᶜ := by
      ext z; simp only [mem_sUnion, mem_union, mem_singleton_iff, mem_ofPred_eq, mem_compl_iff, 𝒞]
      constructor
      · rintro ⟨_, rfl | ⟨f', hne, rfl⟩, hzS⟩
        · exact fun hzΩ ↦ faceSet_subset_compl f hzΩ hzS
        · exact hzS.elim (fun hzD hzΩ ↦ faceSet_subset_compl f hzΩ hzD)
            (fun hzf' hzΩ ↦ Set.disjoint_left.mp (faceSet_disjoint_of_ne hne) hzf' hzΩ)
      · intro hzΩ; by_cases hzD : z ∈ D
        · exact ⟨D, Or.inl rfl, hzD⟩
        · let f' : ConnectedComponents ↥Dᶜ := ConnectedComponents.mk ⟨z, hzD⟩
          have hzf' : z ∈ faceSet D f' := by rw [faceSet_mk hzD]; exact mem_connectedComponentIn hzD
          exact ⟨D ∪ faceSet D f', Or.inr ⟨f',
            fun heq ↦ hzΩ (by change z ∈ faceSet D f; rwa [← heq]), rfl⟩, Or.inr hzf'⟩
    rw [← hcover]
    refine isPreconnected_sUnion z₀ 𝒞 (by
      rintro _ (rfl | ⟨_, _, rfl⟩)
      · exact hz₀D
      · exact Or.inl hz₀D) ?_
    rintro _ (rfl | ⟨f', _, rfl⟩)
    · exact hD_conn.isPreconnected
    · have hf'_conn : IsConnected (faceSet D f') := isConnected_faceSet f'
      have hfr_ne : (frontier (faceSet D f')).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr hemp) with h0 | hu
        · exact hf'_conn.nonempty.ne_empty h0
        · exact faceSet_subset_compl f' (hu ▸ mem_univ z₀) hz₀D
      obtain ⟨p, hpfr⟩ := hfr_ne
      have hpD : p ∈ D := frontier_faceSet_subset hD_closed f' hpfr
      have hEq : D ∪ faceSet D f' = D ∪ (faceSet D f' ∪ {p}) := by
        ext x; simp only [mem_union, mem_singleton_iff]
        exact ⟨fun h ↦ h.imp_right Or.inl,
          fun h ↦ by rcases h with h | h | rfl; exacts [Or.inl h, Or.inr h, Or.inl hpD]⟩
      rw [hEq]
      exact hD_conn.isPreconnected.union p hpD (Or.inr rfl)
        (hf'_conn.isPreconnected.subset_closure subset_union_left
          (union_subset subset_closure (singleton_subset_iff.mpr hpfr.1)))
  exact TauCeti.isSimplyConnected_of_filledHull_subset (isOpen_faceSet hD_closed f)
    (isConnected_faceSet f) (le_of_eq (TauCeti.filledHull_eq_self hΩc_pre hΩc_unbdd))

/-! ### 2. Local Jordan curve extension of an injective planar arc -/

private noncomputable def linePath (p q : ℂ) : _root_.Path p q where
  toFun t := ((1 - (t : ℝ)) : ℂ) * p + ((t : ℝ) : ℂ) * q
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private lemma linePath_injective {p q : ℂ} (hpq : p ≠ q) : Injective (linePath p q) :=
    fun s t h ↦ by
  have h1 : (((t : ℝ) - (s : ℝ) : ℝ) : ℂ) * (q - p) = 0 := by
    have h0 : ((1 - (s : ℝ)) : ℂ) * p + ((s : ℝ) : ℂ) * q =
        ((1 - (t : ℝ)) : ℂ) * p + ((t : ℝ) : ℂ) * q := h
    push_cast; linear_combination -h0
  rcases mul_eq_zero.mp h1 with hts | hqp
  · exact Subtype.ext (by linarith [Complex.ofReal_eq_zero.mp hts])
  · exact (sub_ne_zero.mpr hpq.symm hqp).elim

private lemma range_linePath (p q : ℂ) : range (linePath p q) = segment ℝ p q := by
  ext z; simp only [mem_range, segment_eq_image, mem_image, mem_Icc, linePath,
    _root_.Path.coe_mk_mk, Complex.real_smul]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, t.2, by rw [← ht]; push_cast; ring⟩,
    fun ⟨t, ht, hz⟩ ↦ ⟨⟨t, ht⟩, by rw [← hz]; push_cast; ring⟩⟩

private lemma isClosed_segment_complex (p q : ℂ) : IsClosed (segment ℝ p q) := by
  rw [← range_linePath]; exact (isCompact_range (linePath p q).continuous).isClosed

private lemma injective_path_trans_of_inter_eq_singleton {x y z : ℂ}
    {γ₁ : _root_.Path x y} {γ₂ : _root_.Path y z}
    (h₁ : Injective γ₁) (h₂ : Injective γ₂) (hinter : range γ₁ ∩ range γ₂ = {y}) :
    Injective (γ₁.trans γ₂) := by
  intro s t hst
  have hm1 : ∀ u : I, (u : ℝ) ≤ 1 / 2 → (γ₁.trans γ₂) u ∈ range γ₁ := fun u hu ↦ by
    rw [_root_.Path.trans_apply, dite_eq_left hu]; exact mem_range_self _
  have hm2 : ∀ u : I, ¬ (u : ℝ) ≤ 1 / 2 → (γ₁.trans γ₂) u ∈ range γ₂ := fun u hu ↦ by
    rw [_root_.Path.trans_apply, dite_eq_right hu]; exact mem_range_self _
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [_root_.Path.trans_apply, dite_eq_left hs, _root_.Path.trans_apply, dite_eq_left ht] at hst
    exact Subtype.ext (by linarith [congrArg Subtype.val (h₁ hst)])
  · have hy : (γ₁.trans γ₂) s = y := by
      have : (γ₁.trans γ₂) s ∈ range γ₁ ∩ range γ₂ := ⟨hm1 s hs, hst ▸ hm2 t ht⟩
      rwa [hinter, mem_singleton_iff] at this
    have h0 := congrArg Subtype.val (h₂ (calc
      γ₂ ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩ = (γ₁.trans γ₂) t := by
        rw [_root_.Path.trans_apply, dite_eq_right ht]
      _ = γ₂ 0 := (hst.symm.trans hy).trans γ₂.source.symm))
    simp only [Set.Icc.coe_zero] at h0; linarith
  · have hy : (γ₁.trans γ₂) t = y := by
      have : (γ₁.trans γ₂) t ∈ range γ₁ ∩ range γ₂ := ⟨hm1 t ht, hst ▸ hm2 s hs⟩
      rwa [hinter, mem_singleton_iff] at this
    have h0 := congrArg Subtype.val (h₂ (calc
      γ₂ ⟨2 * (s : ℝ) - 1, by constructor <;> linarith [s.2.2]⟩ = (γ₁.trans γ₂) s := by
        rw [_root_.Path.trans_apply, dite_eq_right hs]
      _ = γ₂ 0 := (hst.trans hy).trans γ₂.source.symm))
    simp only [Set.Icc.coe_zero] at h0; linarith
  · rw [_root_.Path.trans_apply, dite_eq_right hs, _root_.Path.trans_apply, dite_eq_right ht] at hst
    exact Subtype.ext (by linarith [congrArg Subtype.val (h₂ hst)])

private lemma dist_segment_le_and_lt {q w x : ℂ} (hx : x ∈ segment ℝ q w) :
    Dist.dist w x ≤ Dist.dist w q ∧ (q ≠ w → x ≠ q → Dist.dist w x < Dist.dist w q) := by
  rw [segment_eq_image] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : w - ((1 - t) • q + t • w) = (1 - t) • (w - q) := by
    simp only [Complex.real_smul]; push_cast; ring
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  refine ⟨mul_le_of_le_one_left (norm_nonneg _) (by linarith), fun hqw hxq ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (fun h ↦ hxq (by subst h; simp))
  nlinarith [norm_pos_iff.mpr (sub_ne_zero.mpr hqw.symm)]

private lemma exists_mem_ball_sdiff_range_arc {a b : ℂ} (α : _root_.Path a b) (hα : Injective α)
    (z : ℂ) {r : ℝ} (hr : 0 < r) : ∃ w ∈ Metric.ball z r, w ∉ range α := by
  by_contra hno; push Not at hno
  have hinf : (Metric.ball z r).Infinite :=
    ((Set.Ioo_infinite hr).image (f := fun u : ℝ ↦ z + (u : ℂ))
      fun _ _ _ _ h ↦ Complex.ofReal_injective (add_left_cancel h)).mono
      (by rintro _ ⟨u, ⟨hu0, hur⟩, rfl⟩
          simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hu0]; exact hur)
  obtain ⟨z', hz', hz'ab⟩ := hinf.exists_notMem_finset ({a, b} : Finset ℂ)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'ab
  obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z' hz'
  have hsub' : Metric.ball z' r' ⊆ range α := fun w hw ↦ hno w (hball' hw)
  obtain ⟨t, ht, rfl⟩ : z' ∈ α '' Ioo (0 : I) 1 := by
    rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hα]
    exact ⟨hno z' hz', fun hm ↦ hm.elim hz'ab.1 hz'ab.2⟩
  let U₁ : Set ℂ := (α '' Ici t)ᶜ; let U₂ : Set ℂ := (α '' Iic t)ᶜ
  have hcov : Metric.ball (α t) r' \ {α t} ⊆ U₁ ∪ U₂ := by
    rintro w ⟨hw, hne⟩; obtain ⟨s, rfl⟩ := hsub' hw
    rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg α h)) with hlt | hgt
    · left; rintro ⟨_, hs', hEq⟩; exact not_le_of_gt hlt (hα hEq ▸ hs')
    · right; rintro ⟨_, hs', hEq⟩; exact not_le_of_gt hgt (hα hEq ▸ hs')
  obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp α.continuous.continuousAt r' hr'
  have hne₁ : ((Metric.ball (α t) r' \ {α t}) ∩ U₁).Nonempty := by
    let sR : ℝ := max 0 ((t : ℝ) - δ / 2); have hs_lt : sR < (t : ℝ) := max_lt ht.1 (by linarith)
    let s : I := ⟨sR, le_max_left _ _, hs_lt.le.trans t.2.2⟩
    have hd : Dist.dist s t < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      linarith [le_max_right (0 : ℝ) ((t : ℝ) - δ / 2)]
    refine ⟨α s, ⟨hmap hd, fun hEq ↦ hs_lt.ne (congrArg Subtype.val (hα hEq))⟩, ?_⟩
    rintro ⟨_, hs', hEq⟩; have hle : t ≤ s := by rwa [← hα hEq]
    exact not_le_of_gt hs_lt hle
  have hne₂ : ((Metric.ball (α t) r' \ {α t}) ∩ U₂).Nonempty := by
    let sR : ℝ := min 1 ((t : ℝ) + δ / 2); have hs_gt : (t : ℝ) < sR := lt_min ht.2 (by linarith)
    let s : I := ⟨sR, t.2.1.trans hs_gt.le, min_le_left _ _⟩
    have hd : Dist.dist s t < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
      linarith [min_le_right (1 : ℝ) ((t : ℝ) + δ / 2)]
    refine ⟨α s, ⟨hmap hd, fun hEq ↦ hs_gt.ne' (congrArg Subtype.val (hα hEq))⟩, ?_⟩
    rintro ⟨_, hs', hEq⟩; have hle : s ≤ t := by rwa [← hα hEq]
    exact not_le_of_gt hs_gt hle
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  obtain ⟨w, ⟨hwB, _⟩, hw1, hw2⟩ :=
    (TauCeti.isConnected_ball_sdiff_singleton hrank (α t) hr').isPreconnected U₁ U₂
      (isClosed_Ici.isCompact.image α.continuous).isClosed.isOpen_compl
      (isClosed_Iic.isCompact.image α.continuous).isClosed.isOpen_compl hcov hne₁ hne₂
  obtain ⟨s, rfl⟩ := hsub' hwB
  exact (le_total t s).elim (fun hle ↦ hw1 ⟨s, hle, rfl⟩) (fun hle ↦ hw2 ⟨s, hle, rfl⟩)

private lemma exists_segment_to_arc_disjoint {a b : ℂ} (α : _root_.Path a b) (hα : Injective α)
    {K : Set ℂ} (hK : IsClosed K) {t : I} (ht : α t ∉ K) :
    ∃ (w : ℂ) (s : I), w ∉ range α ∧ Disjoint (segment ℝ (α s) w) K ∧
      segment ℝ (α s) w ∩ range α = {α s} := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl (α t) ht
  obtain ⟨w, hwB, hwA⟩ := exists_mem_ball_sdiff_range_arc α hα (α t) (half_pos hr)
  obtain ⟨_, ⟨s, rfl⟩, hq_min⟩ := (isCompact_range α.continuous).exists_isMinOn
    (range_nonempty α) (continuous_const.dist continuous_id).continuousOn
  have hseg_sub : segment ℝ (α s) w ⊆ Metric.ball (α t) r := fun x hx ↦ by
    have h1 : Dist.dist w (α t) < r / 2 := hwB
    have h2 : Dist.dist w x ≤ Dist.dist w (α s) := (dist_segment_le_and_lt hx).1
    have h3 : Dist.dist w (α s) ≤ Dist.dist w (α t) := hq_min (mem_range_self t)
    rw [Metric.mem_ball]
    calc Dist.dist x (α t) ≤ Dist.dist x w + Dist.dist w (α t) := dist_triangle _ _ _
      _ = Dist.dist w x + Dist.dist w (α t) := by rw [_root_.dist_comm x w]
      _ < r := by linarith
  have hqw : α s ≠ w := fun h ↦ hwA (h ▸ mem_range_self s)
  refine ⟨w, s, hwA, Set.disjoint_left.mpr fun _ hx ↦ hball (hseg_sub hx), ?_⟩
  ext x; simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hxseg, hxα⟩
    exact by_contra fun hxq ↦ not_lt_of_ge (hq_min hxα) ((dist_segment_le_and_lt hxseg).2 hqw hxq)
  · rintro rfl; exact ⟨left_mem_segment ℝ _ _, mem_range_self s⟩

private lemma exists_isJordanCurve_local_of_injective_path {a b : ℂ} (α : _root_.Path a b)
    (hα : Injective α) {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1) :
    ∃ (s₁ s₂ : I) (C : Set ℂ), s₁ < t₀ ∧ t₀ < s₂ ∧ TauCeti.IsJordanCurve C ∧
      α '' Icc s₁ s₂ ⊆ C ∧ C ∩ range α = α '' Icc s₁ s₂ ∧ IsClosed (C \ α '' Ioo s₁ s₂) := by
  have ht₀0 : (0 : ℝ) < t₀ := ht₀.1; have ht₀1 : (t₀ : ℝ) < 1 := ht₀.2
  let t₁ : I := ⟨(t₀ : ℝ) / 2, by linarith, by linarith⟩
  let t₂ : I := ⟨((t₀ : ℝ) + 1) / 2, by linarith, by linarith⟩
  have ht₁_lt : t₁ < t₀ := Subtype.coe_lt_coe.mp (by dsimp [t₁]; linarith)
  have ht₂_gt : t₀ < t₂ := Subtype.coe_lt_coe.mp (by dsimp [t₂]; linarith)
  let A₁ : Set ℂ := α '' Icc 0 t₀; let A₂ : Set ℂ := α '' Icc t₀ 1
  have hA₁_cl : IsClosed A₁ := (isCompact_Icc.image α.continuous).isClosed
  have hA₂_cl : IsClosed A₂ := (isCompact_Icc.image α.continuous).isClosed
  obtain ⟨w₁, s₁, hw₁A, hseg₁_A₂, hseg₁_inter⟩ := exists_segment_to_arc_disjoint α hα hA₂_cl
    (t := t₁) (fun ⟨_, hs, hEq⟩ ↦ not_le_of_gt ht₁_lt (hα hEq ▸ hs.1))
  have hs₁_lt : s₁ < t₀ := by
    by_contra hge; push Not at hge
    exact Set.disjoint_left.mp hseg₁_A₂ (left_mem_segment ℝ (α s₁) w₁) ⟨s₁, ⟨hge, s₁.2.2⟩, rfl⟩
  have ht₂_not : α t₂ ∉ A₁ ∪ segment ℝ (α s₁) w₁ := by
    rintro (⟨_, hs, hEq⟩ | h2)
    · exact not_le_of_gt ht₂_gt (hα hEq ▸ hs.2)
    · exact (hs₁_lt.trans ht₂_gt).ne'
        (hα (mem_singleton_iff.mp (hseg₁_inter ▸ ⟨h2, mem_range_self t₂⟩)))
  obtain ⟨w₂, s₂, hw₂A, hseg₂_disj, hseg₂_inter⟩ := exists_segment_to_arc_disjoint α hα
    (hA₁_cl.union (isClosed_segment_complex (α s₁) w₁)) ht₂_not
  have hs₂_gt : t₀ < s₂ := by
    by_contra hle; push Not at hle
    exact Set.disjoint_left.mp hseg₂_disj (left_mem_segment ℝ (α s₂) w₂)
      (Or.inl ⟨s₂, ⟨s₂.2.1, hle⟩, rfl⟩)
  have hseg_disj : Disjoint (segment ℝ (α s₁) w₁) (segment ℝ (α s₂) w₂) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ Set.disjoint_left.mp hseg₂_disj hx₂ (Or.inr hx₁)
  have hcompl_pc : IsPathConnected (range α)ᶜ :=
    (isCompact_range α.continuous).isClosed.isOpen_compl.isConnected_iff_isPathConnected.mp
      (Path.isConnected_compl_range_of_injective α hα)
  obtain ⟨η, hη_inj, hη_sub⟩ := hcompl_pc.exists_injective_path hw₁A hw₂A (fun h ↦
    Set.disjoint_left.mp hseg_disj (right_mem_segment ℝ (α s₁) w₁)
      (h ▸ right_mem_segment ℝ (α s₂) w₂))
  obtain ⟨a₀, b₀, hab₀, ha₀_fr, hb₀_fr, _, hsub_avoid⟩ :=
    η.exists_subpath_between_disjoint_isClosed (isClosed_segment_complex (α s₁) w₁)
      (isClosed_segment_complex (α s₂) w₂) hseg_disj
      (right_mem_segment ℝ (α s₁) w₁) (right_mem_segment ℝ (α s₂) w₂)
  have hp₁_mem := (isClosed_segment_complex (α s₁) w₁).frontier_subset ha₀_fr
  have hp₂_mem := (isClosed_segment_complex (α s₂) w₂).frontier_subset hb₀_fr
  let σ₁ := linePath (α s₁) (η a₀); let η' := η.subpath a₀ b₀; let σ₂ := linePath (η b₀) (α s₂)
  have hσ₁_sub : range σ₁ ⊆ segment ℝ (α s₁) w₁ := by
    rw [range_linePath]
    exact (convex_segment (α s₁) w₁).segment_subset (left_mem_segment ℝ (α s₁) w₁) hp₁_mem
  have hσ₂_sub : range σ₂ ⊆ segment ℝ (α s₂) w₂ := by
    rw [range_linePath]
    exact (convex_segment (α s₂) w₂).segment_subset hp₂_mem (left_mem_segment ℝ (α s₂) w₂)
  have hη'_sub : range η' ⊆ range η := by
    rw [_root_.Path.range_subpath]; exact image_subset_range _ _
  have hσ₁η'_inter : range σ₁ ∩ range η' = {η a₀} := by
    ext x; simp only [mem_inter_iff, mem_singleton_iff]; constructor
    · rintro ⟨hx₁, t, rfl⟩; by_cases ht0 : t = 0
      · subst ht0; exact η'.source
      · by_cases ht1 : t = 1
        · subst ht1
          exact (Set.disjoint_left.mp hseg_disj (hσ₁_sub hx₁)
            (by rw [η'.target]; exact hp₂_mem)).elim
        · exact (hsub_avoid t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
            (Or.inl (hσ₁_sub hx₁))).elim
    · rintro rfl; exact ⟨σ₁.target_mem_range, η'.source_mem_range⟩
  have htrans₁σ₂_inter : range (σ₁.trans η') ∩ range σ₂ = {η b₀} := by
    ext x; simp only [mem_inter_iff, _root_.Path.trans_range, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hx₁ | ⟨t, rfl⟩, hx₂⟩
      · exact (Set.disjoint_left.mp hseg_disj (hσ₁_sub hx₁) (hσ₂_sub hx₂)).elim
      · by_cases ht1 : t = 1
        · subst ht1; exact η'.target
        · by_cases ht0 : t = 0
          · subst ht0
            exact (Set.disjoint_left.mp hseg_disj (by rw [η'.source]; exact hp₁_mem)
              (hσ₂_sub hx₂)).elim
          · exact (hsub_avoid t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
              (Or.inr (hσ₂_sub hx₂))).elim
    · rintro rfl; exact ⟨Or.inr η'.target_mem_range, σ₂.source_mem_range⟩
  let β : _root_.Path (α s₁) (α s₂) := (σ₁.trans η').trans σ₂
  have hβ_inj : Injective β := injective_path_trans_of_inter_eq_singleton
    (injective_path_trans_of_inter_eq_singleton
      (linePath_injective fun h ↦ hη_sub (mem_range_self a₀) (h ▸ mem_range_self s₁))
      ((_root_.Path.injective_subpath_iff hη_inj a₀ b₀).mpr hab₀.ne) hσ₁η'_inter)
    (linePath_injective fun h ↦ hη_sub (mem_range_self b₀) (h.symm ▸ mem_range_self s₂))
    htrans₁σ₂_inter
  have hβ_inter_α : range β ∩ range α = {α s₁, α s₂} := by
    ext x; simp only [β, _root_.Path.trans_range, mem_inter_iff, mem_union, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨(hx₁ | hxη) | hx₂, hxα⟩
      · exact Or.inl (mem_singleton_iff.mp (hseg₁_inter ▸ ⟨hσ₁_sub hx₁, hxα⟩))
      · exact (hη_sub (hη'_sub hxη) hxα).elim
      · exact Or.inr (mem_singleton_iff.mp (hseg₂_inter ▸ ⟨hσ₂_sub hx₂, hxα⟩))
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (Or.inl σ₁.source_mem_range), mem_range_self s₁⟩
      · exact ⟨Or.inr σ₂.target_mem_range, mem_range_self s₂⟩
  have hs₁₂ : s₁ < s₂ := hs₁_lt.trans hs₂_gt
  let α' : _root_.Path (α s₁) (α s₂) := α.subpath s₁ s₂
  have hα'_range : range α' = α '' Icc s₁ s₂ := by
    rw [_root_.Path.range_subpath, uIcc_of_le hs₁₂.le]
  have hmeet : range α' ∩ range β = {α s₁, α s₂} := by
    ext x; constructor
    · rintro ⟨hxα', hxβ⟩; exact hβ_inter_α ▸ ⟨hxβ, image_subset_range _ _ (hα'_range ▸ hxα')⟩
    · rintro (rfl | rfl)
      · exact ⟨α'.source_mem_range, β.source_mem_range⟩
      · exact ⟨α'.target_mem_range, β.target_mem_range⟩
  let C : Set ℂ := range α' ∪ range β
  refine ⟨s₁, s₂, C, hs₁_lt, hs₂_gt,
    TauCeti.isJordanCurve_range_union_range_of_inter_eq_pair
      ((_root_.Path.injective_subpath_iff hα s₁ s₂).mpr hs₁₂.ne) hβ_inj hmeet,
    by rw [← hα'_range]; exact subset_union_left, ?_, ?_⟩
  · ext x; simp only [C, hα'_range, mem_inter_iff, mem_union]
    refine ⟨?_, fun hx ↦ ⟨Or.inl hx, image_subset_range _ _ hx⟩⟩
    rintro ⟨hx1 | hx2, hxα⟩; · exact hx1
    · rcases (show x ∈ ({α s₁, α s₂} : Set ℂ) from hβ_inter_α ▸ ⟨hx2, hxα⟩) with rfl | rfl
      · exact ⟨s₁, left_mem_Icc.mpr hs₁₂.le, rfl⟩
      · exact ⟨s₂, right_mem_Icc.mpr hs₁₂.le, rfl⟩
  · have hsdiff : C \ α '' Ioo s₁ s₂ = range β := by
      ext x; simp only [C, hα'_range, mem_sdiff, mem_union]; constructor
      · rintro ⟨⟨t, ⟨ht1, ht2⟩, rfl⟩ | hxβ, hnot⟩
        · by_cases h1 : t = s₁
          · subst h1; exact β.source_mem_range
          · by_cases h2 : t = s₂
            · subst h2; exact β.target_mem_range
            · exact (hnot ⟨t, ⟨lt_of_le_of_ne ht1 (Ne.symm h1), lt_of_le_of_ne ht2 h2⟩, rfl⟩).elim
        · exact hxβ
      · refine fun hxβ ↦ ⟨Or.inr hxβ, fun ⟨t, ⟨ht1, ht2⟩, hEq⟩ ↦ ?_⟩
        rcases (show α t ∈ ({α s₁, α s₂} : Set ℂ) from
          hβ_inter_α ▸ ⟨hEq ▸ hxβ, mem_range_self t⟩) with h1 | h2
        · exact ht1.ne' (hα h1)
        · exact ht2.ne (hα h2)
    rw [hsdiff]; exact (isCompact_range β.continuous).isClosed

/-! ### 3. Unified local Schoenflies circle-arc chart around any edge interior point -/

private lemma planarDrawingSet_eq_deleteEdges_union {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : H.IsPlanarDrawing ν γ) {u v : V} (h : H.Adj u v) :
    planarDrawingSet H ν γ =
      planarDrawingSet (H.deleteEdges {s(u, v)}) ν (fun _ _ h' ↦ γ (deleteEdges_le _ h')) ∪
        range (γ h) := by
  ext x; simp only [mem_union, mem_planarDrawingSet_iff]; constructor
  · rintro (hv | ⟨a, b, hab, hx⟩)
    · exact Or.inl (Or.inl hv)
    · by_cases heq : s(a, b) = s(u, v)
      · right; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx
        · rwa [← hD.range_symm h]
      · exact Or.inl (Or.inr ⟨a, b, deleteEdges_adj.mpr ⟨hab, heq⟩, hx⟩)
  · rintro ((hv | ⟨a, b, hab, hx⟩) | hx)
    · exact Or.inl hv
    · exact Or.inr ⟨a, b, deleteEdges_le _ hab, hx⟩
    · exact Or.inr ⟨u, v, h, hx⟩

private lemma edgeInterior_subset_deleteEdges_compl {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : H.IsPlanarDrawing ν γ) {u v : V} (h : H.Adj u v) :
    edgeInterior γ s(u, v) ⊆
      (planarDrawingSet (H.deleteEdges {s(u, v)}) ν (fun _ _ h' ↦ γ (deleteEdges_le _ h')))ᶜ := by
  rw [hD.edgeInterior_mk h]; intro q hq hqD'
  rcases mem_planarDrawingSet_iff.mp hqD' with ⟨w, rfl⟩ | ⟨_, _, hab, hqab⟩
  · exact hD.vertex_notMem_image_Ioo h w hq
  · exact Set.disjoint_left.mp (hD.disjoint_image_Ioo_range_of_ne h (deleteEdges_le _ hab)
      (Ne.symm (deleteEdges_adj.mp hab).2)) hq hqab

/-- Around every interior point `z ∈ edgeInterior γ s(u, v)` of any edge (bridge or non-bridge)
in a finite planar drawing `(H, ν, γ)`, there is a plane homeomorphism `φ : ℂ ≃ₜ ℂ` with
`φ 1 = z` and a radius `0 < δ < 1` such that `φ '' ball 1 δ` meets `planarDrawingSet H ν γ`
precisely along the unit-circle arc `φ '' (ball 1 δ ∩ sphere 0 1) ⊆ edgeInterior γ s(u, v)`. -/
theorem IsPlanarDrawing.exists_local_circle_chart_of_mem_edgeInterior [Finite V]
    {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : H.IsPlanarDrawing ν γ) {u v : V} (h : H.Adj u v)
    {z : ℂ} (hz : z ∈ edgeInterior γ s(u, v)) :
    ∃ (φ : ℂ ≃ₜ ℂ) (δ : ℝ), 0 < δ ∧ δ < 1 ∧ φ 1 = z ∧
      (φ '' Metric.ball (1 : ℂ) δ) ∩ planarDrawingSet H ν γ =
        φ '' (Metric.ball (1 : ℂ) δ ∩ Metric.sphere (0 : ℂ) 1) ∧
      φ '' (Metric.ball (1 : ℂ) δ ∩ Metric.sphere (0 : ℂ) 1) ⊆ edgeInterior γ s(u, v) := by
  obtain ⟨t₀, ht₀, rfl⟩ : z ∈ γ h '' Ioo (0 : I) 1 := by rwa [← hD.edgeInterior_mk h]
  obtain ⟨s₁, s₂, C, hs₁, hs₂, hC, hIcc_sub, _, hC_diff_cl⟩ :=
    exists_isJordanCurve_local_of_injective_path (γ h) (hD.injective_arc h) ht₀
  obtain ⟨e, he_sphere, -, -⟩ := hC.exists_homeomorph_image_sphere
  let ζ : ℂ := e.symm (γ h t₀)
  have hζ_norm : ‖ζ‖ = 1 := by
    obtain ⟨w, hw, hwEq⟩ := (show e ζ ∈ e '' Metric.sphere (0 : ℂ) 1 by
      simpa [ζ, he_sphere] using hIcc_sub ⟨t₀, ⟨hs₁.le, hs₂.le⟩, rfl⟩)
    simpa [Metric.mem_sphere, ← e.injective hwEq] using hw
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ_norm
  let φ : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ ζ hζ_ne).trans e
  have hφ_one : φ 1 = γ h t₀ := by simp [φ, ζ]
  have hφ_sphere : φ '' Metric.sphere (0 : ℂ) 1 = C := by
    rw [← he_sphere]; ext w
    simp only [φ, Homeomorph.trans_apply, Homeomorph.coe_mulLeft₀, mem_image, Metric.mem_sphere,
      dist_zero_right]
    exact ⟨fun ⟨x, hx, hEq⟩ ↦ ⟨ζ * x, by rw [norm_mul, hζ_norm, one_mul, hx], hEq⟩,
      fun ⟨y, hy, hEq⟩ ↦ ⟨ζ⁻¹ * y, by rw [norm_mul, norm_inv, hζ_norm, inv_one, one_mul, hy],
        by simpa [mul_inv_cancel_left₀ hζ_ne] using hEq⟩⟩
  let K_other := planarDrawingSet (H.deleteEdges {s(u, v)}) ν (fun _ _ h' ↦ γ (deleteEdges_le _ h'))
  have hD_eq : planarDrawingSet H ν γ = K_other ∪ range (γ h) :=
    planarDrawingSet_eq_deleteEdges_union hD h
  let L : Set ℂ := K_other ∪ (C \ γ h '' Ioo s₁ s₂) ∪ γ h '' (Icc 0 s₁ ∪ Icc s₂ 1)
  have hL_cl : IsClosed L :=
    (isCompact_planarDrawingSet.isClosed.union hC_diff_cl).union
      ((isCompact_Icc.union isCompact_Icc).image (γ h).continuous).isClosed
  have hz_notL : γ h t₀ ∉ L := by
    rintro ((h1 | h2) | ⟨_, ht1 | ht2, hEq⟩)
    · exact edgeInterior_subset_deleteEdges_compl hD h hz h1
    · exact h2.2 ⟨t₀, ⟨hs₁, hs₂⟩, rfl⟩
    · exact not_le_of_gt hs₁ (hD.injective_arc h hEq ▸ ht1.2)
    · exact not_le_of_gt hs₂ (hD.injective_arc h hEq ▸ ht2.1)
  obtain ⟨r, hr, hball_r⟩ := Metric.isOpen_iff.mp (hL_cl.preimage φ.continuous).isOpen_compl
    (1 : ℂ) (by simpa [mem_preimage, hφ_one] using hz_notL)
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hball_notL : ∀ x ∈ Metric.ball (1 : ℂ) δ, φ x ∉ L := fun _ hx ↦
    hball_r (Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)) hx)
  have hsub_edge : φ '' (Metric.ball (1 : ℂ) δ ∩ Metric.sphere (0 : ℂ) 1) ⊆
      edgeInterior γ s(u, v) := by
    rw [hD.edgeInterior_mk h]; rintro _ ⟨x, ⟨hxB, hxS⟩, rfl⟩
    obtain ⟨t, ⟨ht1, ht2⟩, hEq⟩ : φ x ∈ γ h '' Ioo s₁ s₂ := by_contra fun hno ↦
      hball_notL x hxB (Or.inl (Or.inr ⟨hφ_sphere ▸ mem_image_of_mem φ hxS, hno⟩))
    exact ⟨t, ⟨lt_of_le_of_lt s₁.2.1 ht1, lt_of_lt_of_le ht2 s₂.2.2⟩, hEq⟩
  refine ⟨φ, δ, hδ0, hδ1, hφ_one, ?_, hsub_edge⟩
  ext w; constructor
  · rintro ⟨⟨x, hxB, rfl⟩, hxD⟩; rw [hD_eq] at hxD
    obtain ⟨t, htEq⟩ := hxD.resolve_left fun hK ↦ hball_notL x hxB (Or.inl (Or.inl hK))
    have ht1 : s₁ < t := by_contra fun hle ↦
      hball_notL x hxB (Or.inr ⟨t, Or.inl ⟨t.2.1, le_of_not_gt hle⟩, htEq⟩)
    have ht2 : t < s₂ := by_contra fun hge ↦
      hball_notL x hxB (Or.inr ⟨t, Or.inr ⟨le_of_not_gt hge, t.2.2⟩, htEq⟩)
    obtain ⟨x', hx'S, hx'Eq⟩ := (show φ x ∈ φ '' Metric.sphere (0 : ℂ) 1 by
      rw [hφ_sphere]; exact hIcc_sub ⟨t, ⟨ht1.le, ht2.le⟩, htEq⟩)
    rw [φ.injective hx'Eq] at hx'S; exact ⟨x, ⟨hxB, hx'S⟩, rfl⟩
  · rintro ⟨x, ⟨hxB, hxS⟩, rfl⟩
    have hmem := hsub_edge ⟨x, ⟨hxB, hxS⟩, rfl⟩; rw [hD.edgeInterior_mk h] at hmem
    exact ⟨⟨x, hxB, rfl⟩, mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, h,
      image_subset_range _ _ hmem⟩)⟩

/-! ### 4. Half-ball geometry, frontier completeness, local connectedness, and face sides -/

private lemma half_balls_props {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Metric.ball (1 : ℂ) δ ∩ Metric.ball (0 : ℂ) 1).Nonempty ∧
    (Metric.ball (1 : ℂ) δ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ).Nonempty ∧
    IsPreconnected (Metric.ball (1 : ℂ) δ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ) ∧
    (∀ y ∈ Metric.ball (1 : ℂ) δ ∩ Metric.sphere (0 : ℂ) 1,
      y ∈ closure (Metric.ball (1 : ℂ) δ ∩ Metric.ball (0 : ℂ) 1) ∧
      y ∈ closure (Metric.ball (1 : ℂ) δ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ) ∧
      TauCeti.IsPreconnectedApproachAt
        (Metric.ball (1 : ℂ) δ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ) y) := by
  let c : ℂ := (((1 - δ ^ 2)⁻¹ : ℝ) : ℂ); let R : ℝ := δ / (1 - δ ^ 2)
  have hd : 0 < 1 - δ ^ 2 := by nlinarith
  have h0_not : (0 : ℂ) ∉ Metric.ball c R := by
    simp only [Metric.mem_ball, dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd), not_lt, div_eq_mul_inv, c, R]
    nlinarith [inv_pos.mpr hd]
  have hinv_img : (fun z : ℂ ↦ z⁻¹) '' (Metric.ball c R ∩ Metric.ball (0 : ℂ) 1) =
      Metric.ball (1 : ℂ) δ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    have hball_iff : ∀ u : ℂ, u ≠ 0 → (u ∈ Metric.ball c R ↔ u⁻¹ ∈ Metric.ball (1 : ℂ) δ) := by
      intro u hu0; have hR_pos : 0 < R := div_pos hδ0 hd
      simp only [Metric.mem_ball, dist_eq_norm]
      have h1 : ‖u⁻¹ - 1‖ < δ ↔ ‖1 - u‖ < δ * ‖u‖ := by
        have hmul : u⁻¹ - 1 = u⁻¹ * (1 - u) := by field_simp [hu0]
        rw [hmul, norm_mul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hu0)]; ring_nf
      rw [h1, ← sq_lt_sq₀ (norm_nonneg (1 - u)) (mul_nonneg hδ0.le (norm_nonneg u)),
        ← sq_lt_sq₀ (norm_nonneg (u - c)) hR_pos.le]
      have hnsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hnsq (u - c), hnsq (1 - u), mul_pow, hnsq u]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero, c, R]
      have hid : (1 - δ ^ 2) * ((u.re - (1 - δ ^ 2)⁻¹) ^ 2 + u.im ^ 2 - (δ / (1 - δ ^ 2)) ^ 2) =
          (1 - u.re) ^ 2 + (-u.im) ^ 2 - δ ^ 2 * (u.re ^ 2 + u.im ^ 2) := by
        field_simp [hd.ne']; ring
      exact ⟨fun h ↦ by linarith [mul_neg_of_pos_of_neg hd (sub_neg.mpr h)], fun h ↦ by
        have : (1 - δ ^ 2) * ((u.re - (1 - δ ^ 2)⁻¹) ^ 2 + u.im ^ 2 - (δ / (1 - δ ^ 2)) ^ 2) < 0 :=
          by rw [hid]; linarith
        nlinarith⟩
    ext z; simp only [mem_image, mem_inter_iff, mem_compl_iff, Metric.mem_closedBall,
      dist_zero_right, not_le]
    constructor
    · rintro ⟨u, ⟨huB, hu1⟩, rfl⟩
      have hu0 : u ≠ 0 := fun h ↦ h0_not (h ▸ huB)
      rw [Metric.mem_ball, dist_zero_right] at hu1
      exact ⟨(hball_iff u hu0).mp huB,
        by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hu0)).mpr hu1⟩
    · rintro ⟨hzB, hz1⟩
      have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz1; linarith
      exact ⟨z⁻¹, ⟨(hball_iff z⁻¹ (inv_ne_zero hz0)).mpr (by simpa using hzB), by
        rw [Metric.mem_ball, dist_zero_right, norm_inv]; exact inv_lt_one_of_one_lt₀ hz1⟩,
          inv_inv z⟩
  have hinv_cont : ContinuousOn (fun z : ℂ ↦ z⁻¹) (Metric.ball c R ∩ Metric.ball (0 : ℂ) 1) :=
    fun _ hu ↦ (continuousAt_inv₀ fun h0 ↦ h0_not (h0 ▸ hu.1)).continuousWithinAt
  have hbdry : ∀ y ∈ Metric.ball (1 : ℂ) δ ∩ Metric.sphere (0 : ℂ) 1,
      y ∈ closure (Metric.ball (1 : ℂ) δ ∩ Metric.ball (0 : ℂ) 1) ∧
      y ∈ closure (Metric.ball (1 : ℂ) δ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ) ∧
      TauCeti.IsPreconnectedApproachAt
        (Metric.ball (1 : ℂ) δ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ) y := by
    rintro y ⟨hyB, hyS⟩
    have hynorm : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hyS
    have hgap : 0 < δ - Dist.dist y 1 := sub_pos.mpr hyB
    have hrad : ∀ sgn : ℝ, |sgn| = 1 → ∀ ε > 0, ∃ t > 0, t < 1 ∧
        ((1 + sgn * t : ℝ) : ℂ) * y ∈ Metric.ball (1 : ℂ) δ ∧
        Dist.dist y (((1 + sgn * t : ℝ) : ℂ) * y) < ε := fun sgn hsgn ε hε ↦ by
      let t : ℝ := min (min (ε / 2) ((δ - Dist.dist y 1) / 2)) (1 / 2)
      have ht0 : 0 < t := lt_min (lt_min (half_pos hε) (half_pos hgap)) (by norm_num)
      have htε : t < ε := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
      have htgap : t < δ - Dist.dist y 1 :=
        (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hgap))
      have hdist : Dist.dist (((1 + sgn * t : ℝ) : ℂ) * y) y = t := by
        rw [dist_eq_norm]
        have hsub : ((1 + sgn * t : ℝ) : ℂ) * y - y = ((sgn * t : ℝ) : ℂ) * y := by push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hsgn, one_mul,
          abs_of_pos ht0, hynorm, mul_one]
      refine ⟨t, ht0, (min_le_right _ _).trans_lt (by norm_num), ?_, by rwa [_root_.dist_comm,
        hdist]⟩
      rw [Metric.mem_ball]
      calc Dist.dist (((1 + sgn * t : ℝ) : ℂ) * y) 1
          ≤ Dist.dist (((1 + sgn * t : ℝ) : ℂ) * y) y + Dist.dist y 1 := dist_triangle _ _ _
        _ < δ := by linarith
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, ?_⟩
    · obtain ⟨t, ht0, ht1, hB, hd'⟩ := hrad (-1) (by norm_num) ε hε
      refine ⟨((1 + (-1) * t : ℝ) : ℂ) * y, ⟨hB, ?_⟩, hd'⟩
      simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < 1 + (-1) * t), hynorm, mul_one]; linarith
    · obtain ⟨t, ht0, _, hB, hd'⟩ := hrad 1 (by norm_num) ε hε
      refine ⟨((1 + 1 * t : ℝ) : ℂ) * y, ⟨hB, ?_⟩, hd'⟩
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + 1 * t), hynorm,
        mul_one, not_le]; linarith
    · have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hyS
      have himg := (((convex_ball c R).inter (convex_ball (0 : ℂ) 1)).isPreconnectedApproachAt
        y⁻¹).image (φ := fun z : ℂ ↦ z⁻¹) (κ := fun z : ℂ ↦ z⁻¹)
        (continuousAt_inv₀ (inv_ne_zero hy0)) hinv_cont
        (by simpa [inv_inv] using continuousAt_inv₀ hy0) (inv_inv y⁻¹) (fun u _ ↦ inv_inv u)
      rwa [inv_inv y, hinv_img] at himg
  have h1mem : (1 : ℂ) ∈ Metric.ball (1 : ℂ) δ ∩ Metric.sphere (0 : ℂ) 1 :=
    ⟨Metric.mem_ball_self hδ0, by simp⟩
  exact ⟨closure_nonempty_iff.mp ⟨1, (hbdry 1 h1mem).1⟩,
    closure_nonempty_iff.mp ⟨1, (hbdry 1 h1mem).2.1⟩,
    hinv_img ▸ ((convex_ball c R).inter (convex_ball (0 : ℂ) 1)).isPreconnected.image _ hinv_cont,
    hbdry⟩

private lemma isPreconnectedApproachAt_congr_nhds {X : Type*} [TopologicalSpace X]
    {U V₀ W : Set X} {a : X} (hW : W ∈ 𝓝 a) (heq : U ∩ W = V₀ ∩ W)
    (hU : TauCeti.IsPreconnectedApproachAt U a) : TauCeti.IsPreconnectedApproachAt V₀ a := by
  rw [TauCeti.isPreconnectedApproachAt_def] at hU ⊢
  intro s hs; obtain ⟨t, ht, htsW, hconn⟩ := hU (s ∩ W) (Filter.inter_mem hs hW)
  refine ⟨t, ht, htsW.trans inter_subset_left, ?_⟩
  have hEq : V₀ ∩ t = U ∩ t := by
    ext x
    exact ⟨fun ⟨hxV, hxt⟩ ↦ ⟨(show x ∈ U ∩ W by rw [heq]; exact ⟨hxV, (htsW hxt).2⟩).1, hxt⟩,
      fun ⟨hxU, hxt⟩ ↦ ⟨(show x ∈ V₀ ∩ W by rw [← heq]; exact ⟨hxU, (htsW hxt).2⟩).1, hxt⟩⟩
  rwa [hEq]

private lemma local_two_sided_decomposition [Finite V] {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : H.IsPlanarDrawing ν γ) {u v : V} (h : H.Adj u v)
    {z : ℂ} (hz : z ∈ edgeInterior γ s(u, v)) :
    ∃ (N N₁ N₂ : Set ℂ) (f₁ f₂ : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ),
      IsOpen N ∧ IsOpen N₁ ∧ IsOpen N₂ ∧ z ∈ N ∧ IsConnected N ∧ Disjoint N₁ N₂ ∧
      N₁ ⊆ faceSet (planarDrawingSet H ν γ) f₁ ∧ N₂ ⊆ faceSet (planarDrawingSet H ν γ) f₂ ∧
      N ∩ (planarDrawingSet H ν γ)ᶜ = N₁ ∪ N₂ ∧
      N ∩ planarDrawingSet H ν γ = N ∩ edgeInterior γ s(u, v) ∧ N₁.Nonempty ∧ N₂.Nonempty ∧
      (∀ w ∈ N ∩ edgeInterior γ s(u, v), w ∈ closure N₁ ∧ w ∈ closure N₂ ∧
        TauCeti.IsPreconnectedApproachAt N₁ w ∧ TauCeti.IsPreconnectedApproachAt N₂ w) ∧
      (∀ w ∈ N ∩ edgeInterior γ s(u, v), ∀ g : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ,
        w ∈ frontier (faceSet (planarDrawingSet H ν γ) g) ↔ g = f₁ ∨ g = f₂) := by
  let D := planarDrawingSet H ν γ
  obtain ⟨φ, δ, hδ0, hδ1, hφ1, hND, hNsub⟩ := hD.exists_local_circle_chart_of_mem_edgeInterior h hz
  obtain ⟨hB₁_ne, hB₂_ne, hB₂_pre, hB_bdry⟩ := half_balls_props hδ0 hδ1
  let B := Metric.ball (1 : ℂ) δ; let N := φ '' B
  let N₁ := φ '' (B ∩ Metric.ball (0 : ℂ) 1); let N₂ := φ '' (B ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ)
  have hN_open : IsOpen N := φ.isOpenMap _ Metric.isOpen_ball
  have hzN : z ∈ N := ⟨1, Metric.mem_ball_self hδ0, hφ1⟩
  have hdisj : Disjoint N₁ N₂ :=
    Set.disjoint_left.mpr fun _ ⟨x, ⟨_, hx1⟩, hxEq⟩ ⟨y, ⟨_, hy2⟩, hyEq⟩ ↦
    hy2 (Metric.ball_subset_closedBall (φ.injective (hyEq.trans hxEq.symm) ▸ hx1))
  have hND_eq : N ∩ D = N ∩ edgeInterior γ s(u, v) := by
    ext w; refine ⟨fun hw ↦ ⟨hw.1, hNsub (by rwa [← hND])⟩, fun hw ↦ ⟨hw.1, ?_⟩⟩
    have he := hw.2; rw [hD.edgeInterior_mk h] at he
    exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, h, image_subset_range _ _ he⟩)
  have hNcompl : N ∩ Dᶜ = N₁ ∪ N₂ := by
    have hnotD : ∀ x ∈ B, x ∉ Metric.sphere (0 : ℂ) 1 → φ x ∉ D := fun x hxB hxS hxD ↦ by
      obtain ⟨y, ⟨_, hyS⟩, hEq⟩ := (show φ x ∈ φ '' (B ∩ Metric.sphere (0 : ℂ) 1) by
        rw [← hND]; exact ⟨⟨x, hxB, rfl⟩, hxD⟩)
      exact hxS (φ.injective hEq ▸ hyS)
    ext w; simp only [mem_inter_iff, mem_compl_iff, mem_union, N, N₁, N₂]; constructor
    · rintro ⟨⟨x, hxB, rfl⟩, hxD⟩
      have hne : ‖x‖ ≠ 1 := fun h1 ↦ hxD (show φ x ∈ N ∩ D by
        rw [hND]; exact ⟨x, ⟨hxB, by simpa [Metric.mem_sphere] using h1⟩, rfl⟩).2
      exact (lt_or_gt_of_ne hne).imp
        (fun hlt ↦ ⟨x, ⟨hxB, by simpa [Metric.mem_ball] using hlt⟩, rfl⟩)
        (fun hgt ↦ ⟨x, ⟨hxB, by simpa [Metric.mem_closedBall, not_le] using hgt⟩, rfl⟩)
    · rintro (⟨x, ⟨hxB, hx1⟩, rfl⟩ | ⟨x, ⟨hxB, hx2⟩, rfl⟩)
      · exact ⟨⟨x, hxB, rfl⟩, hnotD x hxB (fun hs ↦ by
          simp only [Metric.mem_ball, Metric.mem_sphere, dist_zero_right] at hx1 hs; linarith)⟩
      · exact ⟨⟨x, hxB, rfl⟩, hnotD x hxB (fun hs ↦ by
          simp only [mem_compl_iff, Metric.mem_closedBall, Metric.mem_sphere, dist_zero_right,
            not_le] at hx2 hs; linarith)⟩
  have hN₁_subDc : N₁ ⊆ Dᶜ := fun x hx ↦ (show x ∈ N ∩ Dᶜ by rw [hNcompl]; exact Or.inl hx).2
  have hN₂_subDc : N₂ ⊆ Dᶜ := fun x hx ↦ (show x ∈ N ∩ Dᶜ by rw [hNcompl]; exact Or.inr hx).2
  obtain ⟨x₁, hx₁⟩ := hB₁_ne.image φ; obtain ⟨x₂, hx₂⟩ := hB₂_ne.image φ
  let f₁ : ConnectedComponents ↥Dᶜ := ConnectedComponents.mk ⟨x₁, hN₁_subDc hx₁⟩
  let f₂ : ConnectedComponents ↥Dᶜ := ConnectedComponents.mk ⟨x₂, hN₂_subDc hx₂⟩
  have hN₁_sub : N₁ ⊆ faceSet D f₁ := by
    rw [faceSet_mk (hN₁_subDc hx₁)]
    exact (((convex_ball (1 : ℂ) δ).inter (convex_ball (0 : ℂ) 1)).isPreconnected.image φ
      φ.continuous.continuousOn).subset_connectedComponentIn hx₁ hN₁_subDc
  have hN₂_sub : N₂ ⊆ faceSet D f₂ := by
    rw [faceSet_mk (hN₂_subDc hx₂)]
    exact (hB₂_pre.image φ φ.continuous.continuousOn).subset_connectedComponentIn hx₂ hN₂_subDc
  have hAll : ∀ w ∈ N ∩ edgeInterior γ s(u, v), w ∈ closure N₁ ∧ w ∈ closure N₂ ∧
      TauCeti.IsPreconnectedApproachAt N₁ w ∧ TauCeti.IsPreconnectedApproachAt N₂ w := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ :=
      (show w ∈ φ '' (B ∩ Metric.sphere (0 : ℂ) 1) by rw [← hND, hND_eq]; exact hw)
    obtain ⟨hcl1, hcl2, hApp2⟩ := hB_bdry y hy
    exact ⟨by rw [← φ.image_closure]; exact mem_image_of_mem φ hcl1,
      by rw [← φ.image_closure]; exact mem_image_of_mem φ hcl2,
      (((convex_ball (1 : ℂ) δ).inter (convex_ball (0 : ℂ) 1)).isPreconnectedApproachAt y).image
        φ.continuous.continuousAt φ.continuous.continuousOn φ.symm.continuous.continuousAt
        (φ.symm_apply_apply y) (fun u _ ↦ φ.symm_apply_apply u),
      hApp2.image φ.continuous.continuousAt φ.continuous.continuousOn φ.symm.continuous.continuousAt
        (φ.symm_apply_apply y) (fun u _ ↦ φ.symm_apply_apply u)⟩
  have hFr : ∀ w ∈ N ∩ edgeInterior γ s(u, v), ∀ g : ConnectedComponents ↥Dᶜ,
      w ∈ frontier (faceSet D g) ↔ g = f₁ ∨ g = f₂ := fun w hw g ↦ by
    have hw_not_g : w ∉ faceSet D g := fun hwg ↦ faceSet_subset_compl g hwg (hND_eq ▸ hw).2
    constructor
    · intro hwfr; obtain ⟨q, hqN, hqg⟩ := _root_.mem_closure_iff.mp hwfr.1 N hN_open hw.1
      rcases (show q ∈ N₁ ∪ N₂ by rw [← hNcompl]; exact ⟨hqN, faceSet_subset_compl g hqg⟩) with
        hq1 | hq2
      · exact Or.inl (by_contra fun hne ↦
          Set.disjoint_left.mp (faceSet_disjoint_of_ne hne) hqg (hN₁_sub hq1))
      · exact Or.inr (by_contra fun hne ↦
          Set.disjoint_left.mp (faceSet_disjoint_of_ne hne) hqg (hN₂_sub hq2))
    · rintro (rfl | rfl)
      · exact ⟨closure_mono hN₁_sub (hAll w hw).1, fun hint ↦ hw_not_g (interior_subset hint)⟩
      · exact ⟨closure_mono hN₂_sub (hAll w hw).2.1, fun hint ↦ hw_not_g (interior_subset hint)⟩
  exact ⟨N, N₁, N₂, f₁, f₂, hN_open, φ.isOpenMap _ (Metric.isOpen_ball.inter Metric.isOpen_ball),
    φ.isOpenMap _ (Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl), hzN,
    ⟨⟨z, hzN⟩, (convex_ball (1 : ℂ) δ).isPreconnected.image φ φ.continuous.continuousOn⟩, hdisj,
    hN₁_sub, hN₂_sub, hNcompl, hND_eq, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hAll, hFr⟩

/-- If the open interior of an edge `e ∈ H.edgeSet` meets the frontier of a face `f`, then the
entire open edge interior is contained in `frontier (faceSet D f)`. -/
theorem IsPlanarDrawing.edgeInterior_subset_frontier_of_inter_nonempty [Finite V]
    {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : H.IsPlanarDrawing ν γ)
    (f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ)
    {e : Sym2 V} (he : e ∈ H.edgeSet)
    (hinter : (edgeInterior γ e ∩ frontier (faceSet (planarDrawingSet H ν γ) f)).Nonempty) :
    edgeInterior γ e ⊆ frontier (faceSet (planarDrawingSet H ν γ) f) := by
  induction e using Sym2.ind with | _ u v =>
  have h : H.Adj u v := he
  let E := edgeInterior γ s(u, v); let F := frontier (faceSet (planarDrawingSet H ν γ) f)
  have hE_conn : IsConnected E := by
    rw [show E = γ h '' Ioo (0 : I) 1 from hD.edgeInterior_mk h]
    exact (isConnected_Ioo (zero_lt_one (α := I))).image _ (γ h).continuous.continuousOn
  have hnbhd : ∀ z ∈ E ∩ F, ∃ N : Set ℂ, IsOpen N ∧ z ∈ N ∧ N ∩ E ⊆ F := fun z ⟨hzE, hzF⟩ ↦ by
    obtain ⟨N, _, _, f₁, f₂, hN_open, _, _, hzN, _, _, _, _, _, _, _, _, _, hFr⟩ :=
      local_two_sided_decomposition hD h hzE
    exact ⟨N, hN_open, hzN, fun w hw ↦ (hFr w hw f).mpr ((hFr z ⟨hzN, hzE⟩ f).mp hzF)⟩
  let U₁ : Set ℂ := ⋃ (z : ℂ) (hz : z ∈ E ∩ F), (hnbhd z hz).choose
  have hU₁_open : IsOpen U₁ :=
    isOpen_iUnion fun z ↦ isOpen_iUnion fun hz ↦ (hnbhd z hz).choose_spec.1
  have hU₁_sub : E ∩ U₁ ⊆ F := fun _ ⟨hwE, hwU₁⟩ ↦ by
    obtain ⟨z, hz, hwN⟩ := by simpa only [U₁, mem_iUnion] using hwU₁
    exact (hnbhd z hz).choose_spec.2.2 ⟨hwN, hwE⟩
  have hcov : E ⊆ U₁ ∪ Fᶜ := fun w hwE ↦ by
    by_cases hwF : w ∈ F
    · exact Or.inl (by simp only [U₁, mem_iUnion]; exact ⟨w, ⟨hwE, hwF⟩,
        (hnbhd w ⟨hwE, hwF⟩).choose_spec.2.1⟩)
    · exact Or.inr hwF
  have hne₁ : (E ∩ U₁).Nonempty := by
    obtain ⟨z, hzE, hzF⟩ := hinter
    exact ⟨z, hzE, by simp only [U₁, mem_iUnion]; exact ⟨z, ⟨hzE, hzF⟩,
      (hnbhd z ⟨hzE, hzF⟩).choose_spec.2.1⟩⟩
  intro w hwE; by_contra hwF
  obtain ⟨_, hqE, hqU₁, hqU₂⟩ :=
    hE_conn.isPreconnected U₁ Fᶜ hU₁_open isClosed_frontier.isOpen_compl hcov hne₁ ⟨w, hwE, hwF⟩
  exact hqU₂ (hU₁_sub ⟨hqE, hqU₁⟩)

private lemma locallyConnectedSpace_unitInterval : LocallyConnectedSpace I := by
  rw [locallyConnectedSpace_iff_connected_subsets]; intro x U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball x ε, Metric.ball_mem_nhds x hε, ?_, hsub⟩
  have himg : (Subtype.val : I → ℝ) '' Metric.ball x ε = Icc (0 : ℝ) 1 ∩ Metric.ball (x : ℝ) ε := by
    ext r; simp only [mem_image, Metric.mem_ball, Subtype.dist_eq, mem_inter_iff, Subtype.exists]
    exact ⟨fun ⟨_, haI, had, hEq⟩ ↦ hEq ▸ ⟨haI, had⟩, fun ⟨hrI, hrd⟩ ↦ ⟨r, hrI, hrd, rfl⟩⟩
  exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := Metric.ball x ε)).mp
    (himg ▸ ((convex_Icc (0 : ℝ) 1).inter (convex_ball (x : ℝ) ε)).isPreconnected)

private lemma locallyConnectedSpace_sUnion_of_finite {X : Type*} [TopologicalSpace X]
    {𝒞 : Set (Set X)} (hfin : 𝒞.Finite)
    (hclosed : ∀ s ∈ 𝒞, IsClosed s) (hlc : ∀ s ∈ 𝒞, LocallyConnectedSpace s) :
    LocallyConnectedSpace (⋃₀ 𝒞) := by
  classical
  rw [locallyConnectedSpace_iff_connected_subsets]; intro x U hU
  rw [nhds_induced, Filter.mem_comap] at hU; obtain ⟨W, hW_nhds, hW_sub⟩ := hU
  obtain ⟨W₀, hW₀_sub, hW₀_open, hxW₀⟩ := _root_.mem_nhds_iff.mp hW_nhds
  let 𝒞_in : Set (Set X) := {s ∈ 𝒞 | x.1 ∈ s}; let 𝒞_out : Set (Set X) := {s ∈ 𝒞 | x.1 ∉ s}
  let W' : Set X := W₀ ∩ (⋃₀ 𝒞_out)ᶜ
  have hW'_open : IsOpen W' := hW₀_open.inter
    ((hfin.subset (sep_subset 𝒞 _)).isClosed_sUnion fun s hs ↦ hclosed s hs.1).isOpen_compl
  have hxW' : x.1 ∈ W' := ⟨hxW₀, fun ⟨_, hs, hxs⟩ ↦ hs.2 hxs⟩
  have hchoose : ∀ s ∈ 𝒞_in, ∃ O : Set X, IsOpen O ∧ x.1 ∈ O ∧ O ⊆ W' ∧ IsConnected (s ∩ O) := by
    intro s hs; have : LocallyConnectedSpace s := hlc s hs.1
    let xs : s := ⟨x.1, hs.2⟩
    let Vs : Set s := connectedComponentIn ((Subtype.val : s → X) ⁻¹' W') xs
    have hVs_open : IsOpen Vs := (hW'_open.preimage continuous_subtype_val).connectedComponentIn
    have hVs_sub : Vs ⊆ (Subtype.val : s → X) ⁻¹' W' := connectedComponentIn_subset _ _
    have hVs_conn : IsConnected Vs := isConnected_connectedComponentIn_iff.mpr hxW'
    obtain ⟨O₀, hO₀_open, hO₀_eq⟩ := isOpen_induced_iff.mp hVs_open
    let O : Set X := O₀ ∩ W'
    have hsO_eq : s ∩ O = Subtype.val '' Vs := by
      ext y; exact ⟨fun ⟨hys, hyO₀, _⟩ ↦ ⟨⟨y, hys⟩, by rwa [← hO₀_eq], rfl⟩,
        fun ⟨⟨y, hys⟩, hyVs, hEq⟩ ↦ hEq ▸ ⟨hys, (by rwa [hO₀_eq] : (⟨y, hys⟩ : s) ∈
          (Subtype.val : s → X) ⁻¹' O₀), hVs_sub hyVs⟩⟩
    refine ⟨O, hO₀_open.inter hW'_open,
      (hsO_eq ▸ ⟨xs, mem_connectedComponentIn hxW', rfl⟩ : x.1 ∈ s ∩ O).2, inter_subset_right, ?_⟩
    rw [hsO_eq]; exact hVs_conn.image Subtype.val continuous_subtype_val.continuousOn
  let O_fun : 𝒞_in → Set X := fun s ↦ (hchoose s.1 s.2).choose
  let O : Set X := W' ∩ ⋂ s : 𝒞_in, O_fun s
  have : Finite 𝒞_in := (hfin.subset (sep_subset 𝒞 _)).to_subtype
  have hO_open : IsOpen O :=
    hW'_open.inter (isOpen_iInter_of_finite fun s ↦ (hchoose s.1 s.2).choose_spec.1)
  have hxO : x.1 ∈ O := ⟨hxW', mem_iInter.mpr fun s ↦ (hchoose s.1 s.2).choose_spec.2.1⟩
  let C : Set X := ⋃ s : 𝒞_in, (s.1 ∩ O_fun s)
  have hC_sub_U0 : C ⊆ ⋃₀ 𝒞 := fun _ hy ↦ by
    obtain ⟨s, hys, _⟩ := mem_iUnion.mp hy; exact ⟨s.1, s.2.1, hys⟩
  have hO_inter_sub : (⋃₀ 𝒞) ∩ O ⊆ C := fun _ ⟨⟨s, hs𝒞, hys⟩, hyW', hyI⟩ ↦ by
    have hs_in : s ∈ 𝒞_in := ⟨hs𝒞, by_contra fun hxnot ↦ hyW'.2 ⟨s, ⟨hs𝒞, hxnot⟩, hys⟩⟩
    exact mem_iUnion.mpr ⟨⟨s, hs_in⟩, hys, mem_iInter.mp hyI ⟨s, hs_in⟩⟩
  let V₀ : Set (⋃₀ 𝒞) := (Subtype.val : ⋃₀ 𝒞 → X) ⁻¹' C
  refine ⟨V₀, _root_.mem_nhds_iff.mpr ⟨(Subtype.val : ⋃₀ 𝒞 → X) ⁻¹' O,
    fun y hyO ↦ hO_inter_sub ⟨y.2, hyO⟩, hO_open.preimage continuous_subtype_val, hxO⟩, ?_,
    fun _ hyV ↦ by
      obtain ⟨s, _, hyO⟩ := mem_iUnion.mp hyV
      exact hW_sub (hW₀_sub ((hchoose s.1 s.2).choose_spec.2.2.1 hyO).1)⟩
  have himg : Subtype.val '' V₀ = C := by
    ext y; simp only [V₀, mem_image, mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hC_sub_U0 h, h⟩⟩
  have hC_pre : IsPreconnected C := by
    rw [show C = ⋃₀ range (fun s : 𝒞_in ↦ s.1 ∩ O_fun s) from (sUnion_range _).symm]
    exact isPreconnected_sUnion x.1 _
      (by rintro _ ⟨s, rfl⟩; exact ⟨s.2.2, (hchoose s.1 s.2).choose_spec.2.1⟩)
      (by rintro _ ⟨s, rfl⟩; exact (hchoose s.1 s.2).choose_spec.2.2.2.isPreconnected)
  exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := V₀)).mp (himg ▸ hC_pre)

/-- The frontier of every face of a finite planar drawing is locally connected. -/
theorem IsPlanarDrawing.locallyConnectedSpace_frontier_faceSet [Finite V]
    {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : H.IsPlanarDrawing ν γ)
    (f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ) :
    LocallyConnectedSpace (frontier (faceSet (planarDrawingSet H ν γ) f)) := by
  let D := planarDrawingSet H ν γ; let F := frontier (faceSet D f)
  let 𝒞₁ : Set (Set ℂ) := (fun v : V ↦ ({ν v} : Set ℂ)) '' {v : V | ν v ∈ F}
  let 𝒞₂ : Set (Set ℂ) :=
    ⋃ (u : V) (v : V) (h : H.Adj u v) (_ : (edgeInterior γ s(u, v) ∩ F).Nonempty), {range (γ h)}
  let 𝒞 : Set (Set ℂ) := 𝒞₁ ∪ 𝒞₂
  have h𝒞_fin : 𝒞.Finite :=
    ((Set.toFinite _).image _).union (Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦
      Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_singleton _)
  have hcover : ⋃₀ 𝒞 = F := by
    ext z; constructor
    · rintro ⟨_, ⟨v, hvF, rfl⟩ | hS2, hzS⟩
      · rwa [mem_singleton_iff.mp hzS]
      · simp only [𝒞₂, mem_iUnion, mem_singleton_iff] at hS2; obtain ⟨u, v, h, hne, rfl⟩ := hS2
        have hcl_Ioo : (univ : Set I) ⊆ closure (Ioo (0 : I) 1) := fun t _ ↦ by
          rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
          have himg : (Subtype.val : I → ℝ) '' Ioo (0 : I) 1 = Ioo (0 : ℝ) 1 := by
            ext r; simp only [mem_image, mem_Ioo, Subtype.exists]
            exact ⟨fun ⟨_, _, ha, hEq⟩ ↦ hEq ▸ ha, fun hr ↦ ⟨r, ⟨hr.1.le, hr.2.le⟩, hr, rfl⟩⟩
          rw [himg, closure_Ioo (zero_ne_one (α := ℝ))]; exact t.2
        have hsub : range (γ h) ⊆ closure (edgeInterior γ s(u, v)) := by
          rw [hD.edgeInterior_mk h]
          exact (image_univ (f := γ h)).symm.trans_subset
            ((image_mono hcl_Ioo).trans (image_closure_subset_closure_image (γ h).continuous))
        exact isClosed_frontier.closure_subset_iff.mpr
          (hD.edgeInterior_subset_frontier_of_inter_nonempty f h hne) (hsub hzS)
    · intro hzF
      rcases mem_planarDrawingSet_iff.mp
        (frontier_faceSet_subset isCompact_planarDrawingSet.isClosed f hzF) with
        ⟨v, rfl⟩ | ⟨u, v, h, hz_range⟩
      · exact ⟨{ν v}, Or.inl ⟨v, hzF, rfl⟩, rfl⟩
      · by_cases hzu : z = ν u
        · subst hzu; exact ⟨{ν u}, Or.inl ⟨u, hzF, rfl⟩, rfl⟩
        · by_cases hzv : z = ν v
          · subst hzv; exact ⟨{ν v}, Or.inl ⟨v, hzF, rfl⟩, rfl⟩
          · have hze : z ∈ edgeInterior γ s(u, v) := by
              rw [hD.edgeInterior_mk h, ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo
                (hD.injective_arc h)]
              exact ⟨hz_range, fun hm ↦ hm.elim hzu hzv⟩
            exact ⟨range (γ h), Or.inr (by
              simp only [𝒞₂, mem_iUnion, mem_singleton_iff]; exact ⟨u, v, h, ⟨z, hze, hzF⟩, rfl⟩),
              hz_range⟩
  change LocallyConnectedSpace F; rw [← hcover]
  refine locallyConnectedSpace_sUnion_of_finite h𝒞_fin ?_ ?_
  · rintro _ (⟨_, _, rfl⟩ | hS2); · exact isClosed_singleton
    · simp only [𝒞₂, mem_iUnion, mem_singleton_iff] at hS2
      obtain ⟨_, _, h, _, rfl⟩ := hS2; exact (isCompact_range (γ h).continuous).isClosed
  · rintro _ (⟨_, _, rfl⟩ | hS2); · infer_instance
    · simp only [𝒞₂, mem_iUnion, mem_singleton_iff] at hS2
      obtain ⟨_, _, h, _, rfl⟩ := hS2
      have : LocallyConnectedSpace I := locallyConnectedSpace_unitInterval
      exact ((γ h).rangeHomeomorph (hD.injective_arc h)).symm.locallyConnectedSpace

/-- Near an interior point `z` of an edge `e ∈ H.edgeSet` lying on the frontier of a face `f`:
- If `e` is not a bridge, `f` has preconnected approach regions at every point of `e` near `z`.
- If `e` is a bridge, `f` splits locally near `z` into two disjoint open sides `N₁, N₂` whose
  closures both contain every point of `e` near `z`, and each side has preconnected approach
  regions there. -/
theorem IsPlanarDrawing.exists_local_face_sides_of_mem_edgeInterior [Finite V]
    {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : H.IsPlanarDrawing ν γ)
    (f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ)
    {e : Sym2 V} (he : e ∈ H.edgeSet)
    {z : ℂ} (hz : z ∈ edgeInterior γ e)
    (hzfr : z ∈ frontier (faceSet (planarDrawingSet H ν γ) f)) :
    (¬ H.IsBridge e →
      ∃ N : Set ℂ, IsOpen N ∧ z ∈ N ∧
        (∀ w ∈ N ∩ edgeInterior γ e,
          TauCeti.IsPreconnectedApproachAt (faceSet (planarDrawingSet H ν γ) f) w) ∧
        N ∩ planarDrawingSet H ν γ = N ∩ edgeInterior γ e) ∧
    (H.IsBridge e →
      ∃ N N₁ N₂ : Set ℂ, IsOpen N ∧ IsOpen N₁ ∧ IsOpen N₂ ∧ z ∈ N ∧
        Disjoint N₁ N₂ ∧
        N ∩ faceSet (planarDrawingSet H ν γ) f = N₁ ∪ N₂ ∧
        N ∩ planarDrawingSet H ν γ = N ∩ edgeInterior γ e ∧
        ∀ w ∈ N ∩ edgeInterior γ e,
          w ∈ closure N₁ ∧ w ∈ closure N₂ ∧
          TauCeti.IsPreconnectedApproachAt N₁ w ∧
          TauCeti.IsPreconnectedApproachAt N₂ w) := by
  induction e using Sym2.ind with | _ u v =>
  have h : H.Adj u v := he; let D := planarDrawingSet H ν γ
  obtain ⟨N, N₁, N₂, f₁, f₂, hN_open, hN₁_open, hN₂_open, hzN, hN_conn, hdisj,
    hN₁_sub, hN₂_sub, hNcompl, hND_eq, hN₁_ne, hN₂_ne, hAll, hFr⟩ :=
    local_two_sided_decomposition hD h hz
  have hf_mem : f = f₁ ∨ f = f₂ := (hFr z ⟨hzN, hz⟩ f).mp hzfr
  constructor
  · intro hcyc
    obtain ⟨g₁, g₂, hgne, _, hginc⟩ := hD.cycle_edge_faces h hcyc
    have h12_ne : f₁ ≠ f₂ := fun heq ↦ by
      have h1 : g₁ = f₁ := by
        rcases (hFr z ⟨hzN, hz⟩ g₁).mp (hD.edgeInterior_subset_frontier_of_inter_nonempty g₁ h
          ((hginc g₁).mpr (Or.inl rfl)) hz) with rfl | rfl <;> simp [heq]
      have h2 : g₂ = f₁ := by
        rcases (hFr z ⟨hzN, hz⟩ g₂).mp (hD.edgeInterior_subset_frontier_of_inter_nonempty g₂ h
          ((hginc g₂).mpr (Or.inr rfl)) hz) with rfl | rfl <;> simp [heq]
      exact hgne (h1.trans h2.symm)
    have hside : ∀ {A B : Set ℂ} {g : ConnectedComponents ↥Dᶜ}, N ∩ Dᶜ = A ∪ B →
        A ⊆ faceSet D f → B ⊆ faceSet D g → f ≠ g → A ∩ N = faceSet D f ∩ N :=
      fun {A B _} hAB hAf hBg hfg ↦ by
        ext q; refine ⟨fun ⟨hqA, hqN⟩ ↦ ⟨hAf hqA, hqN⟩, fun ⟨hqf, hqN⟩ ↦ ?_⟩
        rcases (show q ∈ A ∪ B by rw [← hAB]; exact ⟨hqN, faceSet_subset_compl f hqf⟩) with
          hqA | hqB
        · exact ⟨hqA, hqN⟩
        · exact (Set.disjoint_left.mp (faceSet_disjoint_of_ne hfg) hqf (hBg hqB)).elim
    refine ⟨N, hN_open, hzN, fun w hw ↦ ?_, hND_eq⟩
    rcases hf_mem with rfl | rfl
    · exact isPreconnectedApproachAt_congr_nhds (hN_open.mem_nhds hw.1)
        (hside hNcompl hN₁_sub hN₂_sub h12_ne) (hAll w hw).2.2.1
    · exact isPreconnectedApproachAt_congr_nhds (hN_open.mem_nhds hw.1)
        (hside (hNcompl.trans (union_comm N₁ N₂)) hN₂_sub hN₁_sub h12_ne.symm) (hAll w hw).2.2.2
  · intro hbr
    let H' := H.deleteEdges {s(u, v)}
    let γ' : ∀ ⦃a b : V⦄, H'.Adj a b → _root_.Path (ν a) (ν b) :=
      fun _ _ h' ↦ γ (deleteEdges_le _ h')
    have hD' : H'.IsPlanarDrawing ν γ' := hD.mono (deleteEdges_le _)
    let D' := planarDrawingSet H' ν γ'
    have hD_sub : D' ⊆ D := planarDrawingSet_mono (deleteEdges_le _)
    have hsub : Dᶜ ⊆ D'ᶜ := compl_subset_compl.mpr hD_sub
    have hD_eq : D = D' ∪ range (γ h) := planarDrawingSet_eq_deleteEdges_union hD h
    let Φ : ConnectedComponents ↥Dᶜ → ConnectedComponents ↥D'ᶜ :=
      (continuous_subtype_val.subtype_mk (fun x : ↥Dᶜ ↦ hsub x.2)).connectedComponentsMap
    have hΦ_surj : Surjective Φ := fun c ↦ by
      obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
        isCompact_planarDrawingSet.isClosed.isOpen_compl.connectedComponentIn x
        (mem_connectedComponentIn hx)
      obtain ⟨y, hyB, hyA⟩ := exists_mem_ball_sdiff_range_arc (γ h) (hD.injective_arc h) x hr
      have hyD' : y ∈ D'ᶜ := connectedComponentIn_subset D'ᶜ x (hball hyB)
      have hyD : y ∈ Dᶜ := fun hyD_in ↦ (hD_eq ▸ hyD_in).elim hyD' hyA
      exact ⟨ConnectedComponents.mk ⟨y, hyD⟩,
        (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hsub hyD) hx).mpr
          (connectedComponentIn_eq (hball hyB)).symm⟩
    have : Finite (ConnectedComponents ↥Dᶜ) := hD.finite_connectedComponents_compl
    have : Finite (ConnectedComponents ↥D'ᶜ) := hD'.finite_connectedComponents_compl
    obtain ⟨eqv⟩ := hD.bridge_face_equiv h hbr
    have hΦ_inj : Injective Φ := by
      classical
      let _ : Fintype (ConnectedComponents ↥Dᶜ) := Fintype.ofFinite _
      let _ : Fintype (ConnectedComponents ↥D'ᶜ) := Fintype.ofFinite _
      exact ((Fintype.bijective_iff_surjective_and_card Φ).mpr ⟨hΦ_surj, Fintype.card_congr eqv⟩).1
    have hN_sub_D'c : N ⊆ D'ᶜ := fun q hqN hqD' ↦ edgeInterior_subset_deleteEdges_compl hD h
      (show q ∈ N ∩ edgeInterior γ s(u, v) by rw [← hND_eq]; exact ⟨hqN, hD_sub hqD'⟩).2 hqD'
    have hmk : ∀ {x : ℂ} {g : ConnectedComponents ↥Dᶜ} (hx : x ∈ Dᶜ),
        x ∈ faceSet D g → g = ConnectedComponents.mk ⟨x, hx⟩ := fun hx hxg ↦ by_contra fun hne ↦
      Set.disjoint_left.mp (faceSet_disjoint_of_ne hne) hxg
        (by rw [faceSet_mk hx]; exact mem_connectedComponentIn hx)
    obtain ⟨x₁, hx₁⟩ := hN₁_ne; obtain ⟨x₂, hx₂⟩ := hN₂_ne
    have hx₁' : x₁ ∈ N ∩ Dᶜ := by rw [hNcompl]; exact Or.inl hx₁
    have hx₂' : x₂ ∈ N ∩ Dᶜ := by rw [hNcompl]; exact Or.inr hx₂
    have h12_eq : f₁ = f₂ := hΦ_inj <| by
      rw [hmk hx₁'.2 (hN₁_sub hx₁), hmk hx₂'.2 (hN₂_sub hx₂)]
      exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        (hsub hx₁'.2) (hsub hx₂'.2)).mpr
        (connectedComponentIn_eq
          (hN_conn.isPreconnected.subset_connectedComponentIn hx₂'.1 hN_sub_D'c hx₁'.1)).symm
    have hf₁ : f₁ = f := by rcases hf_mem with rfl | rfl <;> [rfl; exact h12_eq]
    have hf₂ : f₂ = f := by rcases hf_mem with rfl | rfl <;> [exact h12_eq.symm; rfl]
    have hNface : N ∩ faceSet D f = N₁ ∪ N₂ := by
      ext q
      refine ⟨fun ⟨hqN, hqf⟩ ↦ by rw [← hNcompl]; exact ⟨hqN, faceSet_subset_compl f hqf⟩, ?_⟩
      rintro (hq1 | hq2)
      · exact ⟨(show q ∈ N ∩ Dᶜ by rw [hNcompl]; exact Or.inl hq1).1, hf₁ ▸ hN₁_sub hq1⟩
      · exact ⟨(show q ∈ N ∩ Dᶜ by rw [hNcompl]; exact Or.inr hq2).1, hf₂ ▸ hN₂_sub hq2⟩
    exact ⟨N, N₁, N₂, hN_open, hN₁_open, hN₂_open, hzN, hdisj, hNface, hND_eq, hAll⟩

end SimpleGraph

end
