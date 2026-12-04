module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarFaces

import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import PaperLib.Topology.Path.Arc
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Set.Card
import TauCeti.Topology.ConnectedComponents

/-!
# Face Boundary Side Multiplicities and Double Counting in Planar Drawings

This module defines edge-face boundary multiplicities (`SimpleGraph.edgeFaceMultiplicity`) and
face boundary side counts (`SimpleGraph.faceBoundarySides`) for finite topological planar drawings
in `ℂ`, and proves under standard Lean axioms:
- exact boundary-side double counting `∑ f, faceBoundarySides H ν γ f = 2 * |E(H)|`, handling
  non-bridge edges (multiplicity `1` on two distinct faces via Schoenflies cycle separation) and
  bridge edges (multiplicity `2` on a unique face);
- the lower bound `3 ≤ faceBoundarySides H ν γ f` whenever another face exists, whenever `f` is
  bounded in `ℂ`, or whenever `H` contains a non-bridge edge.

## Main declarations

- `SimpleGraph.edgeFaceMultiplicity`, `SimpleGraph.edgeFaceMultiplicity_def`,
  `SimpleGraph.edgeFaceMultiplicity_of_not_isBridge`.
- `SimpleGraph.faceBoundarySides`, `SimpleGraph.faceBoundarySides_def`,
  `SimpleGraph.faceBoundarySides_eq_card_of_forall_not_isBridge`.
- `SimpleGraph.sum_faceBoundarySides_eq`,
  `SimpleGraph.three_le_faceBoundarySides_of_exists_ne`,
  `SimpleGraph.three_le_faceBoundarySides_of_isBounded`,
  `SimpleGraph.three_le_faceBoundarySides_of_not_isBridge`.
-/

public section

namespace SimpleGraph

open Complex Function Set Topology
open scoped unitInterval

section FaceBoundarySides

variable {V : Type*}

/-- The boundary side multiplicity of an unoriented edge `e : Sym2 V` on a face `f` of a planar
drawing `(H, ν, γ)`: `0` if `edgeInterior γ e` misses `frontier (faceSet D_H f)`, `1` if it
meets `frontier (faceSet D_H f)` as well as another face's frontier, and `2` if both sides of `e`
lie in the single face `f`. -/
noncomputable def edgeFaceMultiplicity {H : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v))
    (f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ) (e : Sym2 V) : ℕ := by
  classical
  exact if (edgeInterior γ e ∩ frontier (faceSet (planarDrawingSet H ν γ) f)).Nonempty then
    if ∃ f' ≠ f, (edgeInterior γ e ∩ frontier (faceSet (planarDrawingSet H ν γ) f')).Nonempty
    then 1 else 2
  else 0

/-- Definitional expansion of `SimpleGraph.edgeFaceMultiplicity`. -/
theorem edgeFaceMultiplicity_def {H : SimpleGraph V} {ν : V → ℂ}
    (γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v))
    (f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ) (e : Sym2 V) :
    edgeFaceMultiplicity γ f e = by
      classical
      exact if (edgeInterior γ e ∩ frontier (faceSet (planarDrawingSet H ν γ) f)).Nonempty then
        if ∃ f' ≠ f,
          (edgeInterior γ e ∩ frontier (faceSet (planarDrawingSet H ν γ) f')).Nonempty
        then 1 else 2
      else 0 := by
  rfl

/-- For a non-bridge edge `e ∈ H.edgeSet` in a finite planar drawing,
`edgeFaceMultiplicity γ f e` is `1` when `edgeInterior γ e` meets `frontier (faceSet D_H f)` and
`0` otherwise. -/
theorem edgeFaceMultiplicity_of_not_isBridge [Finite V] {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hD : H.IsPlanarDrawing ν γ)
    (f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ) {e : Sym2 V}
    (he : e ∈ H.edgeSet) (hcyc : ¬ H.IsBridge e) :
    edgeFaceMultiplicity γ f e = by
      classical
      exact if (edgeInterior γ e ∩ frontier (faceSet (planarDrawingSet H ν γ) f)).Nonempty
        then 1 else 0 := by
  classical
  induction e using Sym2.ind with | _ u v =>
  obtain ⟨f₁, f₂, hne, _, hinc⟩ := hD.cycle_edge_faces he hcyc
  rw [edgeFaceMultiplicity_def]
  split_ifs with h1 h2
  · rfl
  · exfalso
    rcases (hinc f).mp h1 with rfl | rfl
    · exact h2 ⟨f₂, hne.symm, (hinc f₂).mpr (Or.inr rfl)⟩
    · exact h2 ⟨f₁, hne, (hinc f₁).mpr (Or.inl rfl)⟩
  · rfl

/-- Total number of boundary sides of a face `f` of a finite planar drawing `(H, ν, γ)`,
counting edges with both sides on `f` (bridges/spikes) with multiplicity `2`. -/
noncomputable def faceBoundarySides [Finite V] (H : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v))
    (f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ) : ℕ := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  exact ∑ e : H.edgeSet, edgeFaceMultiplicity γ f e.1

/-- Definitional expansion of `SimpleGraph.faceBoundarySides`. -/
theorem faceBoundarySides_def [Finite V] (H : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v))
    (f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ) :
    faceBoundarySides H ν γ f = by
      classical
      let _ : Fintype H.edgeSet := Fintype.ofFinite _
      exact ∑ e : H.edgeSet, edgeFaceMultiplicity γ f e.1 := by
  rfl

/-- If every edge of `H` bordering `f` is a non-bridge, then `faceBoundarySides H ν γ f` equals
the number of edges of `H` whose open interior meets `frontier (faceSet D_H f)`. -/
theorem faceBoundarySides_eq_card_of_forall_not_isBridge [Finite V] {H : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : H.IsPlanarDrawing ν γ) (f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ)
    (hno_br : ∀ e ∈ H.edgeSet,
      (edgeInterior γ e ∩ frontier (faceSet (planarDrawingSet H ν γ) f)).Nonempty →
        ¬ H.IsBridge e) :
    faceBoundarySides H ν γ f =
      {e ∈ H.edgeSet |
        (edgeInterior γ e ∩ frontier (faceSet (planarDrawingSet H ν γ) f)).Nonempty}.ncard := by
  classical
  rw [faceBoundarySides_def]
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  let S : Finset H.edgeSet := Finset.univ.filter fun e : H.edgeSet ↦
    (edgeInterior γ e.1 ∩ frontier (faceSet (planarDrawingSet H ν γ) f)).Nonempty
  have hsum : ∑ e : H.edgeSet, edgeFaceMultiplicity γ f e.1 = S.card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hmem : (edgeInterior γ e.1 ∩ frontier (faceSet (planarDrawingSet H ν γ) f)).Nonempty
    · rw [edgeFaceMultiplicity_of_not_isBridge hD f e.2 (hno_br e.1 e.2 hmem)]
    · rw [edgeFaceMultiplicity_def]
      split_ifs <;> first | contradiction | rfl
  rw [hsum, ← Set.ncard_coe_finset]
  let g : H.edgeSet → Sym2 V := Subtype.val
  have hg_img : g '' (S : Set H.edgeSet) =
      {e ∈ H.edgeSet |
        (edgeInterior γ e ∩ frontier (faceSet (planarDrawingSet H ν γ) f)).Nonempty} := by
    ext e
    simp only [mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_ofPred_eq, S, g]
    exact ⟨fun ⟨⟨_, he⟩, hinc, rfl⟩ ↦ ⟨he, hinc⟩, fun ⟨he, hinc⟩ ↦ ⟨⟨e, he⟩, hinc, rfl⟩⟩
  rw [← hg_img, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma isPreconnected_ball_sdiff_center (z : ℂ) (r : ℝ) :
    IsPreconnected (Metric.ball z r \ {z}) := by
  let φ : ℝ × ℝ → ℂ := fun p ↦ z + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)
  have hcont : Continuous φ := by fun_prop
  have hImg : φ '' (Ioo (0 : ℝ) r ×ˢ (univ : Set ℝ)) = Metric.ball z r \ {z} := by
    ext w
    simp only [mem_image, mem_prod, mem_Ioo, mem_univ, and_true, mem_sdiff, Metric.mem_ball,
      mem_singleton_iff, φ]
    constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ0, hρr⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hρ0, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρr
      · intro hEq
        have hmul : (ρ : ℂ) * Complex.exp (θ * Complex.I) = 0 := by
          simpa using congrArg (fun u ↦ u - z) hEq
        rcases mul_eq_zero.mp hmul with h1 | h2
        · exact hρ0.ne' (Complex.ofReal_eq_zero.mp h1)
        · exact Complex.exp_ne_zero _ h2
    · rintro ⟨hw, hne⟩
      refine ⟨(‖w - z‖, Complex.arg (w - z)),
        ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hne), ?_⟩, ?_⟩
      · rwa [dist_eq_norm] at hw
      · rw [Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  rw [← hImg]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image φ hcont.continuousOn

private lemma exists_mem_sdiff_range_arc {p q : ℂ} (α : _root_.Path p q) (hα : Injective α)
    {U : Set ℂ} (hU : IsOpen U) (hUne : U.Nonempty) : ∃ y ∈ U, y ∉ range α := by
  by_contra hno
  push Not at hno
  obtain ⟨z, hz⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
  have hsub : Metric.ball z r ⊆ range α := hball.trans hno
  have h3 : ∃ z' ∈ Metric.ball z r, z' ≠ p ∧ z' ≠ q := by
    let w1 : ℂ := z
    let w2 : ℂ := z + ((r / 4 : ℝ) : ℂ)
    let w3 : ℂ := z + ((r / 2 : ℝ) : ℂ)
    have hw1 : w1 ∈ Metric.ball z r := Metric.mem_ball_self hr
    have hw2 : w2 ∈ Metric.ball z r := by
      simp only [Metric.mem_ball, dist_eq_norm, w2, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r / 4)]
      linarith
    have hw3 : w3 ∈ Metric.ball z r := by
      simp only [Metric.mem_ball, dist_eq_norm, w3, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r / 2)]
      linarith
    have h12 : w1 ≠ w2 := fun heq ↦ by
      have : (r / 4 : ℝ) = 0 := Complex.ofReal_eq_zero.mp (by linear_combination -heq)
      linarith
    have h13 : w1 ≠ w3 := fun heq ↦ by
      have : (r / 2 : ℝ) = 0 := Complex.ofReal_eq_zero.mp (by linear_combination -heq)
      linarith
    have h23 : w2 ≠ w3 := fun heq ↦ by
      have : (r / 4 : ℝ) = (r / 2 : ℝ) := Complex.ofReal_injective (by linear_combination heq)
      linarith
    by_cases h1p : w1 = p
    · by_cases h2q : w2 = q
      · exact ⟨w3, hw3, fun h ↦ h13 (h1p.trans h.symm), fun h ↦ h23 (h2q.trans h.symm)⟩
      · exact ⟨w2, hw2, fun h ↦ h12 (h1p.trans h.symm), h2q⟩
    · by_cases h1q : w1 = q
      · by_cases h2p : w2 = p
        · exact ⟨w3, hw3, fun h ↦ h23 (h2p.trans h.symm), fun h ↦ h13 (h1q.trans h.symm)⟩
        · exact ⟨w2, hw2, h2p, fun h ↦ h12 (h1q.trans h.symm)⟩
      · exact ⟨w1, hw1, h1p, h1q⟩
  obtain ⟨z', hz', hzp, hzq⟩ := h3
  obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z' hz'
  have hsub' : Metric.ball z' r' ⊆ range α := hball'.trans hsub
  have hz'_ioo : z' ∈ α '' Ioo (0 : I) 1 := by
    rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hα]
    exact ⟨hsub hz', fun hm ↦ hm.elim hzp hzq⟩
  obtain ⟨t, ht, rfl⟩ := hz'_ioo
  let U₁ : Set ℂ := (α '' Ici t)ᶜ
  let U₂ : Set ℂ := (α '' Iic t)ᶜ
  have hU₁ : IsOpen U₁ := (isClosed_Ici.isCompact.image α.continuous).isClosed.isOpen_compl
  have hU₂ : IsOpen U₂ := (isClosed_Iic.isCompact.image α.continuous).isClosed.isOpen_compl
  have hcov : Metric.ball (α t) r' \ {α t} ⊆ U₁ ∪ U₂ := by
    rintro w ⟨hw, hne⟩
    obtain ⟨s, rfl⟩ := hsub' hw
    have hst : s ≠ t := fun h ↦ hne (congrArg α h)
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · left; rintro ⟨s', hs', hEq⟩; exact not_le_of_gt hlt (hα hEq ▸ hs')
    · right; rintro ⟨s', hs', hEq⟩; exact not_le_of_gt hgt (hα hEq ▸ hs')
  have hne₁ : ((Metric.ball (α t) r' \ {α t}) ∩ U₁).Nonempty := by
    obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp α.continuous.continuousAt r' hr'
    let sR : ℝ := max 0 ((t : ℝ) - δ / 2)
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have hs_lt : sR < (t : ℝ) := max_lt ht0 (by linarith)
    have hs_mem : sR ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, hs_lt.le.trans t.2.2⟩
    let s : I := ⟨sR, hs_mem⟩
    have hdist : Dist.dist s t < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      have hge : (t : ℝ) - δ / 2 ≤ sR := le_max_right _ _
      linarith
    refine ⟨α s, ⟨hmap hdist, fun hEq ↦ hs_lt.ne (congrArg Subtype.val (hα hEq))⟩, ?_⟩
    rintro ⟨s', hs', hEq⟩
    have hle : t ≤ s := hα hEq ▸ hs'
    exact not_le_of_gt hs_lt hle
  have hne₂ : ((Metric.ball (α t) r' \ {α t}) ∩ U₂).Nonempty := by
    obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp α.continuous.continuousAt r' hr'
    let sR : ℝ := min 1 ((t : ℝ) + δ / 2)
    have ht1 : (t : ℝ) < 1 := ht.2
    have hs_gt : (t : ℝ) < sR := lt_min ht1 (by linarith)
    have hs_mem : sR ∈ Icc (0 : ℝ) 1 := ⟨t.2.1.trans hs_gt.le, min_le_left _ _⟩
    let s : I := ⟨sR, hs_mem⟩
    have hdist : Dist.dist s t < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
      have hle : sR ≤ (t : ℝ) + δ / 2 := min_le_right _ _
      linarith
    refine ⟨α s, ⟨hmap hdist, fun hEq ↦ hs_gt.ne' (congrArg Subtype.val (hα hEq))⟩, ?_⟩
    rintro ⟨s', hs', hEq⟩
    have hle : s ≤ t := hα hEq ▸ hs'
    exact not_le_of_gt hs_gt hle
  obtain ⟨w, ⟨hwB, _⟩, hw1, hw2⟩ :=
    (isPreconnected_ball_sdiff_center (α t) r') U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂
  obtain ⟨s, rfl⟩ := hsub' hwB
  rcases le_total t s with hle | hle
  · exact hw1 ⟨s, hle, rfl⟩
  · exact hw2 ⟨s, hle, rfl⟩

/-- Every bridge edge `s(u, v)` of a finite planar drawing borders a unique face `f₀`. -/
private lemma bridge_edge_unique_face [Finite V] {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hD : H.IsPlanarDrawing ν γ)
    {u v : V} (h : H.Adj u v) (hbr : H.IsBridge s(u, v)) :
    ∃! f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ,
      (edgeInterior γ s(u, v) ∩ frontier (faceSet (planarDrawingSet H ν γ) f)).Nonempty := by
  classical
  let H' := H.deleteEdges {s(u, v)}
  let γ' : ∀ ⦃a b : V⦄, H'.Adj a b → _root_.Path (ν a) (ν b) :=
    fun _ _ h' ↦ γ (deleteEdges_le _ h')
  have hD' : H'.IsPlanarDrawing ν γ' := hD.mono (deleteEdges_le _)
  let D := planarDrawingSet H ν γ
  let D' := planarDrawingSet H' ν γ'
  have hD_sub : D' ⊆ D := planarDrawingSet_mono (deleteEdges_le _)
  have hsub : Dᶜ ⊆ D'ᶜ := compl_subset_compl.mpr hD_sub
  have hD'_closed : IsClosed D' := isCompact_planarDrawingSet.isClosed
  have hD_closed : IsClosed D := isCompact_planarDrawingSet.isClosed
  have hF_fin : Finite (ConnectedComponents ↥Dᶜ) := hD.finite_connectedComponents_compl
  have hF'_fin : Finite (ConnectedComponents ↥D'ᶜ) := hD'.finite_connectedComponents_compl
  have hD_eq : D = D' ∪ range (γ h) := by
    ext z
    simp only [D, D', mem_union, mem_planarDrawingSet_iff]
    constructor
    · rintro (hv | ⟨a, b, hab, hz⟩)
      · exact Or.inl (Or.inl hv)
      · by_cases heq : s(a, b) = s(u, v)
        · right
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hz
          · rwa [← hD.range_symm h]
        · exact Or.inl (Or.inr ⟨a, b, deleteEdges_adj.mpr ⟨hab, heq⟩, hz⟩)
    · rintro ((hv | ⟨a, b, hab, hz⟩) | hz)
      · exact Or.inl hv
      · exact Or.inr ⟨a, b, deleteEdges_le _ hab, hz⟩
      · exact Or.inr ⟨u, v, h, hz⟩
  have he_sub_compl : edgeInterior γ s(u, v) ⊆ D'ᶜ := by
    rw [hD.edgeInterior_mk h]
    intro z hz hzD'
    rw [mem_planarDrawingSet_iff] at hzD'
    rcases hzD' with ⟨w, rfl⟩ | ⟨a, b, hab, hz_ab⟩
    · exact hD.vertex_notMem_image_Ioo h w hz
    · have hne : s(u, v) ≠ s(a, b) := Ne.symm (deleteEdges_adj.mp hab).2
      exact Set.disjoint_left.mp
        (hD.disjoint_image_Ioo_range_of_ne h (deleteEdges_le _ hab) hne) hz hz_ab
  let incl : ↥Dᶜ → ↥D'ᶜ := fun x ↦ ⟨x.1, hsub x.2⟩
  have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
  let Φ : ConnectedComponents ↥Dᶜ → ConnectedComponents ↥D'ᶜ :=
    hincl_cont.connectedComponentsMap
  have hΦ_surj : Function.Surjective Φ := by
    intro c
    obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    have hU_open : IsOpen (connectedComponentIn D'ᶜ x) :=
      hD'_closed.isOpen_compl.connectedComponentIn
    obtain ⟨y, hyU, hyA⟩ := exists_mem_sdiff_range_arc (γ h) (hD.injective_arc h) hU_open
      ⟨x, mem_connectedComponentIn hx⟩
    have hyD' : y ∈ D'ᶜ := connectedComponentIn_subset D'ᶜ x hyU
    have hyD : y ∈ Dᶜ := by
      rw [mem_compl_iff, hD_eq]
      rintro (h1 | h2)
      · exact hyD' h1
      · exact hyA h2
    refine ⟨ConnectedComponents.mk ⟨y, hyD⟩, ?_⟩
    exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hsub hyD) hx).mpr
      (connectedComponentIn_eq hyU).symm
  obtain ⟨eqv⟩ := hD.bridge_face_equiv h hbr
  have hΦ_inj : Function.Injective Φ := by
    let _ : Fintype (ConnectedComponents ↥Dᶜ) := Fintype.ofFinite _
    let _ : Fintype (ConnectedComponents ↥D'ᶜ) := Fintype.ofFinite _
    have hcard : Fintype.card (ConnectedComponents ↥Dᶜ) =
        Fintype.card (ConnectedComponents ↥D'ᶜ) := Fintype.card_congr eqv
    exact (Fintype.bijective_iff_surjective_and_card Φ).mpr ⟨hΦ_surj, hcard⟩ |>.1
  have he_conn : IsConnected (edgeInterior γ s(u, v)) := by
    rw [hD.edgeInterior_mk h]
    exact (isConnected_Ioo (zero_lt_one (α := I))).image _ (γ h).continuous.continuousOn
  obtain ⟨w₀, hw₀⟩ := he_conn.nonempty
  have hw₀D' : w₀ ∈ D'ᶜ := he_sub_compl hw₀
  let c₀ : ConnectedComponents ↥D'ᶜ := ConnectedComponents.mk ⟨w₀, hw₀D'⟩
  have he_sub_c₀ : edgeInterior γ s(u, v) ⊆ faceSet D' c₀ := by
    rw [faceSet_mk hw₀D']
    exact he_conn.isPreconnected.subset_connectedComponentIn hw₀ he_sub_compl
  obtain ⟨f₀, hf₀⟩ := hΦ_surj c₀
  have hunique : ∀ f : ConnectedComponents ↥Dᶜ,
      (edgeInterior γ s(u, v) ∩ frontier (faceSet D f)).Nonempty → f = f₀ := by
    rintro f ⟨z, hze, hzfr⟩
    have hzU : z ∈ faceSet D' c₀ := he_sub_c₀ hze
    have hUopen : IsOpen (faceSet D' c₀) := isOpen_faceSet hD'_closed c₀
    obtain ⟨y, hyU, hyf⟩ := _root_.mem_closure_iff.mp hzfr.1 (faceSet D' c₀) hUopen hzU
    obtain ⟨xf, hxf, rfl, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f
    rw [hfeq] at hyf
    have hyD : y ∈ Dᶜ := connectedComponentIn_subset Dᶜ xf hyf
    have h1 : connectedComponentIn D'ᶜ xf = connectedComponentIn D'ᶜ y :=
      connectedComponentIn_eq (connectedComponentIn_mono xf hsub hyf)
    have h2 : connectedComponentIn D'ᶜ w₀ = connectedComponentIn D'ᶜ y := by
      rw [faceSet_mk hw₀D'] at hyU
      exact connectedComponentIn_eq hyU
    have hΦ_eq : Φ (ConnectedComponents.mk ⟨xf, hxf⟩) = c₀ :=
      (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hsub hxf) hw₀D').mpr
        (h1.trans h2.symm)
    exact hΦ_inj (hΦ_eq.trans hf₀.symm)
  have hex : (edgeInterior γ s(u, v) ∩ frontier (faceSet D f₀)).Nonempty := by
    have hcl_compl : w₀ ∈ closure (Dᶜ) := by
      rw [_root_.mem_closure_iff]
      intro U hU hw₀U
      have hVopen : IsOpen (U ∩ D'ᶜ) := hU.inter hD'_closed.isOpen_compl
      obtain ⟨y, ⟨hyU, hyD'⟩, hyA⟩ :=
        exists_mem_sdiff_range_arc (γ h) (hD.injective_arc h) hVopen ⟨w₀, hw₀U, hw₀D'⟩
      refine ⟨y, hyU, ?_⟩
      rw [mem_compl_iff, hD_eq]
      rintro (h1 | h2)
      · exact hyD' h1
      · exact hyA h2
    have hDc_union : Dᶜ = ⋃ f : ConnectedComponents ↥Dᶜ, faceSet D f := by
      ext z
      simp only [mem_iUnion]
      constructor
      · intro hz
        exact ⟨ConnectedComponents.mk ⟨z, hz⟩,
          by rw [faceSet_mk hz]; exact mem_connectedComponentIn hz⟩
      · rintro ⟨f, hzf⟩
        exact faceSet_subset_compl f hzf
    rw [hDc_union, closure_iUnion_of_finite] at hcl_compl
    obtain ⟨f, hwf⟩ := mem_iUnion.mp hcl_compl
    have hw₀D : w₀ ∈ D := by
      rw [hD_eq]
      exact Or.inr (image_subset_range _ _ ((hD.edgeInterior_mk h) ▸ hw₀))
    have hwfr : w₀ ∈ frontier (faceSet D f) :=
      ⟨hwf, fun hint ↦ faceSet_subset_compl f (interior_subset hint) hw₀D⟩
    have hf_eq : f = f₀ := hunique f ⟨w₀, hw₀, hwfr⟩
    exact ⟨w₀, hw₀, hf_eq ▸ hwfr⟩
  exact ⟨f₀, hex, hunique⟩

/-- **Face Boundary Side Double Counting**: for every topological planar drawing `(H, ν, γ)` of
a finite simple graph `H`, summing `faceBoundarySides H ν γ f` over all faces equals
`2 * |E(H)|`. -/
theorem sum_faceBoundarySides_eq [Finite V] {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hD : H.IsPlanarDrawing ν γ)
    [Fintype (ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ)] :
    ∑ f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ, faceBoundarySides H ν γ f =
      2 * H.edgeSet.ncard := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  simp_rw [faceBoundarySides_def]
  rw [Finset.sum_comm]
  have hedge : ∀ e : H.edgeSet,
      ∑ f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ,
        edgeFaceMultiplicity γ f e.1 = 2 := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    by_cases hbr : H.IsBridge s(u, v)
    · obtain ⟨f₀, hf₀, hunique⟩ := bridge_edge_unique_face hD he hbr
      rw [Finset.sum_eq_single f₀]
      · have hnone : ¬ ∃ f' ≠ f₀,
            (edgeInterior γ s(u, v) ∩ frontier (faceSet (planarDrawingSet H ν γ) f')).Nonempty := by
          rintro ⟨f', hne, hf'⟩
          exact hne (hunique f' hf')
        rw [edgeFaceMultiplicity_def]
        simp only [hf₀, hnone, ↓reduceIte]
      · intro f _ hne
        have hnot : ¬ (edgeInterior γ s(u, v) ∩
            frontier (faceSet (planarDrawingSet H ν γ) f)).Nonempty :=
          fun hf ↦ hne (hunique f hf)
        rw [edgeFaceMultiplicity_def]
        simp only [hnot, ↓reduceIte]
      · intro h; exact (h (Finset.mem_univ f₀)).elim
    · obtain ⟨f₁, f₂, hne, _, hinc⟩ := hD.cycle_edge_faces he hbr
      have hterm : ∀ f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ,
          edgeFaceMultiplicity γ f s(u, v) = if f = f₁ ∨ f = f₂ then 1 else 0 := by
        intro f
        rw [edgeFaceMultiplicity_of_not_isBridge hD f he hbr, hinc f]
        split_ifs <;> rfl
      simp_rw [hterm]
      rw [Finset.sum_boole, Nat.cast_id]
      have hset : (Finset.univ.filter fun f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ ↦
          f = f₁ ∨ f = f₂) = {f₁, f₂} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
      rw [hset, Finset.card_pair hne]
  rw [Finset.sum_congr rfl fun e _ ↦ hedge e, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Any face `f` of a finite planar drawing `(H, ν, γ)` that is not the unique face of `H`
(i.e. some other face `f' ≠ f` exists) has at least `3` boundary sides. -/
theorem three_le_faceBoundarySides_of_exists_ne [Finite V] {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hD : H.IsPlanarDrawing ν γ)
    {f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ}
    (hne : ∃ f' : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ, f' ≠ f) :
    3 ≤ faceBoundarySides H ν γ f := by
  classical
  let D := planarDrawingSet H ν γ
  have hD_closed : IsClosed D := isCompact_planarDrawingSet.isClosed
  let Ef : Set (Sym2 V) :=
    {e ∈ H.edgeSet | (edgeInterior γ e ∩ frontier (faceSet D f)).Nonempty}
  let H' : SimpleGraph V := H.deleteEdges (H.edgeSet \ Ef)
  have hH'_le : H' ≤ H := deleteEdges_le _
  have hH'_edges : H'.edgeSet = Ef := by
    rw [edgeSet_deleteEdges]
    exact sdiff_sdiff_eq_self fun e he ↦ he.1
  let γ' : ∀ ⦃a b : V⦄, H'.Adj a b → _root_.Path (ν a) (ν b) := fun _ _ h' ↦ γ (hH'_le h')
  have hD' : H'.IsPlanarDrawing ν γ' := hD.mono hH'_le
  have hfr_sub : frontier (faceSet D f) ⊆ planarDrawingSet H' ν γ' := by
    intro z hz
    have hzD : z ∈ D := frontier_faceSet_subset hD_closed f hz
    rw [mem_planarDrawingSet_iff] at hzD ⊢
    rcases hzD with hv | ⟨a, b, hab, hz_ab⟩
    · exact Or.inl hv
    · by_cases hza : z = ν a
      · exact Or.inl ⟨a, hza.symm⟩
      · by_cases hzb : z = ν b
        · exact Or.inl ⟨b, hzb.symm⟩
        · have hzioo : z ∈ γ hab '' Ioo (0 : I) 1 := by
            rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc hab)]
            exact ⟨hz_ab, fun hm ↦ hm.elim hza hzb⟩
          have hH'_adj : H'.Adj a b := by
            change s(a, b) ∈ H'.edgeSet
            rw [hH'_edges]
            exact ⟨hab, z, (hD.edgeInterior_mk hab).symm ▸ hzioo, hz⟩
          exact Or.inr ⟨a, b, hH'_adj, hz_ab⟩
  have hH'_not_acyc : ¬ H'.IsAcyclic := by
    intro hacyc
    have hH'_euler := hD'.euler_formula
    have hH'_forest := hacyc.ncard_edgeSet_add_card_connectedComponent
    have hFH'_one : Nat.card (ConnectedComponents ↥(planarDrawingSet H' ν γ')ᶜ) = 1 := by omega
    have hFH'_sub : Subsingleton (ConnectedComponents ↥(planarDrawingSet H' ν γ')ᶜ) :=
      (Nat.card_eq_one_iff_unique.mp hFH'_one).1
    obtain ⟨f', hf'⟩ := hne
    obtain ⟨x, hx⟩ := nonempty_faceSet f
    obtain ⟨y, hy⟩ := nonempty_faceSet f'
    have hcompl_sub : Dᶜ ⊆ (planarDrawingSet H' ν γ')ᶜ :=
      compl_subset_compl.mpr (planarDrawingSet_mono hH'_le)
    have hxH' : x ∈ (planarDrawingSet H' ν γ')ᶜ := hcompl_sub (faceSet_subset_compl f hx)
    have hyH' : y ∈ (planarDrawingSet H' ν γ')ᶜ := hcompl_sub (faceSet_subset_compl f' hy)
    have hcomp_eq : connectedComponentIn (planarDrawingSet H' ν γ')ᶜ x =
        connectedComponentIn (planarDrawingSet H' ν γ')ᶜ y :=
      (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hxH' hyH').mp
        (Subsingleton.elim _ _)
    have hy_in_comp : y ∈ connectedComponentIn (planarDrawingSet H' ν γ')ᶜ x :=
      hcomp_eq ▸ mem_connectedComponentIn hyH'
    have hcomp_sub_f : connectedComponentIn (planarDrawingSet H' ν γ')ᶜ x ⊆ faceSet D f := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
        (isOpen_faceSet hD_closed f) ⟨x, mem_connectedComponentIn hxH', hx⟩ ?_
      intro z ⟨hzcl, hzcomp⟩
      rw [closure_eq_self_union_frontier] at hzcl
      rcases hzcl with hzf | hzfr
      · exact hzf
      · exact (connectedComponentIn_subset _ _ hzcomp (hfr_sub hzfr)).elim
    have hy_in_f : y ∈ faceSet D f := hcomp_sub_f hy_in_comp
    obtain ⟨xf, hxf, rfl, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f
    obtain ⟨xf', hxf', rfl, hf'eq⟩ := exists_faceSet_eq_connectedComponentIn f'
    rw [hfeq] at hy_in_f
    rw [hf'eq] at hy
    exact hf' (faceSet_injective (by
      rw [hfeq, hf'eq]
      exact (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy_in_f).symm))
  obtain ⟨v, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hH'_not_acyc
  have h3_le : 3 ≤ Ef.ncard := by
    have hcard_c : c.edges.toFinset.card = c.length := by
      rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
    have hsub : (c.edges.toFinset : Set (Sym2 V)) ⊆ Ef := by
      intro e he
      rw [Finset.mem_coe, List.mem_toFinset] at he
      rw [← hH'_edges]
      exact c.edges_subset_edgeSet he
    calc 3 ≤ c.length := hc.three_le_length
      _ = (c.edges.toFinset : Set (Sym2 V)).ncard := by rw [Set.ncard_coe_finset, hcard_c]
      _ ≤ Ef.ncard := Set.ncard_le_ncard hsub (Set.toFinite Ef)
  refine h3_le.trans ?_
  rw [faceBoundarySides_def]
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  let S : Finset H.edgeSet := Finset.univ.filter fun e : H.edgeSet ↦
    (edgeInterior γ e.1 ∩ frontier (faceSet D f)).Nonempty
  have hEf_eq : Ef.ncard = S.card := by
    rw [← Set.ncard_coe_finset]
    have hImg : (Subtype.val : H.edgeSet → Sym2 V) '' (S : Set H.edgeSet) = Ef := by
      ext e
      simp only [mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_ofPred_eq, S, Ef]
      exact ⟨fun ⟨⟨_, he⟩, hinc, rfl⟩ ↦ ⟨he, hinc⟩, fun ⟨he, hinc⟩ ↦ ⟨⟨e, he⟩, hinc, rfl⟩⟩
    rw [← hImg, Set.ncard_image_of_injective _ Subtype.val_injective]
  rw [hEf_eq, Finset.card_eq_sum_ones]
  refine (Finset.sum_le_sum fun e he ↦ ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
  have hinc : (edgeInterior γ e.1 ∩ frontier (faceSet D f)).Nonempty :=
    (Finset.mem_filter.mp he).2
  rw [edgeFaceMultiplicity_def]
  split_ifs <;> first | contradiction | omega

/-- Every bounded face `f` of a finite planar drawing `(H, ν, γ)` has at least `3` boundary
sides. -/
theorem three_le_faceBoundarySides_of_isBounded [Finite V] {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hD : H.IsPlanarDrawing ν γ)
    {f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ}
    (hbdd : Bornology.IsBounded (faceSet (planarDrawingSet H ν γ) f)) :
    3 ≤ faceBoundarySides H ν γ f := by
  refine three_le_faceBoundarySides_of_exists_ne hD ?_
  have hU_bdd : Bornology.IsBounded (planarDrawingSet H ν γ ∪ faceSet (planarDrawingSet H ν γ) f) :=
    isCompact_planarDrawingSet.isBounded.union hbdd
  obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall (0 : ℂ)
  let z : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
  have hz_out : z ∉ planarDrawingSet H ν γ ∪ faceSet (planarDrawingSet H ν γ) f := by
    intro hz
    have hmem := hR hz
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < max R 0 + 1)] at hmem
    linarith [le_max_left R 0]
  have hzD : z ∈ (planarDrawingSet H ν γ)ᶜ := fun h ↦ hz_out (Or.inl h)
  refine ⟨ConnectedComponents.mk ⟨z, hzD⟩, fun hEq ↦ hz_out (Or.inr ?_)⟩
  rw [← hEq, faceSet_mk hzD]
  exact mem_connectedComponentIn hzD

/-- Every face of a finite planar drawing containing at least one non-bridge edge has at least `3`
boundary sides. -/
theorem three_le_faceBoundarySides_of_not_isBridge [Finite V] {H : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, H.Adj u v → _root_.Path (ν u) (ν v)} (hD : H.IsPlanarDrawing ν γ)
    {u v : V} (h : H.Adj u v) (hcyc : ¬ H.IsBridge s(u, v))
    (f : ConnectedComponents ↥(planarDrawingSet H ν γ)ᶜ) :
    3 ≤ faceBoundarySides H ν γ f := by
  obtain ⟨f₁, f₂, hne, _, _⟩ := hD.cycle_edge_faces h hcyc
  refine three_le_faceBoundarySides_of_exists_ne hD ?_
  by_cases hf : f = f₁
  · exact ⟨f₂, fun hEq ↦ hne (hf.symm.trans hEq.symm)⟩
  · exact ⟨f₁, Ne.symm hf⟩

end FaceBoundarySides

end SimpleGraph
