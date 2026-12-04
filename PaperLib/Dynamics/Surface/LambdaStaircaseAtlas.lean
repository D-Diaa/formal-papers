module

public import PaperLib.Dynamics.Surface.InfiniteStaircase

import all PaperLib.Dynamics.Surface.InfiniteStaircase

/-!
# Regular Quotient Locus and Explicit Flat Charts of Hooper's `λ`-Staircase

This module develops the regular quotient locus `StaircaseRegPt → InfiniteStaircaseRegular` of the
infinite staircase, its open horizontal cylinders and horizontal/vertical seam loci, the step
dimensions `W_n = r_+(λ)^{2n} + r_+(λ)^{2n - 2}` and `H_n = r_+(λ)^{2n - 1}` for every `λ ≥ 2`,
and the four explicit flat translation chart families `lambdaChartInt`, `lambdaChartVert`,
`lambdaChartHorizL`, and `lambdaChartHorizR` covering `InfiniteStaircaseRegular`.

## Main definitions

* `PaperLib.Dynamics.isStaircaseVertexPt`, `PaperLib.Dynamics.StaircaseRegPt`,
  `PaperLib.Dynamics.staircaseRegMk`: non-vertex preimage points in `ℤ × [0, 2] × [0, 1]` and
  their topological quotient projection onto `InfiniteStaircaseRegular`.
* `PaperLib.Dynamics.staircaseHorizCyl`, `PaperLib.Dynamics.staircaseHSeam`,
  `PaperLib.Dynamics.staircaseVSeam`: open horizontal cylinders and horizontal/vertical seam loci
  in `InfiniteStaircaseRegular`.
* `PaperLib.Dynamics.lambdaStepWidth`, `PaperLib.Dynamics.lambdaStepHeight`,
  `PaperLib.Dynamics.lambdaStaircaseStepXInv`: flat circumference, height, and inverse horizontal
  step coordinate for `λ ≥ 2`.
* `PaperLib.Dynamics.lambdaChartInt`, `PaperLib.Dynamics.lambdaChartVert`,
  `PaperLib.Dynamics.lambdaChartHorizL`, `PaperLib.Dynamics.lambdaChartHorizR`: the four explicit
  flat translation chart families covering `InfiniteStaircaseRegular`.

## References

* W. P. Hooper, P. Hubert, and B. Weiss, *Dynamics on the infinite staircase*,
  *Discrete Contin. Dyn. Syst.* **33** (2013), no. 9, 4341–4355,
  DOI `10.3934/dcds.2013.33.4341`.
* W. P. Hooper, *The invariant measures of some infinite interval exchange maps*,
  *Geom. Topol.* **19** (2015), 1895–2038, DOI `10.2140/gt.2015.19.1895`.
-/

public section
noncomputable section

open Complex Filter Function Set Topology
open scoped Topology

namespace PaperLib.Dynamics
open _root_.Dynamics

/-! ### 1. Regular Quotient Locus, Seams, and Step Dimensions -/

/-- Underlying raw step-coordinate space `ℤ × [0, 2] × [0, 1]` before staircase identifications. -/
abbrev StaircaseRawPt : Type := ℤ × Set.Icc (0 : ℝ) 2 × Set.Icc (0 : ℝ) 1

private abbrev Spt := StaircaseRawPt

/-- Vertex predicate on `StaircaseRawPt`: `x ∈ {0, 1, 2}` and `y ∈ {0, 1}`. -/
@[expose] def isStaircaseVertexPt (p : StaircaseRawPt) : Prop :=
  (p.2.1.1 = 0 ∨ p.2.1.1 = 1 ∨ p.2.1.1 = 2) ∧ (p.2.2.1 = 0 ∨ p.2.2.1 = 1)

/-- Characterization of `isStaircaseVertexPt` in terms of step coordinates. -/
theorem isStaircaseVertexPt_iff (p : StaircaseRawPt) :
    isStaircaseVertexPt p ↔
      (p.2.1.1 = 0 ∨ p.2.1.1 = 1 ∨ p.2.1.1 = 2) ∧ (p.2.2.1 = 0 ∨ p.2.2.1 = 1) := Iff.rfl

private def symmRel (p q : Spt) : Prop :=
  generalizedStaircaseRel p q ∨ generalizedStaircaseRel q p

private lemma spt_ext {p q : Spt} (h1 : p.1 = q.1) (hx : p.2.1.1 = q.2.1.1)
    (hy : p.2.2.1 = q.2.2.1) : p = q :=
  Prod.ext h1 (Prod.ext (Subtype.ext hx) (Subtype.ext hy))

private lemma rel_preserves_vert {p q : Spt} (h : generalizedStaircaseRel p q) :
    isStaircaseVertexPt p ↔ isStaircaseVertexPt q := by
  have hp0 := p.2.1.2.1; have hp2 := p.2.1.2.2
  rcases generalizedStaircaseRel_iff.mp h with
    ⟨-, hpx, hqx, hpy⟩ | ⟨hpy, hqy, hp1, -, hqx⟩ | ⟨hpy, hqy, hp1, -, hqx⟩
  · simp only [isStaircaseVertexPt, hpx, hqx, hpy]; tauto
  all_goals simp only [isStaircaseVertexPt, hpy, hqy, hqx]
  all_goals refine ⟨fun ⟨hx, _⟩ ↦ ⟨?_, by simp⟩, fun ⟨hx, _⟩ ↦ ⟨?_, by simp⟩⟩ <;>
    rcases hx with h0 | h1 | h2 <;> first | linarith | exact Or.inl (by linarith) |
      exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (by linarith))

private lemma eqvGen_preserves_vert {p q : Spt}
    (h : Relation.EqvGen generalizedStaircaseRel p q) :
    isStaircaseVertexPt p ↔ isStaircaseVertexPt q := by
  induction h with
  | refl _ => exact Iff.rfl
  | rel _ _ hr => exact rel_preserves_vert hr
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ iha ihb => exact iha.trans ihb

private lemma symmRel_unique {u v w : Spt} (hu : ¬ isStaircaseVertexPt u)
    (hv : symmRel u v) (hw : symmRel u w) : v = w := by
  have hne : u.2.2.1 = 0 ∨ u.2.2.1 = 1 → u.2.1.1 ≠ 0 ∧ u.2.1.1 ≠ 1 ∧ u.2.1.1 ≠ 2 := fun hy ↦
    ⟨fun h ↦ hu ⟨.inl h, hy⟩, fun h ↦ hu ⟨.inr (.inl h), hy⟩, fun h ↦ hu ⟨.inr (.inr h), hy⟩⟩
  have hdisj {a b : Spt} (ha : generalizedStaircaseRel u a) (hb : generalizedStaircaseRel b u) :
      False := by
    rcases generalizedStaircaseRel_iff.mp ha with ⟨-, h0, -, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    rcases generalizedStaircaseRel_iff.mp hb with ⟨-, -, h2, -⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩
    · linarith
    · exact (hne (.inl h3)).1 h0
    · exact (hne (.inl h3)).1 h0
    · exact (hne (.inr h1)).2.2 h2
    · linarith
    · linarith
    · exact (hne (.inr h1)).2.2 h2
    · linarith
    · linarith
  rcases hv with hv | hv <;> rcases hw with hw | hw
  · rcases generalizedStaircaseRel_iff.mp hv with
      ⟨h1, hx0, hx2, hy⟩ | ⟨hy1, hy0, hx1, hv1, hvx⟩ | ⟨hy1, hy0, hx1, hv1, hvx⟩ <;>
    rcases generalizedStaircaseRel_iff.mp hw with
      ⟨h1', hx0', hx2', hy'⟩ | ⟨hy1', hy0', hx1', hw1, hwx⟩ | ⟨hy1', hy0', hx1', hw1, hwx⟩
    all_goals first
      | exact spt_ext (by omega) (by linarith)
          (by linarith [congrArg Subtype.val hy, congrArg Subtype.val hy'])
      | exact spt_ext (by omega) (by linarith) (by linarith)
      | exact ((hne (.inr hy1)).1 hx0').elim
      | exact ((hne (.inr hy1')).1 hx0).elim
      | exact ((hne (.inr hy1)).2.1 (by linarith)).elim
  · exact (hdisj hv hw).elim
  · exact (hdisj hw hv).elim
  · have hv0 := v.2.1.2.1; have hv2 := v.2.1.2.2; have hw0 := w.2.1.2.1; have hw2 := w.2.1.2.2
    rcases generalizedStaircaseRel_iff.mp hv with
      ⟨h1, hx0, hx2, hy⟩ | ⟨hy1, hy0, hx1, hv1, hvx⟩ | ⟨hy1, hy0, hx1, hv1, hvx⟩ <;>
    rcases generalizedStaircaseRel_iff.mp hw with
      ⟨h1', hx0', hx2', hy'⟩ | ⟨hy1', hy0', hx1', hw1, hwx⟩ | ⟨hy1', hy0', hx1', hw1, hwx⟩
    all_goals first
      | exact spt_ext (by omega) (by linarith)
          (by linarith [congrArg Subtype.val hy, congrArg Subtype.val hy'])
      | exact spt_ext (by omega) (by linarith) (by linarith)
      | exact ((hne (.inl hy0)).2.2 hx2').elim
      | exact ((hne (.inl hy0')).2.2 hx2).elim
      | exact ((hne (.inl hy0)).2.1 (by linarith)).elim

private lemma eqvGen_nonVert {p q : Spt}
    (h : Relation.EqvGen generalizedStaircaseRel p q) (hp : ¬ isStaircaseVertexPt p) :
    q = p ∨ symmRel p q := by
  induction h with
  | refl _ => exact .inl rfl
  | rel _ _ hr => exact .inr (.inl hr)
  | symm a b hr ih =>
    have ha : ¬ isStaircaseVertexPt a := mt (eqvGen_preserves_vert hr).mp hp
    rcases ih ha with rfl | h1
    · exact .inl rfl
    · exact .inr h1.symm
  | trans a b c hab hbc iha ihb =>
    rcases iha hp with rfl | h1
    · exact ihb hp
    · have hnb : ¬ isStaircaseVertexPt b :=
        mt (h1.elim (rel_preserves_vert · |>.mpr) (rel_preserves_vert · |>.mp)) hp
      rcases ihb hnb with rfl | h2
      · exact .inr h1
      · exact .inl (symmRel_unique hnb h2 h1.symm)

private lemma mk_rel {p q : Spt}
    (h : (p.1 = q.1 ∧ p.2.1.1 = 0 ∧ q.2.1.1 = 2 ∧ p.2.2 = q.2.2) ∨
      (p.2.2.1 = 1 ∧ q.2.2.1 = 0 ∧ p.2.1.1 ≤ 1 ∧ q.1 = p.1 + 1 ∧ q.2.1.1 = p.2.1.1 + 1) ∨
      (p.2.2.1 = 1 ∧ q.2.2.1 = 0 ∧ 1 ≤ p.2.1.1 ∧ q.1 = p.1 - 1 ∧ q.2.1.1 = p.2.1.1 - 1)) :
    infiniteStaircaseMk p = infiniteStaircaseMk q :=
  infiniteStaircaseMk_eq_of_rel (generalizedStaircaseRel_iff.mpr h)

private lemma not_mem_infiniteVertices_iff (p : Spt) :
    infiniteStaircaseMk p ∉ infiniteStaircaseInfiniteVertices ↔ ¬ isStaircaseVertexPt p := by
  constructor
  · intro hnot hv
    apply hnot
    have hfour := infiniteStaircaseInfiniteVertices_eq_four_orbits.1
    rw [hfour]
    have hshift0 : ∀ n : ℤ, infiniteStaircaseMk (n, ⟨0, by norm_num, by norm_num⟩,
        ⟨0, by norm_num, by norm_num⟩) = infiniteStaircaseMk (n + 2, ⟨0, by norm_num, by norm_num⟩,
        ⟨0, by norm_num, by norm_num⟩) := fun n ↦ by
      have h1 := mk_rel (p := (n + 1, ⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩))
        (q := (n, ⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩))
        (Or.inr (Or.inr ⟨rfl, rfl, by norm_num, by omega, by norm_num⟩))
      have h2 := mk_rel (p := (n + 1, ⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩))
        (q := (n + 2, ⟨2, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩))
        (Or.inr (Or.inl ⟨rfl, rfl, by norm_num, by omega, by norm_num⟩))
      have h3 := mk_rel (p := (n + 2, ⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩))
        (q := (n + 2, ⟨2, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩))
        (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      exact h1.symm.trans (h2.trans h3.symm)
    have hshift1 : ∀ n : ℤ, infiniteStaircaseMk (n, ⟨1, by norm_num, by norm_num⟩,
        ⟨0, by norm_num, by norm_num⟩) = infiniteStaircaseMk (n + 2, ⟨1, by norm_num, by norm_num⟩,
        ⟨0, by norm_num, by norm_num⟩) := fun n ↦ by
      have h1 := mk_rel (p := (n + 1, ⟨2, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩))
        (q := (n, ⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩))
        (Or.inr (Or.inr ⟨rfl, rfl, by norm_num, by omega, by norm_num⟩))
      have h2 := mk_rel (p := (n + 1, ⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩))
        (q := (n + 1, ⟨2, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩))
        (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      have h3 := mk_rel (p := (n + 1, ⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩))
        (q := (n + 2, ⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩))
        (Or.inr (Or.inl ⟨rfl, rfl, by norm_num, by omega, by norm_num⟩))
      exact h1.symm.trans (h2.symm.trans h3)
    have hmod (f : ℤ → InfiniteStaircaseQuotient) (hf : ∀ n, f n = f (n + 2)) (n : ℤ) :
        f n = f 0 ∨ f n = f 1 := by
      have hstep : ∀ k : ℤ, f (n % 2) = f (n % 2 + 2 * k) := fun k ↦ by
        induction k using Int.induction_on with
        | zero => simp
        | succ m ih =>
          rw [show n % 2 + 2 * ((m : ℤ) + 1) = (n % 2 + 2 * m) + 2 by ring]; exact ih.trans (hf _)
        | pred m ih =>
          have h := hf (n % 2 + 2 * (-(m : ℤ) - 1))
          rw [show n % 2 + 2 * (-(m : ℤ) - 1) + 2 = n % 2 + 2 * (-(m : ℤ)) by ring] at h
          exact ih.trans h.symm
      have hdiv : n % 2 + 2 * (n / 2) = n := by omega
      rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1
      · left; rw [← hdiv, ← hstep (n / 2), h0]
      · right; rw [← hdiv, ← hstep (n / 2), h1]
    rcases p with ⟨n, ⟨x, hx⟩, ⟨y, hy⟩⟩
    rcases hv with ⟨rfl | rfl | rfl, rfl | rfl⟩
    · rcases hmod (fun k ↦ infiniteStaircaseMk (k, ⟨0, by norm_num, by norm_num⟩,
        ⟨0, by norm_num, by norm_num⟩)) hshift0 n with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rw [mk_rel (p := (n, ⟨0, hx⟩, ⟨1, hy⟩))
        (q := (n + 1, ⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩))
        (Or.inr (Or.inl ⟨rfl, rfl, by norm_num, rfl, by norm_num⟩))]
      rcases hmod (fun k ↦ infiniteStaircaseMk (k, ⟨1, by norm_num, by norm_num⟩,
        ⟨0, by norm_num, by norm_num⟩)) hshift1 (n + 1) with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases hmod (fun k ↦ infiniteStaircaseMk (k, ⟨1, by norm_num, by norm_num⟩,
        ⟨0, by norm_num, by norm_num⟩)) hshift1 n with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rw [mk_rel (p := (n, ⟨1, hx⟩, ⟨1, hy⟩))
        (q := (n - 1, ⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩))
        (Or.inr (Or.inr ⟨rfl, rfl, by norm_num, rfl, by norm_num⟩))]
      rcases hmod (fun k ↦ infiniteStaircaseMk (k, ⟨0, by norm_num, by norm_num⟩,
        ⟨0, by norm_num, by norm_num⟩)) hshift0 (n - 1) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rw [← mk_rel (p := (n, ⟨0, by norm_num, by norm_num⟩, ⟨0, hy⟩))
        (q := (n, ⟨2, hx⟩, ⟨0, hy⟩)) (Or.inl ⟨rfl, rfl, rfl, rfl⟩)]
      rcases hmod (fun k ↦ infiniteStaircaseMk (k, ⟨0, by norm_num, by norm_num⟩,
        ⟨0, by norm_num, by norm_num⟩)) hshift0 n with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rw [mk_rel (p := (n, ⟨2, hx⟩, ⟨1, hy⟩))
        (q := (n - 1, ⟨1, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩))
        (Or.inr (Or.inr ⟨rfl, rfl, by norm_num, rfl, by norm_num⟩))]
      rcases hmod (fun k ↦ infiniteStaircaseMk (k, ⟨1, by norm_num, by norm_num⟩,
        ⟨0, by norm_num, by norm_num⟩)) hshift1 (n - 1) with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · intro hnv hmem
    have hfin : (infiniteStaircaseMk ⁻¹' {infiniteStaircaseMk p}).Finite := by
      let _ : Nonempty Spt := ⟨p⟩
      refine Set.Finite.subset ((Set.finite_singleton p).union
        (Set.finite_singleton (Classical.epsilon fun q ↦ symmRel p q))) ?_
      intro q hq
      rcases eqvGen_nonVert (infiniteStaircaseMk_eq_iff.mp hq.symm) hnv with rfl | hsr
      · exact Or.inl rfl
      · exact Or.inr (symmRel_unique hnv hsr
          (Classical.epsilon_spec (p := fun u ↦ symmRel p u) ⟨q, hsr⟩))
    exact hfin.not_infinite
      (Set.infinite_coe_iff.mp ((mem_infiniteStaircaseInfiniteVertices_iff _).mp hmem))

/-- Non-vertex preimage points in `StaircaseRawPt`. -/
abbrev StaircaseRegPt : Type := {p : StaircaseRawPt // ¬ isStaircaseVertexPt p}

/-- Canonical quotient projection from non-vertex points onto `InfiniteStaircaseRegular`. -/
def staircaseRegMk (p : StaircaseRegPt) : InfiniteStaircaseRegular :=
  ⟨infiniteStaircaseMk p.1, ⟨trivial, (not_mem_infiniteVertices_iff p.1).mpr p.2⟩⟩

@[simp]
theorem staircaseRegMk_val (p : StaircaseRegPt) :
    (staircaseRegMk p).1 = infiniteStaircaseMk p.1 := by rfl

theorem staircaseRegMk_surjective : Function.Surjective staircaseRegMk := by
  rintro ⟨q, -, hq⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  exact ⟨⟨p, (not_mem_infiniteVertices_iff p).mp hq⟩, rfl⟩

theorem staircaseRegMk_eq_iff {p q : StaircaseRegPt} :
    staircaseRegMk p = staircaseRegMk q ↔
      p.1 = q.1 ∨ generalizedStaircaseRel p.1 q.1 ∨ generalizedStaircaseRel q.1 p.1 := by
  constructor
  · intro h
    rcases eqvGen_nonVert (infiniteStaircaseMk_eq_iff.mp (congrArg Subtype.val h)) p.2 with h1 | h2
    · exact Or.inl h1.symm
    · exact Or.inr h2
  · rintro (h | h | h)
    · exact congrArg staircaseRegMk (Subtype.ext h)
    · exact Subtype.ext (infiniteStaircaseMk_eq_of_rel h)
    · exact Subtype.ext (infiniteStaircaseMk_eq_of_rel h).symm

private lemma isOpen_regPt : IsOpen {p : Spt | ¬ isStaircaseVertexPt p} := by
  have hcl : IsClosed {p : Spt | isStaircaseVertexPt p} := by
    have hEq : {p : Spt | isStaircaseVertexPt p} =
        ((fun p : Spt ↦ p.2.1.1) ⁻¹' ({0, 1, 2} : Set ℝ)) ∩
          ((fun p : Spt ↦ p.2.2.1) ⁻¹' ({0, 1} : Set ℝ)) := by
      ext p; simp [isStaircaseVertexPt]
    rw [hEq]
    refine IsClosed.inter ?_ ?_
    · exact ((isClosed_singleton.union (isClosed_singleton.union isClosed_singleton)).preimage
        (by fun_prop))
    · exact ((isClosed_singleton.union isClosed_singleton).preimage (by fun_prop))
  simpa [Set.compl_def] using hcl.isOpen_compl

/-- The restricted projection `staircaseRegMk : StaircaseRegPt → InfiniteStaircaseRegular` is a
topological quotient map. -/
theorem isQuotientMap_staircaseRegMk : Topology.IsQuotientMap staircaseRegMk := by
  have hq : Topology.IsQuotientMap (infiniteStaircaseMk : Spt → InfiniteStaircaseQuotient) :=
    isQuotientMap_quotient_mk'
  have hpre : infiniteStaircaseMk ⁻¹' (Set.univ \ infiniteStaircaseInfiniteVertices) =
      {p : Spt | ¬ isStaircaseVertexPt p} := by
    ext p; simp [not_mem_infiniteVertices_iff]
  have hopen : IsOpen (Set.univ \ infiniteStaircaseInfiniteVertices :
      Set InfiniteStaircaseQuotient) := by
    rw [← hq.isOpen_preimage, hpre]; exact isOpen_regPt
  have hres := hq.restrictPreimage_isOpen hopen
  have heq : staircaseRegMk =
      (Set.univ \ infiniteStaircaseInfiniteVertices).restrictPreimage infiniteStaircaseMk ∘
        (Homeomorph.setCongr hpre.symm) := by
    ext p; rfl
  rw [heq]
  exact hres.comp (Homeomorph.setCongr hpre.symm).isQuotientMap

/-- Open horizontal cylinder `C_n = {π(n, x, y) | y ∈ (0, 1)}` of step `n` in
`InfiniteStaircaseRegular`. -/
@[expose] def staircaseHorizCyl (n : ℤ) : Set InfiniteStaircaseRegular :=
  {q | ∃ (x : Set.Icc (0 : ℝ) 2) (y : Set.Icc (0 : ℝ) 1),
    y.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ q.1 = infiniteStaircaseMk (n, x, y)}

/-- Horizontal seam locus `Σ_H = {π(n, x, y) | y ∈ {0, 1}}` in `InfiniteStaircaseRegular`. -/
@[expose] def staircaseHSeam : Set InfiniteStaircaseRegular :=
  {q | ∃ p : StaircaseRegPt, staircaseRegMk p = q ∧ (p.1.2.2.1 = 0 ∨ p.1.2.2.1 = 1)}

/-- Vertical seam locus `Σ_V = {π(n, x, y) | x ∈ {0, 1, 2}}` in `InfiniteStaircaseRegular`. -/
@[expose] def staircaseVSeam : Set InfiniteStaircaseRegular :=
  {q | ∃ p : StaircaseRegPt, staircaseRegMk p = q ∧
    (p.1.2.1.1 = 0 ∨ p.1.2.1.1 = 1 ∨ p.1.2.1.1 = 2)}

theorem staircaseHorizCyl_disjoint {m n : ℤ} (hmn : m ≠ n) :
    Disjoint (staircaseHorizCyl m) (staircaseHorizCyl n) := by
  rw [Set.disjoint_left]
  rintro q ⟨x₁, y₁, hy₁, hq₁⟩ ⟨x₂, y₂, hy₂, hq₂⟩
  have hnv : ¬ isStaircaseVertexPt (m, x₁, y₁) := fun ⟨_, hy⟩ ↦ by
    rcases hy with h | h <;> linarith [hy₁.1, hy₁.2]
  rcases eqvGen_nonVert (infiniteStaircaseMk_eq_iff.mp (hq₁.symm.trans hq₂)) hnv with h | h | h
  · exact hmn (congrArg Prod.fst h).symm
  · rcases generalizedStaircaseRel_iff.mp h with ⟨h1, -, -, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hmn h1
    · linarith [hy₁.2]
    · linarith [hy₁.2]
  · rcases generalizedStaircaseRel_iff.mp h with ⟨h1, -, -, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
    · exact hmn h1.symm
    · linarith [hy₁.1]
    · linarith [hy₁.1]

theorem staircaseHSeam_compl_eq_iUnion_horizCyl :
    staircaseHSeamᶜ = ⋃ n : ℤ, staircaseHorizCyl n := by
  ext q; constructor
  · intro hq
    obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
    have hy0 : p.1.2.2.1 ≠ 0 := fun h ↦ hq ⟨p, rfl, Or.inl h⟩
    have hy1 : p.1.2.2.1 ≠ 1 := fun h ↦ hq ⟨p, rfl, Or.inr h⟩
    refine Set.mem_iUnion.mpr ⟨p.1.1, p.1.2.1, p.1.2.2,
      ⟨lt_of_le_of_ne p.1.2.2.2.1 hy0.symm, lt_of_le_of_ne p.1.2.2.2.2 hy1⟩, rfl⟩
  · intro hq hmem
    obtain ⟨n, x, y, hy, hqn⟩ := Set.mem_iUnion.mp hq
    obtain ⟨p, rfl, hp⟩ := hmem
    have hnv : ¬ isStaircaseVertexPt (n, x, y) := fun ⟨_, h⟩ ↦ by
      rcases h with h | h <;> linarith [hy.1, hy.2]
    rcases eqvGen_nonVert (infiniteStaircaseMk_eq_iff.mp hqn.symm) hnv with h | h | h
    · have hyEq : p.1.2.2.1 = y.1 := congrArg (fun u : Spt ↦ u.2.2.1) h
      rcases hp with hp | hp <;> linarith [hy.1, hy.2, hyEq]
    · rcases generalizedStaircaseRel_iff.mp h with ⟨-, -, -, hy'⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · have hyEq : y.1 = p.1.2.2.1 := congrArg Subtype.val hy'
        rcases hp with hp | hp <;> linarith [hy.1, hy.2, hyEq]
      · linarith [hy.2]
      · linarith [hy.2]
    · rcases generalizedStaircaseRel_iff.mp h with ⟨-, -, -, hy'⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
      · have hyEq : p.1.2.2.1 = y.1 := congrArg Subtype.val hy'
        rcases hp with hp | hp <;> linarith [hy.1, hy.2, hyEq]
      · linarith [hy.1]
      · linarith [hy.1]

theorem disjoint_staircaseHSeam_staircaseVSeam :
    Disjoint staircaseHSeam staircaseVSeam := by
  rw [Set.disjoint_left]
  rintro q ⟨p, rfl, hp⟩ ⟨p', hpp', hp'⟩
  rcases staircaseRegMk_eq_iff.mp hpp' with h | h | h
  · rw [← h] at hp; exact p'.2 ⟨hp', hp⟩
  · rcases generalizedStaircaseRel_iff.mp h with ⟨-, h0, h2, -⟩ | ⟨hy1, -⟩ | ⟨hy1, -⟩
    · exact p.2 ⟨Or.inr (Or.inr h2), hp⟩
    · exact p'.2 ⟨hp', Or.inr hy1⟩
    · exact p'.2 ⟨hp', Or.inr hy1⟩
  · rcases generalizedStaircaseRel_iff.mp h with ⟨-, h0, h2, -⟩ | ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩
    · exact p.2 ⟨Or.inl h0, hp⟩
    · exact p'.2 ⟨hp', Or.inl hy0⟩
    · exact p'.2 ⟨hp', Or.inl hy0⟩

/-- Flat circumference `W_n = r_+(λ)^{2n} + r_+(λ)^{2n - 2}` of horizontal cylinder `n`. -/
@[expose] def lambdaStepWidth (lam : ℝ) (n : ℤ) : ℝ :=
  lambdaStaircaseRoot lam ^ (2 * n) + lambdaStaircaseRoot lam ^ (2 * n - 2)

/-- Flat vertical height `H_n = r_+(λ)^{2n - 1}` of horizontal cylinder `n`. -/
@[expose] def lambdaStepHeight (lam : ℝ) (n : ℤ) : ℝ :=
  lambdaStaircaseRoot lam ^ (2 * n - 1)

theorem lambdaStepWidth_eq (lam : ℝ) (n : ℤ) :
    lambdaStepWidth lam n =
      lambdaStaircaseRoot lam ^ (2 * n) + lambdaStaircaseRoot lam ^ (2 * n - 2) := rfl

theorem lambdaStepHeight_eq (lam : ℝ) (n : ℤ) :
    lambdaStepHeight lam n = lambdaStaircaseRoot lam ^ (2 * n - 1) := rfl

theorem lambdaStaircaseStepX_eq (lam : ℝ) (n : ℤ) (x : ℝ) :
    lambdaStaircaseStepX lam n x =
      if x ≤ 1 then lambdaStaircaseRoot lam ^ (2 * n) * x
      else lambdaStaircaseRoot lam ^ (2 * n) + lambdaStaircaseRoot lam ^ (2 * n - 2) * (x - 1) := by
  rfl

theorem scalarGL2_val_eq (c : ℝ) (hc : c ≠ 0) :
    (scalarGL2 c hc).val = Matrix.of ![![c, 0], ![0, c]] := by
  ext i j
  rw [coe_scalarGL2]
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]

theorem hooperStaircaseRotGL_eq (lam : ℝ) (hlam : 2 ≤ lam) :
    hooperStaircaseRotGL lam hlam =
      scalarGL2 (lambdaStaircaseRoot lam)
        (zero_lt_one.trans_le (one_le_lambdaStaircaseRoot hlam)).ne' *
        Matrix.SpecialLinearGroup.mapGL ℝ
          (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) staircaseRotJ) := by
  rfl

theorem lambdaStaircaseRoot_pos {lam : ℝ} (hlam : 2 ≤ lam) : 0 < lambdaStaircaseRoot lam :=
  zero_lt_one.trans_le (one_le_lambdaStaircaseRoot hlam)

theorem lambdaStaircaseRoot_sq_of_le {lam : ℝ} (hlam : 2 ≤ lam) :
    lambdaStaircaseRoot lam ^ 2 = lam * lambdaStaircaseRoot lam - 1 := by
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · rw [lambdaStaircaseRoot_two]; norm_num
  · exact lambdaStaircaseRoot_sq hlt

theorem lambdaStaircaseRoot_add_inv {lam : ℝ} (hlam : 2 ≤ lam) :
    lambdaStaircaseRoot lam + (lambdaStaircaseRoot lam)⁻¹ = lam := by
  have hr : lambdaStaircaseRoot lam ≠ 0 := (lambdaStaircaseRoot_pos hlam).ne'
  have hsq := lambdaStaircaseRoot_sq_of_le hlam
  field_simp [hr]; linarith

theorem lambdaStepHeight_pos {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) : 0 < lambdaStepHeight lam n :=
  zpow_pos (lambdaStaircaseRoot_pos hlam) _

theorem lambdaStepWidth_pos {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) : 0 < lambdaStepWidth lam n :=
  add_pos (zpow_pos (lambdaStaircaseRoot_pos hlam) _) (zpow_pos (lambdaStaircaseRoot_pos hlam) _)

theorem lambdaStepWidth_eq_mul_height {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) :
    lambdaStepWidth lam n = lam * lambdaStepHeight lam n := by
  have hr : lambdaStaircaseRoot lam ≠ 0 := (lambdaStaircaseRoot_pos hlam).ne'
  have hsum := lambdaStaircaseRoot_add_inv hlam
  dsimp only [lambdaStepWidth, lambdaStepHeight]
  set r := lambdaStaircaseRoot lam
  have h1 : r * r ^ (2 * n - 1) = r ^ (2 * n) := by
    rw [← zpow_one_add₀ hr]; congr 1; omega
  have h2 : r⁻¹ * r ^ (2 * n - 1) = r ^ (2 * n - 2) := by
    rw [← zpow_neg_one, ← zpow_add₀ hr]; congr 1; omega
  rw [← hsum, add_mul, h1, h2]

/-- Inverse of `lambdaStaircaseStepX lam n` mapping `[0, W_n]` back onto `[0, 2]`. -/
@[expose] def lambdaStaircaseStepXInv (lam : ℝ) (n : ℤ) (X : ℝ) : ℝ :=
  let r := lambdaStaircaseRoot lam
  if X ≤ r ^ (2 * n) then X / r ^ (2 * n) else 1 + (X - r ^ (2 * n)) / r ^ (2 * n - 2)

theorem lambdaStaircaseStepXInv_eq (lam : ℝ) (n : ℤ) (X : ℝ) :
    lambdaStaircaseStepXInv lam n X =
      if X ≤ lambdaStaircaseRoot lam ^ (2 * n) then X / lambdaStaircaseRoot lam ^ (2 * n)
      else 1 + (X - lambdaStaircaseRoot lam ^ (2 * n)) / lambdaStaircaseRoot lam ^ (2 * n - 2) :=
  rfl

theorem continuous_lambdaStaircaseStepX (lam : ℝ) (n : ℤ) :
    Continuous (lambdaStaircaseStepX lam n) := by
  have hfun : lambdaStaircaseStepX lam n = fun x ↦
      if x ≤ 1 then lambdaStaircaseRoot lam ^ (2 * n) * x
      else lambdaStaircaseRoot lam ^ (2 * n) + lambdaStaircaseRoot lam ^ (2 * n - 2) * (x - 1) :=
    funext (lambdaStaircaseStepX_eq lam n)
  rw [hfun]
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    (fun x hx ↦ by simp [hx])

theorem continuous_lambdaStaircaseStepXInv {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) :
    Continuous (lambdaStaircaseStepXInv lam n) := by
  have hr : lambdaStaircaseRoot lam ^ (2 * n) ≠ 0 := (zpow_pos (lambdaStaircaseRoot_pos hlam) _).ne'
  unfold lambdaStaircaseStepXInv
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    (fun X hX ↦ by simp [hX, div_self hr])

theorem lambdaStaircaseStepXInv_left_inv {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) (x : ℝ) :
    lambdaStaircaseStepXInv lam n (lambdaStaircaseStepX lam n x) = x := by
  have h1 : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
  have h2 : 0 < lambdaStaircaseRoot lam ^ (2 * n - 2) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
  rw [lambdaStaircaseStepX_eq, lambdaStaircaseStepXInv_eq]
  split_ifs with hx hle hle'
  · exact mul_div_cancel_left₀ x h1.ne'
  · exfalso; exact hle (mul_le_of_le_one_right h1.le hx)
  · exfalso; linarith [mul_pos h2 (sub_pos.mpr (lt_of_not_ge hx))]
  · rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h2.ne']; ring

theorem lambdaStaircaseStepX_right_inv {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) (X : ℝ) :
    lambdaStaircaseStepX lam n (lambdaStaircaseStepXInv lam n X) = X := by
  have h1 : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
  have h2 : 0 < lambdaStaircaseRoot lam ^ (2 * n - 2) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
  rw [lambdaStaircaseStepXInv_eq, lambdaStaircaseStepX_eq]
  split_ifs with hX hle hle'
  · exact mul_div_cancel₀ X h1.ne'
  · exfalso; exact hle ((div_le_one h1).mpr hX)
  · exfalso; linarith [div_pos (sub_pos.mpr (lt_of_not_ge hX)) h2]
  · rw [add_sub_cancel_left, mul_div_cancel₀ _ h2.ne']; ring

theorem lambdaStaircaseStepX_mem_Ioo {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    lambdaStaircaseStepX lam n x ∈ Set.Ioo 0 (lambdaStepWidth lam n) := by
  have h1 : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
  have h2 : 0 < lambdaStaircaseRoot lam ^ (2 * n - 2) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
  rw [lambdaStaircaseStepX_eq, lambdaStepWidth_eq]
  split_ifs with hle
  · exact ⟨mul_pos h1 hx.1, by nlinarith⟩
  · have hgt : 1 < x := lt_of_not_ge hle; exact ⟨by nlinarith, by nlinarith [hx.2]⟩

theorem lambdaStaircaseStepXInv_mem_Ioo {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {X : ℝ}
    (hX : X ∈ Set.Ioo 0 (lambdaStepWidth lam n)) :
    lambdaStaircaseStepXInv lam n X ∈ Set.Ioo (0 : ℝ) 2 := by
  have h1 : 0 < lambdaStaircaseRoot lam ^ (2 * n) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
  have h2 : 0 < lambdaStaircaseRoot lam ^ (2 * n - 2) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
  dsimp only [lambdaStaircaseStepXInv, lambdaStepWidth] at hX ⊢
  split_ifs with hle
  · exact ⟨div_pos hX.1 h1, by linarith [(div_le_one h1).mpr hle]⟩
  · have hgt : lambdaStaircaseRoot lam ^ (2 * n) < X := lt_of_not_ge hle
    exact ⟨by linarith [div_pos (sub_pos.mpr hgt) h2],
      by linarith [(div_lt_one h2).mpr (by linarith [hX.2] : X - lambdaStaircaseRoot lam ^ (2 * n) <
        lambdaStaircaseRoot lam ^ (2 * n - 2))]⟩

/-! ### 2. Explicit Flat Translation Chart Families -/

private def stepFlatCoord (lam : ℝ) (n : ℤ) (x y : ℝ) : ℂ :=
  (lambdaStaircaseStepX lam n x : ℂ) + ((lambdaStepHeight lam n * y : ℝ) : ℂ) * Complex.I

private def openRectC (a b c d : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Ioo a b ∧ z.im ∈ Set.Ioo c d}

private lemma isOpen_openRectC (a b c d : ℝ) : IsOpen (openRectC a b c d) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

private lemma regPt_cont_fst : Continuous (fun p : StaircaseRegPt ↦ p.1.1) :=
  continuous_fst.comp continuous_subtype_val

private lemma regPt_cont_x : Continuous (fun p : StaircaseRegPt ↦ p.1.2.1.1) :=
  continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

private lemma regPt_cont_y : Continuous (fun p : StaircaseRegPt ↦ p.1.2.2.1) :=
  continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

private def clampIcc (a b : ℝ) (hab : a ≤ b) (x : ℝ) : Set.Icc a b :=
  ⟨max a (min b x), le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma continuous_clampIcc {α : Type*} [TopologicalSpace α] {a b : ℝ} (hab : a ≤ b)
    {f : α → ℝ} (hf : Continuous f) : Continuous (fun x ↦ clampIcc a b hab (f x)) :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min hf)) _

private lemma clampIcc_val_eq {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Set.Icc a b) :
    (clampIcc a b hab x).1 = x := by
  dsimp only [clampIcc]; rw [min_eq_right hx.2, max_eq_right hx.1]

/-- Unified quotient chart builder on `InfiniteStaircaseRegular`. -/
private def mkStaircaseQuotChart (P : StaircaseRegPt → Prop) (V : Set ℂ)
    (hPsat : ∀ p q : StaircaseRegPt, staircaseRegMk p = staircaseRegMk q → P p → P q)
    (hPopen : IsOpen {p : StaircaseRegPt | P p}) (hVopen : IsOpen V)
    (coord : StaircaseRegPt → ℂ)
    (hcoord_inv : ∀ p q : StaircaseRegPt, P p → staircaseRegMk p = staircaseRegMk q →
      coord p = coord q)
    (hcoord_cont : ContinuousOn coord {p : StaircaseRegPt | P p})
    (hcoord_mem : ∀ p : StaircaseRegPt, P p → coord p ∈ V)
    (g : ℂ → InfiniteStaircaseQuotient) (hg_cont : Continuous g)
    (hg_mem : ∀ z ∈ V, ∃ p : StaircaseRegPt, P p ∧ infiniteStaircaseMk p.1 = g z ∧ coord p = z)
    (hg_left : ∀ p : StaircaseRegPt, P p → g (coord p) = infiniteStaircaseMk p.1) :
    OpenPartialHomeomorph InfiniteStaircaseRegular ℂ :=
  let _ : DecidablePred (fun q : InfiniteStaircaseRegular ↦
    ∃ p : StaircaseRegPt, staircaseRegMk p = q ∧ P p) := Classical.decPred _
  let _ : DecidablePred (· ∈ V) := Classical.decPred _
  let U : Set InfiniteStaircaseRegular := {q | ∃ p : StaircaseRegPt, staircaseRegMk p = q ∧ P p}
  let toF : InfiniteStaircaseRegular → ℂ := fun q ↦
    if h : ∃ p : StaircaseRegPt, staircaseRegMk p = q ∧ P p then coord h.choose else 0
  let invF : ℂ → InfiniteStaircaseRegular := fun z ↦
    if hz : z ∈ V then
      let p := (hg_mem z hz).choose
      ⟨g z, ⟨trivial, by
        rw [← (hg_mem z hz).choose_spec.2.1]; exact (not_mem_infiniteVertices_iff p.1).mpr p.2⟩⟩
    else infiniteStaircaseInteriorPt 0 (x := 1) (y := 1 / 2) (by norm_num) (by norm_num)
  have hpre : staircaseRegMk ⁻¹' U = {p : StaircaseRegPt | P p} := by
    ext p; exact ⟨fun ⟨p', hpp', hp'⟩ ↦ hPsat p' p hpp' hp', fun hp ↦ ⟨p, rfl, hp⟩⟩
  have hto_eq : ∀ p : StaircaseRegPt, P p → toF (staircaseRegMk p) = coord p := fun p hp ↦ by
    have hex : ∃ p' : StaircaseRegPt, staircaseRegMk p' = staircaseRegMk p ∧ P p' := ⟨p, rfl, hp⟩
    dsimp only [toF]; rw [dite_eq_left hex]
    exact hcoord_inv hex.choose p hex.choose_spec.2 hex.choose_spec.1
  have hUopen : IsOpen U :=
    isQuotientMap_staircaseRegMk.isOpen_preimage.mp (by rw [hpre]; exact hPopen)
  { toFun := toF
    invFun := invF
    source := U
    target := V
    map_source' := by
      rintro q ⟨p, rfl, hp⟩; rw [hto_eq p hp]; exact hcoord_mem p hp
    map_target' := by
      intro z hz
      obtain ⟨p, hp, hgp, _⟩ := hg_mem z hz
      refine ⟨p, ?_, hp⟩
      apply Subtype.ext; change infiniteStaircaseMk p.1 = (invF z).1
      dsimp only [invF]; rw [dite_eq_left hz]; exact hgp
    left_inv' := by
      rintro q ⟨p, rfl, hp⟩
      have hV : toF (staircaseRegMk p) ∈ V := by rw [hto_eq p hp]; exact hcoord_mem p hp
      apply Subtype.ext; change (invF (toF (staircaseRegMk p))).1 = infiniteStaircaseMk p.1
      dsimp only [invF]; rw [dite_eq_left hV]; dsimp only; rw [hto_eq p hp]; exact hg_left p hp
    right_inv' := by
      intro z hz
      obtain ⟨p, hp, hgp, hcp⟩ := hg_mem z hz
      have heq : invF z = staircaseRegMk p := by
        apply Subtype.ext; dsimp only [invF]; rw [dite_eq_left hz]; exact hgp.symm
      rw [heq, hto_eq p hp, hcp]
    open_source := hUopen
    open_target := hVopen
    continuousOn_toFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hres := isQuotientMap_staircaseRegMk.restrictPreimage_isOpen hUopen
      rw [hres.continuous_iff]
      have hcont : ContinuousOn (toF ∘ staircaseRegMk) (staircaseRegMk ⁻¹' U) := by
        rw [hpre]; exact hcoord_cont.congr fun p hp ↦ hto_eq p hp
      exact continuousOn_iff_continuous_domRestrict.mp hcont
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.subtype_mk (hg_cont.continuousOn.domRestrict.congr fun ⟨z, hz⟩ ↦ ?_) _
      change g z = (invF z).1; dsimp only [invF]; rw [dite_eq_left hz] }

private lemma mkStaircaseQuotChart_mem_source_iff {P V hPsat hPopen hVopen coord hcoord_inv
    hcoord_cont hcoord_mem g hg_cont hg_mem hg_left} (p : StaircaseRegPt) :
    staircaseRegMk p ∈ (mkStaircaseQuotChart P V hPsat hPopen hVopen coord hcoord_inv
      hcoord_cont hcoord_mem g hg_cont hg_mem hg_left).source ↔ P p :=
  ⟨fun ⟨p', hpp', hp'⟩ ↦ hPsat p' p hpp' hp', fun hp ↦ ⟨p, rfl, hp⟩⟩

private lemma mkStaircaseQuotChart_apply_mk {P V hPsat hPopen hVopen coord hcoord_inv
    hcoord_cont hcoord_mem g hg_cont hg_mem hg_left} {p : StaircaseRegPt} (hp : P p) :
    (mkStaircaseQuotChart P V hPsat hPopen hVopen coord hcoord_inv hcoord_cont hcoord_mem g
      hg_cont hg_mem hg_left) (staircaseRegMk p) = coord p := by
  have hex : ∃ p' : StaircaseRegPt, staircaseRegMk p' = staircaseRegMk p ∧ P p' := ⟨p, rfl, hp⟩
  dsimp only [mkStaircaseQuotChart, OpenPartialHomeomorph.coe_mk, PartialEquiv.coe_mk]
  rw [dite_eq_left hex]
  exact hcoord_inv hex.choose p hex.choose_spec.2 hex.choose_spec.1

/-- Step-interior flat chart `φ^{int}_n` mapping `(n, (0, 2), (0, 1))` onto
`(0, W_n) × (0, H_n) ⊆ ℂ`. -/
def lambdaChartInt (lam : ℝ) (hlam : 2 ≤ lam) (n : ℤ) :
    OpenPartialHomeomorph InfiniteStaircaseRegular ℂ :=
  mkStaircaseQuotChart
    (fun p ↦ p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 2 ∧ p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1)
    (openRectC 0 (lambdaStepWidth lam n) 0 (lambdaStepHeight lam n))
    (fun p q hpq ⟨h1, hx, hy⟩ ↦ by
      rcases staircaseRegMk_eq_iff.mp hpq with heq | hsr | hsr
      · rw [← heq]; exact ⟨h1, hx, hy⟩
      · rcases generalizedStaircaseRel_iff.mp hsr with ⟨-, h0, -, -⟩ | ⟨hy1, -⟩ | ⟨hy1, -⟩ <;>
          linarith [hx.1, hy.2]
      · rcases generalizedStaircaseRel_iff.mp hsr with ⟨-, -, h2, -⟩ | ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩ <;>
          linarith [hx.2, hy.1])
    (((isOpen_discrete ({n} : Set ℤ)).preimage regPt_cont_fst).inter
      ((isOpen_Ioo.preimage regPt_cont_x).inter (isOpen_Ioo.preimage regPt_cont_y)))
    (isOpen_openRectC _ _ _ _)
    (fun p ↦ stepFlatCoord lam n p.1.2.1.1 p.1.2.2.1)
    (fun p q ⟨_, hx, hy⟩ hpq ↦ by
      rcases staircaseRegMk_eq_iff.mp hpq with heq | hsr | hsr
      · rw [heq]
      · rcases generalizedStaircaseRel_iff.mp hsr with ⟨-, h0, -, -⟩ | ⟨hy1, -⟩ | ⟨hy1, -⟩ <;>
          linarith [hx.1, hy.2]
      · rcases generalizedStaircaseRel_iff.mp hsr with ⟨-, -, h2, -⟩ | ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩ <;>
          linarith [hx.2, hy.1])
    ((Complex.continuous_ofReal.comp
        ((continuous_lambdaStaircaseStepX lam n).comp regPt_cont_x)).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul regPt_cont_y)).mul
        continuous_const)).continuousOn
    (fun p ⟨_, hx, hy⟩ ↦ by
      refine ⟨?_, ?_⟩
      · simpa [stepFlatCoord] using lambdaStaircaseStepX_mem_Ioo hlam n hx
      · simpa [stepFlatCoord] using
          ⟨mul_pos (lambdaStepHeight_pos hlam n) hy.1,
            by nlinarith [lambdaStepHeight_pos hlam n, hy.2]⟩)
    (fun z ↦ infiniteStaircaseMk (n,
      clampIcc 0 2 (by norm_num) (lambdaStaircaseStepXInv lam n z.re),
      clampIcc 0 1 (by norm_num) (z.im / lambdaStepHeight lam n)))
    (continuous_quotient_mk'.comp (continuous_const.prodMk (Continuous.prodMk
      (continuous_clampIcc (by norm_num)
        ((continuous_lambdaStaircaseStepXInv hlam n).comp Complex.continuous_re))
      (continuous_clampIcc (by norm_num) (Complex.continuous_im.div_const _)))))
    (fun z hz ↦ by
      have hx := lambdaStaircaseStepXInv_mem_Ioo hlam n hz.1
      have hy : z.im / lambdaStepHeight lam n ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hz.2.1 (lambdaStepHeight_pos hlam n),
          (div_lt_one (lambdaStepHeight_pos hlam n)).mpr hz.2.2⟩
      refine ⟨⟨(n, ⟨_, Set.Ioo_subset_Icc_self hx⟩, ⟨_, Set.Ioo_subset_Icc_self hy⟩),
        fun ⟨_, h⟩ ↦ by rcases h with h | h <;> linarith [hy.1, hy.2]⟩,
        ⟨rfl, hx, hy⟩, ?_, ?_⟩
      · congr 1
        refine spt_ext rfl ?_ ?_
        · rw [clampIcc_val_eq (by norm_num) (Set.Ioo_subset_Icc_self hx)]
        · rw [clampIcc_val_eq (by norm_num) (Set.Ioo_subset_Icc_self hy)]
      · apply Complex.ext
        · simp [stepFlatCoord, lambdaStaircaseStepX_right_inv hlam n]
        · simp [stepFlatCoord, mul_div_cancel₀ _ (lambdaStepHeight_pos hlam n).ne'])
    (fun p ⟨hn, _, _⟩ ↦ by
      congr 1
      refine spt_ext hn.symm ?_ ?_
      · have hre : (stepFlatCoord lam n p.1.2.1.1 p.1.2.2.1).re =
            lambdaStaircaseStepX lam n p.1.2.1.1 := by simp [stepFlatCoord]
        rw [hre, lambdaStaircaseStepXInv_left_inv hlam n]
        exact clampIcc_val_eq (by norm_num) p.1.2.1.2
      · have him : (stepFlatCoord lam n p.1.2.1.1 p.1.2.2.1).im =
            lambdaStepHeight lam n * p.1.2.2.1 := by simp [stepFlatCoord]
        rw [him, mul_div_cancel_left₀ _ (lambdaStepHeight_pos hlam n).ne']
        exact clampIcc_val_eq (by norm_num) p.1.2.2.2)

theorem mem_lambdaChartInt_source_iff {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) (p : StaircaseRegPt) :
    staircaseRegMk p ∈ (lambdaChartInt lam hlam n).source ↔
      p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 2 ∧ p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp only [lambdaChartInt]; exact mkStaircaseQuotChart_mem_source_iff p

theorem lambdaChartInt_apply_mk {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {p : StaircaseRegPt}
    (h1 : p.1.1 = n) (hx : p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 2) (hy : p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1) :
    lambdaChartInt lam hlam n (staircaseRegMk p) =
      (lambdaStaircaseStepX lam n p.1.2.1.1 : ℂ) +
        ((lambdaStepHeight lam n * p.1.2.2.1 : ℝ) : ℂ) * Complex.I := by
  dsimp only [lambdaChartInt]; exact mkStaircaseQuotChart_apply_mk ⟨h1, hx, hy⟩

/-- Vertical-seam flat chart `φ^{V}_n` across `(n, 0, y) ~ (n, 2, y)` mapping onto
`(-r^{2n-2}, r^{2n}) × (0, H_n) ⊆ ℂ`. -/
def lambdaChartVert (lam : ℝ) (hlam : 2 ≤ lam) (n : ℤ) :
    OpenPartialHomeomorph InfiniteStaircaseRegular ℂ :=
  let r := lambdaStaircaseRoot lam
  let coord (p : StaircaseRegPt) : ℂ :=
    ((if p.1.2.1.1 ≤ 1 then r ^ (2 * n) * p.1.2.1.1 else r ^ (2 * n - 2) * (p.1.2.1.1 - 2) : ℝ) :
      ℂ) + ((lambdaStepHeight lam n * p.1.2.2.1 : ℝ) : ℂ) * Complex.I
  let gPos (z : ℂ) : InfiniteStaircaseQuotient :=
    infiniteStaircaseMk (n, clampIcc 0 2 (by norm_num) (z.re / r ^ (2 * n)),
      clampIcc 0 1 (by norm_num) (z.im / lambdaStepHeight lam n))
  let gNeg (z : ℂ) : InfiniteStaircaseQuotient :=
    infiniteStaircaseMk (n, clampIcc 0 2 (by norm_num) (2 + z.re / r ^ (2 * n - 2)),
      clampIcc 0 1 (by norm_num) (z.im / lambdaStepHeight lam n))
  mkStaircaseQuotChart
    (fun p ↦ p.1.1 = n ∧ p.1.2.1.1 ≠ 1 ∧ p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1)
    (openRectC (-(r ^ (2 * n - 2))) (r ^ (2 * n)) 0 (lambdaStepHeight lam n))
    (fun p q hpq ⟨h1, hx1, hy⟩ ↦ by
      rcases staircaseRegMk_eq_iff.mp hpq with heq | hsr | hsr
      · rw [← heq]; exact ⟨h1, hx1, hy⟩
      · rcases generalizedStaircaseRel_iff.mp hsr with ⟨hn, h0, h2, hy'⟩ | ⟨hy1, -⟩ | ⟨hy1, -⟩
        · exact ⟨hn.symm.trans h1, by linarith, by rw [← congrArg Subtype.val hy']; exact hy⟩
        · linarith [hy.2]
        · linarith [hy.2]
      · rcases generalizedStaircaseRel_iff.mp hsr with ⟨hn, h0, h2, hy'⟩ | ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩
        · exact ⟨hn.trans h1, by linarith, by rw [congrArg Subtype.val hy']; exact hy⟩
        · linarith [hy.1]
        · linarith [hy.1])
    (((isOpen_discrete ({n} : Set ℤ)).preimage regPt_cont_fst).inter
      (((isClosed_singleton.isOpen_compl).preimage regPt_cont_x).inter
        (isOpen_Ioo.preimage regPt_cont_y)))
    (isOpen_openRectC _ _ _ _)
    coord
    (fun p q ⟨_, _, hy⟩ hpq ↦ by
      rcases staircaseRegMk_eq_iff.mp hpq with heq | hsr | hsr
      · rw [Subtype.ext heq]
      · rcases generalizedStaircaseRel_iff.mp hsr with ⟨-, h0, h2, hy'⟩ | ⟨hy1, -⟩ | ⟨hy1, -⟩
        · dsimp only [coord]; rw [h0, h2, congrArg Subtype.val hy']; simp
        · linarith [hy.2]
        · linarith [hy.2]
      · rcases generalizedStaircaseRel_iff.mp hsr with ⟨-, h0, h2, hy'⟩ | ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩
        · dsimp only [coord]; rw [h0, h2, congrArg Subtype.val hy']; simp
        · linarith [hy.1]
        · linarith [hy.1])
    (by
      have hre : ContinuousOn (fun p : StaircaseRegPt ↦
          if p.1.2.1.1 ≤ 1 then r ^ (2 * n) * p.1.2.1.1 else r ^ (2 * n - 2) * (p.1.2.1.1 - 2))
          {p : StaircaseRegPt | p.1.1 = n ∧ p.1.2.1.1 ≠ 1 ∧ p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1} := by
        intro p hp
        by_cases hle : p.1.2.1.1 ≤ 1
        · have hmem : {q : StaircaseRegPt | q.1.2.1.1 < 1} ∈ 𝓝 p :=
            (isOpen_Iio.preimage regPt_cont_x).mem_nhds (lt_of_le_of_ne hle hp.2.1)
          exact ((continuous_const.mul regPt_cont_x).continuousAt.congr
            (Filter.eventually_of_mem hmem fun q hq ↦
              (ite_eq_left (le_of_lt hq)).symm)).continuousWithinAt
        · have hmem : {q : StaircaseRegPt | 1 < q.1.2.1.1} ∈ 𝓝 p :=
            (isOpen_Ioi.preimage regPt_cont_x).mem_nhds (lt_of_not_ge hle)
          exact ((continuous_const.mul (regPt_cont_x.sub continuous_const)).continuousAt.congr
            (Filter.eventually_of_mem hmem fun q hq ↦
              (ite_eq_right (not_le_of_gt hq)).symm)).continuousWithinAt
      exact (Complex.continuous_ofReal.comp_continuousOn hre).add
        ((Complex.continuous_ofReal.comp (continuous_const.mul regPt_cont_y)).mul
          continuous_const).continuousOn)
    (fun p ⟨_, hx1, hy⟩ ↦ by
      have h1 : 0 < r ^ (2 * n) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
      have h2 : 0 < r ^ (2 * n - 2) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
      refine ⟨?_, ?_⟩
      · simp only [coord, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        split_ifs with hle
        · have hlt : p.1.2.1.1 < 1 := lt_of_le_of_ne hle hx1
          exact ⟨by nlinarith [p.1.2.1.2.1], by nlinarith⟩
        · have hgt : 1 < p.1.2.1.1 := lt_of_not_ge hle
          exact ⟨by nlinarith, by nlinarith [p.1.2.1.2.2]⟩
      · simpa [coord] using
          ⟨mul_pos (lambdaStepHeight_pos hlam n) hy.1,
            by nlinarith [lambdaStepHeight_pos hlam n, hy.2]⟩)
    (fun z ↦ if 0 ≤ z.re then gPos z else gNeg z)
    (Continuous.if_le
      (continuous_quotient_mk'.comp (continuous_const.prodMk (Continuous.prodMk
        (continuous_clampIcc (by norm_num) (Complex.continuous_re.div_const _))
        (continuous_clampIcc (by norm_num) (Complex.continuous_im.div_const _)))))
      (continuous_quotient_mk'.comp (continuous_const.prodMk (Continuous.prodMk
        (continuous_clampIcc (by norm_num)
          (continuous_const.add (Complex.continuous_re.div_const _)))
        (continuous_clampIcc (by norm_num) (Complex.continuous_im.div_const _)))))
      continuous_const Complex.continuous_re
      fun z hz ↦ by
        dsimp only [gPos, gNeg]; rw [← hz]
        exact mk_rel (Or.inl ⟨rfl, by simp [clampIcc], by simp [clampIcc], rfl⟩))
    (fun z hz ↦ by
      have h1 : 0 < r ^ (2 * n) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
      have h2 : 0 < r ^ (2 * n - 2) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
      have hy : z.im / lambdaStepHeight lam n ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hz.2.1 (lambdaStepHeight_pos hlam n),
          (div_lt_one (lambdaStepHeight_pos hlam n)).mpr hz.2.2⟩
      by_cases h0 : 0 ≤ z.re
      · have hx : z.re / r ^ (2 * n) ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨div_nonneg h0 h1.le, (div_lt_one h1).mpr hz.1.2⟩
        have hx2 : z.re / r ^ (2 * n) ∈ Set.Icc (0 : ℝ) 2 := ⟨hx.1, by linarith [hx.2]⟩
        refine ⟨⟨(n, ⟨_, hx2⟩, ⟨_, Set.Ioo_subset_Icc_self hy⟩),
          fun ⟨_, h⟩ ↦ by rcases h with h | h <;> linarith [hy.1, hy.2]⟩,
          ⟨rfl, hx.2.ne, hy⟩, ?_, ?_⟩
        · rw [ite_eq_left h0]; dsimp only [gPos]; congr 1
          refine spt_ext rfl ?_ ?_
          · rw [clampIcc_val_eq (by norm_num) hx2]
          · rw [clampIcc_val_eq (by norm_num) (Set.Ioo_subset_Icc_self hy)]
        · apply Complex.ext
          · simp [coord, hx.2.le, mul_div_cancel₀ _ h1.ne']
          · simp [coord, mul_div_cancel₀ _ (lambdaStepHeight_pos hlam n).ne']
      · have hneg : z.re < 0 := lt_of_not_ge h0
        have hgt : -1 < z.re / r ^ (2 * n - 2) := (lt_div_iff₀ h2).mpr (by linarith [hz.1.1])
        have hx2 : 2 + z.re / r ^ (2 * n - 2) ∈ Set.Icc (0 : ℝ) 2 :=
          ⟨by linarith, by linarith [div_neg_of_neg_of_pos hneg h2]⟩
        have hgt1 : 1 < 2 + z.re / r ^ (2 * n - 2) := by linarith
        refine ⟨⟨(n, ⟨_, hx2⟩, ⟨_, Set.Ioo_subset_Icc_self hy⟩),
          fun ⟨_, h⟩ ↦ by rcases h with h | h <;> linarith [hy.1, hy.2]⟩,
          ⟨rfl, hgt1.ne', hy⟩, ?_, ?_⟩
        · rw [ite_eq_right h0]; dsimp only [gNeg]; congr 1
          refine spt_ext rfl ?_ ?_
          · rw [clampIcc_val_eq (by norm_num) hx2]
          · rw [clampIcc_val_eq (by norm_num) (Set.Ioo_subset_Icc_self hy)]
        · apply Complex.ext
          · simp only [coord, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
              mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
            rw [ite_eq_right (not_le_of_gt hgt1)]
            rw [show 2 + z.re / r ^ (2 * n - 2) - 2 = z.re / r ^ (2 * n - 2) by ring]
            exact mul_div_cancel₀ _ h2.ne'
          · simp [coord, mul_div_cancel₀ _ (lambdaStepHeight_pos hlam n).ne'])
    (fun p ⟨hn, _, _⟩ ↦ by
      have h1 : 0 < r ^ (2 * n) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
      have h2 : 0 < r ^ (2 * n - 2) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
      have hre : (coord p).re = if p.1.2.1.1 ≤ 1 then r ^ (2 * n) * p.1.2.1.1
          else r ^ (2 * n - 2) * (p.1.2.1.1 - 2) := by simp [coord]
      have him : (coord p).im = lambdaStepHeight lam n * p.1.2.2.1 := by simp [coord]
      by_cases hle : p.1.2.1.1 ≤ 1
      · rw [ite_eq_left (by rw [hre, ite_eq_left hle]; exact mul_nonneg h1.le p.1.2.1.2.1)]
        dsimp only [gPos]; congr 1
        refine spt_ext hn.symm ?_ ?_
        · rw [hre, ite_eq_left hle, mul_div_cancel_left₀ _ h1.ne']
          exact clampIcc_val_eq (by norm_num) p.1.2.1.2
        · rw [him, mul_div_cancel_left₀ _ (lambdaStepHeight_pos hlam n).ne']
          exact clampIcc_val_eq (by norm_num) p.1.2.2.2
      · by_cases h2eq : p.1.2.1.1 = 2
        · rw [ite_eq_left (by rw [hre, ite_eq_right hle, h2eq]; simp)]
          dsimp only [gPos]
          refine mk_rel (Or.inl ⟨hn.symm, ?_, h2eq, Subtype.ext ?_⟩)
          · rw [hre, ite_eq_right hle, h2eq]; simp [clampIcc]
          · rw [him, mul_div_cancel_left₀ _ (lambdaStepHeight_pos hlam n).ne']
            exact clampIcc_val_eq (by norm_num) p.1.2.2.2
        · have hneg : r ^ (2 * n - 2) * (p.1.2.1.1 - 2) < 0 :=
            mul_neg_of_pos_of_neg h2 (sub_neg.mpr (lt_of_le_of_ne p.1.2.1.2.2 h2eq))
          rw [ite_eq_right (by rw [hre, ite_eq_right hle]; exact not_le_of_gt hneg)]
          dsimp only [gNeg]; congr 1
          refine spt_ext hn.symm ?_ ?_
          · rw [hre, ite_eq_right hle, mul_div_cancel_left₀ _ h2.ne',
              show 2 + (p.1.2.1.1 - 2) = p.1.2.1.1 by ring]
            exact clampIcc_val_eq (by norm_num) p.1.2.1.2
          · rw [him, mul_div_cancel_left₀ _ (lambdaStepHeight_pos hlam n).ne']
            exact clampIcc_val_eq (by norm_num) p.1.2.2.2)

theorem mem_lambdaChartVert_source_iff {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) (p : StaircaseRegPt) :
    staircaseRegMk p ∈ (lambdaChartVert lam hlam n).source ↔
      p.1.1 = n ∧ p.1.2.1.1 ≠ 1 ∧ p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp only [lambdaChartVert]; exact mkStaircaseQuotChart_mem_source_iff p

theorem lambdaChartVert_apply_mk {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {p : StaircaseRegPt}
    (h1 : p.1.1 = n) (hx1 : p.1.2.1.1 ≠ 1) (hy : p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1) :
    lambdaChartVert lam hlam n (staircaseRegMk p) =
      ((if p.1.2.1.1 ≤ 1 then lambdaStaircaseRoot lam ^ (2 * n) * p.1.2.1.1
        else lambdaStaircaseRoot lam ^ (2 * n - 2) * (p.1.2.1.1 - 2) : ℝ) : ℂ) +
        ((lambdaStepHeight lam n * p.1.2.2.1 : ℝ) : ℂ) * Complex.I := by
  dsimp only [lambdaChartVert]; exact mkStaircaseQuotChart_apply_mk ⟨h1, hx1, hy⟩

/-- Horizontal left-seam flat chart `φ^{L}_n` across `(n, x, 1) ~ (n + 1, x + 1, 0)` for
`x ∈ (0, 1)`, mapping onto `(0, r^{2n}) × (-H_n, H_{n+1}) ⊆ ℂ`. -/
def lambdaChartHorizL (lam : ℝ) (hlam : 2 ≤ lam) (n : ℤ) :
    OpenPartialHomeomorph InfiniteStaircaseRegular ℂ :=
  let r := lambdaStaircaseRoot lam
  let coord (p : StaircaseRegPt) : ℂ :=
    if p.1.1 = n then
      ((r ^ (2 * n) * p.1.2.1.1 : ℝ) : ℂ) +
        ((lambdaStepHeight lam n * (p.1.2.2.1 - 1) : ℝ) : ℂ) * Complex.I
    else
      ((r ^ (2 * n) * (p.1.2.1.1 - 1) : ℝ) : ℂ) +
        ((lambdaStepHeight lam (n + 1) * p.1.2.2.1 : ℝ) : ℂ) * Complex.I
  let gBot (z : ℂ) : InfiniteStaircaseQuotient :=
    infiniteStaircaseMk (n,
      ⟨(clampIcc 0 1 (by norm_num) (z.re / r ^ (2 * n))).1,
        (clampIcc 0 1 (by norm_num) (z.re / r ^ (2 * n))).2.1,
        (clampIcc 0 1 (by norm_num) (z.re / r ^ (2 * n))).2.2.trans (by norm_num)⟩,
      clampIcc 0 1 (by norm_num) (1 + z.im / lambdaStepHeight lam n))
  let gTop (z : ℂ) : InfiniteStaircaseQuotient :=
    infiniteStaircaseMk (n + 1,
      clampIcc 0 2 (by norm_num) (1 + (clampIcc 0 1 (by norm_num) (z.re / r ^ (2 * n))).1),
      clampIcc 0 1 (by norm_num) (z.im / lambdaStepHeight lam (n + 1)))
  mkStaircaseQuotChart
    (fun p ↦ (p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1.2.2.1 ∈ Set.Ioc (0 : ℝ) 1) ∨
      (p.1.1 = n + 1 ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p.1.2.2.1 ∈ Set.Ico (0 : ℝ) 1))
    (openRectC 0 (r ^ (2 * n)) (-(lambdaStepHeight lam n)) (lambdaStepHeight lam (n + 1)))
    (fun p q hpq hp ↦ by
      rcases staircaseRegMk_eq_iff.mp hpq with heq | hsr | hsr
      · rw [← heq]; exact hp
      · rcases hp with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
        · rcases generalizedStaircaseRel_iff.mp hsr with
            ⟨-, h0, -, -⟩ | ⟨hy1, hy0, hx1, hq1, hqx⟩ | ⟨hy1, hy0, hx1, hq1, hqx⟩
          · linarith [hx.1]
          · right; exact ⟨by omega, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
              ⟨by linarith, by linarith⟩⟩
          · linarith [hx.2]
        · rcases generalizedStaircaseRel_iff.mp hsr with ⟨-, h0, -, -⟩ | ⟨hy1, -⟩ | ⟨hy1, -⟩ <;>
            linarith [hx.1, hy.2]
      · rcases hp with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
        · rcases generalizedStaircaseRel_iff.mp hsr with
              ⟨-, -, h2, -⟩ | ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩ <;>
            linarith [hx.2, hy.1]
        · rcases generalizedStaircaseRel_iff.mp hsr with
            ⟨-, -, h2, -⟩ | ⟨hy1, hy0, hx1, hq1, hqx⟩ | ⟨hy1, hy0, hx1, hq1, hqx⟩
          · linarith [hx.2]
          · left; exact ⟨by omega, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
              ⟨by linarith, by linarith⟩⟩
          · linarith [hx.1, q.1.2.1.2.2])
    (by
      have h1 : IsOpen {p : StaircaseRegPt |
          p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1.2.2.1 ∈ Set.Ioc (0 : ℝ) 1} := by
        have hEq : {p : StaircaseRegPt | p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
            p.1.2.2.1 ∈ Set.Ioc (0 : ℝ) 1} =
            {p : StaircaseRegPt | p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < p.1.2.2.1} := by
          ext p; exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c.1⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, ⟨c, p.1.2.2.2.2⟩⟩⟩
        rw [hEq]
        exact ((isOpen_discrete ({n} : Set ℤ)).preimage regPt_cont_fst).inter
          ((isOpen_Ioo.preimage regPt_cont_x).inter (isOpen_Ioi.preimage regPt_cont_y))
      have h2 : IsOpen {p : StaircaseRegPt |
          p.1.1 = n + 1 ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p.1.2.2.1 ∈ Set.Ico (0 : ℝ) 1} := by
        have hEq : {p : StaircaseRegPt | p.1.1 = n + 1 ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧
            p.1.2.2.1 ∈ Set.Ico (0 : ℝ) 1} =
            {p : StaircaseRegPt |
              p.1.1 = n + 1 ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p.1.2.2.1 < 1} := by
          ext p; exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c.2⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, ⟨p.1.2.2.2.1, c⟩⟩⟩
        rw [hEq]
        exact ((isOpen_discrete ({n + 1} : Set ℤ)).preimage regPt_cont_fst).inter
          ((isOpen_Ioo.preimage regPt_cont_x).inter (isOpen_Iio.preimage regPt_cont_y))
      exact h1.union h2)
    (isOpen_openRectC _ _ _ _)
    coord
    (fun p q hp hpq ↦ by
      rcases staircaseRegMk_eq_iff.mp hpq with heq | hsr | hsr
      · rw [Subtype.ext heq]
      · rcases hp with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
        · rcases generalizedStaircaseRel_iff.mp hsr with
            ⟨-, h0, -, -⟩ | ⟨hy1, hy0, -, hq1, hqx⟩ | ⟨-, -, hx1, -⟩
          · linarith [hx.1]
          · dsimp only [coord]
            rw [ite_eq_left h1, ite_eq_right (by omega : q.1.1 ≠ n), hy1, hy0, hqx]; simp
          · linarith [hx.2]
        · rcases generalizedStaircaseRel_iff.mp hsr with ⟨-, h0, -, -⟩ | ⟨hy1, -⟩ | ⟨hy1, -⟩ <;>
            linarith [hx.1, hy.2]
      · rcases hp with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
        · rcases generalizedStaircaseRel_iff.mp hsr with
              ⟨-, -, h2, -⟩ | ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩ <;>
            linarith [hx.2, hy.1]
        · rcases generalizedStaircaseRel_iff.mp hsr with
            ⟨-, -, h2, -⟩ | ⟨hy1, hy0, -, hq1, hqx⟩ | ⟨-, -, -, -, hqx⟩
          · linarith [hx.2]
          · dsimp only [coord]
            rw [ite_eq_right (by omega : p.1.1 ≠ n), ite_eq_left (by omega : q.1.1 = n), hy1, hy0,
              hqx]; simp
          · linarith [hx.1, q.1.2.1.2.2])
    (fun p _ ↦ by
      by_cases hn : p.1.1 = n
      · have hmem : {q : StaircaseRegPt | q.1.1 = n} ∈ 𝓝 p :=
          ((isOpen_discrete ({n} : Set ℤ)).preimage regPt_cont_fst).mem_nhds hn
        have hc : Continuous (fun q : StaircaseRegPt ↦
            ((r ^ (2 * n) * q.1.2.1.1 : ℝ) : ℂ) +
              ((lambdaStepHeight lam n * (q.1.2.2.1 - 1) : ℝ) : ℂ) * Complex.I) :=
          (Complex.continuous_ofReal.comp (continuous_const.mul regPt_cont_x)).add
            ((Complex.continuous_ofReal.comp (continuous_const.mul
              (regPt_cont_y.sub continuous_const))).mul continuous_const)
        exact (hc.continuousAt.congr (Filter.eventually_of_mem hmem fun q hq ↦ by
          dsimp only [coord]; rw [ite_eq_left (Set.mem_ofPred.mp hq)])).continuousWithinAt
      · have hmem : {q : StaircaseRegPt | q.1.1 ≠ n} ∈ 𝓝 p :=
          ((isOpen_discrete ({n}ᶜ : Set ℤ)).preimage regPt_cont_fst).mem_nhds hn
        have hc : Continuous (fun q : StaircaseRegPt ↦
            ((r ^ (2 * n) * (q.1.2.1.1 - 1) : ℝ) : ℂ) +
              ((lambdaStepHeight lam (n + 1) * q.1.2.2.1 : ℝ) : ℂ) * Complex.I) :=
          (Complex.continuous_ofReal.comp (continuous_const.mul
            (regPt_cont_x.sub continuous_const))).add
            ((Complex.continuous_ofReal.comp (continuous_const.mul regPt_cont_y)).mul
              continuous_const)
        exact (hc.continuousAt.congr (Filter.eventually_of_mem hmem fun q hq ↦ by
          dsimp only [coord]; rw [ite_eq_right (Set.mem_ofPred.mp hq)])).continuousWithinAt)
    (fun p hp ↦ by
      have h1 : 0 < r ^ (2 * n) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
      have hHn : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
      have hHn1 : 0 < lambdaStepHeight lam (n + 1) := lambdaStepHeight_pos hlam (n + 1)
      rcases hp with ⟨hn, hx, hy⟩ | ⟨hn, hx, hy⟩
      · dsimp only [coord]; rw [ite_eq_left hn]
        refine ⟨?_, ?_⟩
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact ⟨mul_pos h1 hx.1, by nlinarith [hx.2]⟩
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          exact ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
      · dsimp only [coord]; rw [ite_eq_right (by omega : p.1.1 ≠ n)]
        refine ⟨?_, ?_⟩
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact ⟨mul_pos h1 (by linarith [hx.1]), by nlinarith [hx.2]⟩
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          exact ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩)
    (fun z ↦ if z.im ≤ 0 then gBot z else gTop z)
    (Continuous.if_le
      (continuous_quotient_mk'.comp (continuous_const.prodMk (Continuous.prodMk
        (Continuous.subtype_mk (continuous_subtype_val.comp
          (continuous_clampIcc (by norm_num) (Complex.continuous_re.div_const _))) _)
        (continuous_clampIcc (by norm_num)
          (continuous_const.add (Complex.continuous_im.div_const _))))))
      (continuous_quotient_mk'.comp (continuous_const.prodMk (Continuous.prodMk
        (continuous_clampIcc (by norm_num) (continuous_const.add (continuous_subtype_val.comp
          (continuous_clampIcc (by norm_num) (Complex.continuous_re.div_const _)))))
        (continuous_clampIcc (by norm_num) (Complex.continuous_im.div_const _)))))
      Complex.continuous_im continuous_const
      fun z hz ↦ by
        dsimp only [gBot, gTop]; rw [hz]
        have hle1 : (clampIcc 0 1 (by norm_num) (z.re / r ^ (2 * n))).1 ≤ 1 :=
          (clampIcc 0 1 (by norm_num) _).2.2
        have hge0 : 0 ≤ (clampIcc 0 1 (by norm_num) (z.re / r ^ (2 * n))).1 :=
          (clampIcc 0 1 (by norm_num) _).2.1
        refine mk_rel (Or.inr (Or.inl ⟨by simp [clampIcc], by simp [clampIcc], hle1, rfl, ?_⟩))
        have h12 : 1 + (clampIcc 0 1 (by norm_num) (z.re / r ^ (2 * n))).1 ∈ Set.Icc (0 : ℝ) 2 :=
          ⟨by linarith, by linarith⟩
        rw [clampIcc_val_eq (by norm_num) h12]; ring)
    (fun z hz ↦ by
      have h1 : 0 < r ^ (2 * n) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
      have hHn : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
      have hHn1 : 0 < lambdaStepHeight lam (n + 1) := lambdaStepHeight_pos hlam (n + 1)
      have hx01 : z.re / r ^ (2 * n) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hz.1.1 h1, (div_lt_one h1).mpr hz.1.2⟩
      by_cases h0 : z.im ≤ 0
      · have hy : 1 + z.im / lambdaStepHeight lam n ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨by linarith [(lt_div_iff₀ hHn).mpr
                (by linarith [hz.2.1] : -1 * lambdaStepHeight lam n < z.im)],
            by linarith [div_nonpos_of_nonpos_of_nonneg h0 hHn.le]⟩
        refine ⟨⟨(n, ⟨_, ⟨hx01.1.le, by linarith [hx01.2]⟩⟩, ⟨_, ⟨hy.1.le, hy.2⟩⟩),
          fun ⟨hx, _⟩ ↦ by rcases hx with h | h | h <;> linarith [hx01.1, hx01.2]⟩,
          Or.inl ⟨rfl, hx01, hy⟩, ?_, ?_⟩
        · rw [ite_eq_left h0]; dsimp only [gBot]; congr 1
          refine spt_ext rfl ?_ ?_
          · rw [clampIcc_val_eq (by norm_num) (Set.Ioo_subset_Icc_self hx01)]
          · rw [clampIcc_val_eq (by norm_num) ⟨hy.1.le, hy.2⟩]
        · dsimp only [coord]; rw [ite_eq_left rfl]
          apply Complex.ext <;> simp [mul_div_cancel₀ _ h1.ne', mul_div_cancel₀ _ hHn.ne']
      · have hy : z.im / lambdaStepHeight lam (n + 1) ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos (lt_of_not_ge h0) hHn1, (div_lt_one hHn1).mpr hz.2.2⟩
        have hx12 : 1 + z.re / r ^ (2 * n) ∈ Set.Ioo (1 : ℝ) 2 :=
          ⟨by linarith [hx01.1], by linarith [hx01.2]⟩
        refine ⟨⟨(n + 1, ⟨_, ⟨by linarith [hx12.1], hx12.2.le⟩⟩, ⟨_, Set.Ioo_subset_Icc_self hy⟩),
          fun ⟨hx, _⟩ ↦ by rcases hx with h | h | h <;> linarith [hx12.1, hx12.2]⟩,
          Or.inr ⟨rfl, hx12, ⟨hy.1.le, hy.2⟩⟩, ?_, ?_⟩
        · rw [ite_eq_right h0]; dsimp only [gTop]; congr 1
          refine spt_ext rfl ?_ ?_
          · rw [clampIcc_val_eq (by norm_num) (Set.Ioo_subset_Icc_self hx01),
              clampIcc_val_eq (by norm_num) ⟨by linarith [hx12.1], hx12.2.le⟩]
          · rw [clampIcc_val_eq (by norm_num) (Set.Ioo_subset_Icc_self hy)]
        · dsimp only [coord]; rw [ite_eq_right (by omega : n + 1 ≠ n)]
          apply Complex.ext <;> simp [mul_div_cancel₀ _ h1.ne', mul_div_cancel₀ _ hHn1.ne'])
    (fun p hp ↦ by
      have h1 : 0 < r ^ (2 * n) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
      have hHn : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
      have hHn1 : 0 < lambdaStepHeight lam (n + 1) := lambdaStepHeight_pos hlam (n + 1)
      rcases hp with ⟨hn, hx, hy⟩ | ⟨hn, hx, hy⟩
      · have hre : (coord p).re = r ^ (2 * n) * p.1.2.1.1 := by
          dsimp only [coord]; rw [ite_eq_left hn]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        have him : (coord p).im = lambdaStepHeight lam n * (p.1.2.2.1 - 1) := by
          dsimp only [coord]; rw [ite_eq_left hn]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        rw [ite_eq_left (by
          rw [him]; exact mul_nonpos_of_nonneg_of_nonpos hHn.le (sub_nonpos.mpr hy.2))]
        dsimp only [gBot]; congr 1
        refine spt_ext hn.symm ?_ ?_
        · rw [hre, mul_div_cancel_left₀ _ h1.ne']
          exact clampIcc_val_eq (by norm_num) (Set.Ioo_subset_Icc_self hx)
        · rw [him, mul_div_cancel_left₀ _ hHn.ne', show 1 + (p.1.2.2.1 - 1) = p.1.2.2.1 by ring]
          exact clampIcc_val_eq (by norm_num) p.1.2.2.2
      · have hre : (coord p).re = r ^ (2 * n) * (p.1.2.1.1 - 1) := by
          dsimp only [coord]; rw [ite_eq_right (by omega : p.1.1 ≠ n)]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        have him : (coord p).im = lambdaStepHeight lam (n + 1) * p.1.2.2.1 := by
          dsimp only [coord]; rw [ite_eq_right (by omega : p.1.1 ≠ n)]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        by_cases hy0 : p.1.2.2.1 = 0
        · rw [ite_eq_left (by rw [him, hy0]; simp)]
          dsimp only [gBot]
          have hxm : p.1.2.1.1 - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          refine mk_rel (Or.inr (Or.inl ⟨?_, hy0, ?_, hn, ?_⟩))
          · rw [him, hy0]; simp [clampIcc]
          · rw [hre, mul_div_cancel_left₀ _ h1.ne', clampIcc_val_eq (by norm_num) hxm]; exact hxm.2
          · rw [hre, mul_div_cancel_left₀ _ h1.ne', clampIcc_val_eq (by norm_num) hxm]; ring
        · have hypos : 0 < p.1.2.2.1 := lt_of_le_of_ne hy.1 (Ne.symm hy0)
          rw [ite_eq_right (by rw [him]; exact not_le_of_gt (mul_pos hHn1 hypos))]
          dsimp only [gTop]; congr 1
          refine spt_ext hn.symm ?_ ?_
          · have hxm : p.1.2.1.1 - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
            rw [hre, mul_div_cancel_left₀ _ h1.ne', clampIcc_val_eq (by norm_num) hxm,
              show 1 + (p.1.2.1.1 - 1) = p.1.2.1.1 by ring]
            exact clampIcc_val_eq (by norm_num) p.1.2.1.2
          · rw [him, mul_div_cancel_left₀ _ hHn1.ne']
            exact clampIcc_val_eq (by norm_num) p.1.2.2.2)

theorem mem_lambdaChartHorizL_source_iff {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ)
    (p : StaircaseRegPt) :
    staircaseRegMk p ∈ (lambdaChartHorizL lam hlam n).source ↔
      (p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1.2.2.1 ∈ Set.Ioc (0 : ℝ) 1) ∨
      (p.1.1 = n + 1 ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p.1.2.2.1 ∈ Set.Ico (0 : ℝ) 1) := by
  dsimp only [lambdaChartHorizL]; exact mkStaircaseQuotChart_mem_source_iff p

theorem lambdaChartHorizL_apply_mk {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {p : StaircaseRegPt}
    (hp : (p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1.2.2.1 ∈ Set.Ioc (0 : ℝ) 1) ∨
      (p.1.1 = n + 1 ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p.1.2.2.1 ∈ Set.Ico (0 : ℝ) 1)) :
    lambdaChartHorizL lam hlam n (staircaseRegMk p) =
      if p.1.1 = n then
        ((lambdaStaircaseRoot lam ^ (2 * n) * p.1.2.1.1 : ℝ) : ℂ) +
          ((lambdaStepHeight lam n * (p.1.2.2.1 - 1) : ℝ) : ℂ) * Complex.I
      else
        ((lambdaStaircaseRoot lam ^ (2 * n) * (p.1.2.1.1 - 1) : ℝ) : ℂ) +
          ((lambdaStepHeight lam (n + 1) * p.1.2.2.1 : ℝ) : ℂ) * Complex.I := by
  dsimp only [lambdaChartHorizL]; exact mkStaircaseQuotChart_apply_mk hp

/-- Horizontal right-seam flat chart `φ^{R}_n` across `(n, x, 1) ~ (n - 1, x - 1, 0)` for
`x ∈ (1, 2)`, mapping onto `(0, r^{2n-2}) × (-H_n, H_{n-1}) ⊆ ℂ`. -/
def lambdaChartHorizR (lam : ℝ) (hlam : 2 ≤ lam) (n : ℤ) :
    OpenPartialHomeomorph InfiniteStaircaseRegular ℂ :=
  let r := lambdaStaircaseRoot lam
  let coord (p : StaircaseRegPt) : ℂ :=
    if p.1.1 = n then
      ((r ^ (2 * n - 2) * (p.1.2.1.1 - 1) : ℝ) : ℂ) +
        ((lambdaStepHeight lam n * (p.1.2.2.1 - 1) : ℝ) : ℂ) * Complex.I
    else
      ((r ^ (2 * n - 2) * p.1.2.1.1 : ℝ) : ℂ) +
        ((lambdaStepHeight lam (n - 1) * p.1.2.2.1 : ℝ) : ℂ) * Complex.I
  let gBot (z : ℂ) : InfiniteStaircaseQuotient :=
    infiniteStaircaseMk (n,
      clampIcc 0 2 (by norm_num) (1 + (clampIcc 0 1 (by norm_num) (z.re / r ^ (2 * n - 2))).1),
      clampIcc 0 1 (by norm_num) (1 + z.im / lambdaStepHeight lam n))
  let gTop (z : ℂ) : InfiniteStaircaseQuotient :=
    infiniteStaircaseMk (n - 1,
      ⟨(clampIcc 0 1 (by norm_num) (z.re / r ^ (2 * n - 2))).1,
        (clampIcc 0 1 (by norm_num) (z.re / r ^ (2 * n - 2))).2.1,
        (clampIcc 0 1 (by norm_num) (z.re / r ^ (2 * n - 2))).2.2.trans (by norm_num)⟩,
      clampIcc 0 1 (by norm_num) (z.im / lambdaStepHeight lam (n - 1)))
  mkStaircaseQuotChart
    (fun p ↦ (p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p.1.2.2.1 ∈ Set.Ioc (0 : ℝ) 1) ∨
      (p.1.1 = n - 1 ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1.2.2.1 ∈ Set.Ico (0 : ℝ) 1))
    (openRectC 0 (r ^ (2 * n - 2)) (-(lambdaStepHeight lam n)) (lambdaStepHeight lam (n - 1)))
    (fun p q hpq hp ↦ by
      rcases staircaseRegMk_eq_iff.mp hpq with heq | hsr | hsr
      · rw [← heq]; exact hp
      · rcases hp with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
        · rcases generalizedStaircaseRel_iff.mp hsr with
            ⟨-, h0, -, -⟩ | ⟨hy1, hy0, hx1, hq1, hqx⟩ | ⟨hy1, hy0, hx1, hq1, hqx⟩
          · linarith [hx.1]
          · linarith [hx.1]
          · right; exact ⟨by omega, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
              ⟨by linarith, by linarith⟩⟩
        · rcases generalizedStaircaseRel_iff.mp hsr with ⟨-, h0, -, -⟩ | ⟨hy1, -⟩ | ⟨hy1, -⟩ <;>
            linarith [hx.1, hy.2]
      · rcases hp with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
        · rcases generalizedStaircaseRel_iff.mp hsr with
              ⟨-, -, h2, -⟩ | ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩ <;>
            linarith [hx.2, hy.1]
        · rcases generalizedStaircaseRel_iff.mp hsr with
            ⟨-, -, h2, -⟩ | ⟨hy1, hy0, hx1, hq1, hqx⟩ | ⟨hy1, hy0, hx1, hq1, hqx⟩
          · linarith [hx.2]
          · linarith [hx.2, q.1.2.1.2.1]
          · left; exact ⟨by omega, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
              ⟨by linarith, by linarith⟩⟩)
    (by
      have h1 : IsOpen {p : StaircaseRegPt |
          p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p.1.2.2.1 ∈ Set.Ioc (0 : ℝ) 1} := by
        have hEq : {p : StaircaseRegPt | p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧
            p.1.2.2.1 ∈ Set.Ioc (0 : ℝ) 1} =
            {p : StaircaseRegPt | p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ 0 < p.1.2.2.1} := by
          ext p; exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c.1⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, ⟨c, p.1.2.2.2.2⟩⟩⟩
        rw [hEq]
        exact ((isOpen_discrete ({n} : Set ℤ)).preimage regPt_cont_fst).inter
          ((isOpen_Ioo.preimage regPt_cont_x).inter (isOpen_Ioi.preimage regPt_cont_y))
      have h2 : IsOpen {p : StaircaseRegPt |
          p.1.1 = n - 1 ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1.2.2.1 ∈ Set.Ico (0 : ℝ) 1} := by
        have hEq : {p : StaircaseRegPt | p.1.1 = n - 1 ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
            p.1.2.2.1 ∈ Set.Ico (0 : ℝ) 1} =
            {p : StaircaseRegPt |
              p.1.1 = n - 1 ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1.2.2.1 < 1} := by
          ext p; exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c.2⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, ⟨p.1.2.2.2.1, c⟩⟩⟩
        rw [hEq]
        exact ((isOpen_discrete ({n - 1} : Set ℤ)).preimage regPt_cont_fst).inter
          ((isOpen_Ioo.preimage regPt_cont_x).inter (isOpen_Iio.preimage regPt_cont_y))
      exact h1.union h2)
    (isOpen_openRectC _ _ _ _)
    coord
    (fun p q hp hpq ↦ by
      rcases staircaseRegMk_eq_iff.mp hpq with heq | hsr | hsr
      · rw [Subtype.ext heq]
      · rcases hp with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
        · rcases generalizedStaircaseRel_iff.mp hsr with
            ⟨-, h0, -, -⟩ | ⟨-, -, hx1, -⟩ | ⟨hy1, hy0, -, hq1, hqx⟩
          · linarith [hx.1]
          · linarith [hx.1]
          · dsimp only [coord]
            rw [ite_eq_left h1, ite_eq_right (by omega : q.1.1 ≠ n), hy1, hy0, hqx]; simp
        · rcases generalizedStaircaseRel_iff.mp hsr with ⟨-, h0, -, -⟩ | ⟨hy1, -⟩ | ⟨hy1, -⟩ <;>
            linarith [hx.1, hy.2]
      · rcases hp with ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
        · rcases generalizedStaircaseRel_iff.mp hsr with
              ⟨-, -, h2, -⟩ | ⟨-, hy0, -⟩ | ⟨-, hy0, -⟩ <;>
            linarith [hx.2, hy.1]
        · rcases generalizedStaircaseRel_iff.mp hsr with
            ⟨-, -, h2, -⟩ | ⟨-, -, -, -, hqx⟩ | ⟨hy1, hy0, -, hq1, hqx⟩
          · linarith [hx.2]
          · linarith [hx.2, q.1.2.1.2.1]
          · dsimp only [coord]
            rw [ite_eq_right (by omega : p.1.1 ≠ n), ite_eq_left (by omega : q.1.1 = n), hy1, hy0,
              hqx]; simp)
    (fun p _ ↦ by
      by_cases hn : p.1.1 = n
      · have hmem : {q : StaircaseRegPt | q.1.1 = n} ∈ 𝓝 p :=
          ((isOpen_discrete ({n} : Set ℤ)).preimage regPt_cont_fst).mem_nhds hn
        have hc : Continuous (fun q : StaircaseRegPt ↦
            ((r ^ (2 * n - 2) * (q.1.2.1.1 - 1) : ℝ) : ℂ) +
              ((lambdaStepHeight lam n * (q.1.2.2.1 - 1) : ℝ) : ℂ) * Complex.I) :=
          (Complex.continuous_ofReal.comp (continuous_const.mul
            (regPt_cont_x.sub continuous_const))).add
            ((Complex.continuous_ofReal.comp (continuous_const.mul
              (regPt_cont_y.sub continuous_const))).mul continuous_const)
        exact (hc.continuousAt.congr (Filter.eventually_of_mem hmem fun q hq ↦ by
          dsimp only [coord]; rw [ite_eq_left (Set.mem_ofPred.mp hq)])).continuousWithinAt
      · have hmem : {q : StaircaseRegPt | q.1.1 ≠ n} ∈ 𝓝 p :=
          ((isOpen_discrete ({n}ᶜ : Set ℤ)).preimage regPt_cont_fst).mem_nhds hn
        have hc : Continuous (fun q : StaircaseRegPt ↦
            ((r ^ (2 * n - 2) * q.1.2.1.1 : ℝ) : ℂ) +
              ((lambdaStepHeight lam (n - 1) * q.1.2.2.1 : ℝ) : ℂ) * Complex.I) :=
          (Complex.continuous_ofReal.comp (continuous_const.mul regPt_cont_x)).add
            ((Complex.continuous_ofReal.comp (continuous_const.mul regPt_cont_y)).mul
              continuous_const)
        exact (hc.continuousAt.congr (Filter.eventually_of_mem hmem fun q hq ↦ by
          dsimp only [coord]; rw [ite_eq_right (Set.mem_ofPred.mp hq)])).continuousWithinAt)
    (fun p hp ↦ by
      have h2 : 0 < r ^ (2 * n - 2) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
      have hHn : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
      have hHn1 : 0 < lambdaStepHeight lam (n - 1) := lambdaStepHeight_pos hlam (n - 1)
      rcases hp with ⟨hn, hx, hy⟩ | ⟨hn, hx, hy⟩
      · dsimp only [coord]; rw [ite_eq_left hn]
        refine ⟨?_, ?_⟩
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact ⟨mul_pos h2 (by linarith [hx.1]), by nlinarith [hx.2]⟩
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          exact ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
      · dsimp only [coord]; rw [ite_eq_right (by omega : p.1.1 ≠ n)]
        refine ⟨?_, ?_⟩
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact ⟨mul_pos h2 hx.1, by nlinarith [hx.2]⟩
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          exact ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩)
    (fun z ↦ if z.im ≤ 0 then gBot z else gTop z)
    (Continuous.if_le
      (continuous_quotient_mk'.comp (continuous_const.prodMk (Continuous.prodMk
        (continuous_clampIcc (by norm_num) (continuous_const.add (continuous_subtype_val.comp
          (continuous_clampIcc (by norm_num) (Complex.continuous_re.div_const _)))))
        (continuous_clampIcc (by norm_num)
          (continuous_const.add (Complex.continuous_im.div_const _))))))
      (continuous_quotient_mk'.comp (continuous_const.prodMk (Continuous.prodMk
        (Continuous.subtype_mk (continuous_subtype_val.comp
          (continuous_clampIcc (by norm_num) (Complex.continuous_re.div_const _))) _)
        (continuous_clampIcc (by norm_num) (Complex.continuous_im.div_const _)))))
      Complex.continuous_im continuous_const
      fun z hz ↦ by
        dsimp only [gBot, gTop]; rw [hz]
        have hle1 : (clampIcc 0 1 (by norm_num) (z.re / r ^ (2 * n - 2))).1 ≤ 1 :=
          (clampIcc 0 1 (by norm_num) _).2.2
        have hge0 : 0 ≤ (clampIcc 0 1 (by norm_num) (z.re / r ^ (2 * n - 2))).1 :=
          (clampIcc 0 1 (by norm_num) _).2.1
        have h12 : 1 + (clampIcc 0 1 (by norm_num) (z.re / r ^ (2 * n - 2))).1 ∈
            Set.Icc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
        refine mk_rel (Or.inr (Or.inr ⟨by simp [clampIcc], by simp [clampIcc], ?_, rfl, ?_⟩))
        · rw [clampIcc_val_eq (by norm_num) h12]; linarith
        · rw [clampIcc_val_eq (by norm_num) h12]; ring)
    (fun z hz ↦ by
      have h2 : 0 < r ^ (2 * n - 2) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
      have hHn : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
      have hHn1 : 0 < lambdaStepHeight lam (n - 1) := lambdaStepHeight_pos hlam (n - 1)
      have hx01 : z.re / r ^ (2 * n - 2) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hz.1.1 h2, (div_lt_one h2).mpr hz.1.2⟩
      by_cases h0 : z.im ≤ 0
      · have hy : 1 + z.im / lambdaStepHeight lam n ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨by linarith [(lt_div_iff₀ hHn).mpr
                (by linarith [hz.2.1] : -1 * lambdaStepHeight lam n < z.im)],
            by linarith [div_nonpos_of_nonpos_of_nonneg h0 hHn.le]⟩
        have hx12 : 1 + z.re / r ^ (2 * n - 2) ∈ Set.Ioo (1 : ℝ) 2 :=
          ⟨by linarith [hx01.1], by linarith [hx01.2]⟩
        refine ⟨⟨(n, ⟨_, ⟨by linarith [hx12.1], hx12.2.le⟩⟩, ⟨_, ⟨hy.1.le, hy.2⟩⟩),
          fun ⟨hx, _⟩ ↦ by rcases hx with h | h | h <;> linarith [hx12.1, hx12.2]⟩,
          Or.inl ⟨rfl, hx12, hy⟩, ?_, ?_⟩
        · rw [ite_eq_left h0]; dsimp only [gBot]; congr 1
          refine spt_ext rfl ?_ ?_
          · rw [clampIcc_val_eq (by norm_num) (Set.Ioo_subset_Icc_self hx01),
              clampIcc_val_eq (by norm_num) ⟨by linarith [hx12.1], hx12.2.le⟩]
          · rw [clampIcc_val_eq (by norm_num) ⟨hy.1.le, hy.2⟩]
        · dsimp only [coord]; rw [ite_eq_left rfl]
          apply Complex.ext <;> simp [mul_div_cancel₀ _ h2.ne', mul_div_cancel₀ _ hHn.ne']
      · have hy : z.im / lambdaStepHeight lam (n - 1) ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos (lt_of_not_ge h0) hHn1, (div_lt_one hHn1).mpr hz.2.2⟩
        refine ⟨⟨(n - 1, ⟨_, ⟨hx01.1.le, by linarith [hx01.2]⟩⟩, ⟨_, Set.Ioo_subset_Icc_self hy⟩),
          fun ⟨hx, _⟩ ↦ by rcases hx with h | h | h <;> linarith [hx01.1, hx01.2]⟩,
          Or.inr ⟨rfl, hx01, ⟨hy.1.le, hy.2⟩⟩, ?_, ?_⟩
        · rw [ite_eq_right h0]; dsimp only [gTop]; congr 1
          refine spt_ext rfl ?_ ?_
          · rw [clampIcc_val_eq (by norm_num) (Set.Ioo_subset_Icc_self hx01)]
          · rw [clampIcc_val_eq (by norm_num) (Set.Ioo_subset_Icc_self hy)]
        · dsimp only [coord]; rw [ite_eq_right (by omega : n - 1 ≠ n)]
          apply Complex.ext <;> simp [mul_div_cancel₀ _ h2.ne', mul_div_cancel₀ _ hHn1.ne'])
    (fun p hp ↦ by
      have h2 : 0 < r ^ (2 * n - 2) := zpow_pos (lambdaStaircaseRoot_pos hlam) _
      have hHn : 0 < lambdaStepHeight lam n := lambdaStepHeight_pos hlam n
      have hHn1 : 0 < lambdaStepHeight lam (n - 1) := lambdaStepHeight_pos hlam (n - 1)
      rcases hp with ⟨hn, hx, hy⟩ | ⟨hn, hx, hy⟩
      · have hre : (coord p).re = r ^ (2 * n - 2) * (p.1.2.1.1 - 1) := by
          dsimp only [coord]; rw [ite_eq_left hn]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        have him : (coord p).im = lambdaStepHeight lam n * (p.1.2.2.1 - 1) := by
          dsimp only [coord]; rw [ite_eq_left hn]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        rw [ite_eq_left (by
          rw [him]; exact mul_nonpos_of_nonneg_of_nonpos hHn.le (sub_nonpos.mpr hy.2))]
        dsimp only [gBot]; congr 1
        refine spt_ext hn.symm ?_ ?_
        · have hxm : p.1.2.1.1 - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [hre, mul_div_cancel_left₀ _ h2.ne', clampIcc_val_eq (by norm_num) hxm,
            show 1 + (p.1.2.1.1 - 1) = p.1.2.1.1 by ring]
          exact clampIcc_val_eq (by norm_num) p.1.2.1.2
        · rw [him, mul_div_cancel_left₀ _ hHn.ne', show 1 + (p.1.2.2.1 - 1) = p.1.2.2.1 by ring]
          exact clampIcc_val_eq (by norm_num) p.1.2.2.2
      · have hre : (coord p).re = r ^ (2 * n - 2) * p.1.2.1.1 := by
          dsimp only [coord]; rw [ite_eq_right (by omega : p.1.1 ≠ n)]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        have him : (coord p).im = lambdaStepHeight lam (n - 1) * p.1.2.2.1 := by
          dsimp only [coord]; rw [ite_eq_right (by omega : p.1.1 ≠ n)]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        by_cases hy0 : p.1.2.2.1 = 0
        · rw [ite_eq_left (by rw [him, hy0]; simp)]
          dsimp only [gBot]
          have hx12 : 1 + p.1.2.1.1 ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          refine mk_rel (Or.inr (Or.inr ⟨?_, hy0, ?_, hn, ?_⟩))
          · rw [him, hy0]; simp [clampIcc]
          · rw [hre, mul_div_cancel_left₀ _ h2.ne',
              clampIcc_val_eq (by norm_num) (Set.Ioo_subset_Icc_self hx),
              clampIcc_val_eq (by norm_num) hx12]; linarith [hx.1]
          · rw [hre, mul_div_cancel_left₀ _ h2.ne',
              clampIcc_val_eq (by norm_num) (Set.Ioo_subset_Icc_self hx),
              clampIcc_val_eq (by norm_num) hx12]; ring
        · have hypos : 0 < p.1.2.2.1 := lt_of_le_of_ne hy.1 (Ne.symm hy0)
          rw [ite_eq_right (by rw [him]; exact not_le_of_gt (mul_pos hHn1 hypos))]
          dsimp only [gTop]; congr 1
          refine spt_ext hn.symm ?_ ?_
          · rw [hre, mul_div_cancel_left₀ _ h2.ne']
            exact clampIcc_val_eq (by norm_num) (Set.Ioo_subset_Icc_self hx)
          · rw [him, mul_div_cancel_left₀ _ hHn1.ne']
            exact clampIcc_val_eq (by norm_num) p.1.2.2.2)

theorem mem_lambdaChartHorizR_source_iff {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ)
    (p : StaircaseRegPt) :
    staircaseRegMk p ∈ (lambdaChartHorizR lam hlam n).source ↔
      (p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p.1.2.2.1 ∈ Set.Ioc (0 : ℝ) 1) ∨
      (p.1.1 = n - 1 ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1.2.2.1 ∈ Set.Ico (0 : ℝ) 1) := by
  dsimp only [lambdaChartHorizR]; exact mkStaircaseQuotChart_mem_source_iff p

theorem lambdaChartHorizR_apply_mk {lam : ℝ} (hlam : 2 ≤ lam) (n : ℤ) {p : StaircaseRegPt}
    (hp : (p.1.1 = n ∧ p.1.2.1.1 ∈ Set.Ioo (1 : ℝ) 2 ∧ p.1.2.2.1 ∈ Set.Ioc (0 : ℝ) 1) ∨
      (p.1.1 = n - 1 ∧ p.1.2.1.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.1.2.2.1 ∈ Set.Ico (0 : ℝ) 1)) :
    lambdaChartHorizR lam hlam n (staircaseRegMk p) =
      if p.1.1 = n then
        ((lambdaStaircaseRoot lam ^ (2 * n - 2) * (p.1.2.1.1 - 1) : ℝ) : ℂ) +
          ((lambdaStepHeight lam n * (p.1.2.2.1 - 1) : ℝ) : ℂ) * Complex.I
      else
        ((lambdaStaircaseRoot lam ^ (2 * n - 2) * p.1.2.1.1 : ℝ) : ℂ) +
          ((lambdaStepHeight lam (n - 1) * p.1.2.2.1 : ℝ) : ℂ) * Complex.I := by
  dsimp only [lambdaChartHorizR]; exact mkStaircaseQuotChart_apply_mk hp

/-- Indexed atlas family `ℤ × Fin 4 → OpenPartialHomeomorph InfiniteStaircaseRegular ℂ`. -/
@[expose] def lambdaChartIdx (lam : ℝ) (hlam : 2 ≤ lam) (i : ℤ × Fin 4) :
    OpenPartialHomeomorph InfiniteStaircaseRegular ℂ :=
  match i.2 with
  | 0 => lambdaChartInt lam hlam i.1
  | 1 => lambdaChartVert lam hlam i.1
  | 2 => lambdaChartHorizL lam hlam i.1
  | 3 => lambdaChartHorizR lam hlam i.1

/-- Every regular point of the infinite staircase belongs to one of the four chart families. -/
theorem exists_lambdaChartIdx_mem_source (lam : ℝ) (hlam : 2 ≤ lam)
    (q : InfiniteStaircaseRegular) :
    ∃ i : ℤ × Fin 4, q ∈ (lambdaChartIdx lam hlam i).source := by
  obtain ⟨p, rfl⟩ := staircaseRegMk_surjective q
  by_cases hy0 : p.1.2.2.1 = 0
  · have hne : p.1.2.1.1 ≠ 0 ∧ p.1.2.1.1 ≠ 1 ∧ p.1.2.1.1 ≠ 2 :=
      ⟨fun h ↦ p.2 ⟨.inl h, .inl hy0⟩, fun h ↦ p.2 ⟨.inr (.inl h), .inl hy0⟩,
        fun h ↦ p.2 ⟨.inr (.inr h), .inl hy0⟩⟩
    by_cases hx1 : p.1.2.1.1 < 1
    · refine ⟨(p.1.1 + 1, 3), ?_⟩
      change staircaseRegMk p ∈ (lambdaChartHorizR lam hlam (p.1.1 + 1)).source
      rw [mem_lambdaChartHorizR_source_iff]
      exact Or.inr ⟨by omega, ⟨lt_of_le_of_ne p.1.2.1.2.1 hne.1.symm, hx1⟩,
        ⟨by linarith, by linarith⟩⟩
    · refine ⟨(p.1.1 - 1, 2), ?_⟩
      change staircaseRegMk p ∈ (lambdaChartHorizL lam hlam (p.1.1 - 1)).source
      rw [mem_lambdaChartHorizL_source_iff]
      exact Or.inr ⟨by omega,
        ⟨lt_of_le_of_ne (not_lt.mp hx1) hne.2.1.symm, lt_of_le_of_ne p.1.2.1.2.2 hne.2.2⟩,
        ⟨by linarith, by linarith⟩⟩
  · by_cases hy1 : p.1.2.2.1 = 1
    · have hne : p.1.2.1.1 ≠ 0 ∧ p.1.2.1.1 ≠ 1 ∧ p.1.2.1.1 ≠ 2 :=
        ⟨fun h ↦ p.2 ⟨.inl h, .inr hy1⟩, fun h ↦ p.2 ⟨.inr (.inl h), .inr hy1⟩,
          fun h ↦ p.2 ⟨.inr (.inr h), .inr hy1⟩⟩
      by_cases hx1 : p.1.2.1.1 < 1
      · refine ⟨(p.1.1, 2), ?_⟩
        change staircaseRegMk p ∈ (lambdaChartHorizL lam hlam p.1.1).source
        rw [mem_lambdaChartHorizL_source_iff]
        exact Or.inl ⟨rfl, ⟨lt_of_le_of_ne p.1.2.1.2.1 hne.1.symm, hx1⟩,
          ⟨by linarith, by linarith⟩⟩
      · refine ⟨(p.1.1, 3), ?_⟩
        change staircaseRegMk p ∈ (lambdaChartHorizR lam hlam p.1.1).source
        rw [mem_lambdaChartHorizR_source_iff]
        exact Or.inl ⟨rfl,
          ⟨lt_of_le_of_ne (not_lt.mp hx1) hne.2.1.symm, lt_of_le_of_ne p.1.2.1.2.2 hne.2.2⟩,
          ⟨by linarith, by linarith⟩⟩
    · have hyIoo : p.1.2.2.1 ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne p.1.2.2.2.1 (Ne.symm hy0), lt_of_le_of_ne p.1.2.2.2.2 hy1⟩
      by_cases hx0 : p.1.2.1.1 = 0 ∨ p.1.2.1.1 = 2
      · refine ⟨(p.1.1, 1), ?_⟩
        change staircaseRegMk p ∈ (lambdaChartVert lam hlam p.1.1).source
        rw [mem_lambdaChartVert_source_iff]
        exact ⟨rfl, by rcases hx0 with h | h <;> linarith, hyIoo⟩
      · push Not at hx0
        refine ⟨(p.1.1, 0), ?_⟩
        change staircaseRegMk p ∈ (lambdaChartInt lam hlam p.1.1).source
        rw [mem_lambdaChartInt_source_iff]
        exact ⟨rfl, ⟨lt_of_le_of_ne p.1.2.1.2.1 (Ne.symm hx0.1), lt_of_le_of_ne p.1.2.1.2.2 hx0.2⟩,
          hyIoo⟩

end PaperLib.Dynamics
