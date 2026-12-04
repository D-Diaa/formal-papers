module

public import PaperLib.AlgebraicTopology.Spectra.SequentialSpectrum
public import PaperLib.KnotTheory.Khovanov.BurnsideCube

import Mathlib.Data.Fintype.BigOperators

/-!
# Little-Cubes Spatial Refinements and Box-Realization Spectra

This module builds the Lawson–Lipshitz–Sarkar little-cubes box-map realization and Vogt homotopy
colimit sequential spectrum `PaperLib.KhovanovHomotopy.boxRealizationSpectrum` on top of
`PaperLib.KnotTheory.Khovanov.BurnsideCube`.

## Main definitions

* `PaperLib.KhovanovHomotopy.SubBox`, `PaperLib.KhovanovHomotopy.BoxMap`,
  `PaperLib.KhovanovHomotopy.BoxMap.ofPos`: closed nondegenerate sub-boxes with affine rescaling,
  composition, and suspension, together with pairwise interior-disjoint box maps refining
  correspondence spans and an unconditional construction for `k ≥ 1`.
* `PaperLib.KhovanovHomotopy.StrictChain`, `PaperLib.KhovanovHomotopy.SpatialRefinement`,
  `PaperLib.KhovanovHomotopy.SpatialRefinement.suspend`: strictly descending cube chains and
  Vogt-coherent continuous families of box maps matched along
  `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.compSpanIso`.
* `PaperLib.KhovanovHomotopy.ConeChain`, `PaperLib.KhovanovHomotopy.HocolimRel`,
  `PaperLib.KhovanovHomotopy.hocolimSpace`, `PaperLib.KhovanovHomotopy.hocolimAdjointMap`,
  `PaperLib.KhovanovHomotopy.hocolimSpectrum`,
  `PaperLib.KhovanovHomotopy.boxRealizationSpectrum`: the Vogt homotopy colimit pointed space and
  sequential box-realization spectrum.
* `PaperLib.KhovanovHomotopy.oneEdgeTwoStateFunctor`,
  `PaperLib.KhovanovHomotopy.zeroCubeSingleStateFunctor`: explicit `1`-edge and `0`-cube Burnside
  cube functors used for non-degeneracy witnesses.

## Main results

* `PaperLib.KhovanovHomotopy.nonempty_spatialRefinement_of_le_one`: unconditional existence of a
  `k`-dimensional spatial refinement for cube dimension `n ≤ 1` and `k ≥ 1`.
* `PaperLib.KhovanovHomotopy.hocolimSpace_zeroCell_ne_basepoint`,
  `PaperLib.KhovanovHomotopy.hocolimSpace_oneCell_ne_basepoint`,
  `PaperLib.KhovanovHomotopy.hocolimSpace_oneCell_ne_of_ne`,
  `PaperLib.KhovanovHomotopy.hocolimSpace_zeroCell_ne_oneCell`: polynomial cell-separating
  invariants showing unconditionally under standard Lean axioms that
  `PaperLib.KhovanovHomotopy.hocolimSpace` never collapses incident `0`-cells or `1`-cells.
* `PaperLib.KhovanovHomotopy.boxRealizationSpectrum_oneEdgeTwoState_nondegenerate`,
  `PaperLib.KhovanovHomotopy.boxRealizationSpectrum_zeroCubeSingleState_nondegenerate`:
  unconditional non-degeneracy of `PaperLib.KhovanovHomotopy.boxRealizationSpectrum` on `1`-edge
  and `0`-cube Burnside cube functors.

## References

* R. Lipshitz and S. Sarkar, *A Khovanov stable homotopy type*, J. Amer. Math. Soc. 27 (2014),
  983–1042.
* T. Lawson, R. Lipshitz, and S. Sarkar, *Khovanov homotopy type, Burnside category and products*,
  Geom. Topol. 24 (2020), doi:10.2140/gt.2020.24.623.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Finset
open scoped unitInterval Topology

namespace PaperLib.KhovanovHomotopy

/-! ### 1. Little-Cubes Sub-Boxes -/

/-- A closed nondegenerate axis-aligned sub-box `∏ r, [lo r, hi r] ⊆ [0, 1]^k` in the
little-`k`-cubes operad (Lawson–Lipshitz–Sarkar 2020, §5.2). -/
@[ext]
structure SubBox (k : ℕ) : Type where
  /-- Lower endpoint in each coordinate. -/
  lo : Fin k → ℝ
  /-- Upper endpoint in each coordinate. -/
  hi : Fin k → ℝ
  /-- Lower endpoints are nonnegative. -/
  lo_nonneg : ∀ r, 0 ≤ lo r
  /-- Sub-boxes have strictly positive width in every coordinate. -/
  lo_lt_hi : ∀ r, lo r < hi r
  /-- Upper endpoints are at most `1`. -/
  hi_le_one : ∀ r, hi r ≤ 1

instance instTopologicalSpaceSubBox (k : ℕ) : TopologicalSpace (SubBox k) :=
  TopologicalSpace.induced (fun B : SubBox k ↦ (B.lo, B.hi)) inferInstance

/-- A map into `SubBox k` is continuous iff its `lo` and `hi` endpoint maps are continuous. -/
theorem SubBox.continuous_iff {X : Type*} [TopologicalSpace X] {k : ℕ} (f : X → SubBox k) :
    Continuous f ↔ Continuous (fun x ↦ (f x).lo) ∧ Continuous (fun x ↦ (f x).hi) := by
  rw [continuous_induced_rng, continuous_prodMk]; rfl

/-- Interior-disjointness of two sub-boxes in `[0, 1]^k`. -/
def SubBox.Disjoint {k : ℕ} (B₁ B₂ : SubBox k) : Prop :=
  ∃ r : Fin k, B₁.hi r ≤ B₂.lo r ∨ B₂.hi r ≤ B₁.lo r

/-- Characterization of `SubBox.Disjoint`. -/
theorem SubBox.disjoint_iff {k : ℕ} (B₁ B₂ : SubBox k) :
    B₁.Disjoint B₂ ↔ ∃ r : Fin k, B₁.hi r ≤ B₂.lo r ∨ B₂.hi r ≤ B₁.lo r := Iff.rfl

/-- Closed membership `v ∈ ∏ r, [B.lo r, B.hi r]` for a point `v : Fin k → I`. -/
def SubBox.Mem {k : ℕ} (B : SubBox k) (v : Fin k → unitInterval) : Prop :=
  ∀ r : Fin k, B.lo r ≤ (v r : ℝ) ∧ (v r : ℝ) ≤ B.hi r

/-- Affine composition of sub-boxes `B₁ ∘ B₂`, embedding `B₂` inside `B₁`. -/
def SubBox.comp {k : ℕ} (B₁ B₂ : SubBox k) : SubBox k where
  lo r := B₁.lo r + (B₁.hi r - B₁.lo r) * B₂.lo r
  hi r := B₁.lo r + (B₁.hi r - B₁.lo r) * B₂.hi r
  lo_nonneg r := by
    have h1 := B₁.lo_nonneg r
    have h2 := B₁.lo_lt_hi r
    have h3 := B₂.lo_nonneg r
    nlinarith
  lo_lt_hi r := by
    have h1 := B₁.lo_lt_hi r
    have h2 := B₂.lo_lt_hi r
    nlinarith
  hi_le_one r := by
    have h1 := B₁.lo_lt_hi r
    have h2 := B₁.hi_le_one r
    have h3 := B₂.hi_le_one r
    nlinarith

/-- Lower endpoint of `B₁.comp B₂`. -/
@[simp] lemma SubBox.comp_lo {k : ℕ} (B₁ B₂ : SubBox k) (r : Fin k) :
    (B₁.comp B₂).lo r = B₁.lo r + (B₁.hi r - B₁.lo r) * B₂.lo r := by rfl

/-- Upper endpoint of `B₁.comp B₂`. -/
@[simp] lemma SubBox.comp_hi {k : ℕ} (B₁ B₂ : SubBox k) (r : Fin k) :
    (B₁.comp B₂).hi r = B₁.lo r + (B₁.hi r - B₁.lo r) * B₂.hi r := by rfl

/-- Suspension of a `k`-dimensional sub-box, prepending the full interval `[0, 1]` at index `0`. -/
def SubBox.suspend {k : ℕ} (B : SubBox k) : SubBox (k + 1) where
  lo := Fin.cons 0 B.lo
  hi := Fin.cons 1 B.hi
  lo_nonneg r := Fin.cases (le_refl 0) B.lo_nonneg r
  lo_lt_hi r := Fin.cases (by norm_num : (0 : ℝ) < 1) B.lo_lt_hi r
  hi_le_one r := Fin.cases (le_refl 1) B.hi_le_one r

/-- Lower endpoint of `B.suspend` at index `0`. -/
@[simp] lemma SubBox.suspend_lo_zero {k : ℕ} (B : SubBox k) :
    B.suspend.lo 0 = 0 := by rfl

/-- Lower endpoint of `B.suspend` at `r.succ`. -/
@[simp] lemma SubBox.suspend_lo_succ {k : ℕ} (B : SubBox k) (r : Fin k) :
    B.suspend.lo r.succ = B.lo r := by rfl

/-- Upper endpoint of `B.suspend` at index `0`. -/
@[simp] lemma SubBox.suspend_hi_zero {k : ℕ} (B : SubBox k) :
    B.suspend.hi 0 = 1 := by rfl

/-- Upper endpoint of `B.suspend` at `r.succ`. -/
@[simp] lemma SubBox.suspend_hi_succ {k : ℕ} (B : SubBox k) (r : Fin k) :
    B.suspend.hi r.succ = B.hi r := by rfl

/-- Iterated `d`-fold suspension `SubBox k → SubBox (k + d)`. -/
def SubBox.iterSuspend {k : ℕ} : (d : ℕ) → SubBox k → SubBox (k + d)
  | 0, B => B
  | d + 1, B => (B.iterSuspend d).suspend

/-- Zero-fold suspension is the identity on `SubBox k`. -/
@[simp] lemma SubBox.iterSuspend_zero {k : ℕ} (B : SubBox k) :
    B.iterSuspend 0 = B := by rfl

/-- Successor step of `SubBox.iterSuspend`. -/
@[simp] lemma SubBox.iterSuspend_succ {k : ℕ} (d : ℕ) (B : SubBox k) :
    B.iterSuspend (d + 1) = (B.iterSuspend d).suspend := by rfl

/-- Clamped affine rescaling `v ↦ ((v r - lo r) / (hi r - lo r))_{[0, 1]}` collapsing the exterior
and boundary of `B` into `∂[0, 1]^k`. -/
def SubBox.rescale {k : ℕ} (B : SubBox k) (v : Fin k → unitInterval) : Fin k → unitInterval :=
  fun r ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (((v r : ℝ) - B.lo r) / (B.hi r - B.lo r))

lemma SubBox.suspend_comp {k : ℕ} (B₁ B₂ : SubBox k) :
    (B₁.comp B₂).suspend = B₁.suspend.comp B₂.suspend := by
  ext r
  · refine Fin.cases ?_ (fun j ↦ ?_) r
    · simp [SubBox.suspend, SubBox.comp]
    · simp [SubBox.suspend, SubBox.comp]
  · refine Fin.cases ?_ (fun j ↦ ?_) r
    · simp [SubBox.suspend, SubBox.comp]
    · simp [SubBox.suspend, SubBox.comp]

lemma SubBox.disjoint_suspend {k : ℕ} {B₁ B₂ : SubBox k} (h : B₁.Disjoint B₂) :
    B₁.suspend.Disjoint B₂.suspend := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r.succ, by simpa [SubBox.suspend] using hr⟩

lemma SubBox.mem_suspend_cons_iff {k : ℕ} (B : SubBox k) (t : unitInterval)
    (v : Fin k → unitInterval) :
    B.suspend.Mem (Fin.cons t v) ↔ B.Mem v := by
  constructor
  · intro h r
    simpa [SubBox.suspend] using h r.succ
  · intro h r
    refine Fin.cases ?_ (fun j ↦ ?_) r
    · simp [SubBox.suspend, t.2.1, t.2.2]
    · simpa [SubBox.suspend] using h j

lemma SubBox.rescale_suspend_cons {k : ℕ} (B : SubBox k) (t : unitInterval)
    (v : Fin k → unitInterval) :
    B.suspend.rescale (Fin.cons t v) = Fin.cons t (B.rescale v) := by
  funext r
  refine Fin.cases ?_ (fun j ↦ ?_) r
  · apply Subtype.ext
    simp [SubBox.rescale, SubBox.suspend, Set.projIcc_of_mem zero_le_one t.2]
  · simp [SubBox.rescale, SubBox.suspend]

lemma SubBox.continuous_suspend (k : ℕ) : Continuous (SubBox.suspend (k := k)) := by
  rw [continuous_induced_rng]
  change Continuous fun B : SubBox k ↦
    (@Fin.cons k (fun _ ↦ ℝ) 0 B.lo, @Fin.cons k (fun _ ↦ ℝ) 1 B.hi)
  have hbase : Continuous fun B : SubBox k ↦ (B.lo, B.hi) := continuous_induced_dom
  refine (continuous_pi fun r ↦ ?_).prodMk (continuous_pi fun r ↦ ?_)
  · exact @Fin.cases k
      (fun r ↦ Continuous fun B : SubBox k ↦ @Fin.cons k (fun _ ↦ ℝ) 0 B.lo r)
      continuous_const
      (fun j ↦ (continuous_apply j).comp (continuous_fst.comp hbase)) r
  · exact @Fin.cases k
      (fun r ↦ Continuous fun B : SubBox k ↦ @Fin.cons k (fun _ ↦ ℝ) 1 B.hi r)
      continuous_const
      (fun j ↦ (continuous_apply j).comp (continuous_snd.comp hbase)) r

lemma SubBox.rescale_eq_zero_of_le_lo {k : ℕ} (B : SubBox k) (v : Fin k → unitInterval)
    {r : Fin k} (hr : (v r : ℝ) ≤ B.lo r) : B.rescale v r = 0 := by
  apply Subtype.ext
  have hpos : 0 < B.hi r - B.lo r := sub_pos.mpr (B.lo_lt_hi r)
  have hle : ((v r : ℝ) - B.lo r) / (B.hi r - B.lo r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hpos.le
  simp [SubBox.rescale, Set.projIcc_of_le_left zero_le_one hle]

lemma SubBox.rescale_eq_one_of_hi_le {k : ℕ} (B : SubBox k) (v : Fin k → unitInterval)
    {r : Fin k} (hr : B.hi r ≤ (v r : ℝ)) : B.rescale v r = 1 := by
  apply Subtype.ext
  have hpos : 0 < B.hi r - B.lo r := sub_pos.mpr (B.lo_lt_hi r)
  have hge : 1 ≤ ((v r : ℝ) - B.lo r) / (B.hi r - B.lo r) := by
    rw [le_div_iff₀ hpos, one_mul]
    linarith
  simp [SubBox.rescale, Set.projIcc_of_right_le zero_le_one hge]

/-! ### 2. Little-Cubes Box Maps -/

/-- A `k`-dimensional **box map** refining a finite correspondence span `P : X ⟶ Y`: a family of
sub-boxes `B_a ⊆ [0, 1]^k` (`a : P.apex`) whose fibers over every source point `x ∈ X` are pairwise
interior-disjoint (Lawson–Lipshitz–Sarkar 2020, Def. 5.1). -/
@[ext]
structure BoxMap (k : ℕ) {X Y : BurnsideTwoCat} (P : X ⟶ Y) : Type where
  /-- Sub-box assigned to each span apex element. -/
  box : P.apex → SubBox k
  /-- Sub-boxes sharing the same source point are pairwise interior-disjoint. -/
  disjoint : ∀ a₁ a₂ : P.apex, a₁ ≠ a₂ → P.src a₁ = P.src a₂ → (box a₁).Disjoint (box a₂)

instance instTopologicalSpaceBoxMap (k : ℕ) {X Y : BurnsideTwoCat} (P : X ⟶ Y) :
    TopologicalSpace (BoxMap k P) :=
  TopologicalSpace.induced BoxMap.box inferInstance

/-- A map into `BoxMap k P` is continuous iff every apex coordinate `a ↦ (f x).box a` is
continuous. -/
theorem BoxMap.continuous_iff {T : Type*} [TopologicalSpace T] {k : ℕ} {X Y : BurnsideTwoCat}
    {P : X ⟶ Y} (f : T → BoxMap k P) :
    Continuous f ↔ ∀ a : P.apex, Continuous (fun t ↦ (f t).box a) := by
  rw [continuous_induced_rng, continuous_pi_iff]; rfl

/-- Composition of box maps along fiber-product composition of correspondence spans. -/
def BoxMap.comp {k : ℕ} {X Y Z : BurnsideTwoCat} {P : X ⟶ Y} {Q : Y ⟶ Z}
    (Φ : BoxMap k P) (Ψ : BoxMap k Q) : BoxMap k (P ≫ Q) where
  box pq := (Φ.box pq.1.1).comp (Ψ.box pq.1.2)
  disjoint pq₁ pq₂ hne hsrc := by
    by_cases ha : pq₁.1.1 = pq₂.1.1
    · have hb : pq₁.1.2 ≠ pq₂.1.2 := fun hb ↦ hne (Subtype.ext (Prod.ext ha hb))
      have hsrcQ : Q.src pq₁.1.2 = Q.src pq₂.1.2 := by
        rw [← pq₁.2, ← pq₂.2, ha]
      obtain ⟨r, hr⟩ := Ψ.disjoint pq₁.1.2 pq₂.1.2 hb hsrcQ
      refine ⟨r, ?_⟩
      have hpos : 0 < (Φ.box pq₁.1.1).hi r - (Φ.box pq₁.1.1).lo r :=
        sub_pos.mpr ((Φ.box pq₁.1.1).lo_lt_hi r)
      rcases hr with hle | hle
      · left
        change (Φ.box pq₁.1.1).lo r + _ ≤ (Φ.box pq₂.1.1).lo r + _
        rw [← ha]
        nlinarith
      · right
        change (Φ.box pq₂.1.1).lo r + _ ≤ (Φ.box pq₁.1.1).lo r + _
        rw [← ha]
        nlinarith
    · obtain ⟨r, hr⟩ := Φ.disjoint pq₁.1.1 pq₂.1.1 ha hsrc
      refine ⟨r, ?_⟩
      have h1a := (Φ.box pq₁.1.1).lo_lt_hi r
      have h2a := (Φ.box pq₂.1.1).lo_lt_hi r
      have h1b := (Ψ.box pq₁.1.2).hi_le_one r
      have h1c := (Ψ.box pq₁.1.2).lo_nonneg r
      have h2b := (Ψ.box pq₂.1.2).hi_le_one r
      have h2c := (Ψ.box pq₂.1.2).lo_nonneg r
      rcases hr with hle | hle
      · left
        change (Φ.box pq₁.1.1).lo r + ((Φ.box pq₁.1.1).hi r - (Φ.box pq₁.1.1).lo r) *
            (Ψ.box pq₁.1.2).hi r ≤
          (Φ.box pq₂.1.1).lo r + ((Φ.box pq₂.1.1).hi r - (Φ.box pq₂.1.1).lo r) *
            (Ψ.box pq₂.1.2).lo r
        nlinarith
      · right
        change (Φ.box pq₂.1.1).lo r + ((Φ.box pq₂.1.1).hi r - (Φ.box pq₂.1.1).lo r) *
            (Ψ.box pq₂.1.2).hi r ≤
          (Φ.box pq₁.1.1).lo r + ((Φ.box pq₁.1.1).hi r - (Φ.box pq₁.1.1).lo r) *
            (Ψ.box pq₁.1.2).lo r
        nlinarith

/-- Box evaluation of `BoxMap.comp`. -/
@[simp] lemma BoxMap.comp_box {k : ℕ} {X Y Z : BurnsideTwoCat} {P : X ⟶ Y} {Q : Y ⟶ Z}
    (Φ : BoxMap k P) (Ψ : BoxMap k Q) (pq : (P ≫ Q).apex) :
    (Φ.comp Ψ).box pq = (Φ.box pq.1.1).comp (Ψ.box pq.1.2) := by rfl

/-- Reindexing a box map along a span `2`-isomorphism `α : P ≅ Q`. -/
def BoxMap.transport {k : ℕ} {X Y : BurnsideTwoCat} {P Q : X ⟶ Y}
    (α : P ≅ Q) (Φ : BoxMap k P) : BoxMap k Q where
  box b := Φ.box (α.inv.map b)
  disjoint b₁ b₂ hne hsrc := by
    refine Φ.disjoint (α.inv.map b₁) (α.inv.map b₂) ?_ ?_
    · intro heq
      have h := congrArg α.hom.map heq
      have h1 : α.hom.map (α.inv.map b₁) = b₁ :=
        congrFun (congrArg BurnsideSpanHom.map α.inv_hom_id) b₁
      have h2 : α.hom.map (α.inv.map b₂) = b₂ :=
        congrFun (congrArg BurnsideSpanHom.map α.inv_hom_id) b₂
      exact hne (h1.symm.trans (h.trans h2))
    · rw [α.inv.comm_src b₁, α.inv.comm_src b₂, hsrc]

/-- Box evaluation of `BoxMap.transport`. -/
@[simp] lemma BoxMap.transport_box {k : ℕ} {X Y : BurnsideTwoCat} {P Q : X ⟶ Y}
    (α : P ≅ Q) (Φ : BoxMap k P) (b : Q.apex) :
    (Φ.transport α).box b = Φ.box (α.inv.map b) := by rfl

/-- Suspension of a box map `BoxMap k P → BoxMap (k + 1) P`. -/
def BoxMap.suspend {k : ℕ} {X Y : BurnsideTwoCat} {P : X ⟶ Y} (Φ : BoxMap k P) :
    BoxMap (k + 1) P where
  box a := (Φ.box a).suspend
  disjoint a₁ a₂ hne hsrc := SubBox.disjoint_suspend (Φ.disjoint a₁ a₂ hne hsrc)

/-- Iterated `d`-fold suspension `BoxMap k P → BoxMap (k + d) P`. -/
def BoxMap.iterSuspend {k : ℕ} {X Y : BurnsideTwoCat} {P : X ⟶ Y} :
    (d : ℕ) → BoxMap k P → BoxMap (k + d) P
  | 0, Φ => Φ
  | d + 1, Φ => (Φ.iterSuspend d).suspend

lemma BoxMap.suspend_comp {k : ℕ} {X Y Z : BurnsideTwoCat} {P : X ⟶ Y} {Q : Y ⟶ Z}
    (Φ : BoxMap k P) (Ψ : BoxMap k Q) :
    (Φ.comp Ψ).suspend = Φ.suspend.comp Ψ.suspend :=
  BoxMap.ext (funext fun pq ↦ SubBox.suspend_comp (Φ.box pq.1.1) (Ψ.box pq.1.2))

lemma BoxMap.suspend_transport {k : ℕ} {X Y : BurnsideTwoCat} {P Q : X ⟶ Y}
    (α : P ≅ Q) (Φ : BoxMap k P) :
    (Φ.transport α).suspend = Φ.suspend.transport α :=
  BoxMap.ext (funext fun _ ↦ rfl)

lemma BoxMap.continuous_suspend (k : ℕ) {X Y : BurnsideTwoCat} (P : X ⟶ Y) :
    Continuous (BoxMap.suspend (k := k) (P := P)) := by
  rw [continuous_induced_rng]
  exact continuous_pi fun a ↦
    (SubBox.continuous_suspend k).comp ((continuous_apply a).comp continuous_induced_dom)

/-- Unconditional construction of a `k`-dimensional box map for any finite correspondence span
`P : X ⟶ Y` whenever `1 ≤ k`, slicing coordinate `0` into `|P.apex|` equal interior-disjoint
subintervals. -/
def BoxMap.ofPos {k : ℕ} (hk : 1 ≤ k) {X Y : BurnsideTwoCat} (P : X ⟶ Y) : BoxMap k P := by
  classical
  let _ : Fintype P.apex := Fintype.ofFinite P.apex
  let e : P.apex ≃ Fin (Fintype.card P.apex) := Fintype.equivFin P.apex
  let N : ℕ := Fintype.card P.apex
  refine
    { box := fun a ↦
        let i : ℕ := (e a).1
        have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le i) (e a).2
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        { lo := fun r ↦ if r.1 = 0 then (i : ℝ) / N else 0
          hi := fun r ↦ if r.1 = 0 then ((i + 1 : ℕ) : ℝ) / N else 1
          lo_nonneg := fun r ↦ by
            split_ifs
            · positivity
            · exact le_refl 0
          lo_lt_hi := fun r ↦ by
            split_ifs
            · rw [div_lt_div_iff_of_pos_right hNpos]
              exact_mod_cast Nat.lt_succ_self i
            · norm_num
          hi_le_one := fun r ↦ by
            split_ifs
            · rw [div_le_one hNpos]
              exact_mod_cast Nat.succ_le_of_lt (e a).2
            · exact le_refl 1 }
      disjoint := fun a₁ a₂ hne _ ↦ by
        refine ⟨⟨0, hk⟩, ?_⟩
        have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le (e a₁).1) (e a₁).2
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hne' : (e a₁).1 ≠ (e a₂).1 := fun h ↦ hne (e.injective (Fin.ext h))
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · left
          simp only [↓reduceIte]
          rw [div_le_div_iff_of_pos_right hNpos]
          exact_mod_cast Nat.succ_le_of_lt hlt
        · right
          simp only [↓reduceIte]
          rw [div_le_div_iff_of_pos_right hNpos]
          exact_mod_cast Nat.succ_le_of_lt hgt }

/-! ### 3. Strict Chains and Homotopy-Coherent Spatial Refinements -/

/-- A strictly descending chain `U_0 ⊃ U_1 ⊃ ... ⊃ U_r` (`r = len ≥ 1`) in `Finset (Fin n)`. -/
structure StrictChain (n : ℕ) : Type where
  /-- Number of strict inclusion steps (`≥ 1`). -/
  len : ℕ
  /-- Positivity of `len`. -/
  len_pos : 0 < len
  /-- Strictly descending sequence of cube vertices. -/
  vert : Fin (len + 1) → Finset (Fin n)
  /-- Strict antitone property `j₁ < j₂ → vert j₂ ⊂ vert j₁`. -/
  strictAnti : StrictAnti vert

/-- Starting (largest) vertex of a `StrictChain`. -/
@[expose]
def StrictChain.head {n : ℕ} (c : StrictChain n) : Finset (Fin n) := c.vert 0

/-- Ending (smallest) vertex of a `StrictChain`. -/
@[expose]
def StrictChain.last {n : ℕ} (c : StrictChain n) : Finset (Fin n) := c.vert (Fin.last c.len)

lemma StrictChain.last_ssubset_head {n : ℕ} (c : StrictChain n) : c.last ⊂ c.head :=
  c.strictAnti (by exact c.len_pos)

/-- Omit interior vertex `i + 1` (`i : Fin (c.len - 1)`) from `c : StrictChain n`. -/
@[expose]
def StrictChain.omit {n : ℕ} (c : StrictChain n) (i : Fin (c.len - 1)) : StrictChain n where
  len := c.len - 1
  len_pos := by have := i.2; omega
  vert j := c.vert (if j.1 ≤ i.1 then ⟨j.1, by have := i.2; omega⟩
    else ⟨j.1 + 1, by have := j.2; have := i.2; omega⟩)
  strictAnti j₁ j₂ h := by
    refine c.strictAnti ?_
    split_ifs <;> simp only [Fin.mk_lt_mk] <;> omega

lemma StrictChain.omit_head {n : ℕ} (c : StrictChain n) (i : Fin (c.len - 1)) :
    (c.omit i).head = c.head := by
  change c.vert (if (0 : Fin (c.len - 1 + 1)).1 ≤ i.1 then ⟨0, by have := i.2; omega⟩
    else ⟨0 + 1, by have := i.2; omega⟩) = c.vert 0
  have h0 : (0 : Fin (c.len - 1 + 1)).1 ≤ i.1 := Nat.zero_le _
  simp only [h0, ↓reduceIte]
  rfl

lemma StrictChain.omit_last {n : ℕ} (c : StrictChain n) (i : Fin (c.len - 1)) :
    (c.omit i).last = c.last := by
  change c.vert (if (Fin.last (c.len - 1)).1 ≤ i.1 then
      ⟨(Fin.last (c.len - 1)).1, by have := i.2; omega⟩
    else ⟨(Fin.last (c.len - 1)).1 + 1, by have := i.2; omega⟩) = c.vert (Fin.last c.len)
  have hnot : ¬ (Fin.last (c.len - 1)).1 ≤ i.1 := by
    have := i.2; dsimp [Fin.last]; omega
  simp only [hnot, ↓reduceIte]
  congr 1
  apply Fin.ext
  have := i.2; dsimp [Fin.last]; omega

/-- Prefix chain `U_0 ⊃ ... ⊃ U_{i+1}` of `c : StrictChain n` at interior index `i`. -/
@[expose]
def StrictChain.splitPrefix {n : ℕ} (c : StrictChain n) (i : Fin (c.len - 1)) :
    StrictChain n where
  len := i.1 + 1
  len_pos := Nat.succ_pos i.1
  vert j := c.vert ⟨j.1, by have := j.2; have := i.2; omega⟩
  strictAnti j₁ j₂ h := c.strictAnti h

/-- Suffix chain `U_{i+1} ⊃ ... ⊃ U_r` of `c : StrictChain n` at interior index `i`. -/
@[expose]
def StrictChain.splitSuffix {n : ℕ} (c : StrictChain n) (i : Fin (c.len - 1)) :
    StrictChain n where
  len := c.len - (i.1 + 1)
  len_pos := by have := i.2; omega
  vert j := c.vert ⟨i.1 + 1 + j.1, by have := j.2; have := i.2; omega⟩
  strictAnti j₁ j₂ h := c.strictAnti (by change i.1 + 1 + j₁.1 < i.1 + 1 + j₂.1; omega)

/-- Omit coordinate `i` from a parameter tuple `t : Fin m → I`. -/
@[expose]
def omitCoord {m : ℕ} (i : Fin m) (t : Fin m → unitInterval) : Fin (m - 1) → unitInterval :=
  fun j ↦ if j.1 < i.1 then t ⟨j.1, by have := j.2; have := i.2; omega⟩
    else t ⟨j.1 + 1, by have := j.2; have := i.2; omega⟩

/-- Take the first `i` coordinates of `t : Fin m → I`. -/
@[expose]
def prefixCoord {m : ℕ} (i : Fin m) (t : Fin m → unitInterval) : Fin i.1 → unitInterval :=
  fun j ↦ t ⟨j.1, lt_trans j.2 i.2⟩

/-- Take the coordinates strictly after `i` in `t : Fin m → I`. -/
@[expose]
def suffixCoord {m : ℕ} (i : Fin m) (t : Fin m → unitInterval) :
    Fin (m - 1 - i.1) → unitInterval :=
  fun j ↦ t ⟨i.1 + 1 + j.1, by have := j.2; have := i.2; omega⟩

/-- Transport a `k`-dimensional box map along endpoints equality `(S₁, T₁) = (S₂, T₂)`. -/
@[expose]
def BoxMap.castEndpoints {n k : ℕ} {F : BurnsideCubeFunctor n}
    {S₁ S₂ T₁ T₂ : Finset (Fin n)} (hS : S₁ = S₂) (hT : T₁ = T₂)
    {h₁ : S₁ ⊂ T₁} {h₂ : S₂ ⊂ T₂} (Φ : BoxMap k (F.spanOfStrict h₁)) :
    BoxMap k (F.spanOfStrict h₂) := by
  subst hS; subst hT; exact Φ

lemma BoxMap.castEndpoints_suspend {n k : ℕ} {F : BurnsideCubeFunctor n}
    {S₁ S₂ T₁ T₂ : Finset (Fin n)} (hS : S₁ = S₂) (hT : T₁ = T₂)
    {h₁ : S₁ ⊂ T₁} {h₂ : S₂ ⊂ T₂} (Φ : BoxMap k (F.spanOfStrict h₁)) :
    (Φ.castEndpoints hS hT (h₂ := h₂)).suspend = Φ.suspend.castEndpoints hS hT (h₂ := h₂) := by
  subst hS; subst hT; rfl

/-- A **`k`-dimensional homotopy-coherent spatial refinement** of `F : BurnsideCubeFunctor n`
(Lawson–Lipshitz–Sarkar 2020, Def. 5.17): a continuous family of `k`-dimensional box maps on every
strict chain `c : StrictChain n` obeying the Vogt face relations at `t i = 1` (vertex omission) and
`t i = 0` (box-map composition matched via `F.compSpanIso`). -/
structure SpatialRefinement {n : ℕ} (F : BurnsideCubeFunctor n) (k : ℕ) : Type where
  /-- Continuous family of `k`-dimensional box maps refining `F.spanOfStrict` along chain `c`. -/
  boxes (c : StrictChain n) :
    C(Fin (c.len - 1) → unitInterval, BoxMap k (F.spanOfStrict c.last_ssubset_head))
  /-- Vogt `t i = 1` face identity: omitting interior vertex `i + 1`. -/
  boxes_eq_one (c : StrictChain n) (i : Fin (c.len - 1))
      (t : Fin (c.len - 1) → unitInterval) (ht : t i = 1) :
      boxes c t = (boxes (c.omit i) (omitCoord i t)).castEndpoints
        (c.omit_last i) (c.omit_head i)
  /-- Vogt `t i = 0` face identity: splitting into composed box maps matched via `F.compSpanIso`. -/
  boxes_eq_zero (c : StrictChain n) (i : Fin (c.len - 1))
      (t : Fin (c.len - 1) → unitInterval) (ht : t i = 0) :
      boxes c t =
        (((boxes (c.splitPrefix i) (prefixCoord i t)).castEndpoints
            (show (c.splitPrefix i).last = c.vert ⟨i.1 + 1, by have := i.2; omega⟩ from rfl)
            (show (c.splitPrefix i).head = c.head from rfl)
            (h₂ := c.strictAnti (show (0 : Fin (c.len + 1)) < ⟨i.1 + 1, by have := i.2; omega⟩
              from Nat.succ_pos i.1))).comp
          ((boxes (c.splitSuffix i) (fun j ↦ suffixCoord i t (Fin.cast (by
              change (c.len - (i.1 + 1)) - 1 = c.len - 1 - 1 - i.1; have := i.2; omega)
            j))).castEndpoints
            (show (c.splitSuffix i).last = c.last from by
              dsimp [StrictChain.splitSuffix, StrictChain.last]
              congr 1; apply Fin.ext; dsimp [Fin.last]; have := i.2; omega)
            (show (c.splitSuffix i).head = c.vert ⟨i.1 + 1, by have := i.2; omega⟩ from rfl)
            (h₂ := c.strictAnti (show (⟨i.1 + 1, by have := i.2; omega⟩ : Fin (c.len + 1)) <
              Fin.last c.len from by simp [Fin.lt_def, Fin.last]; have := i.2; omega)))).transport
          (F.compSpanIso
            (c.strictAnti (show (⟨i.1 + 1, by have := i.2; omega⟩ : Fin (c.len + 1)) <
              Fin.last c.len from by simp [Fin.lt_def, Fin.last]; have := i.2; omega))
            (c.strictAnti (show (0 : Fin (c.len + 1)) < ⟨i.1 + 1, by have := i.2; omega⟩
              from Nat.succ_pos i.1)))

/-- Suspend a spatial refinement `SpatialRefinement F k → SpatialRefinement F (k + 1)` by
suspending every sub-box in every chain family. -/
@[expose]
def SpatialRefinement.suspend {n k : ℕ} {F : BurnsideCubeFunctor n}
    (R : SpatialRefinement F k) : SpatialRefinement F (k + 1) where
  boxes c :=
    { toFun := fun t ↦ (R.boxes c t).suspend
      continuous_toFun := (BoxMap.continuous_suspend k _).comp (R.boxes c).continuous }
  boxes_eq_one c i t ht := by
    change (R.boxes c t).suspend = _
    rw [R.boxes_eq_one c i t ht, BoxMap.castEndpoints_suspend]
    rfl
  boxes_eq_zero c i t ht := by
    change (R.boxes c t).suspend = _
    rw [R.boxes_eq_zero c i t ht]
    refine (BoxMap.suspend_transport _ _).trans ?_
    refine congrArg (BoxMap.transport _) ?_
    refine (BoxMap.suspend_comp _ _).trans ?_
    exact congrArg₂ BoxMap.comp (BoxMap.castEndpoints_suspend _ _ _)
      (BoxMap.castEndpoints_suspend _ _ _)

/-- Iterated `d`-fold suspension `SpatialRefinement F k → SpatialRefinement F (k + d)`. -/
@[expose]
def SpatialRefinement.iterSuspend {n k : ℕ} {F : BurnsideCubeFunctor n} :
    (d : ℕ) → SpatialRefinement F k → SpatialRefinement F (k + d)
  | 0, R => R
  | d + 1, R => (R.iterSuspend d).suspend

/-- Unconditional existence of a `k`-dimensional spatial refinement for any Burnside cube functor
of cube dimension `n ≤ 1` and any box dimension `k ≥ 1`. -/
theorem nonempty_spatialRefinement_of_le_one {n : ℕ} (hn : n ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (F : BurnsideCubeFunctor n) : Nonempty (SpatialRefinement F k) := by
  have hlen : ∀ c : StrictChain n, c.len = 1 := fun c ↦ by
    by_contra hne
    have h2 : 2 ≤ c.len := by have := c.len_pos; omega
    have c1 := Finset.card_lt_card (c.strictAnti (show (⟨0, by omega⟩ : Fin (c.len + 1)) <
      ⟨1, by omega⟩ from by simp [Fin.lt_def]))
    have c2 := Finset.card_lt_card (c.strictAnti (show (⟨1, by omega⟩ : Fin (c.len + 1)) <
      ⟨2, by omega⟩ from by simp [Fin.lt_def]))
    have c3 := Finset.card_le_univ (c.vert ⟨0, by omega⟩)
    rw [Fintype.card_fin] at c3
    omega
  exact ⟨{
    boxes := fun c ↦ ContinuousMap.const _ (BoxMap.ofPos hk (F.spanOfStrict c.last_ssubset_head))
    boxes_eq_one := fun c i _ _ ↦ by exfalso; have := hlen c; have := i.2; omega
    boxes_eq_zero := fun c i _ _ ↦ by exfalso; have := hlen c; have := i.2; omega }⟩

/-! ### 4. Vogt Homotopy Colimit Space and Box Realization Spectrum -/

/-- Discrete topological wrapper equipping finite Burnside vertex sets with `⊥` topology. -/
structure DiscreteVertex (α : Type*) : Type _ where
  /-- Wrapped element of `α`. -/
  val : α

instance instTopDiscreteVertex (α : Type*) : TopologicalSpace (DiscreteVertex α) := ⊥

instance instDiscreteTopDiscreteVertex (α : Type*) : DiscreteTopology (DiscreteVertex α) := ⟨rfl⟩

/-- A strict chain in the cone-extended opposite cube poset `(2̲^n)ᵒᵖ_+` starting at a cube vertex
`vert 0` and optionally ending at the terminal cone object `*` (allowed whenever the last cube
vertex is nonempty). -/
structure ConeChain (n : ℕ) : Type where
  /-- Number of strict inclusion steps inside `Finset (Fin n)`. -/
  vlen : ℕ
  /-- Strictly descending sequence of cube vertices. -/
  vert : Fin (vlen + 1) → Finset (Fin n)
  /-- Strict antitone property. -/
  strictAnti : StrictAnti vert
  /-- Whether the chain appends the terminal arrow `vert (Fin.last vlen) → *`. -/
  toCone : Bool
  /-- Only nonempty subsets admit an arrow to the cone object `*`. -/
  last_ne_empty : toCone = true → vert (Fin.last vlen) ≠ ∅

/-- Total number of arrows in `c : ConeChain n`. -/
@[expose]
def ConeChain.arrowLen {n : ℕ} (c : ConeChain n) : ℕ :=
  c.vlen + if c.toCone then 1 else 0

/-- Starting (largest) vertex of `c : ConeChain n`. -/
@[expose]
def ConeChain.head {n : ℕ} (c : ConeChain n) : Finset (Fin n) := c.vert 0

/-- Drop the final object of `c : ConeChain n` when `0 < c.arrowLen`. -/
@[expose]
def ConeChain.dropLast {n : ℕ} (c : ConeChain n) (h : 0 < c.arrowLen) : ConeChain n :=
  if hC : c.toCone = true then
    { vlen := c.vlen
      vert := c.vert
      strictAnti := c.strictAnti
      toCone := false
      last_ne_empty := by simp }
  else
    { vlen := c.vlen - 1
      vert := fun j ↦ c.vert ⟨j.1, by
        have h' : c.toCone = false := Bool.eq_false_iff.mpr hC
        have hv : 0 < c.vlen := by
          dsimp [ConeChain.arrowLen] at h
          rw [h'] at h
          simpa using h
        omega⟩
      strictAnti := fun j₁ j₂ hlt ↦ c.strictAnti hlt
      toCone := false
      last_ne_empty := by simp }

lemma ConeChain.dropLast_head {n : ℕ} (c : ConeChain n) (h : 0 < c.arrowLen) :
    (c.dropLast h).head = c.head := by
  unfold ConeChain.dropLast
  by_cases hC : c.toCone = true
  · rw [dite_eq_left hC]; rfl
  · rw [dite_eq_right hC]; rfl

lemma ConeChain.dropLast_arrowLen {n : ℕ} (c : ConeChain n) (h : 0 < c.arrowLen) :
    (c.dropLast h).arrowLen = c.arrowLen - 1 := by
  by_cases hC : c.toCone = true <;> simp [ConeChain.dropLast, ConeChain.arrowLen, hC]

/-- Omit an intermediate vertex `vert (i + 1)` when `i.1 + 1 < c.arrowLen`. -/
@[expose]
def ConeChain.omitMid {n : ℕ} (c : ConeChain n) (i : Fin c.arrowLen)
    (hi : i.1 + 1 < c.arrowLen) : ConeChain n :=
  have hvpos : 0 < c.vlen := by
    dsimp [ConeChain.arrowLen] at hi
    by_cases hC : c.toCone = true <;> simp [hC] at hi <;> omega
  { vlen := c.vlen - 1
    vert := fun j ↦ c.vert (if j.1 ≤ i.1 then ⟨j.1, by have := j.2; omega⟩
      else ⟨j.1 + 1, by have := j.2; omega⟩)
    strictAnti := fun j₁ j₂ hlt ↦ by
      refine c.strictAnti ?_
      split_ifs <;> simp only [Fin.mk_lt_mk] <;> omega
    toCone := c.toCone
    last_ne_empty := fun hC ↦ by
      have hne := c.last_ne_empty hC
      intro hemp
      have hidx : (if (Fin.last (c.vlen - 1)).1 ≤ i.1 then
          ⟨(Fin.last (c.vlen - 1)).1, by omega⟩
        else ⟨(Fin.last (c.vlen - 1)).1 + 1, by omega⟩ : Fin (c.vlen + 1)) ≤
          Fin.last c.vlen := Fin.le_last _
      rcases eq_or_lt_of_le hidx with heq | hlt
      · exact hne (heq ▸ hemp)
      · have hss : c.vert (Fin.last c.vlen) ⊂ c.vert _ := c.strictAnti hlt
        rw [hemp] at hss
        exact Finset.not_ssubset_empty _ hss }

lemma ConeChain.omitMid_head {n : ℕ} (c : ConeChain n) (i : Fin c.arrowLen)
    (hi : i.1 + 1 < c.arrowLen) : (c.omitMid i hi).head = c.head := by
  change c.vert (if (0 : Fin (c.vlen - 1 + 1)).1 ≤ i.1 then ⟨0, _⟩ else ⟨0 + 1, _⟩) = c.vert 0
  have h0 : (0 : Fin (c.vlen - 1 + 1)).1 ≤ i.1 := Nat.zero_le _
  simp only [h0, ↓reduceIte]
  rfl

lemma ConeChain.omitMid_arrowLen {n : ℕ} (c : ConeChain n) (i : Fin c.arrowLen)
    (hi : i.1 + 1 < c.arrowLen) : (c.omitMid i hi).arrowLen = c.arrowLen - 1 := by
  dsimp [ConeChain.omitMid, ConeChain.arrowLen] at hi ⊢
  split_ifs at hi ⊢ <;> omega

/-- Strict prefix chain `U_0 ⊃ ... ⊃ U_{i+1}` extracted from `c : ConeChain n` when `i < c.vlen`. -/
@[expose]
def ConeChain.splitPrefix {n : ℕ} (c : ConeChain n) (i : Fin c.arrowLen) (hi : i.1 < c.vlen) :
    StrictChain n where
  len := i.1 + 1
  len_pos := Nat.succ_pos i.1
  vert j := c.vert ⟨j.1, by have := j.2; omega⟩
  strictAnti j₁ j₂ h := c.strictAnti h

/-- Suffix cone chain starting at `U_{i+1}` extracted from `c : ConeChain n` when `i < c.vlen`. -/
@[expose]
def ConeChain.splitSuffix {n : ℕ} (c : ConeChain n) (i : Fin c.arrowLen) (hi : i.1 < c.vlen) :
    ConeChain n where
  vlen := c.vlen - (i.1 + 1)
  vert j := c.vert ⟨i.1 + 1 + j.1, by have := j.2; omega⟩
  strictAnti j₁ j₂ h := c.strictAnti (by change i.1 + 1 + j₁.1 < i.1 + 1 + j₂.1; omega)
  toCone := c.toCone
  last_ne_empty hC := by
    have hidx : (⟨i.1 + 1 + (c.vlen - (i.1 + 1)), by omega⟩ : Fin (c.vlen + 1)) =
        Fin.last c.vlen := Fin.ext (by dsimp [Fin.last]; omega)
    change c.vert ⟨i.1 + 1 + (c.vlen - (i.1 + 1)), by omega⟩ ≠ ∅
    rw [hidx]
    exact c.last_ne_empty hC

lemma ConeChain.splitSuffix_arrowLen {n : ℕ} (c : ConeChain n) (i : Fin c.arrowLen)
    (hi : i.1 < c.vlen) : (c.splitSuffix i hi).arrowLen = c.arrowLen - (i.1 + 1) := by
  dsimp [ConeChain.splitSuffix, ConeChain.arrowLen]
  split_ifs <;> omega

/-- Unquotiented cell coordinates `(c, x, s, v)` for the Vogt homotopy colimit of a `k`-dimensional
spatial refinement of `F : BurnsideCubeFunctor n`. -/
abbrev HocolimRaw {n : ℕ} (F : BurnsideCubeFunctor n) (k : ℕ) : Type :=
  Unit ⊕ Σ c : ConeChain n,
    DiscreteVertex (F.obj (OrderDual.toDual c.head)).carrier ×
      (Fin c.arrowLen → unitInterval) × (Fin k → unitInterval)

/-- Exact Vogt homotopy colimit gluing relation (Vogt 1973; Lawson–Lipshitz–Sarkar 2020,
Def. 5.11 & 5.20) on `HocolimRaw F k` for a spatial refinement `R : SpatialRefinement F k`.
Cells are attached solely along disjoint sub-box embeddings `R.boxes`, with no unconstrained
projection collapse. -/
inductive HocolimRel {n k : ℕ} {F : BurnsideCubeFunctor n} (R : SpatialRefinement F k) :
    HocolimRaw F k → HocolimRaw F k → Prop
  | boxBoundary (c : ConeChain n) (x : DiscreteVertex (F.obj (OrderDual.toDual c.head)).carrier)
      (s : Fin c.arrowLen → unitInterval) (v : Fin k → unitInterval)
      (j : Fin k) (hj : v j = 0 ∨ v j = 1) :
      HocolimRel R (.inr ⟨c, x, s, v⟩) (.inl ())
  | coneApex (c : ConeChain n) (hC : c.toCone = true)
      (x : DiscreteVertex (F.obj (OrderDual.toDual c.head)).carrier)
      (s : Fin c.arrowLen → unitInterval) (v : Fin k → unitInterval)
      (hs : s ⟨c.vlen, by dsimp [ConeChain.arrowLen]; simp [hC]⟩ = 0) :
      HocolimRel R (.inr ⟨c, x, s, v⟩) (.inl ())
  | omitLast (c : ConeChain n) (hpos : 0 < c.arrowLen)
      (x : DiscreteVertex (F.obj (OrderDual.toDual c.head)).carrier)
      (s : Fin c.arrowLen → unitInterval) (v : Fin k → unitInterval)
      (hs : s ⟨c.arrowLen - 1, by omega⟩ = 1) :
      HocolimRel R (.inr ⟨c, x, s, v⟩)
        (.inr ⟨c.dropLast hpos, ⟨(c.dropLast_head hpos).symm ▸ x.val⟩,
          fun j ↦ s ⟨j.1, by have := j.2; have := c.dropLast_arrowLen hpos; omega⟩, v⟩)
  | omitMid (c : ConeChain n) (i : Fin c.arrowLen) (hi : i.1 + 1 < c.arrowLen)
      (x : DiscreteVertex (F.obj (OrderDual.toDual c.head)).carrier)
      (s : Fin c.arrowLen → unitInterval) (v : Fin k → unitInterval)
      (hs : s i = 1) :
      HocolimRel R (.inr ⟨c, x, s, v⟩)
        (.inr ⟨c.omitMid i hi, ⟨(c.omitMid_head i hi).symm ▸ x.val⟩,
          fun j ↦ omitCoord i s (Fin.cast (c.omitMid_arrowLen i hi) j), v⟩)
  | evalAtZero_mem (c : ConeChain n) (i : Fin c.arrowLen) (hi : i.1 < c.vlen)
      (x : DiscreteVertex (F.obj (OrderDual.toDual c.head)).carrier)
      (s : Fin c.arrowLen → unitInterval) (v : Fin k → unitInterval)
      (hs : s i = 0)
      (a : (F.spanOfStrict (c.splitPrefix i hi).last_ssubset_head).apex)
      (hsrc : (F.spanOfStrict (c.splitPrefix i hi).last_ssubset_head).src a = x.val)
      (hmem : ((R.boxes (c.splitPrefix i hi) (prefixCoord i s)).box a).Mem v) :
      HocolimRel R (.inr ⟨c, x, s, v⟩)
        (.inr ⟨c.splitSuffix i hi,
          ⟨(F.spanOfStrict (c.splitPrefix i hi).last_ssubset_head).tgt a⟩,
          fun j ↦ s ⟨i.1 + 1 + j.1, by
            have := j.2; have := c.splitSuffix_arrowLen i hi; omega⟩,
          ((R.boxes (c.splitPrefix i hi) (prefixCoord i s)).box a).rescale v⟩)
  | evalAtZero_notMem (c : ConeChain n) (i : Fin c.arrowLen) (hi : i.1 < c.vlen)
      (x : DiscreteVertex (F.obj (OrderDual.toDual c.head)).carrier)
      (s : Fin c.arrowLen → unitInterval) (v : Fin k → unitInterval)
      (hs : s i = 0)
      (hnot : ∀ a : (F.spanOfStrict (c.splitPrefix i hi).last_ssubset_head).apex,
        (F.spanOfStrict (c.splitPrefix i hi).last_ssubset_head).src a = x.val →
        ¬ ((R.boxes (c.splitPrefix i hi) (prefixCoord i s)).box a).Mem v) :
      HocolimRel R (.inr ⟨c, x, s, v⟩) (.inl ())

/-- Pointed Vogt homotopy colimit space `hocolim(R^+)` of a spatial refinement `R`. -/
@[expose]
def hocolimSpace {n k : ℕ} {F : BurnsideCubeFunctor n} (R : SpatialRefinement F k) :
    TauCeti.BasedTopologicalSpace.{0} where
  carrier := Quot (HocolimRel R)
  basepoint := Quot.mk _ (.inl ())

/-- Unquotiented loop evaluation `HocolimRaw F k → Path basepoint basepoint` into
`hocolimSpace R.suspend`. -/
def rawHocolimLoop {n k : ℕ} {F : BurnsideCubeFunctor n} (R : SpatialRefinement F k) :
    HocolimRaw F k →
      Path (Quot.mk (HocolimRel R.suspend) (.inl ()))
        (Quot.mk (HocolimRel R.suspend) (.inl ()))
  | .inl () => Path.refl _
  | .inr c =>
    { toFun := fun t ↦
        Quot.mk (HocolimRel R.suspend) (.inr ⟨c.1, c.2.1, c.2.2.1, Fin.cons t c.2.2.2⟩)
      continuous_toFun := by
        refine continuous_quot_mk.comp (continuous_inr.comp (continuous_sigmaMk.comp ?_))
        refine continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun j ↦ ?_))
        exact Fin.cases continuous_id (fun _ ↦ continuous_const) j
      source' := Quot.sound (HocolimRel.boxBoundary c.1 c.2.1 c.2.2.1
        (Fin.cons 0 c.2.2.2) 0 (Or.inl rfl))
      target' := Quot.sound (HocolimRel.boxBoundary c.1 c.2.1 c.2.2.1
        (Fin.cons 1 c.2.2.2) 0 (Or.inr rfl)) }

lemma continuous_rawHocolimLoop {n k : ℕ} {F : BurnsideCubeFunctor n}
    (R : SpatialRefinement F k) : Continuous (rawHocolimLoop R) := by
  refine continuous_sum_dom.mpr
    ⟨by change Continuous fun _ : Unit ↦ Path.refl _; exact continuous_const, ?_⟩
  rw [continuous_sigma_iff]
  intro c
  refine Path.continuous_uncurry_iff.mp ?_
  change Continuous fun p : (DiscreteVertex (F.obj (OrderDual.toDual c.head)).carrier ×
      (Fin c.arrowLen → unitInterval) × (Fin k → unitInterval)) × unitInterval ↦
    Quot.mk (HocolimRel R.suspend) (.inr ⟨c, p.1.1, p.1.2.1, Fin.cons p.2 p.1.2.2⟩)
  refine continuous_quot_mk.comp (continuous_inr.comp (continuous_sigmaMk.comp ?_))
  refine (continuous_fst.comp continuous_fst).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_pi fun j ↦ ?_))
  exact Fin.cases continuous_snd
    (fun r ↦ (continuous_apply r).comp (continuous_snd.comp (continuous_snd.comp continuous_fst))) j

/-- Pointed continuous adjoint structure map `hocolimSpace R ⟶ Ω (hocolimSpace R.suspend)`. -/
def hocolimAdjointMap {n k : ℕ} {F : BurnsideCubeFunctor n} (R : SpatialRefinement F k) :
    hocolimSpace R ⟶
      PaperLib.BasedTopologicalSpace.loopFunctor.obj (hocolimSpace R.suspend) where
  toContinuousMap :=
    { toFun := Quot.lift (rawHocolimLoop R) (by
        intro a b hab
        cases hab with
        | boxBoundary c x s v j hj =>
          apply Path.ext; ext t
          exact Quot.sound (HocolimRel.boxBoundary c x s (Fin.cons t v) j.succ hj)
        | coneApex c hC x s v hs =>
          apply Path.ext; ext t
          exact Quot.sound (HocolimRel.coneApex c hC x s (Fin.cons t v) hs)
        | omitLast c hpos x s v hs =>
          apply Path.ext; ext t
          exact Quot.sound (HocolimRel.omitLast c hpos x s (Fin.cons t v) hs)
        | omitMid c i hi x s v hs =>
          apply Path.ext; ext t
          exact Quot.sound (HocolimRel.omitMid c i hi x s (Fin.cons t v) hs)
        | evalAtZero_mem c i hi x s v hs a hsrc hmem =>
          apply Path.ext; ext t
          have hmem' : ((R.suspend.boxes (c.splitPrefix i hi) (prefixCoord i s)).box a).Mem
              (Fin.cons t v) := (SubBox.mem_suspend_cons_iff _ t v).mpr hmem
          have hresc := SubBox.rescale_suspend_cons
            ((R.boxes (c.splitPrefix i hi) (prefixCoord i s)).box a) t v
          have hq := Quot.sound (HocolimRel.evalAtZero_mem (R := R.suspend) c i hi x s
            (Fin.cons t v) hs a hsrc hmem')
          change Quot.mk (HocolimRel R.suspend) _ = Quot.mk (HocolimRel R.suspend) _
          rw [← hresc]
          exact hq
        | evalAtZero_notMem c i hi x s v hs hnot =>
          apply Path.ext; ext t
          exact Quot.sound (HocolimRel.evalAtZero_notMem (R := R.suspend) c i hi x s
            (Fin.cons t v) hs fun a hsrc hmem ↦
              hnot a hsrc ((SubBox.mem_suspend_cons_iff _ t v).mp hmem)))
      continuous_toFun := continuous_quot_lift _ (continuous_rawHocolimLoop R) }
  map_basepoint := rfl

/-- Pointed trivial `PUnit` space used below the realization threshold `shift + k`. -/
def trivialBasedSpace : TauCeti.BasedTopologicalSpace.{0} where
  carrier := PUnit
  basepoint := ()

/-- Sequential spectrum `Σ^{-shift-k} Σ^∞ hocolim(R^+)` associated to a `k`-dimensional spatial
refinement `R` of `F : BurnsideCubeFunctor n` and negative-crossing shift `shift : ℕ`. -/
def hocolimSpectrum {n k : ℕ} {F : BurnsideCubeFunctor n} (R : SpatialRefinement F k)
    (shift : ℕ) : PaperLib.TopSequentialSpectrum.{0} where
  level m :=
    if m < shift + k then trivialBasedSpace
    else hocolimSpace (R.iterSuspend (m - (shift + k)))
  adjointStructureMap m :=
    if hm : m < shift + k then
      { toContinuousMap := ContinuousMap.const _ (Path.refl _)
        map_basepoint := rfl }
    else
      have hm1 : ¬ (m + 1 < shift + k) := by omega
      have hdiff : m + 1 - (shift + k) = (m - (shift + k)) + 1 := by omega
      eqToHom (by simp [hm]) ≫
        hocolimAdjointMap (R.iterSuspend (m - (shift + k))) ≫
        PaperLib.BasedTopologicalSpace.loopFunctor.map
          (eqToHom (by
            simp only [hm1, ↓reduceIte]
            rw [hdiff]
            rfl))

/-- **Spatial Box Realization Spectrum** `‖F‖[-shift]` in `PaperLib.TopSequentialSpectrum.{0}`
(Lipshitz–Sarkar 2014, §5; Lawson–Lipshitz–Sarkar 2020, §5.2–5.3): whenever `F` admits an
`(n + 2)`-dimensional homotopy-coherent spatial refinement (guaranteed for every `3`-cube coherent
Burnside cube functor by LLS 2020, Prop. 5.22), `boxRealizationSpectrum F shift` is its Vogt
homotopy-colimit sequential spectrum `hocolimSpectrum`. -/
def boxRealizationSpectrum {n : ℕ} (F : BurnsideCubeFunctor n) (shift : ℕ) :
    PaperLib.TopSequentialSpectrum.{0} := by
  classical
  exact if h : Nonempty (SpatialRefinement F (n + 2)) then
    hocolimSpectrum (Classical.choice h) shift
  else
    { level := fun _ ↦ trivialBasedSpace
      adjointStructureMap := fun _ ↦
        { toContinuousMap := ContinuousMap.const _ (Path.refl _)
          map_basepoint := rfl } }

/-- For every `m ≥ shift + k`, the `m`-th space of `hocolimSpectrum R shift` is
`hocolimSpace (R.iterSuspend (m - (shift + k)))`. -/
theorem hocolimSpectrum_level_of_ge {n k : ℕ} {F : BurnsideCubeFunctor n}
    (R : SpatialRefinement F k) (shift m : ℕ) (hm : shift + k ≤ m) :
    (hocolimSpectrum R shift).level m =
      hocolimSpace (R.iterSuspend (m - (shift + k))) := by
  have hnotlt : ¬ (m < shift + k) := by omega
  simp [hocolimSpectrum, hnotlt]

/-- Whenever `F` admits an `(n + 2)`-dimensional spatial refinement,
`boxRealizationSpectrum F shift` equals `hocolimSpectrum (Classical.choice h) shift`. -/
theorem boxRealizationSpectrum_eq_hocolimSpectrum_of_nonempty {n : ℕ}
    (F : BurnsideCubeFunctor n) (shift : ℕ) (h : Nonempty (SpatialRefinement F (n + 2))) :
    boxRealizationSpectrum F shift = hocolimSpectrum (Classical.choice h) shift := by
  unfold boxRealizationSpectrum
  simp [h]

/-! ### 5. Unconditional Non-Degenerate `0`-Cube and `1`-Edge Burnside Realization Witnesses -/

/-- Smooth-like polynomial bump `∏ j, v_j (1 - v_j)` vanishing identically on `∂[0, 1]^k` and
strictly positive at the cube center `(1/2, ..., 1/2)`. -/
def cubeBump {k : ℕ} (v : Fin k → unitInterval) : ℝ :=
  ∏ j : Fin k, (v j : ℝ) * (1 - (v j : ℝ))

/-- Center point `(1/2, ..., 1/2) ∈ [0, 1]^k`. -/
def cubeCenter (k : ℕ) : Fin k → unitInterval :=
  fun _ ↦ ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩

lemma cubeBump_eq_zero_of_boundary {k : ℕ} (v : Fin k → unitInterval)
    {j : Fin k} (hj : v j = 0 ∨ v j = 1) : cubeBump v = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rcases hj with h0 | h1
  · simp [h0]
  · simp [h1]

lemma cubeBump_center_pos (k : ℕ) : 0 < cubeBump (cubeCenter k) := by
  unfold cubeBump cubeCenter
  refine Finset.prod_pos fun _ _ ↦ by norm_num

private lemma subBox_rescale_boundary_of_boundary {k : ℕ} (B : SubBox k)
    (v : Fin k → unitInterval) (_hmem : B.Mem v) {j : Fin k} (hj : v j = 0 ∨ v j = 1) :
    B.rescale v j = 0 ∨ B.rescale v j = 1 := by
  have hlo := B.lo_nonneg j
  have hhi := B.hi_le_one j
  rcases hj with h0 | h1
  · left
    exact B.rescale_eq_zero_of_le_lo v (by rw [h0]; simpa using hlo)
  · right
    exact B.rescale_eq_one_of_hi_le v (by rw [h1]; simpa using hhi)

private lemma subBox_rescale_cubeBump_eq_of_disjoint {k : ℕ} {B₁ B₂ : SubBox k}
    (hdisj : B₁.Disjoint B₂) {v : Fin k → unitInterval} (h1 : B₁.Mem v) (h2 : B₂.Mem v) :
    cubeBump (B₁.rescale v) = 0 ∧ cubeBump (B₂.rescale v) = 0 := by
  obtain ⟨r, hle | hle⟩ := hdisj
  · have hvr : (v r : ℝ) = B₁.hi r ∧ (v r : ℝ) = B₂.lo r := by
      have := (h1 r).2; have := (h2 r).1; constructor <;> linarith
    exact ⟨cubeBump_eq_zero_of_boundary _ (Or.inr (B₁.rescale_eq_one_of_hi_le v hvr.1.ge)),
      cubeBump_eq_zero_of_boundary _ (Or.inl (B₂.rescale_eq_zero_of_le_lo v hvr.2.le))⟩
  · have hvr : (v r : ℝ) = B₂.hi r ∧ (v r : ℝ) = B₁.lo r := by
      have := (h2 r).2; have := (h1 r).1; constructor <;> linarith
    exact ⟨cubeBump_eq_zero_of_boundary _ (Or.inl (B₁.rescale_eq_zero_of_le_lo v hvr.2.le)),
      cubeBump_eq_zero_of_boundary _ (Or.inr (B₂.rescale_eq_one_of_hi_le v hvr.1.ge))⟩

/-- Length-`0` cone chain resting at a single vertex `S : Finset (Fin n)`. -/
@[expose]
def ConeChain.vertex {n : ℕ} (S : Finset (Fin n)) : ConeChain n where
  vlen := 0
  vert _ := S
  strictAnti j₁ j₂ h := by omega
  toCone := false
  last_ne_empty := by simp

private lemma coneChain_one_vlen_le_one (c : ConeChain 1) : c.vlen ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have c1 := Finset.card_lt_card (c.strictAnti (show (⟨0, by omega⟩ : Fin (c.vlen + 1)) <
    ⟨1, by omega⟩ from by simp [Fin.lt_def]))
  have c2 := Finset.card_lt_card (c.strictAnti (show (⟨1, by omega⟩ : Fin (c.vlen + 1)) <
    ⟨2, by omega⟩ from by simp [Fin.lt_def]))
  have c3 := Finset.card_le_univ (c.vert ⟨0, by omega⟩)
  rw [Fintype.card_fin] at c3
  omega

private lemma coneChain_one_vlen_eq_zero_of_toCone (c : ConeChain 1) (hC : c.toCone = true) :
    c.vlen = 0 := by
  have hle := coneChain_one_vlen_le_one c
  by_contra hne
  have hv1 : c.vlen = 1 := by omega
  have hlt := Finset.card_lt_card (c.strictAnti
    (show (⟨0, by omega⟩ : Fin (c.vlen + 1)) < Fin.last c.vlen from by
      simp [Fin.lt_def, Fin.last, hv1]))
  have hle0 := Finset.card_le_univ (c.vert ⟨0, by omega⟩)
  rw [Fintype.card_fin] at hle0
  have hemp : c.vert (Fin.last c.vlen) = ∅ := Finset.card_eq_zero.mp (by omega)
  exact c.last_ne_empty hC hemp

private lemma coneChain_one_arrowLen_le_one (c : ConeChain 1) : c.arrowLen ≤ 1 := by
  dsimp [ConeChain.arrowLen]
  cases hC : c.toCone
  · simp [coneChain_one_vlen_le_one c]
  · simp [coneChain_one_vlen_eq_zero_of_toCone c hC]

private lemma finset_fin1_eq_singleton_of_ne_empty {S : Finset (Fin 1)} (h : S ≠ ∅) :
    S = ({0} : Finset (Fin 1)) := by
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr h
  have hx0 : x = 0 := Subsingleton.elim x 0
  subst hx0
  ext y
  have hy : y = 0 := Subsingleton.elim y 0
  subst hy
  simp [hx]

private lemma coneChain_one_head_last_of_vlen_pos (c : ConeChain 1) (hv : 0 < c.vlen) :
    c.vlen = 1 ∧ c.head = ({0} : Finset (Fin 1)) ∧ c.vert (Fin.last c.vlen) = ∅ := by
  have hv1 : c.vlen = 1 := by have := coneChain_one_vlen_le_one c; omega
  have hlt := Finset.card_lt_card (c.strictAnti
    (show (⟨0, by omega⟩ : Fin (c.vlen + 1)) < Fin.last c.vlen from by
      simp [Fin.lt_def, Fin.last, hv1]))
  have hle0 := Finset.card_le_univ (c.vert ⟨0, by omega⟩)
  rw [Fintype.card_fin] at hle0
  have hhead_ne : c.head ≠ ∅ := by
    intro hemp
    have : #c.head = 0 := by rw [hemp]; rfl
    change #(c.vert ⟨0, by omega⟩) = 0 at this
    omega
  exact ⟨hv1, finset_fin1_eq_singleton_of_ne_empty hhead_ne, Finset.card_eq_zero.mp (by omega)⟩

/-- Cell-separating invariant on `hocolimSpace R` (`n = 1`) detecting each `{0}`-cell `x₀` even
when `x₀` is incident to covering edges. -/
private def oneCellBumpRaw {k : ℕ} {F : BurnsideCubeFunctor 1}
    (x₀ : (F.obj (OrderDual.toDual ({0} : Finset (Fin 1)))).carrier) : HocolimRaw F k → ℝ
  | .inl () => 0
  | .inr ⟨c, x, s, v⟩ => by
    classical
    exact if h : c.head = ({0} : Finset (Fin 1)) then
      if (h ▸ x.val) = x₀ then
        (if hl : 0 < c.arrowLen then (s ⟨0, hl⟩ : ℝ) else 1) * cubeBump v
      else 0
    else 0

private def oneCellBump {k : ℕ} {F : BurnsideCubeFunctor 1} (R : SpatialRefinement F k)
    (x₀ : (F.obj (OrderDual.toDual ({0} : Finset (Fin 1)))).carrier) :
    (hocolimSpace R).carrier → ℝ :=
  Quot.lift (oneCellBumpRaw x₀) (by
    intro a b hab
    cases hab with
    | boxBoundary c x s v j hj =>
      dsimp [oneCellBumpRaw]
      simp [cubeBump_eq_zero_of_boundary v hj]
    | coneApex c hC x s v hs =>
      have hv0 : c.vlen = 0 := coneChain_one_vlen_eq_zero_of_toCone c hC
      have hal : c.arrowLen = 1 := by dsimp [ConeChain.arrowLen]; simp [hC, hv0]
      have hs0 : s ⟨0, by omega⟩ = 0 := by convert hs using 2; exact Fin.ext hv0.symm
      dsimp [oneCellBumpRaw]
      split_ifs with h1 h2 h3
      · simp [hs0]
      · omega
      · rfl
      · rfl
    | omitLast c hpos x s v hs =>
      have hal : c.arrowLen = 1 := by have := coneChain_one_arrowLen_le_one c; omega
      have hal' : (c.dropLast hpos).arrowLen = 0 := by rw [c.dropLast_arrowLen hpos, hal]
      have hs1 : s ⟨0, hpos⟩ = 1 := by convert hs using 2; exact Fin.ext (by omega)
      have hh : (c.dropLast hpos).head = c.head := c.dropLast_head hpos
      dsimp [oneCellBumpRaw]
      by_cases h1 : c.head = ({0} : Finset (Fin 1))
      · have h1' : (c.dropLast hpos).head = ({0} : Finset (Fin 1)) := hh.trans h1
        have htr : (h1' ▸ (hh.symm ▸ x.val)) = (h1 ▸ x.val) := by
          have hcast : ∀ {A B C : Finset (Fin 1)} (p : A = B) (q : B = C)
              (v : (F.obj (OrderDual.toDual A)).carrier),
              q ▸ (p ▸ v) = (p.trans q) ▸ v := by
            intro _ _ _ p q _; subst p; subst q; rfl
          exact hcast hh.symm h1' x.val
        simp only [h1, h1', ↓reduceDIte, hpos, hal', lt_self_iff_false, hs1,
          Set.Icc.coe_one]
        rw [htr]
      · have h1' : (c.dropLast hpos).head ≠ ({0} : Finset (Fin 1)) := by rw [hh]; exact h1
        simp only [h1, h1', ↓reduceDIte]
    | omitMid c i hi _ _ _ _ =>
      exfalso; have := coneChain_one_arrowLen_le_one c; omega
    | evalAtZero_mem c i hi x s v hs a hsrc hmem =>
      have ⟨hv1, hhead, hlast⟩ := coneChain_one_head_last_of_vlen_pos c (by omega)
      have hi0 : i.1 = 0 := by omega
      have hs0 : s ⟨0, by omega⟩ = 0 := by convert hs using 2; exact Fin.ext hi0.symm
      have hsuf_head : (c.splitSuffix i hi).head = ∅ := by
        dsimp [ConeChain.splitSuffix, ConeChain.head]
        convert hlast using 2
        exact Fin.ext (by dsimp [Fin.last]; omega)
      have hne : (∅ : Finset (Fin 1)) ≠ {0} := by decide
      dsimp [oneCellBumpRaw]
      simp [hsuf_head, hne, hhead, hs0, show 0 < c.arrowLen from by
        dsimp [ConeChain.arrowLen]; omega]
    | evalAtZero_notMem c i hi x s v hs hnot =>
      have ⟨hv1, hhead, _⟩ := coneChain_one_head_last_of_vlen_pos c (by omega)
      have hi0 : i.1 = 0 := by omega
      have hs0 : s ⟨0, by omega⟩ = 0 := by convert hs using 2; exact Fin.ext hi0.symm
      dsimp [oneCellBumpRaw]
      simp [hhead, hs0, show 0 < c.arrowLen from by dsimp [ConeChain.arrowLen]; omega])

/-- Cell-separating invariant on `hocolimSpace R` (`n = 1`) detecting each `∅`-cell `y₀` even
when `y₀` is incident to covering edges. -/
private def zeroCellBumpRaw {k : ℕ} {F : BurnsideCubeFunctor 1} (R : SpatialRefinement F k)
    (y₀ : (F.obj (OrderDual.toDual (∅ : Finset (Fin 1)))).carrier) : HocolimRaw F k → ℝ
  | .inl () => 0
  | .inr ⟨c, x, s, v⟩ => by
    classical
    exact if h0 : c.head = ∅ then
      if (h0 ▸ x.val) = y₀ then cubeBump v else 0
    else if hv : 0 < c.vlen then
      have hal : 0 < c.arrowLen := by dsimp [ConeChain.arrowLen]; omega
      let i0 : Fin c.arrowLen := ⟨0, hal⟩
      have hi0 : i0.1 < c.vlen := hv
      let P := F.spanOfStrict (c.splitPrefix i0 hi0).last_ssubset_head
      let Φ := R.boxes (c.splitPrefix i0 hi0) (prefixCoord i0 s)
      have hlast : (c.splitPrefix i0 hi0).last = ∅ := by
        have ⟨hv1, _, hl⟩ := coneChain_one_head_last_of_vlen_pos c hv
        dsimp [ConeChain.splitPrefix, StrictChain.last]
        convert hl using 2
        exact Fin.ext (by dsimp [Fin.last]; omega)
      (1 - (s i0 : ℝ)) *
        if hEx : ∃ a : P.apex, P.src a = x.val ∧ (hlast ▸ P.tgt a) = y₀ ∧ (Φ.box a).Mem v then
          cubeBump ((Φ.box hEx.choose).rescale v)
        else 0
    else 0

private def zeroCellBump {k : ℕ} {F : BurnsideCubeFunctor 1} (R : SpatialRefinement F k)
    (y₀ : (F.obj (OrderDual.toDual (∅ : Finset (Fin 1)))).carrier) :
    (hocolimSpace R).carrier → ℝ :=
  Quot.lift (zeroCellBumpRaw R y₀) (by
    intro a b hab
    cases hab with
    | boxBoundary c x s v j hj =>
      dsimp [zeroCellBumpRaw]
      split_ifs with h0 h1 h2 h3
      · exact cubeBump_eq_zero_of_boundary v hj
      · rfl
      · simp [cubeBump_eq_zero_of_boundary _ (subBox_rescale_boundary_of_boundary _ v
          h3.choose_spec.2.2 hj)]
      · simp
      · rfl
    | coneApex c hC x s v hs =>
      have hv0 : c.vlen = 0 := coneChain_one_vlen_eq_zero_of_toCone c hC
      have hne : c.head ≠ ∅ := by
        have heq : c.head = c.vert (Fin.last c.vlen) :=
          congrArg c.vert (Fin.ext (by simp [Fin.last, hv0]))
        rw [heq]
        exact c.last_ne_empty hC
      dsimp [zeroCellBumpRaw]
      simp [hne, hv0]
    | omitLast c hpos x s v hs =>
      have hal : c.arrowLen = 1 := by have := coneChain_one_arrowLen_le_one c; omega
      have hs1 : s ⟨0, hpos⟩ = 1 := by convert hs using 2; exact Fin.ext (by omega)
      have hh : (c.dropLast hpos).head = c.head := c.dropLast_head hpos
      have hv' : (c.dropLast hpos).vlen = 0 := by
        have hlen := c.dropLast_arrowLen hpos
        rw [hal] at hlen
        dsimp [ConeChain.arrowLen] at hlen
        omega
      by_cases h0 : c.head = ∅
      · exfalso
        cases hC : c.toCone
        · have hv : 0 < c.vlen := by
            dsimp [ConeChain.arrowLen] at hpos
            rw [hC] at hpos
            simpa using hpos
          have ⟨_, hhead, _⟩ := coneChain_one_head_last_of_vlen_pos c hv
          rw [h0] at hhead
          exact (by decide : (∅ : Finset (Fin 1)) ≠ {0}) hhead
        · have hv0 := coneChain_one_vlen_eq_zero_of_toCone c hC
          have heq : c.head = c.vert (Fin.last c.vlen) :=
            congrArg c.vert (Fin.ext (by simp [Fin.last, hv0]))
          exact c.last_ne_empty hC (heq.symm.trans h0)
      · have h0' : (c.dropLast hpos).head ≠ ∅ := by rw [hh]; exact h0
        dsimp [zeroCellBumpRaw]
        simp [h0, h0', hv', hs1]
    | omitMid c i hi _ _ _ _ =>
      exfalso; have := coneChain_one_arrowLen_le_one c; omega
    | evalAtZero_mem c i hi x s v hs a hsrc hmem =>
      rcases i with ⟨ival, hival⟩
      have hi' : ival < c.vlen := hi
      have ⟨hv1, hhead, hlast⟩ := coneChain_one_head_last_of_vlen_pos c (by omega)
      have h0val : ival = 0 := by omega
      subst h0val
      have h0 : c.head ≠ ∅ := by rw [hhead]; decide
      have hsuf_head : (c.splitSuffix ⟨0, hival⟩ hi).head = ∅ := by
        dsimp [ConeChain.splitSuffix, ConeChain.head]
        convert hlast using 2
        exact Fin.ext (by simp [Fin.last, hv1])
      dsimp [zeroCellBumpRaw]
      have hv : 0 < c.vlen := by omega
      simp only [h0, ↓reduceDIte, hv, hs, Set.Icc.coe_zero, sub_zero, one_mul, hsuf_head]
      by_cases hy : (hsuf_head ▸
          (F.spanOfStrict (c.splitPrefix ⟨0, hival⟩ hi).last_ssubset_head).tgt a) = y₀
      · simp only [hy, ↓reduceIte]
        split_ifs with hEx
        · by_cases haeq : hEx.choose = a
          · rw [haeq]
          · have hdisj :=
              (R.boxes (c.splitPrefix ⟨0, hival⟩ hi) (prefixCoord ⟨0, hival⟩ s)).disjoint
                hEx.choose a haeq (hEx.choose_spec.1.trans hsrc.symm)
            have ⟨hzero1, hzero2⟩ := subBox_rescale_cubeBump_eq_of_disjoint hdisj
              hEx.choose_spec.2.2 hmem
            exact hzero1.trans hzero2.symm
        · exact absurd ⟨a, hsrc, hy, hmem⟩ hEx
      · simp only [hy, ↓reduceIte]
        split_ifs with hEx
        · have haeq : hEx.choose ≠ a := by
            intro heq
            exact hy (heq ▸ hEx.choose_spec.2.1)
          have hdisj :=
            (R.boxes (c.splitPrefix ⟨0, hival⟩ hi) (prefixCoord ⟨0, hival⟩ s)).disjoint
              hEx.choose a haeq (hEx.choose_spec.1.trans hsrc.symm)
          exact (subBox_rescale_cubeBump_eq_of_disjoint hdisj hEx.choose_spec.2.2 hmem).1
        · rfl
    | evalAtZero_notMem c i hi x s v hs hnot =>
      rcases i with ⟨ival, hival⟩
      have hi' : ival < c.vlen := hi
      have ⟨hv1, hhead, _⟩ := coneChain_one_head_last_of_vlen_pos c (by omega)
      have h0val : ival = 0 := by omega
      subst h0val
      have h0 : c.head ≠ ∅ := by rw [hhead]; decide
      have hv : 0 < c.vlen := by omega
      dsimp [zeroCellBumpRaw]
      simp only [h0, ↓reduceDIte, hv, hs, Set.Icc.coe_zero, sub_zero, one_mul]
      split_ifs with hEx
      · exfalso
        exact hnot hEx.choose hEx.choose_spec.1 hEx.choose_spec.2.2
      · rfl)

/-- For **every** `1`-edge Burnside cube functor `F : BurnsideCubeFunctor 1`, every box dimension
`k`, and every spatial refinement `R : SpatialRefinement F k`, the center of every `∅`-cell `y`
is distinct from the basepoint in `hocolimSpace R` (no edge-attachment collapse). -/
theorem hocolimSpace_zeroCell_ne_basepoint {k : ℕ} {F : BurnsideCubeFunctor 1}
    (R : SpatialRefinement F k) (y : (F.obj (OrderDual.toDual (∅ : Finset (Fin 1)))).carrier) :
    (Quot.mk (HocolimRel R) (.inr ⟨ConeChain.vertex ∅, ⟨y⟩, Fin.elim0, cubeCenter k⟩) :
      (hocolimSpace R).carrier) ≠ (hocolimSpace R).basepoint := by
  intro heq
  have hval := congrArg (zeroCellBump R y) heq
  change zeroCellBumpRaw R y (.inr ⟨ConeChain.vertex ∅, ⟨y⟩, Fin.elim0, cubeCenter k⟩) = 0 at hval
  dsimp [zeroCellBumpRaw, ConeChain.vertex, ConeChain.head] at hval
  simp only [↓reduceIte] at hval
  exact (cubeBump_center_pos k).ne' hval

/-- For **every** `1`-edge Burnside cube functor `F : BurnsideCubeFunctor 1`, every box dimension
`k`, and every spatial refinement `R : SpatialRefinement F k`, the center of every `{0}`-cell `x`
is distinct from the basepoint in `hocolimSpace R`. -/
theorem hocolimSpace_oneCell_ne_basepoint {k : ℕ} {F : BurnsideCubeFunctor 1}
    (R : SpatialRefinement F k)
    (x : (F.obj (OrderDual.toDual ({0} : Finset (Fin 1)))).carrier) :
    (Quot.mk (HocolimRel R) (.inr ⟨ConeChain.vertex {0}, ⟨x⟩, Fin.elim0, cubeCenter k⟩) :
      (hocolimSpace R).carrier) ≠ (hocolimSpace R).basepoint := by
  intro heq
  have hval := congrArg (oneCellBump R x) heq
  change oneCellBumpRaw x (.inr ⟨ConeChain.vertex {0}, ⟨x⟩, Fin.elim0, cubeCenter k⟩) = 0 at hval
  dsimp [oneCellBumpRaw, ConeChain.vertex, ConeChain.head, ConeChain.arrowLen] at hval
  simp only [↓reduceIte, one_mul] at hval
  exact (cubeBump_center_pos k).ne' hval

/-- Distinct `{0}`-cells `x₁ ≠ x₂` map to distinct points in `hocolimSpace R`. -/
theorem hocolimSpace_oneCell_ne_of_ne {k : ℕ} {F : BurnsideCubeFunctor 1}
    (R : SpatialRefinement F k)
    {x₁ x₂ : (F.obj (OrderDual.toDual ({0} : Finset (Fin 1)))).carrier} (hne : x₁ ≠ x₂) :
    (Quot.mk (HocolimRel R) (.inr ⟨ConeChain.vertex {0}, ⟨x₁⟩, Fin.elim0, cubeCenter k⟩) :
      (hocolimSpace R).carrier) ≠
    Quot.mk (HocolimRel R) (.inr ⟨ConeChain.vertex {0}, ⟨x₂⟩, Fin.elim0, cubeCenter k⟩) := by
  intro heq
  have hval := congrArg (oneCellBump R x₁) heq
  change oneCellBumpRaw x₁ (.inr ⟨ConeChain.vertex {0}, ⟨x₁⟩, Fin.elim0, cubeCenter k⟩) =
    oneCellBumpRaw x₁ (.inr ⟨ConeChain.vertex {0}, ⟨x₂⟩, Fin.elim0, cubeCenter k⟩) at hval
  dsimp [oneCellBumpRaw, ConeChain.vertex, ConeChain.head, ConeChain.arrowLen] at hval
  simp only [↓reduceIte, hne.symm, one_mul] at hval
  exact (cubeBump_center_pos k).ne' hval

/-- Every `∅`-cell center is distinct from every `{0}`-cell center in `hocolimSpace R`. -/
theorem hocolimSpace_zeroCell_ne_oneCell {k : ℕ} {F : BurnsideCubeFunctor 1}
    (R : SpatialRefinement F k)
    (y : (F.obj (OrderDual.toDual (∅ : Finset (Fin 1)))).carrier)
    (x : (F.obj (OrderDual.toDual ({0} : Finset (Fin 1)))).carrier) :
    (Quot.mk (HocolimRel R) (.inr ⟨ConeChain.vertex ∅, ⟨y⟩, Fin.elim0, cubeCenter k⟩) :
      (hocolimSpace R).carrier) ≠
    Quot.mk (HocolimRel R) (.inr ⟨ConeChain.vertex {0}, ⟨x⟩, Fin.elim0, cubeCenter k⟩) := by
  intro heq
  have hval := congrArg (oneCellBump R x) heq
  change oneCellBumpRaw x (.inr ⟨ConeChain.vertex ∅, ⟨y⟩, Fin.elim0, cubeCenter k⟩) =
    oneCellBumpRaw x (.inr ⟨ConeChain.vertex {0}, ⟨x⟩, Fin.elim0, cubeCenter k⟩) at hval
  dsimp [oneCellBumpRaw, ConeChain.vertex, ConeChain.head, ConeChain.arrowLen] at hval
  simp only [↓reduceIte, one_mul] at hval
  exact (cubeBump_center_pos k).ne hval

/-- Non-degenerate `1`-edge, `2`-state Burnside cube functor (`F(∅) = PUnit`, `F({0}) = Bool`,
with two covering edges `false → ()` and `true → ()`): every vertex state is incident to a covering
edge, giving a sharp witness against quotient collapse. -/
def oneEdgeTwoStateFunctor : BurnsideCubeFunctor 1 where
  obj u := if OrderDual.ofDual u = ∅ then ⟨PUnit⟩ else ⟨Bool⟩
  edgeSpan {S T} h := by
    have hS : S = ∅ := by
      have h1 := Finset.card_lt_card h.lt
      have h2 := Finset.card_le_univ T
      rw [Fintype.card_fin] at h2
      exact Finset.card_eq_zero.mp (by omega)
    have hT : T ≠ ∅ := by
      intro hemp; rw [hemp] at h; exact Finset.not_ssubset_empty _ h.lt
    refine
      { apex := Bool
        src := fun b ↦ by
          simp only [OrderDual.ofDual_toDual, hT, ↓reduceIte]
          exact b
        tgt := fun _ ↦ by
          simp only [OrderDual.ofDual_toDual, hS, ↓reduceIte]
          exact () }
  faceIso {S T₁ T₂ U} h₁ h₁' _ _ := by
    exfalso
    have c1 := Finset.card_lt_card h₁.lt
    have c2 := Finset.card_lt_card h₁'.lt
    have c3 := Finset.card_le_univ U
    rw [Fintype.card_fin] at c3
    omega
  faceIso_refl {S T U} h h' := by
    exfalso
    have c1 := Finset.card_lt_card h.lt
    have c2 := Finset.card_lt_card h'.lt
    have c3 := Finset.card_le_univ U
    rw [Fintype.card_fin] at c3
    omega
  faceIso_symm {S T₁ T₂ U} h₁ h₁' _ _ := by
    exfalso
    have c1 := Finset.card_lt_card h₁.lt
    have c2 := Finset.card_lt_card h₁'.lt
    have c3 := Finset.card_le_univ U
    rw [Fintype.card_fin] at c3
    omega

/-- `oneEdgeTwoStateFunctor` is unconditionally `3`-cube coherent. -/
theorem oneEdgeTwoStateFunctor_isThreeCubeCoherent :
    oneEdgeTwoStateFunctor.IsThreeCubeCoherent :=
  BurnsideCubeFunctor.isThreeCubeCoherent_of_lt_three (by decide : 1 < 3) oneEdgeTwoStateFunctor

/-- **Non-Degenerate `1`-Edge Burnside Realization Witness**: for every `shift : ℕ` and every
spectrum level `m ≥ shift + 3`, `(boxRealizationSpectrum oneEdgeTwoStateFunctor shift).level m`
contains three pairwise distinct non-basepoint cell centers (one at `∅` and two at `{0}`),
establishing unconditionally under standard Lean axioms that `boxRealizationSpectrum` does not
collapse incident cells. -/
theorem boxRealizationSpectrum_oneEdgeTwoState_nondegenerate (shift m : ℕ)
    (hm : shift + 3 ≤ m) :
    let X := (boxRealizationSpectrum oneEdgeTwoStateFunctor shift).level m
    ∃ p₀ p₁ p₂ : X.carrier,
      p₀ ≠ X.basepoint ∧ p₁ ≠ X.basepoint ∧ p₂ ≠ X.basepoint ∧
        p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ := by
  have hRef : Nonempty (SpatialRefinement oneEdgeTwoStateFunctor 3) :=
    nonempty_spatialRefinement_of_le_one (le_refl 1) (by decide : 1 ≤ 3) oneEdgeTwoStateFunctor
  have hnotlt : ¬ (m < shift + 3) := by omega
  let R := (Classical.choice hRef).iterSuspend (m - (shift + 3))
  have hEq : (boxRealizationSpectrum oneEdgeTwoStateFunctor shift).level m = hocolimSpace R := by
    simp [boxRealizationSpectrum, hRef, hocolimSpectrum, hnotlt, R]
  have h01 : ({0} : Finset (Fin 1)) ≠ ∅ := by decide
  let y₀ : (oneEdgeTwoStateFunctor.obj (OrderDual.toDual (∅ : Finset (Fin 1)))).carrier := by
    simp only [oneEdgeTwoStateFunctor, OrderDual.ofDual_toDual, ↓reduceIte]
    exact ()
  have hCar : (oneEdgeTwoStateFunctor.obj (OrderDual.toDual ({0} : Finset (Fin 1)))).carrier =
      Bool := by
    simp [oneEdgeTwoStateFunctor, h01]
  let xF : (oneEdgeTwoStateFunctor.obj (OrderDual.toDual ({0} : Finset (Fin 1)))).carrier :=
    cast hCar.symm false
  let xT : (oneEdgeTwoStateFunctor.obj (OrderDual.toDual ({0} : Finset (Fin 1)))).carrier :=
    cast hCar.symm true
  have hxne : xF ≠ xT := fun h ↦ Bool.false_ne_true ((cast_inj hCar.symm).mp h)
  let q₀ : (hocolimSpace R).carrier :=
    Quot.mk (HocolimRel R) (.inr ⟨ConeChain.vertex ∅, ⟨y₀⟩, Fin.elim0, cubeCenter _⟩)
  let q₁ : (hocolimSpace R).carrier :=
    Quot.mk (HocolimRel R) (.inr ⟨ConeChain.vertex {0}, ⟨xF⟩, Fin.elim0, cubeCenter _⟩)
  let q₂ : (hocolimSpace R).carrier :=
    Quot.mk (HocolimRel R) (.inr ⟨ConeChain.vertex {0}, ⟨xT⟩, Fin.elim0, cubeCenter _⟩)
  rw [hEq]
  exact ⟨q₀, q₁, q₂,
    hocolimSpace_zeroCell_ne_basepoint R y₀,
    hocolimSpace_oneCell_ne_basepoint R xF,
    hocolimSpace_oneCell_ne_basepoint R xT,
    hocolimSpace_zeroCell_ne_oneCell R y₀ xF,
    hocolimSpace_zeroCell_ne_oneCell R y₀ xT,
    hocolimSpace_oneCell_ne_of_ne R hxne⟩

/-- Single-vertex `0`-cube Burnside functor (`F(∅) = PUnit`), realizing the shifted sphere spectrum
`Σ^{-shift} 𝕊`. -/
def zeroCubeSingleStateFunctor : BurnsideCubeFunctor 0 where
  obj _ := ⟨PUnit⟩
  edgeSpan {S T} h := by
    exfalso
    have c1 := Finset.card_lt_card h.lt
    have c2 := Finset.card_le_univ T
    rw [Fintype.card_fin] at c2
    omega
  faceIso {S T₁ _ _} h₁ _ _ _ := by
    exfalso
    have c1 := Finset.card_lt_card h₁.lt
    have c2 := Finset.card_le_univ T₁
    rw [Fintype.card_fin] at c2
    omega
  faceIso_refl {S T _} h _ := by
    exfalso
    have c1 := Finset.card_lt_card h.lt
    have c2 := Finset.card_le_univ T
    rw [Fintype.card_fin] at c2
    omega
  faceIso_symm {S T₁ _ _} h₁ _ _ _ := by
    exfalso
    have c1 := Finset.card_lt_card h₁.lt
    have c2 := Finset.card_le_univ T₁
    rw [Fintype.card_fin] at c2
    omega

private lemma coneChain_zero_vlen_eq_zero (c : ConeChain 0) : c.vlen = 0 := by
  by_contra hne
  have c1 := Finset.card_lt_card (c.strictAnti (show (⟨0, by omega⟩ : Fin (c.vlen + 1)) <
    ⟨1, by omega⟩ from by simp [Fin.lt_def]))
  have c2 := Finset.card_le_univ (c.vert ⟨0, by omega⟩)
  rw [Fintype.card_fin] at c2
  omega

private lemma coneChain_zero_arrowLen_eq_zero (c : ConeChain 0) : c.arrowLen = 0 := by
  have hv0 : c.vlen = 0 := coneChain_zero_vlen_eq_zero c
  have hc0 : c.toCone = false := by
    by_contra hne
    exact c.last_ne_empty (Bool.eq_true_of_not_eq_false hne) (Finset.eq_empty_of_isEmpty _)
  simp [ConeChain.arrowLen, hv0, hc0]

private def zeroCubeBump {k : ℕ} {F : BurnsideCubeFunctor 0} (R : SpatialRefinement F k) :
    (hocolimSpace R).carrier → ℝ :=
  Quot.lift (fun x : HocolimRaw F k ↦
      match x with
      | .inl () => 0
      | .inr ⟨_, _, _, v⟩ => cubeBump v) (by
    intro a b hab
    cases hab with
    | boxBoundary _ _ _ v j hj => exact cubeBump_eq_zero_of_boundary v hj
    | coneApex c hC _ _ _ _ =>
      exact absurd (Finset.eq_empty_of_isEmpty _) (c.last_ne_empty hC)
    | omitLast c hpos _ _ _ _ =>
      have := coneChain_zero_arrowLen_eq_zero c; omega
    | omitMid c _ hi _ _ _ _ =>
      have := coneChain_zero_arrowLen_eq_zero c; omega
    | evalAtZero_mem c _ hi _ _ _ _ _ _ _ =>
      have := coneChain_zero_vlen_eq_zero c; omega
    | evalAtZero_notMem c _ hi _ _ _ _ _ =>
      have := coneChain_zero_vlen_eq_zero c; omega)

/-- For **every** `0`-cube Burnside functor `F` with an inhabitant `y` at `∅`, every `shift : ℕ`,
and every level `m ≥ shift + 2`, `(boxRealizationSpectrum F shift).level m` is nontrivial. -/
theorem boxRealizationSpectrum_zeroCube_nondegenerate (F : BurnsideCubeFunctor 0)
    (y : (F.obj (OrderDual.toDual (∅ : Finset (Fin 0)))).carrier) (shift m : ℕ)
    (hm : shift + 2 ≤ m) :
    let X := (boxRealizationSpectrum F shift).level m
    ∃ p : X.carrier, p ≠ X.basepoint := by
  have hRef : Nonempty (SpatialRefinement F 2) :=
    nonempty_spatialRefinement_of_le_one (by decide : 0 ≤ 1) (by decide : 1 ≤ 2) F
  have hnotlt : ¬ (m < shift + 2) := by omega
  let R := (Classical.choice hRef).iterSuspend (m - (shift + 2))
  have hEq : (boxRealizationSpectrum F shift).level m = hocolimSpace R := by
    simp [boxRealizationSpectrum, hRef, hocolimSpectrum, hnotlt, R]
  rw [hEq]
  refine ⟨Quot.mk (HocolimRel R) (.inr ⟨ConeChain.vertex ∅, ⟨y⟩, Fin.elim0, cubeCenter _⟩), ?_⟩
  intro heq
  have hval := congrArg (zeroCubeBump R) heq
  change cubeBump (cubeCenter _) = 0 at hval
  exact (cubeBump_center_pos _).ne' hval

/-- **Non-Degenerate `0`-Cube Realization Witness**: for every `shift : ℕ` and every level
`m ≥ shift + 2`, `(boxRealizationSpectrum zeroCubeSingleStateFunctor shift).level m` is nontrivial
(its unique cell center is distinct from the basepoint). -/
theorem boxRealizationSpectrum_zeroCubeSingleState_nondegenerate (shift m : ℕ)
    (hm : shift + 2 ≤ m) :
    let X := (boxRealizationSpectrum zeroCubeSingleStateFunctor shift).level m
    ∃ p : X.carrier, p ≠ X.basepoint :=
  boxRealizationSpectrum_zeroCube_nondegenerate zeroCubeSingleStateFunctor () shift m hm

end PaperLib.KhovanovHomotopy

end

