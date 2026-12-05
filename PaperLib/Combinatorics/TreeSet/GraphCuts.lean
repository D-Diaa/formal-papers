module

public import PaperLib.Combinatorics.TreeSet.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Bond
public import TauCeti.Combinatorics.Graph.Isomorphism

/-!
# Multigraph Cuts, Boolean Rings, Rays, Ends, and Separation

This module develops the cut algebra, bounded-capacity Boolean rings, rays, ends, and separation
relation for multigraphs `Y : Graph α β` (allowing loops and parallel edges) on the
$\mathbb{Z}/2\mathbb{Z}$-cut carrier `V(Y) → ZMod 2`:

1. **Coboundaries, capacities, and Boolean rings**: `TreeSet.vertexSupport`,
   `TreeSet.cutCoboundary`, `TreeSet.booleanRing`, `TreeSet.cutCapacity`, opposite-corner
   submodularity (`TreeSet.cutCapacity_mul_add_cutCapacity_cutCompl_mul_le`),
   `TreeSet.IsGraphCut`, `TreeSet.cutsOfCapacityLe`, `TreeSet.boundedBooleanRing`,
   `TreeSet.GeneratesBoundedCuts`, `TreeSet.GeneratesBooleanRing`, and the 4-vertex path witness
   `TreeSet.path4Graph` showing that `cutsOfCapacityLe Y 1` is not closed under addition.
2. **Rays, ends, and separation on `V(Y) ⊕ Omega Y`**: `TreeSet.IsGraphRay`, `TreeSet.GraphRay`,
   eventual stabilization along rays (`TreeSet.exists_eventually_const_of_mem_booleanRing`),
   `TreeSet.rayEval`, `TreeSet.GraphRayEquiv`, `TreeSet.Omega`, `TreeSet.endEval`,
   `TreeSet.extendedEval`, `TreeSet.Separates`, and finite vertex separation from finite
   edge-cutting (`TreeSet.finite_separating_of_finite_cutting_edge`).
3. **Multigraph isomorphism transport**: `TreeSet.mapCutRingEquiv`, `TreeSet.cutCoboundaryEquiv`,
   `TreeSet.mapGraphRay`, `TreeSet.mapOmega`, `TreeSet.mapOmegaEquiv`, and `@[simp]` equivariance
   of coboundaries, capacities, Boolean rings, ends, extended evaluations, and separation along
   `φ : Graph.Iso Y Y'`.

## Main declarations

- **Coboundaries and Boolean rings**: `TreeSet.vertexSupport`, `TreeSet.cutCoboundary`,
  `TreeSet.mem_cutCoboundary_iff`, `TreeSet.booleanRing`, `TreeSet.cutCapacity`,
  `TreeSet.cutCapacity_mul_add_cutCapacity_cutCompl_mul_le`, `TreeSet.IsGraphCut`,
  `TreeSet.cutsOfCapacityLe`, `TreeSet.boundedBooleanRing`, `TreeSet.GeneratesBoundedCuts`,
  `TreeSet.GeneratesBooleanRing`, `TreeSet.path4Graph`,
  `TreeSet.add_notMem_cutsOfCapacityLe_path4Graph`.
- **Rays, ends, and separation**: `TreeSet.IsGraphRay`, `TreeSet.GraphRay`,
  `TreeSet.exists_eventually_const_of_mem_booleanRing`, `TreeSet.rayEval`,
  `TreeSet.GraphRayEquiv`, `TreeSet.graphRaySetoid`, `TreeSet.Omega`, `TreeSet.endEval`,
  `TreeSet.extendedEval`, `TreeSet.Separates`,
  `TreeSet.finite_separating_of_finite_cutting_edge`.
- **Isomorphism transport**: `TreeSet.mapCutRingEquiv`, `TreeSet.cutCoboundary_mapCut`,
  `TreeSet.cutCapacity_mapCut`, `TreeSet.map_booleanRing`, `TreeSet.map_boundedBooleanRing`,
  `TreeSet.mapOmega`, `TreeSet.mapOmegaEquiv`, `TreeSet.extendedEval_mapCut`,
  `TreeSet.separates_mapCut_iff`.
-/

@[expose] public section

open scoped Graph symmDiff

namespace TreeSet

/-! ### 1. Vertex Support, Cut Coboundary, Capacity, and Boolean Rings -/

section CoboundaryAndBooleanRing
variable {α β : Type*}

/-- Ambient vertex set `{x ∈ V(Y) | s x = 1}` of a cut `s : V(Y) → ZMod 2` in `Y : Graph α β`. -/
def vertexSupport (Y : Graph α β) (s : V(Y) → ZMod 2) : Set α := Subtype.val '' cutSupport s

/-- Definitional unfolding of `TreeSet.vertexSupport`. -/
lemma vertexSupport_def (Y : Graph α β) (s : V(Y) → ZMod 2) :
    vertexSupport Y s = Subtype.val '' cutSupport s := rfl

@[simp, grind =] lemma mem_vertexSupport_iff {Y : Graph α β} {s : V(Y) → ZMod 2} {x : α} :
    x ∈ vertexSupport Y s ↔ ∃ hx : x ∈ V(Y), s ⟨x, hx⟩ = 1 := by
  rw [vertexSupport_def]
  exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ ⟨u.2, hu⟩, fun ⟨hx, hsx⟩ ↦ ⟨⟨x, hx⟩, hsx, rfl⟩⟩

@[grind =] lemma coe_mem_vertexSupport_iff {Y : Graph α β} {s : V(Y) → ZMod 2} (u : V(Y)) :
    u.1 ∈ vertexSupport Y s ↔ s u = 1 := by simp

lemma coe_notMem_vertexSupport_iff {Y : Graph α β} {s : V(Y) → ZMod 2} (u : V(Y)) :
    u.1 ∉ vertexSupport Y s ↔ s u = 0 := by
  rw [coe_mem_vertexSupport_iff, ← notMem_cutSupport_iff, mem_cutSupport_iff]

lemma vertexSupport_subset_vertexSet (Y : Graph α β) (s : V(Y) → ZMod 2) :
    vertexSupport Y s ⊆ V(Y) := by rintro _ ⟨u, -, rfl⟩; exact u.2

@[simp, grind =] lemma vertexSupport_inj {Y : Graph α β} {a b : V(Y) → ZMod 2} :
    vertexSupport Y a = vertexSupport Y b ↔ a = b := by
  rw [vertexSupport_def, vertexSupport_def, Subtype.val_injective.image_injective.eq_iff,
    cutSupport_inj]

@[simp, grind =] lemma vertexSupport_zero (Y : Graph α β) : vertexSupport Y 0 = ∅ := by
  rw [vertexSupport_def, cutSupport_zero, Set.image_empty]

@[simp, grind =] lemma vertexSupport_one (Y : Graph α β) : vertexSupport Y 1 = V(Y) := by
  ext x; simp

/-- The complement of `vertexSupport Y s` inside `V(Y)` is `vertexSupport Y (cutCompl s)`. -/
@[simp, grind =] theorem vertexSet_diff_vertexSupport (Y : Graph α β) (s : V(Y) → ZMod 2) :
    V(Y) \ vertexSupport Y s = vertexSupport Y (cutCompl s) := by
  ext x; simp only [Set.mem_sdiff, mem_vertexSupport_iff, cutCompl_apply]
  refine ⟨fun ⟨hx, hns⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hsx⟩ ↦ ⟨hx, fun ⟨_, h1⟩ ↦ ?_⟩⟩
  · rcases zmod_two_eq_zero_or_one (s ⟨x, hx⟩) with h0 | h1
    · simp [h0]
    · exact False.elim (hns ⟨hx, h1⟩)
  · rw [h1] at hsx; exact absurd hsx (by decide)

@[simp, grind =] lemma vertexSupport_mul (Y : Graph α β) (a b : V(Y) → ZMod 2) :
    vertexSupport Y (a * b) = vertexSupport Y a ∩ vertexSupport Y b := by
  rw [vertexSupport_def, cutSupport_mul, Set.image_inter Subtype.val_injective]; rfl

@[simp, grind =] lemma vertexSupport_add (Y : Graph α β) (a b : V(Y) → ZMod 2) :
    vertexSupport Y (a + b) = vertexSupport Y a ∆ vertexSupport Y b := by
  ext x; simp only [mem_vertexSupport_iff, Set.mem_symmDiff, Pi.add_apply]
  constructor
  · rintro ⟨hx, hsum⟩
    rcases zmod_two_eq_zero_or_one (a ⟨x, hx⟩) with ha | ha <;>
      rcases zmod_two_eq_zero_or_one (b ⟨x, hx⟩) with hb | hb
    · rw [ha, hb] at hsum; exact absurd hsum (by decide)
    · exact Or.inr ⟨⟨hx, hb⟩, fun ⟨_, ha'⟩ ↦ absurd (ha.symm.trans ha') (by decide)⟩
    · exact Or.inl ⟨⟨hx, ha⟩, fun ⟨_, hb'⟩ ↦ absurd (hb.symm.trans hb') (by decide)⟩
    · rw [ha, hb] at hsum; exact absurd hsum (by decide)
  · rintro (⟨⟨hx, ha⟩, hnb⟩ | ⟨⟨hx, hb⟩, hna⟩)
    · rcases zmod_two_eq_zero_or_one (b ⟨x, hx⟩) with h0 | h1
      · exact ⟨hx, by rw [ha, h0]; rfl⟩
      · exact False.elim (hnb ⟨hx, h1⟩)
    · rcases zmod_two_eq_zero_or_one (a ⟨x, hx⟩) with h0 | h1
      · exact ⟨hx, by rw [h0, hb]; rfl⟩
      · exact False.elim (hna ⟨hx, h1⟩)

@[simp, grind =] lemma vertexSupport_eq_empty_iff {Y : Graph α β} {s : V(Y) → ZMod 2} :
    vertexSupport Y s = ∅ ↔ s = 0 := by rw [← vertexSupport_zero Y, vertexSupport_inj]

@[simp, grind =] lemma vertexSupport_eq_vertexSet_iff {Y : Graph α β} {s : V(Y) → ZMod 2} :
    vertexSupport Y s = V(Y) ↔ s = 1 :=
  ⟨fun h ↦ vertexSupport_inj.mp (h.trans (vertexSupport_one Y).symm),
    fun h ↦ h ▸ vertexSupport_one Y⟩

lemma vertexSupport_nonempty_iff {Y : Graph α β} {s : V(Y) → ZMod 2} :
    (vertexSupport Y s).Nonempty ↔ s ≠ 0 := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, vertexSupport_eq_empty_iff]

/-- Edge coboundary $\delta s$ of a cut `s : V(Y) → ZMod 2` in `Y : Graph α β`, defined as the
multigraph edge cut `Y.edgeCut (vertexSupport Y s)`. -/
def cutCoboundary (Y : Graph α β) (s : V(Y) → ZMod 2) : Set β := Y.edgeCut (vertexSupport Y s)

/-- Definitional unfolding of `TreeSet.cutCoboundary`. -/
lemma cutCoboundary_def (Y : Graph α β) (s : V(Y) → ZMod 2) :
    cutCoboundary Y s = Y.edgeCut (vertexSupport Y s) := rfl

/-- An edge `e` belongs to `cutCoboundary Y s` if and only if it links two vertices of `Y` on
which `s` takes distinct values. -/
theorem mem_cutCoboundary_iff {Y : Graph α β} {s : V(Y) → ZMod 2} {e : β} :
    e ∈ cutCoboundary Y s ↔ ∃ u v : V(Y), Y.IsLink e u.1 v.1 ∧ s u ≠ s v := by
  rw [cutCoboundary_def, Graph.mem_edgeCut_iff]
  constructor
  · rintro ⟨x, y, hxy, hxs, hys⟩
    let u : V(Y) := ⟨x, hxy.left_mem⟩
    let v : V(Y) := ⟨y, hxy.right_mem⟩
    have hu : s u = 1 := (coe_mem_vertexSupport_iff u).mp hxs
    have hv : s v = 0 := (coe_notMem_vertexSupport_iff v).mp hys
    exact ⟨u, v, hxy, by rw [hu, hv]; decide⟩
  · rintro ⟨u, v, huv, hne⟩
    rcases zmod_two_eq_zero_or_one (s u) with hu | hu <;>
      rcases zmod_two_eq_zero_or_one (s v) with hv | hv
    · exact False.elim (hne (hu.trans hv.symm))
    · exact ⟨v.1, u.1, huv.symm, (coe_mem_vertexSupport_iff v).mpr hv,
        (coe_notMem_vertexSupport_iff u).mpr hu⟩
    · exact ⟨u.1, v.1, huv, (coe_mem_vertexSupport_iff u).mpr hu,
        (coe_notMem_vertexSupport_iff v).mpr hv⟩
    · exact False.elim (hne (hu.trans hv.symm))

lemma isLink_mem_cutCoboundary_iff {Y : Graph α β} {s : V(Y) → ZMod 2} {e : β} {u v : V(Y)}
    (h : Y.IsLink e u.1 v.1) : e ∈ cutCoboundary Y s ↔ s u ≠ s v := by
  rw [cutCoboundary_def, h.mem_edgeCut_iff, coe_mem_vertexSupport_iff, coe_mem_vertexSupport_iff]
  rcases zmod_two_eq_zero_or_one (s u) with hu | hu <;>
    rcases zmod_two_eq_zero_or_one (s v) with hv | hv <;> simp [hu, hv]

@[simp, grind =] lemma cutCoboundary_zero (Y : Graph α β) : cutCoboundary Y 0 = ∅ := by
  ext e; simp [mem_cutCoboundary_iff]

@[simp, grind =] lemma cutCoboundary_one (Y : Graph α β) : cutCoboundary Y 1 = ∅ := by
  ext e; simp [mem_cutCoboundary_iff]

@[simp, grind =] lemma cutCoboundary_cutCompl (Y : Graph α β) (s : V(Y) → ZMod 2) :
    cutCoboundary Y (cutCompl s) = cutCoboundary Y s := by
  rw [cutCoboundary_def, ← vertexSet_diff_vertexSupport, Y.edgeCut_vertexSet_diff,
    ← cutCoboundary_def]

@[simp, grind =] lemma cutCoboundary_add (Y : Graph α β) (a b : V(Y) → ZMod 2) :
    cutCoboundary Y (a + b) = cutCoboundary Y a ∆ cutCoboundary Y b := by
  rw [cutCoboundary_def, vertexSupport_add, Y.edgeCut_symmDiff, ← cutCoboundary_def,
    ← cutCoboundary_def]

@[simp, grind .] lemma cutCoboundary_subset_edgeSet (Y : Graph α β) (s : V(Y) → ZMod 2) :
    cutCoboundary Y s ⊆ E(Y) := Y.edgeCut_subset_edgeSet

lemma cutCoboundary_mul_subset (Y : Graph α β) (a b : V(Y) → ZMod 2) :
    cutCoboundary Y (a * b) ⊆ cutCoboundary Y a ∪ cutCoboundary Y b := by
  intro e he
  obtain ⟨u, v, huv, hne⟩ := mem_cutCoboundary_iff.mp he
  rw [Set.mem_union, isLink_mem_cutCoboundary_iff huv, isLink_mem_cutCoboundary_iff huv]
  by_contra hnot; push Not at hnot
  exact hne (by simp [Pi.mul_apply, hnot.1, hnot.2])

lemma exists_mem_edges_mem_cutCoboundary {Y : Graph α β} (s : V(Y) → ZMod 2) {u v : V(Y)}
    (p : Y.Walk u.1 v.1) (hne : s u ≠ s v) :
    ∃ e ∈ p.edges, e ∈ cutCoboundary Y s := by
  rcases zmod_two_eq_zero_or_one (s u) with hu | hu <;>
    rcases zmod_two_eq_zero_or_one (s v) with hv | hv
  · exact False.elim (hne (hu.trans hv.symm))
  · obtain ⟨e, hep, hec⟩ := p.exists_mem_edges_mem_edgeCut
      (S := vertexSupport Y (cutCompl s))
      ((coe_mem_vertexSupport_iff u).mpr (by simp [hu]))
      ((coe_notMem_vertexSupport_iff v).mpr (by simp [hv]))
    rw [← cutCoboundary_def, cutCoboundary_cutCompl] at hec
    exact ⟨e, hep, hec⟩
  · exact p.exists_mem_edges_mem_edgeCut
      ((coe_mem_vertexSupport_iff u).mpr hu) ((coe_notMem_vertexSupport_iff v).mpr hv)
  · exact False.elim (hne (hu.trans hv.symm))

/-- In a connected multigraph `Y`, a cut has empty coboundary if and only if it is constant. -/
theorem cutCoboundary_eq_empty_iff_isConstantCut {Y : Graph α β} (hY : Y.Connected)
    {s : V(Y) → ZMod 2} : cutCoboundary Y s = ∅ ↔ IsConstantCut s := by
  refine ⟨fun h ↦ isConstantCut_iff_forall_eq.mpr fun u v ↦ ?_, ?_⟩
  · by_contra hne
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hY.reachable u.2 v.2)
    obtain ⟨e, -, he⟩ := exists_mem_edges_mem_cutCoboundary s p hne
    exact Set.notMem_empty e (h ▸ he)
  · rintro (rfl | rfl) <;> simp

/-- In a connected multigraph `Y`, two cuts have equal coboundary if and only if they are equal or
complementary. -/
theorem eq_or_eq_cutCompl_of_cutCoboundary_eq {Y : Graph α β} (hY : Y.Connected)
    {a b : V(Y) → ZMod 2} (h : cutCoboundary Y a = cutCoboundary Y b) :
    a = b ∨ a = cutCompl b := by
  have hadd : cutCoboundary Y (a + b) = ∅ := by
    rw [cutCoboundary_add, h, symmDiff_self, Set.bot_eq_empty]
  rcases isConstantCut_iff.mp ((cutCoboundary_eq_empty_iff_isConstantCut hY).mp hadd) with h0 | h1
  · refine Or.inl (funext fun u ↦ ?_)
    have hu : a u + b u = 0 := congr_fun h0 u
    rcases zmod_two_eq_zero_or_one (a u) with ha | ha <;>
      rcases zmod_two_eq_zero_or_one (b u) with hb | hb <;> simp_all
  · refine Or.inr (funext fun u ↦ ?_)
    have hu : a u + b u = 1 := congr_fun h1 u
    rw [cutCompl_apply]
    rcases zmod_two_eq_zero_or_one (a u) with ha | ha <;>
      rcases zmod_two_eq_zero_or_one (b u) with hb | hb <;> simp_all

private lemma cut_neg_eq_self {V : Type*} (a : V → ZMod 2) : -a = a := by
  ext u; rcases zmod_two_eq_zero_or_one (a u) with h | h <;> simp [h]

/-- The Boolean ring $\mathcal{B}(Y)$ of cuts `s : V(Y) → ZMod 2` with finite coboundary in `Y`,
realized as a subring of `V(Y) → ZMod 2`. -/
def booleanRing (Y : Graph α β) : Subring (V(Y) → ZMod 2) where
  carrier := {s : V(Y) → ZMod 2 | (cutCoboundary Y s).Finite}
  mul_mem' {a b} ha hb := (ha.union hb).subset (cutCoboundary_mul_subset Y a b)
  one_mem' := by simp [Set.finite_empty]
  add_mem' {a b} ha hb := by
    change (cutCoboundary Y (a + b)).Finite
    rw [cutCoboundary_add]
    exact (ha.union hb).subset fun _ he ↦
      (Set.mem_symmDiff.mp he).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  zero_mem' := by simp [Set.finite_empty]
  neg_mem' {a} ha := by change (cutCoboundary Y (-a)).Finite; rwa [cut_neg_eq_self]

/-- Definitional carrier of `TreeSet.booleanRing`. -/
lemma booleanRing_carrier (Y : Graph α β) :
    (booleanRing Y : Set (V(Y) → ZMod 2)) = {s | (cutCoboundary Y s).Finite} := rfl

lemma mem_booleanRing_iff {Y : Graph α β} {s : V(Y) → ZMod 2} :
    s ∈ booleanRing Y ↔ (cutCoboundary Y s).Finite := Iff.rfl

/-- `TreeSet.booleanRing` is closed under `TreeSet.cutCompl`. -/
theorem cutCompl_mem_booleanRing {Y : Graph α β} {s : V(Y) → ZMod 2} (hs : s ∈ booleanRing Y) :
    cutCompl s ∈ booleanRing Y := by
  simpa only [mem_booleanRing_iff, cutCoboundary_cutCompl] using hs

@[simp, grind =] lemma cutCompl_mem_booleanRing_iff {Y : Graph α β} {s : V(Y) → ZMod 2} :
    cutCompl s ∈ booleanRing Y ↔ s ∈ booleanRing Y := by
  rw [mem_booleanRing_iff, cutCoboundary_cutCompl, mem_booleanRing_iff]

/-- Capacity `|\delta s|` of a cut `s : V(Y) → ZMod 2`, given by `(cutCoboundary Y s).ncard`
(meaningful when `s ∈ booleanRing Y`). -/
noncomputable def cutCapacity (Y : Graph α β) (s : V(Y) → ZMod 2) : ℕ :=
  (cutCoboundary Y s).ncard

/-- Definitional unfolding of `TreeSet.cutCapacity`. -/
lemma cutCapacity_def (Y : Graph α β) (s : V(Y) → ZMod 2) :
    cutCapacity Y s = (cutCoboundary Y s).ncard := rfl

@[simp, grind =] lemma cutCapacity_zero (Y : Graph α β) : cutCapacity Y 0 = 0 := by
  simp [cutCapacity_def]

@[simp, grind =] lemma cutCapacity_one (Y : Graph α β) : cutCapacity Y 1 = 0 := by
  simp [cutCapacity_def]

@[simp, grind =] lemma cutCapacity_cutCompl (Y : Graph α β) (s : V(Y) → ZMod 2) :
    cutCapacity Y (cutCompl s) = cutCapacity Y s := by
  rw [cutCapacity_def, cutCoboundary_cutCompl, ← cutCapacity_def]

lemma cutCapacity_eq_zero_iff_isConstantCut {Y : Graph α β} (hY : Y.Connected)
    {s : V(Y) → ZMod 2} (hs : s ∈ booleanRing Y) :
    cutCapacity Y s = 0 ↔ IsConstantCut s := by
  rw [cutCapacity_def, Set.ncard_eq_zero hs, cutCoboundary_eq_empty_iff_isConstantCut hY]

lemma cutCapacity_pos_iff {Y : Graph α β} (hY : Y.Connected)
    {s : V(Y) → ZMod 2} (hs : s ∈ booleanRing Y) :
    0 < cutCapacity Y s ↔ ¬ IsConstantCut s := by
  rw [Nat.pos_iff_ne_zero, ne_eq, cutCapacity_eq_zero_iff_isConstantCut hY hs]

/-- **Opposite-corner coboundary submodularity**: for `a, b ∈ booleanRing Y`,
`cutCapacity Y (a * b) + cutCapacity Y (cutCompl a * cutCompl b) ≤
  cutCapacity Y a + cutCapacity Y b`. -/
theorem cutCapacity_mul_add_cutCapacity_cutCompl_mul_le {Y : Graph α β}
    {a b : V(Y) → ZMod 2} (ha : a ∈ booleanRing Y) (hb : b ∈ booleanRing Y) :
    cutCapacity Y (a * b) + cutCapacity Y (cutCompl a * cutCompl b) ≤
      cutCapacity Y a + cutCapacity Y b := by
  set X₁ := cutCoboundary Y (a * b)
  set X₂ := cutCoboundary Y (cutCompl a * cutCompl b)
  set Y₁ := cutCoboundary Y a
  set Y₂ := cutCoboundary Y b
  have hsub₁ : X₁ ⊆ Y₁ ∪ Y₂ := cutCoboundary_mul_subset Y a b
  have hsub₂ : X₂ ⊆ Y₁ ∪ Y₂ := by
    simpa only [cutCoboundary_cutCompl] using
      cutCoboundary_mul_subset Y (cutCompl a) (cutCompl b)
  have hinter : X₁ ∩ X₂ ⊆ Y₁ ∩ Y₂ := by
    rintro e ⟨he₁, he₂⟩
    obtain ⟨u, v, huv, -⟩ := mem_cutCoboundary_iff.mp he₁
    have h1 : (a * b) u ≠ (a * b) v := (isLink_mem_cutCoboundary_iff huv).mp he₁
    have h2 : (cutCompl a * cutCompl b) u ≠ (cutCompl a * cutCompl b) v :=
      (isLink_mem_cutCoboundary_iff huv).mp he₂
    rw [Set.mem_inter_iff, isLink_mem_cutCoboundary_iff huv, isLink_mem_cutCoboundary_iff huv]
    simp only [Pi.mul_apply, cutCompl_apply] at h1 h2
    rcases zmod_two_eq_zero_or_one (a u) with hau | hau <;>
      rcases zmod_two_eq_zero_or_one (b u) with hbu | hbu <;>
      rcases zmod_two_eq_zero_or_one (a v) with hav | hav <;>
      rcases zmod_two_eq_zero_or_one (b v) with hbv | hbv <;> simp_all
  have hfin₁ : X₁.Finite := (ha.union hb).subset hsub₁
  have hfin₂ : X₂.Finite := (ha.union hb).subset hsub₂
  change X₁.ncard + X₂.ncard ≤ Y₁.ncard + Y₂.ncard
  rw [← Set.ncard_union_add_ncard_inter X₁ X₂ hfin₁ hfin₂,
    ← Set.ncard_union_add_ncard_inter Y₁ Y₂ ha hb]
  exact Nat.add_le_add
    (Set.ncard_le_ncard (Set.union_subset hsub₁ hsub₂) (ha.union hb))
    (Set.ncard_le_ncard hinter (ha.subset Set.inter_subset_left))

/-- Bundled opposite-corner membership and submodularity in `TreeSet.booleanRing`. -/
theorem opposite_corners_mem_booleanRing_and_cutCapacity_le {Y : Graph α β}
    {a b : V(Y) → ZMod 2} (ha : a ∈ booleanRing Y) (hb : b ∈ booleanRing Y) :
    a * b ∈ booleanRing Y ∧ cutCompl a * cutCompl b ∈ booleanRing Y ∧
      cutCapacity Y (a * b) + cutCapacity Y (cutCompl a * cutCompl b) ≤
        cutCapacity Y a + cutCapacity Y b :=
  ⟨(booleanRing Y).mul_mem ha hb,
    (booleanRing Y).mul_mem (cutCompl_mem_booleanRing ha) (cutCompl_mem_booleanRing hb),
    cutCapacity_mul_add_cutCapacity_cutCompl_mul_le ha hb⟩

/-- A cut of `Y` is a non-constant element of `booleanRing Y`. -/
def IsGraphCut (Y : Graph α β) (s : V(Y) → ZMod 2) : Prop :=
  s ∈ booleanRing Y ∧ ¬ IsConstantCut s

/-- Definitional unfolding of `TreeSet.IsGraphCut`. -/
lemma isGraphCut_def (Y : Graph α β) (s : V(Y) → ZMod 2) :
    IsGraphCut Y s = (s ∈ booleanRing Y ∧ ¬ IsConstantCut s) := rfl

lemma isGraphCut_iff {Y : Graph α β} {s : V(Y) → ZMod 2} :
    IsGraphCut Y s ↔ s ∈ booleanRing Y ∧ ¬ IsConstantCut s := Iff.rfl

lemma IsGraphCut.mem_booleanRing {Y : Graph α β} {s : V(Y) → ZMod 2} (hs : IsGraphCut Y s) :
    s ∈ booleanRing Y := hs.1

lemma IsGraphCut.not_isConstantCut {Y : Graph α β} {s : V(Y) → ZMod 2} (hs : IsGraphCut Y s) :
    ¬ IsConstantCut s := hs.2

lemma IsGraphCut.cutCompl {Y : Graph α β} {s : V(Y) → ZMod 2} (hs : IsGraphCut Y s) :
    IsGraphCut Y (cutCompl s) :=
  ⟨cutCompl_mem_booleanRing hs.1, isConstantCut_cutCompl_iff.not.mpr hs.2⟩

@[simp, grind =] lemma isGraphCut_cutCompl_iff {Y : Graph α β} {s : V(Y) → ZMod 2} :
    IsGraphCut Y (cutCompl s) ↔ IsGraphCut Y s := by
  rw [isGraphCut_iff, isGraphCut_iff, cutCompl_mem_booleanRing_iff, isConstantCut_cutCompl_iff]

@[simp] lemma not_isGraphCut_zero (Y : Graph α β) : ¬ IsGraphCut Y 0 :=
  fun h ↦ h.2 isConstantCut_zero

@[simp] lemma not_isGraphCut_one (Y : Graph α β) : ¬ IsGraphCut Y 1 :=
  fun h ↦ h.2 isConstantCut_one

lemma IsGraphCut.cutCapacity_pos {Y : Graph α β} (hY : Y.Connected) {s : V(Y) → ZMod 2}
    (hs : IsGraphCut Y s) : 0 < cutCapacity Y s :=
  (cutCapacity_pos_iff hY hs.1).mpr hs.2

/-- Elements of `booleanRing Y` whose coboundary contains at most `n` edges. -/
def cutsOfCapacityLe (Y : Graph α β) (n : ℕ) : Set (V(Y) → ZMod 2) :=
  {s ∈ booleanRing Y | cutCapacity Y s ≤ n}

/-- Definitional unfolding of `TreeSet.cutsOfCapacityLe`. -/
lemma cutsOfCapacityLe_def (Y : Graph α β) (n : ℕ) :
    cutsOfCapacityLe Y n = {s ∈ booleanRing Y | cutCapacity Y s ≤ n} := rfl

@[simp, grind =] lemma mem_cutsOfCapacityLe_iff {Y : Graph α β} {n : ℕ} {s : V(Y) → ZMod 2} :
    s ∈ cutsOfCapacityLe Y n ↔ s ∈ booleanRing Y ∧ cutCapacity Y s ≤ n := Iff.rfl

lemma zero_mem_cutsOfCapacityLe (Y : Graph α β) (n : ℕ) : 0 ∈ cutsOfCapacityLe Y n :=
  ⟨(booleanRing Y).zero_mem, by simp⟩

lemma one_mem_cutsOfCapacityLe (Y : Graph α β) (n : ℕ) : 1 ∈ cutsOfCapacityLe Y n :=
  ⟨(booleanRing Y).one_mem, by simp⟩

@[grind =] lemma cutCompl_mem_cutsOfCapacityLe_iff {Y : Graph α β} {n : ℕ}
    {s : V(Y) → ZMod 2} :
    cutCompl s ∈ cutsOfCapacityLe Y n ↔ s ∈ cutsOfCapacityLe Y n := by
  simp [mem_cutsOfCapacityLe_iff]

lemma cutsOfCapacityLe_subset_booleanRing (Y : Graph α β) (n : ℕ) :
    cutsOfCapacityLe Y n ⊆ booleanRing Y := fun _ hs ↦ hs.1

lemma cutsOfCapacityLe_mono {Y : Graph α β} {m n : ℕ} (hmn : m ≤ n) :
    cutsOfCapacityLe Y m ⊆ cutsOfCapacityLe Y n := fun _ ⟨hs, hle⟩ ↦ ⟨hs, hle.trans hmn⟩

/-- The Dicks–Dunwoody bounded-capacity Boolean subring $\mathcal{B}_n(Y)$, generated inside
`V(Y) → ZMod 2` by `cutsOfCapacityLe Y n`. -/
def boundedBooleanRing (Y : Graph α β) (n : ℕ) : Subring (V(Y) → ZMod 2) :=
  Subring.closure (cutsOfCapacityLe Y n)

/-- Definitional unfolding of `TreeSet.boundedBooleanRing`. -/
lemma boundedBooleanRing_def (Y : Graph α β) (n : ℕ) :
    boundedBooleanRing Y n = Subring.closure (cutsOfCapacityLe Y n) := rfl

lemma subset_boundedBooleanRing (Y : Graph α β) (n : ℕ) :
    cutsOfCapacityLe Y n ⊆ boundedBooleanRing Y n := Subring.subset_closure

lemma boundedBooleanRing_le_booleanRing (Y : Graph α β) (n : ℕ) :
    boundedBooleanRing Y n ≤ booleanRing Y :=
  Subring.closure_le.mpr (cutsOfCapacityLe_subset_booleanRing Y n)

lemma boundedBooleanRing_mono {Y : Graph α β} {m n : ℕ} (hmn : m ≤ n) :
    boundedBooleanRing Y m ≤ boundedBooleanRing Y n :=
  Subring.closure_mono (cutsOfCapacityLe_mono hmn)

lemma cutCompl_mem_boundedBooleanRing {Y : Graph α β} {n : ℕ} {s : V(Y) → ZMod 2}
    (hs : s ∈ boundedBooleanRing Y n) : cutCompl s ∈ boundedBooleanRing Y n := by
  rw [cutCompl_def]
  exact (boundedBooleanRing Y n).sub_mem (boundedBooleanRing Y n).one_mem hs

/-- The ascending union of $\mathcal{B}_n(Y)$ over all $n \in \mathbb{N}$ exhausts
$\mathcal{B}(Y)$. -/
theorem iSup_boundedBooleanRing (Y : Graph α β) :
    (⨆ n : ℕ, boundedBooleanRing Y n) = booleanRing Y :=
  le_antisymm (iSup_le (boundedBooleanRing_le_booleanRing Y)) fun s hs ↦
    le_iSup (boundedBooleanRing Y) (cutCapacity Y s) (Subring.subset_closure ⟨hs, le_rfl⟩)

/-- A cut set `E` generates $\mathcal{B}_n(Y)$ as a Boolean subring of `V(Y) → ZMod 2`. -/
def GeneratesBoundedCuts (Y : Graph α β) (n : ℕ) (E : Set (V(Y) → ZMod 2)) : Prop :=
  Subring.closure E = boundedBooleanRing Y n

/-- Definitional unfolding of `TreeSet.GeneratesBoundedCuts`. -/
lemma generatesBoundedCuts_def (Y : Graph α β) (n : ℕ) (E : Set (V(Y) → ZMod 2)) :
    GeneratesBoundedCuts Y n E = (Subring.closure E = boundedBooleanRing Y n) := rfl

lemma generatesBoundedCuts_iff {Y : Graph α β} {n : ℕ} {E : Set (V(Y) → ZMod 2)} :
    GeneratesBoundedCuts Y n E ↔ Subring.closure E = boundedBooleanRing Y n := Iff.rfl

/-- A cut set `E` generates the full Boolean ring $\mathcal{B}(Y)$. -/
def GeneratesBooleanRing (Y : Graph α β) (E : Set (V(Y) → ZMod 2)) : Prop :=
  Subring.closure E = booleanRing Y

/-- Definitional unfolding of `TreeSet.GeneratesBooleanRing`. -/
lemma generatesBooleanRing_def (Y : Graph α β) (E : Set (V(Y) → ZMod 2)) :
    GeneratesBooleanRing Y E = (Subring.closure E = booleanRing Y) := rfl

lemma generatesBooleanRing_iff {Y : Graph α β} {E : Set (V(Y) → ZMod 2)} :
    GeneratesBooleanRing Y E ↔ Subring.closure E = booleanRing Y := Iff.rfl

end CoboundaryAndBooleanRing

section Path4Witness

/-- The 4-vertex path multigraph on `Fin 4` with edge set `Fin 3`, where edge `e` links
`e.castSucc` and `e.succ`. -/
def path4Graph : Graph (Fin 4) (Fin 3) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := s(x, y) = s(e.castSucc, e.succ)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rw [Sym2.eq_iff] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> simp [h2a, h2b]
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨e.castSucc, e.succ, rfl⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Indicator cut of endpoint `0` on `path4Graph`. -/
def path4Cut0 : V(path4Graph) → ZMod 2 := fun u ↦ if u.1 = 0 then 1 else 0

/-- Indicator cut of endpoint `3` on `path4Graph`. -/
def path4Cut3 : V(path4Graph) → ZMod 2 := fun u ↦ if u.1 = 3 then 1 else 0

private lemma cutCoboundary_path4Cut0 :
    cutCoboundary path4Graph path4Cut0 = ({0} : Set (Fin 3)) := by
  ext e
  let u : V(path4Graph) := ⟨e.castSucc, trivial⟩
  let v : V(path4Graph) := ⟨e.succ, trivial⟩
  have hlink : path4Graph.IsLink e u.1 v.1 := rfl
  rw [isLink_mem_cutCoboundary_iff hlink]
  fin_cases e <;> decide

private lemma cutCoboundary_path4Cut3 :
    cutCoboundary path4Graph path4Cut3 = ({2} : Set (Fin 3)) := by
  ext e
  let u : V(path4Graph) := ⟨e.castSucc, trivial⟩
  let v : V(path4Graph) := ⟨e.succ, trivial⟩
  have hlink : path4Graph.IsLink e u.1 v.1 := rfl
  rw [isLink_mem_cutCoboundary_iff hlink]
  fin_cases e <;> decide

/-- Both endpoint cuts `path4Cut0` and `path4Cut3` have capacity `1` in `path4Graph`, yet their sum
`path4Cut0 + path4Cut3` has capacity `2` and therefore lies in `boundedBooleanRing path4Graph 1`
without belonging to `cutsOfCapacityLe path4Graph 1`. -/
theorem add_notMem_cutsOfCapacityLe_path4Graph :
    path4Cut0 ∈ cutsOfCapacityLe path4Graph 1 ∧
      path4Cut3 ∈ cutsOfCapacityLe path4Graph 1 ∧
      path4Cut0 + path4Cut3 ∈ boundedBooleanRing path4Graph 1 ∧
      path4Cut0 + path4Cut3 ∉ cutsOfCapacityLe path4Graph 1 := by
  have h0 : path4Cut0 ∈ cutsOfCapacityLe path4Graph 1 := by
    rw [mem_cutsOfCapacityLe_iff, mem_booleanRing_iff, cutCapacity_def, cutCoboundary_path4Cut0]
    exact ⟨Set.finite_singleton 0, by simp⟩
  have h3 : path4Cut3 ∈ cutsOfCapacityLe path4Graph 1 := by
    rw [mem_cutsOfCapacityLe_iff, mem_booleanRing_iff, cutCapacity_def, cutCoboundary_path4Cut3]
    exact ⟨Set.finite_singleton 2, by simp⟩
  refine ⟨h0, h3,
    (boundedBooleanRing path4Graph 1).add_mem (subset_boundedBooleanRing _ _ h0)
      (subset_boundedBooleanRing _ _ h3), ?_⟩
  rw [mem_cutsOfCapacityLe_iff, cutCapacity_def, cutCoboundary_add, cutCoboundary_path4Cut0,
    cutCoboundary_path4Cut3]
  rintro ⟨-, hle⟩
  have hpair : (({0} : Set (Fin 3)) ∆ ({2} : Set (Fin 3))) = ({0, 2} : Set (Fin 3)) := by
    ext e; simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    fin_cases e <;> decide
  rw [hpair, Set.ncard_pair (by decide)] at hle
  omega

end Path4Witness

/-! ### 2. Rays, Ends `Omega Y`, and Separation on `V(Y) ⊕ Omega Y` -/

section RaysAndEnds
variable {α β : Type*}

/-- A ray in `Y : Graph α β` is an injective sequence of actual vertices whose consecutive vertices
are adjacent in `Y`. -/
def IsGraphRay (Y : Graph α β) (γ : ℕ → V(Y)) : Prop :=
  Function.Injective γ ∧ ∀ k : ℕ, Y.Adj (γ k).1 (γ (k + 1)).1

/-- Definitional unfolding of `TreeSet.IsGraphRay`. -/
lemma isGraphRay_def (Y : Graph α β) (γ : ℕ → V(Y)) :
    IsGraphRay Y γ = (Function.Injective γ ∧ ∀ k : ℕ, Y.Adj (γ k).1 (γ (k + 1)).1) := rfl

lemma isGraphRay_iff {Y : Graph α β} {γ : ℕ → V(Y)} :
    IsGraphRay Y γ ↔ Function.Injective γ ∧ ∀ k : ℕ, Y.Adj (γ k).1 (γ (k + 1)).1 := Iff.rfl

/-- Type of rays `{γ : ℕ → V(Y) // IsGraphRay Y γ}` in a multigraph `Y`. -/
abbrev GraphRay (Y : Graph α β) : Type _ := {γ : ℕ → V(Y) // IsGraphRay Y γ}

lemma GraphRay.injective {Y : Graph α β} (γ : GraphRay Y) : Function.Injective γ.1 := γ.2.1

lemma GraphRay.adj {Y : Graph α β} (γ : GraphRay Y) (k : ℕ) :
    Y.Adj (γ.1 k).1 (γ.1 (k + 1)).1 := γ.2.2 k

private lemma exists_nat_upper_bound_of_finite {S : Set ℕ} (hS : S.Finite) :
    ∃ N : ℕ, ∀ k ≥ N, k ∉ S := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ _ ↦ Set.notMem_empty _⟩
  | @insert m S _ _ ih =>
    obtain ⟨N₀, hN₀⟩ := ih
    refine ⟨max (m + 1) N₀, fun k hk hmem ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hmem with rfl | hkS
    · omega
    · exact hN₀ k (le_of_max_le_right hk) hkS

/-- **Eventual side stabilization**: every cut `s ∈ booleanRing Y` is eventually constant along
every ray `γ : GraphRay Y`. -/
theorem exists_eventually_const_of_mem_booleanRing {Y : Graph α β} {s : V(Y) → ZMod 2}
    (hs : s ∈ booleanRing Y) (γ : GraphRay Y) :
    ∃ b : ZMod 2, ∃ N : ℕ, ∀ k ≥ N, s (γ.1 k) = b := by
  let e : ℕ → β := fun k ↦ Classical.choose (γ.adj k)
  have he : ∀ k : ℕ, Y.IsLink (e k) (γ.1 k).1 (γ.1 (k + 1)).1 :=
    fun k ↦ Classical.choose_spec (γ.adj k)
  have he_inj : Function.Injective e := by
    intro k₁ k₂ h12
    have hl₂ : Y.IsLink (e k₁) (γ.1 k₂).1 (γ.1 (k₂ + 1)).1 := h12 ▸ he k₂
    rcases (he k₁).eq_and_eq_or_eq_and_eq hl₂ with ⟨ha, -⟩ | ⟨ha, hb⟩
    · exact γ.injective (Subtype.ext ha)
    · have h1 := γ.injective (Subtype.ext ha)
      have h2 := γ.injective (Subtype.ext hb)
      omega
  let J : Set ℕ := {k : ℕ | s (γ.1 k) ≠ s (γ.1 (k + 1))}
  have hJ_sub : e '' J ⊆ cutCoboundary Y s := by
    rintro _ ⟨k, hk, rfl⟩; exact (isLink_mem_cutCoboundary_iff (he k)).mpr hk
  have hJ_fin : J.Finite := (hs.subset hJ_sub).of_finite_image he_inj.injOn
  obtain ⟨N, hN⟩ := exists_nat_upper_bound_of_finite hJ_fin
  refine ⟨s (γ.1 N), N, fun k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : ¬ s (γ.1 (N + d)) ≠ s (γ.1 (N + d + 1)) := hN (N + d) (by omega)
    push Not at hstep
    exact hstep.symm.trans (ih (by omega))

/-- Evaluation of a cut `s : V(Y) → ZMod 2` on a ray `γ : GraphRay Y`, equal to `1` when `γ` visits
`cutSupport s` infinitely often and `0` otherwise. -/
noncomputable def rayEval (Y : Graph α β) (s : V(Y) → ZMod 2) (γ : GraphRay Y) : ZMod 2 :=
  @ite _ ({k : ℕ | s (γ.1 k) = 1}.Infinite) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `TreeSet.rayEval`. -/
lemma rayEval_def (Y : Graph α β) (s : V(Y) → ZMod 2) (γ : GraphRay Y) :
    rayEval Y s γ =
      @ite _ ({k : ℕ | s (γ.1 k) = 1}.Infinite) (Classical.propDecidable _) 1 0 := rfl

private lemma infinite_of_eventually {P : ℕ → Prop} {N : ℕ} (h : ∀ k ≥ N, P k) :
    {k : ℕ | P k}.Infinite :=
  Set.infinite_of_injective_forall_mem (add_right_injective N)
    fun m ↦ h (N + m) (Nat.le_add_right N m)

private lemma not_infinite_of_eventually_not {P : ℕ → Prop} {N : ℕ} (h : ∀ k ≥ N, ¬ P k) :
    ¬ {k : ℕ | P k}.Infinite := by
  refine ((Finset.finite_toSet (Finset.range N)).subset fun k hk ↦ ?_).not_infinite
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  exact h k (Nat.le_of_not_lt hge) hk

private lemma eq_of_eventually_eq {f : ℕ → ZMod 2} {b₁ b₂ : ZMod 2} {N₁ N₂ : ℕ}
    (h₁ : ∀ k ≥ N₁, f k = b₁) (h₂ : ∀ k ≥ N₂, f k = b₂) : b₁ = b₂ :=
  (h₁ (max N₁ N₂) (le_max_left _ _)).symm.trans (h₂ (max N₁ N₂) (le_max_right _ _))

/-- Every cut `s ∈ booleanRing Y` eventually equals `rayEval Y s γ` along any ray `γ`. -/
lemma exists_eventually_eq_rayEval {Y : Graph α β} {s : V(Y) → ZMod 2}
    (hs : s ∈ booleanRing Y) (γ : GraphRay Y) :
    ∃ N : ℕ, ∀ k ≥ N, s (γ.1 k) = rayEval Y s γ := by
  obtain ⟨b, N, hN⟩ := exists_eventually_const_of_mem_booleanRing hs γ
  rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · have hni : ¬ {k : ℕ | s (γ.1 k) = 1}.Infinite :=
      not_infinite_of_eventually_not fun k hk h1 ↦ absurd ((hN k hk).symm.trans h1) (by decide)
    exact ⟨N, fun k hk ↦ by simp [rayEval_def, hni, hN k hk]⟩
  · have hinf : {k : ℕ | s (γ.1 k) = 1}.Infinite := infinite_of_eventually hN
    exact ⟨N, fun k hk ↦ by simp [rayEval_def, hinf, hN k hk]⟩

lemma rayEval_eq_iff_eventually {Y : Graph α β} {s : V(Y) → ZMod 2} (hs : s ∈ booleanRing Y)
    (γ : GraphRay Y) (b : ZMod 2) :
    rayEval Y s γ = b ↔ ∃ N : ℕ, ∀ k ≥ N, s (γ.1 k) = b := by
  obtain ⟨N₀, hN₀⟩ := exists_eventually_eq_rayEval hs γ
  exact ⟨fun hb ↦ ⟨N₀, fun k hk ↦ (hN₀ k hk).trans hb⟩,
    fun ⟨N, hN⟩ ↦ eq_of_eventually_eq hN₀ hN⟩

/-- For `s ∈ booleanRing Y`, `rayEval Y s γ = 1` if and only if `s` is eventually `1` along `γ`. -/
theorem rayEval_eq_one_iff {Y : Graph α β} {s : V(Y) → ZMod 2} (hs : s ∈ booleanRing Y)
    (γ : GraphRay Y) : rayEval Y s γ = 1 ↔ ∃ N : ℕ, ∀ k ≥ N, s (γ.1 k) = 1 :=
  rayEval_eq_iff_eventually hs γ 1

/-- For `s ∈ booleanRing Y`, `rayEval Y s γ = 0` if and only if `s` is eventually `0` along `γ`. -/
theorem rayEval_eq_zero_iff {Y : Graph α β} {s : V(Y) → ZMod 2} (hs : s ∈ booleanRing Y)
    (γ : GraphRay Y) : rayEval Y s γ = 0 ↔ ∃ N : ℕ, ∀ k ≥ N, s (γ.1 k) = 0 :=
  rayEval_eq_iff_eventually hs γ 0

@[simp, grind =] lemma rayEval_zero (Y : Graph α β) (γ : GraphRay Y) : rayEval Y 0 γ = 0 :=
  (rayEval_eq_zero_iff (booleanRing Y).zero_mem γ).mpr ⟨0, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma rayEval_one (Y : Graph α β) (γ : GraphRay Y) : rayEval Y 1 γ = 1 :=
  (rayEval_eq_one_iff (booleanRing Y).one_mem γ).mpr ⟨0, fun _ _ ↦ rfl⟩

/-- `TreeSet.rayEval` commutes with `TreeSet.cutCompl` on `booleanRing Y`. -/
theorem rayEval_cutCompl {Y : Graph α β} {s : V(Y) → ZMod 2} (hs : s ∈ booleanRing Y)
    (γ : GraphRay Y) : rayEval Y (cutCompl s) γ = 1 - rayEval Y s γ := by
  obtain ⟨N, hN⟩ := exists_eventually_eq_rayEval hs γ
  exact (rayEval_eq_iff_eventually (cutCompl_mem_booleanRing hs) γ _).mpr
    ⟨N, fun k hk ↦ by rw [cutCompl_apply, hN k hk]⟩

/-- `TreeSet.rayEval` preserves addition on `booleanRing Y`. -/
theorem rayEval_add {Y : Graph α β} {a b : V(Y) → ZMod 2}
    (ha : a ∈ booleanRing Y) (hb : b ∈ booleanRing Y) (γ : GraphRay Y) :
    rayEval Y (a + b) γ = rayEval Y a γ + rayEval Y b γ := by
  obtain ⟨N₁, hN₁⟩ := exists_eventually_eq_rayEval ha γ
  obtain ⟨N₂, hN₂⟩ := exists_eventually_eq_rayEval hb γ
  exact (rayEval_eq_iff_eventually ((booleanRing Y).add_mem ha hb) γ _).mpr
    ⟨max N₁ N₂, fun k hk ↦ by
      rw [Pi.add_apply, hN₁ k (le_of_max_le_left hk), hN₂ k (le_of_max_le_right hk)]⟩

/-- `TreeSet.rayEval` preserves multiplication on `booleanRing Y`. -/
theorem rayEval_mul {Y : Graph α β} {a b : V(Y) → ZMod 2}
    (ha : a ∈ booleanRing Y) (hb : b ∈ booleanRing Y) (γ : GraphRay Y) :
    rayEval Y (a * b) γ = rayEval Y a γ * rayEval Y b γ := by
  obtain ⟨N₁, hN₁⟩ := exists_eventually_eq_rayEval ha γ
  obtain ⟨N₂, hN₂⟩ := exists_eventually_eq_rayEval hb γ
  exact (rayEval_eq_iff_eventually ((booleanRing Y).mul_mem ha hb) γ _).mpr
    ⟨max N₁ N₂, fun k hk ↦ by
      rw [Pi.mul_apply, hN₁ k (le_of_max_le_left hk), hN₂ k (le_of_max_le_right hk)]⟩

/-- Ray equivalence on `GraphRay Y`: two rays represent the same end of `Y` when every element of
`booleanRing Y` assigns them the same asymptotic side. -/
def GraphRayEquiv (Y : Graph α β) (γ₁ γ₂ : GraphRay Y) : Prop :=
  ∀ s ∈ booleanRing Y, rayEval Y s γ₁ = rayEval Y s γ₂

/-- Definitional unfolding of `TreeSet.GraphRayEquiv`. -/
lemma graphRayEquiv_def (Y : Graph α β) (γ₁ γ₂ : GraphRay Y) :
    GraphRayEquiv Y γ₁ γ₂ = (∀ s ∈ booleanRing Y, rayEval Y s γ₁ = rayEval Y s γ₂) := rfl

/-- Two rays are equivalent over `booleanRing Y` if and only if no cut `IsGraphCut Y s` separates
them. -/
theorem graphRayEquiv_iff_forall_isGraphCut {Y : Graph α β} {γ₁ γ₂ : GraphRay Y} :
    GraphRayEquiv Y γ₁ γ₂ ↔ ∀ s, IsGraphCut Y s → rayEval Y s γ₁ = rayEval Y s γ₂ := by
  refine ⟨fun h s hs ↦ h s hs.1, fun h s hs ↦ ?_⟩
  by_cases hconst : IsConstantCut s
  · rcases isConstantCut_iff.mp hconst with rfl | rfl <;> simp
  · exact h s ⟨hs, hconst⟩

lemma graphRayEquiv_equivalence (Y : Graph α β) : Equivalence (GraphRayEquiv Y) where
  refl _ _ _ := rfl
  symm h s hs := (h s hs).symm
  trans h₁₂ h₂₃ s hs := (h₁₂ s hs).trans (h₂₃ s hs)

/-- Setoid on `GraphRay Y` induced by `TreeSet.GraphRayEquiv`. -/
def graphRaySetoid (Y : Graph α β) : Setoid (GraphRay Y) where
  r := GraphRayEquiv Y
  iseqv := graphRayEquiv_equivalence Y

/-- Space of ends $\Omega Y$ of a multigraph `Y`, defined as the quotient of `GraphRay Y` by
`TreeSet.graphRaySetoid Y`. -/
def Omega (Y : Graph α β) : Type _ := Quotient (graphRaySetoid Y)

/-- Evaluation of `s ∈ booleanRing Y` at an end `ω : Omega Y`. -/
noncomputable def endEval (Y : Graph α β) (s : V(Y) → ZMod 2) (hs : s ∈ booleanRing Y)
    (ω : Omega Y) : ZMod 2 :=
  Quotient.liftOn ω (rayEval Y s) fun _ _ h ↦ h s hs

/-- Definitional unfolding of `TreeSet.endEval`. -/
lemma endEval_def (Y : Graph α β) (s : V(Y) → ZMod 2) (hs : s ∈ booleanRing Y) (ω : Omega Y) :
    endEval Y s hs ω = Quotient.liftOn ω (rayEval Y s) (fun _ _ h ↦ h s hs) := rfl

@[simp, grind =] lemma endEval_mk (Y : Graph α β) (s : V(Y) → ZMod 2) (hs : s ∈ booleanRing Y)
    (γ : GraphRay Y) : endEval Y s hs (Quotient.mk (graphRaySetoid Y) γ) = rayEval Y s γ := rfl

@[simp, grind =] lemma endEval_zero (Y : Graph α β) (h0 : (0 : V(Y) → ZMod 2) ∈ booleanRing Y)
    (ω : Omega Y) : endEval Y 0 h0 ω = 0 := Quotient.inductionOn ω fun γ ↦ rayEval_zero Y γ

@[simp, grind =] lemma endEval_one (Y : Graph α β) (h1 : (1 : V(Y) → ZMod 2) ∈ booleanRing Y)
    (ω : Omega Y) : endEval Y 1 h1 ω = 1 := Quotient.inductionOn ω fun γ ↦ rayEval_one Y γ

@[simp, grind =] lemma endEval_cutCompl (Y : Graph α β) {s : V(Y) → ZMod 2}
    (hsc : cutCompl s ∈ booleanRing Y) (ω : Omega Y) :
    endEval Y (cutCompl s) hsc ω = 1 - endEval Y s (cutCompl_mem_booleanRing_iff.mp hsc) ω :=
  Quotient.inductionOn ω fun γ ↦ rayEval_cutCompl (cutCompl_mem_booleanRing_iff.mp hsc) γ

lemma endEval_add {Y : Graph α β} {a b : V(Y) → ZMod 2}
    (ha : a ∈ booleanRing Y) (hb : b ∈ booleanRing Y) (hab : a + b ∈ booleanRing Y)
    (ω : Omega Y) : endEval Y (a + b) hab ω = endEval Y a ha ω + endEval Y b hb ω :=
  Quotient.inductionOn ω fun γ ↦ rayEval_add ha hb γ

lemma endEval_mul {Y : Graph α β} {a b : V(Y) → ZMod 2}
    (ha : a ∈ booleanRing Y) (hb : b ∈ booleanRing Y) (hab : a * b ∈ booleanRing Y)
    (ω : Omega Y) : endEval Y (a * b) hab ω = endEval Y a ha ω * endEval Y b hb ω :=
  Quotient.inductionOn ω fun γ ↦ rayEval_mul ha hb γ

/-- Extended evaluation of `s ∈ booleanRing Y` on `V(Y) ⊕ Omega Y`. -/
noncomputable def extendedEval (Y : Graph α β) (s : V(Y) → ZMod 2) (hs : s ∈ booleanRing Y) :
    V(Y) ⊕ Omega Y → ZMod 2 := Sum.elim s (endEval Y s hs)

/-- Definitional unfolding of `TreeSet.extendedEval`. -/
lemma extendedEval_def (Y : Graph α β) (s : V(Y) → ZMod 2) (hs : s ∈ booleanRing Y) :
    extendedEval Y s hs = Sum.elim s (endEval Y s hs) := rfl

@[simp, grind =] lemma extendedEval_inl (Y : Graph α β) (s : V(Y) → ZMod 2)
    (hs : s ∈ booleanRing Y) (u : V(Y)) : extendedEval Y s hs (Sum.inl u) = s u := rfl

@[simp, grind =] lemma extendedEval_inr (Y : Graph α β) (s : V(Y) → ZMod 2)
    (hs : s ∈ booleanRing Y) (ω : Omega Y) :
    extendedEval Y s hs (Sum.inr ω) = endEval Y s hs ω := rfl

@[simp, grind =] lemma extendedEval_zero (Y : Graph α β)
    (h0 : (0 : V(Y) → ZMod 2) ∈ booleanRing Y) : extendedEval Y 0 h0 = 0 := by
  ext x; rcases x with u | ω <;> simp

@[simp, grind =] lemma extendedEval_one (Y : Graph α β)
    (h1 : (1 : V(Y) → ZMod 2) ∈ booleanRing Y) : extendedEval Y 1 h1 = 1 := by
  ext x; rcases x with u | ω <;> simp

@[simp, grind =] lemma extendedEval_cutCompl (Y : Graph α β) {s : V(Y) → ZMod 2}
    (hsc : cutCompl s ∈ booleanRing Y) :
    extendedEval Y (cutCompl s) hsc =
      cutCompl (extendedEval Y s (cutCompl_mem_booleanRing_iff.mp hsc)) := by
  ext x; rcases x with u | ω <;> simp

lemma extendedEval_add {Y : Graph α β} {a b : V(Y) → ZMod 2}
    (ha : a ∈ booleanRing Y) (hb : b ∈ booleanRing Y) (hab : a + b ∈ booleanRing Y) :
    extendedEval Y (a + b) hab = extendedEval Y a ha + extendedEval Y b hb := by
  ext (u | ω)
  · rfl
  · exact endEval_add ha hb hab ω

lemma extendedEval_mul {Y : Graph α β} {a b : V(Y) → ZMod 2}
    (ha : a ∈ booleanRing Y) (hb : b ∈ booleanRing Y) (hab : a * b ∈ booleanRing Y) :
    extendedEval Y (a * b) hab = extendedEval Y a ha * extendedEval Y b hb := by
  ext (u | ω)
  · rfl
  · exact endEval_mul ha hb hab ω

/-- `TreeSet.extendedEval` preserves and reflects `TreeSet.CutLe` on `booleanRing Y`. -/
@[simp, grind =] theorem cutLe_extendedEval_iff {Y : Graph α β} {a b : V(Y) → ZMod 2}
    (ha : a ∈ booleanRing Y) (hb : b ∈ booleanRing Y) :
    CutLe (extendedEval Y a ha) (extendedEval Y b hb) ↔ CutLe a b := by
  have hbc : cutCompl b ∈ booleanRing Y := cutCompl_mem_booleanRing hb
  have habc : a * cutCompl b ∈ booleanRing Y := (booleanRing Y).mul_mem ha hbc
  rw [cutLe_iff, cutLe_iff, ← extendedEval_cutCompl Y hbc, ← extendedEval_mul ha hbc habc]
  refine ⟨fun h ↦ funext fun u ↦ congr_fun h (Sum.inl u), fun h ↦ ?_⟩
  have h0 : (0 : V(Y) → ZMod 2) ∈ booleanRing Y := (booleanRing Y).zero_mem
  have heq : extendedEval Y (a * cutCompl b) habc = extendedEval Y 0 h0 := by congr 1
  exact heq.trans (extendedEval_zero Y h0)

/-- A cut `s` separates `u, v ∈ V(Y) ⊕ Omega Y` when `s ∈ booleanRing Y` and `extendedEval` assigns
distinct values to `u` and `v`. -/
def Separates (Y : Graph α β) (s : V(Y) → ZMod 2) (u v : V(Y) ⊕ Omega Y) : Prop :=
  ∃ hs : s ∈ booleanRing Y, extendedEval Y s hs u ≠ extendedEval Y s hs v

/-- Definitional unfolding of `TreeSet.Separates`. -/
lemma separates_def (Y : Graph α β) (s : V(Y) → ZMod 2) (u v : V(Y) ⊕ Omega Y) :
    Separates Y s u v =
      (∃ hs : s ∈ booleanRing Y, extendedEval Y s hs u ≠ extendedEval Y s hs v) := rfl

lemma separates_iff {Y : Graph α β} {s : V(Y) → ZMod 2} {u v : V(Y) ⊕ Omega Y} :
    Separates Y s u v ↔
      ∃ hs : s ∈ booleanRing Y, extendedEval Y s hs u ≠ extendedEval Y s hs v := Iff.rfl

lemma separates_iff_of_mem_booleanRing {Y : Graph α β} {s : V(Y) → ZMod 2}
    (hs : s ∈ booleanRing Y) {u v : V(Y) ⊕ Omega Y} :
    Separates Y s u v ↔ extendedEval Y s hs u ≠ extendedEval Y s hs v :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hs, h⟩⟩

lemma Separates.mem_booleanRing {Y : Graph α β} {s : V(Y) → ZMod 2} {u v : V(Y) ⊕ Omega Y}
    (h : Separates Y s u v) : s ∈ booleanRing Y := h.1

lemma Separates.isGraphCut {Y : Graph α β} {s : V(Y) → ZMod 2} {u v : V(Y) ⊕ Omega Y}
    (h : Separates Y s u v) : IsGraphCut Y s := by
  obtain ⟨hs, hne⟩ := h; refine ⟨hs, ?_⟩; rintro (rfl | rfl) <;> simp at hne

@[symm] theorem Separates.symm {Y : Graph α β} {s : V(Y) → ZMod 2} {u v : V(Y) ⊕ Omega Y}
    (h : Separates Y s u v) : Separates Y s v u := ⟨h.1, h.2.symm⟩

lemma separates_comm {Y : Graph α β} {s : V(Y) → ZMod 2} {u v : V(Y) ⊕ Omega Y} :
    Separates Y s u v ↔ Separates Y s v u := ⟨Separates.symm, Separates.symm⟩

@[simp] lemma not_separates_self (Y : Graph α β) (s : V(Y) → ZMod 2) (u : V(Y) ⊕ Omega Y) :
    ¬ Separates Y s u u := fun ⟨_, h⟩ ↦ h rfl

@[simp] lemma not_separates_zero (Y : Graph α β) (u v : V(Y) ⊕ Omega Y) : ¬ Separates Y 0 u v := by
  rintro ⟨_, hne⟩; simp at hne

@[simp] lemma not_separates_one (Y : Graph α β) (u v : V(Y) ⊕ Omega Y) : ¬ Separates Y 1 u v := by
  rintro ⟨_, hne⟩; simp at hne

@[simp, grind =] lemma separates_cutCompl_iff {Y : Graph α β} {s : V(Y) → ZMod 2}
    {u v : V(Y) ⊕ Omega Y} : Separates Y (cutCompl s) u v ↔ Separates Y s u v := by
  have hmp : ∀ {t : V(Y) → ZMod 2}, Separates Y (cutCompl t) u v → Separates Y t u v := by
    rintro t ⟨htc, hne⟩
    refine ⟨cutCompl_mem_booleanRing_iff.mp htc, ?_⟩
    rw [extendedEval_cutCompl Y htc, cutCompl_apply, cutCompl_apply] at hne
    exact fun heq ↦ hne (congr_arg (1 - ·) heq)
  exact ⟨hmp, fun h ↦ hmp (by rwa [cutCompl_cutCompl])⟩

@[simp, grind =] lemma separates_inl_inl_iff {Y : Graph α β} {s : V(Y) → ZMod 2} {x y : V(Y)} :
    Separates Y s (Sum.inl x) (Sum.inl y) ↔ s ∈ booleanRing Y ∧ s x ≠ s y :=
  ⟨fun ⟨hs, h⟩ ↦ ⟨hs, h⟩, fun ⟨hs, h⟩ ↦ ⟨hs, h⟩⟩

/-- In a connected multigraph `Y`, if every actual edge is cut by only finitely many elements of a
cut family `E`, then any two actual vertices of `Y` are separated by only finitely many elements of
`E`. -/
theorem finite_separating_of_finite_cutting_edge {Y : Graph α β} (hY : Y.Connected)
    {E : Set (V(Y) → ZMod 2)} (hfin : ∀ e ∈ E(Y), {s ∈ E | e ∈ cutCoboundary Y s}.Finite)
    (u v : V(Y)) : {s : E | s.1 u ≠ s.1 v}.Finite := by
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hY.reachable u.2 v.2)
  have hS : {s ∈ E | s u ≠ s v}.Finite := by
    refine ((List.finite_toSet p.edges).biUnion fun e hep ↦
      hfin e (p.edges_subset_edgeSet hep)).subset ?_
    rintro s ⟨hsE, hne⟩
    obtain ⟨e, hep, hec⟩ := exists_mem_edges_mem_cutCoboundary s p hne
    exact Set.mem_biUnion hep ⟨hsE, hec⟩
  exact (hS.preimage Subtype.val_injective.injOn).subset fun s hs ↦ ⟨s.2, hs⟩

end RaysAndEnds

/-! ### 3. Multigraph Isomorphism Transport (`Graph.Iso`) -/

section IsomorphismTransport

/-- Ring isomorphism `(V → ZMod 2) ≃+* (V' → ZMod 2)` induced by an equivalence `e : V ≃ V'`. -/
def mapCutRingEquiv {V V' : Type*} (e : V ≃ V') : (V → ZMod 2) ≃+* (V' → ZMod 2) where
  toEquiv := mapCutEquiv e
  map_mul' := mapCut_mul e
  map_add' := mapCut_add e

@[simp, grind =] lemma mapCutRingEquiv_apply {V V' : Type*} (e : V ≃ V') (a : V → ZMod 2) :
    mapCutRingEquiv e a = mapCut e a := rfl

@[simp, grind =] lemma mapCutRingEquiv_symm_apply {V V' : Type*} (e : V ≃ V') (b : V' → ZMod 2) :
    (mapCutRingEquiv e).symm b = mapCut e.symm b := rfl

private lemma subring_map_ringEquiv_injective {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    {K₁ K₂ : Subring R} (h : K₁.map e.toRingHom = K₂.map e.toRingHom) : K₁ = K₂ := by
  ext x
  have hmem : e x ∈ K₁.map e.toRingHom ↔ e x ∈ K₂.map e.toRingHom := by rw [h]
  simp only [Subring.mem_map, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    e.injective.eq_iff, exists_eq_right] at hmem
  exact hmem

variable {α β α' β' : Type*} {Y : Graph α β} {Y' : Graph α' β'}

lemma iso_symm_vertexEquiv (φ : Graph.Iso Y Y') :
    φ.symm.vertexEquiv = φ.vertexEquiv.symm := by ext x; simp

lemma iso_map_adj_iff (φ : Graph.Iso Y Y') (u v : V(Y)) :
    Y'.Adj (φ.vertexEquiv u).1 (φ.vertexEquiv v).1 ↔ Y.Adj u.1 v.1 := by
  refine ⟨fun ⟨e', he'⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ⟨(φ.edgeEquiv ⟨e, he.edge_mem⟩).1,
    (φ.map_isLink_iff ⟨e, he.edge_mem⟩ u v).mpr he⟩⟩
  refine ⟨(φ.edgeEquiv.symm ⟨e', he'.edge_mem⟩).1, ?_⟩
  apply (φ.map_isLink_iff (φ.edgeEquiv.symm ⟨e', he'.edge_mem⟩) u v).mp
  simpa only [Equiv.apply_symm_apply] using he'

/-- `TreeSet.vertexSupport` commutes with `Graph.Iso.mapVertexSet` under `mapCut φ.vertexEquiv`. -/
@[simp, grind =] theorem vertexSupport_mapCut (φ : Graph.Iso Y Y') (s : V(Y) → ZMod 2) :
    vertexSupport Y' (mapCut φ.vertexEquiv s) = φ.mapVertexSet (vertexSupport Y s) := by
  ext y
  by_cases hy : y ∈ V(Y')
  · let u' : V(Y') := ⟨y, hy⟩
    have hu' : (u' : α') = y := rfl
    rw [← hu', φ.mem_mapVertexSet_iff, coe_mem_vertexSupport_iff, coe_mem_vertexSupport_iff,
      mapCut_apply]
  · exact iff_of_false (fun h ↦ hy (vertexSupport_subset_vertexSet Y' _ h))
      (fun h ↦ hy (φ.mapVertexSet_subset_vertexSet _ h))

/-- `TreeSet.cutCoboundary` commutes with `Graph.Iso.mapEdgeSet` under `mapCut φ.vertexEquiv`. -/
@[simp, grind =] theorem cutCoboundary_mapCut (φ : Graph.Iso Y Y') (s : V(Y) → ZMod 2) :
    cutCoboundary Y' (mapCut φ.vertexEquiv s) = φ.mapEdgeSet (cutCoboundary Y s) := by
  ext e'
  by_cases he' : e' ∈ E(Y')
  · let d' : E(Y') := ⟨e', he'⟩
    have hd' : (d' : β') = e' := rfl
    rw [← hd', φ.mem_mapEdgeSet_iff, mem_cutCoboundary_iff, mem_cutCoboundary_iff]
    constructor
    · rintro ⟨u', v', huv', hne⟩
      refine ⟨φ.vertexEquiv.symm u', φ.vertexEquiv.symm v', ?_, hne⟩
      simpa only [Graph.Iso.symm_edgeEquiv, Graph.Iso.symm_vertexEquiv,
        Subtype.coe_eta] using φ.symm.map_isLink huv'
    · rintro ⟨u, v, huv, hne⟩
      refine ⟨φ.vertexEquiv u, φ.vertexEquiv v, ?_, ?_⟩
      · simpa only [Equiv.apply_symm_apply] using
          (φ.map_isLink_iff (φ.edgeEquiv.symm d') u v).mpr huv
      · simpa only [mapCut_apply, Equiv.symm_apply_apply] using hne
  · exact iff_of_false (fun h ↦ he' (cutCoboundary_subset_edgeSet Y' _ h))
      (fun h ↦ he' (φ.mapEdgeSet_subset_edgeSet _ h))

/-- Equivalence between `cutCoboundary Y s` and `cutCoboundary Y' (mapCut φ.vertexEquiv s)` induced
by `φ.edgeEquiv`. -/
def cutCoboundaryEquiv (φ : Graph.Iso Y Y') (s : V(Y) → ZMod 2) :
    cutCoboundary Y s ≃ cutCoboundary Y' (mapCut φ.vertexEquiv s) where
  toFun e := ⟨(φ.edgeEquiv ⟨e.1, cutCoboundary_subset_edgeSet Y s e.2⟩).1, by
    rw [cutCoboundary_mapCut, φ.mem_mapEdgeSet_iff, Equiv.symm_apply_apply]; exact e.2⟩
  invFun e' := ⟨(φ.edgeEquiv.symm ⟨e'.1, cutCoboundary_subset_edgeSet Y' _ e'.2⟩).1, by
    have hm : e'.1 ∈ φ.mapEdgeSet (cutCoboundary Y s) := cutCoboundary_mapCut φ s ▸ e'.2
    exact (φ.mem_mapEdgeSet_iff (cutCoboundary Y s)
      ⟨e'.1, cutCoboundary_subset_edgeSet Y' _ e'.2⟩).mp hm⟩
  left_inv e := Subtype.ext (by simp)
  right_inv e' := Subtype.ext (by simp)

/-- `TreeSet.cutCapacity` is invariant under `mapCut φ.vertexEquiv` along `φ : Graph.Iso Y Y'`. -/
@[simp, grind =] theorem cutCapacity_mapCut (φ : Graph.Iso Y Y') (s : V(Y) → ZMod 2) :
    cutCapacity Y' (mapCut φ.vertexEquiv s) = cutCapacity Y s := by
  rw [cutCapacity_def, cutCapacity_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (cutCoboundaryEquiv φ s).symm

@[simp, grind =] theorem mem_booleanRing_mapCut_iff (φ : Graph.Iso Y Y') {s : V(Y) → ZMod 2} :
    mapCut φ.vertexEquiv s ∈ booleanRing Y' ↔ s ∈ booleanRing Y := by
  rw [mem_booleanRing_iff, mem_booleanRing_iff, ← Set.finite_coe_iff, ← Set.finite_coe_iff]
  exact (cutCoboundaryEquiv φ s).symm.finite_iff

@[simp] theorem map_booleanRing (φ : Graph.Iso Y Y') :
    (booleanRing Y).map (↑(mapCutRingEquiv φ.vertexEquiv) :
        (V(Y) → ZMod 2) →+* (V(Y') → ZMod 2)) = booleanRing Y' := by
  ext t
  simp only [Subring.mem_map, RingHom.coe_coe, mapCutRingEquiv_apply]
  refine ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ (mem_booleanRing_mapCut_iff φ).mpr hs, fun ht ↦ ?_⟩
  refine ⟨mapCut φ.vertexEquiv.symm t, ?_, mapCut_mapCut_symm φ.vertexEquiv t⟩
  rw [← iso_symm_vertexEquiv φ]
  exact (mem_booleanRing_mapCut_iff φ.symm).mpr ht

@[simp, grind =] theorem isGraphCut_mapCut_iff (φ : Graph.Iso Y Y') {s : V(Y) → ZMod 2} :
    IsGraphCut Y' (mapCut φ.vertexEquiv s) ↔ IsGraphCut Y s := by
  rw [isGraphCut_iff, isGraphCut_iff, mem_booleanRing_mapCut_iff, isConstantCut_mapCut_iff]

@[grind =] theorem mem_cutsOfCapacityLe_mapCut_iff (φ : Graph.Iso Y Y') {n : ℕ}
    {s : V(Y) → ZMod 2} :
    mapCut φ.vertexEquiv s ∈ cutsOfCapacityLe Y' n ↔ s ∈ cutsOfCapacityLe Y n := by
  simp [mem_cutsOfCapacityLe_iff]

@[simp, grind =] theorem image_mapCut_cutsOfCapacityLe (φ : Graph.Iso Y Y') (n : ℕ) :
    mapCut φ.vertexEquiv '' cutsOfCapacityLe Y n = cutsOfCapacityLe Y' n := by
  ext t
  refine ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ (mem_cutsOfCapacityLe_mapCut_iff φ).mpr hs, fun ht ↦ ?_⟩
  refine ⟨mapCut φ.vertexEquiv.symm t, ?_, mapCut_mapCut_symm φ.vertexEquiv t⟩
  rw [← iso_symm_vertexEquiv φ]
  exact (mem_cutsOfCapacityLe_mapCut_iff φ.symm).mpr ht

@[simp] theorem map_boundedBooleanRing (φ : Graph.Iso Y Y') (n : ℕ) :
    (boundedBooleanRing Y n).map (↑(mapCutRingEquiv φ.vertexEquiv) :
        (V(Y) → ZMod 2) →+* (V(Y') → ZMod 2)) =
      boundedBooleanRing Y' n := by
  rw [boundedBooleanRing_def, boundedBooleanRing_def, RingHom.map_closure]
  change Subring.closure (mapCut φ.vertexEquiv '' cutsOfCapacityLe Y n) =
    Subring.closure (cutsOfCapacityLe Y' n)
  rw [image_mapCut_cutsOfCapacityLe]

@[simp, grind =] theorem mem_boundedBooleanRing_mapCut_iff (φ : Graph.Iso Y Y') {n : ℕ}
    {s : V(Y) → ZMod 2} :
    mapCut φ.vertexEquiv s ∈ boundedBooleanRing Y' n ↔ s ∈ boundedBooleanRing Y n := by
  rw [← map_boundedBooleanRing φ n, Subring.mem_map]
  exact ⟨fun ⟨a, ha, has⟩ ↦ mapCut_injective φ.vertexEquiv has ▸ ha, fun hs ↦ ⟨s, hs, rfl⟩⟩

@[simp, grind =] theorem generatesBoundedCuts_image_mapCut_iff (φ : Graph.Iso Y Y') {n : ℕ}
    {E : Set (V(Y) → ZMod 2)} :
    GeneratesBoundedCuts Y' n (mapCut φ.vertexEquiv '' E) ↔ GeneratesBoundedCuts Y n E := by
  rw [generatesBoundedCuts_iff, generatesBoundedCuts_iff, ← map_boundedBooleanRing φ n]
  have hcl : Subring.closure (mapCut φ.vertexEquiv '' E) =
      (Subring.closure E).map (↑(mapCutRingEquiv φ.vertexEquiv) :
        (V(Y) → ZMod 2) →+* (V(Y') → ZMod 2)) := by
    rw [RingHom.map_closure]; rfl
  rw [hcl]
  exact ⟨subring_map_ringEquiv_injective (mapCutRingEquiv φ.vertexEquiv), congr_arg _⟩

@[simp, grind =] theorem generatesBooleanRing_image_mapCut_iff (φ : Graph.Iso Y Y')
    {E : Set (V(Y) → ZMod 2)} :
    GeneratesBooleanRing Y' (mapCut φ.vertexEquiv '' E) ↔ GeneratesBooleanRing Y E := by
  rw [generatesBooleanRing_iff, generatesBooleanRing_iff, ← map_booleanRing φ]
  have hcl : Subring.closure (mapCut φ.vertexEquiv '' E) =
      (Subring.closure E).map (↑(mapCutRingEquiv φ.vertexEquiv) :
        (V(Y) → ZMod 2) →+* (V(Y') → ZMod 2)) := by
    rw [RingHom.map_closure]; rfl
  rw [hcl]
  exact ⟨subring_map_ringEquiv_injective (mapCutRingEquiv φ.vertexEquiv), congr_arg _⟩

@[simp, grind =] lemma isGraphRay_comp_vertexEquiv_iff (φ : Graph.Iso Y Y') {γ : ℕ → V(Y)} :
    IsGraphRay Y' (φ.vertexEquiv ∘ γ) ↔ IsGraphRay Y γ := by
  simp only [isGraphRay_iff, Function.Injective.of_comp_iff φ.vertexEquiv.injective,
    Function.comp_apply, iso_map_adj_iff]

/-- Transport of a ray along `φ : Graph.Iso Y Y'`. -/
def mapGraphRay (φ : Graph.Iso Y Y') (γ : GraphRay Y) : GraphRay Y' :=
  ⟨φ.vertexEquiv ∘ γ.1, (isGraphRay_comp_vertexEquiv_iff φ).mpr γ.2⟩

@[simp, grind =] lemma rayEval_mapCut_mapGraphRay (φ : Graph.Iso Y Y') (s : V(Y) → ZMod 2)
    (γ : GraphRay Y) :
    rayEval Y' (mapCut φ.vertexEquiv s) (mapGraphRay φ γ) = rayEval Y s γ := by
  have hset : {k : ℕ | mapCut φ.vertexEquiv s ((mapGraphRay φ γ).1 k) = 1} =
      {k : ℕ | s (γ.1 k) = 1} := by ext k; simp [mapGraphRay]
  rw [rayEval_def, rayEval_def]
  by_cases hinf : {k : ℕ | s (γ.1 k) = 1}.Infinite <;> simp only [hset, hinf, ↓reduceIte]

/-- Transport of ends `Omega Y → Omega Y'` along `φ : Graph.Iso Y Y'`. -/
def mapOmega (φ : Graph.Iso Y Y') : Omega Y → Omega Y' :=
  Quotient.map' (mapGraphRay φ) fun γ₁ γ₂ h t ht ↦ by
    have hs : mapCut φ.vertexEquiv.symm t ∈ booleanRing Y := by
      rw [← iso_symm_vertexEquiv φ]; exact (mem_booleanRing_mapCut_iff φ.symm).mpr ht
    have h1 := rayEval_mapCut_mapGraphRay φ (mapCut φ.vertexEquiv.symm t) γ₁
    have h2 := rayEval_mapCut_mapGraphRay φ (mapCut φ.vertexEquiv.symm t) γ₂
    rw [mapCut_mapCut_symm] at h1 h2
    exact h1.trans ((h _ hs).trans h2.symm)

@[simp, grind =] lemma mapOmega_mk (φ : Graph.Iso Y Y') (γ : GraphRay Y) :
    mapOmega φ (Quotient.mk (graphRaySetoid Y) γ) =
      Quotient.mk (graphRaySetoid Y') (mapGraphRay φ γ) := rfl

@[simp, grind =] lemma mapOmega_symm_mapOmega (φ : Graph.Iso Y Y') (ω : Omega Y) :
    mapOmega φ.symm (mapOmega φ ω) = ω :=
  Quotient.inductionOn ω fun γ ↦ congr_arg (Quotient.mk (graphRaySetoid Y)) <|
    Subtype.ext (funext fun k ↦ by simp [mapGraphRay])

/-- Equivalence `Omega Y ≃ Omega Y'` on end spaces induced by `φ : Graph.Iso Y Y'`. -/
def mapOmegaEquiv (φ : Graph.Iso Y Y') : Omega Y ≃ Omega Y' where
  toFun := mapOmega φ
  invFun := mapOmega φ.symm
  left_inv := mapOmega_symm_mapOmega φ
  right_inv ω' := by simpa only [Graph.Iso.symm_symm] using mapOmega_symm_mapOmega φ.symm ω'

@[simp, grind =] lemma mapOmegaEquiv_apply (φ : Graph.Iso Y Y') (ω : Omega Y) :
    mapOmegaEquiv φ ω = mapOmega φ ω := rfl

@[simp, grind =] lemma mapOmegaEquiv_symm_apply (φ : Graph.Iso Y Y') (ω' : Omega Y') :
    (mapOmegaEquiv φ).symm ω' = mapOmega φ.symm ω' := rfl

@[simp, grind =] theorem endEval_mapCut_mapOmega (φ : Graph.Iso Y Y') {s : V(Y) → ZMod 2}
    (hs' : mapCut φ.vertexEquiv s ∈ booleanRing Y') (ω : Omega Y) :
    endEval Y' (mapCut φ.vertexEquiv s) hs' (mapOmega φ ω) =
      endEval Y s ((mem_booleanRing_mapCut_iff φ).mp hs') ω :=
  Quotient.inductionOn ω fun γ ↦ rayEval_mapCut_mapGraphRay φ s γ

/-- `TreeSet.extendedEval` commutes with `Sum.map φ.vertexEquiv (mapOmega φ)` under
`mapCut φ.vertexEquiv`. -/
@[simp, grind =] theorem extendedEval_mapCut (φ : Graph.Iso Y Y') {s : V(Y) → ZMod 2}
    (hs' : mapCut φ.vertexEquiv s ∈ booleanRing Y') (x : V(Y) ⊕ Omega Y) :
    extendedEval Y' (mapCut φ.vertexEquiv s) hs' (Sum.map φ.vertexEquiv (mapOmega φ) x) =
      extendedEval Y s ((mem_booleanRing_mapCut_iff φ).mp hs') x := by
  rcases x with u | ω
  · simp
  · exact endEval_mapCut_mapOmega φ hs' ω

@[simp, grind =] theorem separates_mapCut_iff (φ : Graph.Iso Y Y') {s : V(Y) → ZMod 2}
    {u v : V(Y) ⊕ Omega Y} :
    Separates Y' (mapCut φ.vertexEquiv s)
        (Sum.map φ.vertexEquiv (mapOmega φ) u) (Sum.map φ.vertexEquiv (mapOmega φ) v) ↔
      Separates Y s u v := by
  refine ⟨fun ⟨hs', hne⟩ ↦ ⟨(mem_booleanRing_mapCut_iff φ).mp hs', ?_⟩,
    fun ⟨hs, hne⟩ ↦ ⟨(mem_booleanRing_mapCut_iff φ).mpr hs, ?_⟩⟩
  · rwa [extendedEval_mapCut φ hs' u, extendedEval_mapCut φ hs' v] at hne
  · rwa [extendedEval_mapCut φ ((mem_booleanRing_mapCut_iff φ).mpr hs) u,
      extendedEval_mapCut φ ((mem_booleanRing_mapCut_iff φ).mpr hs) v]

end IsomorphismTransport

end TreeSet
